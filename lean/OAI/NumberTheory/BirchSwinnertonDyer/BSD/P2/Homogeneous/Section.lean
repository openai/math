module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Homogeneous.Bill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Norm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SecLevel

/-!
# Certificates on sections
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Homogeneous

open Real Ops
open scoped NNReal Classical

variable {ι : Type} [Finite ι] {P : ι → Pencil} {F : Level}

abbrev Grade (ι : Type) := (ι → ℕ) × ℝ≥0 × Pole

/-- Ambient bounds for a section at pole q and fee b. At high field. -/
structure Fine (F : Level) (d : ι → ℕ) (q : Pole) (b : ℝ) (s : Sec P) : Prop where
  clean : s.Pure d
  high : (∀ i, (P i).AtLevel F) → s.AtLevel F
  norm v : Mixed.norm v s ≤ exp ((q + b • Pole.H) (.inl v))

namespace Fine

variable {d d' : ι → ℕ} {q q' : Pole} {b b' : ℝ} {s s' : Sec P}

lemma zero : Fine F d q b (0 : Sec P) :=
  ⟨Sec.pure_zero _ _,fun _ ↦ .zero,fun _ ↦ by simp [exp_nonneg]⟩

lemma mono (h : Fine F d q b s) (hq : q ≤ q') (hb : b ≤ b') : Fine F d q' b' s :=
  ⟨h.clean,h.high,fun v ↦ (h.norm v).trans (exp_le_exp.mpr
    ((add_le_add hq (smul_le_smul_of_nonneg_right hb Pole.H_nonneg)) _))⟩

lemma mul (h : Fine F d q b s) (h' : Fine F d' q' b' s') :
    Fine F (d+d') (q+q') (b+b') (s*s') where
  clean := h.clean.mul h'.clean
  high hp := (h.high hp).mul hp (h'.high hp)
  norm v := (Mixed.norm_mul ..).trans ((mul_le_mul (h.norm v) (h'.norm v)
    (Mixed.norm_nonneg ..) (exp_nonneg _)).trans (by
      rw [add_smul,add_add_add_comm q,← exp_add,← Pole.add_apply]))

lemma add (h : Fine F d q b s) (h' : Fine F d q b' s') : Fine F d q (lse b b') (s+s') where
  clean := h.clean.add h'.clean
  high hp := (h.high hp).add (h'.high hp)
  norm v := by
    by_cases hv : v.IsArch
    · refine (Mixed.norm_add ..).trans ((add_le_add (h.norm v) (h'.norm v)).trans ?_)
      simp [Pole.H_inl,hv,exp_add,exp_lse,mul_add]
    refine (Mixed.norm_max hv ..).trans ((max_le_max (h.norm v) (h'.norm v)).trans ?_)
    simp [Pole.H_inl,hv]

lemma XY (x y) : Fine F (x+y) 0 0 (Sec.XY P x y) :=
  ⟨Sec.pure_XY P x y,fun _ ↦ .ofMon,fun v ↦ by simpa using Mixed.norm_XY (P:=P) v x y⟩

lemma scalar {x : Qbar} (hx : x ∈ F.toIntermediateField)
    (h : (b • Pole.H).Fits x) :
    Fine F 0 0 b (algebraMap Qbar (Sec P) x) :=
  ⟨Sec.pure_algebraMap P x, fun _ ↦ .algebraMap hx, fun v ↦ by
    rw [zero_add,Mixed.norm_scalar]; exact h v⟩

end Fine

variable (F P)

def market : Market (Grade ι) (Sec P) where
  mass := ⟨⟨fun d ↦ d.2.1,rfl⟩,fun _ _ ↦ rfl⟩
  nonneg d := d.2.1.coe_nonneg
  stack := lse
  left := left_le_lse
  right _ _ := exp_le_exp.mp (by rw [exp_lse]; exact le_add_of_nonneg_left (exp_nonneg _))
  translate := lse_translate
  fits d := Fine F d.1 d.2.2
  zero := .zero
  mono h := h.mono le_rfl
  add := Fine.add
  mul := Fine.mul

def jet (i : ι) (x : (P i).Point) : Gauge (market P F) where
  Pass d b z s := (market P F).fits d b s ∧ ⌈z⌉₊ ≤ s.order i x
  fits := And.left
  zero := ⟨Fine.zero,by simp⟩
  mono h hb hz := ⟨(market P F).mono h.1 hb,le_trans (by exact_mod_cast Nat.ceil_mono hz) h.2⟩
  add h h' := ⟨(market P F).add h.1 h'.1,
    (le_min h.2 h'.2).trans (Sec.min_order_le_order_add ..)⟩
  mul {_ _ _ _ z z' _ _} h h' := ⟨(market P F).mul h.1 h'.1, by
    rw [Sec.order_mul]
    refine le_trans ?_ (add_le_add h.2 h'.2)
    exact_mod_cast Nat.ceil_add_le z z'⟩

def pin {p : Pole} (hp : 0 ≤ p) : Gauge (market P F) where
  Pass d b z := Fine F d.1 (d.2.2-z⁺ • p) b
  fits h := h.mono (sub_le_self _ (smul_nonneg (posPart_nonneg _) hp)) le_rfl
  zero := Fine.zero
  mono h hb hz := h.mono (sub_le_sub_left (smul_le_smul_of_nonneg_right
    (sup_le_sup hz le_rfl) hp) _) hb
  add := Fine.add
  mul h h' := (h.mul h').mono (by
    rw [sub_add_sub_comm,← add_smul]
    exact sub_le_sub_left (smul_le_smul_of_nonneg_right (sup_le
      (add_le_add le_sup_left le_sup_left) (add_nonneg le_sup_right le_sup_right)) hp) _) le_rfl

variable {P}

def mark : Marker P → Gauge (market P F)
  | .jet i x => jet P F i x
  | .pin p => if h : p.IsPin ∧ 0 < p then pin P F h.2.le else .const _ 0

variable {F} {d : Grade ι} {b z : ℝ} {s : Sec P}

lemma free (m : Marker P) (h : Fine F d.1 d.2.2 b s) : (mark F m).Pass d b 0 s := by
  cases m with
  | jet => exact ⟨h,by simp⟩
  | pin =>
    rw [mark]
    split
    · simpa [pin] using h
    · exact ⟨h,.inl (mul_zero _).symm.le⟩

variable {e : Term (Marker P)}

lemma Fine.free {d q} (h : Fine F d q b s) (r : ℝ≥0) (e) :
    Bill (mark F) e (d,r,q) b (r * low e) s :=
  Bill.basic (d := (d,r,q)) h (fun _ ↦ Homogeneous.free _ h) e

lemma Fine.free_zero {d q} (h : Fine F d q b s) : Bill (mark F) e (d,0,q) b 0 s := by
  simpa using h.free 0 e

namespace Bill

lemma fine (h : Bill (mark F) e d b z s) : Fine F d.1 d.2.2 b s := h.fits

lemma one : Bill (mark F) e 0 0 0 (1 : Sec P) := by
  have := Fine.scalar (P := P) (F := F) (b := 0) (one_mem _) (by rw [zero_smul]; exact .one)
  rw [map_one] at this
  exact this.free_zero

lemma neg (h : Bill (mark F) e d b z s) : Bill (mark F) e d b z (-s) := by
  have := Fine.scalar (P := P) (F := F) (b := 0) (neg_mem (one_mem _))
    (by rw [zero_smul]; exact Pole.Fits.one.neg)
  have h' : Bill (mark F) e 0 0 0 (-1 : Sec P) := by
    rw [map_neg,map_one] at this
    exact this.free_zero
  simpa using h'.mul h

lemma pow (h : Bill (mark F) e d b z s) (n : ℕ) :
    Bill (mark F) e (n • d) (n*b) (n*z) (s^n) := by
  induction n with
  | zero => simpa using (one (F:=F) (e:=e))
  | succ n ih => simpa [succ_nsmul,add_mul,pow_succ] using ih.mul h

lemma sum {κ : Type} (T : Finset κ) (f : κ → Sec P)
    (h : ∀ i ∈ T, Bill (mark F) e d b z (f i)) :
    Bill (mark F) e d (b+log T.card) z (∑ i ∈ T, f i) := by
  induction T using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i T hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi]
    have a := h i (Finset.mem_insert_self ..)
    obtain rfl|ne := T.eq_empty_or_nonempty
    · simpa using a
    refine (a.add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))).mono ?_ le_rfl
    change lse _ _ ≤ _
    have := ne.card_pos
    rw [← exp_le_exp,exp_lse,exp_add,exp_add,exp_log (by positivity),exp_log (by positivity)]
    push_cast
    exact le_of_eq (by ring)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Homogeneous.Bill
