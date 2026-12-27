module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Exchange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Price
public import Mathlib.Data.ZMod.Basic

/-!
# Signal with price and phases
-/

@[expose] public section
noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Radial
open scoped Classical
open Function

namespace Bed

variable {ι : Type} {V : Type*} [AddCommGroup V]

variable (R : Bed ι V)

/-- Signal with all p phases acting and reduction to price. -/
structure Tone (t : Twin ι) (p : ℕ) [NeZero p] extends R.Signal t p where
  cost : R.Price
  z : ZMod p → Op V
  z_zero : z 0 = 1
  z_add (a b) : z (a+b) = z a * z b
  z_orth {k} : k ≠ 0 → ∑ a, z (a*k) = 0
  cut_z (k s x) : R.P s (z k x) = z k (R.P s x)
  wr_z (k e I x) : R.W e I (z k x) = z k (R.W e I x)
  z_ink (k) : z k ∈ cost.ink

variable {R} {t : Twin ι} {p : ℕ} [NeZero p]
variable (q : R.Tone t p)
variable {e : Edge ι} {s : Zone ι} {d : t.Ray} {b : ℝ} {x y : V}

lemma On.z (h : R.On s x) (k) : R.On s (q.z k x) := by rw [On, q.cut_z, h.eq]

lemma Match.z (h : R.Match t x) (k) : R.Match t (q.z k x) := by
  rw [match_iff] at *
  rw [switch, q.wr_z]
  exact ⟨h.1.z q k, h.2.z q k⟩

lemma Same.z (h : R.Same e b x y) (k) : R.Same e b (q.z k x) (q.z k y) := by
  intro I w
  rw [q.wr_z, q.wr_z, h I w]

omit [NeZero p] in
lemma Same.cancel (h : R.Same e b (p • x) (p • y)) (i : Injective (fun x : V => p • x)) :
    R.Same e b x y := by
  intro I w
  apply i
  simpa only [map_nsmul] using h I w

namespace Tone

include q in
lemma cancel (h : R.Same e b (p • x) (p • y)) : R.Same e b x y :=
  h.cancel q.injects

lemma zz (i j x) : q.z i (q.z j x) = q.z (i+j) x := by rw [q.z_add, op_mul]

lemma z0 (x) : q.z 0 x = x := by rw [q.z_zero, op_one]

lemma U_z (k) (d : t.Ray) (x) : R.U d (q.z k x) = q.z k (R.U d x) := by
  simp only [U_def, switch, q.wr_z]

lemma char_sum (k x) :
    ∑ a, q.z (a*k) x = if k = 0 then p • x else 0 := by
  split
  · subst k; simp [q.z0, ZMod.card]
  · rw [← op_sum, q.z_orth ‹_›, op_zero]

end Tone

variable {α : Type*} [Fintype α] {f g : α → V}

lemma Match.sum (h : ∀ i, R.Match t (f i)) : R.Match t (∑ i, f i) :=
  Finset.sum_induction f _ (fun _ _ => Match.add) .zero (fun i _ => h i)

lemma Same.sum (h : ∀ i, R.Same e b (f i) (g i)) : R.Same e b (∑ i, f i) (∑ i, g i) := by
  intro I w
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl (fun i _ => h i I w)

/-- Eigenclass on slot d at thickness b with phase k. -/
def Tone.Eigen (d : t.Ray) (b : ℝ) (k : ZMod p) (x : V) :=
  R.Same d b (R.U d x) (q.z k x)

end Bed
end BSD.P3.Radial

/-!
# Fourier operators on exchanges

Unnormalized: we have only assumed multiplication by p is injective.
Use them on a slot of width ≤ p*r, on matches. Their images are
eigenclasses, and on an eigenclass a Fourier operator acts by zero or by p.
Their sum acts by p.
-/

namespace BSD.P3.Radial
open scoped Classical
open Function

namespace Bed

variable {ι : Type} {V : Type*} [AddCommGroup V]
variable {R : Bed ι V} {t : Twin ι} {p : ℕ} [NeZero p]

namespace Tone
variable (q : R.Tone t p)

def F (d : t.Ray) (k : ZMod p) : Op V :=
  ∑ a : ZMod p, q.z (-k*a) * R.flow d a.val

lemma F_eq (d k x) : q.F d k x = ∑ a : ZMod p, q.z (-k*a) (R.flow d a.val x) :=
  op_sum ..

lemma sum_F (d x) : ∑ k, q.F d k x = p • x := by
  simp only [F_eq, neg_mul, ← mul_neg]
  rw [Finset.sum_comm]
  simp only [q.char_sum]
  simp [ R.flow_zero]

/-- Not just an action on the slot; an expression in price terms. -/
lemma F_ink (d k) : q.F d k ∈ q.cost.ink := by
  have h : R.U d ∈ q.cost.ink :=
    q.cost.ink.mul_mem (q.cost.wr ..)
      (q.cost.ink.mul_mem (q.cost.wr ..) (q.cost.wr ..))
  exact q.cost.ink.sum_mem fun _ _ =>
    q.cost.ink.mul_mem (q.z_ink _) (q.cost.ink.pow_mem h _)

end Tone

variable (q : R.Tone t p)
variable {d : t.Ray} {b : ℝ} {x y : V} {k : ZMod p}

lemma Same.F (h : R.Same d b x y) (g : t.Ray) (l) :
    R.Same d b (q.F g l x) (q.F g l y) := by
  rw [q.F_eq, q.F_eq]
  exact .sum fun _ => (h.flow _ _).z q _

lemma Tone.eigen_F (d : t.Ray) (le : b ≤ p*t.r) (k) (m : R.Match t x) :
    q.Eigen d b k (q.F d k x) := by
  rw [q.F_eq, Eigen, map_sum, map_sum]
  conv => rhs; rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod p))]
  apply Same.sum
  intro a
  rw [Equiv.coe_addRight, q.U_z, ← R.flow_succ, q.zz, show k + -k * (a+1) = -k*a by ring]
  apply Same.z
  have ae : (a+1).val = (a.val+1) % p := by
    rw [← ZMod.val_natCast]
    simp
  rw [ae]
  rcases (Nat.succ_le_of_lt a.val_lt).eq_or_lt with e | e
  · rw [show a.val + 1 = p from e, Nat.mod_self, R.flow_zero]
    exact (q.period m d).down le
  · rw [Nat.mod_eq_of_lt e]
    exact .refl _

namespace Tone.Eigen
variable {q}

lemma same (h : q.Eigen d b k x) : R.Same d b (R.U d x) (q.z k x) := h

lemma of_same (h : q.Eigen d b k x) (e : R.Same d b y x) : q.Eigen d b k y :=
  (e.U d).trans (h.same.trans (e.symm.z q k))

lemma flow (h : q.Eigen d b k x) (n : ℕ) : R.Same d b (R.flow d n x) (q.z (k*n) x) := by
  induction n with
  | zero =>
    rw [R.flow_zero, Nat.cast_zero, mul_zero, q.z0]
    exact .refl _
  | succ n ih =>
    rw [R.flow_succ, Nat.cast_succ, mul_add, mul_one, ← q.zz]
    apply (ih.U d).trans
    rw [q.U_z]
    exact h.same.z q _

lemma F (h : q.Eigen d b k x) (l) :
    R.Same d b (q.F d l x) (if k-l=0 then p • x else 0) := by
  rw [q.F_eq, ← q.char_sum]
  apply Same.sum
  intro a
  rw [show a*(k-l) = -l*a + k*a by ring, ← q.zz]
  apply Same.z
  simpa using h.flow a.val

lemma hit (h : q.Eigen d b k x) : R.Same d b (q.F d k x) (p • x) := by
  simpa using h.F k

lemma miss (h : q.Eigen d b k x) {l} (n : k ≠ l) : R.Same d b (q.F d l x) 0 := by
  simpa [sub_eq_zero, n] using h.F l

lemma apart (h : q.Eigen d b k x) {l} (j : q.Eigen d b l y) (n : k ≠ l)
    (s : R.Same d b x y) : R.Same d b x 0 := by
  apply q.cancel
  rw [smul_zero]
  exact h.hit.symm.trans ((s.F q d k).trans (j.miss (Ne.symm n)))

lemma early (h : q.Eigen d b k x) (n : k ≠ 0) (m : R.Match t x)
    (e : b ≤ t.r) : R.Same d b x 0 := by
  have k : q.Eigen d b 0 x := by rw [Eigen, q.z0]; exact (m.same d).down e
  exact h.apart k n (.refl x)

lemma square (h : q.Eigen d b k x) (e : k = -k) :
    R.Same d b (R.flow d 2 x) x := by
  have eq : k * ((2 : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_ofNat, mul_two]; nth_rw 1 [e]; exact neg_add_cancel _
  simpa only [eq, q.z0] using h.flow 2

lemma rev [Fintype ι] (h : q.Eigen d b k x) (m : R.Match t x) :
    q.Eigen d.rev b (-k) x := by
  have s := (h.same.symm.U d.rev).z q (-k)
  rw [m.inv, q.U_z, q.zz, neg_add_cancel, q.z0] at s
  exact s.rev

end Tone.Eigen

lemma Match.F [Fintype ι] (m : R.Match t x) (d k) : R.Match t (q.F d k x) := by
  rw [q.F_eq]
  exact .sum fun _ => (m.flow d _).z q _

end Bed
end BSD.P3.Radial

/-!
# Find a first light: distinct reciprocal phases detected
-/

namespace BSD.P3.Radial
open scoped Classical
open Function

namespace Twin

variable {ι : Type} (t : Twin ι)

def w := t.r/2

def v := t.w/10

lemma wp : 0 < t.w := half_pos t.rp

lemma vp : 0 < t.v := div_pos t.wp (by norm_num)

lemma w_le : t.w ≤ t.r := by unfold w; linarith [t.rp]

lemma v_le : t.v ≤ t.r := by unfold v; linarith [t.w_le, t.wp]

end Twin

namespace Bed.Tone
variable {ι : Type} {V : Type*} [AddCommGroup V]
variable {R : Bed ι V} {t : Twin ι} {p : ℕ} [NeZero p]

variable (q : R.Tone t p)

/-- Representatives for the k-eigenclasses. -/
structure Hot (d : t.Ray) (I : Band) (k : ZMod p) (x : V) : Prop extends R.Match t x where
  loc : R.In (ax d.i) I x
  eig : q.Eigen d I.width k x

structure First (d : t.Ray) (I : Band) (k : ZMod p) : Prop where
  neq : k ≠ -k
  warm : ∃ x, x ≠ 0 ∧ q.Hot d I k x
  start : t.r ≤ I.width
  stop : I.width ≤ p*t.r/2
  early (g : t.Ray) {x l} : l ≠ -l → R.Match t x → q.Eigen g (I.width-t.v) l x →
    R.Same g (I.width-t.v) x 0

private def Lit (b : ℝ) :=
  ∃ (d : t.Ray) (k : ZMod p), k ≠ -k ∧
    ∃ x, R.Match t x ∧ q.Eigen d b k x ∧ ¬R.Same d b x 0

private lemma start (b) (h : q.Lit b) : t.r ≤ b := by
  obtain ⟨_, k, n, _, m, e, s⟩ := h
  by_contra! a
  exact s (e.early (by rintro rfl; simp at n) m a.le)

variable [Fintype ι]

private lemma light {b} (le : b ≤ p*t.r) {x} (m : R.Match t x) (d : t.Ray)
    (hd : ¬R.Same d b (R.flow d 2 x) x) : q.Lit b := by
  by_contra no
  apply hd
  apply q.cancel
  rw [← map_nsmul, ← q.sum_F d, map_sum]
  apply Same.sum
  intro k
  have e := q.eigen_F d le k m
  by_cases u : k = -k
  · exact e.square u
  have zero : R.Same d b (q.F d k x) 0 :=
    not_not.mp fun n => no ⟨d, k, u, _, m.F q d k, e, n⟩
  have g := zero.flow d 2
  rw [map_zero] at g
  exact g.trans zero.symm

/-- Detection at the amplified scale: the square shifts a narrow exponent
far enough for disjointness, but the original and shifted intervals fit together. -/
private lemma detect (d : t.Ray) : q.Lit (p*t.r/2) := by
  obtain ⟨x, xn, h⟩ := q.nonzero
  obtain ⟨I, w, yn⟩ := R.exists_narrow (ax d.i) t.pos xn
  let y := R.clip (ax d.i) I x
  have m := h.clip d.ok.1.bal I
  have rp : 0 < p*t.r := by linarith [q.large, t.rp, t.sp]
  apply q.light (by linarith) m d
  intro s
  rw [flow_succ, flow_succ, flow_zero] at s
  have yi : R.In (ax d.i) I y := R.clip_in ..
  have k := (m.exch d).shift_i d (m.shift_i d yi)
  let J : Band := ⟨I.lo, p*t.r/2, half_pos rp⟩
  have eq : R.U d (R.U d y) = y := s.eq (I := J) le_rfl
    (k.wider (by
      simp only [J, Band.mem, Twin.drift_lo, Twin.drift_width, w]
      intro a ha
      constructor <;> linarith [t.tiny, t.gap, t.pos, q.large]))
    (yi.wider (by
      simp only [J, Band.mem, w]
      intro a ha
      exact ⟨ha.1, by linarith [t.tiny, t.pos, q.large, t.sp]⟩))
  change R.In _ _ (R.U d (R.U d y)) at k
  rw [eq] at k
  obtain ⟨a, ha⟩ := yi.inter k yn
  simp only [Band.mem, Twin.drift_lo, Twin.drift_width, w] at ha
  linarith [t.gap, t.pos]

lemma first (hc : 7 ≤ Fintype.card ι) : ∃ d I k, q.First d I k := by
  let S := {b | b ≤ p*t.r/2 ∧ q.Lit b}
  have ne : S.Nonempty := by
    obtain ⟨d, _, a, _⟩ := Edge.spares hc t.e t.e
    exact ⟨_, le_rfl, q.detect ⟨d, a⟩⟩
  have bound : BddBelow S := ⟨t.r, fun _ h => q.start _ h.2⟩
  obtain ⟨b, hb, near⟩ := exists_lt_of_csInf_lt ne (lt_add_of_pos_right _ t.vp)
  have low := q.start b hb.2
  obtain ⟨stop, d, k, n, x, m, e, s⟩ := hb
  let I : Band := ⟨0, b, t.rp.trans_le low⟩
  refine ⟨d, I, k, n, ⟨R.W d I x, ?_, m.wrt d I, R.out .., e.of_same (R.same_wrt d I x)⟩, low, stop, ?_⟩
  · exact fun h => s (same_one.mpr (h.trans (map_zero _).symm))
  intro g y l nl ym ye
  by_contra ys
  have : b-t.v ∈ S := ⟨by linarith [t.vp], g, l, nl, y, ym, ye, ys⟩
  linarith [csInf_le bound this]

end Bed.Tone
end BSD.P3.Radial

end OAI.NumberTheory.BirchSwinnertonDyer
