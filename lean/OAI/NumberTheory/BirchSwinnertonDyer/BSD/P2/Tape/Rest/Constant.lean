module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Rest.Rect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PeriodPack

/-!
# Constant-denominator attenuation

Take the whole period starting at a packet's left endpoint. With denominator
fixed, all packet triangles lie in the digit triangle; by area they span
it. Thus attenuation on digits implies attenuation on packets.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape

open H SharedCat Film

namespace Rest
open _root_.CategoryTheory CategoryTheory Real Set OrderDual

variable {A : Arith} {T : Tape A}
variable {σ : Shift A} {D w : ℝ} {p : Nat.Primes} {F : Level}
variable {I J : Stripe F} {H a b η l t : ℝ}

private structure Fill (x y : ℝ) (s : Finset (Stripe F)) : Prop where
  bounds : ∀ J ∈ s, x ≤ J.x ∧ J.y ≤ y
  sum : ∑ J ∈ s, J.κ = y - x
  sep : (s : Set (Stripe F)).Pairwise (fun J K =>
    Disjoint J.band K.band ∨ (J.band = K.band ∧ J.g ≠ K.g))

private lemma one_band (I : Stripe F) : ∃ s, I ∈ s ∧ Fill I.x I.y s := by
  classical
  let := Fintype.ofFinite F.G
  let k (g : F.G) : Stripe F := {I with g}
  refine ⟨Finset.univ.image k, Finset.mem_image.mpr ⟨I.g,Finset.mem_univ _,rfl⟩,
    ⟨?_,?_,?_⟩⟩
  · intro J hJ
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hJ
    exact ⟨le_rfl,le_rfl⟩
  · rw [Finset.sum_image (fun _ _ _ _ h => congrArg Stripe.g h)]
    change ∑ _ : F.G, (I.y - I.x) / (F.degree : ℝ) = _
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      ← Nat.card_eq_fintype_card, F.card_G]
    exact mul_div_cancel₀ _ (by exact_mod_cast F.degree_pos.ne')
  · intro J hJ K hK h
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hJ
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hK
    exact Or.inr ⟨rfl,fun h' => h (congrArg k h')⟩

private lemma fill (I : Stripe F) (p) :
    ∃ s, I ∈ s ∧ Fill I.x (I.x + logPeriod p) s := by
  classical
  suffices ∀ n : ℕ, ∀ y, I.y ≤ y → y ≤ I.y + n / (2:ℝ) →
      ∃ s, I ∈ s ∧ Fill I.x y s by
    obtain ⟨n,hn⟩ := exists_nat_gt (2 * logPeriod p)
    apply this n
    · linarith only [lt_logPeriod p,I.len_le]
    · linarith only [hn,I.xy]
  intro n
  induction n with
  | zero =>
    intro y hy hy'
    rw [le_antisymm (by simpa using hy') hy]
    exact one_band I
  | succ n ih =>
    intro y hy hy'
    let z := I.y + n / (2:ℝ)
    rcases le_or_gt y z with e|e
    · exact ih y hy e
    have h : I.y ≤ z := le_add_of_nonneg_right (by positivity)
    obtain ⟨s,hs,fs⟩ := ih z h le_rfl
    have hd : y - z ≤ 0.54 := by
      rw [Nat.cast_succ] at hy'
      unfold z
      linarith only [hy']
    obtain ⟨m, _, (fm : Fill z y m)⟩ := one_band (F := F) ⟨z,y,1,e,hd⟩
    have eq (J) (hJ : J ∈ s) (K) (hK : K ∈ m) : J.y ≤ K.x :=
      (fs.bounds J hJ).2.trans (fm.bounds K hK).1
    refine ⟨s ∪ m,Finset.mem_union_left _ hs,⟨?_,?_,?_⟩⟩
    · intro J hJ
      rcases Finset.mem_union.mp hJ with l|r
      · exact ⟨(fs.bounds J l).1,(fs.bounds J l).2.trans e.le⟩
      · exact ⟨(I.xy.le.trans h).trans (fm.bounds J r).1,(fm.bounds J r).2⟩
    · rw [Finset.sum_union,fs.sum,fm.sum]
      · ring
      · exact Finset.disjoint_left.mpr (fun {J} l r => J.xy.not_ge (eq J l J r))
    · rw [Finset.coe_union, pairwise_union]
      refine ⟨fs.sep,fm.sep, fun J l K r _ => ?_⟩
      have d : Disjoint J.band K.band := Set.disjoint_left.mpr
        (fun _ h₁ h₂ => h₁.2.not_ge ((eq J l K r).trans h₂.1))
      exact ⟨Or.inl d,Or.inl d.symm⟩

private lemma isolate {L ι : Type*} [Lattice L] [OrderBot L] [IsModularLattice L]
    {s : Finset ι} {f g : ι → L} (h : s.SupIndep g) (le : ∀ i, f i ≤ g i)
    {i} (hi : i ∈ s) : s.sup f ⊓ g i = f i := by
  classical
  have d : Disjoint ((s.erase i).sup f) (g i) :=
    (h (s.erase_subset i) hi (s.notMem_erase i)).symm.mono_left
      (Finset.sup_mono_fun (fun _ _ => le _))
  rw [← Finset.insert_erase hi, Finset.sup_insert,
    sup_inf_assoc_of_le _ (le i), d.eq_bot,sup_bot_eq]

variable {u s : ℝ}

structure Att (p : Nat.Primes) (w u s : ℝ) : Prop where
  nonneg : 0 ≤ s
  eq : u - w = s * logPeriod p

lemma Att.le (e : Att p w u s) : w ≤ u :=
  sub_nonneg.mp (e.eq.symm ▸ mul_nonneg e.nonneg (logPeriod_pos p).le)

variable [ChainComplete A]

abbrev C (T : Tape A) (σ : Shift A) (D w) (I : Stripe F) :=
  cap D (P T σ D w) (X T σ D w I)

namespace Active
variable [Shifts A] [T.Good]
variable (h : Active T σ D w p F H)
include h

private lemma period (hη : 0 < η) (hi : η ≤ exp I.x * logPeriod p)
    (ht : t ≤ H) :
    cap D (P T σ D w) (Y T σ D w p) η t H ⊓ X T σ D w I H =
      C T σ D w I η t H := by
  obtain ⟨s,hI,f⟩ := fill I p
  let R (J : Stripe F) := C T σ D w J η t H
  have ind : s.SupIndep (fun J => X T σ D w J H) :=
    T.periodPack h.unram (h.at_p D) h.height h.fit s id I.x
      (fun J hJ => Ico_subset_Ico (f.bounds J hJ).1 (f.bounds J hJ).2) f.sep
  have le (J) : R J ≤ X T σ D w J H := (h.grid J).cap_le_age h.bound
  suffices s.sup R = cap D (P T σ D w) (Y T σ D w p) η t H by
    rw [← this]
    exact isolate ind le hI
  apply eq_of_le_of_size_eq
  · exact Finset.sup_le (fun J hJ =>
      (h.grid J).cap_cross h.digits hη ht h.bound (h.cross_digit (hi.trans
        (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (f.bounds J hJ).1) (logPeriod_pos p).le))))
  · rw [size_sup_indep_eq (ind.mono (fun J _ => le J)), cap,
      h.digits.size_shade (run_anti hη) (run_mem h.bound)]
    refine (Finset.sum_congr rfl (fun J _ =>
      (h.grid J).size_shade (run_anti hη) (run_mem h.bound))).trans ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, f.sum, add_sub_cancel_left]

private lemma φ_cap_digit (e : Att p w u s) :
    φ p w (cap D (P T σ D u) (Y T σ D u p) η t H) ≤
      cap D (P T σ D w) (Y T σ D w p) η (t-s) H := by
  apply (φ_gc _ _).mpr
  apply (h.larger e.le).digits.cap_le h.bound
  intro x hx hx' d hd ht
  apply (φ_gc _ _).mp
  rcases le_total s x with r|r
  · refine le_trans (le_inf
      ((φ_mono inf_le_left).trans (φ_digit e.le e.eq hx.le (sub_nonneg.mpr r)
        (by linarith only)))
      ((φ_mono inf_le_right).trans (φ_pref d))) ?_
    exact h.digits.rect_le_cap h.bound (sub_nonneg.mpr r)
      ((sub_le_self _ e.nonneg).trans hx') hd (by linarith only [ht])
  · refine (φ_mono inf_le_left).trans ((φ_digit e.le e.eq hx.le le_rfl (by simpa)).trans ?_)
    rw [h.digits.start_age h.height]
    exact bot_le

lemma φ_C (e : Att p w u s) (hη : 0 < η) (hi : η ≤ exp I.x * logPeriod p)
    (ht : t ≤ H) (ha : a ∈ Icc 0 H) :
    φ p w (C T σ D u I η t a) ≤ C T σ D w I η (t-s) a := by
  have j := h.larger e.le
  have hx : φ p w (C T σ D u I η t a) ≤ X T σ D w I a :=
    (φ_mono ((j.grid I).cap_le_age ha)).trans (φ_packet e.le ha.1)
  unfold C
  rw [← (h.grid I).cap_clip hη ha.1 ha.2 le_rfl]
  refine le_inf ?_ hx
  apply le_trans _ (h.period hη hi ((sub_le_self _ e.nonneg).trans ht)).le
  exact le_inf ((φ_mono
    ((j.grid I).cap_cross j.digits hη ht ha (j.cross_digit hi))).trans (h.φ_cap_digit e))
    (hx.trans ((h.grid I).mono ha h.bound ha.2))

lemma C_mono (ha : a ∈ Icc 0 H) (hη : 0 < η) {θ} (hθ : η ≤ θ) (hIJ : I ≤ J) :
    C T σ D w I η t a ≤ C T σ D w J θ t a :=
  (h.grid I).cap_le ha fun _ hx hx' _ hd ht =>
    (inf_le_inf (X_mono hIJ hx.le le_rfl) le_rfl).trans
      ((h.grid J).rect_le_cap ha hx.le hx' hd (ht.trans
        (sub_le_sub_left (div_le_div_of_nonneg_left hd.1 hη hθ) _)))

end Active

/-! Half-splitting of constant triangles; dyadic stages and clipping. -/

section
variable {L : Type*} [Lattice L] [BoundedOrder L] [MetricSpace L] [LengthLattice L]

lemma plus {x y : L} (h : Disjoint x y) : size (x ⊔ y) = size x + size y := by
  simpa [h.eq_bot] using size_inf_add_size_sup x y

private lemma grid_inf {x y u v m n : L} (d : Disjoint m n)
    (hx : x ≤ m) (hy : y ≤ n) (hu : u ≤ m) (hv : v ≤ n) :
    (x ⊔ y) ⊓ (u ⊔ v) = (x ⊓ u) ⊔ (y ⊓ v) := by
  symm
  apply eq_of_le_of_size_eq
  · exact sup_le
      (inf_le_inf le_sup_left le_sup_left)
      (inf_le_inf le_sup_right le_sup_right)
  have k := size_inf_add_size_sup (x ⊔ y) (u ⊔ v)
  rw [sup_sup_sup_comm, plus (d.mono (sup_le hx hu) (sup_le hy hv)),
    plus (d.mono hx hy), plus (d.mono hu hv)] at k
  rw [plus (d.mono (inf_le_left.trans hx) (inf_le_left.trans hy))]
  linarith only [k,size_inf_add_size_sup x u,size_inf_add_size_sup y v]

end

def dy (T : Tape A) (σ : Shift A) (D w : ℝ) (I : Stripe F) (l t a : ℝ) : ℕ → Box T σ D w
  | 0 => C T σ D w I (exp I.x * l) t a
  | n+1 => dy T σ D w I.halfL l t a n ⊔ dy T σ D w I.halfR l t a n

namespace Active
variable [Shifts A] [T.Good]
variable (h : Active T σ D w p F H)
include h

omit [ChainComplete A] in
lemma halves (I : Stripe F) (ha : a ∈ Icc 0 H) :
    X T σ D w I a = X T σ D w I.halfL a ⊔ X T σ D w I.halfR a :=
  congrArg toDual (T.K_spec_half I ha.1 (h.fits ha.2) (h.at_p D))

omit [ChainComplete A] in
lemma separate (I : Stripe F) (ha : a ∈ Icc 0 H) :
    Disjoint (X T σ D w I.halfL a) (X T σ D w I.halfR a) :=
  disjoint_iff.mpr (congrArg toDual (T.K_spec_half_span I ha.1 (h.fits ha.2) (h.at_p D)))

lemma dy_le (ha : a ∈ Icc 0 H) (n) :
    dy T σ D w I l t a n ≤ X T σ D w I a := by
  induction n generalizing I with
  | zero =>
    rw [dy]
    exact (h.grid I).cap_le_age ha
  | succ n ih =>
    rw [dy,h.halves I ha]
    exact sup_le_sup ih ih

lemma C_halves (I : Stripe F) (ha : a ∈ Icc 0 H) (hη : 0 < η) :
    C T σ D w I η t a = C T σ D w I.halfL η t a ⊔ C T σ D w I.halfR η t a := by
  symm
  apply eq_of_le_of_size_eq
  · exact sup_le (h.C_mono ha hη le_rfl I.halfL_le) (h.C_mono ha hη le_rfl I.halfR_le)
  unfold C
  rw [plus ((h.separate I ha).mono ((h.grid _).cap_le_age ha) ((h.grid _).cap_le_age ha))]
  unfold cap
  simp_rw [(h.grid _).size_shade (run_anti hη) (run_mem ha)]
  rw [← I.half_κ]
  ring

lemma dy_mono (ha : a ∈ Icc 0 H) (hl : 0 < l) : Monotone (dy T σ D w I l t a) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing I with
  | zero =>
    rw [dy,dy,dy,dy,h.C_halves I ha (mul_pos (exp_pos _) hl)]
    apply sup_le_sup <;> apply h.C_mono ha (mul_pos (exp_pos _) hl) _ le_rfl
      <;> apply mul_le_mul_of_nonneg_right _ hl.le <;> apply exp_le_exp.mpr
    · exact (Stripe.le_iff.mp I.halfL_le).1
    · exact (Stripe.le_iff.mp I.halfR_le).1
  | succ n ih =>
    rw [dy]
    conv_rhs => rw [dy]
    exact sup_le_sup ih ih

lemma dy_clip (hl : 0 < l) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H) (n) :
    dy T σ D w I l t b n ⊓ X T σ D w I a = dy T σ D w I l t a n := by
  induction n generalizing I with
  | zero =>
    rw [dy,dy]
    exact (h.grid I).cap_clip (mul_pos (exp_pos _) hl) ha hab hb
  | succ n ih =>
    have j : b ∈ Icc 0 H := ⟨ha.trans hab,hb⟩
    rw [dy,dy,h.halves I ⟨ha,hab.trans hb⟩,
      grid_inf (h.separate I j) (h.dy_le j n) (h.dy_le j n)
        (X_mono le_rfl ha hab) (X_mono le_rfl ha hab), ih, ih]

end Active

/-- Exact variable-denominator cap. The denominator at log-frequency x
is l exp(x), so normally l = log p. Time t, age cap a. -/
def W (T : Tape A) (σ : Shift A) (D w) (I : Stripe F) (l t a : ℝ) :=
  ⨆ n, dy T σ D w I l t a n

lemma C_le_W : C T σ D w I (exp I.x * l) t a ≤ W T σ D w I l t a :=
  le_iSup_of_le 0 (by rw [dy])

namespace Active
variable [Shifts A] [T.Good]
variable (h : Active T σ D w p F H)
include h

lemma W_le (ha : a ∈ Icc 0 H) :
    W T σ D w I l t a ≤ X T σ D w I a :=
  iSup_le (h.dy_le ha)

lemma W_clip (hl : 0 < l) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H) :
    W T σ D w I l t b ⊓ X T σ D w I a = W T σ D w I l t a := by
  unfold W
  rw [inf_comm, LengthLattice.inf_iSup _ (h.dy_mono ⟨ha.trans hab,hb⟩ hl).directed_le]
  exact iSup_congr fun n => (inf_comm ..).trans (h.dy_clip hl ha hab hb n)

lemma W_halves (I : Stripe F) (ha : a ∈ Icc 0 H) (hl : 0 < l) :
    W T σ D w I l t a = W T σ D w I.halfL l t a ⊔ W T σ D w I.halfR l t a := by
  unfold W
  rw [← iSup_sup_eq]
  apply le_antisymm
  · exact iSup_le fun n => (h.dy_mono ha hl (Nat.le_succ n)).trans
      (le_iSup_of_le n (by rw [dy]))
  · exact iSup_le fun n => le_iSup_of_le (n+1) (by conv_rhs => rw [dy])

end Active
end Rest
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape
