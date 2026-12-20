module

public import OAI.NumberTheory.BSD.AG.Stage.Defs
public import OAI.NumberTheory.BSD.AG.VB.Line

/-!
# Rigidified isomorphisms

For a pair of lines on a stage, a **ratio** is an invertible scalar
function that is a section of the difference line, with value `1` on
the origin. Ratio `L → M` is a multiplier of type `M - L`, acting on
sections by (pointwise) multiplication.

`Rel L M` says such a function exists; if one exists, `ratio L M` is an
example. And on a good base, it is unique (`IsRatio.eq_ratio`, using
`stage.RegAPI`). We provide a calculus of these isomorphisms.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.stage

open RankCircuits.EC (Geo)

variable {E : Geo} {A : Type} [CommRing A] {t : Bool} {J : Scope}

/-- `r` is a rigidified isomorphism `L → M`. -/
@[expose] def IsRatio (L M : Line (stage E A t J)) (r : (Val (stage E A t J))ˣ) : Prop :=
  (M - L).Section ↑r ∧ (origin E A t J).val ↑r = 1

/-- There is a rigidified isomorphism `L → M`. -/
@[expose] def Rel (L M : Line (stage E A t J)) : Prop :=
  ∃ r, IsRatio L M r

open Classical in
/-- The canonical isomorphism `L → M`, rigidified along the origin. -/
def ratio (L M : Line (stage E A t J)) : (Val (stage E A t J))ˣ :=
  if h : Rel L M then h.choose else 1

@[expose] section

variable {L M N L' M' : Line (stage E A t J)} {r s : (Val (stage E A t J))ˣ}
variable {t' : Bool} {I : Scope} {B : Type} [CommRing B] {E' : Geo}
variable {ι : Type*}

namespace IsRatio

lemma rel (h : IsRatio L M r) : Rel L M := ⟨r, h⟩

lemma isSection (h : IsRatio L M r) : (M - L).Section ↑r := h.1

lemma origin_one (h : IsRatio L M r) : (origin E A t J).val ↑r = 1 := h.2

def iso (h : IsRatio L M r) : L.Iso M := ⟨r, h.1⟩

lemma iso_val (h : IsRatio L M r) : h.iso.val = ↑r := rfl

lemma transport (h : IsRatio L M r) {x : Val (stage E A t J)}
    (hx : L.Section x) : M.Section (↑r * x) :=
  h.iso.transport hx

lemma refl (L : Line (stage E A t J)) : IsRatio L L 1 :=
  ⟨(Line.Iso.refl L).isSection', map_one _⟩

lemma symm (h : IsRatio L M r) : IsRatio M L r⁻¹ := by
  refine ⟨h.iso.symm.isSection', ?_⟩
  rw [← one_mul ((origin E A t J).val _), ← h.origin_one, ← map_mul, Units.mul_inv]
  rw [map_one, h.origin_one]

lemma trans (h : IsRatio L M r) (h' : IsRatio M N s) :
    IsRatio L N (s * r) := by
  refine ⟨(h.iso.trans h'.iso).isSection', ?_⟩
  rw [Units.val_mul, map_mul, h'.origin_one, h.origin_one, one_mul]

lemma congr_diff (h : IsRatio L M r) (e : M' - L' = M - L) :
    IsRatio L' M' r :=
  ⟨e.symm ▸ h.isSection, h.origin_one⟩

lemma add (h : IsRatio L M r) (h' : IsRatio L' M' s) :
    IsRatio (L + L') (M + M') (r * s) := by
  unfold IsRatio
  rw [Units.val_mul, map_mul, h'.origin_one, h.origin_one, one_mul, add_sub_add_comm]
  exact ⟨h.isSection.mul h'.isSection, rfl⟩

lemma neg (h : IsRatio L M r) : IsRatio (-L) (-M) r⁻¹ :=
  h.symm.congr_diff (neg_sub_neg _ _)

lemma sub (h : IsRatio L M r) (h' : IsRatio L' M' s) :
    IsRatio (L - L') (M - M') (r / s) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, div_eq_mul_inv]
  exact h.add h'.neg

lemma nsmul (h : IsRatio L M r) (n : ℕ) : IsRatio (n • L) (n • M) (r ^ n) := by
  induction n with
  | zero => rw [zero_smul, zero_smul, pow_zero]; exact refl _
  | succ n ih => rw [succ_nsmul, succ_nsmul, pow_succ]; exact ih.add h

lemma zsmul (h : IsRatio L M r) (n : ℤ) : IsRatio (n • L) (n • M) (r ^ n) := by
  cases n with
  | ofNat n => simpa using h.nsmul n
  | negSucc n => simpa using (h.nsmul (n+1)).neg

lemma sum {S : Finset ι} {L M : ι → Line (stage E A t J)} {r : ι → (Val (stage E A t J))ˣ}
    (h : ∀ i ∈ S, IsRatio (L i) (M i) (r i)) :
    IsRatio (∑ i ∈ S, L i) (∑ i ∈ S, M i) (∏ i ∈ S, r i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.prod_empty]; exact refl _
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    simp only [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

lemma pull' (h : IsRatio L M r) {f : Hom (stage E' B t' I) (stage E A t J)}
    {g : Hom (Spec B) (Spec A)}
    (hf : f.comp (origin E' B t' I) = (origin E A t J).comp g) :
    IsRatio (L.pull f) (M.pull f) (Units.map f.val.toMonoidHom r) := by
  refine ⟨(h.iso.pull f).isSection', ?_⟩
  change (f.comp (origin E' B t' I)).val ↑r = 1
  rw [hf]
  change g.val ((origin E A t J).val ↑r) = _
  rw [h.origin_one, map_one]

lemma pull (h : IsRatio L M r) {f : Hom (stage E' A t' I) (stage E A t J)}
    (hf : f.comp (origin E' A t' I) = origin E A t J) :
    IsRatio (L.pull f) (M.pull f) (Units.map f.val.toMonoidHom r) :=
  h.pull' (g := .id _) hf

end IsRatio

namespace Rel

lemma isRatio (h : Rel L M) : IsRatio L M (ratio L M) := by
  unfold ratio
  rw [dite_eq_left h]
  exact h.choose_spec

lemma isSection (h : Rel L M) : (M - L).Section ↑(ratio L M) := h.isRatio.isSection

lemma origin_one (h : Rel L M) : (origin E A t J).val ↑(ratio L M) = 1 :=
  h.isRatio.origin_one

def iso (h : Rel L M) : L.Iso M := h.isRatio.iso

lemma iso_val (h : Rel L M) : h.iso.val = ↑(ratio L M) := rfl

lemma transport (h : Rel L M) {x : Val (stage E A t J)}
    (hx : L.Section x) : M.Section (↑(ratio L M) * x) :=
  h.isRatio.transport hx

@[refl] lemma refl (L : Line (stage E A t J)) : Rel L L := (IsRatio.refl L).rel

lemma of_eq (h : L = M) : Rel L M := h ▸ refl _

lemma symm (h : Rel L M) : Rel M L := h.isRatio.symm.rel

lemma trans (h : Rel L M) (h' : Rel M N) : Rel L N :=
  (h.isRatio.trans h'.isRatio).rel

lemma congr_diff (h : Rel L M) (e : M' - L' = M - L) : Rel L' M' :=
  (h.isRatio.congr_diff e).rel

lemma add (h : Rel L M) (h' : Rel L' M') : Rel (L + L') (M + M') :=
  (h.isRatio.add h'.isRatio).rel

lemma neg (h : Rel L M) : Rel (-L) (-M) := h.isRatio.neg.rel

lemma sub (h : Rel L M) (h' : Rel L' M') : Rel (L - L') (M - M') :=
  (h.isRatio.sub h'.isRatio).rel

lemma nsmul (h : Rel L M) (n : ℕ) : Rel (n • L) (n • M) := (h.isRatio.nsmul n).rel
lemma zsmul (h : Rel L M) (n : ℤ) : Rel (n • L) (n • M) := (h.isRatio.zsmul n).rel

lemma sum {S : Finset ι} {L M : ι → Line (stage E A t J)}
    (h : ∀ i ∈ S, Rel (L i) (M i)) :
    Rel (∑ i ∈ S, L i) (∑ i ∈ S, M i) :=
  (IsRatio.sum (r := fun i => ratio (L i) (M i)) fun i hi => (h i hi).isRatio).rel

lemma pull' (h : Rel L M) {f : Hom (stage E' B t' I) (stage E A t J)}
    {g : Hom (Spec B) (Spec A)}
    (hf : f.comp (origin E' B t' I) = (origin E A t J).comp g) :
    Rel (L.pull f) (M.pull f) :=
  (h.isRatio.pull' hf).rel

lemma pull (h : Rel L M) {f : Hom (stage E' A t' I) (stage E A t J)}
    (hf : f.comp (origin E' A t' I) = origin E A t J) :
    Rel (L.pull f) (M.pull f) :=
  (h.isRatio.pull hf).rel

end Rel

/-- When the lines agree at the origin, any isomorphism can be
normalized to a ratio. -/
lemma IsRatio.of_iso (e : L.Iso M)
    (h : L.pull (origin E A t J) = M.pull (origin E A t J)) :
    IsRatio L M (e.unit *
      Units.map (((origin E A t J).comp (base E A t J)).val.toMonoidHom) e.unit⁻¹) := by
  constructor
  · have h₀ := (e.symm.pull (origin E A t J)).isSection'
    have z : L.pull (origin E A t J) - M.pull (origin E A t J) = 0 := sub_eq_zero.mpr h
    -- Value is independent of the line dependency.
    change Line.Section _ ((origin E A t J).val ↑(e.unit⁻¹)) at h₀
    rw [z] at h₀
    have h₁ := e.isSection'.mul (h₀.pull (base E A t J))
    rw [Line.zero_pull, add_zero] at h₁
    exact h₁
  · change (origin E A t J).val (↑e.unit * _) = 1
    rw [map_mul]
    change (origin E A t J).val ↑e.unit * (origin E A t J).val ↑(e.unit⁻¹) = 1
    rw [← map_mul, Units.mul_inv, map_one]

lemma Rel.of_iso (e : L.Iso M)
    (h : L.pull (origin E A t J) = M.pull (origin E A t J)) :
    Rel L M :=
  (IsRatio.of_iso e h).rel

/-! ## Uniqueness and calculations -/

variable [RegAPI]

section
variable [Smooth E A]

lemma IsRatio.eq_one (h : IsRatio L L r) : r = 1 := by
  have h₀ := h.isSection
  rw [sub_self, Line.zero_section_iff] at h₀
  let f : O (stage E A t J) := ⟨↑r, h₀⟩
  have : f = 1 := by
    apply RegAPI.origin_injective
    rw [map_one]
    exact O.ext h.origin_one
  exact Units.ext (congrArg O.val this)

lemma IsRatio.unique (h : IsRatio L M r) (h' : IsRatio L M s) : r = s :=
  (inv_mul_eq_one.mp (h.trans h'.symm).eq_one).symm

lemma IsRatio.eq_ratio (h : IsRatio L M r) : r = ratio L M :=
  h.unique h.rel.isRatio

lemma ratio_self (L : Line (stage E A t J)) : ratio L L = 1 :=
  (IsRatio.refl L).eq_ratio.symm

lemma ratio_symm (h : Rel L M) : ratio M L = (ratio L M)⁻¹ :=
  h.isRatio.symm.eq_ratio.symm

lemma ratio_trans (h : Rel L M) (h' : Rel M N) :
    ratio L N = ratio M N * ratio L M :=
  (h.isRatio.trans h'.isRatio).eq_ratio.symm

lemma ratio_congr_diff (h : Rel L M) (e : M' - L' = M - L) :
    ratio L' M' = ratio L M :=
  (h.isRatio.congr_diff e).eq_ratio.symm

lemma ratio_add (h : Rel L M) (h' : Rel L' M') :
    ratio (L + L') (M + M') = ratio L M * ratio L' M' :=
  (h.isRatio.add h'.isRatio).eq_ratio.symm

lemma ratio_neg (h : Rel L M) :
    ratio (-L) (-M) = (ratio L M)⁻¹ :=
  h.isRatio.neg.eq_ratio.symm

lemma ratio_sub (h : Rel L M) (h' : Rel L' M') :
    ratio (L - L') (M - M') = ratio L M / ratio L' M' :=
  (h.isRatio.sub h'.isRatio).eq_ratio.symm

lemma ratio_nsmul (h : Rel L M) (n : ℕ) :
    ratio (n • L) (n • M) = ratio L M ^ n :=
  (h.isRatio.nsmul n).eq_ratio.symm

lemma ratio_zsmul (h : Rel L M) (n : ℤ) :
    ratio (n • L) (n • M) = ratio L M ^ n :=
  (h.isRatio.zsmul n).eq_ratio.symm

lemma ratio_sum {S : Finset ι} {L M : ι → Line (stage E A t J)}
    (h : ∀ i ∈ S, Rel (L i) (M i)) :
    ratio (∑ i ∈ S, L i) (∑ i ∈ S, M i) = ∏ i ∈ S, ratio (L i) (M i) :=
  (IsRatio.sum (r := fun i => ratio (L i) (M i)) fun i hi =>
    (h i hi).isRatio).eq_ratio.symm

end

lemma ratio_pull' [Smooth E' B] (h : Rel L M)
    {f : Hom (stage E' B t' I) (stage E A t J)}
    {g : Hom (Spec B) (Spec A)}
    (hf : f.comp (origin E' B t' I) = (origin E A t J).comp g) :
    ratio (L.pull f) (M.pull f) = Units.map f.val.toMonoidHom (ratio L M) :=
  (h.isRatio.pull' hf).eq_ratio.symm

lemma ratio_pull [Smooth E' A] (h : Rel L M)
    {f : Hom (stage E' A t' I) (stage E A t J)}
    (hf : f.comp (origin E' A t' I) = origin E A t J) :
    ratio (L.pull f) (M.pull f) = Units.map f.val.toMonoidHom (ratio L M) :=
  (h.isRatio.pull hf).eq_ratio.symm

end

end OAI.NumberTheory.BSD.AG.stage
