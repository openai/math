module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Subfield

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.OverlapAlg

/-!
# The aperture over embeddings

Re-index the contact sum over labels in a subfield. Distinct-point
formula and convergence.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open _root_.MeasureTheory

abbrev LabelPoint (L : LField) := Multiplicative ℝ × (L →+* AlgClosure ℚ)

variable {L : LField} {F : GField} (l : L ≤ F.toLField)

def labelPoint (x : TimeGroup F.G) : LabelPoint L := (x.1, fieldLabel l x.2)

def liftPoint (z : LabelPoint L) : TimeGroup F.G := (z.1, (fieldLabel_surjective l z.2).choose)

theorem labelPoint_lift (z : LabelPoint L) : labelPoint l (liftPoint l z) = z :=
  Prod.ext rfl (fieldLabel_surjective l z.2).choose_spec

local notation "S" => fixer (LField.incl l)

private def act (z : LabelPoint L) (s : S) : TimeGroup F.G := (z.1, s * (liftPoint l z).2)

private lemma label_act (z : LabelPoint L) (s : S) : labelPoint l (act l z s) = z :=
  Eq.trans (b := labelPoint l (liftPoint l z)) (Prod.ext rfl ((fieldLabel_eq l ..).mpr (by
    rw [mem_pool]
    change (s:F.G) * (liftPoint l z).2 * (liftPoint l z).2⁻¹ ∈ S
    rw [mul_inv_cancel_right]
    exact s.2))) (labelPoint_lift l z)

private lemma bijective : Function.Bijective (fun p : LabelPoint L × S => act l p.1 p.2) := by
  constructor
  · rintro ⟨z,s⟩ ⟨z',s'⟩ (e : act l z s = act l z' s')
    have h := congrArg (labelPoint l) e
    rw [label_act, label_act] at h
    subst z'
    refine Prod.ext rfl (Subtype.ext (mul_right_cancel (b := (liftPoint l z).2) ?_))
    exact congrArg Prod.snd e
  intro x
  let z := labelPoint l x
  have h := (fieldLabel_eq l x.2 (liftPoint l z).2).mp
    (congrArg Prod.snd (labelPoint_lift l z).symm)
  exact ⟨(z,⟨_,h⟩), Prod.ext rfl (inv_mul_cancel_right x.2 _)⟩

variable (v : FinPlace F)

/-- The inner summand over points, computed using any lift. -/
def labelTerm (b : Profile F.G) (x : TimeGroup F.G) (z : LabelPoint L) : ℝ :=
  b (liftPoint l z) * poolContact v S x (liftPoint l z)

variable {b : Profile F.G}

/-- Independence of representatives for both arguments. -/
lemma labelTerm_eq
    (hb : ∀ x y, labelPoint l x = labelPoint l y → b x = b y)
    {x x' y} (hx : labelPoint l x = labelPoint l x') :
    labelTerm l v b x (labelPoint l y) = b y * poolContact v S x' y := by
  have hy := labelPoint_lift l (labelPoint l y)
  rw [labelTerm,hb _ _ hy]
  congr 1
  have e := congrArg Prod.fst hx
  exact poolContact_congr _ _ e rfl
    ((fieldLabel_eq l ..).mp (congrArg Prod.snd hx))
    ((fieldLabel_eq l ..).mp (congrArg Prod.snd hy))

private lemma hasSum_term (hb : ∀ x y, labelPoint l x = labelPoint l y → b x = b y)
    (x : TimeGroup F.G) :
    HasSum (labelTerm l v b x) (potential v b x) := by
  have h : HasSum (fun p : LabelPoint L × S => b (act l p.1 p.2) * contact v x (act l p.1 p.2))
      (potential v b x) :=
    ((Equiv.ofBijective _ (bijective l)).hasSum_iff
      (f := fun y => b y * contact v x y)).mpr (hasSum_potential v x b)
  apply h.prod_fiberwise
  intro z
  rw [labelTerm,poolContact, ← tsum_mul_left]
  refine (summable_of_hasFiniteSupport (Set.toFinite _)).hasSum.congr_fun fun s => ?_
  rw [hb _ _ ((label_act l z s).trans (labelPoint_lift l z).symm)]
  rfl

/-- Distinct-point formula over labels, for increments on disjoint supports. -/
theorem overlap_over_labels {a : Profile F.G}
    (hb : ∀ x y, labelPoint l x = labelPoint l y → b x = b y)
    (hd : ∀ x, a x = 0 ∨ b x = 0) :
    let terms := fun x (z : ↥({z | z ≠ labelPoint l x} : Set (LabelPoint L))) =>
      labelTerm l v b x z
    let cost := fun x => a x * ∑' z, terms x z
    let μ := TimeGroup.kappa F.G
    (∀ x, Summable (terms x)) ∧ Integrable cost μ ∧ overlap v a b = ∫ x, cost x ∂μ := by
  intro terms cost μ
  have h := hasSum_term l v hb
  refine ⟨fun x => (h x).summable.subtype _, ?_⟩
  suffices cost = fun x => a x * potential v b x by
    rw [this]
    exact ⟨integrable_overlap .., rfl⟩
  funext x
  unfold cost
  rcases hd x with h0|h0
  · rw [h0, zero_mul, zero_mul]
  rw [← (h x).tsum_eq]
  congr 1
  refine tsum_subtype_eq_of_support_subset (f := labelTerm l v b x) ?_
  rintro z hz rfl
  apply hz
  rw [labelTerm_eq l v hb rfl, h0, zero_mul]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
