module

public import OAI.NumberTheory.Langlands.AG.ChowFlat
public import OAI.NumberTheory.Langlands.AG.Duality
public import OAI.NumberTheory.Langlands.AG.SpaceBase

/-!
# Point class and fundamental class in Chow
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

variable (k : Type) [Field k]

/-- The unique point of `pt k`. -/
def basePt : (pt k).Pt :=
  point (X := pt k) (A := baseAlg k) () (show PrimeSpectrum k from ⊥)

variable [ChowBM k]

/-- The point class. -/
def ptClass : CH (pt k) :=
  cl _ (basePt k)

open Classical in
/-- Degree on the point. -/
def ptDeg : CH (pt k) →ₗ[ℚ] ℚ :=
  let l := LinearMap.toSpanSingleton ℚ _ (ptClass k)
  if h : Function.Bijective l then (LinearEquiv.ofBijective l h).symm.toLinearMap else 0

/-- Degree on a proper good space. -/
def chDeg {k : Type} [Field k] [ChowBM k] (X : Space k) : CH X →ₗ[ℚ] ℚ :=
  ptDeg k ∘ₗ push (toPt X)

variable [Biv (Space k)] [Good (pt k)]

/-- Chow point duality API. -/
class ChowPointAPI : Prop where
  duality : Duality (ptClass k) 0

lemma pt_duality [ChowPointAPI k] : Duality (ptClass k) 0 := ChowPointAPI.duality

variable {k}

/-- Operation over the point associated to a homology class. -/
def ofCH (X : Space k) : CH X →ₗ[ℚ] Op (toPt X) :=
  Op.fromClass (ptClass k) _

/-- Fundamental class (when flat orientation given). -/
def fundamental [Orientation k] (X : Space k) : CH X :=
  (flatOp (toPt X)).eval (ptClass k)

variable [ChowPointAPI k]
variable {X : Space k} [Good X] {d : ℕ}

lemma ofCH_eval (x : CH X) : (ofCH X x).eval (ptClass k) = x :=
  (pt_duality k).fromClass_eval _ _

lemma ofCH_degree {i : ℤ} {x : CH X} (hx : x ∈ grade X i) :
    (ofCH X x).HasDegree (-i) := by
  rw [← zero_sub]
  exact (pt_duality k).fromClass_degree _ hx

lemma ofCH_eval_pt (α : Op (toPt X)) :
    ofCH X (α.eval (ptClass k)) = α :=
  (pt_duality k).ext (ofCH_eval _)

lemma ofCH_fundamental [Orientation k] :
    ofCH X (fundamental X) = flatOp (toPt X) := ofCH_eval_pt _

omit [Good X] in
lemma fundamental_grade [Orientation k] [FlatBasic k] (h : BFlat (toPt X) d) :
    fundamental X ∈ grade X d := by
  simpa [fundamental] using h.degree.eval (pt_duality k).degree

lemma BSmooth.duality [Orientation k] [FlatAPI k] (h : BSmooth (toPt X) d) :
    Duality (fundamental X) d := by
  simpa [fundamental] using (pt_duality k).strong h.strong

end OAI.NumberTheory.Langlands.AG
