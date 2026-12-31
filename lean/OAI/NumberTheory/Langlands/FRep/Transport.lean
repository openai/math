module

public import OAI.NumberTheory.Langlands.ModelsAPI
import OAI.NumberTheory.Langlands.FRep.ScalarSimple
import OAI.ArithmeticGeometry.Langlands.PEmbeddingSurjective
public import OAI.NumberTheory.Langlands.Place.Map

/-!
# Transport of companion models

The matrix model assertions on generic fibres. Also enlargement and
absolute irreducibility assertions in the models theorem.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open ArithmeticGeometry.Langlands

variable [PeriodRings] {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X : FRep (QpBar p) (AbsGal F)} {j : AlgClosure ℚ →+* QpBar p}
  {E E' : IntermediateField ℚ (AlgClosure ℚ)}

/-- Representation on the generic fibre. -/
def MatrixModel.generic {K : Type} [NormedField K] {σ : E →+* K} (M : X.MatrixModel j E σ) :
    FRep K (AbsGal F) :=
  ofMatrix M.matrices

theorem MatrixModel.generic_iso [_root_.OAI.NumberTheory.Langlands.GaloisReciprocity.CompanionsTheorem]
    {K : Type} [NormedField K] {σ : E →+* K} (M : X.MatrixModel j E σ)
    {q : ℕ} [Fact q.Prime] (τ : K →+* QpBar q) (hτ : Continuous τ)
    (j' : AlgClosure ℚ →+* QpBar q) (hj : ∀ x : E, τ (σ x) = j' x)
    {Y : FRep (QpBar q) (AbsGal F)} (hY : X.Companions j Y j') :
    (M.generic.map τ).Iso Y :=
  (map_ofMatrix_iso ..).trans ((M.compatible τ hτ j' hj).unique hY)

omit [PeriodRings] in
theorem extend_coeff {K : Type} [Field K] [IsAlgClosed K] (σ : E →+* K) :
    ∃ j : AlgClosure ℚ →+* K, ∀ x : E, σ x = j x := by
  let := σ.toAlgebra
  let f : AlgClosure ℚ →ₐ[E] K := IsAlgClosed.lift
  exact ⟨f.toRingHom, fun x => (f.commutes x).symm⟩

omit [PeriodRings] in
private theorem abs_simple {k L G : Type} [Field k] [Field L] [Group G] [IsAlgClosed L]
    (V : FRep k G) (τ : k →+* L) (h : (V.map τ).Simple) :
    (V.map (algebraMap k (AlgebraicClosure k))).Simple := by
  let := τ.toAlgebra
  let f : AlgebraicClosure k →ₐ[k] L := IsAlgClosed.lift
  apply Simple.of_map (σ := f.toRingHom)
  apply (V.map_map ..).simple.mpr
  rwa [show f.toRingHom.comp (algebraMap k _) = τ from RingHom.ext f.commutes]

variable [NumberField E] [NumberField E']

theorem MatrixModel.generic_absolute [_root_.OAI.NumberTheory.Langlands.GaloisReciprocity.CompanionsTheorem] (v : FinPlace E)
    (M : X.MatrixModel j E (algebraMap E v.Comp)) (hX : X.Simple) :
    (M.generic.map (algebraMap v.Comp (AlgebraicClosure v.Comp))).Simple := by
  obtain ⟨τ⟩ : Nonempty (PEmbedding (resChar v.Comp) v.Comp) := PEmbedding.nonempty_iff.mpr rfl
  obtain ⟨s,hs⟩ := extend_coeff (τ.1.comp (algebraMap E v.Comp))
  apply abs_simple _ τ.1
  exact (map_ofMatrix_iso ..).simple.mpr ((M.compatible τ.1 τ.2.continuous s hs).simple.mp hX)

def ModelFamily.map (M : X.ModelFamily j E) (h : E ≤ E') : X.ModelFamily j E' := fun w =>
  let f := (IntermediateField.inclusion h).toRingHom
  let v := w.restrict f
  have hw : w.toPlace.restrict f = v.toPlace := by simp [v]
  (M v).map h _ _ (Place.isometry_map f hw) (Place.map_algebraMap f hw)

variable [LocalWDData]

omit [PeriodRings] [NumberField E] [NumberField E'] in
theorem PolynomialsOver.mono (hp : X.PolynomialsOver j E) (h : E ≤ E') :
    X.PolynomialsOver j E' where
  good v hv i := by
    obtain ⟨x,hx,r⟩ := hp.good v hv i
    exact ⟨x,h hx,r⟩
  wd v g i := by
    obtain ⟨x,hx,r⟩ := hp.wd v g i
    exact ⟨x,h hx,r⟩

theorem Modeled.mono (hm : X.Modeled j E) (h : E ≤ E') : X.Modeled j E' where
  polynomials := hm.polynomials.mono h
  constituent s hx := (hm.constituent s hx).mono h
  models := hm.models.map fun M => M.map h

end OAI.NumberTheory.Langlands.FRep
