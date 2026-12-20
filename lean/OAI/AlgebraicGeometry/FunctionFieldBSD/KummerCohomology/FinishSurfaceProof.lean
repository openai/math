module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Finish
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.SurfaceBr
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.SurfaceStrong
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.HOne
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.FiniteField
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-!
# The surface theorem
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

variable [SurfaceStrong] [HOne] [HS.{0}] [Descent] [OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness]

lemma conclusion_surface {k Ω : Type} [Field k] [Finite k]
    [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω]
    {Y : SchFT k} [Smooth Y.π] [IsProjective Y.π] (dim : Order.krullDim Y.X ≤ 2)
    {X : SchFT Ω} (c : Geo Y X)
    {ℓ : ℕ} [Fact ℓ.Prime] (h : (ℓ : k) ≠ 0) : Conclusion c h := by
  have : Smooth X.π := MorphismProperty.of_isPullback c.pb inferInstance
  have : IsProjective X.π := MorphismProperty.of_isPullback c.pb inferInstance
  have := IsProjective.isProper X.π
  have d : Order.krullDim X.X ≤ Order.krullDim Y.X := by
    rw [← Scheme.topologicalKrullDim_eq, ← Scheme.topologicalKrullDim_eq,
      X.π.dim_eq_iSup_rdim, Y.π.dim_eq_iSup_rdim]
    exact iSup_le fun x => le_iSup_of_le (c.hom x)
      (by rw [Scheme.Hom.rdim_baseChange c.pb])
  apply of_adequate
  intro _ _ p _ _ ne h'
  exact ⟨SurfaceStrong.tate _ _ ne _ (d.trans dim), HOne.fixed_mu _ _ h'⟩

public instance : FinishSurface where
  theoremB _ _ _ _ _ _ d _ _ _ _ _ c _ _ h := (conclusion_surface d c h).cycleQ

public instance : SurfaceBr where
  finite {k} _ _ {Y} s _ _ dim ℓ _ h := by
    have := IsProjective.isProper s
    have : IsSFT s := {}
    let V : SchFT k := ⟨Y,s⟩
    have : Smooth V.π := ‹Smooth s›
    have : IsProjective V.π := ‹IsProjective s›
    exact (conclusion_surface (Y := V) dim
      (V.cart (Sp.map (algebraMap k (AlgebraicClosure k)))) h).br

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
