module

public import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Shift
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.BC
import OAI.NumberTheory.Langlands.AG.FiniteType
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.HRTransfer
import OAI.NumberTheory.Langlands.AG.DimensionExtension
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.ComponentCover

/-!
# HR via geometric extension
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

open _root_.CategoryTheory AG Space AlgebraicGeometry.Langlands.EtaleTheory HTheory

set_option autoImplicit false

open Function

attribute [local instance] etaleCohomology

variable {K L : Type} [Field K] [Field L] {φ : K →+* L}
    {X : Over (spec K)} {Y : Over (spec L)}

lemma sp_change (hx : SP X) (a : Change φ X Y) : SP Y :=
  ⟨hx.smooth.base a.sq,hx.proper.base a.sq⟩

lemma dim_change (hx : SP X) (a : Change φ X Y) :
    dim Y.left = dim X.left := by
  simpa using hx.smooth.locallyFinitePresentation.locallyFiniteType.locallyFiniteExpansion.extension_dimSet
    (Field.toIsField (aff K)) (Field.toIsField (aff L)) a.sq Set.univ


variable [Concrete] [FiniteDimensionality] [Var.GeometricBC]
  [CharZero K] [IsAlgClosed K] [IsAlgClosed L]
  {ℓ : ℕ} [Fact ℓ.Prime]
  (v : Mu.Wheel (spec K) ℓ) (w : Mu.Wheel (spec L) ℓ)

lemma toc_bijective (hx : SP X) (a : Change φ X Y) (i) :
    Bijective (toc v w a i) :=
  Var.GeometricBC.bijective (X := hx.var) (Y := (sp_change hx a).var) ⟨_,a.sq⟩ ℓ i

variable [RAdic.WheelLaws]


include v w in
lemma connected_change (hx : SP X) (hc : ConnectedSpace X.left.Pt) (a : Change φ X Y) :
    ConnectedSpace Y.left.Pt := by
  have hv : (theory v).Basic := (RAdic.WheelLaws.laws v).basic
  have hw : (theory w).Basic := (RAdic.WheelLaws.laws w).basic
  apply hw.connected_reflect (sp_change hx a)
  have t := (toc_bijective v w hx a 0).comp (hv.connected hx hc)
  rwa [show _ ∘ _ = fun c => c • ((theory w).H Y).one from
    show toc v w a 0 ∘ (fun c => c • ((theory v).H X).one) = _ by ext; simp] at t

lemma hr_descend [Algebra ℚ_[ℓ] ℂ]
    (sh : Shift v w φ 1) (h : ((theory w).baseChange ℂ).HR) :
    ((theory v).baseChange ℂ).HR := by
  let a := Change.std φ
  refine h.transfer (Change.obj φ) (fun _ => Pic.pull (a _).top)
    (fun s => sp_change s (a _))
    (fun s hc e => ⟨connected_change v w s hc (a _),(dim_change s (a _)).trans e⟩)
    (fun p => p.change (a _))
    (fun _ => (toc v w (a _)).baseChange ℂ) ?_ ?_ ?_
  · intro X s i
    exact ((LinearEquiv.ofBijective _ (toc_bijective v w s (a X) i)).baseChange _ _ _ _).bijective
  · intro X s l
    rw [baseChange_c,baseChange_c,GAlg.Hom.baseChange_inc,sh (a X) s,one_smul]

  · intro X X' s t f
    refine ⟨(a X).map (a X') f, fun i x => ?_⟩
    induction x using GAlg.baseChange_induction with
    | inc =>
      rw [baseChange_pull_inc,GAlg.Hom.baseChange_inc,GAlg.Hom.baseChange_inc,baseChange_pull_inc]
      exact congrArg _ (toc_sq v w _ _ ((a X).map_top _ f) i _)
    | add _ _ h k => rw [map_add,map_add,map_add,map_add,h,k]
    | smul _ _ h => rw [map_smul,map_smul,map_smul,map_smul,h]

/-- Complex HR input. -/
def HRAPI : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] ℂ] (w : Mu.Wheel (spec ℂ) p),
    ((theory w).baseChange ℂ).HR

lemma Roots.hr {F : Type} [Field F] [NumberField F] [Algebra ℚ_[ℓ] ℂ]
    (r : Roots (AlgClosure F) ℓ) (hr : HRAPI) :
    ((theory r.wheel).baseChange ℂ).HR := by
  have : Algebra.IsAlgebraic ℚ (AlgClosure F) :=
    .trans _ F _
  let f : AlgClosure F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  exact hr_descend _ _ (shift_one r.wheel f.toRingHom) (hr ℓ _)

end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry
