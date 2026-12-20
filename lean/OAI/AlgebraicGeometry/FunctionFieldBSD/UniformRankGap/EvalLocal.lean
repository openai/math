module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Generated
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OAI.NumberTheory.Transcendence.Geo.QC.Scalar
import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.SplitAt
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom

/-! # Evaluation tested at a rational stalk -/

noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Function IsLocalRing OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.ModSh

variable {k : Type} [Field k] {X : Scheme.{0}} {ι : Type} [Fintype ι]

variable [IsAlgClosed k] (π : X ⟶ Sp k) [LocallyOfFiniteType π]

public local instance _root_.OAI.AlgebraicGeometry.FunctionFieldBSD.Gamma3.instLoc (x : X) : IsLocalRing (X.𝒪 x) :=
  inferInstanceAs (IsLocalRing (X.Os x))

/-- Lifting residue coefficients to scalars. -/
public lemma _root_.AlgebraicGeometry.Scheme.Hom.exists_scalar_lift
    {x : X} (hx : IsClosed {x}) (a : X.𝒪 x) :
    ∃ b : k, a - π.spStalk x b ∈ maximalIdeal _ := by
  obtain ⟨⟨p,hp⟩,rfl⟩ := π.exists_geom_of_closed (Sp.pt (RingHom.id k)) hx
  refine ⟨p.evalOs a, fun hu => ?_⟩
  have lift (b : k) : p.evalOs (π.spStalk p.support b) = b := by
    change p.eval (π.spCoord b) = _
    rw [Scheme.Hom.eval_spCoord, hp]
    simp
  have hm := hu.map p.evalOs
  rw [map_sub, lift, sub_self] at hm
  exact not_isUnit_zero hm

/-- Split locus at closed points via relations among evaluations. -/
public lemma fromFree_split_iff {M : X.Mod} {x : X}
    (hx : IsClosed {x}) (hm : M.VBAt x) (v : ι → M.Sections) :
    (∃ u, u ∘ₗ fromFree v x = LinearMap.id) ↔
      ∀ c : ι → k, (∑ j, π.spStalk x (c j) • v j x ())
        ∈ maximalIdeal (X.𝒪 x) • (⊤ : Submodule (X.𝒪 x) (M x)) →
        c = 0 := by
  have := hm.finite
  have := hm.free
  rw [fromFree_stalk]
  exact split_linearCombination_iff _ (π.exists_scalar_lift hx) _

end OAI.NumberTheory.Transcendence.ModSh
