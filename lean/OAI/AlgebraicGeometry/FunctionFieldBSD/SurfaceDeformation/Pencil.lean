module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Interpolate
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Projection
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Base
public import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace Deformation

open Plane BFlag

variable {k : Type} [Field k] {d : ℕ}

theorem pencil [Spectral] (A Z : EndData k d) :
    ∃ (B : Base k) (φ σ : B.Place) (M : Family B.S d), φ.point ≠ σ.point ∧
      M.Contains φ.o A.U ∧ M.Contains σ.o Z.U := by
  let s : SideLine (Sp k) ⟶ Sp k := prod.fst
  have irr : IrreducibleSpace (SideLine (Sp k)) := by
    have := A.U.cover.side.surjective A.U.pos
    exact (side A.U.p).surjective.irreducibleSpace (side A.U.p).continuous
  let B : Base k := {
    S := SideLine (Sp k)
    β := s
    smooth := inferInstance
    integral := s.isIntegral_of_smooth
    dim := dim_side k
    projective := inferInstance }
  let b : Bool → Side := fun i => cond i .Y .W
  let o i := (b i).origin (Sp k)
  have w (i) : o i ≫ s = 𝟙 _ := prod.lift_fst ..
  let z j := (line (Sp k)).rawMap ((F (Sp k)).axis (b j).other)
  have hz (j) : ((line (Sp k)).lineMap (F (Sp k)).H).Reg (z j) :=
    ((F _).reg_axis _).pull _
  have e (i j) : (o i).rawMap (z j) = if i = j then 1 else 0 := by
    rw [show z j = _ from rfl, ← raw_comp]
    change (corner (Sp k) (b i)).rawMap _ = _
    split
    · subst j; exact corner_other ..
    · cases i <;> cases j <;> first | contradiction | exact corner_axis ..

  obtain ⟨M,h⟩ := interpolate s o w z hz e (fun i => cond i A Z)
  let pt (i) : B.Place := ⟨o i, w i⟩
  refine ⟨B,pt true,pt false,M,?_,h true,h false⟩
  have he (i) : IsUnit (z true (pt i).point) ↔ i = true := by
    let x : Sp k := IsLocalRing.closedPoint k
    change IsUnit (z true (o i x)) ↔ _
    rw [← isUnit_map_iff ((o i).mapOs x), ← Scheme.Hom.rawMap_apply, e]
    cases i <;> simp
  intro eq
  have := (he true).mpr rfl
  rw [eq] at this
  cases (he false).mp this

end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
