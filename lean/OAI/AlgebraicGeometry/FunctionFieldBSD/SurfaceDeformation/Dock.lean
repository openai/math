module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Paint
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Base

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace Deformation

variable {k : Type} [Field k] {d : ℕ} {B : Base k}

namespace Family

structure Dock (B : Base k) (M : Family B.S d) (P : Panel k d) where
  o : B.Place
  good : o.point ∈ M.ink.good
  i : P.X ⟶ M.X
  painted : M.Painted P.F i
  pb : IsPullback i P.π M.s o.o

variable {S : Scheme.{0}} (M : Family S d)

abbrev D := M.F.D 1
abbrev sD := M.F.ι 1 ≫ M.s

instance : IsProper M.s := M.cover.proper

lemma over : M.F.Over M.s d := M.cover.over M.two

instance : Flat M.s := M.over.flat

instance : IsProper M.sD := by unfold sD; infer_instance

instance : Flat M.sD := by
  have e : M.sD = Plane.side M.p ≫ prod.fst := (prod.lift_fst ..).symm
  have := M.cover.side.flat
  rw [e]; infer_instance

end Family

namespace Base.Place

instance closed (p : B.Place) : IsClosedImmersion p.o := by
  have : IsClosedImmersion (p.o ≫ B.β) := by rw [p.eq]; infer_instance
  exact IsClosedImmersion.of_comp p.o B.β

end Base.Place
end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
