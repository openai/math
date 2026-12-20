module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.BoundedGerbeExponent.PushLaw
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.SheafPush
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.BasedRank

/-!
# Supplying the push law from TB push
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Synthesis



open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

lemma isBase_iff {X Y : Scheme.{0}} {f : X ⟶ Y} {D : Type} [Fintype D]
    {b : D → X.R0} : IsBase f b ↔ f.r0.Based b := by
  unfold IsBase unbase RingHom.Based
  simp only [mul_comm]

instance [EtIntegralBC.{0}] [EtIntegralBC.{1}] : PushLaw where
  base {X Y} _ f _ _ D _ hr := by
    obtain ⟨_,h⟩ := f.exists_based_r0 hr
    let := f.r0.toAlgebra
    obtain ⟨c,_⟩ := (f.r0.based_iff _).mp h
    exact ⟨_, isBase_iff.mpr ((f.r0.based_iff _).mpr
      ⟨c.reindex (Fintype.equivFin D).symm, rfl⟩)⟩
  push {X Y} _ f _ _ _ _ _ _ _ _ _ b hb E he :=
    let h := isBase_iff.mp hb
    ⟨E.push f b, ⟨(E.isPush h).neutral_iff.mpr he, ⟨he.pushSheaf h⟩⟩,
      fun L _ ↦ Scheme.TB.reg_twist_push h L⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Synthesis
