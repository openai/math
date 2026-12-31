module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.ClaimThrifty.Savers
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.MotionLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.MotionKit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Float

/-!
# Claim thrift from liquidity

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture _root_.Filter _root_.Topology

set_option backward.isDefEq.lazyProjDelta false

open Supply Emission Windrose Pair Lab

private lemma economical [Price.InitialAPI]
    {B : Face} {v : B.cone.Venue} {d} {χ} (h : Liquid v d χ) (r : ℂ → ℝ)
    (b : ∀ z, |r z| ≤ ‖z‖) :
    Thrift v.P (d/2) (r ∘ χ) := by
  obtain ⟨bench,z,hz,L,pos,pay⟩ := h
  refine thrift_of_dyadic_fare bench (isCompact_singleton (x := z)) pos
    (Eventually.of_forall fun n => ⟨z,rfl,B.cone.tube_subset_ctube
      (scale_in hz (by positivity)),fun X => (b _).trans ?_⟩)
  simpa using pay (2^n) (by positivity) X

open scoped MotionKit

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g}

lemma claim_proof [MotionKit] (law : ∀ x : Estate W.street, x.PayrollLaw) :
    ClaimThrifty W := by
  intro h x o c cx nx m i j k valid full trial z
  have aux : ∃ s, Fresh (m.a.box m.b) s := by
    obtain ⟨s,g⟩ := exists_fresh valid.short
    exact ⟨s,g.short,g.slot,g.disjoint⟩
  have e := liquid (law x) h cx nx c valid.right.fresh full valid.plain aux
    trial.lot.extensions.1 trial.front z
  exact ⟨economical e _ Complex.abs_re_le_norm,economical e _ Complex.abs_im_le_norm⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
