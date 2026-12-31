module

public import OAI.ArithmeticGeometry.Langlands.LAND.CertificateAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Catalog.Spans
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Gain
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Supply of measurements forcing certificates in all dimensions -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology Classical

namespace OAI.ArithmeticGeometry.Langlands.LAND

open NumberTheory.Langlands


open ArithmeticIntersections.Sep

def CertSupply [LMS.CompletionTheory.{0}] : Prop :=
  ∃ c : Catalog, FieldGain c.Open ∧
    ∀ {C : Ac.{0}} [Tensor C] [Rows C] [QLinear C] (S : LMS C),
      c.Won S → ∀ d : ℕ, Certified (EuclideanSpace ℝ (Fin d)) S

end OAI.ArithmeticGeometry.Langlands.LAND
