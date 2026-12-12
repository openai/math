module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.RegularFrame
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.BundleSection
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.LineGeneration
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Eval

/-!
# Algebraic frame existence
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

open Spec AG
namespace SNCModel
variable {s : PureDomain} {V : PeriodQuotient s} {C : SNCModel V} {x : C.T}

private lemma twisted_seed (C : SNCModel V) (h : SeparatingForms s V.Γ) :
    ∃ d, ∃ w ∈ C.VO d, w ≠ 0 := by
  obtain ⟨L,v,⟨x,hx⟩,hv⟩ := seed h C
  obtain ⟨d,hd⟩ := (C.minus L).exists
  obtain ⟨t,ht,hn⟩ := hd x
  refine ⟨d,fun y => t y • v y,fun y i hi => ?_, fun e => smul_ne_zero hn hx (congrFun e x)⟩
  apply ((hv y).smul (ht y hi)).congr
  filter_upwards [(C.hl_lineTransition L y).eventually_ne (C.lineTransition_ne L y)] with z hz
  dsimp only [strip]
  rw [← mul_smul, ← mul_smul,div_mul_eq_mul_div,mul_assoc (t z),
    mul_inv_cancel₀ hz,mul_one,div_eq_mul_inv,mul_comm (t z)]

lemma af_one (C : SNCModel V) (B : HasHeckeForms V) (x : C.T) :
    ∃ e, C.AF e x ∧ e x = 1 := by
  obtain ⟨_,_,hv,hn⟩ := twisted_seed C B.glow
  choose w hw h using fun j => eval_all B hv hn x ((1 : Mat s.n).col j)
  let e (y) : Mat s.n := .of fun i j => w j y i
  have eq : e x = 1 := by ext i j; exact congrFun (h j) i
  exact ⟨e, ⟨hw, by rw [eq]; exact isUnit_one⟩, eq⟩

lemma af (C : SNCModel V) (B : HasHeckeForms V) (x : C.T) :
    ∃ e, C.AF e x :=
  let ⟨_,h,_⟩ := C.af_one B x
  ⟨_,h⟩

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
