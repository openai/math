module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.LineTwists
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.BundleForm
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.LineGeneration
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ProjectiveModelChow

/-!
# The section space of the FlagLine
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

variable (C) (L : FlagLine s)

def LSpace : Submodule ℂ (C.T → ℂ) where
  carrier := {v | ∀ x, C.HL L v x}
  zero_mem' _ := HL.zero
  add_mem' hv hw x := (hv x).add (hw x)
  smul_mem' _ _ hv x := (hv x).mul regAt_const

def formEquiv : C.LSpace L ≃ₗ[ℂ] L.formSpace V.Γ where
  toFun v := ⟨C.beam L v.val, beam_form v.property⟩
  map_add' _ _ := Subtype.ext (funext fun _ => C.beam_add ..)
  map_smul' _ _ := Subtype.ext (funext fun _ => C.beam_mul L rfl)
  invFun f := ⟨C.extendSection L f.val, C.hl_extendSection f.property⟩
  left_inv v := Subtype.ext (funext fun x => (v.property x).read .rfl)
  right_inv f := Subtype.ext (C.beam_extendSection f.property)

variable {C L} in
lemma LMinus.eventually_ne {d t} (ht : C.LMinus L d t) (h : t x ≠ 0) :
    ∀ᶠ y in 𝓝 x, t y ≠ 0 := by
  obtain ⟨i,hi⟩ := C.projModel.some x
  have : t x * C.lineTransition L x x / C.projModel.v x i ^ d ≠ 0 := by simp [C.lineTransition_self,h,hi]
  exact ((ht x hi).continuousAt.eventually_ne this).mono fun _ hy e =>
    hy (by simp [e])

lemma finite_multipliers :
    ∀ᶠ d in atTop, ∃ (I : Type) (_ : Fintype I) (t : I → C.T → ℂ),
      (∀ i, C.LMinus L d (t i)) ∧ ∀ x, ∃ i, t i x ≠ 0 := by
  filter_upwards [C.minus L] with d hd
  choose t ht hn using hd
  obtain ⟨S,_,cover⟩ := isCompact_univ.elim_nhds_subcover
    (fun x => {y | t x y ≠ 0}) fun x _ => (ht x).eventually_ne (hn x)
  exact ⟨↥S, inferInstance, fun i => t i, fun i => ht i, fun x => by
    obtain ⟨y,hy,h⟩ := mem_iUnion₂.mp (cover (mem_univ x))
    exact ⟨⟨y,hy⟩,h⟩⟩

lemma finite_lSpace : FiniteDimensional ℂ (C.LSpace L) := by
  obtain ⟨d,I,_,t,ht,hn⟩ := (C.finite_multipliers L).exists
  let f : C.LSpace L →ₗ[ℂ] I → C.projModel.H d :=
    LinearMap.pi fun i =>
    { toFun := fun v => ⟨_, (ht i).mul v.property⟩
      map_add' := fun _ _ => Subtype.ext (funext fun _ => mul_add ..)
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => mul_left_comm ..) }
  have := C.projModel.finite d
  apply FiniteDimensional.of_injective f
  intro v w e
  apply Subtype.ext
  funext x
  obtain ⟨i,hi⟩ := hn x
  exact mul_left_cancel₀ hi (congrFun (congrArg Subtype.val (congrFun e i)) x)

include C in
lemma finite_formSpace : FiniteDimensional ℂ (L.formSpace V.Γ) := by
  have := C.finite_lSpace L
  exact (C.formEquiv L).finiteDimensional

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
