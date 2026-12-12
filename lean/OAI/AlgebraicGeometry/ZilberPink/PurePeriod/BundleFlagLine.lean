module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.LineRepresentation
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Bundle

/-!
# The FlagLine line bundle

The extended filtration is constant in our discontinuous trivialization.
We use this for FlagLine lines: a value of the line at any point of the
compactification is identified with a scalar.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

open Spec
namespace FlagLine
variable {s : PureDomain} (L : FlagLine s)

/-- Generator (ray) in frame A, corresponding to scalar value 1. -/
def ray (A : Mat s.n) := L.R A⁻¹ *ᵥ L.baseGenerator

lemma ray_ne {A} (h : IsUnit A) : L.ray A ≠ 0 := by
  intro h0
  apply L.baseGenerator_ne
  apply mulVec_injective_of_isUnit (L.unit (mat_inv_unit h))
  rw [mulVec_zero]; exact h0

lemma carry {A} (h : IsUnit A) (c : ℂ) :
    L.R A *ᵥ c • L.ray A = c • L.baseGenerator := by
  rw [ray,mulVec_smul,mulVec_mulVec,← map_mul,mat_mul_inv h,map_one,one_mulVec]

lemma pass {A} (h : IsUnit A) (B : Mat s.n) (c : ℂ) :
    L.R (B⁻¹ * A) *ᵥ c • L.ray A = c • L.ray B := by
  rw [map_mul,← mulVec_mulVec,L.carry h,mulVec_smul,ray]

end FlagLine

open AG
namespace SNCModel
variable {s : PureDomain} {V : PeriodQuotient s} {C : SNCModel V} {x : C.T}
variable {L : FlagLine s} {v w : C.T → ℂ} {e : C.T → Mat s.n}

/-- FlagLine section. -/
def HL (C : SNCModel V) (L : FlagLine s) (v : C.T → ℂ) (x : C.T) : Prop :=
  ∀ ⦃e⦄, C.Frame e x → HolAt (fun y => v y • L.ray (e y)) x

lemma Frame.hl (he : C.Frame e x) (h : HolAt (fun y => v y • L.ray (e y)) x) :
    C.HL L v x :=
  fun _ hf => (((L.hol _).comp (hf.ratio he)).lit_mulVec h).congr
    (he.eventually.mono fun _ hy => L.pass hy.unit _ _)

namespace HL

lemma eventually (h : C.HL L v x) : ∀ᶠ y in 𝓝 x, C.HL L v y :=
  ((C.frame_origin x).eventually.and (h (C.frame_origin x)).eventually).mono
    fun _ hy => hy.1.hl hy.2

lemma congr (h : C.HL L v x) (eq : v =ᶠ[𝓝 x] w) : C.HL L w x :=
  fun _ he => (h he).congr (eq.mono fun _ h => by simp only [h])

lemma zero : C.HL L (fun _ => 0) x := fun _ _ => by
  simp only [zero_smul]
  exact regAt_const

lemma add (hv : C.HL L v x) (hw : C.HL L w x) : C.HL L (fun y => v y + w y) x :=
  fun _ he => by
    simp only [add_smul]
    exact (hv he).add (hw he)

lemma mul (hv : C.HL L v x) (hw : HolAt w x) : C.HL L (fun y => w y * v y) x :=
  fun _ he => by
    simp only [mul_smul]
    exact hw.smul (hv he)

lemma eventually_ne (hv : C.HL L v x) (h : v x ≠ 0) : ∀ᶠ y in 𝓝 x, v y ≠ 0 :=
  ((hv (C.frame_origin x)).continuousAt.eventually_ne
    (smul_ne_zero h (L.ray_ne (C.frame_origin x).unit))).mono
    fun _ hy e => hy (by rw [e,zero_smul])

lemma ratio (hv : C.HL L v x) (hw : C.HL L w x) (h : w x ≠ 0) :
    HolAt (fun y => v y / w y) x := by
  have a := (hv (C.frame_origin x)).lit_clm L.baseFunctional
  have b := (hw (C.frame_origin x)).lit_clm L.baseFunctional
  simp only [map_smul,smul_eq_mul] at a b
  have n : w x * L.baseFunctional (L.ray (C.origin x x)) ≠ 0 := by
    simpa [C.origin_self,FlagLine.ray,L.baseFunctional_baseGenerator] using h
  exact (a.div b n).congr ((b.continuousAt.eventually_ne n).mono
    fun _ hy => mul_div_mul_right _ _ (right_ne_zero_of_mul hy))

end HL

section
variable (C L)

lemma lit_bulb {m} (hm : C.AdaptedBoundaryFrame m x) :
    ∀ᶠ d in C.above x, ∀ w, L.R (m d) *ᵥ w ∈ L.line d ↔ w ∈ L.line s.o := by
  filter_upwards [hm.lit,hm.unit] with d hd hu w
  rw [FlagLine.line,← hd]
  exact L.mem_move_iff (s.color _) hu

lemma origin_baseGenerator (x : C.T) :
    ∀ᶠ y in 𝓝 x, L.R (C.origin x y) *ᵥ L.baseGenerator ∈ L.line s.o := by
  filter_upwards [(C.frame_origin x).eventually,(C.lit_origin x).eventually] with y hf hy
  have cont : Continuous (fun A => L.R A *ᵥ L.baseGenerator) := by
    have := L.morph.continuous
    fun_prop
  apply (L.line s.o).closed_of_finiteDimensional.mem_of_tendsto
    ((cont.tendsto _).comp hf.tendsto)
  filter_upwards [C.lit_bulb L (C.anchor_spec y), C.lit_bulb L hy, (C.boundaryFrame_anchor y).unit]
    with d a b u
  simp only [Function.comp_apply]
  apply (a _).mp
  rw [mulVec_mulVec,← map_mul,mir u,b]
  exact L.baseGenerator_mem

/-- Standard holomorphic generator of the line at x. -/
def lineTransition (x y : C.T) := L.baseFunctional (L.R (C.origin x y) *ᵥ L.baseGenerator)

lemma lineTransition_self (x) : C.lineTransition L x x = 1 := by
  rw [lineTransition,C.origin_self,map_one,one_mulVec,L.baseFunctional_baseGenerator]

lemma lineTransition_ray (x) :
    ∀ᶠ y in 𝓝 x, C.lineTransition L x y • L.ray (C.origin x y) = L.baseGenerator := by
  filter_upwards [C.origin_baseGenerator L x,(C.frame_origin x).eventually] with y hy hf
  rw [FlagLine.ray,← mulVec_smul,lineTransition,L.baseFunctional_smul_baseGenerator hy,
    mulVec_mulVec,← map_mul,mat_inv_mul hf.unit,map_one,one_mulVec]

lemma hl_lineTransition (x : C.T) : C.HL L (C.lineTransition L x) x :=
  (C.frame_origin x).hl (regAt_const.congr ((C.lineTransition_ray L x).mono fun _ h => h.symm))

lemma lineTransition_ne (x) : C.lineTransition L x x ≠ 0 := by rw [C.lineTransition_self]; exact one_ne_zero

end
end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
