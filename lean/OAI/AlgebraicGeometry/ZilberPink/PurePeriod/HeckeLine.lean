module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.FramePullback
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.BundleForm

/-!
# Hecke transport on FlagLine lines
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

open Spec AG
namespace SNCModel
variable {s : PureDomain} {U V : PeriodQuotient s} {S : SNCModel U} {C : SNCModel V} {g : s.G}

namespace ModelCorrespondence

variable (r : ModelCorrespondence S C g) {x : S.T}
variable (L : FlagLine s)

lemma trans_mem (x) : L.R (r.trans x) *ᵥ L.baseGenerator ∈ L.line s.o := by
  have cont : Continuous (fun A => L.R A *ᵥ L.baseGenerator) := by
    have := L.morph.continuous
    fun_prop
  apply (L.line s.o).closed_of_finiteDimensional.mem_of_tendsto
    ((cont.tendsto _).comp (r.limit x))
  filter_upwards [S.lit_bulb L (S.anchor_spec x),(S.boundaryFrame_anchor x).unit,
    (r.tendsto x).eventually (C.lit_bulb L (C.anchor_spec _))] with d h hu k
  rw [Function.comp_apply]
  apply (h _).mp
  rw [mulVec_mulVec, ← map_mul, mir hu]
  have h' : ∀ w, L.R (s.r g) *ᵥ w ∈ L.line (g • d) ↔ w ∈ L.line d := by
    intro
    rw [FlagLine.line,s.eqvt]
    exact L.mem_move_iff (s.color _) (s.runit _)
  rw [← h', mulVec_mulVec, ← map_mul, s.r_inv, mir (s.runit _)]
  exact (k _).mpr L.baseGenerator_mem

/-- Scalar of transport in discontinuous trivializations. -/
def lineFactor (x : S.T) :=
  L.baseFunctional (L.R (r.trans x) *ᵥ L.baseGenerator)

lemma lineFactor_baseGenerator (x) :
    r.lineFactor L x • L.baseGenerator = L.R (r.trans x) *ᵥ L.baseGenerator :=
  L.baseFunctional_smul_baseGenerator (r.trans_mem L x)

lemma lineFactor_ne (x) : r.lineFactor L x ≠ 0 := by
  intro h
  apply L.baseGenerator_ne
  apply mulVec_injective_iff_isUnit.mpr (L.unit (r.trans_unit x))
  rw [← r.lineFactor_baseGenerator,h,zero_smul,mulVec_zero]

lemma lineFactor_ray (e x) :
    r.lineFactor L x • L.ray (r.pull e x) = L.ray (e (r.map x)) := by
  rw [FlagLine.ray, ← mulVec_smul, r.lineFactor_baseGenerator, mulVec_mulVec, ← map_mul, pull,
    Matrix.mul_inv_rev, mul_assoc, mat_inv_mul (r.trans_unit x), mul_one]
  rfl

lemma lineFactor_beam (v : C.T → ℂ) (d) :
    S.beam L (fun x => v (r.map x) * r.lineFactor L x) d =
      L.R (s.r g⁻¹) *ᵥ C.beam L v (g • d) := by
  rw [beam,mul_smul,r.lineFactor_baseGenerator,r.eqn,← mulVec_smul,mulVec_mulVec,
    ← map_mul,r.interior,map_mul,← mulVec_mulVec,beam]

end ModelCorrespondence
end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
