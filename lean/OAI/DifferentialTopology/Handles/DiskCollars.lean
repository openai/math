module

public import OAI.DifferentialTopology.Handles.RadialDomains
public import OAI.DifferentialTopology.UnitSphere

namespace OAI

@[expose] public section

/-! Round disks, and collar expansion. -/

open Set Function Filter Topology TopologicalSpace
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

open Metric
variable {E : Type} [NormedAddCommGroup E]
abbrev unitDisk (E : Type) [NormedAddCommGroup E] := ↥(closedBall (0 : E) 1)

lemma unitDisk.le (x : unitDisk E) : ‖x.val‖ ≤ 1 :=
  mem_closedBall_zero_iff.mp x.prop

def sphereToDisk (x : unitSphere E) : unitDisk E := ⟨x.val, mem_closedBall_zero_iff.mpr x.unit.le⟩

@[simp] lemma val_sphereToDisk (x : unitSphere E) : (sphereToDisk x).val = x.val := rfl

instance : Zero (unitDisk E) := ⟨⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩⟩

@[simp] lemma d_zero : (0 : unitDisk E).val = 0 := rfl

lemma continuousInjection_sphereToDisk (E : Type) [NormedAddCommGroup E] : ContinuousInjection
    (sphereToDisk : unitSphere E → _) :=
  (ContinuousInjection.subtype _).codRestrict _

lemma rim_sphereToDisk (x : unitDisk E) : x ∈ range sphereToDisk ↔ ‖x.val‖ = 1 := by
  constructor
  · rintro ⟨x, rfl⟩; exact x.unit
  intro h
  exact ⟨⟨x.val, mem_sphere_zero_iff_norm.mpr h⟩, rfl⟩

lemma not_mem_sphereToDisk_range (x : unitDisk E) : x ∉ range sphereToDisk ↔ ‖x.val‖ < 1 :=
  (rim_sphereToDisk x).not.trans x.le.lt_iff_ne.symm

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma RadialBody.disk (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    RadialBody (X := unitDisk E) (range sphereToDisk) Subtype.val norm := by
  refine ⟨ContinuousInjection.subtype _,?_, rim_sphereToDisk, (continuousInjection_sphereToDisk E).isClosedEmbedding.isClosed_range, fun _ => norm_pos_iff.mpr,?_⟩
  · intro v
    rw [Subtype.range_coe_subtype]; exact mem_closedBall_zero_iff
  · simp +contextual [norm_smul ]

def halveRadius (x : unitDisk E) : unitDisk E := ⟨(2 : ℝ)⁻¹ • x.val, mem_closedBall_zero_iff.mpr (by
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]; linarith [x.le])⟩

/-- Shrink sphere radially from 1 to 1/2. -/
def radialCollar (z : unitSphere E × timeParameter) : unitDisk E :=
  ⟨(1-z.2.val/2) • z.1.val, mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (by linarith [z.2.prop.2]), z.1.unit]
    linarith [z.2.prop.1])⟩

omit [FiniteDimensional ℝ E] in
lemma norm_radialCollar (z : unitSphere E × timeParameter) : ‖(radialCollar z).val‖ = 1-z.2.val/2 :=
  norm_fromPolar (q := (_, 1-z.2.val/2)) (by dsimp; linarith [z.2.prop.2])
omit [FiniteDimensional ℝ E] in
lemma norm_halveRadius (x : unitDisk E) : ‖(halveRadius x).val‖ = (2 : ℝ)⁻¹*‖x.val‖ := by
  simp [halveRadius, norm_smul]

omit [FiniteDimensional ℝ E] in
lemma halveRadius_range (x : unitDisk E) : x ∈ range halveRadius ↔ ‖x.val‖ ≤ 1/2 := by
  constructor
  · rintro ⟨z, rfl⟩; rw [norm_halveRadius]; linarith [z.le]
  intro h
  refine ⟨⟨(2 : ℝ) • x.val,
    mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith)⟩,
    Subtype.ext (by simp [halveRadius])⟩

omit [FiniteDimensional ℝ E] in
lemma radialCollar_range (x : unitDisk E) : x ∈ range radialCollar ↔ 1/2 ≤ ‖x.val‖ := by
  constructor
  · rintro ⟨z, rfl⟩; rw [norm_radialCollar]; linarith [z.2.prop.2]
  intro h
  have : Nonempty (unitSphere E) := ⟨normalize (norm_pos_iff.mp (by linarith))⟩
  refine ⟨(radialDirection x.val, ⟨(1-‖x.val‖)*2, by constructor <;> linarith [x.le]⟩), Subtype.ext ?_⟩
  simp [radialCollar]

omit [FiniteDimensional ℝ E] in
@[simp] lemma radialCollar_top (x : unitSphere E) : radialCollar (x, 0) = sphereToDisk x := by ext; simp [radialCollar]
omit [FiniteDimensional ℝ E] in
@[simp] lemma radialCollar_bot (x : unitSphere E) : radialCollar (x, 1) = halveRadius (sphereToDisk x) := by
  apply Subtype.ext
  dsimp [radialCollar, halveRadius]
  norm_num [show 1-(1 : ℝ)/2 = (2 : ℝ)⁻¹ by norm_num]

omit [FiniteDimensional ℝ E] in
lemma continuousInjection_halveRadius : ContinuousInjection (halveRadius (E := E)) :=
  ⟨by unfold halveRadius; fun_prop, fun _ _ h => Subtype.ext
    (smul_right_injective E (r := (2 : ℝ)⁻¹) (by norm_num) (congr_arg Subtype.val h))⟩

omit [FiniteDimensional ℝ E] in
lemma continuousInjection_radialCollar : ContinuousInjection (radialCollar (E := E)) := by
  refine ⟨by unfold radialCollar; fun_prop, fun x y h => ?_⟩
  have q := norm_radialCollar x
  rw [h, norm_radialCollar] at q
  have e : x.2.val = y.2.val := by linarith
  refine Prod.ext ?_ (Subtype.ext e)
  replace h := congr_arg Subtype.val h
  simp only [radialCollar, e] at h
  exact Subtype.ext (smul_right_injective _ (by linarith [y.2.prop.2]) h)

lemma radialCollar_compactPushout (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    CompactPushout (cylinderSlice (unitSphere E) 1) sphereToDisk radialCollar halveRadius := by
  refine ⟨⟨continuousInjection_radialCollar, continuousInjection_halveRadius,?_⟩, cylinderSlice_continuousInjection _ _, continuousInjection_sphereToDisk _, fun w =>
    Or.imp (radialCollar_range w).mpr (halveRadius_range w).mpr (le_total _ _)⟩
  rintro ⟨x, t⟩ y
  constructor
  · intro h
    have e := norm_radialCollar (x, t)
    rw [h, norm_halveRadius] at e
    dsimp at e
    have r : t = 1 := Icc.coe_eq_one.mp (by linarith [y.le, t.prop.2])
    subst t
    rw [radialCollar_bot] at h
    exact ⟨x, rfl, continuousInjection_halveRadius.injective h⟩
  · rintro ⟨z, e, rfl⟩
    rw [← e]; exact radialCollar_bot z
end DifferentialTopology.Handles

end

end

end OAI
