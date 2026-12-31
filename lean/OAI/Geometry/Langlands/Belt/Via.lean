module

public import OAI.NumberTheory.Langlands.Meter.Joint
public import OAI.NumberTheory.Langlands.LocalRealization
public import OAI.NumberTheory.Langlands.CIntegralMeter
public import OAI.NumberTheory.Langlands.Meter.Categorical

/-!
# Integrality via realization
-/

@[expose] public noncomputable section

namespace OAI.Geometry.Langlands.Belt

open CategoryTheory.Langlands NumberTheory.Langlands

open scoped Ac
open EBT Finish

universe u
variable [GenericKit.{u}] [VelocityKit.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P Q : FG C}


variable {D : Ac.{u}} [Abel D] [TauDepth D] [Measured D] [LengthComplete D]
variable {F : AF C D} (h : F.LocalExact) (k : F.Scales 1)

variable {S : Type*} [MeasurableSpace S]

open CForm
omit [VelocityKit.{u}] in
theorem via_proj {x : CForm P} {Y : LForm (h.fg k P)}
    (hy : mk Y = h.cform k x) (m : Meter (Sb P) S) (a : Set S) :
    Y.Integral Y ((m.push ((h.fg_scales k).rankHom P)).proj a) ↔
      Integral x x (m.proj a) := by
  rw [m.proj_push, ← integral_mk, hy, h.cform_integral]

omit [VelocityKit.{u}] in
theorem via {x : CForm P} {Y : LForm (h.fg k P)}
    (hy : mk Y = h.cform k x) (m : Meter (Sb P) S) :
    Y.IntegralMeter (m.push ((h.fg_scales k).rankHom P)) ↔
      IntegralMeter x m :=
  forall_congr' (via_proj h k hy m)

variable [RealizationKit.{u}] [LocalCore C] [SemTensor C] [TailTensor C]
open MeasurableSpace

theorem via_gen {G : Set (Set S)} (hG : generateFrom G = ‹MeasurableSpace S›)
    {x : CForm P} {m : Meter (Sb P) S}
    (base : ∀ a ∈ G, Integral x x (m.proj a)) :
    IntegralMeter x m := by
  let r := RealizationKit.get C
  obtain ⟨Y, hy⟩ := r.realizes x
  apply (via r.h.toLocalExact r.k hy m).mp
  apply LForm.integralMeter_of_generateFrom hG
  exact fun a ha ↦ (via_proj r.h.toLocalExact r.k hy m a).mpr (base a ha)

theorem via_coords {ι : Type*} {S : ι → Type*} [∀ i, MeasurableSpace (S i)]
    {x : CForm P} {m : Meter (Sb P) (∀ i, S i)}
    (base : ∀ i, IntegralMeter x (m.marginal i)) :
    IntegralMeter x m := by
  apply via_gen Meter.generateFrom_pi_coords
  rintro _ ⟨i,a,ha,rfl⟩
  rw [← m.proj_map (measurable_pi_apply i) ha]
  exact base i a

end OAI.Geometry.Langlands.Belt
