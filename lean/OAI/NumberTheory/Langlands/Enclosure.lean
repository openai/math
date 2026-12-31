module

public import OAI.NumberTheory.Langlands.Cloud.CloudArmor
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Completeness of a viewer at any Actual width

Subobject metrics (hence also arrow metrics). Even **before** final
stepping with the speed; here bundled at Cloud.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.Depths.Aperture

open scoped Ac

section

variable {C : Ac} [Abel C] [Depths C] {d : { x : ℝ // 0 < x }}

theorem sub_surj {X : Aperture C d} :
    Function.Surjective (incl.sub (X := X)) := by
  intro s
  let Y : Aperture C d := ⟨_, Killed.sub X.property s⟩
  let f : Mor Y X := s.incl
  refine ⟨f.range, ?_⟩
  rw [(exact C d).sub_range]
  exact s.range_incl

variable (C d) [Measured C]

theorem complete [LengthComplete C] : LengthComplete (Aperture C d) := by
  have h : AF.Scales (incl (C := C) (d := d)) d :=
    ⟨exact C d, fun X => by rw [len_eq, mul_div_cancel₀ _ d.property.ne'], d.property.le⟩
  constructor
  intro X s hs
  obtain ⟨S, hS⟩ := LengthComplete.complete (incl X) (fun n => incl.sub (s n)) (by
    intro ε he
    obtain ⟨N,hN⟩ := hs (ε / d) (div_pos he d.property)
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [h.sbDist_mul]
    exact (lt_div_iff₀' d.property).mp (hN i hi j hj))
  obtain ⟨S,rfl⟩ := sub_surj S
  refine ⟨S, fun ε he => ?_⟩
  simpa only [h.sbDist_mul, mul_lt_mul_iff_right₀ d.property] using hS (_ * ε) (mul_pos d.property he)

end

end OAI.NumberTheory.Langlands.Depths.Aperture

namespace OAI.NumberTheory.Langlands.Cloud

theorem viewerComplete [Wires.ExtensionKit.{0,0}] (A : Cloud)
    [QLinear A.C] [LengthComplete A.C] (d : { x : ℝ // 0 < x }) :
    LengthComplete (A.armor.socket d).H.C :=
  Depths.Aperture.complete A.C d

end OAI.NumberTheory.Langlands.Cloud
