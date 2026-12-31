module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Remix.RemixGrant
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Remix.RemixGlow

/-!
# Illumination
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Measurements _root_.NumberField Module Story Epoch Drawer

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]
variable [VerticalSystem]

namespace Remix

open Filter First CaseData
open scoped Topology

variable {K : Type} [Fintype K]
variable {o : OrdFrame} (d : Drum o) (c : Case o) (b : Basis K ℤ (𝓞 c.F)) (soft : Bool)

def power := d.rate * (c.m.ρ * c.b.μ)

variable {E} (h : Boxable E c)
include h

omit [VerticalSystem] in
lemma beat_lim (i) : Tendsto (fun n => gain (cube c n) i (beat soft n)) o.U.f (𝓝 c.b.ℓ) := by
  rw [← CaseData.width c 0]
  have x := valid c h 0
  cases soft
  · exact tendsto_const_nhds
  · exact (drift_top x.a_pos x.lt.le feather_top i).mono_left o.free

variable [TestAPI] [Pricing]

lemma illum :
    Grant.Illum E o.U.f (remix d c b soft) (power d c) (power d c) := by
  unfold power Bin.μ
  rw [← mul_assoc c.m.ρ, ← mul_assoc]
  have k i := (mass c d).mul (beat_lim c soft h i)
  refine ⟨_,_,k 2,k 1,Eventually.of_forall fun n l hl => ?_⟩
  simpa only [remix,Drum.weight,mul_assoc] using!
    ((((drawn l (cube c n) b (beat soft n) (valid c h n) hl n.factorial).echo (c.m.ι n)).echo (d.I n)).belt
      (d.ordinary_calibrated n))

lemma original_illum [ReadingGlow] :
    Grant.Illum E o.U.f (original d c soft) (power d c) (power d c) := by
  cases soft
  · exact d.illum_ord c h
  · exact d.soft_illum c h

end Remix
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
