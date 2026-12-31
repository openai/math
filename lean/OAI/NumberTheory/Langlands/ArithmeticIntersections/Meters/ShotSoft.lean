module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Drum.ShotGrant
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.TuneSoft

/-!
# Combined drawer curve for fixed slopes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]

open Measurements Story Epoch Drawer Filter Real
open scoped Topology
open First CaseData

def feather (n : ℕ) : Rise := ⟨n.factorial, by exact_mod_cast n.factorial_pos⟩

lemma feather_top : Tendsto (fun n => (feather n).val) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp factorial_tendsto_atTop

namespace Drum

variable {o : OrdFrame} (d : Drum o) (c : Case o)

def flutter (t : ℝ) (n : ℕ) :=
  (d.weight n * (Nat.card (c.m.ι n) * (c.b.q n:ℝ))) *
    (t^2 * deficit (feather n) (cube c 0).a (cube c 0).b)

variable [VerticalSystem]

def softShot :
    Grant (fun n => (d.ordinary n).register
      (Double (d.I n) (c.m.ι n) (cube c n).lab)) :=
  fun n l m t => belt (d.ordinary n) _ fun j =>
    echo (d.I n) <| echo (c.m.ι n) <| softTone l (cube c n) (feather n) m t j

variable {E} (h : Boxable E c)
include h

omit [VerticalSystem] in
lemma stiller (t : ℝ) : Tendsto (d.flutter c t) o.U.f (𝓝 0) := by
  have k := valid c h 0
  simpa only [mul_zero] using! (mass c d).mul (((deficit_tendsto k.a_pos (k.a_pos.trans k.lt) feather_top).mono_left
    o.free).const_mul (t^2))

variable [TestAPI] [Pricing]

lemma soft_illum :
    Grant.Illum E o.U.f (d.softShot c)
      (d.rate * (c.m.ρ * c.b.μ)) (d.rate * (c.m.ρ * c.b.μ)) := by
  unfold Bin.μ
  rw [← mul_assoc c.m.ρ, ← mul_assoc, ← CaseData.width c 0]
  have b := valid c h 0
  have k i := (mass c d).mul ((drift_top b.a_pos b.lt.le feather_top i).mono_left o.free)
  refine ⟨_,_,k 2,k 1,Eventually.of_forall fun n l hl => ?_⟩
  simpa only [softShot,weight,mul_assoc] using!
    ((((soft_drawn l _ (valid c h n) hl (feather n) n.factorial).echo (c.m.ι n)).echo (d.I n)).belt
      (d.ordinary_calibrated n))

lemma soft_curve (n) (l : Listener) (hl : l.p ∈ E)
    {m t} (hm : 0 ≤ m) (ht : 0 ≤ t) :
    l.r.Curve norming (d.shotOrd c n l m t) (d.softShot c n l m t)
      (d.flutter c t n) := by
  let x := cube c n
  let z := t^2 * deficit (feather n) x.a x.b
  rw [show d.flutter c t n =
    d.w n * (Nat.card (d.I n) * (Nat.card (c.m.ι n) * ((x.q : ℝ) * z))) by
      simp [flutter,z,x,weight,mul_assoc,CaseData.cube],
    ← (d.ordinary_calibrated n).red_sum]
  refine Curve.belt _ _ fun i => ?_
  convert ((Meters.soft_curve l _ (valid c h n) hl (feather n) hm ht i).echo (c.m.ι n)).echo (d.I n) using 1
  dsimp [z,x]; ring

end Drum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
