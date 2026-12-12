module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Base
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Truncate.Interval
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard PadCalculus ValuedLattice
variable [Nonempty Arena]

section
variable [M : World]

@[implicit_reducible] def foot (e : ★ Engine) : ShortPad e := ☆(Clip.stem e)
@[implicit_reducible] def flare (e : ★ Engine) : ShortPad e := ☆(Clip.stripe e true)
@[implicit_reducible] def shade (e : ★ Engine) : ShortPad e := ☆(Clip.stripe e false)

namespace Base
variable [Arith M] [BandRules M] {e : ★ Engine}

theorem uh (b : Base e) : Huge (rig.unit (r e)) := b.good.huge b.huge

theorem le_of_cost (b : Base e) {X Y : b.Orb Unit} {x y : ShortPad e} {s : ★ ℝ}
    (hx : b.Sound x X) (hy : b.Sound y Y) (c : x.D y ≤ s) (small : Tiny (s / r e)) :
    X ≤ Y := by
  rw [← gap_zero]
  refine le_antisymm ?_ (gap_nonneg ..)
  rw [hx.gap hy]
  exact (zoom_mono b.uh.nonneg c).trans (b.good.zoom_unit_zero.mpr small).le

def Z (b : Base e) := b.orb Unit (foot e)
def V (b : Base e) := b.orb Unit (flare e)

structure Heart (b : Base e) : Prop where
  foot_sound : b.Sound (foot e) b.Z
  flare_sound : b.Sound (flare e) b.V
  shade_sound : b.Sound (shade e) (conj b.V)
  ht_z : tally b.Z = 0
  focus : Focused 0 b.Z
  conj_z : conj b.Z = b.Z
  le : b.Z ≤ b.V

theorem Heart.conj_le {b : Base e} (h : b.Heart) : b.Z ≤ conj b.V := by
  simpa [h.conj_z] using conj_mono h.le

end Base
end

open Clip Band Wire.Register
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds

private def radius := foundational.choose

theorem heart : ∀ᵂ M, ∀ [BandRules M] {e} (b : Base e), b.Heart := by
  eventually M =>
  intro _ e b
  have z : b.Sound (foot e) b.Z := b.sound_orb Unit (by transfer; exact stemOK _)
  have v : b.Sound (flare e) b.V := b.sound_orb Unit (by transfer; exact stripeOK ..)
  have s : shade e = (flare e).conj := by transfer; exact stripe_false _
  obtain ⟨low,low',ht,htK⟩ :
      (foot e).D (flare e) ≤ radius ∧
      (foot e).D (foot e).conj ≤ radius ∧
      |(foot e).length| ≤ radius ∧
      ∀ K, |temp rig ((foot e).band K) - rig.width * ((K.high 0).wire .unit).cost| ≤ radius := by
    transfer
    obtain ⟨d,f,h,g⟩ := foundational.choose_spec e
    rw [← abs_eq_max_neg]
    refine ⟨d,f,h, fun K => ?_⟩
    rw [← abs_eq_max_neg,sub_sub]
    have l := g (K.all _)
    rw [DigitBand.length_step] at l
    exact l
  have lim := Limited.natCast (M := M) radius
  have tiny := lim.div_huge b.huge
  have height := z.ht.trans (zoom_small b.uh (lim.of_abs_le ht))
  refine ⟨z,v,s.symm ▸ v.conj,height,?_,?_,b.le_of_cost z v low tiny⟩
  · rintro K ⟨a,c⟩
    have h := zoom_small b.uh (lim.of_abs_le (htK K))
    rw [map_sub, sub_eq_zero, b.good.zoom_width_mul, ← Wire.mass] at h
    change _ = ((K.high 0).line Unit).mass _ at h
    rw [Sharp,(z.band K).size,h,height,mass_line]
    rw [left,neg_zero] at a
    rw [right] at c
    rw [zero_add,right,right,hi_high,left,lo_high,(level_mono b.huge.nonneg).map_max,
      (level_mono b.huge.nonneg).map_min,map_zero,min_eq_right c,
      max_eq_right a, sub_zero]
  · exact (eq_of_ht_le (b.le_of_cost z z.conj low' tiny) (ht_conj _).le).symm

end OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
