module

public import OAI.NumberTheory.EllipticRank.Ambient.Lighthouse.Beam
public import OAI.NumberTheory.EllipticRank.Ambient.Sections.NightSky
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.MapLight
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Moored

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
  FQ.Input.many Performance.padWire Performance.rawWire snapshot
  Program.script Scenery.theater

namespace Run
open scoped OAI.NumberTheory.EllipticRank.Casting.Run
open Filter Params
variable [PrismAPI] (z : Run) [z.toPlayhouse.OffBook] [z.Starry]
    {t : Printing z.sheets} (col : z.Colored t)
    {p : HPrime} (hp : z.cfg.Has p) {s : Slot} {x : ℝˢ}
include col hp

lemma duplex {y a} {o} {i j : z.Bit o}
    (hs : z.cfg.Live s) (hx : z.cfg.Width x) (hy : z.cfg.Width y) (ha : z.cfg.CheapB a)
    (m : i.pair j ∈ₕ z.base.red₂ p ((z.plates t).MM s x y a))
    {r : z.cfg.Pen p} {e}
    (n : z.cfg.Note s r (z.cfg.atPrime p a))
    (pay : ((z.cfg.stroke (p := p) e).pen * r).Sends (z.cfg.plain s) (z.cfg.plain s)) :
    ∀ᶠ ω in z.deep p o, Same ((z.cfg.stroke e).pen.pull (z.cfg.stroke 8 ◃ z.cfg.plain s))
      (r.hit (ω.color i)) (ω.color j) := by
  have low := z.cfg.sea_plain hp hs
  have b := z.lamp_live hs
  have hw : z.cfg.Strip (max y s.mu) :=
    ⟨hy.strip.1.trans (le_max_left ..), max_le hy.strip.2 b.mu.2⟩
  have k : z.CardSound s x (max y s.mu) a :=
    ⟨b.1,z.strip_fits hx.strip,z.strip_fits hw,z.cheap_handy z.v ha⟩
  have l : s.b ≤ z.cfg.bar := by trop
  refine k.beam l n pay hp (z.base.Q.red_mono _ (col.guard_MM hs hx hy ha) m) ?_ ?_ ?_
  · exact Rod.pull_mono _ (sup_le (z.cfg.ghost_wind_berth ..) low)
  · rw [← Rod.pull_iff,← Rod.mul_pull,Rod.pull_iff]
    exact ((Wind.sends ..).mpr pay).on low
  · rw [Rod.pull_iff,←Rod.send_iff,Wind.send]
    exact (z.cfg.gust_le ..).trans low

end Run

end OAI.NumberTheory.EllipticRank.Casting
