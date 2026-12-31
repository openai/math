module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetPupil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTruck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWidths
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Shore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Halo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Widths of the zones

Together with `Pupil`, achieve the basic score criteria of
`Clasp`.

To control widths, use the scale of a year (or of the previous
year, when possible) for the arena. By the exponents, all the
arena quantities and the separator vary little even relative to
small margins on these widths. As for the layers of pencils we
use the width criteria on the individual sleeve scores. For
renewal widths there's a dichotomy: either the arena level is so
low that it suffices to look at the arena and separator, or else
the sleeve scores are required also to accommodate these more
expensive widths (larger disks).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
namespace Wallet
open scoped D.Geo.Shore

open Ultra ZoomCalc

open Silo Stage Zinc
open Room (Pin)
open Room.Zones (capped capped_high_iff)
open D.Geo (Lap LapEq AtLeast)

variable [Zoom]

/-! ## Elementary tests -/

namespace Tests

variable {x y z w : K} {a t : ℝ}

private theorem capped_max : capped (max x y) a ↔ capped x a ∧ capped y a :=
  ⟨fun h => ⟨h.of_smaller (le_max_left ..), h.of_smaller (le_max_right ..)⟩,
    fun h b l => max_le (h.1 b l) (h.2 b l)⟩

private theorem capped_min : capped (min x y) a ↔ capped x a ∨ capped y a := by
  simp only [capped.atLeast_iff, show - min x y = max (-x) (-y) by kshore, AtLeast.max_iff]

private theorem self : Tests t x x := ⟨fun _ => .rfl, fun _ => .rfl⟩

private theorem sup (h : Tests t x y) (g : Tests t z w) : Tests t (max x z) (max y w) where
  cap l := by rw [capped_max, capped_max, h.cap l, g.cap l]
  ge l := by rw [AtLeast.max_iff, AtLeast.max_iff, h.ge l, g.ge l]

private theorem inf (h : Tests t x y) (g : Tests t z w) : Tests t (min x z) (min y w) where
  cap l := by rw [capped_min, capped_min, h.cap l, g.cap l]
  ge l := by rw [AtLeast.min_iff, AtLeast.min_iff, h.ge l, g.ge l]

private theorem clip (h : Tests t x y) : Tests t (Zinc.clip x) (Zinc.clip y) :=
  inf self (sup self h)

private theorem high (h : High 0 (y - x)) : Tests t x y where
  cap _ := capped_high_iff h
  ge {a} _ := by
    have f : capped (-x) (-a) ↔ capped (-y) (-a) :=
      capped_high_iff (by rw [neg_sub_neg]; exact h.sub_symm)
    simpa only [capped.atLeast_iff, neg_neg] using f

private theorem via_shut (h : High 0 (shut y - shut x)) : Tests 17.6 x y where
  cap {a} l := by
    have f (x) : capped (shut x) a ↔ capped x a := by
      simp only [shut, capped.lap_iff]
      constructor <;> intro u <;> kshore [u, l]
    rw [← f x, ← f y]
    exact (high h).cap l
  ge {a} l := by
    have f (x) : AtLeast (shut x) a ↔ AtLeast x a := by
      unfold shut
      constructor <;> intro u <;> kshore [u, l]
    rw [← f x, ← f y]
    exact (high h).ge l

private theorem loose (h : Tests 17.6 x y) : Tests 12 (loosen x) (loosen y) where
  cap {a} l := by
    have f (x) : capped (loosen x) a ↔ capped x (max a (a/0.7)) := by
      simp only [loosen, capped.lap_iff]
      constructor <;> intro u <;> kshore [u]
    rw [f, f]
    exact h.cap (by kshore [l])
  ge {a} l := by
    have f (x) : AtLeast (loosen x) a ↔ AtLeast x (max a (a/0.7)) := by
      unfold loosen
      constructor <;> intro u <;> kshore [u]
    rw [f, f]
    exact h.ge (by kshore [l])

private theorem tall (t' : t ≤ 17.6) (hx : 20 ≤ x) (hy : 20 ≤ y) : Tests t x y where
  cap l := by
    simp only [capped.lap_iff]
    exact iff_of_false (by kshore [l, t', hx]) (by kshore [l, t', hy])
  ge l := iff_of_true (by kshore [l, t', hx]) (by kshore [l, t', hy])

private theorem mmax {l : Finset Token} {f g : Token → K}
    (h : ∀ X ∈ l, Tests t (f X) (g X)) :
    Tests t (Zinc.mmax x l f) (Zinc.mmax x l g) := by
  unfold Zinc.mmax
  simp only [← Finset.mem_toList] at h
  generalize l.toList = u at *
  induction u with
  | nil => exact self
  | cons X l ih =>
    exact sup (h X (.head ..)) (ih (fun Y hy => h Y (.tail X hy)))

end Tests

variable [Request] [Design] [Forecast] [Block]

/-! ## The scale budget -/

/-- A tenth of the renewal exponent is enough to cover
the arena and all the margin scales we'll need. -/
structure Budget (b : Brochure) : Prop where
  positive : 0 < awl b
  panel : awl b ≤ b.slip.x * c 92
  base : b.slip.x * c 92 ≤ b.slip.x * c 99
  sound : b.hall.Sound (awl b / 10)
  d_pos : 0 < b.hall.d
  wall : Low (awl b / 10) (b.hall.d ^ s 630)
  belt : Low (awl b / 10) (b.hall.d ^ s 272)
  wide : Low (awl b / 10) (brad b)

section
variable {b : Brochure} {dw : ℝ}

private theorem makeBudget
    (h : b.slip.Tailored) (r : b.slip.Patterns dw)
    (sa : b.hall.Sound b.slip.x) (sb : b.slip.age ≠ 0 → b.hall.Sound b.slip.old)
    (cc : b.hall.Coins dw) : Budget b := by
  have pos : 0 < awl b ∧ b.slip.old ≤ awl b / 10 ∧ awl b ≤ b.slip.x * c 92 := by
    unfold awl
    split <;> eprice [h.old_pos, h.old_mul]
  have wide : b.slip.fee.wide ≤ b.slip.old ∧ b.slip.fee.deep ≤ b.slip.old := by
    eprice [h.wide_narrow, h.narrow_deep, h.deep_finer, h.finer_old, h.old_pos]
  have nn : 0 ≤ dw := by rcases r.d_cases with ⟨rfl,-⟩|⟨rfl,-⟩ <;> norm_num
  have ex : dw * s 630 ≤ b.slip.old ∧ dw * s 272 ≤ b.slip.old := by
    eprice [nn, r.deep_lb, wide.2]
  refine {
    positive := pos.1
    panel := pos.2.2
    base := by eprice [b.slip.pos]
    sound := ?_
    d_pos := cc.d.pos
    wall := (cc.d.pow _).low.mono (ex.1.trans pos.2.1)
    belt := (cc.d.pow _).low.mono (ex.2.trans pos.2.1)
    wide := h.stamps.wide.low.mono (wide.1.trans pos.2.1) }
  by_cases e : b.slip.age = 0
  · rw [awl, ite_eq_left e]; exact sa.mono (by eprice [b.slip.pos])
  exact (sb e).mono pos.2.1

variable [Aperture] [Vista] [Bell] [Rider] [AlmanacTables] [Desk] [Calendar]
variable [Forecast.Ready]

private theorem budget {p : Province} {i w} (good : p.OK) (e : Event p i b w) : Budget b := by
  have hi : Calendar.Run i := Calendar.today.mono (by have := e.index; omega)
  have := good.compact
  refine makeBudget (dw := Calendar.dw) ?_ ?_ ?_ ?_ ?_
  · rw [e.edition.slip]
    exact Calendar.tailored good.main hi
  · rw [e.edition.slip]
    exact Calendar.patterns good.main hi
  · rw [e.edition.slip, e.hall]
    exact (good.conditions.margin hi).toSound
  · rw [e.edition.slip, e.hall]
    exact fun f => (good.conditions.margin (hi.prev f)).toSound
  · rw [e.hall]
    exact good.conditions.coins

end

/-! ## Slow variation -/

variable [Grain] [Peaks]

/-- On the large renewal disk, control of the arena contributions. -/
structure Jitter (b : Brochure) (x y : KV 4) : Prop where
  level : |b.hall.level y - b.hall.level x| ≤ b.hall.d ^ s 630 / 100
  water : High 0 (water b.hall y - water b.hall x)
  off : High 0 ((b.hall.off y - b.hall.off x) / brad b)
  rad : High 0 ((Hall.radius y - Hall.radius x) / brad b)
  belt : High 0 (((b.hall.R y - cut y) - (b.hall.R x - cut x)) / b.hall.d ^ s 272)
  wide : High 0 (((b.hall.R y - cut y) - (b.hall.R x - cut x)) / brad b)

variable {b : Brochure}

private theorem Budget.jitter [AxK.Theory] [GenericTheory]
    (g : Budget b) (cutter : Profile b cut)
    {x y} (h : Price (awl b) (y - x)) : Jitter b x y := by
  have gap : awl b / 10 < awl b := by kshore [g.positive]
  have scale {a d : K} (ha : Price (awl b - awl b / 10) a)
      (hd : Low (awl b / 10) d) : High 0 (a/d) :=
    (ha.div hd).high (by kshore [g.positive])
  have hl := scale (g.sound.level_lip gap h) g.wall
  have r : Price (awl b) (Hall.radius y - Hall.radius x) := AxK.price_srad_sub h
  have sep :
      Price (awl b - awl b / 10)
        ((b.hall.R y - cut y) - (b.hall.R x - cut x)) := by
    rw [sub_sub_sub_comm]
    apply Price.sub
    · rw [Hall.R, Hall.R, ← sub_div, sub_sub_sub_cancel_right]
      exact r.div g.sound.s_low
    refine ((Cart.price_size.mpr h).div g.sound.s_low).of_abs_le ?_
    apply le_trans _ (le_abs_self _)
    rw [le_div_iff₀' g.sound.s_pos]
    kshore [cutter.lip y x, Cart.size_nonneg (y-x)]
  refine {
    level := ?_
    water := ?_
    off := scale (g.sound.off_lip gap h) g.wide
    rad := scale (r.mono (by kshore [g.positive])) g.wide
    belt := scale sep g.belt
    wide := scale sep g.wide }
  · have z := hl.abs_lt (ExactPrice.real (by norm_num : (0.01 : ℝ) ≠ 0)).low
    generalize hd : b.hall.d ^ s 630 = d at z ⊢
    kshore (units := [show 0 < d by rw [← hd]; exact pow_pos g.d_pos _]) [z]
  · rw [water, water, ← mul_sub, ← sub_div, sub_sub_sub_cancel_left]
    have H := (Price.real 1000).mul_high hl.neg
    simpa only [zero_add, map_ofNat, ← neg_div, neg_sub] using H

private theorem Jitter.balance {x y} (j : Jitter b x y) (g : Budget b)
    {t : ℝ} (ht : t ≤ 17.6) {u v : K}
    (far : 0.97 * b.hall.d ^ s 630 ≤ b.hall.level x →
           0.97 * b.hall.d ^ s 630 ≤ b.hall.level y → Tests t u v) :
    Tests t (max u (Zinc.water b.hall x)) (max v (Zinc.water b.hall y)) := by
  by_cases dry :
    0.97 * b.hall.d ^ s 630 ≤ b.hall.level x ∧
    0.97 * b.hall.d ^ s 630 ≤ b.hall.level y
  · exact (far dry.1 dry.2).sup (.high j.water)
  have tall : 20 ≤ Zinc.water b.hall x ∧ 20 ≤ Zinc.water b.hall y := by
    unfold Zinc.water
    have step := j.level
    have pos := pow_pos g.d_pos (s 630)
    generalize b.hall.d ^ s 630 = d at dry step pos ⊢
    kshore (units := [pos]) [step, dry]
  exact .tall ht (le_max_of_le_right tall.1) (le_max_of_le_right tall.2)

/-! ## Width of the scores -/

variable [PiecerAll] [Loom] [Facia]

section
variable (m : Mold b) {x y : Pin}
include m

private theorem basic (w j)
    (h : ∀ X : Token, X.rank ≤ j → jacket b X.role x y) :
    Tests 17.6 (through (hand b x.1) w j x.2) (through (hand b y.1) w j y.2) := by
  refine .inf .self (.mmax ?_)
  intro X hx
  obtain ⟨hx,r⟩ := Finset.mem_filter.mp hx
  exact .via_shut ((m.well (mem_tokens.mp hx)).width (h X r) w)

variable [AxK.Theory] [GenericTheory] (g : Budget b) (cutter : Profile b cut)
include g cutter

private theorem panels (h : rock b (b.slip.x * c 92) x y) (P : Panel) :
    Tests 17.6 (P.read (chart b x.1) x.2) (P.read (chart b y.1) y.2) := by
  have j : Jitter b x.2 y.2 :=
    g.jitter cutter (h.elim
      (fun e => e.snd.mono (g.panel.trans g.base))
      (fun e => e.2.mono g.panel))
  have core (w) :
      Tests 17.6
        (max (through (hand b x.1) w 9 x.2) (water b.hall x.2))
        (max (through (hand b y.1) w 9 y.2) (water b.hall y.2)) := by
    refine j.balance g le_rfl (fun l r => basic m w 9 (fun X _ => ?_))
    rcases h with h|⟨e,p⟩
    · exact .inl h
    refine .inr ⟨e, ?_, l, r⟩
    split
    · exact p
    exact p.mono g.panel
  have f := j.belt
  rw [sub_div] at f
  have n := f.neg
  rw [neg_sub'] at n
  rw [m.page, m.page]
  cases P with
  | wide => exact ((core true).sup (.high n)).clip
  | upper => exact ((core false).sup (.high n)).clip
  | lower => exact ((core false).sup (.high f)).clip

private theorem renew (h : rock b (awl b) x y) :
    Tests 12 ((chart b x.1).twin x.2) ((chart b y.1).twin y.2) ∧
    Tests 12 (reliefX b x.1 x.2) (reliefX b y.1 y.2) := by
  have j : Jitter b x.2 y.2 :=
    g.jitter cutter (h.elim (fun e => e.snd.mono (g.panel.trans g.base)) And.right)
  have twin : Tests 12 ((chart b x.1).twin x.2) ((chart b y.1).twin y.2) := by
    rw [m.page, m.page]
    simp only [atlas]
    refine .clip (.sup (j.balance g (by norm_num) ?_) (.high ?_))
    · refine fun l r => .loose (basic m false 8 (fun X hr => ?_))
      have n : X.role ≠ .pole := by
        intro e
        rw [Token.rank, e] at hr
        exact (by decide : ¬(9:ℤ) ≤ 8) hr
      rw [jacket, ite_eq_right n]
      exact h.imp_right (fun e => ⟨e.1,e.2,l,r⟩)
    · rw [sub_sub_sub_cancel_right, ← sub_div]
      exact j.wide
  rw [m.renewal, m.renewal, treat, treat]
  refine ⟨twin, .clip (.sup (.high ?_) (.inf twin (.high ?_)))⟩
  · rw [sub_sub_sub_cancel_right, ← sub_div, sub_sub_sub_cancel_right]
    exact j.off
  · rw [sub_sub_sub_cancel_right, ← sub_div, sub_sub_sub_cancel_left]
    simpa only [← neg_div, neg_sub] using j.rad.neg

private theorem widths : Widths b where
  through h j := by rw [m.page, m.page]; exact basic m _ j (fun _ _ => .inl h)
  panel := panels m g cutter
  twin h := (renew m g cutter h).1
  treat h := (renew m g cutter h).2
  level h := (g.jitter cutter (h.mono (g.panel.trans g.base))).level

end

/-! ## Bringing it together -/

variable [HarmonyLoom]

section
variable [Margin] [Fine] [Peaks.OK]
variable [AxK.Theory] [GenericTheory]

private theorem safe (m : Mold b) (g : Budget b)
    (small : b.hall.s ≤ K.real Margin.ceiling)
    (l : ∀ x, b.hall.level (AxK.rev x) = b.hall.level x)
    (o : ∀ x, b.hall.off (AxK.rev x) = b.hall.off x) :
    FrameSafe b where
  lifts := m.lifts
  link := m.linked
  width := widths m g (cut_profile small)
  peak := peak_profile small
  back v := by rw [m.back_cut]; exact cut_profile small
  eye := m.eye
  retreat := m.retreat
  score := m.score
  mono v x i j h := by rw [m.page]; exact through_mono h
  range v j x := by rw [m.page]; exact through_mem ..
  small v _ h x := by rw [m.page]; exact through_small h
  big v _ h := by rw [m.page]; exact funext fun _ => through_large h
  echo h := m.time h g.sound
  rot := m.rot g.sound
  rev := m.rev l o

end

variable [Aperture] [Vista] [Bell] [Rider] [Keys]

section
variable [AlmanacTables] [Desk] [Calendar] {p : Province} {y : Stagebill}

private theorem mold (hp : p.OK) (hy : y.OK p) (g : Budget y.b) : Mold y.b where
  well h := Keys.well _ hp hy _ h
  page v := by
    rw [HarmonyLoom.loom_eq]
    change atlasK .. = _
    rw [atlasK, hy.card, ← hy.hall]
  renewal v := by
    rw [HarmonyLoom.facia_eq, HarmonyLoom.loom_eq]
    change treat (A := K) _ _ _ = _
    rw [hy.card, ← hy.hall]
    rfl
  pane := relief_facet _
  d := g.d_pos.ne'
  s := g.sound.s_pos.ne'
  brad_ne := g.wide.ne_zero
  link := hy.edition.link
  brad_reads := hy.edition.date.width.wide

variable [Margin] [Fine] [Peaks.OK] [Forecast.Ready] [AxK.Theory] [GenericTheory]

theorem lockFrame (hp : p.OK) (hy : y.OK p)
    (small : p.hall.s ≤ K.real Margin.ceiling)
    (l : ∀ x, p.hall.level (AxK.rev x) = p.hall.level x)
    (o : ∀ x, p.hall.off (AxK.rev x) = p.hall.off x) :
    FrameSafe y.b := by
  rw [← hy.hall] at small l o
  have g := budget hp hy
  exact safe (mold hp hy g) g small l o

end
end Wallet
end

section

open ZoomCalc Silo Wallet

theorem lock [Request] [Design] [Forecast] [Block] [Grain] [Peaks] [Peaks.OK]
    [Aperture] [Vista] [Bell] [Rider] [Loom] [Facia]
    [PiecerAll] [HarmonyLoom] [Keys] [Forecast.Ready]
    [AxK.Theory] [GenericTheory] [Margin] [Fine]
    [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [T.Bridge.Outlook] [Geod.RoundTheory]
    [Province.Trust] : Lock where
  frame hp hs := by
    have depot := hp.depot
    obtain ⟨_,echo⟩ := depot.echo
    obtain ⟨_,ex⟩ := depot.exclusion
    refine lockFrame hp hs (le_trans ?_ hp.margin) ?_ ex.rev
    · rw [depot.s_eq, depot.d_eq, ← season.one]
      apply season.anti
      unfold T.sVal T.hVal T.εVal
      eprice []
    · intro x
      simp only [Hall.level, T.Glide.Ann.level, echo.regular.pitch_rev]

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.lock

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
