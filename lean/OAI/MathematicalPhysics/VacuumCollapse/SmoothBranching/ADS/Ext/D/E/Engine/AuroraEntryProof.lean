module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.AuroraEntryTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.AuroraWeaveTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.ShellTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Hall.EntryPaint
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Weft
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.BandSlowPaid
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Guide.BandPreWick
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Calendar admission and actual window fees

For ADS `dann`, F.D. Assembly of `EntryTheory` and `WeaveTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false

noncomputable section

section

open ZoomCalc Place Aurora Elastic Elastic.Symbol G.Head
open scoped FastAdd

lemma Guide.gleam_le {s t} (h : s = .late → t = .late) : gleam t ≤ gleam s := by
  unfold gleam
  split <;> split
  · exact le_rfl
  · norm_num
  · exact (‹_ ≠ _› (h rfl)).elim
  · exact le_rfl

variable [Request] [Design] [Forecast]

lemma band_margins {m : Menu} (h : G.Hue m) {f : ℝ} (p : 0 < f) :
    f * h.band.grid < f * h.band.gap * 256.99 ∧
    f * h.band.gap * 256.99 ≤ f * h.band.pulse ∧
    f * h.band.pulse ≤ 0.1 * (f * db m) := by
  unfold G.Band.pulse G.Band.grid
  have hp := mul_pos p h.band.gap_pos
  refine ⟨by linarith only [hp], by linarith only [hp], ?_⟩
  rw [mul_left_comm (0.1 : ℝ)]
  refine mul_le_mul_of_nonneg_left (le_trans (b := 257 * G.Spice.long m) ?_ ?_) p.le
  · linarith only [h.band.gap_le_long]
  · eprice []

namespace Aurora.Hall

/-! ## Fanfare given hall conditions -/

variable [Zoom] {b : Book} {j : Jar b}
variable {s : Show j} {k : Stem j.a}

/-- Further conditions on tolls and stage luminosity threshold. -/
structure Rates (j : Jar b) : Prop where
  lo (h t) : b.f * h.band.grid < j.toll h t
  hi (h t) : j.toll h t ≤ 0.1*b.d
  hard {s t X r} : (s = .late → t = .late) → j.hard s X r → j.hard t X r

lemma fresh {f : Fuse b.page} (hf : f.Ready s) (t) :
    Fresh f.date (f.bump t) := by
  intro z v
  funext tag
  unfold Fuse.bump
  split
  next h =>
    have nz := hf.root_cut (by rw [← h.1]; rfl)
    rw [z] at nz
    exact (Nat.lt_irrefl _ nz).elim
  · rfl

lemma fee (d) (vis : k.r.Visible k.x) :
    s.fee d k = pigment s d k := by
  rw [pigment, paint, theme_page _ k vis]; rfl

namespace Adapted

variable [Wire] (A : Adapted s)
include A

lemma presence (w : Warm j) : s.Presence where
  lattice _ _ := A.lattice
  ticket _ _ _ _ _ u := ⟨A.int_e u, int u⟩
  glow _ _ p := ⟨w.shining p, A.range p⟩
  copy _ _ _ _ _ u := ⟨A.copy_shining w u, A.copy_range u⟩
  shift _ hf _ k _ t := reshape_word _ _ k (fresh hf t)
  slip q _ _ u o t := A.slip u o q t

omit [Wire] in
lemma sunny (w : Warm j) (r : Rates j) : s.Sunny where
  reg := A.reg
  toll := r.lo
  showOk := A.ok
  young _ _ _ _ _ := A.young
  nonzero _ _ _ p := right_ne_zero_of_mul (A.dye_unit_g w p ▸ one_ne_zero)

lemma purse [ElemTheory] (r : Rates j) : s.Purse where
  spark _ _ o h wx _ _ _ tr u := by
    simp only [fee _ u.visible]
    exact A.spark o wx u (A.gallery h tr)
  ratio _ _ h _ _ _ _ tr tr' u u' price shift := by
    simp only [fee _ u.visible]
    exact A.ratio u.entry (A.gallery h tr) u'.entry (A.gallery h tr') price shift
  ruler _ _ q u o := by
    obtain ⟨_, slow, eq⟩ := A.ruler u o q (r.hi ..)
    exact ⟨_, slow, fun t ht v => by rw [fee _ v.visible, eq t ht v]⟩
  head _ hf _ _ t u v := by
    rw [fee _ v.visible, fee _ u.visible]
    exact A.head_paint _ _ (fresh hf t) u v

end Adapted

variable [Size] [Socket] [Wire] [ElemTheory]

lemma Advance.widens {t} (B : Advance s t) : s.Widens t where
  call _ := B.call
  contract _ := B.contract
  admits _ _ := B.admit
  canvas _ := B.canvas

variable (h : Hall j)
include h

lemma widens (r : Rates j) {e e' : Age} (he : e.Valid b) (he' : e'.Valid b)
    (d : e.Widens e') : (e.showing j).Widens (e'.showing j) :=
  Advance.widens ⟨h.adapt (he.showing h.pos j).sound, (he'.showing h.pos j).sound, rfl,
    d.program he he' h.pos j.a, d.late he he', fun _ => r.hard (d.late he he')⟩

lemma fanfare [ArcTheory] [GenericTheory] [IntegrationTheory] [FourierTheory] [ClockTheory]
    (r : Rates j) (w : Warm j) (u : j.Usher) : j.Fanfare where
  usher := u
  grammar _ hs := (h.adapt hs).grammar
  presence _ hs := (h.adapt hs).presence w
  admission _ hs := (h.adapt hs).admission w (u.sturdy hs)
  fullFare _ hs _ hf _ _ := ((h.adapt hs).sunny w r).paid hf
  purse _ hs := (h.adapt hs).purse r
  widens _ _ := h.widens r
  exit _ hs :=
    ⟨fun _ _ _ _ _ => (h.adapt hs).exit, fun _ _ _ _ _ t ne sh => (h.adapt hs).exit_one t sh ne⟩
  curtain_plus _ hs _ _ _ _ _ _ := (h.adapt hs).cover
  weight := Entropy.weight h

end Aurora.Hall

/-! ## Getting the hall and rates -/

variable [Touch.Battery] [FrameTheory] [Flute] [Boards] [Quill] [Wicket] [Ingot]

namespace Guide
open scoped XPay

variable [Zoom] {i : G.Issue} {z : Slip} {r : Oracle} {j : Jar (.openSet i.y i.h)}
variable (g : Guide i z r j)
include g

lemma rates : Hall.Rates j where
  lo h t := by
    have c := band_margins h (by eprice [i.y.pos] : 0 < i.y.f)
    by_cases k : t = dims.stamp
    · rw [k, g.stamp]
      exact c.1.trans_le c.2.1
    rw [g.toll h k]
    exact c.1
  hi h t := by
    have c := band_margins h (by eprice [i.y.pos] : 0 < i.y.f)
    by_cases k : t = dims.stamp
    · rw [k, g.stamp]
      exact c.2.2
    rw [g.toll h k]
    exact c.2.1.trans c.2.2
  hard k := by
    rw [g.hard, g.hard]
    exact fun p a v w x lt => p a v w x (lt.trans_le (gleam_le k))

lemma hall [Pen.Press] [Geo.Camera] [G.Heads] [G.Streams] (u : j.Usher) :
    Nonempty (Aurora.Hall j) := by
  obtain ⟨_, t⟩ : ∃ s : Sprite (.openSet i.y i.h) j.g,
      j.a.Credential s (testPack (program i)) Touch.Battery.tests := by
    rw [g.roll]
    obtain ⟨_, _, t⟩ := g.sprite
    exact ⟨_, t⟩
  refine ⟨⟨_, t.toActive, t.ready, t.toVenue, t.tariff, t.meter, t.toBells, t.gap, t.receipt,
    t.change, u.geometry, ?_, ?_, ?_⟩⟩
  · rw [g.roll]
    exact g.credible.receipt.well.register
  · rw [g.roll]
    exact g.credible.ready.streams
  rw [g.width]
  change i.y.f * db i.y.page * _ ≤ _
  xpay i.y.pos []

lemma warm [Geo.Camera] [G.Calendar] [Size] [G.Shell] (u : j.Usher) : Hall.Warm j := by
  have w := g.wick
  exact ⟨fun h => (w.works h).2, w.late, fun h => u.soft h⟩

end Guide

variable [Pen.Press] [Geo.Camera] [G.Heads] [G.Streams] [G.Calendar]
variable [Size] [Socket] [G.Shell] [ClockTheory]
variable [ArcTheory] [IntegrationTheory] [FourierTheory] [ElemTheory] [Wire]

public theorem makeEntryTheory [GenericTheory] : EntryTheory where
  fanfare g u :=
    let ⟨h⟩ := g.hall u
    h.fanfare g.rates (g.warm u) u

public theorem makeWeaveTheory [Pane.Factory] : WeaveTheory where
  weave g d :=
    let ⟨h⟩ := g.hall d.fanfare.usher
    Weft.weave h (g.warm d.fanfare.usher) d

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.D.E.Engine.makeEntryTheory
  SmoothBranching.ADS.Ext.D.E.Engine.makeWeaveTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
