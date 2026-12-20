module

public import OAI.NumberTheory.EllipticRank.Ambient.Lighthouse.Beam
public import OAI.NumberTheory.EllipticRank.Ambient.Lighthouse.DeepChart
public import OAI.NumberTheory.EllipticRank.Ambient.Sections.NightSky
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.MapLight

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

open HX.Obj in
private lemma pair_zero (z : Chassis) (p) {X Y : z.C.Obj}
    (f : X ⟶ₕ Y) {o} {i : z.H.Pin o X.wire} (m : i ∈ₕ z.red₂ p f.ker.zone) :
    i.pair 0 ∈ₕ z.red₂ p f.graph.zone := by
  have l : f.ker.prod ⊥ ≤ f.graph := by
    refine Sub.le_iff.mpr (fun x h => ?_)
    rw [Sub.mem_prod,Hom.mem_ker,Sub.mem_bot] at h
    exact Hom.mem_graph.mpr (h.1.trans h.2.symm)
  apply z.Q.red_mono p (show f.ker.zone.prod (⊥ : Y.Sub).zone ≤ _ from Sub.zone_le.mpr l)
  rw [QBar.red_prod]; simp [m]

open Params in
private lemma calm [PrismAPI] (z : Params) (p) :
    (z.stroke (p := p) 0).pen = 1 := by
  rw [← Wind.pen_one]
  congr 1
  have h := z.stroke_add (p := p) 0 0
  simpa using h.symm

namespace Run
open scoped OAI.NumberTheory.EllipticRank.Casting.Run
open Filter Params
variable [PrismAPI] (z : Run) [z.toPlayhouse.OffBook] [z.Starry]
    {t : Printing z.sheets} (col : z.Colored t)
    {p : HPrime} (hp : z.cfg.Has p) {s : Slot} {x : ℝˢ}
include col hp

lemma monochrome [Spectrum.WAPI] (g : Provisions z.p)
    (hs : z.cfg.Live s ∨ z.cfg.Extra s) (hx : z.cfg.Width x) :
    z.base.red₂ p ((z.plates t).ev s x).ker.zone ≤
      z.raft (p := p) (z.cfg.ghost s ⊔ z.cfg.sea) := by
  intro o i m
  have mem := pair_zero z.base p _ m
  rw [col.ev_card hs hx] at mem
  have mx : i ∈ₕ z.base.red₂ p (z.sheets.v x) :=
    z.base.Q.red_mono p ((z.plates t).ev s x).ker.hi m
  rw [z.axis_strip hx.strip] at mx

  let Y := z.cfg.ghost (p := p) s ⊔ z.cfg.sea
  have low : z.cfg.sea ≤ Y := le_sup_right
  have h := z.strip_fits hx.strip
  apply (z.deep_raft g hp (z.aboard_fleet p h mx) low).mpr

  have b := z.lamp hs
  have k : z.CardSound s x s.mu 1 :=
    ⟨b.1,h,z.strip_fits b.mu,z.handy_one⟩
  have l : s.b ≤ z.cfg.bar := by
    rcases hs with t|t
    · trop
    · trop [t.2.2]

  have n : z.cfg.Note s 1 (z.cfg.atPrime p 1) := by
    rw [show z.cfg.atPrime p 1 = 1 by standardize; rfl]
    exact z.cfg.note_one _
  have h₀ : ∀ᶠ ω in z.deep p o, ω.color 0 ∈ₗ Y :=
    (z.deep_raft g hp (Zone.zero_mem _) low).mp (Zone.zero_mem _)
  have u := k.beam (e := 0) l n (by
    rw [calm]
    exact Rod.Sends.mul (Rod.sends_one.mpr le_rfl) (Rod.sends_one.mpr le_rfl))
    hp mem (by rw [calm,Rod.one_pull]) (Rod.sends_one.mpr low) low
  filter_upwards [u,h₀] with ω v a
  rw [Rod.one_hit] at v
  exact v.holds.mpr a

end Run

end OAI.NumberTheory.EllipticRank.Casting
