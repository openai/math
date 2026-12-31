module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.North
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Dial
public import OAI.NumberTheory.Langlands.Probe.PricingAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Pole.OnAir
import OAI.NumberTheory.Langlands.ArithmeticShtukas.NorthWork.Recovery
import OAI.NumberTheory.Langlands.ArithmeticShtukas.NorthWork.Sound
import OAI.NumberTheory.Langlands.ArithmeticShtukas.NorthWork.Invoice
import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast

/-!
North clearance.

A pole gives a uniform system of sonars for the year stations at different
widths. We use it both to recover slim phase bounds and, for seeds at aglet
roots, to get bounded masses. For the latter, the hears use the *same*
invoices across widths, and the rank limit from one width controls the roll
length at any width.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.NorthWork

open LatticeModifications Probe Sweep ArithmeticGeometry.Langlands.Slot Filter Topology _root_.CategoryTheory
open Emission Reservoir Supply PIT Sleeve
open scoped Water Ac CloudYears

section

variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι}
  {A : ι → Cloud} [∀ i, QLinear (A i).C] {U : UFrame ι}
  {x : Auric K S A U} (h : x.Bright) {d : ℕ} (p : x.Pole d)

abbrev root (x : Auric K S A U) (a : Aglet ι) (g : x.shore.Grown (a.root _)) : x.V :=
  (⟨_, g⟩, 0)

def receipt (v : x.V) : Context x.gear Idle where
  stamp := {
    mark := x.m.mark x.F
    aux := fun i => x.x.stampAux i ((x.m.scale i).payment (x.m.mark x.F i)) }
  pre := v.1.val.sheet v.2

def invoice (v : x.V) (u : ℚ) : Sheet x.gear.N Idle :=
  (receipt v).sheet * p.sheet u

def fee (w : Width) (v : x.V) (u : ℚ) :=
  len (x.bill w).reader.heart.C ((x.bill w).roll.obj v (p.wave w u))

lemma paid (w : Width) (v : x.V) (u : ℚ) {k} (t : Peak x.gear U (invoice p v u).box k) :
    fee p w v u = k :=
  length_of_peak ((x.x.years w).viewer x.m) (fun i => (A i).armor.scale _)
    ((x.bill w).plate v (p.sheet u)) t

include h

lemma production (w : Width) :
    ∃ b, (x.bill w).Production x.F.cone b :=
  (h.ship.sweet w).production

lemma peak (w : Width) {t u : ℚ} (lt : t < u) :
    ∃ k, ∀ a g, a.width = x.b.width (-t) →
      Peak x.gear U (invoice p (root x a g) u).box k := by
  obtain ⟨_, showtime⟩ := production h w
  obtain ⟨_, _, day⟩ := h.ship
  obtain ⟨_, age⟩ := day w
  obtain ⟨_, pos⟩ := age.bright
  have white : x.F.White (x.b.width (-t) + (p.sheet u).tag.width) := by
    rw [p.tag, ← x.b.width_add]
    exact h.pos.white (by linarith)
  obtain ⟨k, crest⟩ := peak_uniform showtime.toSetup rfl ((x.x.years w).lamp x.m)
    pos (p.wave w u) (x.b.width (-t)) white
  exact ⟨k, fun a g e => crest (root x a g) e (root_rank U x.gear a)⟩

lemma fee_uniform (t u : ℚ) :
    ∃ k, t < u → ∀ w a g, a.width = x.b.width (-t) → fee p w (root x a g) u = k := by
  by_cases lt : t < u
  · obtain ⟨k, crest⟩ := peak h p ⟨1,one_pos⟩ lt
    exact ⟨k, fun _ w a g e => paid p w (root x a g) u (crest a g e)⟩
  · exact ⟨0, fun l => (lt l).elim⟩

lemma sonar_true (w : Width) : (Auric.sonar p.rods w).TruePrice := by
  obtain ⟨_, showtime⟩ := production h w
  exact sound_price showtime.valid (p.rods w) h.pos

lemma note (w : Width) (v : x.V) {t : ℚ} (e : v.1.val.width = x.b.width (-t))
    {u} (lt : t < u) :
    Note (Auric.sonar p.rods w) ((x.gen w).obj v) u (fee p w v u) := by
  obtain ⟨_, showtime⟩ := production h w
  exact sound_note showtime.valid (p.rods w) u v (p.live h.pos w lt v e)

include p

lemma late [FundingAPI] : ∀ᶠ t in atBot, x.North t := by
  filter_upwards [recover_narrow d UpperHalfPlane.I (show 0 < 1/128 by norm_num)] with t narrow
  constructor
  · intro w v e
    rw [neg_div]
    exact narrow (sonar_true h p w) (fun _ lt => (note h p w v e lt).1)
  · choose k hk using fee_uniform h p t
    obtain ⟨b, m⟩ := recover_mass d UpperHalfPlane.I t k
    refine ⟨b, fun w a g e => m (sonar_true h p w) (fun u lt => ?_)⟩
    exact ((note h p w (root x a g) e lt).2.trans (hk u lt w a g e)).le

end

public theorem north [Forge.DialLaw] [FundingAPI] : NorthLaw := by
  intro _ _ _ _ K _ ι S A _ U _ x h
  obtain ⟨q, s, ages⟩ := h.ship
  have days : x.Days (x.F.light s) := ⟨q, s, rfl, ages⟩
  obtain ⟨p⟩ := days.pole h.pos
  exact late h p

end OAI.NumberTheory.Langlands.ArithmeticShtukas.NorthWork
