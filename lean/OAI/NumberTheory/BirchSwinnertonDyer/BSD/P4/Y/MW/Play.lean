module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Pitch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Table.Decodes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteAction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Reed.Play
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Air.Shell
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Heat.Middle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Halo.Halo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Pad.Fill
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Peal.Choir
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Cue.Couple
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Move.Ride
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Ledger.Ledger
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Compass.Case

/-!
# Assembling the grid estimates
-/

set_option autoImplicit false
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW

open Common P2 Filter Masks Ledger

variable {M : Dyad} {g : Pipe M} {I : Type} [Fintype I] {R : Grid M Ω I}
variable {s : Scroll g R} {u : ℚ}

private lemma archSeries (tr : s.TrueReadings) (hu : 0 < u)
    (e : Ω →+* ℂ) {c} (bu : Sharp M c) :
    (g.table u R).Series 8 (fun U => U.LocalRec e (u*c)) := by
  obtain ⟨F, ink⟩ := s.hasInk
  obtain ⟨G, sep, offers⟩ := bu R e
  refine ⟨G, sep, fun A ha t ht => ?_⟩
  have song := Scroll.song g R ha hu t ht
  obtain ⟨_, val, -⟩ := (Scroll.quote ink tr song offers one_pos).exists
  refine ⟨val.full, fun ε hε => ?_⟩
  filter_upwards [Scroll.quote ink tr song offers hε] with _ ⟨v, cost⟩
  exact ⟨_, v.inv.map e, cost⟩

private lemma cheap {f d} (hd : 0 < d) (h : Budget f d M)
    (sg : g.Scored) : Pays g (finalFare f) := by
  intro I _ R u hu
  obtain ⟨s, tr⟩ := sg.readings R
  obtain ⟨G, sep, plays⟩ := Halo.globalPlayers R
  obtain ⟨F, E, direct⟩ := Scroll.direct tr (h.global sep plays) hu
  have up : 0 ≤ (u:ℝ) := by exact_mod_cast hu.le
  have sharp_nn v := mul_nonneg up (due_nonneg f M v)
  have pos : 0 ≤ Pole.uniform ((u:ℝ) • coarse f d M) := by
    rw [← Pole.uniform_zero, Pole.uniform_le]
    exact fun v => mul_nonneg up (coarse_nonneg f hd M v)
  refine ⟨M.width_pos hu, fun _ => by rw [g.table_dep]; positivity, ?_, ?_, ?_,
    Pole.isPin_uniform _, ?_⟩
  · simp [Pipe.table_dep, Dyad.width, ← Nat.card_eq_fintype_card, R.card, mul_comm]
  · exact .direct (by decide) pos (Pole.isPin_uniform _) direct
  · rw [← Pole.uniform_zero, Pole.uniform_le]
    intro v
    rw [final_bill]
    exact mul_nonneg (by norm_num) (sharp_nn v)
  intro x
  rw [Pole.uniform_inl, final_bill]
  cases hx : x.base with
  | finite p =>
    have := direct.localFull pos x
    rwa [Pole.uniform_inl, Finsupp.smul_apply, smul_eq_mul, hx,
      coarse_finite, Nat.cast_ofNat] at this
  | infinite v =>
    obtain ⟨j, hj⟩ := AbsPlace.IsArch.exists_complex hx
    have := (archSeries tr hu j.toRingHom h.1).localFull (sharp_nn _) x.abs hj
    rwa [Nat.cast_ofNat] at this

public theorem concert : Nonempty Suite := by
  have H := Halo.haloes
  have R := Reed.reeds
  have A := Air.airborne R.basalt
  have E := Peal.echoes Pad.padded H
  obtain ⟨f, d, hd, h⟩ := Ledger.reserve R A (Heat.heated H A.1)
  choose g sg using Compass.scores
  obtain ⟨C, pos, hc⟩ := Cue.cue A E
  exact ⟨⟨g, finalFare f, C, pos,
    fun M => cheap hd (h M) (sg M),
    fun M => hc _ (sg M).toKeyed,
    (Move.mobile A E).mono fun _ ht M => ht _ (sg M).toKeyed⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW
