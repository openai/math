module

public import OAI.AlgebraicGeometry.ZilberPink.Lengths.Data
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ModeEstimates.Drive
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueTerms.ArithmeticShiftProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.RegistryProofs

/-!
# Preparing jobs that cover all scenes

-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Lengths
open OAI.NumberTheory.Transcendence
open scoped OAI.Analysis.Harmonic

open PeriodBounds HodgeBounds DiagramBounds FourierGates VolumeComparison PriceSelection Groups Grid Transport Filter Arena
open OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice
open scoped OAI.NumberTheory.Transcendence.Schanuel

variable {I : Type} {L : Leaf I} {d : PacketField L} {k : ℝ}

namespace Call

variable {b : Call d k} {α β C : ℝ}

abbrev Paid (b : Call d k) (α β : ℝ) := b.c.Paid β (L.δ * k ^ α)

def rank (b : Call d k) := b.P.format b.t b.c.M

private lemma inner {z : ℂ} (hk : 1 < k) (hb : β ≤ 1) (hc : 1 ≤ C)
    (hz : ‖z‖ ≤ Real.exp (-C*k)) : z ∈ specDom (k^β) := by
  rw [specDom, Metric.mem_closedBall, dist_zero_right]
  refine hz.trans (Real.exp_le_exp.mpr ?_)
  have p : k ^ β ≤ k := by
    simpa using Real.rpow_le_rpow_of_exponent_le hk.le hb
  linarith [mul_le_mul_of_nonneg_right hc (zero_le_one.trans hk.le)]

lemma window (v : b.Valid) (q : Probe b.m.Y) (pay : b.Paid α β)
    (hb : β ≤ 1) (hc : 1 ≤ C) :
    ∃ j : ℕ → Job d.K,
      (∀ r, (j r).S true = k ^ β ∧
        (j r).Setup k r b.rank (b.c.M * (L.δ * k ^ α) / k ^ β)) ∧
      ∀ (H : SampleChoice d k) (r : b.RealizationData β C H), ∀ᶠ n in atTop,
        ∀ t, H.passes t → (j n).Near t k n b.rank C b.P.clip b.P.ε (r.sought q) := by

  have := OAI.NumberTheory.Transcendence.PeriodBounds.ResidueTerms.Claims.holds
  have := OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds
  have hk := zero_lt_one.trans v.one
  have he := v.good.ε_pos
  obtain ⟨stage,inc⟩ :=
    Sizing.inclusive (JointEstimates b.n) b.p.N he v.good.T_nonneg (by rw [v.count]; exact le_max_right ..)
      b.P.J_nonneg
  obtain ⟨inv, room, wt, issue, estimate⟩ := inc.issue b.t v.t_pos v.t_le
  have ht := v.good.heat_pos.le
  have M : b.c.M ≤ b.rank := le_max_right ..
  let pp := inv.order k b.m.plate b.p.plan
  have largeD : large b.rank pp.recipe b.P.J b.P.heat room.budget := by
    rw [(issue.secure v.ready).recipe]
    exact estimate _ ht _ (by rw [v.count]; exact le_max_left ..)
  let j := b.c.task β pp q b.P.J b.P.heat
  have form (n) : (j n).Form k n b.rank :=
    render_form (m := counter k (melodies k b.c.η) n) hk (capacity ModeEstimates.choir v.big ..) largeD
      (issue.secure v.ready).width
  refine ⟨j, fun n => ⟨pay.depth, pay.setup _ _ _ _ n _ M (form n)⟩, ?_⟩
  intro H r
  have := OAI.NumberTheory.Transcendence.PeriodBounds.GlobalRecentering.holds
  let w := r.s.c.fuel.ink
  have sh : Shade w b.P.J (k^β) b.P.clip (b.P.ε/4) r.y :=
    shade b.P.D_nonneg v.good.T_nonneg b.P.J_nonneg (by positivity) w v.width_le r.disk
  have roll : ∀ᶠ a in w.season.L,
      Shines (b.c.branchAt β) (d.sel r.pick) b.c.gates pp q b.P.J b.P.heat
        w r.y b.P.clip C b.P.ε (b.P.ε/4) a := by
    refine curtain (song := r.song) (τ := b.P.τ) issue he b.P.J_nonneg v.good.T_nonneg ht
      ?_ v.ready ?_ (r.play.lit.thunder _ q _ _ _ form) ?_ ?_ ?_ ?_ ?_ r.near ?_
    · rw [pay.depth]
      exact Real.rpow_nonneg hk.le _
    · rw [pay.depth]
      exact fun _ => inner v.one hb hc
    · intro θ
      constructor
      · rw [inc.start, v.count]
        exact v.cutoff
      · rw [issue.hT]
        exact r.tune θ
      · rw [issue.hT, inc.δ]
        exact r.self θ
    · rw [wt,mul_zero]
      exact r.play.tip w
    · have f := inc.factor
      rw [v.count] at f
      simpa [v.count] using v.good.small f
    · rw [pay.depth]
      exact r.disk
    · rw [pay.depth]
      exact r.circle
    · rw [pay.depth]
      exact sh
  filter_upwards [w.season.showtime roll]
  rintro _ ⟨a,rfl,ha⟩ t pass
  have sel : d.sel r.pick = (H.ink.draw r.i).σ := by rw [r.matchP, H.sel]
  refine ⟨r.s.c.pod, H.ink.draw r.i, by rw [r.matchS]; exact H.correct _,
    pass.cleared _, ?_, ?_⟩
  · rw [← sel]
    exact r.play.lit.view _ _ _ _ _ _ M
  · rw [← sel]
    exact ⟨r.s.c.fuel.Bin, show Mask.Full r.s.c.fuel.Bin from inferInstance, ha.disc⟩

end Call
end OAI.AlgebraicGeometry.ZilberPink.Lengths
