module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondLineup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondLobbyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI

-- internal

/-!
# Beams through horizon crossing

A prepared beam on a deck has its terminal cut beyond the horizon.
Also relate its sail record to the station ray geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job

set_option autoImplicit false
public section
noncomputable section

open Set Filter Topology Ray Cyl Veil Kernel
variable {c : Source.Config} {j : Job c}

/-- Port for arbitrary label. -/
@[expose] def port (j : Job c) (i : j.Id) (x : Pt) := Port.onAxis (j.beam i).a x

lemma port_time (j : Job c) (i : j.Id) (x : Pt) : (j.port i x).time = x 0 := /-impl-/
  rfl

lemma nominal_port (j : Job c) (i : j.Id) : j.port i (j.beam i).o = j.nominal i := /-impl-/
  rfl

lemma port_aim (j : Job c) (i : j.Id) {x : Pt} (hx : Label x) :
    j.root.aim (j.port i x) = Sky.phase j.G ((j.beam i).a.pos (x 0)) (X.tail x) := /-impl-/
  congrArg (Sky.phase j.G _) (ang_of_mem hx)

lemma port_hit (j : Job c) (i : j.Id) {x : Pt} (hx : Label x) (t : ℝ) :
    (j.port i x).hit j.root.glass t = (j.beam i).a.fire j.G x t := /-impl-/
  congrArg (fun d => Sky.hit j.G ((j.beam i).a.pos (x 0)) d t) (ang_of_mem hx)

lemma port_q (j : Job c) (i : j.Id) {x : Pt} (hx : Label x) (t : ℝ) :
    (j.port i x).q j.root.glass t = (j.beam i).a.q j.G x t := /-impl-/
  congrArg (fun d => Sky.q j.G ((j.beam i).a.pos (x 0)) d t) (ang_of_mem hx)

namespace Venue
variable [c.Ready] {v : Venue j} {i : j.Id} {x : Pt} {t : ℝ}
local notation "W" => (32 * j.w)

namespace Prepared
variable (hv : v.Prepared) (hd : j.root.Deck j.D)
include hv hd

lemma clear (i : j.Id) : (j.beam i).tube j.G W ⊆ j.root.clear := /-impl-/ by
  intro x hx
  exact hd.good.mem_clear (hv.ray i hx) (hd.punct_iff.mp (hv.avoids i hx))
    (mem_interior_iff_mem_nhds.mpr ((hv.beam i).metric hx))

lemma segment (hx : x ∈ Labels (j.beam i).o W) (ht : t ≤ (j.beam i).hi) :
    Segment j.root.glass (x 0) t (j.root.aim (j.port i x)) j.root.clear := /-impl-/ by
  rw [j.port_aim i hx.1]
  refine ⟨((hv.beam i).clear x hx t ht).1, fun u hu =>
    hv.clear hd i (Beam.fire_mem hx (hu.2.trans (max_le ((hv.beam i).lt_hi hx).le ht)))⟩

lemma segment_tube (hx : x ∈ Labels (j.beam i).o W) (ht : t ≤ (j.beam i).hi) :
    Segment j.root.glass (x 0) t (j.root.aim (j.port i x)) (tube 1) := /-impl-/
  (hv.segment hd hx ht).subset Station.clear_subset_tube

omit [c.Ready] in
lemma arena {y : Pt} (hy : y ∈ (j.beam i).tube j.G W) (he : j.root.airGap y ≤ 0) :
    y ∈ interior j.arena := /-impl-/ hd.air_interior he (hv.avoids i hy)

set_option linter.unusedSectionVars false in -- uniform deck API
lemma terminal (hx : x ∈ Labels (j.beam i).o W) :
    0 < j.root.airGap ((j.beam i).a.fire j.G x (j.beam i).hi) := /-impl-/
  lt_of_not_ge fun he =>
    (hv.beam i).exit x hx (subset_closure (interior_subset (hv.arena hd (Beam.fire_mem hx le_rfl) he)))

lemma gap_le (hx : x ∈ Labels (j.beam i).o W) (hi : j.root.airGap (j.port i x).1 < 0)
    (hu : t ≤ (j.beam i).hi) :
    j.root.airGap ((j.beam i).a.fire j.G x t) ≤ 0 ↔ t ≤ j.root.reach (j.port i x) := /-impl-/ by
  rw [← j.port_hit i hx.1]
  have pilot := hd.good.aim_pilot hi (ne_zero_of_mem_shell hx.1)
  rw [port_time] at pilot
  exact pilot.land_le hd.good (hv.segment_tube hd hx hu)

lemma after (hx : x ∈ Labels (j.beam i).o W) (hi : j.root.airGap (j.port i x).1 < 0) :
    j.root.reach (j.port i x) < (j.beam i).hi := /-impl-/
  lt_of_not_ge fun he => (hv.terminal hd hx).not_ge ((hv.gap_le hd hx hi le_rfl).mpr he)

omit hd [c.Ready] in
lemma center_mem (i) : (j.beam i).o ∈ Labels (j.beam i).o W := /-impl-/
  ⟨(hv.beam i).center, by rw [dist_self]; have := hv.pos; positivity⟩

lemma reach_hi (i : j.Id) : j.root.reach (j.nominal i) < (j.beam i).hi := /-impl-/
  hv.after hd (hv.center_mem i) (hv.lineup.sight i).inside

lemma arc_mem (hx : x ∈ Labels (j.beam i).o W) (hi : j.root.airGap (j.port i x).1 < 0)
    (ht : t ≤ j.root.reach (j.port i x)) :
    (j.beam i).a.fire j.G x t ∈ interior j.arena := /-impl-/ by
  have hu := ht.trans (hv.after hd hx hi).le
  exact hv.arena hd (Beam.fire_mem hx hu) ((hv.gap_le hd hx hi hu).mpr ht)

lemma nominal_mem (ht : t ≤ j.root.reach (j.nominal i)) :
    (j.nominal i).hit j.root.glass t ∈ interior j.arena := /-impl-/ by
  rw [← j.nominal_port i, j.port_hit i (hv.center_mem i).1]
  exact hv.arc_mem hd (hv.center_mem i) (hv.lineup.sight i).inside ht

-- begin internal

private lemma port_record (hx : x ∈ Labels (j.beam i).o W) (hi : j.root.airGap (j.port i x).1 < 0)
    (hf : j.root.airLabel (x 0) (j.root.aim (j.port i x)) ∉ j.root.poles) :
    (v.sail i).store x = j.root.record (j.port i x) := by
  let ζ := (v.sail i).store x
  have hp := hd.good.aim_pilot hi (ne_zero_of_mem_shell hx.1)
  obtain ⟨t, ht, -⟩ := exists_follows (eventually_le_atBot (0 : ℝ)).frequently
  let z : ℋ Pt := X.cons t ζ
  have hs := hv.sail i
  have h := (hs.error z ht (Ev.all ⟨x, hx, by simp [z, ζ]⟩)).val
  have hg : Cv (Sail.gain j.D (z 0)) 0 := by
    simp only [Sail.gain, z, X.cons_zero, hd.nest.rates]
    exact Station.Pilot.cvpow (Station.Pilot.cv_depth hd.good ht)
      (mul_pos (by norm_num) (hd.good.source.weights 0).1)
  have ha := (h.cv_zero hg).post X.continuous_tail.continuousAt
  have e : (v.sail i).load ζ = x := (hs.store x hx).2.self_of_nhds hx.1
  simp only [z, Pi.sub_apply, Sail.send, X.tail_cons, e, X.cons_zero,
    ← j.port_hit i hx.1, X.tail_sub, id_eq, Wedge.tail_uncom, hd.sound.center, hd.nest.rates,
    Port.hit, Sky.hit, event, X.tail_zero] at ha
  have hb := (hd.good.frost_limit (hp.tube_mem hd.good) hp.ne hf).comp ht
  symm
  refine sub_eq_zero.mp (tendsto_nhds_unique ?_ ha)
  exact ((continuous_fst.tendsto _).comp hb).sub tendsto_const_nhds

-- end internal

/-- The stored sail position is indeed the asymptotic record. -/
lemma record (i : j.Id) :
    (v.sail i).store (j.beam i).o = j.root.record (j.nominal i) := /-impl-/
  hv.port_record hd (hv.center_mem i) (hv.lineup.sight i).inside (hv.lineup.sight i).tail

end Prepared

namespace Central

variable {R : ℝ} (hv : v.Central R) (hd : j.root.Deck j.D)
variable (hx : x ∈ Labels (j.beam i).o (32 * j.w))
include hv hd hx

omit [c.Ready] hd in
lemma port_rad : (j.port i x).1 ∈ tube R := /-impl-/
  (hv.ordinary i x hx).1.rad.le

lemma port_inside : j.root.airGap (j.port i x).1 < 0 := /-impl-/
  hv.lobby.inside hd.good (hv.port_rad hx)

lemma port_after : j.root.reach (j.port i x) < (j.beam i).hi := /-impl-/
  hv.toPrepared.after hd hx (hv.port_inside hd hx)

lemma port_record : (v.sail i).store x = j.root.record (j.port i x) := /-impl-/ by
  apply hv.toPrepared.port_record hd hx (hv.port_inside hd hx)
  rw [← j.port_time i x, hv.lobby.past_eq hd.good (hv.port_rad hx)]
  exact (hv.ordinary i x hx).1.past

end Central
end Venue

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job
