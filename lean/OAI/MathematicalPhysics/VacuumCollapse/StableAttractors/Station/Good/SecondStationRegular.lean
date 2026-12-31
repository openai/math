module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationHigh -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.FitsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFiniteDifference -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailSmoothAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicReal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra

-- internal

/-!
# High regularity of the remainder on a full patch of the ray

Here we combine two different a posteriori upgrades. In the lower
sector we have conormal remainder bounds via `Deck.tail`.
In the upper sector we have the spacetime jet bounds from wedge-free
augmentation, as the cusp is absent there. The ray singularity for
the remainder is then removable. We include the cusp-free sector
assertion so the high jets of the remainder actually give those of
the metric on that sector. Compare EFill.2.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good

set_option autoImplicit false

noncomputable section

open Set Filter Topology Cyl Wedge

-- begin internal

namespace Ray

variable {c : Source.Config} {S : Station c} {D : Drum}

/-- A fixed patch, fitting inside the cove. -/
theorem reach (h : D.Sound) :
    ∃ δ > (0 : ℝ), ∀ x : X 4, ‖D.rel x‖ ≤ δ → x ∈ D.cove (20 * D.tail) := by
  have r : ContinuousAt (fun y : X 3 => rho D.b (X.tail y)) 0 :=
    ((Weights.rho_reg h.weights).continuous.comp X.continuous_tail).continuousAt
  have v : ContinuousAt (fun y : X 3 => |y 0|) 0 := (continuous_apply 0).abs.continuousAt
  have tail : 0 < 20 * D.tail := mul_pos (by norm_num) h.tail_pos
  have wt : 0 < (D.upper - D.lower + 2) * (20 * D.tail) :=
    mul_pos (by linarith only [h.upper, h.lower]) tail
  simp only [ContinuousAt, X.tail_zero, rho_zero, Pi.zero_apply, abs_zero] at r v
  obtain ⟨δ, hd, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((r.eventually (ge_mem_nhds tail)).and (v.eventually (ge_mem_nhds wt)))
  exact ⟨δ, hd, fun x hx => sub (Metric.mem_closedBall.mpr (by rwa [dist_zero_right]))⟩

structure Site (S : Station c) (D : Drum) (δ : ℝ) : Prop where
  deck : S.Deck D
  fits : Tail.Fits D S.orbit.profile
  patch : ∀ x : X 4, ‖D.rel x‖ ≤ δ → x ∈ D.cove (20 * D.tail)

theorem exists_site [c.Ready] (h : S.Good) : ∃ D, ∃ δ > 0, Site S D δ := by
  obtain ⟨D, deck, fits⟩ := h.exists_deck
  obtain ⟨δ, hd, patch⟩ := reach deck.sound
  exact ⟨D, δ, hd, deck, fits, patch⟩

namespace Site

variable {δ : ℝ} (s : Site S D δ) {x : X 4}
include s

theorem sound : D.Sound := s.deck.sound
theorem center : D.o = focus := s.sound.center
theorem good : S.Good := s.deck.good

theorem small (hx : ‖D.rel x‖ ≤ δ) : x ∈ tube 0.4 :=
  s.sound.bounded (interior_subset (s.sound.cove_full (s.patch x hx)))

theorem clear (hx : ‖D.rel x‖ ≤ δ) (hp : x ∈ D.punct) (hu : D.hi (D.θ x) ≤ D.v x) :
    S.orbit.cusp =ᶠ[𝓝 x] 0 :=
  s.fits.cusp_hi s.center s.sound.weights s.deck.nest.rates hp
    ((s.patch x hx).1.trans (by linarith only [s.sound.tail_small])) hu

theorem clear_above {E : Drum} (ho : E.o = focus) (hb : E.b = S.v)
    (hw : D.upper ≤ E.upper) (hp : x ∈ E.punct) (hx : ‖E.rel x‖ ≤ δ)
    (hu : E.hi (E.θ x) ≤ E.v x) : S.orbit.cusp =ᶠ[𝓝 x] 0 := by
  simp only [Drum.punct, mem_ofPred_eq, Drum.v, Drum.θ, Drum.rel, Drum.hi,
    hb.trans s.deck.nest.rates.symm, ho.trans s.center.symm] at hp hx hu
  exact s.clear hx hp ((Weights.barrier_mono s.sound.weights _ hw).trans hu)

theorem inner (hx : ‖D.rel x‖ ≤ δ) : rad (S.orbit.phi x) < 1 :=
  lt_of_le_of_lt ((s.good.solves.charts.phi_tube (by norm_num)).mpr (s.small hx)) (by norm_num)

variable [c.Ready]

local notation "k" => (c.r + 2001 : ℕ)

/-- Bounds on jets off the ray, local to finite points. -/
theorem jets {y : ℋ (X 4)} (cv : Cv y x)
    (hy : Ev (‖D.rel y‖ ≤ δ)) (hp : Ev (y ∈ D.punct)) :
    ordinary.Sym k S.orbit.tail y 1 1 := by
  by_cases hw : Ev (y ∈ D.wedge)
  · -- Wedge: tail expansion (weight high enough for bounded ambient jets).
    have high : (k : ℝ) ≤ Tail.order c := by
      unfold Tail.order
      push_cast
      linarith only [s.good.source.deep_α]
    exact s.deck.tail.smooth.raw (Ev.all s.sound) high ((Ev.all trivial).and (hw.and hp))
  -- Above: uniform dark bounds in Eulerian coordinates.
  have dark : Ev (S.orbit.cusp =ᶠ[𝓝 y] 0) := by
    evt [hy, hp, Ev.not_iff.mpr hw] with hy hp hn
    rw [s.sound.wedge_on_cove (s.patch _ hy)] at hn
    exact s.clear hy hp (le_of_not_ge hn)
  have lab : ordinary.Sym k (S.g .inner) (S.orbit.phi y) 1 1 := by
    obtain ⟨C, bound⟩ := s.good.dark
    have pt := (hy.and dark).mono fun h =>
      bound _ (s.inner h.1) (by rw [s.good.solves.charts.psi_phi]; exact h.2)
    refine .of_one_cost (.of_ev (pt.mono fun h => h.1.lower (by norm_cast; omega)))
      fun w hw _ => ?_
    norm_cast at hw
    exact .of_const (C := C) (pt.mono fun h => by simpa using h.2 w (by omega))
  have map := (CvJet.fixed (s.deck.phi x trivial) cv).sym.drift
  refine (lab.comp (map.lower le_top).fits_one).congr (dark.mono fun h => ?_)
  exact h.mono fun z hz => show S.orbit.G z - S.orbit.cusp z = S.orbit.G z by
    rw [hz, Pi.zero_apply, sub_zero]

theorem high (hx : ‖D.rel x‖ < δ) : CAt (c.r + 2000) S.orbit.tail x := by
  rw [show (c.r : ℕ∞) + 2000 = ((c.r + 2000 : ℕ) : ℕ∞) by simp]
  have near : ∀ᶠ y in 𝓝 x, ‖D.rel y‖ ≤ δ :=
    ((X.continuous_tail.sub continuous_const).norm.continuousAt).eventually (ge_mem_nhds hx)
  refine cat_removable (S := D.punct) ?_ ?_ ?_ ?_
  · refine near.mono fun y hy => ?_
    have mem : rad y ≤ 1 := le_trans (s.small hy) (by norm_num)
    exact (s.good.host.tail_reg y ⟨mem, trivial⟩).continuousAt
  · refine near.mono fun _ hy hp => ?_
    have jets := s.jets cv_const (Ev.all hy) (Ev.all hp)
    exact (Ev.const_iff.mp jets.uc.ev_nat).lower (by exact_mod_cast le_rfl)
  · intro w hw
    refine uniform_of_follows (fun _ _ h _ hyp hp => (hyp hp).trans h) (fun y cy => ?_)
    by_cases hp : Ev (y ∈ D.punct)
    · have jets := s.jets cy (cy.ev near) hp
      obtain ⟨C, h⟩ := jets.bound_one w (by exact_mod_cast hw)
      exact ⟨C, h.mono fun h _ => by simpa using h⟩
    exact ⟨0, (Ev.not_iff.mpr hp).mono fun hn hy => (hn hy).elim⟩
  · exact dense_avoid_level (X.tailL 3).toLinearMap
      (fun y => ⟨X.cons 0 y, X.tail_cons 0 y⟩) (by simp [X]) D.o

end Site
end Ray

-- end internal

variable {c : Source.Config} [c.Ready] {S : Station c} (h : S.Good)
include h

/-- Cusp-free even above the graph of any higher drum with same rates and center. -/
public theorem clear_high :
    ∃ w : ℝ, ∃ δ > (0 : ℝ), ∀ D : Drum, D.o = focus → D.b = S.v → w ≤ D.upper →
      ∀ x ∈ D.punct, ‖D.rel x‖ ≤ δ → D.hi (D.θ x) ≤ D.v x →
        S.orbit.cusp =ᶠ[𝓝 x] 0 := /-impl-/ by
  obtain ⟨D, δ, hd, site⟩ := Ray.exists_site h
  exact ⟨D.upper, δ, hd, fun _ ho hb hw _ => site.clear_above ho hb hw⟩

/-- All-direction regularity of the aligned remainder on a patch of the ray. -/
public theorem tail_high :
    ∃ δ > (0 : ℝ), COn (c.r + 2000) S.orbit.tail {x | dist (X.tail x) focus < δ} := /-impl-/ by
  obtain ⟨D, δ, hd, site⟩ := Ray.exists_site h
  refine ⟨δ, hd, fun x hx => site.high ?_⟩
  rw [Drum.rel, site.center, ← dist_eq_norm]
  exact hx

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good
