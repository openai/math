module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPathDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPoint
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flow
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PathAux
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Smooth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import Mathlib.Analysis.Calculus.TangentCone.Prod
-- end internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Propagation along Hamiltonian rays

Paths (`traj`, regularity `RayPath`) and transport (`transport`, regularity
`Track`). Local, and global on a spatially periodic slab. The true sign
agrees with `Ray.flow` for metrics with matching principal jets.

No regularity off the path beyond that indicated in the predicates.
In particular principal coefficients need not be symmetric *near*
the path; one must take some care with the subprincipal transport if
changing extensions.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false
open scoped Accelerate FastAdditive

open StableAttractors.Extensions

open Ray (Phase event freq)
open scoped Matrix.Norms.Elementwise
open Torus Set _root_.Filter Topology
open PathAux -- internal

variable {q : X 4 → WP} {e : Bool} {s t u : ℝ} {z : Phase 3} {k : ℕ∞}

theorem traj_self (q : X 4 → WP) (e : Bool) (s : ℝ) (z : Phase 3) :
    traj q e s s z = z := /-impl-/
  Ode.flow_self

namespace RayPath

theorem of_flows
    (hf : Ode.Flows (fun r => Ray.hamil (ham q e r)) s t z)
    (hr : ∀ r ∈ uIcc s t, CAt 2 q (event r (traj q e s r z)))
    (hg : ∀ r ∈ uIcc s t, (q (event r (traj q e s r z))).Good) :
    RayPath q e s t z := /-impl-/ by
  exact ⟨hf, fun r h => reg_ne (hr r h) (hg r h) (hf.mono h).regular, hg, hr⟩

theorem self (e : Bool) (hz : z.2 ≠ 0)
    (hr : CAt 2 q (event s z)) (hg : (q (event s z)).Good) :
    RayPath q e s s z := /-impl-/ by
  have hm : Mode q s z := ⟨hz, hg, hr⟩
  exact ray_seg.mpr (Seg.self (hm.reg e) hm)

theorem of_solution {Z : ℝ → Phase 3} (hi : Z s = z)
    (hz : ∀ r ∈ uIcc s t, (Z r).2 ≠ 0)
    (hr : ∀ r ∈ uIcc s t, CAt 2 q (event r (Z r)))
    (hg : ∀ r ∈ uIcc s t, (q (event r (Z r))).Good)
    (hd : ∀ r ∈ uIcc s t,
      HasDerivWithinAt Z (Ray.hamil (ham q e r) (Z r)) (uIcc s t) r) :
    RayPath q e s t z ∧ ∀ r ∈ uIcc s t, traj q e s r z = Z r := /-impl-/ by
  have hm (r) (h : r ∈ uIcc s t) : Mode q r (Z r) := ⟨hz r h, hg r h, hr r h⟩
  rw [ray_seg]
  exact Seg.of_sol hi fun r h => ⟨hm r h, (hm r h).reg e, hd r h⟩

variable (h : RayPath q e s t z)
include h

theorem start_ne : z.2 ≠ 0 := /-impl-/
  (ray_seg.mp h).start.1

theorem end_ne : (traj q e s t z).2 ≠ 0 := /-impl-/
  h.ne t right_mem_uIcc

theorem mono (hu : u ∈ uIcc s t) : RayPath q e s u z := /-impl-/
  ray_seg.mpr ((ray_seg.mp h).mono hu)

theorem deriv : HasDerivAt (fun r => traj q e s r z)
    (Ray.hamil (ham q e t) (traj q e s t z)) t := /-impl-/
  h.flows.hasDerivAt

theorem deriv_lift :
    let p := fun r => liftCov q e r (traj q e s r z)
    HasDerivAt p (hamVec q (p t).1 (p t).2) t := /-impl-/ by
  have h1 := h.c2 t right_mem_uIcc
  have hg := h.good t right_mem_uIcc
  have h2 := (cAt_liftCov h1 (hg.2 _ h.end_ne) e).diff (by decide)
  have d := h2.along_path ((hasDerivAt_id' t).prodMk h.deriv) rfl
  rw [fderiv_liftCov (h1.diff (by decide)) hg h.end_ne] at d
  exact d

theorem deriv_event :
    ∃ v, HasDerivAt (fun r => event r (traj q e s r z)) v t ∧
      Lightlike (q (event t (traj q e s t z))).metric dtCov v := /-impl-/ by
  refine ⟨_, ?_, hamil_lightlike ((h.c2 t right_mem_uIcc).diff (by decide))
    (h.good t right_mem_uIcc) h.end_ne e⟩
  exact (hasDerivAt_id' t).xcons h.deriv.fst_val

theorem symm : RayPath q e t s (traj q e s t z) := /-impl-/
  ray_seg.mpr (ray_seg.mp h).symm

theorem traj_symm : traj q e t s (traj q e s t z) = z := /-impl-/
  h.flows.flow_symm

theorem trans (g : RayPath q e t u (traj q e s t z)) : RayPath q e s u z := /-impl-/
  ray_seg.mpr ((ray_seg.mp h).trans (ray_seg.mp g))

theorem traj_trans (g : RayPath q e t u (traj q e s t z)) :
    traj q e t u (traj q e s t z) = traj q e s u z := /-impl-/
  h.flows.flow_trans g.flows

theorem change (g : RayPath q e s u z) :
    RayPath q e t u (traj q e s t z) := /-impl-/
  ray_seg.mpr ((ray_seg.mp h).change (ray_seg.mp g))

theorem traj_change (g : RayPath q e s u z) :
    traj q e t u (traj q e s t z) = traj q e s u z := /-impl-/
  h.flows.flow_change g.flows

-- begin internal

omit h in
private theorem mode_ev (hm : Mode q t z)
    (hg : ∀ᶠ y in 𝓝 (event t z), (q y).Good) :
    ∀ᶠ w in 𝓝 (t, z), Mode q w.1 w.2 :=
  (continuousAt_snd.snd.eventually_ne hm.1).and
    ((Ray.event_reg _ _).continuousAt.eventually (hg.and (hm.2.2.ev (by decide))))

-- end internal

theorem eventually
    (hg : ∀ r ∈ uIcc s t,
      ∀ᶠ y in 𝓝 (event r (traj q e s r z)), (q y).Good) :
    ∀ᶠ w in 𝓝 (s, t, z), RayPath q e w.1 w.2.1 w.2.2 := /-impl-/ by
  have g := ray_seg.mp h
  exact (g.eventually fun r hr => mode_ev (g.stays r hr) (hg r hr)).mono
    fun _ => ray_seg.mpr

theorem cAt
    (hq : ∀ r ∈ uIcc s t, CAt (k+1) q (event r (traj q e s r z))) :
    CAt k (fun w : ℝ × ℝ × Phase 3 => traj q e w.1 w.2.1 w.2.2) (s, t, z) := /-impl-/ by
  have g := ray_seg.mp h
  exact g.flows.contDiffAt fun r hr => (g.stays r hr).cat (hq r hr) e

theorem dil {a : ℝ} (ha : 0 < a) : RayPath q e s t (Ray.dil a z) := /-impl-/
  (ray_scale h (.pos e ha)).1

theorem traj_dil {a : ℝ} (ha : 0 < a) :
    traj q e s t (Ray.dil a z) = Ray.dil a (traj q e s t z) := /-impl-/
  (ray_scale h (.pos e ha)).2

theorem flip : RayPath q (!e) s t (z.1, -z.2) := /-impl-/ by
  simpa [Ray.dil] using (ray_scale h (.flip e)).1

theorem traj_flip :
    traj q (!e) s t (z.1, -z.2) = ((traj q e s t z).1, -(traj q e s t z).2) := /-impl-/ by
  simpa [Ray.dil] using (ray_scale h (.flip e)).2

theorem shift {Q : X 4 → WP} (a : ℝ) (y : X 3)
    (he : ∀ r ∈ uIcc s t,
      let p := event r (traj q e s r z)
      let p' := p + X.cons a y
      CAt 2 Q p' ∧ Q p' = q p ∧ fderiv ℝ Q p' = fderiv ℝ q p) :
    RayPath Q e (s+a) (t+a) (z.1+y, z.2) ∧
      ∀ r ∈ uIcc s t, traj Q e (s+a) (r+a) (z.1+y, z.2) =
        ((traj q e s r z).1+y, (traj q e s r z).2) := /-impl-/ by
  simpa [move] using ray_move h a y (.pos e one_pos) he

end RayPath

/-! ### Metric bridge -/

/-- Jet match with a temporal metric, for identifying ray dynamics. -/
structure MatchesWP (q : X 4 → WP) (G : X 4 → Mat 4) (p : X 4) : Prop where
  c2 : CAt 2 q p
  temporal : TemporalAt 2 G p
  value : q p = wpOf (G p)
  grad : fderiv ℝ q p = fderiv ℝ (wpOf ∘ G) p

section

variable {G : X 4 → Mat 4}

-- begin internal

private theorem wp_reg {p : X 4} (h : TemporalAt 2 G p) :
    CAt 2 (wpOf ∘ G) p :=
  (h.eventually_temporal.self_of_nhds.cAt_wpOf.lower le_top).comp p h.smooth

private theorem MatchesWP.good {p : X 4} (h : MatchesWP q G p) : (q p).Good :=
  h.value.symm ▸ h.temporal.eventually_temporal.self_of_nhds.wpOf_good

-- end internal

theorem MatchesWP.of_eq {p : X 4} (h : TemporalAt 2 G p)
    (he : q =ᶠ[𝓝 p] wpOf ∘ G) : MatchesWP q G p := /-impl-/
  ⟨CAt.congr (wp_reg h) he, h, he.eq_of_nhds, he.fderiv_eq⟩

theorem MatchesWP.hamil (h : MatchesWP q G (event t z)) (hz : z.2 ≠ 0) :
    Ray.hamil (ham q true t) z = Ray.rhs G 0 t z := /-impl-/ by
  have hm : Mode q t z := ⟨hz, h.good, h.c2⟩
  have he := (hm.transfer (u := t) (Z' := z)
    ⟨wp_reg h.temporal, h.value.symm, h.grad.symm⟩ (.pos true one_pos) (one_smul ℝ _).symm).1
  rw [Ray.dil_one] at he
  apply he.symm.trans
  have hc : ContinuousAt (event t) z := continuousAt_const.xcons continuousAt_fst
  have hf : ham (wpOf ∘ G) true t =ᶠ[𝓝 z] Ray.H G 0 t := by
    filter_upwards [hc.eventually h.temporal.eventually_temporal] with _ hp using hp.root_wpOf _
  unfold rhs hamrhs Ray.rhs Ray.hamil pd
  rw [hf.fderiv_eq]

theorem RayPath.to_ray (h : RayPath q true s t z)
    (he : ∀ r ∈ uIcc s t, MatchesWP q G (event r (traj q true s r z))) :
    Ray.Flows G 0 s t z ∧ ∀ r ∈ uIcc s t, traj q true s r z = Ray.flow G 0 s r z := /-impl-/ by
  let Z r := traj q true s r z
  have hs : Z s = z := traj_self ..
  have g : Ray.Sol G 0 Z (uIcc s t) := by
    refine ⟨fun r hr => ?_, fun r hr => ?_⟩
    · exact Ray.good_null.mpr ⟨(he r hr).temporal, h.ne r hr⟩
    · rw [← (he r hr).hamil (h.ne r hr)]
      exact (h.mono hr).deriv.hasDerivWithinAt
  have ge (r) (hr : r ∈ uIcc s t) := (g.mono (uIcc_subset_uIcc_left hr)).flow_eq.symm
  simp only [hs] at ge
  exact ⟨hs ▸ g.flows, ge⟩

theorem RayPath.of_ray (h : Ray.Flows G 0 s t z)
    (he : ∀ r ∈ uIcc s t, MatchesWP q G (event r (Ray.flow G 0 s r z))) :
    RayPath q true s t z ∧ ∀ r ∈ uIcc s t, traj q true s r z = Ray.flow G 0 s r z := /-impl-/ by
  have hn (r) (hr : r ∈ uIcc s t) : (Ray.flow G 0 s r z).2 ≠ 0 :=
    (Ray.good_null.mp (h.mono hr).good).2
  refine RayPath.of_solution Ray.flow_self hn (fun r hr => (he r hr).c2)
    (fun r hr => (he r hr).good) (fun r hr => ?_)
  rw [(he r hr).hamil (hn r hr)]
  exact h.sol.deriv r hr

/-- Convenience domain version. -/
theorem segment_iff {D : Set (X 4)} (h : ∀ x ∈ D, MatchesWP q G x) :
    Ray.Segment G s t z D ↔
      z.2 ≠ 0 ∧ Ode.Flows (fun r => Ray.hamil (ham q true r)) s t z ∧
        ∀ r ∈ uIcc s t, event r (traj q true s r z) ∈ D := /-impl-/ by
  constructor
  · intro g
    obtain ⟨hf, he⟩ := RayPath.of_ray g.flows (fun r hr => h _ (g.stays r hr))
    exact ⟨hf.start_ne, hf.flows, fun r hr => by rw [he r hr]; exact g.stays r hr⟩
  · rintro ⟨-, hf, hd⟩
    have hm := fun r hr => h _ (hd r hr)
    have hp := RayPath.of_flows hf (fun r hr => (hm r hr).c2) (fun r hr => (hm r hr).good)
    obtain ⟨hg, he⟩ := hp.to_ray hm
    exact ⟨hg, fun r hr => by rw [← he r hr]; exact hd r hr⟩

end

/-! ### Transport along regular tracks -/

variable {ι : Type} [Fintype ι] {L : LinearEq ι}

namespace Track

theorem of_flows
    (hf : Ode.Flows (fun r => Ray.hamil (ham L.prin e r)) s t z)
    (hr : ∀ r ∈ uIcc s t, CAt 2 L (event r (traj L.prin e s r z)))
    (hg : ∀ r ∈ uIcc s t, (L.prin (event r (traj L.prin e s r z))).Good) :
    Track L e s t z := /-impl-/ by
  exact ⟨RayPath.of_flows hf (fun r h => (hr r h).fst) hg,
    fun r h => (hr r h).lower (by decide)⟩

variable (h : Track L e s t z)
include h

theorem mono (hu : u ∈ uIcc s t) : Track L e s u z := /-impl-/
  track_seg.mpr ((track_seg.mp h).mono hu)

theorem symm : Track L e t s (traj L.prin e s t z) := /-impl-/
  track_seg.mpr (track_seg.mp h).symm

theorem trans (g : Track L e t u (traj L.prin e s t z)) : Track L e s u z := /-impl-/
  track_seg.mpr ((track_seg.mp h).trans (track_seg.mp g))

theorem change (g : Track L e s u z) : Track L e t u (traj L.prin e s t z) := /-impl-/
  track_seg.mpr ((track_seg.mp h).change (track_seg.mp g))

theorem eventually
    (hg : ∀ r ∈ uIcc s t,
      ∀ᶠ y in 𝓝 (event r (traj L.prin e s r z)), (L.prin y).Good) :
    ∀ᶠ w in 𝓝 (s, t, z), Track L e w.1 w.2.1 w.2.2 := /-impl-/ by
  have g := track_seg.mp h
  refine (g.eventually fun r hr => ?_).mono fun _ => track_seg.mpr
  exact (RayPath.mode_ev (g.stays r hr).1 (hg r hr)).and
    ((Ray.event_reg _ _).continuousAt.eventually ((h.reg r hr).ev (by decide)))

theorem dil {a : ℝ} (ha : 0 < a) : Track L e s t (Ray.dil a z) := /-impl-/ by
  classical
  exact (track_scale h (.pos e ha)).1

theorem flip : Track L (!e) s t (z.1, -z.2) := /-impl-/ by
  classical
  simpa [Ray.dil] using (track_scale h (.flip e)).1

end Track

variable [DecidableEq ι]

theorem transport_self (L : LinearEq ι) (e : Bool) (s : ℝ) (z : Phase 3) :
    transport L e s s z = 1 := /-impl-/
  Ode.flow_self

theorem weight_self (L : LinearEq ι) (e : Bool) (j s : ℝ) (hz : z.2 ≠ 0) :
    weightedTransport L e j s s z = 1 := /-impl-/
  wt_self _ _ hz

namespace Track

variable (h : Track L e s t z)
include h

theorem transport_deriv :
    HasDerivAt (fun r => transport L e s r z)
      (bmat L e t (traj L.prin e s t z) * transport L e s t z) t := /-impl-/
  (fiber_track h).fiber_deriv

theorem transport_unique {U : ℝ → Matrix ι ι ℝ}
    (hu : ∀ r ∈ uIcc s t,
      HasDerivWithinAt U (bmat L e r (traj L.prin e s r z) * U r) (uIcc s t) r) :
    U t = transport L e s t z * U s := /-impl-/
  (fiber_track h).fiber_unique hu

theorem transport_trans (g : Track L e t u (traj L.prin e s t z)) :
    transport L e t u (traj L.prin e s t z) *
      transport L e s t z = transport L e s u z := /-impl-/
  (fiber_track h).fiber_trans (fiber_track g)

theorem transport_change (g : Track L e s u z) :
    transport L e t u (traj L.prin e s t z) *
      transport L e s t z = transport L e s u z := /-impl-/
  h.transport_trans (h.change g)

theorem transport_symm :
    transport L e t s (traj L.prin e s t z) *
      transport L e s t z = 1 := /-impl-/ by
  rw [h.transport_trans h.symm, transport_self]

theorem transport_dil {a : ℝ} (ha : 0 < a) :
    transport L e s t (Ray.dil a z) = transport L e s t z := /-impl-/
  (track_scale h (.pos e ha)).2.1

theorem transport_flip :
    transport L (!e) s t (z.1, -z.2) = transport L e s t z := /-impl-/ by
  simpa [Ray.dil] using (track_scale h (.flip e)).2.1

theorem transport_cAt
    (hq : ∀ r ∈ uIcc s t, CAt (k+1) L.prin (event r (traj L.prin e s r z)))
    (hL : ∀ r ∈ uIcc s t, CAt k L (event r (traj L.prin e s r z))) :
    CAt k (fun w : ℝ × ℝ × Phase 3 =>
      transport L e w.1 w.2.1 w.2.2) (s, t, z) := /-impl-/ by
  rcases le_total k 1 with hk | hk
  · exact ((fiber_track h).fiber_cAt le_rfl).lower hk
  · exact (fiber_track_k h hq hL).fiber_cAt hk

theorem weight_trans (g : Track L e t u (traj L.prin e s t z)) (j : ℝ) :
    weightedTransport L e j t u (traj L.prin e s t z) *
      weightedTransport L e j s t z = weightedTransport L e j s u z := /-impl-/
  (fiber_track h).wt_trans (fiber_track g) j

theorem weight_change (g : Track L e s u z) (j : ℝ) :
    weightedTransport L e j t u (traj L.prin e s t z) *
      weightedTransport L e j s t z = weightedTransport L e j s u z := /-impl-/
  h.weight_trans (h.change g) j

theorem weight_symm (j : ℝ) :
    weightedTransport L e j t s (traj L.prin e s t z) *
      weightedTransport L e j s t z = 1 := /-impl-/ by
  rw [h.weight_trans h.symm, weight_self _ _ _ _ h.start_ne]

theorem weight_dil {a : ℝ} (ha : 0 < a) (j : ℝ) :
    weightedTransport L e j s t (Ray.dil a z) = weightedTransport L e j s t z := /-impl-/
  (track_scale h (.pos e ha)).2.2 j

theorem weight_flip (j : ℝ) :
    weightedTransport L (!e) j s t (z.1, -z.2) = weightedTransport L e j s t z := /-impl-/ by
  simpa [Ray.dil] using (track_scale h (.flip e)).2.2 j

theorem weight_cAt
    (hq : ∀ r ∈ uIcc s t, CAt (k+1) L.prin (event r (traj L.prin e s r z)))
    (hL : ∀ r ∈ uIcc s t, CAt k L (event r (traj L.prin e s r z))) (j : ℝ) :
    CAt k (fun w : ℝ × ℝ × Phase 3 =>
      weightedTransport L e j w.1 w.2.1 w.2.2) (s, t, z) := /-impl-/ by
  rcases le_total k 1 with hk | hk
  · exact ((fiber_track h).wt_cAt le_rfl j).lower hk
  · exact (fiber_track_k h hq hL).wt_cAt hk j

theorem weight_deriv (j : ℝ) :
    let Z := traj L.prin e s t z
    let rate := (Z.2 ⬝ᵥ (Ray.hamil (ham L.prin e t) Z).2) / freq Z ^ 2
    HasDerivAt (fun r => weightedTransport L e j s r z)
      ((bmat L e t Z + (j * rate) • (1 : Matrix ι ι ℝ)) *
        weightedTransport L e j s t z) t := /-impl-/
  (fiber_track h).wt_deriv j

variable {M : LinearEq ι}

/-- Comparison after translation. Potential needn't agree. -/
theorem shift (a : ℝ) (y : X 3)
    (he : ∀ r ∈ uIcc s t,
      let p := event r (traj L.prin e s r z)
      let p' := p + X.cons a y
      CAt 1 M p' ∧ CAt 2 M.prin p' ∧
        M.prin p' = L.prin p ∧ fderiv ℝ M.prin p' = fderiv ℝ L.prin p ∧
        (M p').b = (L p).b) :
    Track M e (s+a) (t+a) (z.1+y, z.2) ∧
      ∀ r ∈ uIcc s t,
        traj M.prin e (s+a) (r+a) (z.1+y, z.2) =
          ((traj L.prin e s r z).1+y, (traj L.prin e s r z).2) ∧
        transport M e (s+a) (r+a) (z.1+y, z.2) = transport L e s r z ∧
        ∀ j, weightedTransport M e j (s+a) (r+a) (z.1+y, z.2) =
          weightedTransport L e j s r z := /-impl-/ by
  simpa [move] using track_move h a y (.pos e one_pos) he

theorem congr
    (he : ∀ r ∈ uIcc s t,
      let p := event r (traj L.prin e s r z)
      CAt 1 M p ∧ CAt 2 M.prin p ∧
        M.prin p = L.prin p ∧ fderiv ℝ M.prin p = fderiv ℝ L.prin p ∧
        (M p).b = (L p).b) :
    Track M e s t z ∧
      ∀ r ∈ uIcc s t, traj M.prin e s r z = traj L.prin e s r z ∧
        transport M e s r z = transport L e s r z ∧
        ∀ j, weightedTransport M e j s r z = weightedTransport L e j s r z := /-impl-/ by
  simpa using h.shift (M := M) 0 0 (by simpa)

/-- Compare equations after translation on a closed slab. One-sided matching
at the slab edges suffices. -/
theorem shift_slab (a : ℝ) (y : X 3)
    (hr : ∀ x : X 4, x 0 ∈ uIcc (s+a) (t+a) → CAt 2 M x)
    (he : ∀ x : X 4, x 0 ∈ uIcc s t → M (x + X.cons a y) = L x) :
    traj M.prin e (s+a) (t+a) (z.1+y, z.2) =
      ((traj L.prin e s t z).1+y, (traj L.prin e s t z).2) ∧
    transport M e (s+a) (t+a) (z.1+y, z.2) = transport L e s t z ∧
    ∀ j, weightedTransport M e j (s+a) (t+a) (z.1+y, z.2) =
      weightedTransport L e j s t z := /-impl-/ by
  rcases eq_or_ne s t with rfl | hne
  · have hz : (z.1+y, z.2).2 ≠ 0 := h.start_ne
    simp [traj_self, transport_self, weight_self _ _ _ _ hz, weight_self _ _ _ _ h.start_ne]
  refine (h.shift a y ?_).2 t right_mem_uIcc
  intro r hx p p'
  have hm := hr p' ((shift_mem a).mpr hx)
  have eq := he p hx
  refine ⟨hm.lower (by decide), hm.fst, congrArg Prod.fst eq, ?_, congrArg Coeff.b eq⟩
  have hM := (hasFDerivAt_comp_add_right (x := p) (f := M.prin) (X.cons a y)).mpr
    (hm.fst.differentiableAt (by decide)).hasFDerivAt
  have hL := ((h.c2 r hx).diff (by decide)).hasFDerivAt
  have hd := ((X.consEquiv 3).symm.toContinuousLinearEquiv.uniqueDiffOn_preimage_iff.mpr
    ((uniqueDiffOn_uIcc hne).prod uniqueDiffOn_univ)) p ⟨hx, trivial⟩
  exact hd.eq hM.hasFDerivWithinAt
    (hL.hasFDerivWithinAt.congr' (fun v hv => congrArg Prod.fst (he v hv.1)) ⟨hx, trivial⟩)

-- begin internal

omit h in
private theorem reg_period {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X 4 → E} {x c : X 4}
    (hp : Function.Periodic f c) (hr : CAt k f x) : CAt k f (x+c) := by
  have hc : CAt k (fun y => f (y-c)) (x+c) :=
    CAt.chain (by simpa) (contDiffAt_id.sub contDiffAt_const)
  rwa [funext hp.sub_eq] at hc

-- end internal

/-- Transport in a time-periodic equation. -/
theorem period {a : ℝ} (hp : Function.Periodic L (X.cons a 0)) :
    Track L e (s+a) (t+a) z ∧
    traj L.prin e (s+a) (t+a) z = traj L.prin e s t z ∧
    ∀ j, weightedTransport L e j (s+a) (t+a) z = weightedTransport L e j s t z := /-impl-/ by
  have hq : Function.Periodic L.prin _ := hp.comp Prod.fst
  obtain ⟨ht, he⟩ := h.shift a 0 (fun r hr =>
    ⟨reg_period hp (h.reg r hr), reg_period hq (h.c2 r hr), hq _, hq.fderiv_real _,
      congrArg Coeff.b (hp _)⟩)
  obtain ⟨he', _, hw⟩ := he t right_mem_uIcc
  simpa using And.intro ht (And.intro he' hw)

end Track

theorem transport_congr {M : LinearEq ι} (hp : L.prin = M.prin)
    (hb : ∀ x, (L x).b = (M x).b) :
    transport L = transport M ∧ weightedTransport L = weightedTransport M := /-impl-/ by
  have he : bmat L = bmat M := by
    funext e t z
    exact bmat_eq (by rw [hp]) (by rw [hp]; intro; rfl) (hb _)
      (.pos e one_pos) (one_smul ℝ _).symm
  unfold weightedTransport transport
  rw [hp, he]
  exact ⟨rfl, rfl⟩

/-! ### Global paths -/

omit [DecidableEq ι] in
theorem rayPath_slab {I : Set ℝ} (hi : uIcc s t ⊆ I)
    (hr : ∀ x : X 4, x 0 ∈ I → CAt 2 q x)
    (hp : ∀ r ∈ I, Per (slice q r))
    (hg : ∀ x : X 4, x 0 ∈ I → (q x).Good) (hz : z.2 ≠ 0) (e : Bool) :
    RayPath q e s t z := /-impl-/ by
  have h := complete (k := 1) (ham_tcos hr hp hg e) le_rfl hi hz
  exact ⟨h.flows, h.stays, fun r h => hg _ (hi h), fun r h => hr _ (hi h)⟩

namespace LinearEq.Backdrop

variable {I : Set ℝ} (h : L.Backdrop k I) (hk : 2 ≤ k)
  (hi : uIcc s t ⊆ I) (hz : z.2 ≠ 0)
include h hk hi hz

omit [DecidableEq ι] in
theorem track (e : Bool) : Track L e s t z := /-impl-/ by
  refine ⟨rayPath_slab hi (fun x hx => ((h.reg _ hx).lower hk).fst) ?_ h.good hz e, ?_⟩
  · intro r hr x m
    exact (congrArg Prod.fst (h.per r hr x m) : _)
  · exact fun r hr => ((h.reg _ (hi hr)).lower hk).lower (by decide)

theorem periodic (e : Bool) (m : Z 3) :
    traj L.prin e s t (z.1+step m, z.2) =
      ((traj L.prin e s t z).1+step m, (traj L.prin e s t z).2) ∧
    transport L e s t (z.1+step m, z.2) = transport L e s t z ∧
    ∀ j, weightedTransport L e j s t (z.1+step m, z.2) =
      weightedTransport L e j s t z := /-impl-/ by
  have hr (x : X 4) (hx : x 0 ∈ uIcc (s+0) (t+0)) : CAt 2 L x :=
    (h.reg _ (hi (by simpa using hx))).lower hk
  simpa using (h.track hk hi hz e).shift_slab 0 (step m) hr
    (fun _ hx => shift_period h m (hi hx))

end LinearEq.Backdrop

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
