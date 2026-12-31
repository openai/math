module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEGap
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConePass
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCrossing
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeSwitchBody
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthConeTools
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthTick
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthBarrier
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonAttractor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Through-ray tests: pairing, horizons, echoes, scaling
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open scoped Accelerate FastAdditive

open scoped Est

open Set Function Filter Topology Ray

variable {s : Side} {G : GField} {g : Pair} {h : Side → Horizon} {k : ℕ∞}
variable {t u a b : ℝ} {z : Phase 3} {x : X 4}

/-! ## Null pairing -/

abbrev blade (G : GField) (t : ℝ) (z : Phase 3) := event 1 (rhs G 0 t z)
abbrev conormal (G : GField) (t : ℝ) (z : Phase 3) := Ray.momentum G 0 t z

lemma theta_eq (G : GField) (t : ℝ) (z : Phase 3) (d : ℝ) (v : Phase 3) :
    theta G 0 t z (d, v) = conormal G t z ⬝ᵥ event d v := by
  change _ - H G 0 t z * d = X.cons (-H G 0 t z) z.2 ⬝ᵥ X.cons d v.1
  rw [X.dot_cons, neg_mul, add_comm (-_), ← sub_eq_add_neg]
  rfl

namespace Blade

variable (hz : Ray.Good G 0 t z) {v : X 4}
include hz

lemma bil (v : X 4) :
    (G (event t z)).bil v (blade G t z) = tick G 0 t z * (conormal G t z ⬝ᵥ v) := by
  rw [blade, hz.base, Mat.bil_smul_right, Mat.bil_eq_dot, hz.mv_velocity, dotProduct_comm]
  rfl

lemma dot_le (hv : Future (G (event t z)) dtCov v) : conormal G t z ⬝ᵥ v ≤ 0 := by
  have h := hz.metric.temporal.bil_nonpos hv hz.lightlike.future
  rw [bil hz] at h
  exact nonpos_of_mul_nonpos_right h hz.tick_pos

lemma dot_lt (hv : Timelike (G (event t z)) dtCov v) : conormal G t z ⬝ᵥ v < 0 := by
  have h := hz.metric.temporal.bil_neg hv hz.lightlike.future hz.lightlike.ne
  rw [bil hz] at h
  exact lt_of_not_ge fun he => h.not_ge (mul_nonneg hz.tick_pos.le he)

lemma dot_zero : conormal G t z ⬝ᵥ blade G t z = 0 := by
  have h := hz.lightlike.1
  rw [bil hz] at h
  exact (mul_eq_zero.mp h).resolve_left hz.tick_pos.ne'

lemma eq (hv : Future (G (event t z)) dtCov v) (ht : v 0 = 1)
    (he : conormal G t z ⬝ᵥ v = 0) : blade G t z = v := by
  have hn : v ≠ 0 := by rintro rfl; exact zero_ne_one ht
  obtain ⟨c, _, hc⟩ := hz.metric.temporal.bil_eq_zero hv hz.lightlike.future hn
    (by rw [bil hz, he, mul_zero])
  have hc1 : 1 = c := by
    calc
      _ = c * v 0 := congrArg (fun x => x 0) hc
      _ = c := by rw [ht, mul_one]
  rw [←hc1, one_smul] at hc
  exact hc

lemma vertical_not_time
    (hv : Timelike (G (event t z)) dtCov (X.cons 1 0)) :
    (rhs G 0 t z).1 ≠ 0 := by
  intro he
  have h := dot_zero hz
  rw [blade, event, he] at h
  exact (dot_lt hz hv).ne h

end Blade

/-! ## Gap geometry -/

variable {Hh : Horizon}

namespace IsHorizon
variable (hh : IsHorizon k s G univ Hh)
include hh

lemma low_half (hx : gap Hh x ≤ 0) : rad x < 0.5 :=
  (sub_nonpos.mp hx).trans_lt (hh.lt_half_univ x)

lemma high_zero (hx : 0 ≤ gap Hh x) : 0 < rad x :=
  (hh.height_pos_univ x).trans_le (sub_nonneg.mp hx)

lemma over_pos (hx : 0.5 ≤ rad x) : 0 < gap Hh x :=
  lt_of_not_ge fun h => (hh.low_half h).not_ge hx

lemma on_graph (hz : (t, dir z) ∈ horSet s Hh) : gap Hh (event t z) = 0 := by
  obtain ⟨θ, hθ, e⟩ := hz
  change gap Hh (event t (dir z)) = 0
  dsimp at e
  rw [e]
  exact hh.gap_lift trivial (ne_zero_of_mem_shell hθ)

end IsHorizon

lemma segment_cross_sign (hh : IsHorizon 2 s G univ Hh) (hg : GoodSide 2 s G)
    (ha : gap Hh (event a z) = 0) (hn : (a, dir z) ∉ horSet s Hh)
    (hs : Segment G a b z (tube 1)) (hne : a ≠ b) :
    s.sign * (b-a) * gap Hh (track G a z b) < 0 := by
  have hg1 := hg.of_le (show 1 ≤ 2 by decide)
  have hh1 := hh.of_le (show 1 ≤ 2 by decide)
  have h0 : s.sign * gap Hh (track G a z b) ≠ 0 :=
    mul_ne_zero s.sign_ne (mt (hh.barrier_segment hg hs hne ha).mp hn)
  rw [mul_comm s.sign, mul_assoc]
  rcases lt_or_gt_of_ne hne with h|h
  · exact mul_neg_of_pos_of_neg (sub_pos.mpr h)
      ((hh1.barrier_le hg1 (le_segment hg1.regular h.le hs) (by rw [ha, mul_zero])).lt_of_ne h0)
  · refine mul_neg_of_neg_of_pos (sub_neg.mpr h) (lt_of_not_ge fun he => ?_)
    have h' := hh1.barrier_strict hg1 (le_segment_of_ge hg1.regular h.le hs) (he.lt_of_ne h0)
    rw [ha, mul_zero] at h'
    exact lt_irrefl _ h'

/-! ## The trapped alternative -/

lemma GoodSide.rim_of_failure (hg : GoodSide 2 s G) (hx : len z.1 ≤ 1) (hz : z.2 ≠ 0)
    (hf : ¬ Segment G a b z (tube 1)) :
    ∃ u ∈ uIcc a b, Segment G a u z (tube 1) ∧ len (flow G 0 a u z).1 = 1 := by
  by_contra! hn
  have sub : slab (uIcc a b) ⊆ tube 1 := fun _ hp => hp.1
  refine hf ((continue_compact (slab_compact isCompact_uIcc) (fun x h => hg.good x h.1)
    hz ⟨hx, left_mem_uIcc⟩ ?_).subset sub)
  intro u hu seg
  have hlt : rad (track G a z u) < 1 :=
    lt_of_le_of_ne seg.mem.1 (hn u hu (seg.subset sub))
  filter_upwards [self_mem_nhdsWithin,
    (continuous_rad.continuousAt.comp (track_deriv seg.flows).continuousAt).continuousWithinAt.eventually
      (gt_mem_nhds hlt)] with v hv he using ⟨he.le, hv⟩

namespace BiAttractor
variable (hc : BiAttractor g h)
include hc

lemma hor (s : Side) : IsHorizon 10 s (g s) univ (h s) := (hc.attractor s).horizon

lemma hor₂ (s : Side) : IsHorizon 2 s (g s) univ (h s) := (hc.hor s).of_le (by decide)

lemma hor₁ (s : Side) : IsHorizon 1 s (g s) univ (h s) := (hc.hor s).of_le (by decide)

lemma met₃ : Good 3 g := hc.good.of_le (by decide)

lemma side₂ (s : Side) : GoodSide 2 s (g s) := (hc.good.side s).of_le (by decide)

lemma side₁ (s : Side) : GoodSide 1 s (g s) := (hc.good.side s).of_le (by decide)

end BiAttractor

/-! ## Phase transitions and echoes -/

def offset (s : Side) (L : ℝ) := if s = .inner then L else -L

lemma echo_cons (s : Side) (L t : ℝ) (p : X 3) :
    echo s L (X.cons t p) = X.cons (t + offset s L) p := by
  cases s <;> simp [echo, offset, ← X.cons_add]

lemma echo_event (s : Side) (L t : ℝ) (z : Phase 3) :
    echo s L (event t z) = event (t + offset s L) z :=
  echo_cons ..

/-- Switch calculated at the reference time, just in terms of phase and metric value. -/
def jump (s : Side) (m : Mat 4) (z : Phase 3) : Phase 3 :=
  crossPhase (fun _ _ => m) s 0 z

lemma jump_eq (s : Side) (g : Pair) (t : ℝ) (z : Phase 3) :
    crossPhase g s t z = jump s (g s (event t z)) z := by
  let B := offset s t
  have he : cross s (event t z) = echo s.other B (cross s (event 0 z)) := by
    rw [←cross_echo, echo_event, zero_add, show offset s B = t by cases s <;> simp [B, offset]]
  dsimp only [jump, crossPhase]
  rw [he, echo_tail, cross_jac_echo]

lemma jump_reg (s : Side) {m : Mat 4} (hm : Temporal m)
    (hx : event t z ∈ over) (hz : z.2 ≠ 0) :
    CAt ⊤ (fun p => jump s p.1 p.2) (m, z) := by
  have h : event 0 z ∈ over := hx
  have cx : CAt ⊤ (fun p => event 0 p.2) (m, z) := by unfold event; est
  have cv : CAt ⊤ (fun p => (p.1, (0:ℝ), p.2.2)) (m, z) := by est
  have cc := CAt.thenPost cv (cov_reg hm ((radicand_zero_pos hm).mpr hz))
  have cy := CAt.thenPost cx (cross_cAt (s := s) (over_rad h).1)
  have cj := CAt.thenPost cy (jac_reg (cross_cAt (s := s.other) (over_rad (cross_over h)).1))
  have cd := cj.tp.mv cc
  exact (CAt.thenPost cy X.contDiff_tail.contDiffAt).prodMk (CAt.thenPost cd X.contDiff_tail.contDiffAt)

section
variable {L : ℝ}

lemma RimCross.shift {R : ℝ} (r : RimCross g u z R t) (hp : Periodic (g .inner) L) :
    RimCross g (u+L) z R (t+L) :=
  ⟨r.good, r.low, r.start, (hp.segment _).mpr r.seg, by rw [legIn, hp.flow]; exact r.rim⟩

namespace Ride
variable (r : Ride g u z) (hp : Periodic (g .inner) L)
include r hp

lemma end_shift : endTime g (u+L) z = endTime g u z + L :=
  (r.top.shift hp).time_eq

lemma birth_shift : birth g (u+L) z = birth g u z + -L := by
  rw [birth, birth, (r.bottom.shift hp).time_eq]
  abel

lemma newborn_shift : newborn g (u+L) z = newborn g u z := by
  dsimp only [newborn]
  rw [jump_eq, jump_eq, (r.bottom.shift hp).time_eq, hp.flow]
  rw [event, hp.cons]
  rfl

lemma through_shift (ho : Periodic (g .outer) L) :
    through g s (u+L) (t+offset s L) z = through g s u t z := by
  cases s
  · exact congrFun (hp.flow _ _) z
  · rw [through, r.newborn_shift hp, r.birth_shift hp]
    exact congrFun (ho.neg.flow _ _) _

lemma times_shift (l : Leg) :
    t+offset l.side L ∈ l.times g (u+L) z ↔ t ∈ l.times g u z := by
  cases l <;> simp [Leg.side, offset, Leg.times, r.end_shift hp, r.birth_shift hp]

end Ride
end

/-! ## Rank tests along a through ray -/

lemma Leg.window {l : Leg} (he : Exits g u z) (ht : t ∈ l.times g u z) :
    Window g l.side u t z := by
  cases l
  · exact (mem_Iic.mp ht).trans he.lt.le
  · exact ht.2
  · exact ht

/-- Endpoint position in a chosen slice. -/
abbrev sight (g : Pair) (s : Side) (u t : ℝ) (z : Phase 3) :=
  (through g s u t z).1

/-- Past/outer horizon label, as function of launch. -/
def beacon (g : Pair) (h : Side → Horizon) (s : Side) (u : ℝ) (z : Phase 3) :=
  label s (g s) (h s) (entry g s u z).1 (entry g s u z).2

def FullSky (f : Phase 3 → X 3) (z : Phase 3) : Prop :=
  SkyRank (fun q => f (z.1, q)) z.2

/-- Unit sky variation; to detect rank. -/
structure Probe (z v : Phase 3) : Prop where
  vertical : v.1 = 0
  level : v ∈ Cyl.level z
  norm : ‖v‖ = 1

variable {v : Phase 3}

lemma Probe.ne (h : Probe z v) : v ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [h.norm]; exact one_ne_zero)

lemma fullSky_iff {f : Phase 3 → X 3} (df : DifferentiableAt ℝ f z) :
    FullSky f z ↔ ∀ v, Probe z v → fderiv ℝ f z v ≠ 0 := by
  rw [FullSky, slice_rank df]
  constructor
  · exact fun h v hv he => hv.ne (h v hv.vertical hv.level he)
  · intro h v hv hl he
    by_contra hn
    refine h (‖v‖⁻¹ • v) ⟨by rw [Prod.smul_fst, hv, smul_zero],
      (level z).smul_mem _ hl, ?_⟩ (by rw [map_smul, he, smul_zero])
    exact norm_smul_inv_norm (𝕜 := ℝ) hn

namespace Ride

variable (r : Ride g u z) (ht : Window g s u t z)
include r ht

lemma full_sight :
    FullSky (sight g s u t) z ↔ ∀ v, Probe z v → (launchJac g s u t z v).1 ≠ 0 := by
  rw [fullSky_iff (r.slice_diff ht).fst]
  simp only [(Moves.of_diff (r.slice_diff ht)).fst.velocity]

lemma sight_projects :
    FullSky (sight g s u t) z ↔ Projects 2 (relay g s u t z vertPlane) :=
  ((r.can ht).rank (r.slice_diff ht) r.nz).symm

end Ride

namespace BiAttractor

variable (hc : BiAttractor g h) (r : Ride g u z)
include hc r

lemma beacon_endpoint (ht : Window g s u t z) :
    beacon g h s u z = label s (g s) (h s) t (through g s u t z) := by
  rw [through_eq]
  exact ((hc.attractor s).label_flow (r.side_seg ht)).symm

lemma beacon_reg (s : Side) : CAt 2 (fun p => beacon g h s p.1 p.2) (u, z) := by
  obtain ⟨t, ht⟩ := r.exists_inside s
  have seg := r.side_seg ht.window
  exact CAt.thenPost (r.entry2 s) ((hc.attractor s).label_reg _ seg.start seg.flows.start.snd_ne)

lemma beacon_diff (s : Side) : DifferentiableAt ℝ (beacon g h s u) z := by
  have c : CAt 2 (fun w => (u, w)) z := by est
  exact (CAt.thenPost c (hc.beacon_reg r s)).diff (by decide)

lemma beacon_eq (ht : Window g s u t z) (v : Phase 3) :
    fderiv ℝ (label s (g s) (h s) t) (through g s u t z) (launchJac g s u t z v) =
      fderiv ℝ (beacon g h s u) z v := by
  -- Compute first on an interior slice (away from rim).
  obtain ⟨a, ha⟩ := r.exists_inside s
  have hw := ha.window
  have hat := hc.attractor s
  rw [← r.launch_change hw ht, ← r.path_end hw ht, hat.label_diff_flow (r.path hw ht)]
  have df := (hat.label_fixed_reg a (r.len_win hw) (r.ray_good hw).snd_ne).diff (by decide)
  refine ((Moves.of_diff (r.slice_diff hw)).trans (.of_diff df)).eq
    (.of_diff (hc.beacon_diff r s)) ?_
  have hnear : ContinuousAt (fun w => (u, a, w)) z := by fun_prop
  filter_upwards [hnear.eventually (r.inside_near ha),
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually r.near] with w ha rw
  exact (hc.beacon_endpoint rw ha.window).symm

lemma full_beacon (ht : Window g s u t z) :
    FullSky (beacon g h s u) z ↔ ∀ v, Probe z v →
      launchJac g s u t z v ∉ fast s (g s) (h s) t (through g s u t z) := by
  rw [fullSky_iff (hc.beacon_diff r s)]
  simp only [←hc.beacon_eq r ht]
  rfl

end BiAttractor

lemma RayPass.full_beacon (hp : RayPass g h u z) (s : Side) :
    FullSky (beacon g h s u) z := by
  cases s
  · exact hp.past
  · exact hp.future

lemma RayPass.full_sight (hp : RayPass g h u z) (ht : Window g s u t z)
    (hne : s = .inner → t ≠ u) : FullSky (sight g s u t) z := by
  cases s
  · rcases le_total t u with h|h
    · exact hp.rank .past t h (.inr (hne rfl))
    · exact hp.rank .future t ⟨h, ht⟩ (.inr (hne rfl))
  · exact hp.rank .outer t ht (.inl rfl)

/-! ## Positive scaling -/

variable {c : ℝ}

lemma SkyRank.scale {p : X 3} {f : X 3 → X 3} (hs : SkyRank f p)
    (hc : 0 < c) (df : DifferentiableAt ℝ f (c • p))
    (he : ∀ᶠ q in 𝓝 p, f (c • q) = f q) : SkyRank f (c • p) := by
  intro v hv he0
  rw [smul_dotProduct, smul_eq_mul] at hv
  refine hs v ((mul_eq_zero.mp hv).resolve_left hc.ne') ?_
  have m := (Moves.const p v c).smul (.id ..)
  simp only [zero_smul, add_zero] at m
  have mf := m.trans (.of_diff df)
  rw [map_smul, he0, smul_zero] at mf
  exact (mf.congr (EventuallyEq.symm he)).velocity

lemma Ride.end_dil (r : Ride g u z) (hc : 0 < c) :
    endTime g u (dil c z) = endTime g u z :=
  (r.top.dilate hc).time_eq

lemma Ride.times_dil (r : Ride g u z) (hc : 0 < c) (l : Leg) :
    l.times g u (dil c z) = l.times g u z := by
  cases l <;> simp [Leg.times, r.end_dil hc, r.birth_dil hc]

lemma FullSky.scale {f : Phase 3 → X 3} (hs : FullSky f z)
    (hc : 0 < c) (df : DifferentiableAt ℝ f (dil c z))
    (he : ∀ᶠ q in 𝓝 z.2, f (dil c (z.1, q)) = f (z.1, q)) : FullSky f (dil c z) :=
  SkyRank.scale hs hc (DifferentiableAt.comp (c • z.2) df
    ((differentiableAt_const z.1).prodMk differentiableAt_id)) he

lemma BiAttractor.beacon_scale (ha : BiAttractor g h) (r : Ride g u z) (hc : 0 < c) :
    beacon g h s u (dil c z) = beacon g h s u z := by
  obtain ⟨t, ht⟩ := r.exists_inside s
  have hw := ht.window
  rw [ha.beacon_endpoint (r.dilate hc) ((r.window_dil hc).mpr hw), ha.beacon_endpoint r hw,
      r.through_dil hc hw]
  exact (ha.attractor s).label_dil _ (r.len_win hw) (r.ray_good hw).snd_ne hc

lemma BiAttractor.past_scale (ha : BiAttractor g h)
    (hp : PastRank g h t z) (hx : len z.1 ≤ 1) (hz : z.2 ≠ 0) (hc : 0 < c) :
    PastRank g h t (dil c z) := by
  have hz' : (dil c z).2 ≠ 0 := smul_ne_zero hc.ne' hz
  have hat := ha.attractor .inner
  have df := (hat.label_fixed_reg t (z := dil c z) hx hz').diff (by decide)
  exact FullSky.scale hp hc df ((eventually_ne_nhds hz).mono fun q hq =>
    hat.label_dil (z := (z.1, q)) t hx hq hc)

lemma RayPass.scale (hp : RayPass g h u z) (ha : BiAttractor g h) (hc : 0 < c) :
    RayPass g h u (dil c z) := by
  have r : Ride g u z := ⟨hp.exits, ha.met₃⟩
  have r' := r.dilate hc
  have near : ContinuousAt (fun q => (z.1, q)) z.2 := by fun_prop
  have hb (s : Side) : FullSky (beacon g h s u) (dil c z) := by
    refine (hp.full_beacon s).scale hc (ha.beacon_diff r' s) ?_
    exact ((tendsto_const_nhds.prodMk_nhds near).eventually r.near).mono fun q rq =>
      ha.beacon_scale rq hc
  refine ⟨r'.exits, ?_, ?_, ?_, hb .inner, hb .outer, ?_⟩
  · rw [r.end_dil hc]
    intro t ht
    rw [r.through_dil hc (s := .inner) ht]
    exact hp.inner t ht
  · rw [r.birth_dil hc]
    intro t ht
    rw [r.through_dil hc (s := .outer) ht]
    exact hp.outer t ht
  · intro l t ht hw
    have d := (r'.slice_diff (Leg.window r'.exits ht)).fst
    rw [r.times_dil hc] at ht
    have act := r.active (Leg.window hp.exits ht)
    refine FullSky.scale (z := z) (f := fun v => (through g l.side u t v).1)
      (hp.rank l t ht hw) hc d ?_
    filter_upwards [(tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds near)).eventually act.near] with q dq
    rw [dq.through_dil hc]; rfl
  · rw [r.end_dil hc]
    intro t ht
    have hw : Window g .inner u t z := ht.2
    rw [r.through_dil hc hw]
    intro h0
    exact ha.past_scale (hp.vertical t ht h0) (r.len_win hw) (r.ray_good hw).snd_ne hc

/-! ## Eligible tubes -/

variable {R : ℝ}

namespace ConeTube
variable (hc : ConeTube g h R)
include hc

lemma low (hx : x ∈ tube R) : gap (h .inner) x < 0 :=
  (hc.pass x hx).inside

lemma small (hx : x ∈ tube R) : rad x < 0.5 :=
  (hc.hor _).low_half (hc.low hx).le

lemma standard (hx : x ∈ tube R) : x ∈ tube 1 :=
  (hc.small hx).le.trans half_mem.2

lemma ray_pass (u : ℝ) (hx : len z.1 ≤ R) (hz : z.2 ≠ 0) :
    RayPass g h u z :=
  (hc.pass (event u z) hx).ray z.2 hz

lemma rides_here (u : ℝ) (hx : len z.1 ≤ R) (hz : z.2 ≠ 0) : Ride g u z :=
  ⟨(hc.ray_pass u hx hz).exits, hc.met₃⟩

lemma duration : ∃ C, ∀ (u : ℝ) (z : Phase 3), len z.1 ≤ R → z.2 ≠ 0 → endTime g u z ≤ u + C := by
  obtain ⟨L, hL, hp⟩ := hc.period
  let D := Icc (0:ℝ) (0+L) ×ˢ ball R ×ˢ shell 3
  let F (p : ℝ × Phase 3) := endTime g p.1 p.2 - p.1
  have c : ContinuousOn F D := fun _ hx =>
    ((hc.rides_here _ hx.2.1 (ne_zero_of_mem_shell hx.2.2)).end_cont.sub
      continuousAt_fst).continuousWithinAt
  have hK : IsCompact D := isCompact_Icc.prod ((ball_compact R).prod (isCompact_shell 3))
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn c).bddAbove
  refine ⟨C, fun u z hx hz => ?_⟩
  obtain ⟨n, hn, _⟩ := existsUnique_sub_zsmul_mem_Ico hL u 0
  rw [zsmul_eq_mul] at hn
  let t := u - n*L
  have h := hC (mem_image_of_mem F (show (t, dir z) ∈ D from
    ⟨Ico_subset_Icc_self hn, hx, freq_dir hz⟩))
  have r := hc.rides_here t hx hz
  have he := r.end_shift ((hp _).1.int_mul n)
  dsimp only [F, dir] at h
  rw [r.end_dil (inv_pos.mpr (freq_pos.mpr hz))] at h
  rw [← show t + n*L = u by exact sub_add_cancel .., he]
  linarith only [h]

end ConeTube

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
