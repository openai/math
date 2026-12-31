module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds.ThirdWedgeWindField
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailHistory
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeForge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ComFits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeWindState -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.ShellAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.SkewAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Inlet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.SecondTailStrip -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorJacExtra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord

-- internal

/-!
# Smooth tail flow input bounds

Upgrade comoving field estimates to all orders under the tail
smoothness hypotheses (`field_high`); here we work strictly under the
upper barrier, off the axis in limiting angular coordinates. The shell Hamilton estimates do the heavy lifting
(especially the gain despite inverse powers introduced in rescaling).
What we prove here is that this probe meets the chord conditions at
all orders; this isn't obvious since one needn't have all metric
derivatives at the axis, but we have a regular part to substitute
even on the whole chord. It has the same low-order jet (eventually) at the axis,
so satisfies the alignment condition; the tail remaining at the
comoving test point costs little, including after differentiation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds

set_option autoImplicit false
open scoped Accelerate

noncomputable section

open Wedge Cyl Ray Set

-- begin internal

open Gauge Tail Filter Topology Wedge.Drum

namespace High

variable {c : Source.Config} {S : Station c} {D : Drum}

/-! ## Pull on both indices only; the input is already in composed coordinates -/

def aligned (S : Station c) (a : ER.TenF) (x : X 4) : Mat 4 :=
  (ER.tensor a x).pull (jac S.orbit.phi x)

theorem aligned_sub (a b : ER.TenF) :
    aligned S (a-b) = aligned S a - aligned S b := by
  funext x
  exact Mat.sub_pull (ER.tensor a x) (ER.tensor b x) _

theorem aligned_symm (a : ER.TenF) (x) : (aligned S a x).Symm :=
  (ER.tensor_symm a x).pull _

theorem sym_aligned {x : ℋ (X 4)} {a : ℋ ER.TenF} {c : ℋ (Fin 4 → ℝ)} {r : ℋ ℝ}
    (hj : ordinary.Sym ⊤ (jac S.orbit.phi) x c 1) (ha : ordinary.Sym ⊤ a x c r) :
    ordinary.Sym ⊤ (aligned S a) x c r := by
  simpa using! (ha.clm ER.unpackCLM).pull hj

structure Split (S : Station c) (D : Drum) (a : ℋ ER.TenF) : Prop where
  winds : S.Winds
  sound : D.Sound
  rates : D.b = S.v
  charts : S.orbit.Charts ⊤
  part : CoveSplit ordinary D univ 1 (Source.m S.v) S.orbit.G a

variable {a : ℋ ER.TenF} (h : Split S D a)
include h

namespace Split
open Extensions
open scoped Dominance

theorem jacobian {x : ℋ (X 4)} (hx : Cv (X.tail x) focus) :
    ordinary.Sym ⊤ (jac S.orbit.phi) x 1 1 := by
  obtain ⟨n, y, cx⟩ := Wrap.block h.winds.opt.pos ((cv_focus hx).mono fun h => h.le)
  have r : CAt ⊤ (jac S.orbit.phi) y := jac_reg (h.charts.phi_reg _)
  refine ((CvJet.fixed r cx).roll_period ?_).sym
  exact Ev.all (jac_of_shift (h.charts.phi_shift n))

/-! ## Regular part as a chord model -/

theorem near {x : ℋ (X 4)} (hx : Cv (X.tail x) focus) :
    Ev (x ∈ interior (D.cove D.tail)) :=
  h.sound.cove_focus h.sound.tail_pos hx

theorem reg {x : ℋ (X 4)} (hx : Cv (X.tail x) focus) :
    ordinary.Sym ⊤ (aligned S a) x 1 1 :=
  sym_aligned (h.jacobian hx) (h.part.regular x ((h.near hx).mono fun hi =>
    ⟨trivial, interior_subset hi⟩))

theorem under : Ev (PBH.Under D S.orbit.aligned (aligned S a)) := by
  evt [h.part.pure.below] with e
  intro t
  have hc := mem_interior_iff_mem_nhds.mp (h.sound.axis_interior_cove t h.sound.tail_pos)
  filter_upwards [PBH.inlet_nhds hc, self_mem_nhdsWithin] with x hx (b : x ∈ PBH.bay D)
  have m := sub_eq_zero.mp (e x trivial hx (PBH.bay_punct b) (le_of_lt b))
  exact congrArg (fun u => Mat.pull (ER.unpack u) (jac S.orbit.phi x)) m

theorem axis (t : ℋ ℝ) :
    Ev (aligned S a (X.cons t focus) = S.orbit.aligned (X.cons t focus) ∧
      skew c S.v (aligned S a ∘ X.cons t) = 0) := by
  have r := h.reg (x := X.cons t focus) (by simp)
  evt [r.uc (c.N+1) le_top, h.under] with g u
  push_cast at g
  have hx : X.cons t focus ∈ tube 1 := (Drum.rad_focus_lt_one _).le
  have ag := h.winds.aligned_temporal _ hx
  have j : JEq (X.cons t focus) (c.N+1) S.orbit.aligned (aligned S a) := by
    rw [show X.cons t focus = D.axis t by simp [Drum.axis, h.sound.center]] at g hx ⊢
    exact u.jets h.sound ((h.winds.aligned_reg _ hx).lower (by
      norm_cast; have := h.winds.rates.many; omega)) g
  have p := j.pre (contDiffAt_const.xcons contDiffAt_id)
  exact ⟨j.value.symm, (skew_eq_tape p.left p.right (p.tape (by simp)) ag.temporal).symm.trans
    (h.winds.skew_zero _)⟩

variable (v : Scan c S.v)

theorem main : (v.sh ⊤).Main (fun _ => aligned S a) := by
  let T := v.sh ⊤
  have R (z : ℋ (X 4)) (hz : T.On z) := h.reg (v.close hz)
  refine Shell.plainMain (v.ok _) (fun y hy => ?_) ?_
  · obtain ⟨p, hp, j⟩ := h.winds.uniform.point ((v.inside T.on_root).mono fun h => h.le)
    have t := (h.winds.aligned_temporal _ hp).temporal
    -- From the actual limit at the root (temporal), infer the same limit at y.
    have g : Cv (aligned S a T.root) (S.orbit.aligned p) := j.val.congr'
      ((h.axis (T.x 0)).mono fun m => m.1.symm)
    have diff : Cv (aligned S a y - aligned S a T.root) 0 := by
      have near : Cv ‖y-T.root‖ 0 := by simpa using (v.close_sub hy).norm
      refine (Dom.self_norm.one_segment fun z hz => ((R z ?_).lower le_top).drift).cv_zero near
      evt [T.on_root, hy, hz] with hr hy hz
      exact (convex_segment ..).segment_subset hr hy hz
    have cp : Cv (aligned S a y) (S.orbit.aligned p) := by simpa using diff.add g
    refine ⟨(R y hy).lower le_top, ?_, (cp.post t.temporalSize_cont).dom⟩
    evt [cp.ev t.eventually, (R y hy).uc 0 le_top] with tem reg
    exact (TemporalAt.of_symm reg (tem (aligned_symm _ _))
      (Eventually.of_forall fun _ => aligned_symm _ _)).eventually_temporal
  · have he : Ev (∀ t, skew c S.v (aligned S a ∘ X.cons t) = 0) :=
      Ev.forall_iff.mpr fun t => (h.axis t).mono fun m => m.2
    evt [he]
    exact Eventually.of_forall fun t => he t

/-! ## Small remainder -/

/-- Precision through the barrier (at positive angular radius). The pure tail
vanishes on the bay (in the cove); on the remaining strip the tail bounds apply. -/
theorem defect {z : ℋ (X 4)} (hz : Cv (X.tail z) focus)
    (e : Ev (0 < D.ρ z ∧ D.v z ≤ D.hi (D.θ z))) :
    ordinary.Sym ⊤ (S.orbit.aligned - aligned S a) z (D.cost z)
      ((D.ρ z) ^ Source.m S.v) := by
  have c := h.near hz
  have b : ordinary.Sym ⊤ (S.orbit.G - a) z (D.cost z) ((D.ρ z)^Source.m S.v) := by
    by_cases l : Ev (D.v z < D.lo (D.θ z))
    · refine Sym.zero.congr ?_
      evt [l, c, h.part.pure.below] with l c f
      filter_upwards [mem_interior_iff_mem_nhds.mp c, (PBH.bay_open h.sound).mem_nhds l]
        with x hx b
      exact f x trivial hx (PBH.bay_punct b) (le_of_lt b)
    · have m := h.part.pure.band z (by
        evt [c, e, Ev.not_iff.mpr l] with c p l
        refine ⟨trivial, ⟨(interior_subset c).1, not_lt.mp l, p.2⟩,
          fun he => (h.sound.ρ_pos.mp p.1) ?_⟩
        simp [θ, rel, he])
      simpa using! m
  refine (sym_aligned ((h.jacobian hz).cost ?_) b).congr
    (Ev.all (EventuallyEq.of_eq (aligned_sub S.orbit.G a).symm))
  intro i
  apply Dom.of_le
  evt [c, e]
  simpa using (h.sound.cost_mem ⟨e.1,
    (interior_subset c).1.trans h.sound.tail_lt_one.le⟩ i).1.trans (le_abs_self _)

variable (hy : X.tail v.ref.1 ≠ 0)
  (hz : v.ref.1 0 < D.upper * rho S.v (X.tail v.ref.1))
include hy hz

/-- In the limiting cone strictly below the barrier: the actual event has
radius comparable to depth, and lies strictly below the actual barrier. -/
theorem upper :
    let T := v.sh ⊤
    ordinary.Dom (D.ρ T.y) T.d ∧ ordinary.Dom T.d (D.ρ T.y) ∧
      Ev (0 < D.ρ T.y ∧ D.v T.y < D.hi (D.θ T.y)) := by
  intro T
  let r : ℋ ℝ := rho S.v (X.tail v.q.1)
  have eq : Ev (D.v T.y = T.d * v.q.1 0 ∧ D.ρ T.y = T.d * r) := by
    evt []
    simp [T, Drum.v, ρ, θ, rel, h.sound.center, h.rates, Shell.y, Shell.map, Scan.sh,
      Shell.d, event, tail_com, v.good.weights.rho_adil (depth_pos ..).le, r]
  have dp : Ev (0 < T.d) := T.d_pos
  have dc : Cv T.d 0 := v.d ⊤ ▸ v.cold
  have w := v.good.weights
  have cr : Cv r (rho S.v (X.tail v.ref.1)) :=
    Cv.post (v.cv.fst_nhds.xtail) w.rho_reg.continuous.continuousAt
  have pr := w.rho_pos.mpr hy
  have d1 : ordinary.Dom (T.d * r) T.d := by dominance only [cr.dom]
  have d2 : ordinary.Dom T.d (T.d*r) := by dominance only [cr.lower_dom pr.ne']
  have eρ := eq.mono fun e => e.2.symm
  refine ⟨d1.congr eρ, d2.congr_right eρ, ?_⟩
  have e := (show Weights D.b from h.sound.weights).barrierExp_pos
  have c : Cv ((T.d*r)^barrierExp D.b) 0 := by
    simpa [Real.zero_rpow e.ne'] using (dc.mul cr).rpow_const (Or.inr e.le)
  have b : Ev (v.q.1 0 < r * (D.upper - (T.d*r)^barrierExp D.b)) :=
    (tendsto_pi_nhds.mp v.cv.fst_nhds 0).eventually_lt
      (cr.mul (tendsto_const_nhds.sub c)) (by simpa [mul_comm])
  evt [eq, dp, cr.ev (lt_mem_nhds pr), b] with eq dp hr b
  change 0 < D.ρ T.y ∧ _ < D.ρ T.y * (_ - D.ρ T.y ^ _)
  rw [eq.1, eq.2, mul_assoc]
  exact ⟨mul_pos dp hr, mul_lt_mul_of_pos_left b dp⟩

theorem pass : (v.sh ⊤).Pass 1 (fun _ => S.orbit.aligned) := by
  have ok := v.ok ⊤
  obtain ⟨p, q, e⟩ := h.upper v hy hz
  have r := e.mono fun l => l.1
  set T := v.sh ⊤
  have bd : ordinary.Dom T.d 1 := ok.depth
  have dp : Ev (0 < T.d) := T.d_pos
  -- Comoving composition fits the strip costs.
  have f : ordinary.Fits ⊤ T.map T.x 1 (D.cost T.y) := by
    refine (com_fits focus S.v T.τc (x := T.x)
      (fun i => ok.position.clm (Axes.coord i))).cost_right (Fin.cases ?_ ?_)
    · simpa [cost] using Dom.refl
    · intro i
      simp only [cost, X.cons_succ, h.rates]
      change ordinary.Dom _ (T.d ^ (-wt S.v i))
      dominance only [p, q, r, dp]
  refine Shell.Input.pass ⟨h.main v, ?_, ?_⟩ ok
  · have defct := h.defect (v.close T.on_y) (e.mono fun m => ⟨m.1, m.2.le⟩)
    have s := defct.comp (f := T.map) (x := T.x) f
    -- Plenty of smallness to recover one free spatial derivative.
    refine Shell.fine_one (s := (D.ρ T.y) ^ Source.m S.v) ok
      ((Shell.sym_lift s).lower le_top) (fun i => ?_)
    change ordinary.Dom ((D.ρ T.y) ^ Source.m S.v * 1) (T.d ^ 2 * T.d ^ wt S.v i)
    dominance only [v.good.m_large, p, r, dp, bd, (v.good.weights.wt_mem i).2]
  -- Temporal nondegeneracy from the basic low-order pass.
  · have t := (h.winds.main v).tame _ (v.sh 5).on_y
    exact ⟨t.temporal, t.bounded⟩

end Split

end High

-- end internal

public section

variable {c : Source.Config} {S : Station c} (h : S.Winds)
include h

/-- Tail compactification estimates under smooth wedge hypothesis.
Sym at ∞, i.e., for each finite k. -/
theorem field_high {D : Drum} (hn : S.Nest D)
    (hc : Tail.Clear ordinary S.v D (S.deckPlay D))
    {r u : ℋ ℝ} (hd : Cv (depth S.v r u) 0) {q : ℋ (Phase 3)} {q₀ : Phase 3}
    (hq : Cv q q₀) (hneg : q₀.2 0 < 0)
    (hy : X.tail q₀.1 ≠ 0) (hz : q₀.1 0 < D.upper * rho S.v (X.tail q₀.1)) :
    ordinary.Sym ⊤ (Function.uncurry (rhs (S.zoom.moving r) 0))
      (u, q) 1 (depth S.v r u ^ (0.4 * αs S.v 0)) := /-impl-/ by
  obtain ⟨a, p⟩ := hc.smooth.split
  obtain ⟨_, st⟩ := hn.sturdy
  have ch : S.orbit.Charts ⊤ :=
    ⟨h.valid, fun t => (hc.slots t).uc.cAt.fst.fst, fun t => congrArg Prod.fst (h.periodic t)⟩
  let v : Scan c S.v := ⟨h.rates, r, u, q, q₀, hd, hq, hneg⟩
  have s : High.Split S D a := ⟨h, st.toSound, hn.rates, ch, p⟩
  exact (v.field le_top (s.pass v hy hz)).2

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds
