module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.VelocityFactor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Indicial
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.SkewAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PullLinear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PullFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportCovariance
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourcePoseStamp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Aligned coefficients on a slice from a finite medium jet

The moving chart is determined on a slice by (frame, speed, acceleration)
for purposes of pulling the wave operator. We prove this including comparison
at different times; thus we may take the comparison chart to be given by
a frame quadratic at time zero, removing dependence on absolute time.
Aligned coefficients and their Taylor coefficients factor through those
three variables and medium jets, hence through a bundle.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Kernel

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Filter Topology Cyl ER Wave FJ
open scoped EO Est

variable {c : Config} {k : ℕ∞} {n : ℕ}

lemma chart_at {t : ℝ} {z : ℝ → Pose c} (hz : CAt (k+1) z t) (hv : (z t).Valid) (x : X 3) :
    Ray.ChartAt k (chart z) (X.cons t x) := by
  have hr : CAt (k+1) z (X.cons t x 0) := by simpa using hz
  have valid : (z (X.cons t x 0)).Valid := by simpa using hv
  exact ⟨chart_reg hr valid, Eventually.of_forall (chart_time z),
    (chart_det (hr.lower (by enat_omega)) valid).ne'⟩

lemma wp_align {φ : X 4 → X 4} {x : X 4}
    {ι : Type} [DecidableEq ι] {L : LinearEq ι} {g : GField}
    (hc : Ray.ChartAt k φ x) (ht : Temporal (g (φ x)))
    (h : (L (φ x)).p = wpOf (g (φ x))) :
    (LinearEq.align L φ x).p = wpOf (pullMetric φ g x) := by
  change (L (φ x)).p.pull (invChange φ x) = _
  rw [h]
  exact wpOf_invChange ht (changeJet_time (hc.reg.diff (by enat_omega)) hc.time) hc.det

lemma cross_pos {z : ℝ → Pose c} {t : ℝ} {v : Rates}
    {ι : Type} [DecidableEq ι] {L : LinearEq ι} {g : GField}
    (hc : CAt 2 z t) (hz : (z t).Valid)
    (hd : HasDerivAt z (poseVel (g ∘ X.cons t) v (z t)) t)
    (ht : TemporalAt (c.N+1) g ((z t).event t))
    (hp : (L ((z t).event t)).p = wpOf (g ((z t).event t))) :
    0 < crossCoeff (LinearEq.align L (chart z) (X.cons t focus)) := by
  have hs := Wedge.skew_of_pose (hc.lower (by enat_omega)) hz ht hd
  have chart := chart_at (k := 1) hc hz focus
  have ex : Source.chart z (X.cons t focus) = (z t).event t := by
    simp [Source.chart, Pose.event, Pose.center]
  rw [← ex] at hp ht
  have pull := chart.temporalAt
    ⟨ht.smooth.lower (by enat_omega), ht.eventually_temporal⟩
  have h := wp_align chart ht.eventually_temporal.self_of_nhds hp
  exact Wedge.cross_pos ((show CAt 1 (X.cons t) focus by est).thenPost pull.smooth)
    pull.eventually_temporal.self_of_nhds hs h

/-- In particular `r.map` is the quadratic `bridge` through this stamp,
by definition (`Scene.quadratic` projects to `PoseStamp.quad`). -/
def Scene.stamp (r : Scene c) : PoseStamp c := (r.z.1, r.z1.1, r.z2.1)

lemma Scene.d_pos {r : Scene c} (h : Ok (c.N+1) r) : 0 < r.d := by
  have hj : r.stamp.quad r.t r.t = r.z.1 := r.stamp.center _
  exact cross_pos ((r.stamp.quad_reg r.t).lower le_top) (by rw [hj]; exact h.valid)
    (z := r.stamp.quad r.t) (v := r.v) (g := tensor r.g) (L := r.lab)
    (by rw [hj]; exact r.stamp.hasDerivAt r.t)
    (by rw [hj]; exact h.temporal) (by rfl)

/-! Input rule for the wave. -/

def args (p : GTape 2 × Data ℝ) : Inp ℝ :=
  Inp.mk p.1.value (fun i => p.1 ⟨[i], by simp⟩)
    (fun i j => p.1 ⟨[i, j], le_rfl⟩) p.2

def seed (p : GTape 2 × Data ℝ) : Coeff IdS := (args p).eCoeff

lemma seed_reg {p : GTape 2 × Data ℝ} (ht : Temporal (unpack p.1.value)) :
    CAt ⊤ seed p := by
  have ha : CAt ⊤ args p := by
    refine contDiffAt_pi.mpr fun i => ?_
    cases i <;> dsimp only [args, Inp.mk, Tape.value] <;> change CAt ⊤ _ p <;> est
  exact ha.thenPost (Inp.eCoeff_cAt (by exact ht))

/-! ### Emulation from tapes

At any point on the slice the inverse change jet comes from the polynomial
bridge at time zero (`snap`); combine it with the Eulerian coefficients
computed on true data (`realArgs` feeds into `seed`). Thus `mimic`, which
instead evaluates those arguments on polynomials centered at the event
at time zero, recovers the aligned coefficients to the required order. -/

open PoseStamp

abbrev MetaW (c : Config) (n : ℕ) := PoseStamp c × DTape n × GTape n

def metaW (n : ℕ) (r : Scene c) : MetaW c n :=
  (r.stamp, tape n r.data r.base, tape n r.g r.base)

def mimicArgs (m : MetaW c n) (x : X 3) :=
  let e := m.1.1.event 0
  let y := X.cons 0 (m.1.1.fwd x)
  (tape 2 (m.2.2.evalAt e) y, m.2.1.evalAt e y)

def mimic (m : MetaW c n) (x : X 3) : Coeff IdS :=
  (seed (mimicArgs m x)).pull (snap m.1 x)

lemma mimic_reg {m : MetaW c n} (hj : m.1.1.Valid) (ht : Temporal (unpack m.2.2.value)) :
    CAt ⊤ (Function.uncurry mimic) (m, focus) := by
  have he := event (p := m) contDiffAt_fst.fst hj (contDiffAt_const (c := 0)) (k := ⊤)
  have stamp : CAt ⊤ (fun q => (((0 : ℝ), q.1.1), q.2)) (m, focus) := by est
  have mark := stamp.thenPost (TimedStamp.mark_ok (z := (0, m.1)) hj focus).1
  have hy : CAt ⊤ (fun q => (q.1, X.cons 0 (q.1.1.1.fwd q.2))) (m, focus) :=
    contDiffAt_fst.prodMk mark.fst
  have ha : CAt ⊤ (Function.uncurry mimicArgs) (m, focus) :=
    (hy.thenPost ((Tape.cAt_evalAt_family contDiffAt_snd.snd he _).tape_joint 2 le_top)).prodMk
      (hy.thenPost (Tape.cAt_evalAt_family contDiffAt_snd.fst he _))
  refine Coeff.cAt_pull (ha.thenPost (seed_reg ?_)) mark.snd
  change Temporal (unpack (m.2.2.evalAt (m.1.1.event 0) (m.1.1.event 0)))
  rwa [Tape.evalAt_self]

variable {r : Scene c}

def realArgs (r : Scene c) (x : X 3) : GTape 2 × Data ℝ :=
  let y := X.cons r.t (r.z.1.fwd x)
  (tape 2 r.g y, r.data y)

lemma aligned_eq (r : Scene c) :
    r.aligned = fun x => (seed (realArgs r x)).pull (snap r.stamp x) := by
  funext x
  let j := r.stamp
  unfold Scene.aligned LinearEq.align
  rw [show r.map = bridge j r.t from rfl, bridge_pt, snap_bridge]
  rfl

lemma mimic_eq (hr : Ok n r) (hn : k + 2 ≤ n) :
    JEq focus k r.aligned (mimic (metaW n r)) := by
  rw [aligned_eq]
  let j := r.stamp
  have hj : j.1.Valid := hr.valid
  let y := r.z.1.event 0
  have he : JEq focus k (realArgs r) (mimicArgs (metaW n r)) :=
    (((Twin.eval hr.reg y).tapes 2 hn).spatial.prodMk
      ((Twin.eval hr.data y).lower (by enat_omega)).spatial).pre
      (p := r.z.1.fwd) ((hr.valid.fwd_reg focus).lower le_top)
  have ht : Temporal (unpack (realArgs r focus).1.value) := hr.temp
  have a := he.post ((seed_reg ht).lower le_top)
  have b := JEq.refl ((snap_ok hj focus).1.right.lower (l := k) le_top)
  exact (a.prodMk b).post (Coeff.cAt_pull contDiffAt_fst contDiffAt_snd)

/-! ### Closing the factorizations -/

lemma diag_reg (x : ℝ) : CAt k diag x := by
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  unfold diag
  split_ifs <;> [exact contDiffAt_id; exact contDiffAt_const]

lemma dilator_reg (p : Rates × X 3) :
    CAt k (Function.uncurry dilator) p := by
  unfold Function.uncurry dilator Rates.κ Rates.b
  est

lemma weight_reg (p : Coeff IdS × Rates × X 3) (o : Op) :
    CAt k (fun q => weightMatrix q.1 q.2.1 q.2.2 o) p := by
  have hd : CAt k (fun q => dilator q.2.1 q.2.2) p :=
    CAt.thenPost contDiffAt_snd (dilator_reg _)
  cases o <;> dsimp only [weightMatrix, Coeff.low, Coeff.p, WP.c, WP.d, Rates.κ, Rates.b] <;>
    est [@diag_reg]
  unfold Rates.b; est

namespace Factors

lemma path (hn : c.N+2 ≤ n) : Factors n (c := c) (fun r _ => r.stamp) :=
  (z.pair ((z1.raise (by omega)).pair (z2.raise hn))).post
    (fun p => (p.1.1, p.2.1.1, p.2.2.1)) (by intros; est)

lemma metadata (hn : c.N+2 ≤ n) : Factors n (c := c) (fun r _ => metaW n r) :=
  (path hn).pair (base.post (fun p => (p.1, p.2.1)) (by intros; est))

lemma aligned (hn : c.N+2 ≤ n) : Factors n (c := c) (fun r _ => r.aligned focus) := by
  refine ((metadata hn).post (fun m => mimic m focus) ?_).eq ?_
  · intro r hr w
    exact (mimic_reg (m := metaW n r) hr.valid hr.temp).left
  · intro r hr w
    exact (mimic_eq hr (k := 0) (by enat_omega)).value.symm

lemma taylor (hn : c.N+2 ≤ n) (hd : c.D+2 ≤ n) (i : Term c) :
    Factors n (fun (r : Scene c) _ => taylorMatrix r.aligned r.v i) := by
  refine (((metadata hn).pair v).post (fun p => taylorMatrix (mimic p.1) p.2 i) ?_).eq ?_
  · intro r hr w
    let p := (metaW n r, r.v)
    let A (q : MetaW c n × Rates) (x : X 3) := weightMatrix (mimic q.1 x) q.2 x i.1
    have ha : CAt ⊤ (Function.uncurry A) (p, focus) := by
      have hx : CAt ⊤ (fun q => (q.1.1, q.2)) (p, focus) := by est
      have hm := hx.thenPost (mimic_reg hr.valid hr.temp)
      exact CAt.thenPost (hm.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd)) (weight_reg _ i.1)
    have h := (ha.pds_joint (l := ⊤) i.vars le_top).left
    exact (contDiffAt_const (c := (i.vars.length.factorial : ℝ)⁻¹)).smul h
  · intro r hr w
    have : i.vars.length ≤ c.D := i.2.property
    have he := mimic_eq hr (k := i.vars.length) (by enat_omega)
    have h : CAt i.vars.length (fun x => (r.v, x)) focus := by est
    have he' := (he.prodMk (JEq.refl h)).post (weight_reg _ i.1)
    unfold taylorMatrix
    exact congrArg _ (he'.jets _ le_rfl).symm

lemma invd (hn : c.N+2 ≤ n) : Factors n (c := c) (fun r _ => r.d⁻¹) := by
  refine (aligned hn).post (fun a => (crossCoeff a)⁻¹) ?_
  intro r hr w
  have hd := Scene.d_pos (hr.lower (by enat_omega))
  unfold crossCoeff Coeff.p WP.d
  est
  exact hd.ne'

lemma indicial (hn : c.N+2 ≤ n) : Factors n (c := c) (fun r _ => r.R) := by
  refine ((v.pair ((invd hn).pair (aligned hn))).post
    (fun p => diag p.1.κ + p.2.1 • p.2.2.low (some 1)) ?_)
  intro r hr w
  unfold Rates.κ Coeff.low
  est [@diag_reg]

end Factors

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Kernel
