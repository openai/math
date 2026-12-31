module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugSound
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Replay
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Pose.Valid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.VelocityFactor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Ports
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Poly
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.VelocityAPI

/-!
# Trial paths by a hierarchy of slot ODEs [V F4–5]

This file proves an abstract rendering principle for a class of
slot ODEs. At the poly basepoint we already have one solution; we
open up around this solution with polynomially controlled losses.
This uses the smooth finite dimensional model of velocity;
in particular, we have absolute bounds on the vector field's
state derivative, so don't pay exponential of the polynomial cost.

First application: solve for the pose. The velocity in this
equation has an alternate formula in terms of just spatial
metric jets **on the aligned side** and rates. We also need
rectangular smoothness in kit parameters and time; we can
obtain it by a direct recurrence on the ODE.

With pose assigned, we have a lab metric, so can solve the rest of
the slots by another reader equation. This realizes the whole
slots ODE (even when the metric is off-shell) near any time of the
slab. In particular we fulfill the `Game.Riff` contract.

`ScoreAPI` applies this construction and finishes the slot
prescription.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Tune

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate FastAdditive

noncomputable section

open Source hiding Stage Run
open ER Cyl Filter Topology Set Scale

open scoped Est

variable {c : Config} {g : Game c} {K : Scale}
variable {p : ℋ (Play c)} {a t : ℋ ℝ}

local notation "o" => g.kit p a

/-! ## A slot reader -/

/-- Finite dimensional reader equation. Think E a factor of slots,
D a set of inputs to the field that can already be read for trial solutions.

For `strings`, this load is a pair: spatial tape in aligned
coordinates, and rates. It's a function of kit and time completely
independent of any slot solutions. The second Part (`wind`)
uses the path from `strings` to compute its load. -/
structure Part (g : Game c) (D E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  load : Play c → ℝ → g.Kit → ℝ → D
  field : D × E → E
  view : Slots c →L[ℝ] E

namespace Part

variable {D E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (r : Part g D E)

def vector (p : Play c) (a : ℝ) (u : g.Kit) (t : ℝ) (x : E) :=
  r.field (r.load p a u t, x)

/-- Path along a solution. -/
abbrev path (p : Play c) (t : ℝ) := r.view (p.slots t)

/-- Assigned path. -/
def play (p : Play c) (a : ℝ) (u : g.Kit) (t : ℝ) :=
  Ode.flow (r.vector p a u) a t (r.view u.2.1)

lemma init (p : Play c) (a : ℝ) (u : g.Kit) : r.play p a u a = r.view u.2.1 :=
  Ode.flow_self

variable [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Near the base kit: matched solutions solve this ODE;
the load has poly control; at base kit the load and state are in
ordinary compact ranges of field regularity. -/
structure Valid (K : Scale) (p : ℋ (Play c)) (a : ℋ ℝ) (n : ℕ) : Prop extends g.Valid K p a where
  pos : 1 ≤ (n : ℕ∞)
  match_vector (u : ℋ g.Kit) (hu : K.Negl (u - g.kit p a)) :
    Ev (∀ q, g.Match p a u q → ∀ t ∈ g.I a,
      r.vector p a u t (r.path q t) = r.view (q.velocity t))
  poly_load (t : ℋ ℝ) (ht : Ev (t ∈ g.I a)) :
    K.PolyAt (n + 1) (fun x => r.load p a x.1 x.2) (g.kit p a, t)
  regular (t : ℋ ℝ) (ht : Ev (t ∈ g.I a)) :
    ∃ x, Cv (r.load p a (g.kit p a) t, r.path p t) x ∧ CAt ⊤ r.field x

namespace Valid

variable {r} {n : ℕ} [c.Ready] (h : r.Valid K p a n)

include h
local notation "F" => r.vector p a

omit [c.Ready] in
lemma match_sol (u : ℋ g.Kit) (hu : K.Negl (u - o)) :
    Ev (∀ q, g.Match p a u q → ∀ t ∈ g.I a,
      HasDerivAt (r.path q) (F u t (r.path q t)) t) := by
  evt [h.match_vector u hu] with he
  intro q hq t ht
  rw [he q hq t ht]
  exact r.view.hasFDerivAt.comp_hasDerivAt _ (hq.2.1.sol.slots t trivial)

variable [FiniteDimensional ℝ E]

lemma raw (ht : Ev (t ∈ g.I a)) :
    K.PolyAt n (fun q => Ode.flow (F q.1) a q.2.1 q.2.2) (o, t, r.path p a) ∧
    ∀ q : ℋ (g.Kit × ℝ × E), K.Negl (q - (o, t, r.path p a)) →
      Ev (Ode.Flows (F q.1) a q.2.1 q.2.2) := by
  have hI : Ev (uIcc a t ⊆ g.I a) := by
    evt [ht]
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  apply Ode.poly_flow (z := r.path p) h.pos
  · obtain ⟨_, _, ha⟩ := h.moment h.first
    obtain ⟨_, _, hb⟩ := h.moment ht
    exact Cv.dom (hb.sub ha)
  · evt [hI, h.match_sol o .refl, h.match_kit] with hI he hp
    exact fun s hs => (he p hp s (hI hs)).hasDerivWithinAt
  · intro s hs
    replace hs : Ev (s ∈ g.I a) := by evt [hs, hI]; exact hI hs
    obtain ⟨x, hx, hr⟩ := h.regular s hs
    have hm := Modt.of_cv (K := K) (hx.post continuousAt_snd)
    have hi := PolyAt.id (x := (o, s, r.path p s)) (n := n + 1)
      (h.modt_kit.prodMk ((h.time_modt hs).prodMk hm))
    have hl := (hi.fst.prodMk hi.snd.fst).thenPost (h.poly_load s hs) le_add_self
    exact ⟨hm,
      (hl.prodMk hi.snd.snd).thenPost (.of_cv (hr.lower le_top) hx) le_add_self,
      (hx.post (hr.fderiv_snd (l := ⊤) le_top).continuousAt).dom⟩

lemma poly (ht : Ev (t ∈ g.I a)) :
    K.PolyAt n (fun q => r.play p a q.1 q.2) (o, t) := by
  have hi := PolyAt.id (x := (o, t)) (n := n) (h.modt_kit.prodMk (h.time_modt ht))
  have hv := hi.fst.snd.fst.fixL r.view
  exact (hi.fst.prodMk (hi.snd.prodMk hv)).thenPost (h.raw ht).1 h.pos

lemma flows (ht : Ev (t ∈ g.I a)) {u : ℋ g.Kit} (hu : K.Negl (u - o))
    {s : ℋ ℝ} (hs : K.Negl (s - t)) :
    Ev (Ode.Flows (F u) a s (r.view u.2.1)) :=
  (h.raw ht).2 (u, s, r.view u.2.1) (hu.prodMk (hs.prodMk
    ((hu.snd.fst.fixL r.view).congr (.all (map_sub r.view _ _)))))

lemma capture {u : ℋ g.Kit} (hu : K.Negl (u - o)) :
    Ev (∀ q, g.Match p a u q → EqOn (r.play p a u) (r.path q) (g.I a)) := by
  have ht : Ev (a + g.s.L ∈ g.I a) := h.elapsed.mono fun ht => ⟨ht.le, le_rfl⟩
  evt [h.flows ht hu .refl, h.match_sol u hu] with hf he
  intro q hq
  have sol := hf.sol
  rw [uIcc_of_le (le_add_of_nonneg_right h.valid.pos.le)] at sol
  exact sol.unique' (fun s hs => (he q hq s hs).hasDerivWithinAt) ordConnected_Icc
    ⟨le_rfl, le_add_of_nonneg_right h.valid.pos.le⟩
    (Ode.flow_self.trans (congrArg r.view hq.2.2.2.1).symm)

lemma dt (ht : Ev (t ∈ g.I a)) {u : ℋ g.Kit} (hu : K.Negl (u - o))
    {s : ℋ ℝ} (hs : K.Negl (s - t)) :
    Ev (HasDerivAt (r.play p a u) (F u s (r.play p a u s)) s) :=
  (h.flows ht hu hs).mono fun hf => hf.hasDerivAt

/-- Gain rectangular smoothness from the load plus ODE. -/
lemma time (ht : Ev (t ∈ g.I a)) {d k : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (hl : TimeAt K d k (r.load p a) o t) :
    TimeAt K d (k + 1) (r.play p a) o t := by
  obtain ⟨x, hx, hx'⟩ := h.regular t ht
  have hx'' : Cv (r.load p a o t, r.play p a o t) x := by
    apply hx.congr_ev
    evt [h.capture .refl, h.match_kit, ht] with he hm ht
    rw [he p hm ht]
  have hp := (h.poly ht).fix_right.lower (Nat.cast_le.mpr hdn)
  suffices ∀ i, i ≤ k + 1 → TimeAt K d i (r.play p a) o t from this _ le_rfl
  intro i hi
  induction i with
  | zero =>
      refine .zero (fun u hu => ?_) hp
      exact (((h.poly ht).transfer (y := (u, t)) (hu.prodMk .refl)).fix_left.reg 0 (by simp)).mono
        fun he => CAt.ev he (by simp)
  | succ i ih =>
      have hj := (hl.lower le_rfl (Nat.succ_le_succ_iff.mp hi)).prodMk (ih (by omega))
      refine (hj.post (.of_cv (hx'.lower le_top) hx'') hd).primitive hp ?_
      exact fun _ hu => monad_nhds (K := K) fun _ hs => h.dt ht hu hs

end Valid
end Part

/-! ## The pose equation, in aligned terms -/

/-- Tape order for the pose equation. -/
abbrev height (c : Config) := c.N + 1

/-- Spatial tape of metric components at focus. -/
abbrev Slit (c : Config) := Tape (Fin 3) (Ten ℝ) (height c)

abbrev Reader (c : Config) := Slit c × Rates

def viewLag (r : Reader c × Pose c) (x : X 3) :=
  (unpack (r.1.1.evalAt focus (r.2.back x)) : Mat 4)

/-- Model of the pose equation in terms of the spatial tape. -/
def steer (r : Reader c × Pose c) : Pose c :=
  poseVel (viewLag r) r.1.2 r.2

lemma steer_reg {r : Reader c × Pose c} (hz : r.2.Valid)
    (ht : Temporal (unpack r.1.1.value)) : CAt ⊤ steer r := by
  refine FJ.Space.vel (z := Prod.snd) (g := viewLag) ?_ contDiffAt_fst.snd
  simp only [top_add]
  refine ⟨contDiffAt_snd, hz, ?_, by simpa [viewLag, Pose.center, hz.back_fwd, Tape.evalAt_self] using ht⟩
  have hb : CAt ⊤ (fun q => q.1.2.back q.2) (r, r.2.center) :=
    CAt.thenPost (x := (r, r.2.center)) (g := Function.uncurry Pose.back)
      (contDiffAt_fst.snd.prodMk contDiffAt_snd) (hz.smooth_back _)
  exact RootCalc.un (CAt.thenPost (contDiffAt_fst.prodMk hb)
    (Tape.cAt_evalAt_family contDiffAt_fst.fst contDiffAt_const _))

lemma steer_eq {f : X 3 → Ten ℝ} (h : CAt (height c) f focus)
    (ht : Temporal (unpack (f focus))) {z : Pose c} (hz : z.Valid) (v : Rates) :
    poseVel (fun x => unpack (f (z.back x))) v z =
      steer ((tape _ f focus, v), z) := by
  have hb : CAt (height c) z.back z.center :=
    (FJ.right (hz.smooth_back _)).lower le_top
  have e : JEq (z.back z.center) (height c) f ((tape (height c) f focus).evalAt focus) := by
    rw [Pose.center, hz.back_fwd]
    have j := FJ.Twin.eval h focus
    exact ⟨j.left, j.right, j.jets⟩
  apply FJ.jeq_vel hz
  · simpa [height] using! (e.pre hb).post (RootCalc.un (a := id) contDiffAt_id)
  · simpa [Pose.center, hz.back_fwd]

/-- The spatial tape read for the steering field. -/
def slit (p : Play c) (t : ℝ) : Slit c :=
  tape _ (p.G ∘ X.cons t) focus

lemma speed_eq {p : Play c} {t : ℝ} (hz : (p.pose t).Valid)
    (hr : CAt (height c) p.G (X.cons t focus)) (ht : Temporal (unpack (p.g (p.ray t)))) :
    (p.velocity t).pose = steer ((slit p t, p.rates), p.pose t) := by
  have hf := (show CAt (height c) (X.cons t) focus by est).thenPost hr
  simpa [Play.G, Play.phi, chart, hz.fwd_back] using! steer_eq hf ht hz p.rates

/-! ## Bounds at the anchor -/

section

variable {s : Stage}

open Source.Kernel

/-- Frozen inputs on this stage satisfy the following smoothness hypothesis. -/
abbrev Bed (s : Stage) := COn ⊤ s.par.base.data (tube 1)

lemma bed (h : PolyBase K s p) : Bed s :=
  fun _ hx => Ports.base_data (by simpa using h.studio.reg) hx

def scene (s : Stage) (p : Play c) (t : ℝ) : Scene c :=
  ⟨s.par.base.data, p.g, p.rates, t, p.frame t⟩

variable [c.Ready] (h : PolyBase K s p) {r : ℝ}

include h

lemma scene_ok (t : ℋ ℝ) : Ev (Ok (3*c.W : ℕ) (scene s p t)) := by
  have hb := bed h
  evt [h.solved, h.stage, h.feed] with hp hs hf
  have hx : p.ray t ∈ p.lab univ := ⟨X.cons t focus, ⟨hs.symm ▸ h.valid.ray t, trivial⟩, rfl⟩
  have hz := hp.sol.ok.pose t trivial
  exact ⟨hf.rates, hz, hp.sol.ok.temporal _ hx, (hp.reg.g _ hx).lower (by costs c []),
    (hb _ (Play.ray_small hz)).lower le_top⟩

omit [c.Ready] in
lemma tape_cv (t : ℋ ℝ) {n d : ℕ} {f : ℋ (X d → Ten ℝ)} {x : ℋ (X d)}
    (hf : ordinary.Sym n f x (fun _ => 1) 1) (he : Ev (f x = p.g (p.ray t))) :
    ∃ b, Cv (tape n f x) b ∧ Temporal (unpack b.value) := by
  have hs (i : TapeIdx (Fin d) n) := (hf.bound_one i.1 (Nat.cast_le.mpr i.2)).exists_cv
  choose b hb using hs
  obtain ⟨g, hg, ht⟩ := h.metric (X.cons t focus) (Ev.all (h.valid.ray t))
  exact ⟨b, tendsto_pi_nhds.mpr hb, (show g = Tape.value b from tendsto_nhds_unique hg
    (Cv.congr_ev (hb ⟨[], by simp⟩) he)) ▸ ht⟩

lemma metric_sym (t : ℋ ℝ) : ordinary.Sym (3*c.W : ℕ) p.g (p.ray t) (fun _ => 1) 1 :=
  .of_one_cost (fun _ hn => (scene_ok h t).mono fun ok => ok.reg.lower hn)
    (fun w hw _ => h.ray t w (Nat.cast_le.mp hw))

lemma cv_slit (ht : Cv t r) :
    ∃ b, Cv (slit p t) b ∧ Temporal (unpack b.value) := by
  obtain ⟨_, hz, hv⟩ := h.pose_cv t
  -- The chart on this slice has converging spatial jets;
  -- use them to control the change of variables in metric_sym.
  have hf := ((CvJet.const hz).prodMk (CvJet.id (cv_const (a := focus)))).smooth (hv.smooth_fwd _)
  have hc := ((CvJet.const ht).prodMk hf).clm (X.consEquiv 3).toContinuousLinearMap
  exact tape_cv h t (((metric_sym h t).lower (l := height c) (by unfold height; costs c [])).comp
    (f := p.phi ∘ X.cons t) (x := focus) (hc.sym.lower le_top).drift.fits_one) (.all rfl)

lemma cv_load (ht : Cv t r) :
    ∃ b, Cv (Kernel.load c.arity (scene s p t) (p.slots t).2) b ∧
      Temporal (unpack b.2.1.value) ∧ Source.Good c b.2.2.1 ∧ b.2.2.2.Valid := by
  obtain ⟨_, hm, hg⟩ := tape_cv h t ((metric_sym h t).lower (l := c.arity)
    (by unfold Config.arity; costs c [])) (.all rfl)
  obtain ⟨_, hv, hv', _⟩ := h.rates
  obtain ⟨_, hz, hz'⟩ := h.slots t
  have hx : Ev (p.ray t ∈ slab (Metric.closedBall r 1)) :=
    ((scene_ok h t).mono fun e => Play.ray_small e.valid).and
      (ht.ev (Metric.closedBall_mem_nhds _ zero_lt_one))
  obtain ⟨_, hy, hc⟩ := exists_cv_mem (slab_compact (isCompact_closedBall ..)) hx
  have hd := hc.post ((bed h _ hy.1).tape (l := ⊤) c.arity le_top).continuousAt
  exact ⟨_, hd.prodMk_nhds (hm.prodMk_nhds (hv.prodMk_nhds hz)), hg, hv', hz'⟩

/-- Speeds and accelerations both factor through finite loads
(`z2` in the slot recursion really computes acceleration). -/
public theorem pose_bounds (ht : Cv t r) : ∃ z, Cv (deriv p.pose t, deriv (deriv p.pose) t) z := by
  have le : c.N + 2 ≤ c.arity := by unfold Config.arity; costs c []
  obtain ⟨M, he, reg⟩ :=
    (((Factors.z1.raise (Nat.le_succ _)).pair Factors.z2).raise le).upgrade
  obtain ⟨b, hb, hg, hv, hz⟩ := cv_load h ht
  have hc := (reg b hv hg hz).continuousAt
  refine ⟨_, (hb.post (hc.fst.fst.prodMk hc.snd.fst)).congr_ev ?_⟩
  evt [scene_ok h t, h.solved] with h₀ hp
  have v (u) : HasDerivAt p.frame (scene s p u).z1 u := (hp.sol.slots u trivial).fst
  have path : Source.Run t (fun u => (u, p.frame u, 0)) (Kernel.state (scene s p t) 0)
      (Kernel.trend (scene s p t) 0) :=
    .here ((hasDerivAt_id' t).prodMk ((v t).prodMk (hasDerivAt_const t 0)))
  have a := Factors.z1.dtAlong (h₀.lower (by costs c [])) path
  change HasDerivAt (fun u => (scene s p u).z1) (scene s p t).z2 t at a
  have d : deriv p.pose = fun u => (scene s p u).z1.1 :=
    funext fun u => HasDerivAt.deriv (v u).fst
  rw [he (h₀.lower (by unfold Config.arity; costs c [])), d, HasDerivAt.deriv a.fst]

end

/-! ## Application to pose -/

section

open Torus (Fld)

abbrev Field (c : Config) := Fld 3 (letters c) (Ten ℝ)

def fieldTape (f : Field c) : Slit c := tape _ f.val focus

def decode (g : Game c) (y : g.Pad) (t : ℝ) : Field c :=
  Slate.atTime _ _ _ t y

def strings (g : Game c) : Part g (Reader c) (Pose c) where
  load p _ u t := (fieldTape (decode g u.2.2 t), (g.feed p u.1).rates)
  field := steer
  view := (ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.fst ..)

variable [c.Ready]

lemma fieldTape_poly {f : ℋ (Field c)} (hf : K.Modt f) :
    K.PolyAt (21 * c.W : ℕ) fieldTape f := by
  have h := (PolyAt.id (n := (22*c.W : ℕ)) hf).fld_right (by costs c []) focus
  exact (h.tape_right (height c) (by unfold height; costs c [])).fix_right

section

variable {p q : Play c} {u : g.Kit} {t : ℝ}
  (hq : g.Spot p u q (X.cons t focus))

include hq

-- On the aligned time slice the rendered field is just the decoded one
-- by definition, so get slit equality by precomposing the jet agreement.

lemma strings_read (a : ℝ) :
    (strings g).load p a u t = (slit q t, q.rates) := by
  have hi : CAt (11*c.W : ℕ) (X.cons t) focus := by est
  exact Prod.ext ((hq.render.pre hi).tape (by unfold height; costs c []))
    (congrArg Feed.rates hq.feed.symm)

lemma strings_vector (a : ℝ) :
    (strings g).vector p a u t (q.pose t) = (q.velocity t).pose := by
  rw [Part.vector, strings_read hq]
  exact (speed_eq hq.pose (hq.render.right.lower (by unfold height; costs c [])) hq.temporal).symm

end

variable (h : g.Valid K p a)

include h

lemma strings_valid : (strings g).Valid K p a (11 * c.W) where
  toValid := h
  pos := by costs c []
  match_vector _ _ := Ev.all fun _ hm _ ht => strings_vector (hm.spot_ray h.valid ht) _
  poly_load t ht := by
    have hi := PolyAt.id (x := (o, t)) (n := (11*c.W : ℕ) + 1)
      (h.modt_kit.prodMk (h.time_modt ht))
    have hp : K.PolyAt (depth c - 1 : ℕ) (fun x => decode g x.1 x.2) (o.2.2, t) :=
      Slate.poly (by costs c []) h.modt_pad
    have hd := (hi.fst.snd.snd.prodMk hi.snd).thenPost (hp.lower (by costs c [])) le_add_self
    exact (hd.thenPost ((fieldTape_poly hd.val).lower (by costs c [])) le_add_self).prodMk
      (hi.fst.fst.thenPost h.feed_rates le_add_self)
  regular t ht := by
    obtain ⟨_, _, hc⟩ := h.moment ht
    obtain ⟨_, hb, htem⟩ := cv_slit h.toPolyBase hc
    obtain ⟨_, hv, _⟩ := h.rates
    obtain ⟨_, hz, hz'⟩ := h.pose_cv t
    refine ⟨_, (Cv.congr_ev (hb.prodMk_nhds hv) ?_).prodMk_nhds hz, steer_reg hz' htem⟩
    evt [ht, h.match_kit] with ht hm
    exact (strings_read (hm.spot_ray h.valid ht) _).symm

lemma strings_time (ht : Ev (t ∈ g.I a)) :
    TimeAt K (layers c) (depth c + 1) ((strings g).play p a) o t := by
  have hd : 1 ≤ layers c := by costs c []
  apply (strings_valid h).time ht hd (by costs c [])
  have hi := PolyAt.id (n := layers c) h.modt_kit
  have hp : TimeAt K (layers c) (depth c) (decode g) o.2.2 t :=
    Slate.time h.modt_pad
  have hm := hp.p0.val
  have hf := hp.post ((fieldTape_poly hm).lower (by costs c [])) hd
  exact (TimeAt.pre (x := o) (f := fun u => u.2.2) hf hi.snd.snd hd).prodMk
    (.const (hi.fst.thenPost h.feed_rates (by exact_mod_cast hd)))

end

/-! ## Winds: all but pose -/

variable (g)

abbrev More (c : Config) := ℝ × Voices c

def more : Slots c →L[ℝ] More c :=
  ((ContinuousLinearMap.snd ..).comp (ContinuousLinearMap.fst ..)).prod
    (ContinuousLinearMap.snd ..)

def full (z : Pose c) (w : More c) : Slots c :=
  ((z, w.1), w.2)

abbrev Deck (c : Config) := DTape c.arity × GTape c.arity × Rates × Pose c

def deck (s : Stage) (q : Play c) (t : ℝ) : Deck c :=
  (tape _ s.par.base.data (q.ray t), tape _ q.g (q.ray t), q.rates, q.pose t)

def finish (x : Deck c × More c) :=
  more (velocityTape x.1.1 x.1.2.1 x.1.2.2.1 (full x.1.2.2.2 x.2))

/-- The load only needs pose assigned; put the other slots arbitrarily at zero. -/
def wind : Part g (Deck c) (More c) where
  load p a u := deck g.s (g.trial p (fun v t => full ((strings g).play p a v t) 0) u)
  field := finish
  view := more

public def assign (p : Play c) (a : ℝ) : g.Assignment := fun u t =>
  full ((strings g).play p a u t) ((wind g).play p a u t)

lemma finish_reg (b : DTape c.arity) {d : GTape c.arity}
    (ht : Temporal (unpack d.value)) {v : Rates} (hv : Source.Good c v)
    {z : Pose c} (hz : z.Valid) (w : More c) :
    CAt ⊤ finish ((b, d, v, z), w) := by
  have hu : CAt ⊤ (fun x => (x.1.1, x.1.2.1, x.1.2.2.1, full x.1.2.2.2 x.2)) ((b, d, v, z), w) :=
    by unfold full; est
  exact (hu.thenPost (smooth_velocityTape _ hv ht hz)).thenPost more.contDiff.contDiffAt

variable {g} [c.Ready]

lemma finish_eq {p q : Play c} {u : g.Kit} {t : ℝ} (hq : g.Spot p u q (X.cons t focus))
    (hb : Bed g.s) (hv : Source.Good c (g.feed p u.1).rates) :
    Usable (c.arity + 1) q.par.base q.g q.rates t (q.slots t) ∧
    finish (deck g.s q t, more (q.slots t)) = more (q.velocity t) := by
  rw [← hq.feed] at hv
  rw [Play.velocity, hq.stage]
  have hu : Usable (c.arity + 1) g.s.par.base q.g q.rates t (q.slots t) :=
    ⟨hv, hq.pose, hq.temporal, hq.metric.lower (by unfold Config.arity; costs c []),
      (hb _ (Play.ray_small hq.pose)).lower le_top⟩
  rw [velocity_eq (hu.of_le le_self_add)]
  exact ⟨hu, rfl⟩

/-! ## Pose prescription gives access to moderate rendering,
now applied to the lab metric and remaining ODE. -/

/-- Corresponding `Source` data for interpreting slots. -/
@[expose] public def voices (q : Play c) : Conductor c where
  f := q.par.base
  g := q.g
  v := q.rates
  s := q.slots

variable {s : ℋ ℝ} (h : g.Valid K p a) {u : ℋ g.Kit}

include h
local notation "Z" => assign g p a
local notation "T" => g.trial p Z
local notation "K₀" => (9*c.W : ℕ)

-- First projection of the full prescription, without relying yet
-- on anything about wind solution.

lemma overture : g.Intro K p a Z where
  toValid := h
  capturePose _ := (strings_valid h).capture
  poly_pose _ := (strings_valid h).poly
  time_pose _ := strings_time h

omit [c.Ready] in
lemma rate_ok (hu : K.Negl (u - o)) : Ev (Source.Good c (g.feed p u.1).rates) :=
  h.good_rates (negl_sub_origin.mp hu.fst)

-- On true solutions the formal wind load is the true one:
-- rendering agrees through jets using only the pose part!

lemma wind_read (hu : K.Negl (u - o)) :
    Ev (∀ q, g.Match p a u q → ∀ t ∈ g.I a, (wind g).load p a u t = deck g.s q t) := by
  evt [(overture h).match_g_jet hu] with he
  intro q hm t ht
  obtain ⟨hz, hg⟩ := he q hm
  have hr : (T u).ray t = q.ray t := congrArg (·.event t) (hz ht)
  have hx : q.ray t ∈ q.lab (g.I a) :=
    ⟨X.cons t focus, (by rw [hm.1]; exact ⟨h.valid.ray t, ht⟩), rfl⟩
  change deck g.s (T u) t = _
  rw [deck, deck, hr, (hg _ hx).tape (by unfold Config.arity; costs c []), hz ht]
  simp only [Play.rates, hm.2.2.1]
  rfl

lemma wind_valid : (wind g).Valid K p a K₀ where
  toValid := h
  pos := by costs c []
  match_vector u hu := by
    evt [wind_read h hu, rate_ok h hu] with he hv
    intro q hm t ht
    rw [Part.vector, he q hm t ht]
    exact (finish_eq (hm.spot_ray h.valid ht) (bed h.toPolyBase) hv).2
  poly_load t ht := by
    have hz := overture h
    have hi := PolyAt.id (x := (o, t)) (n := K₀ + 1) (h.modt_kit.prodMk (h.time_modt ht))
    obtain ⟨_, hy, hc⟩ := hz.cv_ray ht .refl .refl
    have hl : (K₀ + 1 : ℕ∞) ≤ (11*c.W : ℕ) := by costs c []
    have hr := (hz.poly_ray ht).lower hl
    have hd := hr.thenPost (.of_cv ((bed h.toPolyBase _ hy).tape c.arity le_top) hc) le_add_self
    have hm := (hi.fst.prodMk hr).thenPost ((hz.poly_g_ray ht).tape_right c.arity
      (by unfold Config.arity; costs c [])) le_add_self
    have hv := hi.fst.fst.thenPost h.feed_rates le_add_self
    exact hd.prodMk (hm.prodMk (hv.prodMk ((hz.poly_pose _ ht).lower hl)))
  regular t ht := by
    obtain ⟨_, _, hc⟩ := h.moment ht
    obtain ⟨b, hb, hg, hv, hz⟩ := cv_load h.toPolyBase hc
    let split (w : VelJet.Bundle c c.arity) := ((w.1, w.2.1, w.2.2.1, w.2.2.2.1.1), more w.2.2.2)
    have cs : ContinuousAt split b := by unfold split; fun_prop
    refine ⟨_, (hb.post cs).congr_ev ?_, finish_reg b.1 hg hv hz _⟩
    evt [wind_read h .refl, h.match_kit, ht] with he hm ht
    rw [he p hm t ht]
    rfl

/-- The full prescription plays even near the slab. -/
public theorem plays (ht : Ev (t ∈ g.I a)) (hu : K.Negl (u - o)) (hs : K.Negl (s - t)) :
    Ev ((voices (T u)).Plays s) := by
  evt [(strings_valid h).dt ht hu hs, (wind_valid h).dt ht hu hs,
    (overture h).spot_ray ht hu hs, rate_ok h hu, h.settings, h.stage] with hp hm hq hv he eq
  obtain ⟨ok, e⟩ := finish_eq hq (bed h.toPolyBase) hv
  refine Conductor.plays_unit ok ?_ ?_
  · have hp' := hp.congr_deriv (strings_vector hq a)
    have hm' := hm.congr_deriv e
    exact (hp'.prodMk hm'.fst).prodMk hm'.snd
  · have hscale := he.scale
    rw [eq] at hscale
    exact hq.pose.scale_cov hscale s

public theorem strum : g.Riff K p a Z where
  toIntro := overture h
  init u hu := by
    refine Ev.and_iff.mpr ⟨.all ?_, ?_⟩
    · intro
      change assign g p a u a = _
      rw [assign, Part.init, Part.init]
      rfl
    · exact Ev.forall_dep.mpr fun _ => Ev.imp_iff.mpr fun ht =>
        (plays h ht hu .refl).mono fun hy => hy.slots
  capture u hu := by
    evt [(strings_valid h).capture hu, (wind_valid h).capture hu] with he hf
    intro q hm t ht
    change assign g p a u t = _
    rw [assign, he q hm ht, hf q hm ht]
    rfl
  poly_slots t ht := by
    have he := ((strings_valid h).poly ht).lower (show (K₀ : ℕ∞) ≤ _ by costs c [])
    have hf := (wind_valid h).poly ht
    exact (he.prodMk hf.fst).prodMk hf.snd

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Tune
