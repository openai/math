module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Lift
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bridge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PathEst -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Characteristic normal propagation (`Flows.normal`)

Let f vanish on the hypersurface, with null differential there.
At a normal point, rescale f so the momentum is df. On the hypersurface
we have the local dispersion relation ∂ₜf + H(t, x, ∂ₓf) = 0 by nullness
and the choice of root. Differentiating tangentially at fixed time shows
the graph momentum satisfies the momentum equation along the base
characteristic field up to a multiple of the momentum (`error_radial`).
Integrate on the level, use ray uniqueness modulo radial correction;
finish by a clopen argument.

Works even up to an endpoint where nullness is only given on one side in time.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Est

open Function Set Filter Topology

variable {n : ℕ} {G : X (n+1) → Mat (n+1)}
variable {s t : ℝ} {z : Phase n}

/-- Coordinate differential (also called `gradCov`). -/
def diff {d : ℕ} (f : X d → ℝ) (x : X d) : X d := fun i => pd i f x

variable {f : X (n+1) → ℝ}

-- begin internal

open Mat hiding inv_inv
open scoped PathEst
variable {x : X (n+1)}

private lemma diff_reg (hf : CAt 2 f x) : CAt 1 (diff f) x :=
  gradCov_reg hf

private lemma diff_dot (f : X (n+1) → ℝ) (x v : X (n+1)) :
    diff f x ⬝ᵥ v = fderiv ℝ f x v := by
  rw [dotProduct_comm, fderiv_eq_sum]
  rfl

private lemma diff_symm (hf : CAt 2 f x) (v w : X (n+1)) :
    fderiv ℝ (diff f) x v ⬝ᵥ w = fderiv ℝ (diff f) x w ⬝ᵥ v := by
  have d : CAt 1 (fderiv ℝ f) x := by est
  have a (v w) := ((Moves.of_diff (diff_reg hf).diff1).dot (Moves.const _ _ w)).eq
    ((Moves.of_diff (v := v) d.diff1).clm_apply (Moves.const _ _ w))
    (.of_forall fun _ => diff_dot ..)
  simp only [dotProduct_zero, zero_add, map_zero] at a
  rw [a, a, hf.isSymmSndFDerivAt (by simp) v w]

/-! ## Paths on a level -/

-- Extend a vector field to stay on the level set, correcting
-- only by a spatial multiple of the normal.

private def project (p v : X (n+1)) :=
  v - ((p ⬝ᵥ v) / (X.tail p ⬝ᵥ X.tail p)) • X.cons 0 (X.tail p)

private lemma project_eq {p v : X (n+1)} (h : p ⬝ᵥ v = 0) : project p v = v := by
  simp [project, h]

private lemma dot_ne {p : X n} (h : p ≠ 0) : p ⬝ᵥ p ≠ 0 :=
  dotProduct_self_eq_zero.not.mpr h

private lemma dot_space (p : X (n+1)) (v : X n) :
    p ⬝ᵥ X.cons 0 v = X.tail p ⬝ᵥ v := by
  rw [X.dot_tail, X.cons_zero, mul_zero, zero_add, X.tail_cons]

private lemma project_orth (p v : X (n+1)) (h : X.tail p ≠ 0) :
    p ⬝ᵥ project p v = 0 := by
  rw [project, dotProduct_sub, dotProduct_smul, smul_eq_mul, dot_space,
    div_mul_cancel₀ _ (dot_ne h), sub_self]

private lemma constant_near {g : ℝ → ℝ} (h : ∀ᶠ t in 𝓝 s, HasDerivAt g 0 t) :
    ∀ᶠ t in 𝓝 s, g t = g s := by
  suffices ∀ᶠ t in 𝓝 s, ∀ u ∈ uIcc s t, HasDerivAt g 0 u from
    this.mono fun _ ht => PathInt.const _ ordConnected_uIcc left_mem_uIcc right_mem_uIcc
      (fun u hu => (ht u hu).hasDerivWithinAt)
  exact (tendsto_const_nhds.uIcc tendsto_id).eventually h.smallSets

private lemma level_path (hf : CAt 2 f x) (hp : X.tail (diff f x) ≠ 0)
    {v : X (n+1) → X (n+1)} (hv : CAt 1 v x) (s c : ℝ) (hc : ∀ y, v y 0 = c) :
    ∃ X : ℝ → X (n+1), X s = x ∧
      ∀ᶠ t in 𝓝 s, X t 0 = x 0 + c*(t-s) ∧ f (X t) = f x ∧
        HasDerivAt X (project (diff f (X t)) (v (X t))) t := by
  let w (_ : ℝ) y := project (diff f y) (v y)
  have d : CAt 1 (uncurry w) (s, x) := by
    unfold uncurry w project
    est [diff_reg hf]
    exact dot_ne hp
  let y t := Ode.flow w s t x
  have y0 : y s = x := Ode.flow_self
  have a : ∀ᶠ t in 𝓝 s, HasDerivAt y (w t (y t)) t := by
    have r := Ode.regular_of_contDiffAt d (by simp)
    filter_upwards [Ode.isOpen_flows.mem_nhds r.flows] with t ht using Ode.Flows.hasDerivAt ht
  have b := constant_near (g := fun t => y t 0 - c*(t-s)) (s := s) (by
    filter_upwards [a] with t h
    simpa [w, project, hc] using!
      ((Moves.of_deriv h).apply 0).to_deriv.sub (((hasDerivAt_id' t).sub_const s).const_mul c))
  have hy : Tendsto y (𝓝 s) (𝓝 x) := y0 ▸ a.self_of_nhds.continuousAt
  have p : CAt 1 (fun x => X.tail (diff f x)) x := by est [diff_reg hf]
  have e := constant_near (g := fun t => f (y t)) (s := s) (by
    filter_upwards [a, hy.eventually (hf.ev (by decide)),
      hy.eventually (p.continuousAt.eventually_ne hp)] with t h d ne
    have k := (d.diff (by decide)).hasFDerivAt.comp_hasDerivAt t h
    unfold w at k
    rw [← diff_dot, project_orth _ _ ne] at k
    exact k)
  refine ⟨y, y0, ?_⟩
  rw [y0] at b e
  filter_upwards [a, b, e] with t h ht he
  exact ⟨sub_eq_iff_eq_add.mp (by simpa using ht), he, h⟩

/-! ## The graph; infinitesimal argument -/

/-- Graph lift. -/
private def Z (f : X (n+1) → ℝ) (x : X (n+1)) : Phase n :=
  (X.tail x, X.tail (diff f x))

private lemma Z_event : event (x 0) (Z f x) = x := X.cons_tail _

/-- Normalized characteristic field (candidate, before checking dispersion). -/
private def V (G : X (n+1) → Mat (n+1)) (f : X (n+1) → ℝ) (x : X (n+1)) : X (n+1) :=
  event 1 (rhs G 0 (x 0) (Z f x))

private def errorP (G : X (n+1) → Mat (n+1)) (f : X (n+1) → ℝ) (x : X (n+1)) : X n :=
  (rhs G 0 (x 0) (Z f x)).2 - X.tail (fderiv ℝ (diff f) x (V G f x))

private def coeff (G : X (n+1) → Mat (n+1)) (f : X (n+1) → ℝ) (x : X (n+1)) : ℝ :=
  (errorP G f x ⬝ᵥ (Z f x).2) / ((Z f x).2 ⬝ᵥ (Z f x).2)

private lemma Z_reg (hf : CAt 2 f x) : CAt 1 (Z f) x := by
  unfold Z; est [diff_reg hf]

private lemma coeff_cont (hf : CAt 2 f x) (h : Good G 0 (x 0) (Z f x)) :
    CAt 1 (V G f) x ∧ ContinuousAt (coeff G f) x := by
  have z := Z_reg hf
  have a := h.reg_rhs.chain (f := fun x => (x 0, Z f x)) (x := x) (by est)
  dsimp only [uncurry] at a
  have b : CAt 1 (V G f) x := by unfold V event; est
  have r : CAt 0 (errorP G f) x := by unfold errorP; est [diff_reg hf]
  have d : CAt 0 (coeff G f) x := by
    unfold coeff
    est
    exact dot_ne h.snd_ne
  exact ⟨b, d.continuousAt⟩

/-- The dispersion relation. -/
private def Shell (G : X (n+1) → Mat (n+1)) (f : X (n+1) → ℝ) (x : X (n+1)) : Prop :=
  momentum G 0 (x 0) (Z f x) = diff f x

private lemma dot_V (q : X (n+1)) :
    q ⬝ᵥ V G f x = q 0 + X.tail q ⬝ᵥ (rhs G 0 (x 0) (Z f x)).1 := by
  rw [V, X.dot_tail, event, X.cons_zero, mul_one, X.tail_cons]

private lemma H_shell (h : Shell G f x) : diff f x 0 = -H G 0 (x 0) (Z f x) := by
  rw [← h, momentum, cov, X.cons_zero]
  rfl

private lemma shell_orth (h : Good G 0 (x 0) (Z f x)) (hs : Shell G f x) :
    diff f x ⬝ᵥ V G f x = 0 := by
  rw [dot_V, H_shell hs, ← h.taut_rhs]
  exact neg_add_cancel _

-- Pair the error against an arbitrary spatial variation staying on the
-- characteristic set. Differentiate p₀ + H = 0 in that direction.

private lemma err_dot (hf : CAt 2 f x) (h : Good G 0 (x 0) (Z f x))
    (w : X n) (m : ℝ → X (n+1)) (hm : m 0 = x) (d : HasDerivAt m (X.cons 0 w) 0)
    (hs : ∀ᶠ t in 𝓝 (0 : ℝ), m t 0 = x 0 ∧ Shell G f (m t)) :
    errorP G f x ⬝ᵥ w = 0 := by
  have dm : Moves m 0 1 x (X.cons 0 w) := hm ▸ Moves.of_deriv d
  have a := dm.trans (Moves.of_diff (diff_reg hf).diff1)
  have r : CAt 2 (H G 0 (x 0)) (Z f x) := h.reg_H.right
  have b := dm.tail.pair a.tail
  rw [X.tail_cons] at b
  have e := (a.apply 0).eq
    (b.trans (Moves.of_diff (r.diff (by decide)))).neg (by
      filter_upwards [hs] with t ht
      have k := H_shell ht.2
      rw [ht.1] at k
      exact k)
  change _ = -fderiv ℝ _ (Z f x) _ at e
  rw [← omega_hamil] at e
  unfold omega taut at e
  unfold errorP rhs
  rw [sub_dotProduct, ← dot_space, diff_symm hf, dot_V, e]
  dsimp only [rhs]
  ring

-- end internal

lemma of_orthogonal {p e : X n} (hp : p ≠ 0)
    (he : ∀ v, p ⬝ᵥ v = 0 → e ⬝ᵥ v = 0) :
    e = ((e ⬝ᵥ p) / (p ⬝ᵥ p)) • p := /-impl-/ by
  refine dotProduct_eq _ _ fun v => ?_
  have h := he (v - ((p ⬝ᵥ v)/(p ⬝ᵥ p)) • p)
    (by simp [dotProduct_sub, dotProduct_smul, dot_ne hp])
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_eq_zero] at h
  rw [h, smul_dotProduct, smul_eq_mul]
  ring

-- begin internal

private lemma error_radial (hf : CAt 2 f x) (h : Good G 0 (x 0) (Z f x))
    (hs : ∀ᶠ y in 𝓝 x, y 0 = x 0 → f y = f x → Shell G f y) :
    errorP G f x = coeff G f x • (Z f x).2 := by
  refine of_orthogonal h.snd_ne fun v hv => ?_
  obtain ⟨m, a, b⟩ := level_path (v := fun _ => X.cons 0 v)
    hf h.snd_ne contDiffAt_const 0 0 (by simp)
  have d := b.self_of_nhds.2.2
  rw [a, project_eq (by rw [dot_space]; exact hv)] at d
  apply err_dot hf h v m a d
  have c : Tendsto m (𝓝 0) (𝓝 x) := a ▸ d.continuousAt
  filter_upwards [c.eventually hs, b] with t r e
  have k : m t 0 = x 0 := by simpa using e.1
  exact ⟨k, r k e.2.1⟩

private lemma dZ {m : ℝ → X (n+1)}
    (hf : CAt 2 f (m s)) (d : HasDerivAt m (V G f (m s)) s)
    {r : ℝ} (he : errorP G f (m s) = r • (Z f (m s)).2) :
    HasDerivAt (fun t => Z f (m t))
      (rhs G 0 (m s 0) (Z f (m s)) - r • ((0, (Z f (m s)).2) : Phase n)) s := by
  have a := Moves.of_deriv d
  have b := (a.tail.pair ((a.trans (Moves.of_diff (diff_reg hf).diff1)).tail)).to_deriv
  refine b.congr_deriv ?_
  apply Prod.ext
  · simp [V, event]
  · simp only [Prod.snd_sub, Prod.smul_snd]
    rw [← he, errorP, sub_sub_cancel]

/-! ## Integration -/

/-- Characteristic modulo radial correction. -/
private structure Track (G : X (n+1) → Mat (n+1)) (y : ℝ → Phase n)
    (c : ℝ → ℝ) (t : ℝ) : Prop where
  good : Good G 0 t (y t)
  cont : ContinuousAt c t
  deriv : HasDerivAt y (rhs G 0 t (y t) - c t • ((0, (y t).2) : Phase n)) t

private lemma radial_end {y : ℝ → Phase n} {c : ℝ → ℝ}
    (hy : ∀ u ∈ uIcc s t, Track G y c u) :
    ∃ b > (0 : ℝ), flow G 0 s t (y s) = dil b (y t) := by
  obtain ⟨h, e⟩ := flows_of_radial (fun u hu => (hy u hu).good)
    (fun u hu => (hy u hu).cont.continuousWithinAt)
    (fun u hu => (hy u hu).deriv.hasDerivWithinAt)
  have p := freq_pos.mpr (hy t right_mem_uIcc).good.snd_ne
  exact ⟨_, mul_pos h.freq_pos (inv_pos.mpr p),
    (dil_dir _).symm.trans (by rw [← dflow, e, dil_mul]; rfl)⟩

variable {I : Set ℝ}

private lemma on_graph (hf : CAt 2 f x) (h : Good G 0 (x 0) (Z f x))
    (hn : ∀ᶠ p in 𝓝 x, p 0 ∈ I → f p = f x → Shell G f p) :
    ∃ y c, y (x 0) = Z f x ∧ ∀ᶠ t in 𝓝 (x 0), t ∈ I →
      Track G y c t ∧ f (event t (y t)) = f x ∧
        momentum G 0 t (y t) = diff f (event t (y t)) := by
  -- Move tangentially to f-level. There the projected velocity is
  -- the velocity itself, so Z actually follows the ray equation
  -- up to a continuous radial correction.
  obtain ⟨m, a, j⟩ := level_path hf h.snd_ne (coeff_cont hf h).1
    (x 0) 1 (by simp [V, event])
  have cZ : ContinuousAt (fun y => (y 0, Z f y)) x :=
    (continuous_apply _).continuousAt.prodMk (Z_reg hf).continuousAt
  have c : Tendsto m (𝓝 (x 0)) (𝓝 x) := by
    simpa [a] using j.self_of_nhds.2.2.continuousAt.tendsto
  let y t := Z f (m t)
  let k t := coeff G f (m t)
  refine ⟨y, k, by unfold y; rw [a], ?_⟩
  filter_upwards [j, c.eventually hn.eventually_nhds,
    c.eventually (hf.ev (by decide)), (cZ.tendsto.comp c).eventually h.eventually]
    with t jt n smooth g ht
  change Good G 0 (m t 0) (y t) at g
  obtain ⟨e, r, v⟩ := jt
  have tm : m t 0 = t := by rw [e, one_mul, add_sub_cancel]
  have sh := n.self_of_nhds (tm.symm ▸ ht) r
  rw [project_eq (shell_orth g sh)] at v
  have err := error_radial smooth g (n.mono fun _ b θ l =>
    b (by rwa [θ, tm]) (l.trans r))
  constructor
  · have dg : HasDerivAt y
        (rhs G 0 (m t 0) (y t) - k t • ((0, (y t).2) : Phase _)) t :=
      dZ smooth v err
    have ck : ContinuousAt k t := (coeff_cont smooth g).2.comp v.continuousAt
    rw [tm] at g dg
    exact ⟨g, ck, dg⟩
  · have he : event t (y t) = m t := by
      have a : event (m t 0) (y t) = m t := Z_event
      rwa [tm] at a
    unfold Shell at sh
    rw [tm] at sh
    rw [he]
    exact ⟨r, sh⟩

private lemma mom_ne (h : Good G 0 s z) : momentum G 0 s z ≠ 0 := by
  intro k
  apply h.snd_ne
  simpa [momentum, cov] using congrArg X.tail k

private lemma normal_track
    (hf : CAt 2 f (event s z)) (h : Good G 0 s z)
    (hn : ∀ᶠ y in 𝓝 (event s z), y 0 ∈ I → f y = f (event s z) →
      (G y).inv.bil (diff f y) (diff f y) = 0)
    {a : ℝ} (hm : momentum G 0 s z = a • diff f (event s z)) :
    ∃ y k, y s = z ∧ ∀ᶠ t in 𝓝 s, t ∈ I →
      Track G y k t ∧ f (event t (y t)) = f (event s z) ∧
        momentum G 0 t (y t) = a • diff f (event t (y t)) := by
  -- Rescale to graph momentum.
  let x := event s z
  let g := a • f
  have ha : a ≠ 0 := fun e => mom_ne h (by rw [hm, e, zero_smul])
  have d : CAt 2 g x := contDiffAt_const.smul hf
  have dg (y) : diff g y = a • diff f y := by
    unfold diff g pd
    rw [fderiv_const_smul_field]
    rfl
  have ge {y y'} : g y = g y' → f y = f y' := mul_left_cancel₀ ha
  rw [← dg] at hm
  have e0 : x 0 = s := X.cons_zero ..
  have ez : Z g x = z := Prod.ext (X.tail_cons s z.1)
    (show X.tail (diff g (event s z)) = z.2 by rw [← hm, momentum, cov, X.tail_cons])
  -- Choose the branch: df (rescaled) raises to future lightlike near x on the surface.
  have m : TemporalAt 2 G x := h.metric
  have c : Continuous (fun y : X (n+1) => y 0) := continuous_apply (0 : Fin (n+1))
  have b : CAt 1 (fun y => (G y).inv.mv (diff g y)) x :=
    ((m.smooth.lower (by decide)).matInv m.metricAt.isMetric.det).mv (diff_reg d)
  have p : 0 < (G x).inv.mv (diff g x) 0 := by
    unfold x
    rw [← hm]
    exact h.velocity_pos
  have ep : ∀ᶠ y in 𝓝 x, 0 < (G y).inv.mv (diff g y) 0 :=
    (c.continuousAt.tendsto.comp b.continuousAt).eventually (lt_mem_nhds p)
  have k := on_graph (G := G) (I := I) d (by rwa [e0, ez]) (by
    filter_upwards [hn, m.eventually_temporal, ep] with y n temporal pos t v
    have r := n t (ge v)
    unfold Shell momentum
    rw [Z_event]
    apply cov_tail temporal _ pos.le
    rw [dg, bil_smul_left, bil_smul_right, r]
    simp)
  rw [e0, ez] at k
  obtain ⟨y, k, hz, ev⟩ := k
  refine ⟨y, k, hz, ev.mono fun t h ht => ?_⟩
  obtain ⟨track, level, eq⟩ := h ht
  exact ⟨track, ge level, eq.trans (dg _)⟩

private lemma mom_dil (G : X (n+1) → Mat (n+1)) {a : ℝ} (ha : 0 < a) (t : ℝ) (z : Phase n) :
    momentum G 0 t (dil a z) = a • momentum G 0 t z := by
  exact cov_dil_null _ ha.le z.2

/-! ## Propagation by a clopen argument -/

private lemma spread {Q : ℝ → Prop} (h : Q s)
    (closed : ∀ u ∈ uIcc s t, (∃ᶠ v in 𝓝 u, Q v) → Q u)
    (step : ∀ u ∈ uIcc s t, Q u → ∀ᶠ v in 𝓝[uIcc s t] u, Q v) : Q t := by
  refine propagate ordConnected_uIcc left_mem_uIcc right_mem_uIcc h ?_
  intro u hu
  by_cases a : Q u
  · exact (step u hu a).mono fun _ => iff_of_true a
  · have k := mt (closed u hu) a
    rw [not_frequently] at k
    exact (k.mono fun _ => iff_of_false a).filter_mono nhdsWithin_le_nhds

private lemma cont_ray (h : Flows G 0 s t z) :
    ContinuousAt (fun u => event u (flow G 0 s u z)) t ∧
    ContinuousAt (fun u => momentum G 0 u (flow G 0 s u z)) t := by
  have a := tendsto_id.prodMk_nhds h.hasDerivAt.continuousAt.tendsto
  have b := h.good.reg_momentum.continuousAt.tendsto.comp a
  dsimp only [comp_def, uncurry, id_eq] at b
  exact ⟨tendsto_event tendsto_id h.hasDerivAt.continuousAt, b⟩

private lemma ray_closed {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {M D : ℝ → Y} (cm : ContinuousAt M t) (cd : ContinuousAt D t)
    (hm : M t ≠ 0) (hd : D t ≠ 0)
    (hf : ∃ᶠ v in 𝓝 t, ∃ b > (0 : ℝ), M v = b • D v) :
    ∃ b > (0 : ℝ), M t = b • D t := by
  have e : ‖D t‖ • M t = ‖M t‖ • D t := tendsto_nhds_unique_of_frequently_eq
    (cd.norm.smul cm).tendsto (cm.norm.smul cd).tendsto (hf.mono (by
      rintro v ⟨b, p, e⟩
      change ‖D v‖ • M v = ‖M v‖ • D v
      rw [e, norm_smul_of_nonneg p.le, smul_smul, mul_comm]))
  refine ⟨‖D t‖⁻¹ * ‖M t‖, by positivity, ?_⟩
  rw [mul_smul, ← e, inv_smul_smul₀ (norm_ne_zero_iff.mpr hd)]

-- end internal

/-- Rays normal to a characteristic hypersurface stay normal.
The characteristic condition need only hold in a tube, possibly restricted
to the relevant closed time interval. -/
lemma Flows.normal (h : Flows G 0 s t z)
    (hc : ∀ u ∈ uIcc s t, ContinuousAt f (event u (flow G 0 s u z)))
    (hn : ∀ u ∈ uIcc s t,
      let x := event u (flow G 0 s u z)
      f x = 0 → CAt 2 f x ∧ diff f x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, y 0 ∈ uIcc s t → f y = 0 → (G y).inv.bil (diff f y) (diff f y) = 0)
    (hs : f (event s z) = 0)
    {a : ℝ} (ha : 0 < a) (hm : momentum G 0 s z = a • diff f (event s z)) :
    f (event t (flow G 0 s t z)) = 0 ∧
      ∃ b : ℝ, 0 < b ∧
        momentum G 0 t (flow G 0 s t z) = b • diff f (event t (flow G 0 s t z)) := /-impl-/ by
  let X u := event u (flow G 0 s u z)
  let M u := momentum G 0 u (flow G 0 s u z)
  apply spread (s := s)
    (Q := fun u => f (X u) = 0 ∧ ∃ b > (0 : ℝ), M u = b • diff f (X u))
  · unfold X M
    rw [flow_self]
    exact ⟨hs, a, ha, hm⟩
  · intro u hu k
    obtain ⟨cx, cm⟩ := cont_ray (h.mono hu)
    have e := tendsto_nhds_unique_of_frequently_eq ((hc u hu).tendsto.comp cx)
      tendsto_const_nhds (k.mono fun _ hu => hu.1)
    obtain ⟨hf, hd, _⟩ := hn u hu e
    exact ⟨e, ray_closed cm ((diff_reg hf).continuousAt.tendsto.comp cx)
      (mom_ne (h.mono hu).good) hd (k.mono fun _ p => p.2)⟩
  · rintro u hu ⟨e, b, p, m⟩
    obtain ⟨hf, _, n⟩ := hn u hu e
    obtain ⟨y, k, init, ev⟩ := normal_track hf (h.mono hu).good
      (n.mono fun _ r i h => r i (h.trans e)) m
    rw [eventually_nhdsWithin_iff]
    filter_upwards [(tendsto_const_nhds.uIcc tendsto_id).eventually ev.smallSets] with v traj hv
    obtain ⟨c, hc, eq⟩ := radial_end (s := u) (t := v) fun w hw =>
      (traj w hw (ordConnected_uIcc.uIcc_subset hu hv hw)).1
    rw [init, (h.mono hu).flow_change (h.mono hv)] at eq
    obtain ⟨_, same, mom⟩ := traj v right_mem_uIcc hv
    unfold X M
    rw [eq]
    exact ⟨same.trans e, c*b, mul_pos hc p, by rw [mom_dil G hc, mom, smul_smul]; rfl⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray
