module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.NS.NS
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.NS.StationNS
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.NS.Weight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEShift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODESphereSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCOn

/-!
# Periodic spherical dynamics

We study `step B s t`, the spherical flow after radial projection.
This makes the C¹ estimates and the cocycle for its derivative as
simple as possible.

* Periodicity, cocycle and Jacobian preliminaries.
* C¹ convergence to a hyperbolic pole on its basin.
* NS model inequalities used to prove persistence for the ancient graph.
* Quantified attraction toward the source, uniform in phase.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.NS

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open Set Filter Topology SphereField

variable {d : ℕ}

def step (B : ℝ × V d → V d) (s t : ℝ) (x : V d) : V d :=
  (odeC B).flow s (dir x) t

/-- Times of signed iterates of a return map. -/
structure Steps (P : ℝ) (T : ℕ → ℝ) : Prop where
  add (n m : ℕ) : T (n + m) = T n + T m
  multiple (n : ℕ) : ∃ k : ℤ, T n = k * P

lemma Steps.forward (P : ℝ) : Steps P (fun n => n * P) where
  add n m := by rw [Nat.cast_add, add_mul]
  multiple n := ⟨n, by rw [Int.cast_natCast]⟩

lemma Steps.backward (P : ℝ) : Steps P (fun n => -(n * P)) where
  add n m := by rw [Nat.cast_add, add_mul, neg_add]
  multiple n := ⟨-(n : ℤ), by rw [Int.cast_neg, Int.cast_natCast, neg_mul]⟩

variable {B : ℝ × V d → V d} {P : ℝ} {T : ℕ → ℝ} {x a : V d}

lemma Steps.period {Y : Type*} {f : ℝ → Y} (h : Steps P T) (hf : Function.Periodic f P)
    (n : ℕ) : Function.Periodic f (T n) := by
  obtain ⟨k, he⟩ := h.multiple n
  rw [he]
  exact hf.int_mul k

lemma step_eq_flow (s t : ℝ) (hx : rad x = 1) : step B s t x = (odeC B).flow s x t := by
  rw [step, dir_eq hx]

lemma ne_zero (hx : rad x = 1) : x ≠ 0 :=
  rad_pos_iff.mp (hx.symm ▸ zero_lt_one)

namespace Periodic

variable (h : Periodic B P)
include h

lemma flow_period (s : ℝ) (x : V d) (t : ℝ) :
    (odeC B).flow (s + P) x (t + P) = (odeC B).flow s x t :=
  odeC_flow_periodic h.period s x t

lemma flow_shift (hT : Steps P T) (n : ℕ) (s : ℝ) (x : V d) (t : ℝ) :
    (odeC B).flow (s + T n) x (t + T n) = (odeC B).flow s x t := by
  apply odeC_flow_periodic
  intro t x
  have hp : Function.Periodic (fun u => B (u, x)) P := fun _ => h.period _ x
  exact hT.period hp n t

lemma step_shift (hT : Steps P T) (n : ℕ) (s t : ℝ) :
    step B (s + T n) (t + T n) = step B s t :=
  funext fun _ => h.flow_shift hT _ _ _ _

lemma jac_shift (hT : Steps P T) (n : ℕ) (s t : ℝ) :
    jacStep B (s + T n) (t + T n) = jacStep B s t :=
  congrArg (fderiv ℝ) (h.step_shift hT n s t)

lemma φ_periodic (ha : rad a = 1) (fixed : φ B (P, a) = a) :
    Function.Periodic (fun t => φ B (t, a)) P := by
  intro t
  change φ B (t + P, a) = φ B (t, a)
  rw [← h.field.flow_φ (s := P) trivial trivial ha, fixed]
  have e := h.flow_period 0 a t
  rw [zero_add] at e
  exact e

lemma fixed (hT : Steps P T) (n : ℕ) (ha : rad a = 1) (hf : φ B (P, a) = a) :
    φ B (T n, a) = a := by
  simpa only [zero_add, φ_zero] using hT.period (h.φ_periodic ha hf) n 0

lemma rad_step (s t : ℝ) (hx : x ≠ 0) : rad (step B s t x) = 1 :=
  h.field.rad_flow trivial trivial (rad_dir hx)

lemma step_comp (s t u : ℝ) (hx : x ≠ 0) :
    step B t u (step B s t x) = step B s u x := by
  rw [step_eq_flow _ _ (h.rad_step _ _ hx)]
  exact h.field.flow_flow trivial trivial trivial (rad_dir hx)

lemma cd_step (s t : ℝ) (hx : x ≠ 0) : ContDiffAt ℝ 1 (step B s t) x :=
  (h.field.cd_flow (s := s) (t := t) trivial trivial (rad_dir hx)).comp
    (f := fun x => (s, dir x, t)) x
    (contDiffAt_const.prodMk ((contDiffAt_dir hx).prodMk contDiffAt_const))

lemma derivative (s t : ℝ) (hx : x ≠ 0) :
    HasFDerivAt (step B s t) (jacStep B s t x) x :=
  ((h.cd_step s t hx).differentiableAt one_ne_zero).hasFDerivAt

lemma jac_comp (s t u : ℝ) (hx : x ≠ 0) :
    jacStep B s u x = (jacStep B t u (step B s t x)).comp (jacStep B s t x) := by
  have hh := (h.derivative t u (ne_zero (h.rad_step s t hx))).comp x (h.derivative s t hx)
  refine (h.derivative s u hx).unique (hh.congr_of_eventuallyEq ?_)
  exact (eventually_ne_nhds hx).mono fun _ hy => (h.step_comp s t u hy).symm

lemma step_add (hT : Steps P T) (n m : ℕ) (hx : x ≠ 0) :
    step B 0 (T (n + m)) x = step B 0 (T m) (step B 0 (T n) x) := by
  have e := h.step_shift hT n 0 (T m)
  rw [zero_add, add_comm, ← hT.add] at e
  rw [← e, h.step_comp _ _ _ hx]

lemma jac_add (hT : Steps P T) (n m : ℕ) (hx : x ≠ 0) :
    jacStep B 0 (T (n + m)) x = (jacStep B 0 (T m) (step B 0 (T n) x)).comp
      (jacStep B 0 (T n) x) := by
  have e := h.jac_shift hT n 0 (T m)
  rw [zero_add, add_comm, ← hT.add] at e
  rw [← e, ← h.jac_comp _ _ _ hx]

lemma weight (hT : Steps P T) {K : Set (V d)} (hK : IsCompact K)
    (sub : {x | rad x = 1} ⊆ K) (hne : ∀ x ∈ K, x ≠ 0) :
    Weight K (fun n => step B 0 (T n)) (fun n x => ‖jacStep B 0 (T n) x‖) where
  compact := hK
  maps n _ hx := sub (h.rad_step _ _ (hne _ hx))
  cont n x hx :=
    ((h.cd_step _ _ (hne _ hx)).continuousAt_fderiv one_ne_zero).norm.continuousWithinAt
  nonneg _ _ _ := norm_nonneg _
  submultiplicative n m x hx := by
    rw [h.jac_add hT n m (hne _ hx), mul_comm]
    exact ContinuousLinearMap.opNorm_comp_le ..

end Periodic

/-! ## Return map convergence -/

private def shell (d : ℕ) := {x : V d | rad x ≤ 2} ∩ {x | 1 / 2 ≤ rad x}

private lemma compact_shell : IsCompact (shell d) :=
  (isCompact_rad_le _).inter_right (isClosed_le continuous_const continuous_rad)

private lemma shell_in (hx : rad x = 1) : shell d ∈ 𝓝 x := by
  refine inter_mem ?_ ?_
  · exact continuous_rad.continuousAt (ge_mem_nhds (hx.trans_lt one_lt_two))
  · exact continuous_rad.continuousAt (le_mem_nhds (one_half_lt_one.trans_eq hx.symm))

private lemma shell_ne (x : V d) (hx : x ∈ shell d) : x ≠ 0 :=
  rad_pos_iff.mp ((half_pos zero_lt_one).trans_le hx.2)

private lemma tends_const {f : ℕ → V d → V d}
    (hc : ∀ᶠ z : ℕ × V d in atTop ×ˢ 𝓝 x, ContDiffAt ℝ 1 (f z.1) z.2)
    (ht : Tendsto (Function.uncurry f) (atTop ×ˢ 𝓝 x) (𝓝 a))
    (hd : Tendsto (fun z => ‖fderiv ℝ (f z.1) z.2‖) (atTop ×ˢ 𝓝 x) (𝓝 0)) :
    TendsCAt 1 atTop f (fun _ => a) x := by
  refine TendsCAt.succ (N := 0) ht
    (hc.mono fun _ h => h.differentiableAt one_ne_zero)
    (.of_forall fun _ => differentiableAt_const _) ?_
  rw [fderiv_fun_const]
  exact .zero (tendsto_zero_iff_norm_tendsto_zero.mpr hd)
    (hc.mono fun _ h => h.continuousAt_fderiv one_ne_zero)
    (.of_forall fun _ => continuousAt_const)

private lemma no_growth {f : V d → V d} {L : V d →L[ℝ] V d}
    (hd : HasFDerivAt f L a) (hL : ‖L‖ < 1 / 2) (hf : f a = a) :
    ∀ᶠ y in 𝓝 a, dist (f y) a ≤ dist y a := by
  filter_upwards [hd.isLittleO.def (show (0 : ℝ) < 1 / 2 by norm_num)] with y hy
  rw [hf] at hy
  rw [dist_eq_norm, dist_eq_norm]
  have hl := L.le_of_opNorm_le hL.le (y - a)
  linarith only [norm_le_norm_sub_add (f y - a) (L (y - a)), hy, hl]

namespace Periodic

variable (h : Periodic B P)
include h

/-- C¹ convergence of iterates at each point in the basin of attraction. -/
lemma basin (hT : Steps P T)
    (ha : rad a = 1) (hf : φ B (P, a) = a)
    (hd : Tendsto (fun n => ‖jacStep B 0 (T n) a‖) atTop (𝓝 0))
    (hx : rad x = 1) (ht : Tendsto (fun n => φ B (T n, x)) atTop (𝓝 a)) :
    TendsCAt 1 atTop (fun n => step B 0 (T n)) (fun _ => a) x := by
  let f (n) := step B 0 (T n)
  obtain ⟨k, hk, hk'⟩ := ((eventually_gt_atTop 0).and
    (hd.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))).exists
  have ne : ∀ᶠ z : ℕ × V d in atTop ×ˢ 𝓝 x, z.2 ≠ 0 :=
    tendsto_snd.eventually (eventually_ne_nhds (ne_zero hx))
  have h₀ : Tendsto (Function.uncurry f) (atTop ×ˢ 𝓝 x) (𝓝 a) := by
    have fix : f k a = a := (step_eq_flow _ _ ha).trans (h.fixed hT _ ha hf)
    obtain ⟨r, hr, hg⟩ := Metric.eventually_nhds_iff.mp
      (no_growth (h.derivative _ _ (ne_zero ha)) hk' fix)
    rw [Metric.tendsto_nhds]
    intro ε hε
    suffices ∀ᶠ z in atTop ×ˢ 𝓝 x, dist (f z.1 z.2) a < min ε r from
      this.mono fun _ hz => hz.trans_le (min_le_left ..)
    refine stable (p := fun n y => dist (f n y) a < min ε r) hk ?_ ?_
    · filter_upwards [Metric.tendsto_nhds.mp ht _ (lt_min hε hr)] with n hn
      have hh : dist (f n x) a < min ε r := by
        rw [show f n x = φ B (T n, x) from step_eq_flow _ _ hx]
        exact hn
      exact (h.cd_step 0 (T n) (ne_zero hx)).continuousAt (Metric.isOpen_ball.mem_nhds hh)
    · filter_upwards [ne] with z hz hz'
      rw [show f (z.1 + k) z.2 = f k (f z.1 z.2) from h.step_add hT _ _ hz]
      exact (hg (hz'.trans_le (min_le_right ..))).trans_lt hz'
  refine tends_const (ne.mono fun _ hz => h.cd_step _ _ hz) h₀ ?_
  have w := h.weight hT compact_shell (fun _ hy => mem_of_mem_nhds (shell_in hy)) shell_ne
  exact w.tendsto (shell_in hx) (mem_of_mem_nhds (shell_in ha)) h₀ ⟨k, hk, hk'⟩

end Periodic

end

open Set Filter Topology SphereField

variable {d : ℕ} {B : ℝ × V d → V d} {P : ℝ} {src sink x : V d} {R : ℕ} {χ : ℝ}

namespace Dynamics
open Extensions

variable (h : Dynamics B P src sink R χ)
include h

lemma toward_source (hx : rad x = 1) (hne : x ≠ sink) :
    TendsCAt 1 atTop (fun n : ℕ => step B 0 (-(n * P))) (fun _ => src) x :=
  h.basin (Steps.backward _) h.rad_src h.src_fixed h.src_jac hx (h.src_basin hx hne)

lemma toward_sink (hx : rad x = 1) (hne : x ≠ src) :
    TendsCAt 1 atTop (fun n : ℕ => step B 0 (n * P)) (fun _ => sink) x :=
  h.basin (Steps.forward _) h.rad_sink h.sink_fixed h.sink_jac hx (h.sink_basin hx hne)

lemma src_periodic : Function.Periodic (fun t => φ B (t, src)) P :=
  h.φ_periodic h.rad_src h.src_fixed

lemma sink_periodic : Function.Periodic (fun t => φ B (t, sink)) P :=
  h.φ_periodic h.rad_sink h.sink_fixed

lemma φ_src (n : ℕ) : φ B (n * P, src) = src :=
  h.fixed (Steps.forward _) n h.rad_src h.src_fixed

lemma φ_sink (n : ℕ) : φ B (n * P, sink) = sink :=
  h.fixed (Steps.forward _) n h.rad_sink h.sink_fixed

lemma backward_sink (n : ℕ) : φ B (-(n * P), sink) = sink :=
  h.fixed (Steps.backward _) n h.rad_sink h.sink_fixed

/-! ## Attraction from varying phases -/

lemma phase_tends (t : ℝ) (hx : rad x = 1) (hne : x ≠ φ B (t, sink)) :
    TendsCAt 1 atTop (fun (n : ℕ) p => step B p.1 (p.1 - n * P) p.2)
      (fun p => φ B (p.1, src)) (t, x) := by
  let l (p : ℝ × V d) := step B p.1 0 p.2
  have hc : ContDiffAt ℝ 1 l (t, x) :=
    (h.field.cd_flow (s := t) (t := 0) trivial trivial (rad_dir (ne_zero hx))).comp
      (f := fun p => (p.1, dir p.2, (0 : ℝ))) (t, x)
      (contDiffAt_fst.prodMk
        (((contDiffAt_dir (ne_zero hx)).comp (t, x) contDiffAt_snd).prodMk contDiffAt_const))
  have ne : l (t, x) ≠ sink := by
    intro e
    rw [← e, show l (t, x) = label B (t, x) from step_eq_flow _ _ hx,
      h.field.φ_label trivial hx] at hne
    exact hne rfl
  have base := hc.tendsCAt.andThen
    (h.toward_source (x := l (t, x)) (h.rad_step _ _ (ne_zero hx)) ne)
  have high := (contDiffAt_fst.tendsCAt.prodMk base).andThen
    (h.field.cd_φ trivial h.rad_src).tendsCAt
  refine high.congr ?_ .rfl
  have ev : ∀ᶠ z : ℕ × ℝ × V d in atTop ×ˢ 𝓝 (t, x), z.2.2 ≠ 0 :=
    tendsto_snd.snd_nhds.eventually (eventually_ne_nhds (ne_zero hx))
  filter_upwards [ev] with ⟨n, s, y⟩ hy
  change (odeC B).flow 0 (step B 0 (-(n * P)) (step B s 0 y)) s =
    step B s (s - n * P) y
  rw [h.step_comp _ _ _ hy, ← h.flow_shift (Steps.backward _) n, zero_add,
    ← step_eq_flow _ _ (h.rad_step _ _ hy), h.step_comp _ _ _ hy, sub_eq_add_neg]

/-- Long backward blocks contract distances to the pin outside
any prescribed sink neighborhood; phase-uniform. -/
lemma phase_contract {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (t : ℝ) {x}, rad x = 1 → δ ≤ dist x (φ B (t, sink)) →
      dist ((odeC B).flow t x (t - n * P)) (φ B (t - n * P, src)) ≤
        ε * dist x (φ B (t, src)) := by
  -- Include source itself to use a two-point estimate.
  let K := (Icc 0 P ×ˢ {x | rad x = 1}) ∩
    ({p | p.2 = φ B (p.1, src)} ∪ {p | δ ≤ dist p.2 (φ B (p.1, sink))})
  have cont (a : V d) (ha : rad a = 1) :
      Continuous (fun p : ℝ × V d => φ B (p.1, a)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (h.field.cd_φ (t := p.1) trivial ha).continuousAt.comp
        (x := p) (f := fun p : ℝ × V d => (p.1, a))
        (continuousAt_fst.prodMk continuousAt_const)
  have hK : IsCompact K :=
    (isCompact_Icc.prod (isCompact_rad_eq _)).inter_right
      ((isClosed_eq continuous_snd (cont _ h.rad_src)).union
        (isClosed_le continuous_const (continuous_snd.dist (cont _ h.rad_sink))))
  have ht : TendsCOn 1 atTop (fun (n : ℕ) p => step B p.1 (p.1 - n * P) p.2)
      (fun p => φ B (p.1, src)) K := by
    rintro ⟨t, x⟩ hx
    apply h.phase_tends t hx.1.2
    rcases hx.2 with hx | hx
    · change x = φ B (t, src) at hx
      rw [hx]
      exact fun e => h.ne ((h.field.bijOn_flow trivial trivial).injOn h.rad_src h.rad_sink e)
    · exact dist_pos.mp (hδ.trans_le hx)
  filter_upwards [ht.eventually_dist_le hK le_rfl hε] with n hn t x hx
  let F (t : ℝ) := δ ≤ dist x (φ B (t, sink)) →
    dist ((odeC B).flow t x (t - n * P)) (φ B (t - n * P, src)) ≤
      ε * dist x (φ B (t, src))
  have hp : Function.Periodic F P := by
    intro t
    have sp (t) : φ B (t + P, src) = φ B (t, src) := h.src_periodic t
    have sn (t) : φ B (t + P, sink) = φ B (t, sink) := h.sink_periodic t
    unfold F
    rw [sn, sp, add_sub_right_comm, h.flow_period, sp]
  obtain ⟨s, hs, e⟩ := hp.exists_mem_Ico h.pos t 0
  rw [zero_add] at hs
  change F t
  rw [e]
  intro hd
  have hs' : s ∈ Icc 0 P := Ico_subset_Icc_self hs
  have hr := h.field.rad_φ (t := s) trivial h.rad_src
  have hh := hn (s, x) ⟨⟨hs', hx⟩, Or.inr hd⟩
    (s, φ B (s, src)) ⟨⟨hs', hr⟩, Or.inl rfl⟩
  dsimp only at hh
  rwa [step_eq_flow _ _ hx, step_eq_flow _ _ hr, h.field.flow_φ trivial trivial h.rad_src,
    dist_self, zero_add, dist_prod_same_left] at hh

/-! ## Seam estimates -/

/-- North-south block estimates for every sufficiently long multiple
of the period, after fixing a source neighborhood. -/
lemma model {r : ℝ} (hr : 0 < r) (hsmall : 2 * r < dist sink src) :
    ∀ᶠ n : ℕ in atTop, Model {x | rad x = 1} src sink r (fun x => φ B (n * P, x)) := by
  let K := {x | rad x = 1} ∩ {x | r ≤ dist x src}
  have hK : IsCompact K :=
    (isCompact_rad_eq _).inter_right
      (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have ht : TendsCOn 1 atTop (fun n : ℕ => step B 0 (n * P)) (fun _ => sink) K :=
    fun _ hx => h.toward_sink hx.1 (dist_pos.mp (hr.trans_le hx.2))
  have he : 0 < (1 : ℝ) / 4 := by norm_num
  filter_upwards [ht.eventually_dist_le hK le_rfl he,
    h.phase_contract (sub_pos.mpr hsmall) he] with n hs hc
  refine ⟨h.rad_src, h.rad_sink, hr, by linarith only [hr, hsmall],
    h.φ_src n, h.φ_sink n, ?_, ?_⟩
  · intro x y hx hy hx' hy'
    have hi := hs x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
    rw [step_eq_flow _ _ hx, step_eq_flow _ _ hy, dist_self, zero_add,
      one_div_mul_eq_div] at hi
    exact hi
  · intro x hx hx'
    have hd : dist sink src - 2 * r ≤ dist (φ B (n * P, x)) (φ B (n * P, sink)) := by
      rw [h.φ_sink, dist_comm _ sink]
      linarith only [dist_triangle sink (φ B (n * P, x)) src, hx']
    have hi := hc (n * P) (h.field.rad_φ trivial hx) hd
    have back : (odeC B).flow (n * P) (φ B (n * P, x)) 0 = x :=
      h.field.flow_back trivial trivial hx
    rwa [sub_self, back, φ_zero, h.φ_src, one_div_mul_eq_div] at hi

lemma sink_dist (hx : rad x = 1) (hne : x ≠ src) :
    Tendsto (fun t => dist (φ B (t, x)) (φ B (t, sink))) atTop (𝓝 0) := by
  have uc : UniformContinuousOn (φ B) (Icc 0 P ×ˢ {x | rad x = 1}) :=
    (isCompact_Icc.prod (isCompact_rad_eq _)).uniformContinuousOn_of_continuous
      (fun _ hp => (h.field.cd_φ trivial hp.2).continuousAt.continuousWithinAt)
  let n (t : ℝ) := ⌊t / P⌋₊
  have hn : Tendsto n atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const h.pos)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp uc ε hε
  filter_upwards [eventually_ge_atTop 0,
    hn.eventually (Metric.tendsto_nhds.mp (h.sink_basin hx hne) δ hδ)] with t ht hh
  let s := t - n t * P
  have hs : s ∈ Icc 0 P := by
    refine ⟨sub_nonneg.mpr ((le_div_iff₀ h.pos).mp (Nat.floor_le (div_nonneg ht h.pos.le))),
      sub_le_iff_le_add'.mpr ?_⟩
    simpa only [add_mul, one_mul] using
      ((div_lt_iff₀ h.pos).mp (Nat.lt_floor_add_one (t / P))).le
  have step (y : V d) (hy : rad y = 1) :
      φ B (s, φ B (n t * P, y)) = φ B (t, y) := by
    change (odeC B).flow _ _ _ = _
    rw [← h.flow_shift (Steps.forward P) (n t), zero_add, sub_add_cancel,
      h.field.flow_φ trivial trivial hy]
  rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg,
    ← step x hx, ← step sink h.rad_sink, h.φ_sink]
  refine huc (s, φ B (n t * P, x)) ⟨hs, h.field.rad_φ trivial hx⟩ (s, sink) ⟨hs, h.rad_sink⟩ ?_
  rw [dist_prod_same_left]
  exact hh

end Dynamics

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.NS
