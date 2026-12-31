module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Cabin.Graph
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Ingredient
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Dilate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.GasCoeff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Consequences of the thermal estimates

Proof of the soundness, bounds, Lipschitz, growth, locality and tame
statements of `StabilityAPI`. These statements concern the qualitative
C-regularity of the normalized brightness transport problem, its
stability with quantitative bounds, and directional differentiation
(cf. V.C1.4–1.5).

In the last part, we also prove the auxiliary ingredient for Sobolev
gain (`IngredientAPI`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Cabin

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll

open Ultra Cyl Damping Set Filter
open scoped ContDiff Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {i j k ℓ : ℕ} {a : Band} {g : Hy Tensor} {d d' e : Hy Seed} {r s : Hy ℝ}

section Deriv

/-! ## Directional derivatives -/

theorem deriv_quad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} (c : ℝ)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), ‖f t - f 0 - t • v‖ ≤ c * t^2) :
    HasDerivAt f v 0 := by
  refine .of_isLittleO (Asymptotics.isLittleO_iff.mpr fun ε hε => ?_)
  have hc : ContinuousAt (fun t : ℝ => c * |t|) 0 := by fun_prop
  filter_upwards [h, hc.eventually (gt_mem_nhds (a := ε) (by simpa))] with t ht he
  rw [sub_zero, Real.norm_eq_abs]
  rw [← sq_abs t, sq, ← mul_assoc] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right he.le (abs_nonneg _))

/-- A curve in the output gauge with a quadratic remainder. -/
structure Path (f : ℝ → Ans) (v : Ans) : Prop where
  base : (outG 1).mem (f 0)
  speed : (outG 1).mem v
  quad : ∃ c : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), outG 1 (f t - f 0 - t • v) (c * t^2)

namespace Path

variable {f : ℝ → Ans} {v : Ans}

theorem fst (h : Path f v) (x p) :
    HasDerivAt (fun t => (f t).1 x p) (v.1 x p) 0 :=
  let ⟨c, hc⟩ := h.quad
  deriv_quad c <| hc.mono fun _ ht => PhaseBall.abs_le ht.1

theorem snd (h : Path f v) (x) :
    HasDerivAt (fun t => (f t).2 x) (v.2 x) 0 :=
  let ⟨c, hc⟩ := h.quad
  deriv_quad c <| hc.mono fun _ ht => CdBall.eval ht.2 x

private theorem diff_of_mem {u : Ans} (h : (outG 1).mem u) {x : V 4} (hx : x ≠ 0) :
    DifferentiableAt ℝ u.2 x :=
  let ⟨_, hu⟩ := h
  (hu.2.1.contDiffAt hx).differentiableAt (by simp)

theorem fderiv_snd (h : Path f v) {x : V 4} (hx : x ≠ 0) :
    HasDerivAt (fun t => fderiv ℝ (f t).2 x) (fderiv ℝ v.2 x) 0 := by
  obtain ⟨c, hc⟩ := h.quad
  apply deriv_quad (max 1 (rad x)⁻¹ ^ 1 * c)
  filter_upwards [hc] with t ht
  have hm : (outG 1).mem (f t) := by
    simpa only [sub_add_cancel] using outG_valid.add_mem
      (outG_valid.add_mem ⟨_, ht⟩ (outG_valid.smul_mem t h.speed)) h.base
  have hf := diff_of_mem hm hx
  have hg := diff_of_mem h.base hx
  have hv := diff_of_mem h.speed hx
  rw [← fderiv_sub hf hg, ← fderiv_const_smul hv,
    ← fderiv_sub (hf.sub hg) (hv.const_smul t), mul_assoc]
  exact (fderiv_le_jnorm le_rfl).trans ((jnorm_le_cnorm ht.2.1 hx).trans
    (mul_le_mul_of_nonneg_left (ht.2.3 hx) (by positivity)))

end Path

/-- Stable input control in the soft regime. -/
structure Mild (a : Band) (j ℓ : ℕ) (d : Hy Seed) : Prop where
  soft : a.Soft
  kind : ℓ = 1 ∨ ℓ = 2
  order : 8 ≤ j
  modeled : Modeled (Gentle j) d.1
  size : d ≲g[srcG ℓ j] a.B

theorem Mild.thermal (h : Mild a j ℓ d) (hi : i+1 ≤ j) :
    Thermal a i ℓ d :=
  thermal_of_soft h.kind h.modeled h.soft h.size h.order hi

theorem Mild.near (h : Mild a j ℓ d) (hd : d' - d ≺₀g[srcG ℓ j] 1) :
    Mild a j ℓ d' where
  soft := h.soft
  kind := h.kind
  order := h.order
  modeled := modeled_of_close h.modeled
    (src_fst (lower_src hd (le_trans (by decide) h.order)))
  size := (srcG_valid.evValid.add
    (hd.bound.trans (.of_le (.of_forall zero_le_one) a.ge_one)) h.size).congr
      (.of_forall (sub_add_cancel ..))

theorem Cost.Product.square : Product a (flat r) (flat r) (flat (r ^ 2)) :=
  fun _ _ => .of_ev_eq (.of_forall (sq _).symm)

variable [GasAPI]

private theorem curve_error (h : Mild a 8 ℓ d) (he : e ≲g[a.b, srcG ℓ 8] 1)
    {t : Hy ℝ} (ht : t ≺₀[a.b] 1) :
    output ℓ (d + t • e) - output ℓ d - t • dOutput ℓ d e ≲g[a.b, outG 1] t^2 := by
  have hd : d + t • e - d ≲g[a.b, srcG ℓ 8] t := by
    simpa only [add_sub_cancel_left, mul_one] using srcG_valid.evValid.smul (.refl t) he
  have h' := h.near ((hd.trans_rel ht).little_mono (Budget.base_le _))
  have g := h.thermal (i := 1+2) (by decide)
  have q := g.error_bound h.soft (h'.thermal (by decide))
    (.of_src (lower_src hd (by decide))) .square
  refine (q.gauge h.soft).congr ?_
  filter_upwards [g.d_smul he.mem t] with n hn
  rw [add_sub_cancel_left, hn]

private theorem curve (h : Mild a 8 ℓ d) (he : e ≲g[a.b, srcG ℓ 8] 1) :
    Ev (Path (fun t : ℝ => output ℓ (d + t • e)) (dOutput ℓ d e)) := by
  obtain ⟨ε, hε, hp⟩ := a.b.exists_eps
  obtain ⟨c, _, _, hq⟩ := outG_valid.evValid.uniform (fun t => |t| ≤ ε)
    (fun t => output ℓ (d + t • e) - output ℓ d - t • dOutput ℓ d e) (fun t => t^2)
    (fun _ ht => curve_error h he (GRel.pre
      (.of_abs_le (ht.mono fun ht => ht.trans (le_abs_self _))) hε.little))
  have hb := ((h.thermal (i := 1) (by decide)).out.gauge h.soft).mem
  have hv := (((h.thermal (i := 1+1) (by decide)).d_out h.soft he.mem
    (.of_src (lower_src he (by decide)))).gauge h.soft).mem
  filter_upwards [hp, hq, hb, hv] with n hp hq hb hv
  refine ⟨by simpa, hv, c, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hp] with t ht
  simpa using hq t (mem_closedBall_zero_iff.mp ht)

theorem Safe.path (h : Safe ℓ d) (he : Loaded ℓ e) :
    Ev (Path (fun t : ℝ => output ℓ (d + t • e)) (dOutput ℓ d e)) :=
  let ⟨_, ha, hd, he'⟩ := soft_pair srcG_valid h.loaded he
  curve ⟨ha, h.kind, le_rfl, h.modeled, hd⟩ (soft_bound ha he')

end Deriv

/-! ## Qualitative results -/

theorem ev_up_to {P : Hy (ℕ → Prop)} (h : ∀ j ≤ k, Ev (P j)) :
    Ev (∀ j ≤ k, P j) := by
  refine ev_forall.mpr fun m => ev_imp.mpr fun hm => ?_
  obtain ⟨j, hj, hj'⟩ := pin_nat hm
  filter_upwards [h j hj, hj'] with n h he using he.symm ▸ h

variable [GasAPI]

namespace Safe

variable (h : Safe ℓ d)
include h

theorem reg (hm : Modeled (Gentle j) d.1)
    (hd : Ev ((srcG ℓ (j+1)).mem d)) :
    Ev ((outG j).mem (output ℓ d)) :=
  let ⟨_, ha, hd', _⟩ := soft_pair srcG_valid hd hd
  (Thermal.out ⟨h, Weather.of_soft hm ha hd'⟩).to_gauge.mem

theorem d_reg (hm : Modeled (Gentle (j+1)) d.1)
    (hd : Ev ((srcG ℓ (j+2)).mem d)) (he : Loaded ℓ e)
    (hi : Ev ((srcG ℓ (j+2)).mem e)) :
    Ev ((outG j).mem (dOutput ℓ d e)) :=
  let ⟨_, ha, hd', he'⟩ := soft_pair srcG_valid hd hi
  (Thermal.d_out ha ⟨h, Weather.of_soft hm ha hd'⟩ he
    (.of_src (lower_src (soft_bound ha he') (j+1).le_succ))).to_gauge.mem

theorem law (hm : Modeled (Gentle k) d.1) :
    Ev (OutputLaw k ℓ d) := by
  have reg : Ev (∀ j ≤ k, (srcG ℓ (j+1)).mem d → (outG j).mem (output ℓ d)) :=
    ev_up_to fun _ hj => ev_imp.mpr (h.reg (lower_modeled hm hj))
  have dr : Ev (∀ j ≤ k, j+1 ≤ k → ∀ e, (srcG ℓ (j+2)).mem d →
      (srcG ℓ 8).mem e → (srcG ℓ (j+2)).mem e → (outG j).mem (dOutput ℓ d e)) :=
    ev_up_to fun _ _ => ev_imp.mpr fun hj => ev_forall.mpr fun _ =>
      ev_imp.mpr fun hd => ev_imp.mpr fun he =>
        ev_imp.mpr (h.d_reg (lower_modeled hm (ev_const.mp hj)) hd he)
  have ad : Ev (∀ e f, (srcG ℓ 8).mem e → (srcG ℓ 8).mem f →
      dOutput ℓ d (e + f) = dOutput ℓ d e + dOutput ℓ d f) :=
    ev_forall.mpr fun _ => ev_forall.mpr fun _ =>
      ev_imp.mpr fun he => ev_imp.mpr (h.d_add he)
  have sm : Ev (∀ e, (srcG ℓ 8).mem e → ∀ c : ℝ, dOutput ℓ d (c • e) = c • dOutput ℓ d e) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun he => ev_forall.mpr (h.d_smul he)
  have va : Ev (∀ e, (srcG ℓ 8).mem e → Variation ℓ d e) :=
    ev_forall.mpr fun _ => ev_imp.mpr h.variation
  have pa : Ev (∀ e, (srcG ℓ 8).mem e →
      Path (fun t => output ℓ (d + t • e)) (dOutput ℓ d e)) :=
    ev_forall.mpr fun _ => ev_imp.mpr h.path
  obtain ⟨_, hb⟩ := barrier hm
  filter_upwards [hb, h.sol, reg, dr, ad, sm, va, pa] with i hb hs reg dr ad sm va pa
  have hex : ∃! U, Sol d.1 (input ℓ d.2) U :=
    ⟨_, hs, fun _ hu => hb.unique hu hs⟩
  exact {
    reg := reg
    dilate_output := fun _ ha => dilate_output ha hex
    linearization := fun _ he => (va _ he).linearization
    d_reg := fun _ he _ hj hd => dr _ (by omega) hj _ hd he
    add := ad
    smul := sm
    dilate_dOutput := fun _ ha _ he =>
      let hd := (va _ he).linearization
      dilate_dOutput ha hex ⟨_, hd, fun _ hv => hb.unique hv hd⟩
    deriv_fst := fun _ he => (pa _ he).fst
    deriv_snd := fun _ he => (pa _ he).snd
    deriv_fderiv_snd := fun _ he _ => (pa _ he).fderiv_snd }

end Safe

theorem results (hk : 8 ≤ k) (hm : Modeled (Gentle k) g)
    (hg : Ev ((cdGauge 8).mem g)) :
    Ev (Results k g) := by
  have law (ℓ : ℕ) (hℓ : ℓ = 1 ∨ ℓ = 2) :
      Ev (∀ B, (phaseGauge ℓ 8).mem B → OutputLaw k ℓ (g, B)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hb => Safe.law
      ⟨hℓ, lower_modeled hm hk, filter_all _ => srcG_mem.mpr ⟨¡hg, ¡hb⟩⟩ hm
  obtain ⟨a, _, ha, _⟩ := soft_pair (cdGauge_valid _) hg hg
  have air : Air a 1 g :=
    .of_top (lower_modeled hm (by omega))
      (ha.map (.of_forall fun _ h => CdBall.lower h (by decide)))
  have solve : Ev (∀ B F, (phaseGauge 2 1).mem B → (phaseGauge 2 1).mem F →
      SolWith g B F (solveWith g B F)) :=
    ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_imp.mpr fun hb => ev_imp.mpr (air.solve hb)
  obtain ⟨_, hb⟩ := barrier hm
  filter_upwards [driver_sound.ready (modeled_base hm), hg, hb, solve, law 1 (.inl rfl),
    law 2 (.inr rfl)] with i hr hg hb hs h₁ h₂
  refine ⟨hk, hr.base, hg, hs, fun _ _ _ _ _ => hb.unique_zone, ?_⟩
  rintro _ _ (rfl|rfl)
  · exact h₁ _
  · exact h₂ _

theorem ev_sound (hk : 8 ≤ k) (hm : Modeled (Gentle k) g)
    (hg : Ev ((cdGauge 8).mem g)) :
    Ev (Sound k g) := by
  obtain ⟨δ, ht, hp⟩ := Budget.base.exists_eps
  have near : Ev (∀ g', cdGauge 8 (g' - g) δ → Results k g') :=
    ev_forall.mpr fun _ => ev_imp.mpr fun h' => results hk
      (modeled_of_close hm ⟨δ, filter_all _ => CdBall.lower ¡h' (by decide), ht.little⟩)
      (by
        filter_upwards [h', hg] with i h' hg
        simpa using (cdGauge_valid _).add_mem ⟨_, h'⟩ hg)
  exact filter_all _ => ⟨¡(results hk hm hg), δ, ¡hp, ¡near⟩

/-! ## Bounds -/

section Stress

omit [GasAPI]
open MeasureTheory EAlg

variable {m : Tensor} {b : Launch} {U W : Light} {x : V 4}

theorem approx_continuous {ε} (hw : Approx m b W ε) (hx : x ≠ 0) (p) (hp : p ≠ 0) :
    ContinuousAt (W x) p := by
  rw [funext (hw.profile x hx)]
  exact (contDiff_chi_rad.continuous.continuousAt.pow _).mul
    ((hw.diff _ _ hx (rad_dir hp)).continuousAt.comp (f := fun q => (x, dir q))
      (continuousAt_const.prodMk (contDiffAt_dir (k := ∞) hp).continuousAt))

theorem Barrier.stress {A D ε} (h : Barrier m A)
    (hu : Sol m b U) (hw : Approx m b W ε) (hx : x ≠ 0)
    (hs : m x ∈ sliced) (hk : ∀ p ∈ shell, ‖kernelTen (m x) p‖ ≤ D) :
    ‖stressOf m W x - stressOf m U x‖ ≤ (A * D * volume.real shell) * ε := by
  have hc (p) (_ : p ≠ 0) : ContinuousAt (U x) p :=
    (hu.phase.contDiffAt (p := p) hx).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  rw [stressOf_apply _ _ hx, stressOf_apply _ _ hx, stressTen, stressTen,
    ← integral_sub (integrable_kernelTen hs (approx_continuous hw hx)) (integrable_kernelTen hs hc),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := shell),
    show A * D * volume.real shell * ε = A * ε * D * volume.real shell by ring]
  · apply norm_setIntegral_le_of_norm_le_const isCompact_shell.measure_lt_top
    intro p hp
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (h.stable hu hw hx p) (hk _ hp) (norm_nonneg _)
      (mul_nonneg h.pos.le hw.nonneg)
  · intro p hp
    rw [eq_zero_off_shell (by decide) (hu.phase.profile _) hp,
      eq_zero_off_shell (by decide) (hw.profile _ hx) hp, sub_self]

theorem kernel_cap (hm : Modeled Base g) :
    ∃ D : ℝ, Ev (∀ x, x ≠ 0 → g x ∈ sliced ∧ ∀ p ∈ shell, ‖kernelTen (g x) p‖ ≤ D) :=
  let ⟨_, hs, hc, hg⟩ := compact_sliced hm
  let ⟨_, hb⟩ := (hc.prod isCompact_shell).exists_bound_of_continuousOn
    (f := fun a => kernelTen a.1 a.2)
    (fun _ ha => (cd_kernelTen contDiffAt_fst contDiffAt_snd (hs ha.1)
      le_rfl).continuousAt.continuousWithinAt)
  ⟨_, filter_all _ => fun x hx => ⟨hs ((¡hg) _ hx),
    fun p hp => hb (g x, p) ⟨(¡hg) _ hx, hp⟩⟩⟩

end Stress

section Caps
omit [GasAPI]

/-- Instead of uniformizing each of the estimates separately, we
prove nearly the classical target statement, but with an arbitrary
infinite constant. Underspill then works for the whole bundle. -/
def Huge (C : Hy ℝ) : Prop := ∀ b : ℝ, Ev (b ≤ C)

theorem of_huge (p : Hy (ℝ → Prop)) (h : ∀ C : Hy ℝ, Huge C → Ev (p C)) :
    ∃ C : ℝ, Ev (p C) :=
  let ⟨_, hs, he⟩ := exists_set_of_near p fun _ hc => h _ (near_atTop.mp hc)
  let ⟨C, hc⟩ := Filter.nonempty_of_mem hs
  ⟨C, filter_all _ => (¡he) _ hc⟩

variable {C : Hy ℝ}

theorem Huge.pos (h : Huge C) : Ev (0 < C) :=
  Ev.mono (h 1) (fun he => one_pos.trans_le he)

theorem Huge.out (h : Huge C) {u : Hy Ans} (hr : Ev (0 ≤ r)) (hu : OBound plain j (flat r) u) :
    Ev (outG j u (C * r)) := by
  obtain ⟨b, _, hb⟩ := outG_valid.evValid.bound_iff.mp (hu.gauge plain_soft)
  filter_upwards [hb, hr, h b] with i hb hr hc
  rw [abs_of_nonneg hr] at hb
  exact outG_valid.mono hb (mul_le_mul_of_nonneg_right hc hr)

theorem warm_up (h : Gate ℓ j d) (hi : i ≤ j+7) :
    Thermal plain i ℓ d :=
  (thermal h).lower hi

theorem prepare (h : Ev (srcG ℓ j d r)) (hi : i+1 ≤ j) :
    Prep plain i (flat r) d :=
  .of_src (lower_src (.of_ball h) hi)

end Caps

open MeasureTheory

theorem ev_bounds (h : Gate ℓ j d) :
    ∃ C : ℝ, Ev (Bounds ℓ j d C) := by
  refine of_huge _ (fun C hc => ?_)
  have hd : Ev (∀ e r, (srcG ℓ 8).mem e → srcG ℓ (j+3) e r →
      outG j (dOutput ℓ d e) (C * r)) :=
    ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_imp.mpr fun he => ev_imp.mpr fun hr =>
      hc.out (hr.mono fun h => srcG_valid.nonneg h)
        ((warm_up h (by omega)).d_out plain_soft he (prepare hr (by omega)))
  have hw : Ev (∀ e r, (srcG ℓ 8).mem e → cdGauge 1 e.1 r → phaseGauge ℓ 0 e.2 r →
      outG 0 (dOutput ℓ d e) (C * r)) :=
    ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_imp.mpr fun he => ev_imp.mpr fun h₁ =>
      ev_imp.mpr fun h₂ => hc.out (h₂.mono fun h => phaseGauge_valid.nonneg h)
        ((warm_up h (by omega)).d_out plain_soft he
          ⟨.of_gauge (.of_ball h₁), .of_gauge (.of_ball h₂)⟩)
  have t := warm_up h (i := j) (by omega)
  have ho := hc.out (.of_forall zero_le_one) t.out
  have hs := ev_sound (by omega) h.modeled (filter_all _ => (srcG_mem.mp ¡h.mem).1)
  obtain ⟨D, hk⟩ := kernel_cap t.base
  obtain ⟨A, hb⟩ := barrier h.modeled
  filter_upwards [hc.pos, h.src.mem, hs, ho, hk, hb, t.sol, hd, hw, hc A,
    hc (A * D * volume.real shell)] with i hp hr hs ho hk hb hu hd hw ha ha'
  refine ⟨hp, h.kind, hr, hs, by simpa using ho, hb.nonneg hu, ?_, hd, hw⟩
  intro U ε hz x hx
  exact ⟨fun p => (hb.stable hu hz hx p).trans (mul_le_mul_of_nonneg_right ha hz.nonneg),
    (hb.stress hu hz hx (hk _ hx).1 (hk _ hx).2).trans
      (mul_le_mul_of_nonneg_right ha' hz.nonneg)⟩

theorem ev_lipBounds (h : Gate ℓ j d) (h' : Gate ℓ j d') :
    ∃ C : ℝ, 0 < C ∧ Ev (LipBounds ℓ j d d' C) := by
  suffices ∃ C : ℝ, Ev (0 < C ∧ LipBounds ℓ j d d' C) by
    simpa only [ev_and, ev_const] using this
  refine of_huge _ (fun C hc => ?_)
  have t := warm_up h (i := j+2) (by omega)
  have t' := warm_up h' (i := j+2) (by omega)
  have hl : Ev (∀ r, srcG ℓ (j+3) (d' - d) r →
      outG j (output ℓ d' - output ℓ d) (C * r)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hr => hc.out (hr.mono fun h => srcG_valid.nonneg h)
      ((warm_up h (by omega)).sub plain_soft (warm_up h' (by omega)) (prepare hr (by omega)))
  have hq : Ev (∀ r, srcG ℓ (j+3) (d' - d) r →
      outG j (output ℓ d' - output ℓ d - dOutput ℓ d (d' - d)) (C * r ^ 2)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hr => hc.out (.of_forall (sq_nonneg _))
      (t.error_bound plain_soft t' (prepare hr (by omega)) .square)
  have hd : Ev (∀ r, srcG ℓ (j+3) (d' - d) r →
      ∀ e s, (srcG ℓ 8).mem e → srcG ℓ (j+3) e s →
      outG j (dOutput ℓ d' e - dOutput ℓ d e) (C * (r * s))) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hr =>
      ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_imp.mpr fun he => ev_imp.mpr fun hs =>
        hc.out (filter_all _ => mul_nonneg (srcG_valid.nonneg ¡hr) (srcG_valid.nonneg ¡hs))
          (t.d_sub plain_soft t' (prepare hr (by omega)) he (prepare hs (by omega))
            (fun _ _ => .rfl))
  simp only [← mul_assoc] at hd
  exact filter_all _ => ⟨¡hc.pos, ¡hl, ¡hq, ¡hd⟩

/-! ## Tame estimate

A coarse version, losing powers of the frequency independent
of output regularity beyond the basic frequency cost of one power
per derivative. Used as ingredient for the Sobolev gain (where
there is also slack for a bounded loss).
-/

section Tame
omit [GasAPI]

theorem tame_launch
    (hd : ∀ i ≤ k, d ≲g[a.b, srcG ℓ i] r * a.B ^ i) :
    PBound a k (flat r) d.2 :=
  .of_tame
    (fun _ hx => filter_all _ =>
      (¡((pnorm_bound_iff.mp (src_snd (hd k le_rfl))).1)).contDiffAt ¡hx)
    (fun _ hx _ hi => (pnorm_bound_iff.mp (src_snd (hd _ hi))).2 _ hx)

theorem tame_prep
    (hd : ∀ i ≤ j+1, d ≲g[a.b, srcG ℓ i] r * a.B ^ i) :
    Prep a j (flat (r * a.B)) d := by
  have hc := (cnorm_bound_iff.mp (src_fst (hd _ le_rfl))).1
  have ht : XBound a (j+1) (flat r) d.1 :=
    .of_tame (fun _ hx => filter_all _ => (¡hc).contDiffAt ¡hx)
      (fun _ hx _ hi => (cnorm_bound_iff.mp (src_fst (hd _ hi))).2 _ hx)
  exact ⟨.of_field ht (filter_all _ => (¡hc).at_zero),
    ((tame_launch hd).lower j.le_succ).smaller cost_pay⟩

theorem Band.pow_bound (a : Band) (h : i ≤ j) :
    a.B ^ i ≲[a.b] a.B ^ j :=
  .of_le (filter_all _ => pow_nonneg (¡a.pos).le _)
    (filter_all _ => pow_le_pow_right₀ ¡a.ge_one h)

theorem tame_thermal (hk : 8 ≤ k) (hℓ : ℓ = 1 ∨ ℓ = 2)
    (hm : Modeled (Gentle k) d.1)
    (hd : ∀ i ≤ k, d ≲g[srcG ℓ i] a.B ^ (i-2)) (hj : j+1 ≤ k) :
    Thermal a j ℓ d :=
  ⟨safe_of_higher hℓ hm (hd k le_rfl).mem hk,
    ⟨lower_modeled hm (by omega), fun _ hi => src_fst (hd _ (hi.trans hj))⟩,
    tame_launch (ℓ := ℓ) (fun i hi => by
      simp only [one_mul]
      exact ((hd _ (by omega)).mono (Budget.base_le _)).trans (a.pow_bound (by omega)))⟩

end Tame

theorem tame {B : Hy ℝ} (hℓ : ℓ = 1 ∨ ℓ = 2) (hB : Ev (1 ≤ B))
    (hm : Modeled (Gentle (j+8)) d.1) (hm' : Modeled (Gentle (j+8)) d'.1)
    (hd : ∀ i ≤ j+8, d ≲g[srcG ℓ i] B ^ (i-2))
    (hd' : ∀ i ≤ j+8, d' ≲g[srcG ℓ i] B ^ (i-2))
    (hr : ∀ i ≤ j+8, d' - d ≲g[srcG ℓ i] r * B ^ i) :
    output ℓ d' - output ℓ d ≲g[outG j] r * B ^ (j+3) := by
  let a : Band := ⟨.base, B, hB⟩
  have h : Thermal a (j+1) ℓ d := tame_thermal (by omega) hℓ hm hd (by omega)
  have h' : Thermal a (j+1) ℓ d' := tame_thermal (by omega) hℓ hm' hd' (by omega)
  have hg := (h.secant h'
    (tame_prep (ℓ := ℓ) (fun i hi => hr i (by omega)))).to_gauge
  apply hg.trans
  simpa only [pow_succ', mul_assoc, flat] using
    (Budget.Bound.refl r).mul (a.pow_bound (show j+2 ≤ j+3 by omega))

/-! ## Growth estimates

Use the growth norms `SrcGrowth` not only for the linearized estimate,
but also as a device for deducing locality. Under global control (with
no growth weight) and pointwise smallness, local compactness will give
smallness in the growth norm after one derivative loss.
-/

section Growth
omit [GasAPI]

variable {n : ℕ} {u v : Hy Ans}

theorem truncate {x : Hy (V n)} {z : Hy ℝ} (hz : z ≲ s)
    (h : z ≲ r * (1 + |ell x|)) : z ≲ r * wt (s / r) x := by
  by_cases hx : Ev (|ell x| ≤ |s / r|) ∨ Ev (r = 0)
  · refine h.trans (.of_ev_eq ?_)
    rcases hx with hx | hx <;> filter_upwards [hx] with i hx
    · rw [wt, min_eq_right hx]
    · simp [hx]
  push Not at hx
  refine hz.trans (.of_abs_le ?_)
  filter_upwards [ev_not.mpr hx.1, ev_not.mpr hx.2] with i he hr
  rw [abs_mul, abs_of_pos (wt_pos ..), wt, min_eq_left (le_of_not_ge he), mul_add, abs_div,
    mul_div_cancel₀ _ (abs_ne_zero.mpr hr)]
  exact le_add_of_nonneg_left (by positivity)

theorem prepare_growth (hm : Ev ((srcG ℓ k).mem d)) (hd : SrcGrowth k d r)
    (hj : j+1 ≤ k) :
    ∃ L : Hy ℝ, Prep plain j (weighted r L) d := by
  obtain ⟨s, hs⟩ := ev_exists.mp hm
  have ht : d ≲g[srcG ℓ k] s := .of_ball hs
  obtain ⟨hc, hg⟩ := cnorm_bound_iff.mp (src_fst ht)
  obtain ⟨hp, hb⟩ := pnorm_bound_iff.mp (src_snd ht)
  have hx : XBound plain k (weighted r (s / r)) d.1 :=
    .of_top (fun _ hx => filter_all _ => (¡hc).contDiffAt ¡hx) fun _ hx =>
      plain.b.of_bound (truncate (Budget.bound_base.mp (hg _ hx)) (hd.1 _ hx))
  have hy : PBound plain k (weighted r (s / r)) d.2 :=
    .of_top (fun _ hx => filter_all _ => (¡hp).contDiffAt ¡hx) fun _ hx =>
      plain.b.of_bound (truncate (Budget.bound_base.mp (hb _ hx)) (hd.2 _ _ hx))
  exact ⟨_, .of_field_soft (hx.lower hj) (filter_all _ => (¡hc).at_zero) plain_soft,
    hy.lower (by omega)⟩

variable {N M : Hy ℝ}

theorem weighted_smaller (hr : r ≲ s) (hN : Ev (|N| ≤ |M|)) :
    (weighted r N).Smaller plain (weighted s M) :=
  fun _ _ => plain.b.of_bound (hr.mul (.of_le (.of_forall (wt_pos ..).le)
    (hN.mono fun h => add_le_add le_rfl (min_le_min h le_rfl))))

theorem small_cover (hr : r ≺₀ 1) (hs : s ≺₀ 1) :
    ∃ t : Hy ℝ, t ≺₀ 1 ∧ r ≲ t ∧ s ≲ t := by
  rcases bound_total r s with h | h
  · exact ⟨_, hs, h, .refl _⟩
  · exact ⟨_, hr, .refl _, h⟩

theorem small_merge (hr : r ≺₀ 1) (hs : s ≺₀ 1) (N M : Hy ℝ) :
    ∃ t K : Hy ℝ, t ≺₀ 1 ∧
      (weighted r N).Smaller plain (weighted t K) ∧ (weighted s M).Smaller plain (weighted t K) :=
  let ⟨_, ht, ht₁, ht₂⟩ := small_cover hr hs
  ⟨_, max |N| |M|, ht,
    weighted_smaller ht₁ (.of_forall ((le_max_left ..).trans (le_abs_self _))),
    weighted_smaller ht₂ (.of_forall ((le_max_right ..).trans (le_abs_self _)))⟩

theorem OBound.growth (h : OBound plain j (weighted r N) u) :
    OutGrowth j u r := by
  intro x hx
  have ht : (weighted r N).val x * plain.B ^ j ≲ r * (1 + |ell x|) := by
    simp only [plain, weighted, one_pow, mul_one]
    exact .mul (.refl _) (.of_le (.of_forall (wt_pos ..).le)
      (.of_forall (add_le_add le_rfl (min_le_right ..))))
  exact ⟨fun p => (Budget.bound_base.mp (h.bright.jet (z := (x, p)) hx le_rfl)).trans ht,
    (Budget.bound_base.mp (h.stress.jet hx le_rfl)).trans ht⟩

theorem OBound.matches (h : OBound plain j (weighted r N) (u - v)) (hr : r ≺₀ 1) :
    Match j u v := by
  intro x hx he
  have ht : r * (1 + |ell x|) ≺₀ 1 := by
    simpa using hr.mul_bound ((Bound.refl 1).add he.abs)
  exact ⟨fun p => ((h.growth x hx).1 p).trans_little ht,
    (h.growth x hx).2.trans_little ht⟩

theorem loaded_of (h : Ev ((srcG ℓ k).mem d)) (hk : 8 ≤ k) : Loaded ℓ d :=
  filter_all _ => (¡h).imp fun _ => srcG_lower hk

end Growth

theorem growth_d (h : Gate ℓ j d) (he : Ev ((srcG ℓ (j+8)).mem e))
    (hg : SrcGrowth (j+8) e r) :
    OutGrowth j (dOutput ℓ d e) r :=
  let ⟨_, hp⟩ := prepare_growth he hg (j := j) (by omega)
  ((warm_up h (by omega)).d_out plain_soft (loaded_of he (by omega)) hp).growth

section Locality
omit [GasAPI]

variable {n : ℕ} {x : Hy (V n)}

theorem tiny_iff : r ≺₀ 1 ↔ Tendsto (@r) uf (𝓝 0) :=
  little_iff_isLittleO.trans (Asymptotics.isLittleO_one_iff ℝ)

/-- Logarithmic weight turns local smallness into uniform smallness,
given global control. -/
theorem tiny_weight (hx : Ev (x ≠ 0)) (hr : r ≲ 1)
    (h : ∀ y : V n, y ≠ 0 → Tendsto (@x) uf (𝓝 y) → Tendsto (@r) uf (𝓝 0)) :
    r ≺₀ 1 + |ell x| := by
  by_cases he : ell x ≲ 1
  · obtain ⟨C, hc⟩ := bound_one_iff.mp he
    have hb : Ev (x ∈ band (-C) C) := filter_all _ => ⟨¡hx, abs_le.mp ¡hc⟩
    obtain ⟨y, hy, ht⟩ := (isCompact_band ..).ultrafilter_le_nhds (ultra.map @x)
      (le_principal_iff.mpr hb)
    exact (tiny_iff.mpr (h y hy.1 ht)).trans_bound
      (.of_le (.of_forall zero_le_one) (.of_forall (le_add_of_nonneg_right (abs_nonneg _))))
  · exact (hr.trans_little (StrictBound.little he)).trans_bound
      (.of_abs_le (.of_forall ((le_add_of_nonneg_left zero_le_one).trans (le_abs_self _))))

theorem tiny_space {g : Hy Tensor} (hg : g ≲g[cdGauge (k+1)] 1)
    (h : ∀ x : V 4, ‖g x‖ ≺₀ 1)
    (x : Hy (V 4)) (hx : Ev (x ≠ 0)) :
    cnorm k g x ≺₀ 1 + |ell x| := by
  obtain ⟨_, _, hb⟩ := (cdGauge_valid _).evValid.bound_one.mp hg
  have ht : TendsCOn k uf (@g) 0 ({0}ᶜ) :=
    cd_ascoli (tendsto_pi_nhds.mpr fun y =>
      tendsto_zero_iff_norm_tendsto_zero.mpr (tiny_iff.mp (h y))) hb
  apply tiny_weight hx
  · exact bound_one_iff.mpr ⟨_, filter_all _ => (abs_of_nonneg (cnorm_nonneg ..)).le.trans
      ((CdBall.lower ¡hb k.le_succ).bound ¡hx)⟩
  · intro y hy hxy
    simpa only [cnorm_zero_fun] using tendsto_cnorm hy hxy (ht y hy)

open Function

variable {b : Hy (Phase n)}

theorem phase_ascoli (hb : b ≲g[phaseGauge ℓ (k+1)] 1)
    (h : ∀ (y : V n) (p : V 3), b y p ≺₀ 1) (z : Pair n) (hz : z.1 ≠ 0) :
    TendsCAt k uf (fun _ => uncurry b) 0 z := by
  obtain ⟨C, _, hc⟩ := phaseGauge_valid.evValid.bound_one.mp hb
  have ht : ContinuousAt (fun y : Pair n => max 1 (rad y.1)⁻¹ ^ (k+1)) z :=
    (continuousAt_const.max
      ((continuous_rad.comp continuous_fst).continuousAt.inv₀
        (rad_pos_iff.mpr hz).ne')).pow _
  have he := ht.eventually_le_const (lt_add_one _)
  have hz' : ∀ᶠ y : Pair n in 𝓝 z, y.1 ≠ 0 := continuousAt_fst.eventually_ne hz
  refine .ascoli_of_pointwise (B := (max 1 (rad z.1)⁻¹ ^ (k+1) + 1) * C) ?_
    (.of_forall fun _ => tiny_iff.mp (h _ _))
  filter_upwards [tendsto_fst.eventually hc, tendsto_snd.eventually he,
    tendsto_snd.eventually hz'] with z' hc he hz'
  refine ⟨by simpa only [Nat.cast_add, Nat.cast_one] using hc.1.contDiffAt hz',
    (local_le_pnorm hc.1 hz').trans ?_⟩
  exact mul_le_mul he (hc.3 hz') pnorm_nonneg (by positivity)

theorem tiny_phase (hℓ : ℓ ≠ 0) (hb : b ≲g[phaseGauge ℓ (k+1)] 1)
    (h : ∀ (y : V n) (p : V 3), b y p ≺₀ 1)
    (p : Hy (V 3)) (hx : Ev (x ≠ 0)) :
    pnorm k b x p ≺₀ 1 + |ell x| := by
  obtain ⟨C, _, hc⟩ := phaseGauge_valid.evValid.bound_one.mp hb
  have hc' : Ev (PhaseBall ℓ k b C) := filter_all _ => PhaseBall.of_le ¡hc k.le_succ
  apply tiny_weight hx
  · exact bound_one_iff.mpr ⟨_, filter_all _ =>
      (abs_of_nonneg pnorm_nonneg).le.trans ((¡hc').bound ¡hx)⟩
  intro y hy hxy
  suffices Tendsto (fun _ : UIdx => jnorm k (uncurry b) (x, p)) uf (𝓝 0) by
    refine squeeze_zero' (.of_forall fun _ => pnorm_nonneg)
      (show Ev (pnorm k b x p ≤ max 1 (rad x)^k * jnorm k (uncurry b) (x, p)) from
        filter_all _ => pnorm_le_local (¡hc').1 ¡hx) ?_
    simpa using ((tendsto_const_nhds (x := 1)).max
      (continuous_rad.continuousAt.tendsto.comp hxy) |>.pow k).mul this
  by_cases hp : Ev (p ∈ shell)
  · obtain ⟨q, _, hpq⟩ := isCompact_shell.ultrafilter_le_nhds (ultra.map @p)
      (le_principal_iff.mpr hp)
    have ht := phase_ascoli hb h (y, q) hy
    simpa only [jnorm_zero_fun, comp_def, id_eq] using (ht.tendsto_jnorm le_rfl).comp
      (tendsto_id.prodMk (hxy.prodMk_nhds hpq))
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [ev_not.mpr hp, hc] with i hp hc
    rw [jnorm_congr (off_shell (w := (x, p)) hℓ hc.1.profile hp), jnorm_zero_fun]

theorem tiny_uniform {X : Type} [Nonempty X] (P : Hy (X → Prop)) (f w : Hy (X → ℝ))
    (h : ∀ x : Hy X, Ev (P x) → f x ≺₀ w x) :
    ∃ r : Hy ℝ, r ≺₀ 1 ∧ ∀ x : Hy X, Ev (P x) → f x ≲ r * w x := by
  obtain ⟨r, hr, hp, hf⟩ := Budget.base.uniform_little P f w
    (fun _ hx => Budget.little_base.mpr (h _ hx))
  refine ⟨r, hr.strict.little, fun x hx => .of_abs_le ?_⟩
  filter_upwards [hf, hx, hp] with i hf hx hp
  rw [abs_mul, abs_of_pos hp]
  exact hf _ hx

/-- Pointwise close seeds admit the stronger preparation estimate
at infinitesimal cost, with log-growth allowed. -/
theorem prepare_local (hℓ : ℓ = 1 ∨ ℓ = 2) (hd : d ≲g[srcG ℓ (k+1)] 1)
    (hd' : d' ≲g[srcG ℓ (k+1)] 1) (hc : Close d d') (hj : j+1 ≤ k) :
    ∃ r N : Hy ℝ, r ≺₀ 1 ∧ Prep plain j (weighted r N) (d - d') := by
  have ht := srcG_valid.evValid.sub hd hd'
  obtain ⟨_, hr, hg⟩ := tiny_uniform (· ≠ 0)
    (cnorm k (d - d').1) (fun x => 1 + |ell x|) (tiny_space (src_fst ht) hc.1)
  obtain ⟨_, hs, hp⟩ := tiny_uniform (fun z : Pair 3 => z.1 ≠ 0)
    (fun z => pnorm k (d - d').2 z.1 z.2) (fun z => 1 + |ell z.1|)
    (fun _ hx => tiny_phase (by omega) (src_snd ht) hc.2 _ hx)
  obtain ⟨t, h₀, ht₁, ht₂⟩ := small_cover hr hs
  have hgrow : SrcGrowth k (d - d') t :=
    ⟨fun _ hx => (hg _ hx).trans (ht₁.mul (.refl _)),
      fun x p hx => (hp (x, p) hx).trans (ht₂.mul (.refl _))⟩
  obtain ⟨_, he⟩ := prepare_growth (lower_src ht k.le_succ).mem hgrow hj
  exact ⟨_, _, h₀, he⟩

end Locality

theorem matches_out (h : Gate ℓ j d) (h' : Gate ℓ j d') (hc : Close d d') :
    Match j (output ℓ d) (output ℓ d') :=
  let ⟨_, _, hr, hp⟩ := prepare_local h.kind h.src h'.src hc (j := j) (by omega)
  ((warm_up h' (by omega)).sub plain_soft (warm_up h (by omega)) hp).matches hr

theorem matches_d (h : Gate ℓ j d) (h' : Gate ℓ j d') (hc : Close d d') {e' : Hy Seed}
    (he : e ≲g[srcG ℓ (j+8)] 1) (he' : e' ≲g[srcG ℓ (j+8)] 1) (hce : Close e e') :
    Match j (dOutput ℓ d e) (dOutput ℓ d' e') := by
  have m := loaded_of he.mem (by omega)
  have m' := loaded_of he'.mem (by omega)
  obtain ⟨_, N, hr, hp⟩ := prepare_local h.kind h.src h'.src hc (j := j+1) (by omega)
  have hb := (warm_up h' (by omega)).d_sub plain_soft (warm_up h (by omega)) hp m
    (.of_src (lower_src he (by omega))) .one_right
  obtain ⟨_, M, hs, hq⟩ := prepare_local h.kind he he' hce (j := j) (by omega)
  have ha := (warm_up h' (by omega)).d_out plain_soft (m.sub m') hq
  obtain ⟨_, _, ht, ht₁, ht₂⟩ := small_merge hr hs N M
  refine (((hb.smaller ht₁).add (ha.smaller ht₂)).congr ?_).matches ht
  filter_upwards [(thermal h').d_add (m.sub m') m'] with i hi
  rw [sub_add_cancel] at hi
  rw [hi]
  abel

theorem makeStabilityAPI : StabilityAPI where
  sound := ev_sound
  ev_bounds := ev_bounds
  ev_lipBounds := ev_lipBounds
  matches_out := matches_out
  matches_d h h' hc := matches_d h h' hc
  growth := growth_d
  tame := tame

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Render.Gas.Cabin.makeStabilityAPI

/-! # Input for averaging

For a pair of solutions, estimate stress-moment density difference
and its derivative along the second flow, and the brightness difference
by a characteristic integral. The metric difference is paid pointwise
at first derivative cost only.
-/

namespace Pan

open EAlg Damping.Driver

/-! ## Directional estimate -/

variable {z v : Hy Pt}

/-- First-order bound in direction `scale (rad z.1) v`. -/
structure Flight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z v : Hy Pt) (r : Hy ℝ) (f : Hy (Pt → E)) : Prop where
  diff : Ev (DifferentiableAt ℝ f z)
  value : ‖f z‖ ≲[Budget.base] r
  speed : ‖fderiv ℝ f z (scale (rad z.1) v)‖ ≲[Budget.base] r

local notation "β" => Budget.base

section
omit [GasAPI]

theorem maj {E : Type*} [NormedAddCommGroup E] {x : Hy E}
    (h : r ≲[β] s) (h' : Ev (‖x‖ ≤ r)) : ‖x‖ ≲[β] s :=
  .trans (.of_le (.of_forall (norm_nonneg _)) h') h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g₁ : Hy (Pt → E)}

/-- First jet bound in the plain phase chart. -/
def Airborne (z : Hy Pt) (r : Hy ℝ) (f : Hy (Pt → E)) : Prop :=
  JetAt β 1 r (fun v => f (pc 1 z v)) 0

theorem Airborne.value (h : Airborne z r f) : ‖f z‖ ≲[β] r := by
  simpa only [pc_zero] using JetAt.val h

theorem Airborne.cd (h : Airborne z r f) (hx : Ev (z.1 ≠ 0)) :
    Ev (ContDiffAt ℝ 1 f z) := by
  simpa only [Nat.cast_one] using
    (show Ev (ContDiffAt ℝ ((1 : ℕ) : ℕ∞ω) f z) from filter_all _ =>
      (cd_pc_iff ¡hx one_ne_zero).mp ¡(JetAt.cd h))

theorem Airborne.diff (h : Airborne z r f) (hx : Ev (z.1 ≠ 0)) :
    Ev (DifferentiableAt ℝ f z) :=
  filter_all _ => (¡(h.cd hx)).differentiableAt (by simp)

theorem Airborne.operator (h : Airborne z r f) (hx : Ev (z.1 ≠ 0)) :
    ‖(fderiv ℝ f z).comp (scale (rad z.1))‖ ≲[β] r := by
  refine maj (JetAt.fderiv (k := 0) h).val ?_
  filter_upwards [h.diff hx] with i hf
  have he := ((show DifferentiableAt ℝ f (pc 1 z 0) by simpa).hasFDerivAt.comp 0
    (pc_deriv 0)).fderiv
  rw [← Function.comp_def f, he, pc_zero, inv_one, one_smul]

theorem Airborne.speed (h : Airborne z r f) (hx : Ev (z.1 ≠ 0)) (hv : ‖v‖ ≲[β] s) :
    ‖fderiv ℝ f z (scale (rad z.1) v)‖ ≲[β] r * s :=
  maj ((h.operator hx).mul hv)
    (.of_forall (((fderiv ℝ f z).comp (scale (rad z.1))).le_opNorm v))

theorem Airborne.flight (h : Airborne z r f) (hx : Ev (z.1 ≠ 0)) (hv : ‖v‖ ≲[β] 1) :
    Flight z v r f :=
  ⟨h.diff hx, h.value, by simpa only [mul_one] using h.speed hx hv⟩

theorem Flight.mono (h : Flight z v r f) (hr : r ≲[β] s) :
    Flight z v s f :=
  ⟨h.diff, h.value.trans hr, h.speed.trans hr⟩

protected theorem Flight.add (h : Flight z v r f) (hg : Flight z v r g₁) :
    Flight z v r (f + g₁) := by
  refine ⟨filter_all _ => (¡h.diff).add ¡hg.diff,
    maj (h.value.add hg.value) (.of_forall (norm_add_le ..)), maj (h.speed.add hg.speed) ?_⟩
  filter_upwards [h.diff, hg.diff] with i hf hg
  rw [fderiv_add hf hg]
  exact norm_add_le ..

protected theorem Flight.smul {c : Hy (Pt → ℝ)}
    (h : Flight z v r c) (hf : Flight z v s f) :
    Flight z v (r * s) (c • f) := by
  refine ⟨filter_all _ => (¡h.diff).smul ¡hf.diff,
    maj (h.value.mul hf.value) (.of_forall (norm_smul_le ..)),
    maj ((h.value.mul hf.speed).add (h.speed.mul hf.value)) ?_⟩
  filter_upwards [h.diff, hf.diff] with i hc hf
  rw [fderiv_smul hc hf, add_apply]
  exact (norm_add_le ..).trans (add_le_add (norm_smul_le ..) (norm_smul_le ..))

/-! ## Coefficient estimate with pointwise cost

To estimate kernel variation with one derivative, freeze the first
spacetime derivative slot of both inputs to its value at the center.
This does not affect kernel values, and lets us use the same composition
argument for all coefficients.
-/

def mist (z : Pt) (g : Tensor) (w : Pt) : Mark :=
  ((g w.1, (pack z.1 g).2), dir w.1, w.2)

theorem mist_chart (h : Air plain 1 g) (hz : Ev (z ∈ Driver.shell)) :
    Airborne z 1 (mist z g) :=
  let hc := air_cloud h hz
  have hb : ‖(pack z.1 g).2‖ ≲[β] 1 := by
    simpa only [cloud, pc_zero, mark] using hc.fst.snd.val
  (hc.fst.fst.prodMk (.const hb)).prodMk hc.snd

theorem xcost (hd : Ev (ContDiffAt ℝ ((1 : ℕ) : ℕ∞ω) g z.1)) (hx : Ev (z.1 ≠ 0)) :
    Airborne z (cnorm 1 g z.1) (fun w => g w.1) :=
  jet_fst (jet_step (f := fun y => g (rad z.1 • y)) (x := dir z.1)
    ⟨filter_all _ => (cd_xdir ¡hx).mpr ¡hd, .rfl⟩ (.of_forall le_rfl))

theorem pack_slot {g : Tensor} {z : Pt} (hg : DifferentiableAt ℝ g z.1) (i : Fin 4) :
    (pack z.1 g).2 i =
      fderiv ℝ (g ∘ Prod.fst) z (scale (rad z.1) (Pi.single i 1, 0)) := by
  change _ • freeD _ g _ = _
  rw [freeD_eq hg, (hg.hasFDerivAt.comp z hasFDerivAt_fst).fderiv]
  exact (map_smul _ _ _).symm

theorem mist_sub {g' : Hy Tensor}
    (hd : Ev (ContDiffAt ℝ ((1 : ℕ) : ℕ∞ω) (g' - g) z.1)) (hx : Ev (z.1 ≠ 0)) :
    Airborne z (cnorm 1 (g' - g) z.1) (mist z g' - mist z g) := by
  have hc := xcost hd hx
  have hp : JetAt β 1 (cnorm 1 (g' - g) z.1)
      (fun _ : Pt => (pack z.1 (g' - g)).2) 0 := by
    refine .pi (fun i => .const ?_)
    have hb := hc.speed hx (v := (Pi.single i 1, 0)) (.const _)
    simp only [mul_one] at hb
    refine maj hb ?_
    filter_upwards [hd] with i hd
    rw [pack_slot (hd.differentiableAt (by simp))]
    exact le_rfl
  refine ((JetAt.prodMk hc hp).prodMk JetAt.zero).congr ?_
  exact .of_forall (Eventually.of_forall fun _ => Prod.ext
    (Prod.ext rfl
      (show (pack z.1 g').2 - (pack z.1 g).2 = (pack z.1 (g' - g)).2 by rw [map_sub]; rfl))
    (sub_self _))

theorem read_mist {K : Set (Ten ℝ)} {f : Mark → Co} (hf : Reader K f) (hk : Holds K g)
    (hz : Ev (z ∈ Driver.shell)) (ha : Airborne z 1 (mist z g)) :
    Ev (∀ᶠ v in 𝓝 (0 : Pt),
      readCo (mist z g (pc 1 z v)) = f (mist z g (pc 1 z v))) := by
  filter_upwards [hk, hz, JetAt.cd ha] with i hk hz hc
  apply hc.continuousAt.eventually (p := fun y => readCo y = f y)
  simp only [pc_zero]
  exact (hf.eq (hk _ hz.1) (le_trans (by norm_num) hz.2.1)).symm

/-! ## Two flights -/

abbrev fuel (d : Seed) := coeff 1 d
abbrev ray (d : Seed) := (output 1 d).1
abbrev wick (d : Seed) (z : Pt) := ((fuel d).2 z).2.2

def glow (d : Seed) : Pt → Ten ℝ := fun z => val (ray d) z • wick d z

abbrev changeCost (d d' : Seed) := cnorm 1 (d'.1 - d.1)
abbrev jump (d d' : Seed) := ray d' - ray d

theorem co_change (h : Thermal plain 1 1 d) (h' : Thermal plain 1 1 d')
    (hz : Ev (z ∈ Driver.shell)) :
    let c : Hy ℝ := changeCost d d' z.1
    let w : Hy Co := (fuel d' - fuel d).2 z
    ‖w.1‖ ≲[β] c ∧ ‖w.2.1‖ ≲[β] c ∧ Airborne z c (wick d' - wick d) := by
  intro c w
  have hx : Ev (z.1 ≠ 0) := hz.mono fun h => h.1
  obtain ⟨_, _, hf, hk, hk'⟩ := reader_pair h.base h'.base
  have a := mist_chart h.air hz
  have a' := mist_chart h'.air hz
  have b : Airborne z c (fun y => readCo (mist z d'.1 y) - readCo (mist z d.1 y)) := by
    have hd : Ev (ContDiffAt ℝ ((1 : ℕ) : ℕ∞ω) (d'.1 - d.1) z.1) :=
      filter_all _ =>
        (((¡h'.air.isCd).contDiffAt ¡hx).sub
          ((¡h.air.isCd).contDiffAt ¡hx)).of_le (by norm_num)
    refine (hot_sub hf.cd a a' (mist_sub hd hx)).congr ?_
    exact filter_all _ => ((¡(read_mist hf hk' hz a')).and (¡(read_mist hf hk hz a))).mono
      fun _ h => congrArg₂ (· - ·) h.1 h.2
  have bs := JetAt.snd b
  refine ⟨?_, ?_, bs.snd⟩
  · simpa only [pc_zero] using! (JetAt.fst b).val
  · simpa only [pc_zero] using! bs.fst.val

abbrev vel (d : Seed) (z : Pt) := ((fuel d).2 z).1
abbrev red (d : Seed) (z : Pt) := ((fuel d).2 z).2.1

theorem ray_zero {d : Seed} (h : Trip 1 d) : tr (fuel d) (ray d) = 0 :=
  congrArg (·.2.1) h.equation

theorem tr_jump {d d' : Seed} (h : Trip 1 d) (h' : Trip 1 d') :
    tr (fuel d') (jump d d') = -tr (fuel d' - fuel d) (ray d) := by
  simp [jump, ray_zero h, ray_zero h']

end

theorem tr_price (h : Thermal plain 1 1 d) (h' : Thermal plain 1 1 d')
    (hz : Ev (z ∈ Driver.shell)) :
    ‖val (tr (fuel d') (jump d d')) z‖ ≲[β] changeCost d d' z.1 := by
  obtain ⟨hv, hr, _⟩ := co_change h h' hz
  have hx : Ev (z.1 ≠ 0) := hz.mono fun h => h.1
  have a : Airborne z 1 (val (ray d)) := h.out.bright z hx
  have b := a.speed hx hv
  simp only [one_mul] at b
  refine maj (b.add (hr.mul_right a.value)) ?_
  filter_upwards [h.trip, h'.trip, hx] with i h h' hx
  rw [tr_jump h h']
  unfold val
  rw [Pi.neg_apply, Pi.neg_apply, norm_neg, h.adm.lit.tr_eq hx, ← norm_mul]
  exact norm_sub_le ..

theorem lit_jump (h : Thermal plain 1 1 d) (h' : Thermal plain 1 1 d') :
    Ev (Lit (jump d d')) :=
  filter_all _ => phaseGauge_valid.sub_mem (¡h'.trip).adm.lit (¡h.trip).adm.lit

/-- Density difference: pointwise jet in the flow direction. -/
theorem glow_change (h : Thermal plain 1 1 d) (h' : Thermal plain 1 1 d')
    (hz : Ev (z ∈ Driver.shell)) :
    Flight z (vel d' z) (|val (jump d d') z| + changeCost d d' z.1)
      (glow d' - glow d) := by
  let c : Hy ℝ := changeCost d d' z.1
  let r : Hy ℝ := |val (jump d d') z| + c
  have hx : Ev (z.1 ≠ 0) := hz.mono fun h => h.1
  have jet := (h'.main (ℓ := 1)).co hz
  have hv : Airborne z 1 (vel d') := jet.fst
  have hr : Airborne z 1 (red d') := jet.snd.fst
  have hc : c ≲[β] r :=
    .of_le (.of_forall (cnorm_nonneg ..)) (.of_forall (le_add_of_nonneg_left (abs_nonneg _)))
  have hu : ‖val (jump d d') z‖ ≲[β] r :=
    .of_le (.of_forall (norm_nonneg _))
      (.of_forall (le_add_of_nonneg_right (cnorm_nonneg ..)))
  have hj : Flight z (vel d' z) r (val (jump d d')) := by
    refine ⟨filter_all _ => (¡(lit_jump h h')).diff ¡hx, hu,
      maj (((tr_price h h' hz).trans hc).add (hr.value.mul_left hu)) ?_⟩
    filter_upwards [lit_jump h h', hx] with i hl hx
    unfold val vel red
    rw [hl.tr_eq hx, ← norm_mul]
    exact norm_le_norm_sub_add ..
  have hk : Airborne z 1 (wick d') := jet.snd.snd
  have ha : Airborne z 1 (val (ray d)) := h.out.bright z hx
  have hk' := (co_change h h' hz).2.2
  have ha₁ := hj.smul (hk.flight hx hv.value)
  have ha₂ := (ha.flight hx hv.value).smul (hk'.flight hx hv.value)
  simp only [mul_one] at ha₁
  simp only [one_mul] at ha₂
  have e (d d' : Seed) :
      glow d' - glow d =
      val (jump d d') • wick d' + val (ray d) • (wick d' - wick d) := by
    change _ = (val (ray d') - val (ray d)) • _ + _
    rw [smul_sub, sub_smul, sub_add_sub_cancel]
    rfl
  simp only [e]
  exact ha₁.add (ha₂.mono hc)

/-! ## Backwards bound to terminal or launch -/

local notation "Φ" => driver.flow
local notation "J" => driver.J

section Back
omit [GasAPI]

variable {T C r : ℝ}

theorem via_launch {b u f η : ℝ → ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hb : Continuous b) (hb₀ : ∀ t, 0 ≤ b t)
    (h : ∀ t, HasDerivAt u (f t) t)
    (hf : ∀ t ∈ Icc 0 T, |f t| ≤ C * b t)
    (hη : Continuous η) (hs : 0 ≤ η 0)
    (h₀ : ∀ t ∈ Icc 0 T, η t = 0 → |u t| ≤ C * r) :
    |u 0| ≤ C * (r + ∫ t in Ioc 0 T, b t) +
      if 0 ≤ η T then |u T| else 0 := by
  have hi (t) : HasDerivAt (fun t => C * ∫ s in (0:ℝ)..t, b s) (C * b t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable ..)
      (hb.stronglyMeasurableAtFilter ..) hb.continuousAt).const_mul C
  have d (t) := (h t).sub_const (u 0)
  have he (t) (ht : t ∈ Icc 0 T) : |u 0| ≤ (C * ∫ s in (0:ℝ)..T, b s) + |u t| := by
    refine (norm_le_norm_sub_add (u 0) (u t)).trans (add_le_add ?_ le_rfl)
    rw [norm_sub_rev]
    exact (image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun _ _ => (d _).continuousAt.continuousWithinAt)
      (fun _ _ => (d _).hasDerivWithinAt) (by simp) hi
      (fun _ h => hf _ (Ico_subset_Icc_self h)) ht).trans
      (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (.of_forall hb₀) (hb.intervalIntegrable ..)) hC)
  rw [← intervalIntegral.integral_of_le hT, mul_add]
  split_ifs with hT'
  · exact (he T ⟨hT, le_rfl⟩).trans
      (add_le_add (le_add_of_nonneg_left (mul_nonneg hC hr)) le_rfl)
  · obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc' hT hη.continuousOn
      ⟨(not_le.mp hT').le, hs⟩
    rw [add_zero, add_comm]
    exact (he _ ht).trans (add_le_add le_rfl (h₀ _ ht ht'))

theorem duhamel {m : Tensor} {U : Light} {b : V 4 → ℝ} {D : ℝ}
    (hm : driver.Ready m) (hu : Lit U)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hb : ContinuousOn b X) (hb₀ : ∀ x, 0 ≤ b x)
    (hf : ∀ z ∈ Driver.shell, D * |adv m U z| ≤ C * b z.1)
    (hl : ∀ z ∈ Driver.shell, z.1 0 = 0 → D * |val U z| ≤ C * r)
    {σ : ℝ} (hs : |σ| = 1) {z : Pt} (hz : z ∈ Driver.shell) (h₀ : 0 ≤ σ * z.1 0)
    (hD : ∀ t : ℝ, |t| ≤ T → (J m t z)⁻¹ ≤ D) :
    let p := fun t => Φ m (-σ * t) z
    |val U z| ≤ C * (r + ∫ t in Ioc (0:ℝ) T, b (p t).1) +
      if 0 ≤ σ * (p T).1 0 then |val U (p T)| / J m (-σ * T) z else 0 := by
  intro p
  have hd := wide_domain hz
  have hp t : p t ∈ Driver.shell := flow_shell hm hz _
  have hc : Continuous p :=
    (continuous_iff_continuousAt.mpr
      (fun t => (hm.flow_deriv hd t).continuousAt)).comp (continuous_const.mul continuous_id')
  let u t := val (carry m (-σ * t) U) z
  have h (t) : HasDerivAt u ((J m (-σ * t) z)⁻¹ * adv m U (p t) * (-σ)) t :=
    (deriv_carry hm hd (hu.diff (hp t).1)).comp t
      (by simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-σ))
  have hj (t) := inv_pos.mpr (hm.J_pos hd t)
  have he t : |u t| = (J m (-σ * t) z)⁻¹ * |val U (p t)| := by
    rw [show u t = _ from carry_at hd, abs_mul, abs_of_pos (hj _)]
  rw [div_eq_inv_mul, ← he, show val U z = u 0 by simp [u, carry_start hm hd]]
  have hh t (ht : t ∈ Icc 0 T) := hD (-σ*t)
    (by rw [abs_mul, abs_neg, hs, one_mul, abs_of_nonneg ht.1]; exact ht.2)
  refine via_launch (η := fun t => σ * (p t).1 0) hT hC hr
    (hb.comp_continuous hc.fst (fun t => (hp t).1))
    (fun _ => hb₀ _) h ?_
    (continuous_const.mul ((continuous_apply 0).comp hc.fst))
    (by simpa [p, hm.flow_zero hd]) ?_
  · intro t ht
    rw [abs_mul, abs_neg, hs, mul_one, abs_mul, abs_of_pos (hj _)]
    exact (mul_le_mul_of_nonneg_right (hh t ht) (abs_nonneg _)).trans (hf _ (hp t))
  · intro t ht hn
    rw [he]
    have hs₀ : σ ≠ 0 := abs_ne_zero.mp (hs.symm ▸ one_ne_zero)
    exact (mul_le_mul_of_nonneg_right (hh t ht) (abs_nonneg _)).trans
      (hl _ (hp t) ((mul_eq_zero.mp hn).resolve_left hs₀))

end Back

/-! ## Collecting uniform bounds -/

variable {C : Hy ℝ}

section Cap
omit [GasAPI]

theorem high_cap (hc : Huge C) (h : r ≲[β] s) (hs : Ev (0 ≤ s)) :
    Ev (r ≤ C * s) := by
  obtain ⟨b, _, hb⟩ := Budget.bound_base.mp h
  filter_upwards [hb, hs, hc b] with i hb hs hc
  rw [abs_of_nonneg hs] at hb
  exact le_trans (le_abs_self _) (hb.trans (mul_le_mul_of_nonneg_right hc hs))

theorem high_one (hc : Huge C) (h : r ≲[β] 1) : Ev (r ≤ C) := by
  simpa only [mul_one] using high_cap hc h (.of_forall zero_le_one)

theorem vel_eq {d : Seed} (h : Background d) {z : Pt} (hx : z.1 ≠ 0) :
    vel d z = vPair d.1 z := by
  change ((coeff 1 d).2 (z.1, z.2)).1 = _
  rw [coeff_co (h.regular _ hx)]
  rfl

theorem vel_raw {d : Seed} (h : Background d) {z : Pt} (hx : z.1 ≠ 0) :
    raw d.1 z = scale (rad z.1) (vel d z) := by
  rw [vel_eq h hx]
  rfl

end Cap

theorem velocity_estimate (h : Thermal plain 1 1 d) (hc : Huge C) :
    Ev (∀ z ∈ Driver.shell, ContDiffAt ℝ 1 (vPair d.1) z ∧
      ‖vPair d.1 z‖ + ‖(fderiv ℝ (vPair d.1) z).comp (scale (rad z.1))‖ ≤ C) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
  have hx : Ev (z.1 ≠ 0) := hz.mono fun h => h.1
  have jet : Airborne z 1 (vPair d.1) := by
    refine ((h.main (ℓ := 1)).co hz).fst.congr ?_
    exact filter_all _ => (pc_tendsto.fst_nhds.eventually (eventually_ne_nhds ¡hx)).mono
      fun _ hx => (vel_eq ¡h.background hx).symm
  exact ev_and.mpr ⟨jet.cd hx, high_one hc (jet.value.add (jet.operator hx))⟩

theorem cd_glow (h : Thermal plain 1 1 d) :
    Ev (∀ z, z.1 ≠ 0 → ContDiffAt ℝ 1 (glow d) z) := by
  have hd := bound_dens (h.main (ℓ := 1)) (h.trip.mono fun h => h.adm.lit) h.out.bright .one_left
  refine ev_forall.mpr fun _ => ev_imp.mpr fun hx => ?_
  exact (Airborne.cd (f := glow d) (hd _ hx) hx)

variable (h : Thermal plain 1 1 d) (h' : Thermal plain 1 1 d') (hc : Huge C)
include h h' hc

theorem glow_estimate :
    Ev (∀ z ∈ Driver.shell,
      ‖(glow d' - glow d) z‖ + ‖fderiv ℝ (glow d' - glow d) z (raw d'.1 z)‖ ≤
        C * (|val (jump d d') z| + changeCost d d' z.1)) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
  have b := glow_change h h' hz
  have hh := high_cap hc (b.value.add b.speed)
    (.of_forall (add_nonneg (abs_nonneg _) (cnorm_nonneg ..)))
  filter_upwards [hz, hh, h'.background] with i hz hh hb
  rwa [vel_raw hb hz.1]

theorem jump_estimate : Ev (∀ z ∈ Driver.shell, |val (jump d d') z| ≤ C) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
  have a : Airborne z 1 (val (jump d d')) :=
    (h'.out.bright.sub h.out.bright) z (hz.mono fun h => h.1)
  exact high_one hc a.value

theorem adv_estimate (D : ℝ) :
    Ev (∀ z ∈ Driver.shell, D * |adv d'.1 (jump d d') z| ≤ C * changeCost d d' z.1) := by
  obtain ⟨a, _, ha⟩ := driver_sound.control h'.base
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => high_cap hc ?_
    (.of_forall (cnorm_nonneg ..))
  have hp : |driver.pace d'.1 z| ≲[β] 1 := by
    refine .trans (.of_le (.of_forall (abs_nonneg _)) ?_) (.const a)
    filter_upwards [hz, ha, driver_sound.ready h'.base] with i hz ha hr
    rw [abs_of_pos (hr.pace_pos (wide_domain hz))]
    exact (ha.pace (wide_domain hz)).2
  refine .mul_left (.const _) (.trans (.of_ev_eq ?_) (hp.mul_left (tr_price h h' hz)))
  filter_upwards [hz, h'.background, lit_jump h h'] with i hz hb hl
  rw [adv, abs_mul, (hb.runs (ℓ := 1)).eq hl hz.1 (wide_domain hz).2]
  rfl

theorem launch_estimate (D : ℝ) :
    Ev (∀ r, phaseGauge 1 0 (d'.2 - d.2) r →
      ∀ z : Pt, z.1 0 = 0 → D * |val (jump d d') z| ≤ C * r) := by
  have ht : d'.2 + d.2 ≲g[phaseGauge 1 1] 1 :=
    (h'.launch.add h.launch).gauge plain_soft
      (filter_all _ => (Shape.of_mem ¡h'.loaded.launch).add (.of_mem ¡h.loaded.launch))
  obtain ⟨a, _, ha⟩ := phaseGauge_valid.evValid.bound_one.mp ht
  filter_upwards [ha, hc (|D| * a), h.sol, h'.sol] with i ha hc hs hs'
  rintro r hr ⟨x, p⟩ hx
  change x 0 = 0 at hx
  rw [← slice_spatial hx]
  let y := spatial x
  change D * |(output 1 d').1 (tx 0 y) p - (output 1 d).1 (tx 0 y) p| ≤ _
  rw [hs'.trace, hs.trace]
  change D * |(d'.2 y p)^2 - (d.2 y p)^2| ≤ _
  rw [sq_sub_sq, abs_mul, ← mul_assoc]
  have hc' : |D| * |d'.2 y p + d.2 y p| ≤ C :=
    (mul_le_mul_of_nonneg_left (PhaseBall.abs_le ha) (abs_nonneg _)).trans hc
  exact mul_le_mul
    ((mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)).trans hc')
    (PhaseBall.abs_le hr) (abs_nonneg _) ((mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans hc')

theorem ingredient {K : Set (Ten ℝ)} (hk : Holds K d'.1) {T : ℝ} (hT : 0 < T) :
    Ev (Ingredient d d' T (mat '' K) C (val (jump d d')) (glow d' - glow d)) := by
  obtain ⟨a, ha, had⟩ := driver_sound.control h'.base
  let D := Real.exp (a * T)
  filter_upwards [hk, driver_sound.ready h'.base, had, hc.pos, velocity_estimate h' hc,
    h.air.isCd, h'.air.isCd, lit_jump h h', cd_glow h, cd_glow h',
    h.trip, h'.trip, (h.main (ℓ := 1)).clear, (h'.main (ℓ := 1)).clear,
    jump_estimate h h' hc, glow_estimate h h' hc, adv_estimate h h' hc D,
    launch_estimate h h' hc D] with i hk hm had hc hv hd hd' hl hg hg' ht ht' hi hi' hu he hf hb
  have cont : ContinuousOn (changeCost d d') X :=
    fun _ hx => (continuousAt_cnorm hx
      (((hd'.contDiffAt hx).sub (hd.contDiffAt hx)).of_le (by norm_num))).continuousWithinAt
  refine {
    range := fun _ hx => ⟨_, hk _ hx, rfl⟩
    cont := cont
    cd_vPair := fun _ hz => (hv _ hz).1
    vPair_bound := fun _ hz => (hv _ hz).2
    cont_U := fun _ hz => (hl.diff hz.1).continuousAt.continuousWithinAt
    bound_U := hu
    cd_F := fun _ hx => (hg' _ hx).sub (hg _ hx)
    supp_F := ?_
    moment := ?_
    bound_F := he
    duhamel := fun _ hs _ hr _ hz h₀ =>
      duhamel hm hl hT.le hc.le (phaseGauge_valid.nonneg hr)
        cont (fun _ => cnorm_nonneg ..) hf (fun _ _ => hb _ hr _) hs hz h₀
        (fun _ ht => (invJ_short hm had ha.le (wide_domain hz) ht).2) }
  · intro z _ hp
    exact sub_eq_zero.mpr
      ((ht'.adm.lit.dens_dark (k := fuel d') (x := z.1) hp).trans
        (ht.adm.lit.dens_dark (k := fuel d) (x := z.1) hp).symm)
  · intro x hx
    unfold stressSeed
    rw [stressField_apply _ _ hx, stressField_apply _ _ hx]
    exact (integral_sub (hi'.integrable ht'.adm.lit x) (hi.integrable ht.adm.lit x)).symm

end Pan

open EAlg in
theorem makeIngredientAPI : IngredientAPI where
  ingredient := by
    intro d d' hd hd' T hT
    have h := warm_up hd (i := 1) (by decide)
    have h' := warm_up hd' (i := 1) (by decide)
    obtain ⟨K, hs, hi, hk⟩ := compact_sliced h'.base
    obtain ⟨C, hc⟩ := of_huge
      (fun C => 0 < C ∧ ∃ U F, Ingredient d d' T (mat '' K) C U F)
      (fun _ hc => filter_all _ => ⟨¡hc.pos, _, _, ¡(Pan.ingredient h h' hc hk hT)⟩)
    obtain ⟨hp, he⟩ := ev_and.mp hc
    exact ⟨_, hi.image mat.continuous, by rintro _ ⟨_, hg, rfl⟩; exact hs hg,
      C, ev_const.mp hp, he⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Render.Gas.Cabin.makeIngredientAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Cabin
