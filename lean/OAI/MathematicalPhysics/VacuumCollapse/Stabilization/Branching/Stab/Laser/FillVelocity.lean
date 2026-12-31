module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.GBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.WaveJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Path
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser

open scoped Names

open_stabilization_methods

/-!
# Fill calculus

Auxiliary lemmas about gluing fields along interfaces where jets agree,
first-order Taylor estimates with many derivatives, and laser path jets.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

section
namespace Fill
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Filter Set Branching.Ultra SmoothBranching.Ultra
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-! ## Gluing -/

variable {X Y E : Type}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

section
open SmoothBranching.Extensions

variable {f : X → Y} {x : X} {s : Set X}

/-- The point is in closure of germs of zeros. -/
def OnShore (f : X → Y) (x : X) : Prop :=
  ∃ᶠ y in 𝓝 x, f =ᶠ[𝓝 y] 0

/-- Locally every interface point is in closure of germs of zeros. -/
def Shoreline (s : Set X) (f : X → Y) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, y ∈ frontier s → OnShore f y

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
theorem OnShore.eq_zero (h : OnShore f x) (hf : ContinuousAt f x) : f x = 0 := by
  by_contra e
  exact h (hf.eventually_ne e |>.mono fun _ ne he => ne he.self_of_nhds)

theorem OnShore.deriv (h : OnShore f x) : OnShore (fderiv ℝ f) x := by
  refine h.mono fun y hy => ?_
  simpa only [fderiv_zero] using hy.fderiv (𝕜 := ℝ)

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
theorem OnShore.indicator (h : OnShore f x) (s : Set X) :
    OnShore (s.indicator f) x :=
  h.mono fun _ hz => hz.mono fun _ hy => indicator_apply_eq_zero.mpr fun _ => hy

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℝ Y] in
private theorem norm_cut : ‖s.indicator f x‖ ≤ ‖f x‖ := by
  by_cases h : x ∈ s
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h, norm_zero]; exact norm_nonneg _

omit [NormedSpace ℝ X] in
theorem interface_cases (s : Set X) (x : X) :
    (∀ᶠ y in 𝓝 x, y ∈ s) ∨ (∀ᶠ y in 𝓝 x, y ∉ s) ∨ x ∈ frontier s := by
  by_cases h : x ∈ interior s
  · exact .inl (mem_interior_iff_mem_nhds.mp h)
  by_cases hc : x ∈ closure s
  · exact .inr (.inr ⟨hc, h⟩)
  exact .inr (.inl (mem_interior_iff_mem_nhds.mp (show x ∈ interior sᶜ by rw [interior_compl]; exact hc)))

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
private theorem indicator_cont (hf : ContinuousAt f x)
    (hs : x ∈ frontier s → OnShore f x) : ContinuousAt (s.indicator f) x := by
  rcases interface_cases s x with h | h | h
  · exact hf.congr (h.mono fun _ hy => (indicator_of_mem hy _).symm)
  · exact continuousAt_const.congr (h.mono fun _ hy => (indicator_of_notMem hy _).symm)
  have hz := (hs h).eq_zero hf
  rw [ContinuousAt, indicator_apply_eq_zero.mpr (fun _ => hz)]
  rw [ContinuousAt, hz] at hf
  exact squeeze_zero_norm' (Eventually.of_forall fun _ => norm_cut)
    (tendsto_zero_iff_norm_tendsto_zero.mp hf)

private theorem indicator_deriv (hf : ContDiffAt ℝ 1 f x)
    (hs : x ∈ frontier s → OnShore f x) :
    HasFDerivAt (s.indicator f) (s.indicator (fderiv ℝ f) x) x := by
  have hd := (hf.differentiableAt one_ne_zero).hasFDerivAt
  rcases interface_cases s x with h | h | h
  · rw [indicator_of_mem h.self_of_nhds]
    exact hd.congr_of_eventuallyEq (h.mono fun _ hy => indicator_of_mem hy _)
  · rw [indicator_of_notMem h.self_of_nhds]
    exact (hasFDerivAt_const ..).congr_of_eventuallyEq (h.mono fun _ hy => indicator_of_notMem hy _)
  have hz := (hs h).eq_zero hf.continuousAt
  have hd0 := (hs h).deriv.eq_zero (hf.continuousAt_fderiv one_ne_zero)
  rw [indicator_apply_eq_zero.mpr (fun _ => hd0)]
  rw [hd0] at hd
  rw [hasFDerivAt_iff_isLittleO] at hd ⊢
  simp only [hz, (indicator_apply_eq_zero (s := s)).mpr (fun _ => hz),
    zero_apply, sub_zero] at hd ⊢
  refine Asymptotics.IsBigO.trans_isLittleO ?_ hd
  exact Asymptotics.isBigO_of_le _ fun _ => norm_cut

theorem Shoreline.cd {k : ℕ} (hs : Shoreline s f x) (hf : ContDiffAt ℝ k f x) :
    ContDiffAt ℝ k (s.indicator f) x := by
  induction k generalizing Y with
  | zero =>
    rw [Nat.cast_zero, contDiffAt_zero]
    have hc : ∀ᶠ y in 𝓝 x, ContinuousAt (s.indicator f) y := by
      filter_upwards [hs, hf.eventually (by simp)] with y h hy
      exact indicator_cont hy.continuousAt h
    exact ⟨_, hc, fun _ hy => ContinuousAt.continuousWithinAt hy⟩
  | succ k ih =>
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    rw [Nat.cast_succ] at hf
    refine ⟨_, Eventually.exists_mem ?_,
      ih (hs.mono fun _ h hy => (h hy).deriv) (hf.fderiv_right le_rfl)⟩
    filter_upwards [hs, (hf.of_le (show 1 ≤ _ from le_add_self)).eventually (by simp)]
      with y h hy using indicator_deriv hy h

theorem OnShore.jnorm_zero {k : ℕ} (h : OnShore f x) (hf : ContDiffAt ℝ k f x) :
    jnorm k f x = 0 := by
  by_contra he
  obtain ⟨y, hy, ne⟩ := (h.and_eventually (hf.continuousAt_jnorm.eventually_ne he)).exists
  exact ne ((jnorm_congr hy).trans ((jnorm_const ..).trans (norm_zero)))

theorem Shoreline.jnorm_eq {k : ℕ} (hs : Shoreline s f x) (hf : ContDiffAt ℝ k f x) :
    jnorm k (s.indicator f) x = s.indicator (jnorm k f) x := by
  rcases interface_cases s x with h | h | h
  · rw [indicator_of_mem h.self_of_nhds]
    exact jnorm_congr (h.mono fun _ hy => indicator_of_mem hy _)
  · rw [indicator_of_notMem h.self_of_nhds]
    refine (jnorm_congr (h.mono fun _ hy => indicator_of_notMem hy _)).trans ?_
    rw [jnorm_const, norm_zero]
  · have ho := hs.self_of_nhds h
    rw [(ho.indicator s).jnorm_zero (hs.cd hf)]
    exact (indicator_apply_eq_zero.mpr fun _ => ho.jnorm_zero hf).symm

end

/-! ## Pointwise nonstandard jet estimates -/

variable {b : Budget} {k : ℕ} {A B : Hy ℝ}
variable {x : Hy X} {f g : Hy (X → Y)}

theorem cutJet {s : Hy (Set X)}
    (hs : Ev (Shoreline s f x)) (hf : Ev (ContDiffAt ℝ k f x))
    (h : Ev (x ∈ s) → JetAt b k A f x) : JetAt b k A (s.indicator f) x := by
  by_cases hp : Ev (x ∈ s)
  · apply JetAt.of_bound (h hp).bound
    filter_upwards [hs, hf, hp] with i hs hf hp
    rw [hs.jnorm_eq hf, indicator_of_mem hp]
    exact ⟨hs.cd hf, le_rfl⟩
  apply JetAt.of_bound .zero
  filter_upwards [hs, hf, ev_not.mpr hp] with i hs hf hp
  rw [hs.jnorm_eq hf, indicator_of_notMem hp]
  exact ⟨hs.cd hf, le_rfl⟩

/-- Uniform centered jet. This formulation lets us conveniently allow
base points with unbounded time coordinate in periodic estimates. -/
def Osc (b : Budget) (k : ℕ) (f : Hy (X → Y)) (x : Hy X) : Prop :=
  JetAt b k 1 (fun z => f z - f x) x

namespace Osc

theorem of_jet (h : JetAt b k 1 f x) : Osc b k f x :=
  h.sub (.const h.val)

theorem pair {g : Hy (X → E)} (h : Osc b k f x) (hg : Osc b k g x) :
    Osc b k (fun z => (f z, g z)) x :=
  JetAt.prodMk h hg

theorem cont (h : Osc b k f x) : Ev (ContinuousAt f x) := by
  apply h.cd.mono
  intro i hi
  have h : ContinuousAt (fun z => f z - f x + f x) x :=
    hi.continuousAt.add continuousAt_const
  simpa only [sub_add_cancel] using h

theorem into {g : Hy (Y → E)} (h : Osc b k f x) (hg : JetAt b k A g (f x)) :
    JetAt b k A (fun z => g (f z)) x :=
  hg.comp_centered (f := f) h (.const _)

protected theorem id : Osc b k (fun z => z) x := by
  have h : JetAt b k 1 (fun z : X => z) (-x + x) :=
    .id (by simp only [neg_add_cancel, norm_zero]; exact .zero)
  simpa only [Osc, ← sub_eq_neg_add] using JetAt.comp_add_left (-x) h

theorem const {c : Hy Y} : Osc b k (fun _ => c) x := by
  simp only [Osc, sub_self]
  exact .zero

theorem diff (h : Osc b k g x)
    (d : JetAt b k 1 (fun z => f z - g z) x) :
    Osc b k f x := by
  apply JetAt.congr (JetAt.add (of_jet d) h)
  apply Ev.of_forall
  intro i
  exact Eventually.of_forall fun _ => by dsimp only; rw [sub_sub_sub_comm, sub_add_cancel]

variable [CompleteSpace E] {r : Hy (Y → E)}

theorem comp_sub (hf : Osc b k f x) (hg : Osc b k g x)
    (d : JetAt b k A (fun z => f z - g z) x)
    (hr : ∀ w : Hy Y, Ev (w ∈ segment ℝ (f x) (g x)) → JetAt b (k+1) B r w) :
    JetAt b k (B*A) (fun z => r (f z) - r (g z)) x :=
  d.comp_sub_centered hf hg hr (.const _)

private theorem chord_shift (hf : Osc b k f x) (hg : Osc b k g x)
    (d : JetAt b k A (fun z => f z - g z) x)
    (hr : ∀ w : Hy Y, Ev (w ∈ segment ℝ (f x) (g x)) → JetAt b (k+2) 1 r w) :
    JetAt b k A (fun z => chord r (f z, g z) - fderiv ℝ r (g z)) x := by
  simp only [← chord_diag]
  refine JetAt.mono (A := 1*A) ?_ (Budget.Bound.mul_left (.refl 1) (.refl A))
  apply (hf.pair hg).comp_sub (hg.pair hg)
  · have hz : JetAt b k A (fun z => g z - g z) x := by
      simp only [sub_self]; exact .zero
    exact d.prodMk hz
  · intro v hv
    have hp : JetAt b (k+1) 1 (chord r) (v.1, v.2) := .chord fun w hw => hr w (by
      filter_upwards [hv, hw] with i hv hw
      have cv := convex_segment (𝕜 := ℝ) (f x) (g x)
      have lf := left_mem_segment (𝕜 := ℝ) (f x) (g x)
      have rt := right_mem_segment (𝕜 := ℝ) (f x) (g x)
      have both := (cv.prod cv).segment_subset ⟨lf, rt⟩ ⟨rt, rt⟩ hv
      exact cv.segment_subset both.1 both.2 hw)
    exact hp

/-- First-order Taylor bound for entire standard jets, including when the
displacement is itself known only to first order. -/
theorem taylor {v : Hy (X → Y)}
    (hf : Osc b k f x) (hg : Osc b k g x)
    (d : JetAt b k A (fun z => f z - g z) x)
    (e : JetAt b k B (fun z => f z - g z - v z) x)
    (sq : A*A ≲[b] B)
    (hr : ∀ w : Hy Y, Ev (w ∈ segment ℝ (f x) (g x)) → JetAt b (k+2) 1 r w) :
    JetAt b k B (fun z => r (f z) - r (g z) - fderiv ℝ r (g z) (v z)) x := by
  have c1 : Ev (∀ w ∈ segment ℝ (f x) (g x), ContDiffAt ℝ 1 r w) :=
    ev_forall.mpr fun w => ev_imp.mpr fun hw => (hr _ hw).cd.mono fun h =>
      h.of_le (by exact_mod_cast (Nat.succ_pos _))
  have j := hr _ (.of_forall (right_mem_segment ..))
  have jg := hg.into (j.fderiv.of_le (.of_forall (Nat.le_succ k)))
  have jf := hf.chord_shift hg d hr
  refine JetAt.congr (((jf.clm_apply d (.const _)).mono sq).add
    ((jg.clm_apply e (.const _)).mono (.mul_left (.refl _) (.refl _)))) ?_
  filter_upwards [c1, hf.cont, hg.cont] with i hc hf hg
  filter_upwards [(hf.prodMk_nhds hg).eventually (eventually_chord_apply_sub hc)] with z hz
  rw [map_sub (fderiv ℝ r (g z)) (_ - _) _, _root_.sub_apply, hz,
    sub_add_sub_cancel]

end Osc

theorem jet_flat_shift [CompleteSpace Y] {z : Hy X}
    (hz : Ev (f =ᶠ[𝓝 z] 0))
    (hd : ‖x-z‖ ≲[b] A)
    (hf : ∀ w : Hy X, Ev (w ∈ segment ℝ x z) → JetAt b (k+2) 1 f w) :
    JetAt b k (A*A) f x := by
  have d : JetAt b k A (fun y => y - (y - (x-z))) x := by
    simp only [sub_sub_cancel]; exact .const hd
  have q : Osc b k (fun y => y - (x-z)) x := by
    simpa only [Osc, sub_sub_sub_cancel_right] using (Osc.id (b := b) (k := k) (x := x))
  refine JetAt.congr (Osc.id.taylor (r := f) (v := fun _ => x-z) q d ?_ (.refl _) ?_) ?_
  · simp only [sub_sub_cancel, sub_self]; exact .zero
  · simpa only [sub_sub_cancel] using hf
  · filter_upwards [hz] with i hz
    have t : Tendsto (fun y => y - (x-z)) (𝓝 x) (𝓝 z) := by
      simpa only [sub_sub_cancel] using (continuous_id'.tendsto x).sub_const (x-z)
    filter_upwards [t.eventually hz, t.eventually (hz.fderiv (𝕜 := ℝ))] with y hy he
    rw [hy, he, fderiv_zero]
    simp

/-! ## Quadratic jet criterion

Useful to show genuine differentiability of families of solutions. The
hypotheses do not require continuity (or even linearity) of the candidate
derivative. -/

variable {F : Type} [AddCommGroup F] [Module ℝ F]

structure Quad (q : Gauge F) (S : Set X) (u : X → F) (du : X → X → F)
    (A B : ℝ) : Prop where
  valid : q.Valid
  open_ : IsOpen S
  mem (p : X) : p ∈ S → q.mem (u p)
  vel {p : X} : p ∈ S → ∀ v, q (du p v) (A * ‖v‖)
  err {p : X} : p ∈ S → ∀ (v : X) (t : ℝ), p + t • v ∈ S →
    q (u (p + t • v) - u p - t • du p v) (B * ‖t • v‖ ^ 2)

namespace Quad

variable {q : Gauge F} {S : Set X} {u : X → F} {du : X → X → F} {C D : ℝ}
variable (h : Quad q S u du C D) {p : X}
include h

omit h [NormedSpace ℝ X] in
private def mod (C D : ℝ) (v : X) := D * ‖v‖ ^ 2 + C * ‖v‖

private theorem delta (hp : p ∈ S) {p' : X} (hp' : p' ∈ S) :
    q (u p' - u p) (mod C D (p' - p)) := by
  have e := h.err hp (p' - p) 1
  rw [one_smul, one_smul, add_sub_cancel] at e
  simpa only [mod, sub_add_cancel] using h.valid.add (e hp') (h.vel hp (p' - p))

theorem cont (hp : p ∈ S) : q.Tendsto u (𝓝 p) (u p) := by
  intro ε hε
  have cm : ContinuousAt (fun r => mod C D (r - p)) p := by unfold mod; fun_prop
  have lt : mod C D (p - p) < ε := by simpa only [mod, sub_self, norm_zero,
    sq, mul_zero, add_zero] using hε
  filter_upwards [h.open_.mem_nhds hp, cm.eventually (ge_mem_nhds lt)] with r hr hle
  exact h.valid.mono (h.delta hp hr) hle

theorem secant (hp : p ∈ S) {v : X} {t : ℝ} (ht : p + t • v ∈ S) :
    q (rise u du (p, v, t) - du p v) (|t| * (D * ‖v‖ ^ 2)) := by
  obtain rfl | hn := eq_or_ne t 0
  · rw [rise_zero, sub_self, abs_zero, zero_mul]
    exact h.valid.zero
  rw [rise, ite_eq_right hn]
  have b := h.valid.smul t⁻¹ (h.err hp v t ht)
  rw [smul_sub, inv_smul_smul₀ hn, abs_inv, norm_smul, Real.norm_eq_abs, mul_pow,
    mul_left_comm D, sq |t|, mul_assoc |t|, inv_mul_cancel_left₀ (abs_ne_zero.mpr hn)] at b
  exact b

/-- Compare velocities at nearby bases by passing to difference quotients
of fixed nonzero length. -/
private theorem vel_cont (hp : p ∈ S) (v : X) :
    q.Tendsto (Function.uncurry du) (𝓝 (p, v)) (du p v) := by
  intro ε hε
  have cs : ContinuousAt (fun s : ℝ =>
      |s| * (D * ‖v‖^2) + (0 + |s| * (D * ‖v‖^2))) 0 := by fun_prop
  have ct : ContinuousAt (fun s : ℝ => p + s • v) 0 := by fun_prop
  have freq : ∃ᶠ s : ℝ in 𝓝 0, s ≠ 0 :=
    frequently_iff_neBot.mpr (inferInstanceAs ((𝓝[≠] (0 : ℝ)).NeBot))
  obtain ⟨s, hs, hslt, ht⟩ := (freq.and_eventually <|
    (cs.eventually (gt_mem_nhds (a := ε) (by simpa using hε))).and
    (ct.eventually (h.open_.mem_nhds (by simpa using hp)))).exists
  let r (a : X × X) := a.1 + s • a.2
  have cr : Continuous r := by unfold r; fun_prop
  have cm : ContinuousAt (fun a : X × X =>
      |s| * (D * ‖a.2‖^2) + (|s⁻¹| * (mod C D (r a - r (p, v)) + mod C D (a.1 - p)) +
        |s| * (D * ‖v‖^2))) (p, v) := by
    have : Continuous (mod (X := X) C D) := by unfold mod; fun_prop
    fun_prop
  filter_upwards [cm.eventually (ge_mem_nhds (by simpa [mod] using hslt)),
    (continuous_fst.tendsto (p, v)).eventually (h.open_.mem_nhds hp),
    (cr.tendsto (p, v)).eventually (h.open_.mem_nhds ht)] with a ha hpa hra
  refine h.valid.mono ?_ ha
  have dr := h.valid.smul s⁻¹ (h.valid.sub (h.delta ht hra) (h.delta hp hpa))
  rw [sub_sub_sub_comm, smul_sub] at dr
  have dv := h.secant hp ht
  have dv' := h.valid.neg (h.secant hpa (v := a.2) (t := s) hra)
  rw [rise, ite_eq_right hs] at dv dv'
  rw [neg_sub] at dv'
  change q (du a.1 a.2 - s⁻¹ • (u (r a) - u a.1)) _ at dv'
  have co := h.valid.add dv' (h.valid.add dr dv)
  dsimp [tip, r] at co
  rw [sub_add_sub_cancel, sub_add_sub_cancel] at co
  exact co

theorem jets : Jets q S u du where
  mem := h.mem
  mem' _ hp v := ⟨_, h.vel hp v⟩
  cont _ := h.cont
  slope p hp v := by
    intro ε hε
    have cm : ContinuousAt (fun s : Seg X => |s.2.2| * (D * ‖s.2.1‖ ^ 2) + ε/2)
        (p, v, 0) := by fun_prop
    have cf := continuous_fst.tendsto (p, v, (0:ℝ))
    filter_upwards [cm.eventually (ge_mem_nhds (a := ε) (by simpa using half_lt_self hε)),
      cf.eventually (h.open_.mem_nhds hp),
      (tip_tendsto p v).eventually (h.open_.mem_nhds hp),
      (cf.prodMk_nhds (continuous_snd.fst.tendsto _)).eventually
        (h.vel_cont hp v _ (half_pos hε))] with s hs hsp hst hd
    refine h.valid.mono ?_ hs
    change q (du s.1 s.2.1 - _) _ at hd
    have hq := h.valid.add (h.secant hsp (v := s.2.1) (t := s.2.2) hst) hd
    rw [sub_add_sub_cancel] at hq
    exact hq

end Quad

/-- Criterion with external estimates. -/
theorem ev_jets (b : Budget) {q : Hy (Gauge F)} {S : Hy (Set X)}
    {u : Hy (X → F)} {du : Hy (X → X → F)}
    (hq : EvValid q) (hS : Ev (IsOpen S))
    (hm : ∀ p : Hy X, Ev (p ∈ S) → Ev (q.mem (u p)))
    (hd : ∀ p : Hy X, Ev (p ∈ S) → ∀ v : Hy X, du p v ≲g[b, q] ‖v‖)
    (he : ∀ p : Hy X, Ev (p ∈ S) → ∀ (v : Hy X) (t : Hy ℝ), Ev (p + t • v ∈ S) →
      u (p + t • v) - u p - t • du p v ≲g[b, q] ‖t • v‖ * ‖t • v‖) :
    Ev (Jets q S u du) := by
  have mem : Ev (∀ p ∈ S, q.mem (u p)) := ev_forall.mpr fun p => ev_imp.mpr (hm p)
  obtain ⟨C, _, _, hC⟩ := hq.uniform (fun a : X × X => a.1 ∈ S) (Function.uncurry du)
    (fun a => ‖a.2‖) fun _ ha => hd _ ha _
  obtain ⟨D, _, _, hD⟩ := hq.uniform (fun s : Seg X => s.1 ∈ S ∧ tip s ∈ S)
    (fun s => u (tip s) - u s.1 - s.2.2 • du s.1 s.2.1)
    (fun s => ‖s.2.2 • s.2.1‖ * ‖s.2.2 • s.2.1‖) fun _ hs => he _ hs.left _ _ hs.right
  filter_upwards [hq, hS, mem, hC, hD] with i hq hS hm hd he
  refine (Quad.jets (C := C) (D := D)) ⟨hq, hS, hm, fun {p} hp v => ?_, fun {p} hp v t ht => ?_⟩
  · simpa [Function.uncurry] using hd (p, v) hp
  · simpa [tip, abs_mul, sq] using he (p, v, t) ⟨hp, ht⟩

/-! ## First order spacers

For the two Taylor arguments (constructing the splice and differentiating
the correction) we repeatedly compare bounded fields to first order, here
packaged with jet estimates.
-/

structure Spacing (b : Budget) where
  /-- step parameter -/
  t : Hy ℝ
  /-- velocity scale -/
  v : Hy ℝ
  /-- gap scale -/
  a : Hy ℝ
  /-- allowable error -/
  r : Hy ℝ
  vel : t * v ≲[b] a
  sq : a*a ≲[b] r
  thin : r ≲[b] a
  small : a ≲[b] 1

structure Fit (d : Spacing b) (k : ℕ) (f g v : Hy (X → Y)) (x : Hy X) : Prop where
  start : JetAt b k 1 f x
  vel : JetAt b k d.v v x
  err : JetAt b k d.r (fun z => g z - f z - d.t • v z) x

variable {d : Spacing b} {v : Hy (X → Y)}

namespace Fit

theorem of_le (h : Fit d k f g v x) {m : ℕ} (hm : m ≤ k) :
    Fit d m f g v x :=
  ⟨h.start.of_le (.of_forall hm), h.vel.of_le (.of_forall hm),
    h.err.of_le (.of_forall hm)⟩

theorem gap (h : Fit d k f g v x) : JetAt b k d.a (fun z => g z - f z) x := by
  simpa only [sub_add_cancel] using (h.err.mono d.thin).add
    ((h.vel.const_smul (.refl d.t)).mono d.vel)

theorem finish (h : Fit d k f g v x) : JetAt b k 1 g x := by
  simpa only [sub_add_cancel] using (h.gap.mono d.small).add h.start

theorem same (hf : JetAt b k 1 f x) : Fit d k f f (fun _ => 0) x := by
  refine ⟨hf, .zero, ?_⟩
  simp only [sub_self, smul_zero]
  exact .zero

theorem drift (hf : JetAt b k 1 f x) (hv : JetAt b k d.v v x) :
    Fit d k f (fun z => f z + d.t • v z) v x := by
  refine ⟨hf, hv, ?_⟩
  simp only [add_sub_cancel_left, sub_self]
  exact .zero

variable {f' g' v' : Hy (X → Y)}

theorem add (h : Fit d k f g v x) (h' : Fit d k f' g' v' x) :
    Fit d k (fun z => f z + f' z) (fun z => g z + g' z) (fun z => v z + v' z) x := by
  refine ⟨h.start.add h'.start, h.vel.add h'.vel, (h.err.add h'.err).congr ?_⟩
  apply Ev.of_forall
  intro i
  exact Eventually.of_forall fun _ => by
    dsimp only; rw [smul_add, add_sub_add_comm, add_sub_add_comm]

theorem pair {f' g' v' : Hy (X → E)} (h : Fit d k f g v x) (h' : Fit d k f' g' v' x) :
    Fit d k (fun z => (f z, f' z)) (fun z => (g z, g' z)) (fun z => (v z, v' z)) x :=
  ⟨h.start.prodMk h'.start, h.vel.prodMk h'.vel, h.err.prodMk h'.err⟩

theorem congr (h : Fit d k f g v x)
    (hf : Ev (f' =ᶠ[𝓝 x] f)) (hg : Ev (g' =ᶠ[𝓝 x] g)) (hv : Ev (v' =ᶠ[𝓝 x] v)) :
    Fit d k f' g' v' x := by
  refine ⟨h.start.congr hf, h.vel.congr hv, h.err.congr ?_⟩
  filter_upwards [hf, hg, hv] with i hf hg hv
  filter_upwards [hf, hg, hv] with z ef eg ev
  rw [ef, eg, ev]

theorem pi {ι : Type} [Fintype ι] {f g v : Hy (X → ι → Y)}
    (h : ∀ i, Fit d k (fun z => f z i) (fun z => g z i) (fun z => v z i) x) :
    Fit d k f g v x :=
  ⟨.pi fun i => (h i).start, .pi fun i => (h i).vel, .pi fun i => (h i).err⟩

theorem map (h : Fit d k f g v x) (L : Y →L[ℝ] E) :
    Fit d k (fun z => L (f z)) (fun z => L (g z)) (fun z => L (v z)) x := by
  refine ⟨h.start.map L, h.vel.map L, ?_⟩
  simpa only [map_sub, map_smul] using h.err.map L

theorem comp [CompleteSpace E] (h : Fit d k f g v x) {r : Hy (Y → E)}
    (hr : ∀ y : Hy Y, Ev (y ∈ segment ℝ (g x) (f x)) → JetAt b (k+2) 1 r y) :
    Fit d k (fun z => r (f z)) (fun z => r (g z))
      (fun z => fderiv ℝ r (f z) (v z)) x := by
  have o := Osc.of_jet h.start
  have jr := hr _ (.of_forall (right_mem_segment ..))
  have jd := o.into (jr.fderiv.of_le (.of_forall (Nat.le_succ k)))
  refine ⟨o.into (jr.of_le (.of_forall (Nat.le_add_right k 2))),
    (jd.clm_apply h.vel (.const _)).mono (.mul_left (.refl _) (.refl _)), ?_⟩
  simpa only [map_smul] using
    (Osc.of_jet h.finish).taylor o h.gap h.err d.sq hr

end Fit

theorem jet_diff (hf : JetAt b (k+1) A f x) :
    Ev (∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z) :=
  hf.cd.mono fun h => (h.eventually (by simp)).mono fun _ hc =>
    hc.differentiableAt (by simp)

namespace Fit

theorem deriv (h : Fit d (k+1) f g v x) :
    Fit d k (fderiv ℝ f) (fderiv ℝ g) (fderiv ℝ v) x := by
  refine ⟨h.start.fderiv, h.vel.fderiv, h.err.fderiv.congr ?_⟩
  filter_upwards [jet_diff h.start, jet_diff h.finish, jet_diff h.vel] with i hf hg hv
  filter_upwards [hf, hg, hv] with z df dg dv
  change _ = fderiv ℝ (fun y => g y - f y - (d.t • v) y) z
  rw [fderiv_fun_sub (dg.fun_sub df) (dv.const_smul d.t), fderiv_fun_sub dg df,
    fderiv_const_smul dv]

theorem dir (h : Fit d (k+1) f g v x) (w : X) :
    Fit d k (fun z => fderiv ℝ f z w) (fun z => fderiv ℝ g z w)
      (fun z => fderiv ℝ v z w) x :=
  h.deriv.map (ContinuousLinearMap.apply ℝ Y w)

end Fit

/-- Directional derivative in second variable. -/
def d2 (w : X) (f : E × X → Y) (z : E × X) :=
  fderiv ℝ (fun y => f (z.1, y)) z.2 w

theorem d2_eq {z : E × X} {f : E × X → Y}
    (w : X) (hf : DifferentiableAt ℝ f z) :
    d2 w f z = fderiv ℝ f z (0, w) := by
  have dp := (hasFDerivAt_const z.1 z.2 (𝕜 := ℝ)).prodMk (hasFDerivAt_id z.2)
  exact congrArg (fun L : X →L[ℝ] Y => L w) (hf.hasFDerivAt.comp _ dp).fderiv

section

variable {z : Hy (E × X)} {f g v : Hy (E × X → Y)} {w : Hy X}

private theorem d2_ev (hf : JetAt b (k+1) A f z) :
    Ev (d2 w f =ᶠ[𝓝 z] (fun y => fderiv ℝ f y (0, w))) :=
  (jet_diff hf).mono fun h => h.mono fun _ hy => d2_eq _ hy

theorem jet_d2 (hf : JetAt b (k+1) A f z) (w : X) : JetAt b k A (d2 w f) z := by
  have h : JetAt b k A (fun y => fderiv ℝ f y (0, w)) z :=
    hf.fderiv.map (ContinuousLinearMap.apply ℝ Y ((0:E), w))
  exact h.congr (d2_ev hf)

theorem Fit.d2_fit (h : Fit d (k+1) f g v z) (w : X) :
    Fit d k (d2 w f) (d2 w g) (d2 w v) z :=
  (h.dir (0, w)).congr (d2_ev h.start) (d2_ev h.finish) (d2_ev h.vel)

end

open Branching.WJ SmoothBranching.WJ

/-- Spacetime jet for a family of fields. -/
def pj (f : X × V 4 → Y) (z : X × V 4) : Jet2 Y :=
  j2 (fun y => f (z.1, y)) z.2

section
variable {z : Hy (X × V 4)} {f g v : Hy (X × V 4 → Y)}

theorem jet_pj (hf : JetAt b (k+2) A f z) :
    JetAt b k A (pj f) z := by
  have h := hf.of_le (.of_forall (Nat.le_succ (k+1)))
  unfold pj j2 j1
  exact .prodMk
    (.prodMk (h.of_le (.of_forall (Nat.le_succ k)))
      (.pi fun i => jet_d2 h (Pi.single i 1)))
    (.pi fun i => .pi fun j => jet_d2 (jet_d2 hf (Pi.single j 1)) (Pi.single i 1))

theorem Fit.pj_fit (hf : Fit d (k+2) f g v z) :
    Fit d k (pj f) (pj g) (pj v) z := by
  have h := hf.of_le (Nat.le_succ (k+1))
  unfold pj j2 j1
  exact .pair
    (.pair (h.of_le (Nat.le_succ k))
      (.pi fun i => h.d2_fit (Pi.single i 1)))
    (.pi fun i => .pi fun j => (hf.d2_fit (Pi.single j 1)).d2_fit (Pi.single i 1))

end

section
variable {z : Hy (V 4)} {f g v : Hy (V 4 → Y)}

theorem jet_j2 (hf : JetAt b (k+2) A f z) :
    JetAt b k A (j2 f) z := by
  have h := hf.of_le (.of_forall (Nat.le_succ (k+1)))
  unfold j2 j1
  exact .prodMk
    (.prodMk (h.of_le (.of_forall (Nat.le_succ k)))
      (.pi fun i => h.pd i))
    (.pi fun i => .pi fun j => (hf.pd j).pd i)

theorem Fit.j2_fit (hf : Fit d (k+2) f g v z) :
    Fit d k (j2 f) (j2 g) (j2 v) z := by
  have h := hf.of_le (Nat.le_succ (k+1))
  unfold j2 j1
  exact .pair
    (.pair (h.of_le (Nat.le_succ k))
      (.pi fun i => h.dir (Pi.single i 1)))
    (.pi fun i => .pi fun j => (hf.dir (Pi.single j 1)).dir (Pi.single i 1))

end

/-- Derivative channel selected from joint field. -/
def velocity (f : X × E → Y) (p v : X) (x : E) :=
  fderiv ℝ f (p, x) (v, 0)

section
variable {f : Hy (X × E → Y)} {p w : Hy X} {y : Hy E}

theorem jet_slice (hf : JetAt b k A f (p, y)) :
    JetAt b k A (fun z => f (p, z)) y :=
  (Osc.const.pair Osc.id).into hf

theorem jet_velocity (hf : JetAt b (k+1) A f (p, y)) (hw : ‖w‖ ≲[b] B) :
    JetAt b k (B*A) (velocity f p w) y := by
  exact (jet_slice hf.fderiv).clm_apply_const (by simpa using hw)

theorem fit_velocity [CompleteSpace Y] (hw : ‖w‖ ≲[b] d.v)
    (hf : ∀ q : Hy X, Ev (q ∈ segment ℝ (p + d.t • w) p) → JetAt b (k+2) 1 f (q, y)) :
    Fit d k (fun z => f (p, z)) (fun z => f (p + d.t • w, z)) (velocity f p w) y := by
  have h := (hf _ (.of_forall (right_mem_segment ..))).of_le
    (.of_forall (Nat.le_succ (k+1)))
  refine ⟨(jet_slice h).of_le (.of_forall (Nat.le_succ k)), ?_, ?_⟩
  · simpa only [mul_one] using jet_velocity h hw
  have dif (z : E) [UIdx] :
      (p + d.t • w, z) - (p, z) = d.t • (w, (0:E)) :=
    Prod.ext (add_sub_cancel_left ..) ((sub_self _).trans (smul_zero _).symm)
  unfold velocity
  simp only [← map_smul]
  apply (Osc.const.pair Osc.id).taylor (Osc.const.pair Osc.id) _ _ d.sq
  · intro v hv
    have both : Ev (v.1 ∈ segment ℝ (p + d.t • w) p ∧ v.2 ∈ ({y} : Set E)) :=
      hv.mono fun h => ((convex_segment (𝕜 := ℝ) (p + d.t • w) p).prod (convex_singleton y)).segment_subset
        (x := (p + d.t • w, y)) (y := (p, y))
        ⟨left_mem_segment .., rfl⟩ ⟨right_mem_segment .., rfl⟩ h
    exact (hf _ both.left).congr_point (both.mono fun h =>
      Prod.ext rfl (mem_singleton_iff.mp h.2).symm)
  · simp only [dif]
    exact ((JetAt.const (c := (w, (0:E))) (by simpa using hw)).const_smul
      (.refl d.t)).mono d.vel
  · simp only [dif, sub_self]
    exact .zero

end

/-- Spacing for differentiation of a jointly bounded family. -/
def Spacing.move (b : Budget) (t : Hy ℝ) (w : Hy X) (h : ‖t • w‖ ≲[b] 1) : Spacing b where
  t := t
  v := ‖w‖
  a := ‖t • w‖
  r := ‖t • w‖ * ‖t • w‖
  vel := by
    simp only [norm_smul, Real.norm_eq_abs]
    exact (b.of_bound (abs_same t).2).mul (.refl _)
  sq := .refl _
  thin := .mul_right (.refl _) h
  small := h

/-- Infinitely smooth functions at a bounded argument cost only a standard
factor on every standard jet. -/
theorem segment_jet [ProperSpace X] {f : X → Y} (hf : ContDiff ℝ ∞ f)
    {z : Hy X} (hx : ‖x‖ ≲[Budget.base] 1) (hz : ‖z‖ ≲[Budget.base] 1)
    (p : Hy X) (hp : Ev (p ∈ segment ℝ x z)) : JetAt b k 1 f p := by
  obtain ⟨C, _, hC⟩ := Budget.bound_base.mp (hx.max hz)
  refine JetAt.of_compact (isCompact_closedBall 0 C) (fun _ _ =>
    (contDiff_infty.mp hf k).contDiffAt) ?_
  filter_upwards [hp, hC] with i hp hC
  rw [abs_one, mul_one] at hC
  have hs := max_le_iff.mp ((le_abs_self _).trans hC)
  exact (convex_closedBall _ _).segment_subset (mem_closedBall_zero_iff.mpr hs.1)
    (mem_closedBall_zero_iff.mpr hs.2) hp

/-! ## Velocity of a spacetime jet -/

section

variable {f : X × E → Y} {z : X × E} {n : ℕ∞ω}

private theorem d2_germ (w : E) (hf : ContDiffAt ℝ 1 f z) :
    d2 w f =ᶠ[𝓝 z] (fun a => fderiv ℝ f a (0, w)) :=
  (hf.eventually (by simp)).mono fun _ h => d2_eq w (h.differentiableAt one_ne_zero)

theorem d2_cd (w : E) (hf : ContDiffAt ℝ (n+1) f z) :
    ContDiffAt ℝ n (d2 w f) z :=
  ((hf.fderiv_right le_rfl).clm_apply contDiffAt_const).congr_of_eventuallyEq
    (d2_germ w (hf.of_le le_add_self))

private theorem deriv_slot {f : X → Y} {p : X}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) p) (v w : X) :
    fderiv ℝ (fun x => fderiv ℝ f x w) p v = fderiv ℝ (fderiv ℝ f) p v w := by
  have e := (((ContinuousLinearMap.apply ℝ Y w).hasFDerivAt.comp p
    hf.hasFDerivAt)).fderiv
  exact congrArg (fun L : X →L[ℝ] Y => L v) e

theorem velocity_d2 {p : X} {y : E} (hf : ContDiffAt ℝ 2 f (p, y))
    (v : X) (w : E) :
    velocity (d2 w f) p v y = fderiv ℝ (velocity f p v) y w := by
  let g (z : X × E) := fderiv ℝ f z (v, 0)
  have ds := (hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have dg : DifferentiableAt ℝ g (p, y) := ds.clm_apply (differentiableAt_const _)
  change fderiv ℝ (d2 w f) (p, y) (v, 0) = d2 w g (p, y)
  rw [(d2_germ w (hf.of_le (by decide))).fderiv_eq, d2_eq w dg]
  dsimp only [g]
  rw [deriv_slot ds, deriv_slot ds]
  exact (hf.isSymmSndFDerivAt (by simp)).eq _ _

end

/-- Differentiability plus specified directional derivative. -/
structure Push (p v : X) (f : X → Y) (a : Y) : Prop where
  dif : DifferentiableAt ℝ f p
  val : fderiv ℝ f p v = a

section

variable {p v : X} {f : X → Y} {a : Y}

theorem Push.pair {g : X → E} {c : E}
    (h : Push p v f a) (g' : Push p v g c) :
    Push p v (fun z => (f z, g z)) (a, c) := by
  refine ⟨h.dif.prodMk g'.dif, ?_⟩
  rw [(h.dif.hasFDerivAt.prodMk g'.dif.hasFDerivAt).fderiv, ← h.val, ← g'.val]
  rfl

theorem Push.pi {ι : Type} [Fintype ι] {f : X → ι → Y} {a : ι → Y}
    (h : ∀ i, Push p v (fun z => f z i) (a i)) : Push p v f a := by
  have hd : DifferentiableAt ℝ f p := differentiableAt_pi.mpr fun i => (h i).dif
  refine ⟨hd, funext fun i => ?_⟩
  rw [← (h i).val, fderiv_apply hd]
  rfl

theorem Push.comp {g : Y → E} (h : Push p v f a) (hg : DifferentiableAt ℝ g (f p)) :
    Push p v (fun z => g (f z)) (fderiv ℝ g (f p) a) := by
  refine ⟨hg.comp p h.dif, ?_⟩
  rw [fderiv_fun_comp p hg h.dif, ← h.val]
  rfl

end

theorem push_d2 {f : X × E → Y} {p : X} {y : E}
    (hf : ContDiffAt ℝ 2 f (p, y)) (v : X) (w : E) :
    Push (p, y) (v, 0) (d2 w f) (fderiv ℝ (velocity f p v) y w) :=
  ⟨(d2_cd (n := 1) w hf).differentiableAt one_ne_zero, velocity_d2 hf v w⟩

theorem push_d22 {f : X × E → Y} {p : X} {y : E}
    (hf : ContDiffAt ℝ 3 f (p, y)) (v : X) (w a : E) :
    Push (p, y) (v, 0) (d2 w (d2 a f))
      (fderiv ℝ (fun z => fderiv ℝ (velocity f p v) z a) y w) := by
  have e : velocity (d2 a f) p v =ᶠ[𝓝 y] (fun z => fderiv ℝ (velocity f p v) z a) :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id |>.eventually
      (hf.eventually (by decide))).mono fun _ hz => velocity_d2 (hz.of_le (by decide)) v a
  rw [← e.fderiv_eq]
  exact push_d2 (d2_cd (n := 2) a hf) v w

theorem push_pj {p : X} {x : V 4} {f : X × V 4 → Y}
    (hf : ContDiffAt ℝ 3 f (p, x)) (v : X) :
    Push (p, x) (v, 0) (pj f) (j2 (velocity f p v) x) := by
  unfold pj j2 j1
  exact .pair
    (.pair ⟨hf.differentiableAt (by decide), rfl⟩
      (.pi fun i => push_d2 (hf.of_le (by decide)) v (Pi.single i 1)))
    (.pi fun i => .pi fun j => push_d22 hf v (Pi.single i 1) (Pi.single j 1))

end Fill
end

/-!
## Velocity from joint regularity

For a parameterized field, prove Laser path jet conditions automatically
when we have two orders of breathing room on joint (parameter and space)
regularity. Also give external estimates for velocities and quadratic
errors.
-/

section
namespace Fill
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Filter Set Branching.Ultra SmoothBranching.Ultra Branching.Ground SmoothBranching.Ground
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {P X Y Z : Type}
variable [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-! ## Ordinary field derivatives -/

section Diff

variable {f : P → Y} {g : P → Z} {p v : P} {a : Y} {c : Z}

theorem Push.const (b : Y) : Push p v (fun _ => b) 0 :=
  ⟨differentiableAt_const _, by rw [fderiv_fun_const]; rfl⟩

theorem Push.congr {g : P → Y} (h : Push p v f a) (e : g =ᶠ[𝓝 p] f) :
    Push p v g a :=
  ⟨h.dif.congr_of_eventuallyEq e, by rw [e.fderiv_eq, h.val]⟩

theorem Push.add {g : P → Y} {c : Y} (hf : Push p v f a) (hg : Push p v g c) :
    Push p v (fun x => f x + g x) (a+c) :=
  ⟨hf.dif.add hg.dif, by rw [fderiv_fun_add hf.dif hg.dif, ← hf.val, ← hg.val]; rfl⟩

theorem Push.map (hf : Push p v f a) (L : Y →L[ℝ] Z) :
    Push p v (fun x => L (f x)) (L a) := by
  simpa only [L.fderiv] using hf.comp L.differentiableAt

theorem Push.restrict_left {x : X} {f : P × X → Y}
    (hf : Push (p,x) (v,0) f a) : Push p v (fun q => f (q,x)) a :=
  let hp := (hasFDerivAt_id p (𝕜 := ℝ)).prodMk (hasFDerivAt_const x p)
  hf.val ▸ (show Push p v (fun q => (id q,x)) (v,0) from
    ⟨hp.differentiableAt, by rw [hp.fderiv]; rfl⟩).comp hf.dif
/-- Partial derivative in path parameters only, pointwise. -/
def dv {A : Type} (f : P → A → Y) (p v : P) (x : A) :=
  fderiv ℝ (fun q => f q x) p v

/-- Partial derivative of a family of spacetime fields, pointwise. -/
def gdv (u : P → Ground Y) (p v : P) : Ground Y :=
  fun t x => fderiv ℝ (fun q => u q t x) p v

variable {u : P → Ground Y}

theorem gdv_uncurry : (gdv u p v).uncurry = dv (fun q => (u q).uncurry) p v := rfl

theorem dv_eq {f : P → X → Y} {x : X}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (p,x)) :
    dv f p v x = velocity (Function.uncurry f) p v x :=
  (Push.restrict_left ⟨hf,rfl⟩).val

theorem dv_germ {f : P → X → Y} {x : X}
    (hf : ContDiffAt ℝ 1 (Function.uncurry f) (p,x)) :
    dv f p v =ᶠ[𝓝 x] velocity (Function.uncurry f) p v :=
  ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (hf.eventually (by decide))).mono
    fun _ hy => dv_eq (hy.differentiableAt one_ne_zero)

def spread (u : P → Ground Y) : P × V 4 → Y := Function.uncurry (fun q => (u q).uncurry)

variable {x : V 4}

theorem spread_push (h : DifferentiableAt ℝ (spread u) (p,x)) :
    Push p v (fun q => (u q).uncurry x) ((gdv u p v).uncurry x) := by
  unfold spread at h
  rw [gdv_uncurry, dv_eq h]
  exact Push.restrict_left ⟨h,rfl⟩

/-- Differentiate the spacetime 2-jet. -/
theorem spread_push_j2 (h : ContDiffAt ℝ 3 (spread u) (p,x)) :
    Push p v (fun q => (u q).j2.uncurry x) ((gdv u p v).j2.uncurry x) := by
  unfold spread at h
  simp only [uncurry_j2]
  rw [gdv_uncurry, WJ.j2_congr (dv_germ (h.of_le (by decide)))]
  exact (push_pj h v).restrict_left

theorem spread_push_j1 (h : ContDiffAt ℝ 3 (spread u) (p,x)) :
    Push p v (fun q => (u q).j1.uncurry x) ((gdv u p v).j1.uncurry x) :=
  (spread_push_j2 h).map (ContinuousLinearMap.fst ..)

end Diff

/-! ## Velocity estimates -/

variable {b : Budget} {k : ℕ}
variable {f : Hy (P → X → Y)} {p v : Hy P} {x : Hy X} {A B : Hy ℝ}

theorem jet_dv (hf : JetAt b (k+1) A (Function.uncurry f) (p,x))
    (hv : ‖v‖ ≲[b] B) : JetAt b k (B*A) (dv f p v) x :=
  (jet_velocity hf hv).congr <|
    hf.cd.mono fun hc => dv_germ (hc.of_le (by simp))

theorem fit_dv [CompleteSpace Y] {d : Spacing b} (hv : ‖v‖ ≲[b] d.v)
    (hf : ∀ q : Hy P, Ev (q ∈ segment ℝ (p + d.t • v) p) →
      JetAt b (k+2) 1 (Function.uncurry f) (q,x)) :
    Fit d k (f p) (f (p + d.t • v)) (dv f p v) x :=
  (fit_velocity hv hf).congr (.of_forall .rfl) (.of_forall .rfl) <|
    (hf _ (.of_forall (right_mem_segment ..))).cd.mono fun hc =>
      dv_germ (hc.of_le (by exact_mod_cast (Nat.succ_pos _)))

theorem gb_dv (hf : ∀ x : Hy X, JetAt b (k+1) A (Function.uncurry f) (p,x))
    (hv : ‖v‖ ≲[b] B) :
    dv f p v ≲g[b, Gauge.ofNorm.cube k univ] B*A :=
  .cube_univ_of_jet fun x => jet_dv (hf x) hv

theorem gb_gdv {u : Hy (P → Ground Y)}
    (h : ∀ x : Hy (V 4), JetAt b (k+1) A (spread u) (p,x)) (hv : ‖v‖ ≲[b] B) :
    gdv u p v ≲g[b, Iso k univ] B*A := by
  unfold spread at h
  exact .iso_univ_of_jet fun x => jet_dv (h x) hv

/-! ## Jets criterion for paths -/

variable {G : Type} [AddCommGroup G] [Module ℝ G]

/-- External bounds on paths and their proposed velocities, including a
quadratic Taylor estimate yielding genuine differentiability. -/
structure Rides (b : Budget) (q : Hy (Gauge G)) (r : ℝ)
    (g : Hy (P → G)) (dg : Hy (P → P → G)) : Prop where
  val (p : Hy P) (hp : Ev (‖p‖ < r)) : g p ≲g[b, q] 1
  vel (p : Hy P) (hp : Ev (‖p‖ < r)) (v : Hy P) : dg p v ≲g[b, q] ‖v‖
  err (p : Hy P) (hp : Ev (‖p‖ < r)) (v : Hy P) (t : Hy ℝ) (ht : Ev (‖p+t • v‖ < r)) :
    g (p+t • v) - g p - t • dg p v ≲g[b, q] ‖t • v‖ * ‖t • v‖

variable {q : Hy (Gauge G)} {r : ℝ} {g : Hy (P → G)} {dg : Hy (P → P → G)}

theorem disc_line (hp : Ev (‖p‖ < r)) {a : Hy P} (ha : Ev (‖a‖ < r))
    {z : Hy P} (hz : Ev (z ∈ segment ℝ p a)) : Ev (‖z‖ < r) := by
  filter_upwards [hp,ha,hz] with i hp ha hz
  exact mem_ball_zero_iff.mp ((convex_ball ..).segment_subset (mem_ball_zero_iff.mpr hp)
    (mem_ball_zero_iff.mpr ha) hz)

theorem disc_step {t : Hy ℝ} (hp : Ev (‖p‖ < r))
    (ht : Ev (‖p + t • v‖ < r)) : ‖t • v‖ ≲[b] 1 := by
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) (.const (r+r))
  filter_upwards [hp,ht] with i hp ht
  calc
    _ = ‖p + t • v - p‖ := by rw [add_sub_cancel_left]
    _ ≤ _ := (norm_sub_le ..).trans (add_le_add ht.le hp.le)

namespace Rides

theorem jets (h : Rides b q r g dg) (hq : EvValid q) :
    Ev (Jets q (Metric.ball 0 r) g dg) :=
  ev_jets b hq (.of_forall Metric.isOpen_ball)
    (fun p hp => (h.val p (hp.mono mem_ball_zero_iff.mp)).mem)
    (fun p hp => h.vel p (hp.mono mem_ball_zero_iff.mp))
    (fun p hp v t ht => h.err p (hp.mono mem_ball_zero_iff.mp) v t
      (ht.mono mem_ball_zero_iff.mp))

theorem of_joint [CompleteSpace Y]
    (h : ∀ p : Hy P, Ev (‖p‖ < r) → ∀ x : Hy X, JetAt b (k+2) 1 (Function.uncurry f) (p,x)) :
    Rides b (Gauge.ofNorm.cube k univ) r f (dv f) where
  val p hp := .cube_univ_of_jet fun x =>
    (jet_slice (h p hp x)).of_le (.of_forall (Nat.le_add_right ..))
  vel p hp v := .cube_univ_of_jet fun x => by
    simpa only [mul_one] using jet_dv
      ((h p hp x).of_le (.of_forall (Nat.le_succ _))) (.refl ‖v‖)
  err p hp v t ht := .cube_univ_of_jet fun x =>
    (fit_dv (d := Spacing.move b t v (disc_step hp ht)) (.refl ‖v‖)
      fun z hz => h z (disc_line ht hp hz) x).err

theorem of_spread [CompleteSpace Y] {u : Hy (P → Ground Y)}
    (h : ∀ p : Hy P, Ev (‖p‖ < r) → ∀ x : Hy (V 4), JetAt b (k+2) 1 (spread u) (p,x)) :
    Rides b (Iso k univ) r u (gdv u) := by
  unfold spread at h
  have j := of_joint h
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨s,hs,hb⟩ := j.val p hp
    exact ⟨s,hs,hb⟩
  · intro p hp v
    obtain ⟨s,hs,hb⟩ := j.vel p hp v
    exact ⟨s,hs,hb⟩
  · intro p hp v t ht
    obtain ⟨s,hs,hb⟩ := j.err p hp v t ht
    exact ⟨s,hs,hb⟩

end Rides

theorem ev_jets_cube [CompleteSpace Y]
    (h : ∀ p : Hy P, Ev (‖p‖ < r) → ∀ x : Hy X, JetAt b (k+2) 1 (Function.uncurry f) (p,x)) :
    Ev (Jets (Gauge.ofNorm.cube k univ) (Metric.ball 0 r) f (dv f)) :=
  (Rides.of_joint h).jets (Gauge.ofNorm_valid.cube ..).evValid

theorem ev_jets_iso [CompleteSpace Y] {u : Hy (P → Ground Y)}
    (h : ∀ p : Hy P, Ev (‖p‖ < r) → ∀ x : Hy (V 4), JetAt b (k+2) 1 (spread u) (p,x)) :
    Ev (Jets (Iso k univ) (Metric.ball 0 r) u (gdv u)) :=
  (Rides.of_spread h).jets Iso_valid.evValid

end Fill
end

namespace Jets
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Jets

open Filter Set Branching.Ground SmoothBranching.Ground
open scoped Topology SmoothBranching.FastInstances

/-! ## Combining paths -/

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {q : Gauge E} {q' : Gauge F} {S : Set P} {u v : P → E} {du dv : P → P → E}

theorem map_gauge (h : Jets q S u du) (L : E →ₗ[ℝ] F)
    {C : ℝ} (hc : 0 < C) (hl : ∀ {x r}, q x r → q' (L x) (r*C)) :
    Jets q' S (fun p => L (u p)) (fun p w => L (du p w)) where
  mem p hp := let ⟨_,hx⟩ := h.mem p hp; ⟨_,hl hx⟩
  mem' p hp w := let ⟨_,hx⟩ := h.mem' p hp w; ⟨_,hl hx⟩
  cont p hp ε he := (h.cont p hp _ (div_pos he hc)).mono fun _ hx => by
    simpa only [map_sub, div_mul_cancel₀ _ hc.ne'] using hl hx
  slope p hp w ε he := (h.slope p hp w _ (div_pos he hc)).mono fun s hx => by
    have hh := hl hx
    rw [map_sub, div_mul_cancel₀ _ hc.ne', rise] at hh
    rw [rise]
    by_cases e : s.2.2 = 0
    · rwa [ite_eq_left e] at hh ⊢
    rw [ite_eq_right e, map_smul, map_sub] at hh
    rwa [ite_eq_right e]

theorem mono_gauge {p : Gauge E} (h : Jets q S u du) (hle : ∀ {x r}, q x r → p x r) :
    Jets p S u du :=
  h.map_gauge LinearMap.id one_pos fun hx => by rw [mul_one]; exact hle hx

theorem add_gauge (hu : Jets q S u du) (hv : Jets q S v dv) (hq : q.Valid) :
    Jets q S (fun p => u p + v p) (fun p w => du p w + dv p w) where
  mem _ hp := hq.add_mem (hu.mem _ hp) (hv.mem _ hp)
  mem' _ hp w := hq.add_mem (hu.mem' _ hp w) (hv.mem' _ hp w)
  cont p hp ε he := by
    filter_upwards [hu.cont p hp _ (half_pos he), hv.cont p hp _ (half_pos he)] with _ hx hy
    simpa only [sub_add_sub_comm, add_halves] using hq.add hx hy
  slope p hp w ε he := by
    filter_upwards [hu.slope p hp w _ (half_pos he), hv.slope p hp w _ (half_pos he)]
      with s hx hy
    have h := hq.add hx hy
    rw [sub_add_sub_comm, add_halves, rise, rise] at h
    rw [rise]
    by_cases e : s.2.2 = 0
    · rw [ite_eq_left e, ite_eq_left e] at h
      rwa [ite_eq_left e]
    rw [ite_eq_right e, ite_eq_right e, ← smul_add, sub_add_sub_comm] at h
    rwa [ite_eq_right e]

theorem congr_path (hu : Jets q S u du) (hs : IsOpen S)
    (hv : EqOn v u S) (hd : EqOn dv du S) : Jets q S v dv where
  mem _ hp := by rw [hv hp]; exact hu.mem _ hp
  mem' _ hp w := by rw [hd hp]; exact hu.mem' _ hp w
  cont p hp ε he := by
    filter_upwards [hs.eventually_mem hp, hu.cont p hp ε he] with _ hx hy
    rwa [hv hx, hv hp]
  slope p hp w ε he := by
    have hb := hs.eventually_mem hp
    filter_upwards [(continuous_fst.tendsto (p,w,(0:ℝ))).eventually hb,
      (tip_tendsto p w).eventually hb, hu.slope p hp w ε he] with s hx ht hy
    rw [rise] at hy
    rwa [rise, hd hx, hd hp, hv ht, hv hx]

end Jets

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser
