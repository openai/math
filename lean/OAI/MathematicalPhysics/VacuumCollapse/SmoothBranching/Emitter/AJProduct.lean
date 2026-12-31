module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.AJInput
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Growth rate of a product

Auxiliary linear dynamics for Ih3: norm exponents for the derivative restricted
to a converging family of contact planes. We also supply the expanding cone
used in Ih1 (see `Avoid.Defs`).

* `Emitter.AJ.Cascade.log_rate`
* `Emitter.AJ.Cascade.precision`
* `Emitter.Grows.hasExpandingCone`

For the cone argument we use a signed Lyapunov function. Also here: the
quantitative gapped cone bound needed for precision log readout.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter

set_option autoImplicit false

noncomputable section
open Filter Set Topology
open scoped Asymptotics FastInstances FastInstances.Normed

open scoped RealArith

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {A : X →L[ℝ] X} {S : Submodule ℝ X} {r : ℝ}

namespace AJ

section Margin

variable [FiniteDimensional ℝ X]
variable {T : Type*} [TopologicalSpace T]

/-- Coercivity with penalty, by strict positivity on a unit kernel. -/
public lemma margin_penalty (f g : T → X → ℝ) (a : T)
    (cf : Continuous (fun p : T × X => f p.1 p.2))
    (cg : Continuous (fun p : T × X => g p.1 p.2))
    (sf : ∀ b x r, 0 ≤ r → f b (r • x) = r * f b x)
    (sg : ∀ b x r, 0 ≤ r → g b (r • x) = r * g b x)
    (ng : ∀ b x, 0 ≤ g b x)
    (pos : ∀ x, x ≠ 0 → g a x = 0 → 0 < f a x) :
    ∃ M > 0, ∃ c > 0, ∀ᶠ b in 𝓝 a, ∀ x, c * ‖x‖ ≤ f b x + M * g b x := by
  let U (M : Ioi (0 : ℝ)) := {p : T × X | M.val⁻¹ < f p.1 p.2 + M.val * g p.1 p.2}
  have op M : IsOpen (U M) :=
    isOpen_lt continuous_const (cf.add (continuous_const.mul cg))
  have mono : Monotone U := by
    intro M N h p hp
    change M.val⁻¹ < _ at hp
    change N.val⁻¹ < _
    exact lt_of_le_of_lt (inv_anti₀ M.property h)
      (lt_of_lt_of_le hp (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (ng ..))))
  have cov : {a} ×ˢ Metric.sphere 0 1 ⊆ ⋃ M, U M := by
    rintro ⟨b, x⟩ ⟨hb, hx⟩
    have hb : b = a := hb
    subst b
    have hn : x ≠ 0 := norm_pos_iff.mp (by
      rw [mem_sphere_zero_iff_norm.mp hx]; exact zero_lt_one)
    have ev : ∀ᶠ M in atTop, M⁻¹ < f a x + M * g a x := by
      rcases (ng a x).eq_or_lt with h | h
      · simpa only [← h, mul_zero, add_zero] using
          tendsto_inv_atTop_zero.eventually (gt_mem_nhds (pos _ hn h.symm))
      have hg := tendsto_atTop_add_const_left _ (f a x) (tendsto_id.atTop_mul_const h)
      filter_upwards [hg.eventually (eventually_gt_atTop 1),
        tendsto_inv_atTop_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))]
        with M hM h'
      exact lt_trans h' hM
    obtain ⟨M, h, hm⟩ := (ev.and (eventually_gt_atTop 0)).exists
    exact mem_iUnion.mpr ⟨⟨M, hm⟩, h⟩
  have sa : IsCompact ({a} : Set T) := isCompact_singleton
  have ks := isCompact_sphere (0 : X) 1
  obtain ⟨M, hM⟩ := (sa.prod ks).elim_directed_cover U op cov mono.directed_le
  obtain ⟨u, v, ou, -, au, sv, uv⟩ := generalized_tube_lemma sa ks (op M) hM
  refine ⟨M, M.property, _, inv_pos.mpr M.property, ?_⟩
  filter_upwards [ou.mem_nhds (au (mem_singleton _))] with b hb x
  by_cases hx : x = 0
  · subst x
    have h : f b 0 = 0 := by simpa using sf b 0 0 le_rfl
    rw [norm_zero, mul_zero, h, zero_add]
    exact mul_nonneg (show 0 < M.val from M.property).le (ng ..)
  have hn := norm_pos_iff.mpr hx
  have hi := inv_pos.mpr hn
  have hy : ‖x‖⁻¹ • x ∈ Metric.sphere 0 1 := mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul_of_nonneg hi.le, inv_mul_cancel₀ hn.ne'])
  have h : M.val⁻¹ < f b (‖x‖⁻¹ • x) + M.val * g b (‖x‖⁻¹ • x) :=
    @uv (b, ‖x‖⁻¹ • x) ⟨hb, sv hy⟩
  rw [sf _ _ _ hi.le, sg _ _ _ hi.le, mul_left_comm M.val, ← mul_add] at h
  rw [mul_comm]
  exact (le_inv_mul_iff₀ hn).mp h.le

lemma margin (f : T → X → ℝ) (a : T)
    (cf : Continuous (fun p : T × X => f p.1 p.2))
    (sf : ∀ b x r, 0 ≤ r → f b (r • x) = r * f b x)
    (pos : ∀ x, x ≠ 0 → 0 < f a x) :
    ∃ c > 0, ∀ᶠ b in 𝓝 a, ∀ x, c * ‖x‖ ≤ f b x := by
  obtain ⟨M, -, c, hc, ev⟩ := margin_penalty f (fun _ _ => 0) a cf continuous_const
    sf (fun _ _ r _ => (mul_zero r).symm) (fun _ _ => le_rfl) (fun x hx _ => pos x hx)
  exact ⟨c, hc, by simpa only [mul_zero, add_zero] using ev⟩

end Margin

/-!
## Signed Lyapunov function for generic rates

Outside finitely many rates the Lyapunov equation on bilinear forms is
invertible. Using a positive definite forcing and taking a signed square root,
make a continuous degree-one function `f` satisfying

    r * f x < f (A x)

strictly away from zero. In particular its positivity cone is robustly invariant.
-/

def root (u : ℝ) := Real.sqrt u - Real.sqrt (-u)

lemma root_scale (u : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    root (c ^ 2 * u) = c * root u := by
  rw [root, ← mul_neg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hc, root, mul_sub]

lemma root_strictMono : StrictMono root := by
  intro u v h
  unfold root
  have h' := neg_lt_neg h
  rcases le_total 0 u with hu | hu
  · rarith [Real.sqrt_lt_sqrt hu h, Real.sqrt_le_sqrt h'.le]
  rcases le_or_gt v 0 with hv | hv
  · rarith [Real.sqrt_le_sqrt h.le, Real.sqrt_lt_sqrt (neg_nonneg.mpr hv) h']
  rarith [Real.sqrt_eq_zero_of_nonpos hu, Real.sqrt_pos.mpr hv, Real.sqrt_le_sqrt h'.le]

structure Lyap (A : X →L[ℝ] X) (r : ℝ) (f : X → ℝ) : Prop where
  pos : 0 < r
  cont : Continuous f
  hom (x : X) {c : ℝ} (hc : 0 ≤ c) : f (c • x) = c * f x
  gain (x) : x ≠ 0 → r * f x < f (A x)

lemma positive_form [FiniteDimensional ℝ X] :
    ∃ B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ, ∀ x, x ≠ 0 → 0 < B x x := by
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ X))
  let e : X ≃ₗ[ℝ] E := LinearEquiv.ofFinrankEq _ _ finrank_euclideanSpace_fin.symm
  refine ⟨(innerₗ E).compl₁₂ e.toLinearMap e.toLinearMap, fun x hx => ?_⟩
  change 0 < inner ℝ (e x) (e x)
  exact real_inner_self_pos.mpr ((map_ne_zero_iff _ e.injective).mpr hx)

lemma regular_exists {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (F : Module.End ℝ V) (P : V) {a b : ℝ} (ha : 0 ≤ a) (h : a < b) :
    ∃ r ∈ Ioo a b, ∃ B, r ^ 2 • B - F B = -P := by
  have sp := (Module.End.finite_spectrum F).image Real.sqrt
  obtain ⟨r, hr, hn⟩ := ((Ioo_infinite h).sdiff sp).nonempty
  have rp := ha.trans_lt hr.1
  have ns : r ^ 2 ∉ spectrum ℝ F := fun h => hn ⟨_, h, Real.sqrt_sq rp.le⟩
  have surj := ((Module.End.isUnit_iff _).mp (spectrum.notMem_iff.mp ns)).2
  exact ⟨r, hr, surj (-P)⟩

lemma lyap_exists [FiniteDimensional ℝ X] (A : X →L[ℝ] X)
    {a b : ℝ} (ha : 0 ≤ a) (h : a < b) :
    ∃ r ∈ Ioo a b, ∃ f, Lyap A r f := by
  let F : Module.End ℝ (X →ₗ[ℝ] X →ₗ[ℝ] ℝ) :=
    { toFun := fun B => B.compl₁₂ A.toLinearMap A.toLinearMap
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
  obtain ⟨P, hP⟩ := positive_form (X := X)
  obtain ⟨r, hr, B, hB⟩ := regular_exists (V := X →ₗ[ℝ] X →ₗ[ℝ] ℝ) F P ha h
  have rp := ha.trans_lt hr.1
  have cb : Continuous (fun x => B x x) := by
    let C : X →ₗ[ℝ] X →L[ℝ] ℝ := LinearMap.toContinuousLinearMap.toLinearMap.comp B
    exact C.continuous_of_finiteDimensional.clm_apply continuous_id
  refine ⟨r, hr, fun x => root (B x x), rp, cb.sqrt.sub cb.neg.sqrt, ?_, ?_⟩
  · intro x c hc
    rw [← root_scale _ hc, map_smul B, LinearMap.smul_apply, map_smul, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, sq]
  · intro x hx
    rw [← root_scale _ rp.le]
    apply root_strictMono
    have hh : r ^ 2 * B x x - B (A x) (A x) = -P x x :=
      LinearMap.congr_fun (LinearMap.congr_fun hB x) x
    rarith [hh, hP x hx]

variable {f : X → ℝ}

lemma Lyap.zero (h : Lyap A r f) : f 0 = 0 := by
  simpa only [zero_smul, zero_mul] using h.hom 0 (show (0 : ℝ) ≤ 0 from le_rfl)

variable [FiniteDimensional ℝ X]

lemma Lyap.bound (h : Lyap A r f) : ∃ B > 0, ∀ x, |f x| ≤ B * ‖x‖ := by
  obtain ⟨B, hB, c, hc, ev⟩ := margin_penalty (fun _ x => -|f x|) (fun _ x => ‖x‖) ()
    (h.cont.comp continuous_snd).abs.neg continuous_snd.norm
    (fun _ x s hs => by rw [h.hom x hs, abs_mul, abs_of_nonneg hs, mul_neg])
    (fun _ x _ hs => norm_smul_of_nonneg hs x)
    (fun _ _ => norm_nonneg _) (fun _ hx hz => False.elim (hx (norm_eq_zero.mp hz)))
  refine ⟨B, hB, fun x => ?_⟩
  rarith [ev.self_of_nhds x, hc * norm_nonneg x]

lemma Lyap.step (h : Lyap A r f) :
    ∃ c > 0, ∀ᶠ B in 𝓝 A, ∀ x, c * ‖x‖ ≤ f (B x) - r * f x :=
  margin _ _
    ((h.cont.comp (continuous_fst.clm_apply continuous_snd)).sub
      (continuous_const.mul (h.cont.comp continuous_snd)))
    (fun B x s hs => by rw [map_smul, h.hom _ hs, h.hom _ hs]; rarith)
    (fun x hx => sub_pos.mpr (h.gain x hx))

lemma Lyap.power (h : Lyap A r f) (x : X) (n : ℕ) :
    r ^ n * f x ≤ f ((A ^ n) x) := by
  induction n with
  | zero => rw [pow_zero, one_mul, pow_zero, one_apply_eq_self]
  | succ n ih =>
    obtain ⟨c, hc, s⟩ := h.step
    rw [pow_succ' r, pow_succ' A, mul_apply_eq_comp]
    rarith [ih * h.pos, s.self_of_nhds ((A ^ n) x), hc * norm_nonneg ((A ^ n) x)]

lemma Lyap.positive (h : Lyap A r f) (inv : ∀ x ∈ S, A x ∈ S) (g : Grows A S r) :
    ∃ x ∈ S, 0 < f x := by
  -- Else on S, -f is positive definite by the strict Lyapunov property,
  -- providing a growth upper bound.
  by_contra! hh
  obtain ⟨c, hc, s⟩ := h.step
  obtain ⟨B, -, b⟩ := h.bound
  obtain ⟨x, hx, n, lt⟩ := g (r * B / c)
  have yn (n : ℕ) : (A ^ n) x ∈ S := by
    induction n with
    | zero => rwa [pow_zero, one_apply_eq_self]
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact inv _ ih
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ hc] at lt
  rarith [lt, s.self_of_nhds ((A ^ n) x), hh _ (inv _ (yn n)),
    h.pos * h.power x n, h.pos * pow_pos h.pos n * (abs_le.mp (b x)).1]

lemma Lyap.negative (h : Lyap A r f) (inv : ∀ x ∈ S, A x ∈ S)
    {s : ℝ} (hs : 0 < s) (sr : s < r) (g : ¬ Grows A S s) :
    ∀ x ∈ S, x ≠ 0 → f x < 0 := by
  have nonpos x (hx : x ∈ S) : f x ≤ 0 := by
    by_contra! hp
    obtain ⟨B, hB, b⟩ := h.bound
    apply g
    intro C
    have t := (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hs).mpr sr)).atTop_mul_const hp
    obtain ⟨n, hn⟩ := (t.eventually (eventually_gt_atTop (B * C * ‖x‖))).exists
    rw [div_pow, div_mul_eq_mul_div, lt_div_iff₀ (pow_pos hs n)] at hn
    refine ⟨x, hx, n, lt_of_mul_lt_mul_left ?_ hB.le⟩
    rarith [hn, h.power x n, (abs_le.mp (b ((A ^ n) x))).2]
  intro x hx hn
  by_contra! hx'
  exact not_lt_of_ge (nonpos _ (inv x hx)) ((mul_nonneg h.pos.le hx').trans_lt (h.gain x hn))

lemma Lyap.cone_step (h : Lyap A r f) (hr : 1 < r) (d : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ x, x ≠ 0 → r ^ n * f x + d * ‖x‖ < f ((A ^ n) x) := by
  obtain ⟨c, hc, s⟩ := h.step
  have t := (tendsto_pow_atTop_atTop_of_one_lt hr).atTop_mul_const hc
  obtain ⟨k, hk⟩ := eventually_atTop.mp (t.eventually (eventually_gt_atTop d))
  refine eventually_atTop.mpr ⟨k + 1, ?_⟩
  rintro (_ | n) hn x hx
  · omega
  rw [pow_succ r, pow_succ A, mul_apply_eq_comp]
  rarith [hk n (Nat.le_of_succ_le_succ hn) * norm_pos_iff.mpr hx,
    s.self_of_nhds x * pow_pos h.pos n, h.power (A x) n]

lemma Lyap.cone (h : Lyap A r f) (hr : 1 < r) (pos : ∃ x, 0 < f x) :
    ∀ᶠ n : ℕ in atTop, HasExpandingCone (A ^ n) := by
  obtain ⟨B, hB, b⟩ := h.bound
  filter_upwards [h.cone_step hr (2 * B)] with n hn
  refine ⟨{x | 0 < f x}, isOpen_lt continuous_const h.cont, ?_, ?_, ?_⟩
  · change ¬ 0 < f 0
    rw [h.zero]; exact lt_irrefl _
  · obtain ⟨x, hx⟩ := pos
    have t : Tendsto (fun c : ℝ => c • x) (𝓝[>] 0) (𝓝 0) := by
      have t0 : Tendsto (fun c : ℝ => c) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa only [zero_smul] using t0.smul (tendsto_const_nhds (x := x))
    refine mem_closure_of_tendsto t ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    rw [h.hom x (le_of_lt hc)]
    exact mul_pos hc hx
  · let F (e x : X) :=
      f ((A ^ n) x + ‖x‖ • e) - (r ^ n * f x + (2 * B) * ‖x‖)
    have cf : Continuous (fun p : X × X => F p.1 p.2) := by
      have := h.cont
      unfold F
      fun_prop
    have sf e x s (hs : 0 ≤ s) : F e (s • x) = s * F e x := by
      unfold F
      rw [map_smul, norm_smul_of_nonneg hs, mul_smul, ← smul_add, h.hom _ hs, h.hom _ hs]
      rarith
    have pos x (hx : x ≠ 0) : 0 < F 0 x := by
      unfold F
      rw [smul_zero, add_zero]; exact sub_pos.mpr (hn _ hx)
    obtain ⟨c, hc, ev⟩ := margin F 0 cf sf pos
    obtain ⟨ε, hε, he⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp ev
    refine ⟨ε, hε, fun x hx w hw => ?_⟩
    change 0 < f x at hx
    have xn : 0 < ‖x‖ := norm_pos_iff.mpr (fun hz => by rw [hz, h.zero] at hx; exact lt_irrefl _ hx)
    have small : ‖x‖⁻¹ • (w - (A ^ n) x) ∈ Metric.closedBall (0 : X) ε := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul_of_nonneg (inv_pos.mpr xn).le,
        inv_mul_le_iff₀ xn, mul_comm]
      exact hw
    have hh := he small x
    unfold F at hh
    rw [smul_inv_smul₀ xn.ne', add_sub_cancel] at hh
    have gain : 2 * B * ‖x‖ < f w := by rarith [hh, pow_pos h.pos n * hx, hc * xn]
    refine ⟨(mul_pos (mul_pos (by norm_num) hB) xn).trans gain, ?_⟩
    apply le_of_mul_le_mul_left _ hB
    rarith [gain, (abs_le.mp (b w)).2]

end AJ

public lemma Grows.down (h : Grows A S r) {s : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) :
    Grows A S s := by
  intro C
  obtain ⟨x, hx, n, hn⟩ := h (max C 0)
  exact ⟨x, hx, n, lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul (le_max_left C 0) (pow_le_pow_left₀ hs hsr n)
      (pow_nonneg hs n) (le_max_right _ _)) (norm_nonneg x)) hn⟩

/-- From growth, robust expanding cones for all sufficiently high powers. -/
public lemma Grows.hasExpandingCone [FiniteDimensional ℝ X] (h : Grows A S r) (hr : 1 < r) :
    ∀ᶠ n : ℕ in atTop, HasExpandingCone (A ^ n) := by
  obtain ⟨s, hs, f, hf⟩ := AJ.lyap_exists A zero_le_one hr
  have g : Grows A ⊤ s := by
    intro C
    obtain ⟨x, -, n, hn⟩ := h.down hf.pos.le hs.2.le C
    exact ⟨x, Submodule.mem_top, n, hn⟩
  obtain ⟨x, -, hx⟩ := hf.positive (fun _ _ => Submodule.mem_top) g
  exact hf.cone hs.1 ⟨x, hx⟩

namespace AJ

/-! ## Critical growth multiplier -/

/-- Critical multiplier for power growth on a subspace. -/
@[expose] public def radius (A : X →L[ℝ] X) (S : Submodule ℝ X) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ¬ Grows A S r}

lemma not_grows_opNorm : ¬ Grows A S ‖A‖ := by
  intro g
  obtain ⟨x, -, n, hn⟩ := g 1
  rw [one_mul] at hn
  apply hn.not_ge
  clear hn
  induction n with
  | zero => rw [pow_zero, pow_zero, one_mul, one_apply_eq_self]
  | succ n ih =>
    rw [pow_succ' A, mul_apply_eq_comp, pow_succ', mul_assoc]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg A))

lemma nonempty_good : {r : ℝ | 0 ≤ r ∧ ¬ Grows A S r}.Nonempty :=
  ⟨‖A‖, norm_nonneg _, not_grows_opNorm⟩

public lemma radius_le (hr : 0 ≤ r) (g : ¬ Grows A S r) : radius A S ≤ r :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨hr, g⟩

public lemma radius_le_norm : radius A S ≤ ‖A‖ :=
  radius_le (norm_nonneg _) not_grows_opNorm

public lemma le_radius (g : Grows A S r) : r ≤ radius A S :=
  le_csInf nonempty_good fun _ h => le_of_not_gt (fun hr => h.2 (g.down h.1 hr.le))

public lemma radius_pos [FiniteDimensional ℝ X]
    (ha : Function.Injective A) (hn : 0 < Module.finrank ℝ S) : 0 < radius A S := by
  obtain ⟨c, hc, ev⟩ := margin (fun _ x => ‖A x‖) ()
    (A.continuous.comp continuous_snd).norm
    (fun _ x _ hs => by rw [map_smul, norm_smul_of_nonneg hs])
    (fun x hx => norm_pos_iff.mpr ((map_ne_zero_iff A ha).mpr hx))
  obtain ⟨d, hd, dc⟩ := exists_between hc
  have := Module.nontrivial_of_finrank_pos hn
  obtain ⟨x, hx⟩ := exists_ne (0 : S)
  have xn : (x : X) ≠ 0 := fun hz => hx (Subtype.ext hz)
  apply hd.trans_le
  apply le_radius
  intro C
  obtain ⟨n, ht⟩ := pow_unbounded_of_one_lt C ((one_lt_div hd).mpr dc)
  rw [div_pow, lt_div_iff₀ (pow_pos hd n)] at ht
  refine ⟨x, x.property, n, lt_of_lt_of_le
    (mul_lt_mul_of_pos_right ht (norm_pos_iff.mpr xn)) ?_⟩
  clear ht
  induction n with
  | zero => rw [pow_zero, pow_zero, one_mul, one_apply_eq_self]
  | succ n ih =>
    rw [pow_succ' A, mul_apply_eq_comp, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hc.le).trans (ev.self_of_nhds _)

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {P : ℕ → Y →L[ℝ] X}

/-! ## Iterating bounds on energies -/

def sumLog (w : ℕ → ℝ) (n : ℕ) := ∑ k ∈ Finset.range n, Real.log (w k)

lemma exp_step {w : ℕ → ℝ} {n : ℕ} (C : ℝ) (h : 0 < w n) :
    Real.exp (sumLog w (n + 1) + C) = w n * Real.exp (sumLog w n + C) := by
  unfold sumLog
  rw [Finset.sum_range_succ, add_comm _ (Real.log _), add_assoc, Real.exp_add, Real.exp_log h]

/-- To upper-bound log product norm, monitor a comparable energy `F`
on every trajectory (indexed by initial data in `Y`). -/
lemma upper (F : ℕ → Y → ℝ) (w : ℕ → ℝ) {B c : ℝ} (hB : 0 < B) (hc : 0 < c)
    (ev : ∀ᶠ n in atTop, 0 < w n ∧ 0 < ‖P n‖ ∧ ∀ y,
      c * ‖P n y‖ ≤ F n y ∧ F n y ≤ B * ‖P n y‖ ∧ F (n + 1) y ≤ w n * F n y) :
    ∃ C, ∀ᶠ n in atTop, Real.log ‖P n‖ ≤ sumLog w n + C := by
  obtain ⟨k, s⟩ := eventually_atTop.mp ev
  let C := Real.log (B * ‖P k‖ / c) - sumLog w k
  have bound n (hn : k ≤ n) (y : Y) :
      F n y ≤ Real.exp (sumLog w n + C) * c * ‖y‖ := by
    induction n, hn using Nat.le_induction with
    | base =>
      have sk := s k le_rfl
      unfold C
      rw [add_sub_cancel, Real.exp_log (div_pos (mul_pos hB sk.2.1) hc), div_mul_cancel₀ _ hc.ne',
        mul_assoc]
      exact (sk.2.2 y).2.1.trans (mul_le_mul_of_nonneg_left ((P k).le_opNorm y) hB.le)
    | succ n h ih =>
      have sn := s n h
      rw [exp_step _ sn.1, mul_assoc (w n), mul_assoc (w n)]
      exact (sn.2.2 y).2.2.trans (mul_le_mul_of_nonneg_left ih sn.1.le)
  refine ⟨C, eventually_atTop.mpr ⟨k, fun n hn => ?_⟩⟩
  have sn := s n hn
  refine (Real.log_le_iff_le_exp sn.2.1).mpr ((P n).opNorm_le_bound
    (Real.exp_pos _).le fun y => le_of_mul_le_mul_left ?_ hc)
  rarith [(sn.2.2 y).1, bound n hn y]

/-- For a lower bound we allow conditional growth: `F` grows once positive.
One suitable input, found at a sufficiently late time, then suffices. -/
lemma lower (F : ℕ → Y → ℝ) (w : ℕ → ℝ) {B : ℝ} (hB : 0 < B)
    (ev : ∀ᶠ n in atTop, 0 < w n ∧ (∃ y, 0 < F n y) ∧
      ∀ y, 0 < F n y → F n y ≤ B * ‖P n y‖ ∧ w n * F n y ≤ F (n + 1) y) :
    ∃ C, ∀ᶠ n in atTop, sumLog w n + C ≤ Real.log ‖P n‖ := by
  obtain ⟨k, s⟩ := eventually_atTop.mp ev
  obtain ⟨y, hy⟩ := (s k le_rfl).2.1
  have yp : 0 < B * ‖y‖ := by
    apply mul_pos hB
    refine norm_pos_iff.mpr fun h => ?_
    have hh := hy.trans_le ((s k le_rfl).2.2 y hy).1
    rw [h, map_zero, norm_zero, mul_zero] at hh
    exact lt_irrefl _ hh
  let C := Real.log (F k y / (B * ‖y‖)) - sumLog w k
  have bound n (hn : k ≤ n) :
      Real.exp (sumLog w n + C) * (B * ‖y‖) ≤ F n y := by
    induction n, hn using Nat.le_induction with
    | base =>
      unfold C
      rw [add_sub_cancel, Real.exp_log (div_pos hy yp), div_mul_cancel₀ _ yp.ne']
    | succ n h ih =>
      have sn := s n h
      have hn := (mul_pos (Real.exp_pos _) yp).trans_le ih
      rw [exp_step _ sn.1, mul_assoc (w n)]
      exact (mul_le_mul_of_nonneg_left ih sn.1.le).trans (sn.2.2 y hn).2
  refine ⟨C, eventually_atTop.mpr ⟨k, fun n hn => ?_⟩⟩
  have hp := (mul_pos (Real.exp_pos _) yp).trans_le (bound n hn)
  have hh : Real.exp (sumLog w n + C) ≤ ‖P n‖ := by
    apply le_of_mul_le_mul_right _ yp
    rarith [bound n hn, ((s n hn).2.2 y hp).1, (P n).le_opNorm y * hB]
  exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hh)).mpr hh

/-! ## Product theorem -/

/-- Transfers to moving planes from a fixed input space. The planes are kernels
of the normal maps `N n`; we assume convergence of normal maps, and lower
semicontinuity at the limit. -/
public structure Cascade (P : ℕ → Y →L[ℝ] X) (D : ℕ → X →L[ℝ] X)
    (N : ℕ → X →L[ℝ] Z) (A : X →L[ℝ] X) (T : X →L[ℝ] Z) : Prop where
  pos : ∀ᶠ n in atTop, 0 < ‖P n‖
  step : ∀ᶠ n in atTop, ∀ y, P (n + 1) y = D n (P n y)
  plane : ∀ᶠ n in atTop, ∀ y, N n (P n y) = 0
  onto : ∀ᶠ n in atTop, ∀ x, N n x = 0 → ∃ y, P n y = x
  dynamics : Tendsto D atTop (𝓝 A)
  normal : Tendsto N atTop (𝓝 T)
  approx (x) : T x = 0 → ∃ u, Tendsto u atTop (𝓝 x) ∧ ∀ᶠ n in atTop, N n (u n) = 0

variable {D : ℕ → X →L[ℝ] X} {N : ℕ → X →L[ℝ] Z} {T : X →L[ℝ] Z}

namespace Cascade

variable (h : Cascade P D N A T)
include h

lemma inv (x) (hx : x ∈ T.ker) : A x ∈ T.ker := by
  obtain ⟨u, tu, hu⟩ := h.approx x hx
  have c : Continuous (fun q : (X →L[ℝ] Z) × (X →L[ℝ] X) × X => q.1 (q.2.1 q.2.2)) :=
    continuous_fst.clm_apply (continuous_snd.fst.clm_apply continuous_snd.snd)
  have ns : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have t : Tendsto (fun n => N (n + 1) (D n (u n))) atTop (𝓝 (T (A x))) :=
    (c.tendsto _).comp ((h.normal.comp ns).prodMk_nhds (h.dynamics.prodMk_nhds tu))
  refine tendsto_nhds_unique_of_eventuallyEq t tendsto_const_nhds ?_
  filter_upwards [hu, h.onto, h.step, ns.eventually h.plane] with n hn ont step pl
  obtain ⟨y, hy⟩ := ont _ hn
  change N (n + 1) (D n (u n)) = 0
  rw [← hy, ← step, pl]

variable [FiniteDimensional ℝ X]

lemma below {f : X → ℝ} (l : Lyap A r f) (lt : r < radius A T.ker) :
    ∃ C, ∀ᶠ n in atTop, sumLog (fun _ => r) n + C ≤ Real.log ‖P n‖ := by
  have g : Grows A T.ker r := by
    by_contra ng
    exact lt.not_ge (radius_le l.pos.le ng)
  -- The cone intersects the limiting plane and therefore also all late planes.
  obtain ⟨x, hx, hp⟩ := l.positive h.inv g
  obtain ⟨u, tu, hu⟩ := h.approx x hx
  have up : ∀ᶠ n in atTop, 0 < f (u n) :=
    ((l.cont.tendsto _).comp tu).eventually (lt_mem_nhds hp)
  obtain ⟨B, hB, b⟩ := l.bound
  obtain ⟨c, hc, ev⟩ := l.step
  refine lower (fun n y => f (P n y)) _ hB ?_
  filter_upwards [hu, up, h.onto, h.step, h.dynamics.eventually ev]
    with n un upn ont step gain
  obtain ⟨z, hz⟩ := ont _ un
  refine ⟨l.pos, ⟨z, hz.symm ▸ upn⟩, fun y _ => ⟨(abs_le.mp (b _)).2, ?_⟩⟩
  rw [step]
  rarith [gain (P n y), hc * norm_nonneg (P n y)]

lemma above {f : X → ℝ} (l : Lyap A r f) (rp : 0 < radius A T.ker)
    (lt : radius A T.ker < r) :
    ∃ C, ∀ᶠ n in atTop, Real.log ‖P n‖ ≤ sumLog (fun _ => r) n + C := by
  obtain ⟨s, ⟨hs, g⟩, sr⟩ := exists_lt_of_csInf_lt nonempty_good lt
  have neg := l.negative h.inv (rp.trans_le (radius_le hs g)) sr g
  -- -f remains positive definite on the late planes.
  obtain ⟨M, -, d, hd, ev₁⟩ := margin_penalty (fun _ x => -f x) (fun N x => ‖N x‖) T
    (l.cont.neg.comp continuous_snd) (continuous_fst.clm_apply continuous_snd).norm
    (fun _ x _ hx => by rw [l.hom x hx, mul_neg])
    (fun _ x _ hx => by rw [map_smul, norm_smul_of_nonneg hx])
    (fun _ _ => norm_nonneg _) (fun x hx hn => neg_pos.mpr (neg x (norm_eq_zero.mp hn) hx))
  obtain ⟨B, hB, b⟩ := l.bound
  obtain ⟨c, hc, ev₂⟩ := l.step
  refine upper (fun n y => -f (P n y)) _ hB hd ?_
  filter_upwards [h.normal.eventually ev₁, h.dynamics.eventually ev₂, h.pos, h.step, h.plane]
    with n pos gain pn step pl
  refine ⟨l.pos, pn, fun y => ⟨?_, ?_, ?_⟩⟩
  · simpa only [pl, norm_zero, mul_zero, add_zero] using pos (P n y)
  · rarith [(abs_le.mp (b (P n y))).1]
  · rw [step]
    rarith [gain (P n y), hc * norm_nonneg (P n y)]

/-- Exponent of a cocycle on moving planes for converging dynamics. -/
public theorem log_rate (rp : 0 < radius A T.ker) :
    Tendsto (fun n => Real.log ‖P n‖ / n) atTop (𝓝 (Real.log (radius A T.ker))) := by
  have t : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ep := t.eventually (eventually_gt_atTop 0)
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨s, hs, f, l⟩ := lyap_exists A (Real.exp_pos a).le
      ((Real.lt_log_iff_exp_lt rp).mp ha)
    obtain ⟨C, ev⟩ := h.below l hs.2
    have pos := sub_pos.mpr ((Real.lt_log_iff_exp_lt l.pos).mpr hs.1)
    filter_upwards [ev, ep, (t.atTop_mul_const pos).eventually (eventually_gt_atTop (-C))]
      with n hn pn bn
    simp only [sumLog, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hn
    exact (lt_div_iff₀ pn).mpr (by rarith [hn, bn])
  · intro a ha
    obtain ⟨s, hs, f, l⟩ := lyap_exists A rp.le ((Real.log_lt_iff_lt_exp rp).mp ha)
    obtain ⟨C, ev⟩ := h.above l rp hs.1
    have pos := sub_pos.mpr ((Real.log_lt_iff_lt_exp l.pos).mpr hs.2)
    filter_upwards [ev, ep, (t.atTop_mul_const pos).eventually (eventually_gt_atTop C)]
      with n hn pn bn
    simp only [sumLog, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hn
    exact (div_lt_iff₀ pn).mpr (by rarith [hn, bn])

end Cascade

/-! ## Precision errors -/

open Obs Asymptotics

public lemma one_le_totErr (n : ℕ) : 1 ≤ totErr n :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => (rr_pos k).le)

/-- Increment error of order reciprocal log log. -/
public lemma total {f : ℕ → ℝ} (h : (fun n => f (n + 1) - f n) =O[atTop] rr) :
    f =O[atTop] totErr := by
  obtain ⟨C, hC, ev⟩ := isBigO_iff'.mp h
  obtain ⟨k, hk⟩ := eventually_atTop.mp ev
  let D := max C ‖f k‖
  have hD : 0 < D := hC.trans_le (le_max_left ..)
  refine isBigO_iff.mpr ⟨D, eventually_atTop.mpr ⟨k, fun n hn => ?_⟩⟩
  rw [Real.norm_of_nonneg (zero_le_one.trans (one_le_totErr n))]
  induction n, hn using Nat.le_induction with
  | base =>
    exact (le_max_right C _).trans (le_mul_of_one_le_right hD.le (one_le_totErr k))
  | succ n hn ih =>
    have hs : totErr (n + 1) = totErr n + rr n := by
      unfold totErr
      rw [Finset.sum_range_succ, add_assoc]
    rw [hs]
    have i := hk n hn
    rw [Real.norm_of_nonneg (rr_pos n).le] at i
    have cd : C ≤ D := le_max_left ..
    rarith [norm_le_norm_sub_add (f (n + 1)) (f n), i, ih, cd * rr_pos n]

public lemma log_lip {u v c : ℝ} (hc : 0 < c) (hu : c ≤ u) (hv : c ≤ v) :
    |Real.log u - Real.log v| ≤ c⁻¹ * |u - v| := by
  have one {a b : ℝ} (ha : c ≤ a) (hb : c ≤ b) :
      Real.log a - Real.log b ≤ c⁻¹ * |a - b| := by
    have ap := hc.trans_le ha
    have bp := hc.trans_le hb
    calc
      _ = Real.log (a / b) := (Real.log_div ap.ne' bp.ne').symm
      _ ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ap bp)
      _ = (a - b) / b := by rw [sub_div, div_self bp.ne']
      _ ≤ |a - b| / c := div_le_div₀ (abs_nonneg _) (le_abs_self _) hc hb
      _ = _ := by rw [div_eq_inv_mul]
  refine abs_le.mpr ⟨?_, one hu hv⟩
  rw [neg_le, neg_sub, abs_sub_comm]
  exact one hv hu

public lemma log_error {ι : Type*} {l : Filter ι} {u v e : ι → ℝ}
    {c : ℝ} (hc : 0 < c) (hu : ∀ᶠ i in l, c ≤ u i) (hv : ∀ᶠ i in l, c ≤ v i)
    (h : (fun i => u i - v i) =O[l] e) :
    (fun i => Real.log (u i) - Real.log (v i)) =O[l] e := by
  refine IsBigO.trans ?_ h
  refine isBigO_iff.mpr ⟨c⁻¹, ?_⟩
  filter_upwards [hu, hv] with i hui hvi
  exact log_lip hc hui hvi

lemma sandwich {f a b : ℕ → ℝ} (ha : a =O[atTop] totErr) (hb : b =O[atTop] totErr)
    (h : ∀ᶠ n in atTop, f n ∈ Icc (a n) (b n)) : f =O[atTop] totErr := by
  obtain ⟨c, hc⟩ := ha.bound
  obtain ⟨d, hd⟩ := hb.bound
  refine isBigO_iff.mpr ⟨max c d, ?_⟩
  filter_upwards [hc, hd, h] with n hn hm he
  have alc := hn.trans (mul_le_mul_of_nonneg_right (le_max_left c d) (norm_nonneg _))
  have blc := hm.trans (mul_le_mul_of_nonneg_right (le_max_right c d) (norm_nonneg _))
  exact abs_le.mpr ⟨(abs_le.mp alc).1.trans he.1, he.2.trans (abs_le.mp blc).2⟩

/-! ## Precision log product -/

variable {m : ℕ}

/-- Energy on the top cone, zero outside. -/
def cone (i : Fin m) (v : V m) : ℝ :=
  if ‖v‖ ≤ ‖v i‖ then ‖v‖ else 0

lemma cone_le (i : Fin m) (v : V m) : cone i v ≤ ‖v‖ := by
  unfold cone
  split
  · exact le_rfl
  · exact norm_nonneg _

lemma cone_const (i : Fin m) : 0 < cone i (fun _ => 1) := by
  rw [cone, ite_eq_left ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun _ => le_rfl))]
  exact norm_pos_iff.mpr fun h => one_ne_zero (congrFun h i)

lemma gapped (i : Fin m) (d v w : V m) {δ ε : ℝ}
    (hd : 0 < δ) (hi : δ ≤ d i) (hg : ∀ j, j ≠ i → |d j| ≤ d i - δ)
    (he : ε ≤ δ / 2)
    (hw : ‖w - d * v‖ ≤ ε * ‖v‖) :
    ‖w‖ ≤ (d i + ε) * ‖v‖ ∧
      (0 < cone i v → (d i - ε) * cone i v ≤ cone i w) := by
  let : Nonempty (Fin m) := ⟨i⟩
  have di : ‖d i‖ = d i := Real.norm_of_nonneg (hd.le.trans hi)
  have err (j) : ‖w j - d j * v j‖ ≤ ε * ‖v‖ := (norm_le_pi_norm _ j).trans hw
  have ub (j) : ‖w j‖ ≤ (‖d j‖ + ε) * ‖v‖ := by
    refine (norm_le_norm_sub_add (w j) (d j * v j)).trans ?_
    rw [norm_mul]
    rarith [err j, norm_nonneg (d j) * norm_le_pi_norm v j]
  have other (j) (hj : j ≠ i) : ‖w j‖ ≤ (d i - δ + ε) * ‖v‖ := by
    have h : ‖d j‖ ≤ d i - δ := hg j hj
    rarith [ub j, h * norm_nonneg v]
  constructor
  · refine (pi_norm_le_iff_of_nonempty _).mpr fun j => ?_
    by_cases h : j = i
    · subst j; simpa only [di] using ub i
    · rarith [other j h, hd * norm_nonneg v]
  · rw [cone]
    split
    case isFalse => exact fun h => False.elim (lt_irrefl _ h)
    rename_i h
    intro _
    have low : (d i - ε) * ‖v‖ ≤ ‖w i‖ := by
      have t := norm_le_norm_sub_add (d i * v i) (w i)
      rw [norm_mul, di, ← le_antisymm h (norm_le_pi_norm _ _), norm_sub_rev] at t
      rarith [t, err i]
    have keep : ‖w‖ ≤ ‖w i‖ := by
      refine (pi_norm_le_iff_of_nonempty _).mpr fun j => ?_
      by_cases hj : j = i
      · exact hj ▸ le_rfl
      · rarith [other j hj, low, he * norm_nonneg v]
    rw [cone, ite_eq_left keep]
    exact low.trans (norm_le_pi_norm w i)

/-- Iterating the gapped estimate in moving coordinates. -/
lemma log_of_gapped (i : Fin m) (v : ℕ → Y → V m) (d : ℕ → V m)
    (u ε : ℕ → ℝ) {B c δ : ℝ} (hB : 0 < B) (hc : 0 < c) (hd : 0 < δ)
    (rate : (fun n => Real.log (d n i) - u n) =O[atTop] rr)
    (small : ε =O[atTop] rr)
    (ev : ∀ᶠ n in atTop,
      ε n ∈ Icc 0 (δ / 2) ∧
      δ ≤ d n i ∧ (∀ j, j ≠ i → |d n j| ≤ d n i - δ) ∧
      0 < ‖P n‖ ∧ Function.Surjective (v n) ∧
      ∀ y, c * ‖P n y‖ ≤ ‖v n y‖ ∧ ‖v n y‖ ≤ B * ‖P n y‖ ∧
        ‖v (n + 1) y - d n * v n y‖ ≤ ε n * ‖v n y‖) :
    (fun n => Real.log ‖P n‖ - ∑ k ∈ Finset.range n, u k) =O[atTop] totErr := by
  let a n := d n i - ε n
  let b n := d n i + ε n
  have apos : ∀ᶠ n in atTop, δ / 2 ≤ a n := ev.mono fun n h => by
    unfold a; rarith [h.1.2, h.2.1]
  have bpos : ∀ᶠ n in atTop, δ / 2 ≤ b n := ev.mono fun n h => by
    unfold b; rarith [h.1.1, h.2.1, hd]
  have dp := half_pos hd
  obtain ⟨L, hl⟩ : ∃ C, ∀ᶠ n in atTop, sumLog a n + C ≤ Real.log ‖P n‖ := by
    refine lower (fun n y => cone i (v n y)) _ hB ?_
    filter_upwards [ev, apos] with n h hn
    obtain ⟨he, hi, hg, -, surj, hy⟩ := h
    obtain ⟨z, hz⟩ := surj (fun _ => 1)
    refine ⟨dp.trans_le hn, ⟨z, hz.symm ▸ cone_const i⟩, fun y yp =>
      ⟨(cone_le ..).trans (hy y).2.1, ?_⟩⟩
    exact (gapped i _ _ _ hd hi hg he.2 (hy y).2.2).2 yp
  obtain ⟨R, hr⟩ : ∃ C, ∀ᶠ n in atTop, Real.log ‖P n‖ ≤ sumLog b n + C := by
    refine upper (fun n y => ‖v n y‖) _ hB hc ?_
    filter_upwards [ev, bpos] with n h hn
    obtain ⟨he, hi, hg, hp, -, hy⟩ := h
    exact ⟨dp.trans_le hn, hp, fun y =>
      ⟨(hy y).1, (hy y).2.1, (gapped i _ _ _ hd hi hg he.2 (hy y).2.2).1⟩⟩
  have ipos : ∀ᶠ n in atTop, δ / 2 ≤ d n i := ev.mono fun n h => by rarith [h.2.1, hd]
  have sum (w : ℕ → ℝ) (C : ℝ) (wp : ∀ᶠ n in atTop, δ / 2 ≤ w n)
      (err : (fun n => w n - d n i) =O[atTop] rr) :
      (fun n => sumLog w n + C - ∑ k ∈ Finset.range n, u k) =O[atTop] totErr := by
    apply total
    refine ((log_error dp wp ipos err).triangle rate).congr (fun n => ?_) (fun _ => rfl)
    unfold sumLog
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    rarith
  have sma : (fun n => a n - d n i) =O[atTop] rr :=
    small.neg_left.congr (fun n => by unfold a; rarith) (fun _ => rfl)
  have smb : (fun n => b n - d n i) =O[atTop] rr :=
    small.congr (fun n => by unfold b; rarith) (fun _ => rfl)
  refine sandwich (sum a L apos sma) (sum b R bpos smb) ?_
  filter_upwards [hl, hr] with n hn hm
  exact ⟨sub_le_sub hn le_rfl, sub_le_sub hm le_rfl⟩

/-- Finite log norm for a product tracking a diagonal schedule. The Q coordinates
need only be nondegenerate on the limiting plane. Errors, including top diagonal
log errors, are allowed at reciprocal log log scale in the seam index. -/
public theorem Cascade.precision [YearAPI] [FiniteDimensional ℝ X] (h : Cascade P D N A T)
    (i : Fin m) (d : ℕ → V m) (u : ℕ → ℝ)
    {Q : ℕ → X →L[ℝ] V m} {Q₀ : X →L[ℝ] V m}
    (dim : ∀ᶠ n in atTop, Module.finrank ℝ (N n).ker = m)
    (tq : Tendsto Q atTop (𝓝 Q₀))
    (inj : ∀ x ∈ T.ker, Q₀ x = 0 → x = 0)
    (gap : ∃ δ > 0, ∀ᶠ n in atTop, δ ≤ d n i ∧ ∀ j, j ≠ i → |d n j| ≤ d n i - δ)
    (rate : (fun n => Real.log (d n i) - u n) =O[atTop] rr)
    (action : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x,
      ‖Q (n + 1) (D n x) - d n * Q n x‖ ≤ C * rr n * ‖x‖) :
    (fun n => Real.log ‖P n‖ - ∑ k ∈ Finset.range n, u k) =O[atTop] totErr := by
  obtain ⟨M, -, c, hc, mar⟩ := margin_penalty (fun p x => ‖p.1 x‖) (fun p x => ‖p.2 x‖) (Q₀, T)
    (continuous_fst.fst.clm_apply continuous_snd).norm
    (continuous_fst.snd.clm_apply continuous_snd).norm
    (fun _ x _ hs => by rw [map_smul, norm_smul_of_nonneg hs])
    (fun _ x _ hs => by rw [map_smul, norm_smul_of_nonneg hs])
    (fun _ _ => norm_nonneg _)
    (fun x hx h0 => norm_pos_iff.mpr (fun hz => hx (inj x (norm_eq_zero.mp h0) hz)))
  have lb : ∀ᶠ n in atTop, ∀ x ∈ (N n).ker, c * ‖x‖ ≤ ‖Q n x‖ := by
    filter_upwards [(tq.prodMk_nhds h.normal).eventually mar] with n mn x hx
    have b : c * ‖x‖ ≤ ‖Q n x‖ + M * ‖N n x‖ := mn x
    change N n x = 0 at hx
    rwa [hx, norm_zero, mul_zero, add_zero] at b
  obtain ⟨B, hB⟩ := exists_gt ‖Q₀‖
  have bp : 0 < B := (norm_nonneg _).trans_lt hB
  have ub := tq.norm.eventually (gt_mem_nhds hB)
  obtain ⟨δ, hd, gp⟩ := gap
  obtain ⟨C, act⟩ := action
  let K := |C| / c
  have hk : 0 ≤ K := div_nonneg (abs_nonneg _) hc.le
  have kc : C ≤ K * c := by
    rw [show K * c = |C| from div_mul_cancel₀ _ hc.ne']
    exact le_abs_self _
  have te : Tendsto (fun n => K * rr n) atTop (𝓝 0) := by
    simpa only [mul_zero] using YearAPI.rr_tendsto.const_mul K
  refine log_of_gapped i (fun n y => Q n (P n y)) d u (fun n => K * rr n)
    bp hc hd rate ((isBigO_refl _ _).const_mul_left K) ?_
  filter_upwards [lb, ub, gp, act, h.step, h.pos, h.plane, h.onto, dim,
    te.eventually (ge_mem_nhds (half_pos hd))]
    with n lo hi gn ac step pn pl ont dn sm
  refine ⟨⟨mul_nonneg hk (rr_pos n).le, sm⟩, gn.1, gn.2, pn, ?_, fun y =>
    ⟨lo _ (pl y), ((Q n).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hi.le (norm_nonneg _)), ?_⟩⟩
  · let L := ((Q n).domRestrict (N n).ker).toLinearMap
    have dim_eq : Module.finrank ℝ (N n).ker = Module.finrank ℝ (V m) := by
      simp only [dn, V, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have sur : Function.Surjective L := by
      refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim_eq).mp
        (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (fun x hx => ?_)))
      change Q n x = 0 at hx
      have b := lo x x.property
      rw [hx, norm_zero] at b
      exact Subtype.ext (norm_eq_zero.mp (le_antisymm
        (nonpos_of_mul_nonpos_right b hc) (norm_nonneg _)))
    intro v
    obtain ⟨x, hx⟩ := sur v
    obtain ⟨y, hy⟩ := ont x x.property
    exact ⟨y, (congrArg (Q n) hy).trans hx⟩
  · rw [step]
    rarith [ac (P n y), kc * rr_pos n * norm_nonneg (P n y),
      hk * rr_pos n * lo _ (pl y)]

end AJ

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter
