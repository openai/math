module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Tracking
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PotentialSynthesis.Build.LocalizationAndFourierTruncation
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.DifferentialForms.SolenoidalCutoff
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.PotentialSynthesis

open Set Metric Filter
open scoped ContDiff FastVector

/-- Lie-algebra expressions. -/
inductive Generated (S : Submodule ℝ (R3 → R3)) : (R3 → R3) → Prop where
  | leaf {v} : v ∈ S → Generated S v
  | add {v w} : Generated S v → Generated S w → Generated S (v + w)
  | scale (a : ℝ) {v} : Generated S v → Generated S (a • v)
  | bracket {v w} : Generated S v → Generated S w → Generated S (lieBracket v w)

namespace Build.Qual

variable {v w : R3 → R3}

/-! ## Qualitative control space -/

private structure Admissible (B K : Set R3) (v : R3 → R3) : Prop where
  smooth : ContDiff ℝ ∞ v
  sol : coordDivergence v = 0
  support : ∀ x ∉ K, v x = 0
  harmonic : v ∈ HarmOn B

-- Explicit `noncomputable` to avoid a compiler panic (ExplicitBoxing).
private noncomputable def space (B K : Set R3) : Submodule ℝ (R3 → R3) where
  carrier := {v | Admissible B K v}
  zero_mem' := ⟨contDiff_const, coordDivergence_op.zero, fun _ _ => rfl, zero_mem_HarmOn _⟩
  add_mem' := by
    rintro v w ⟨sv, dv, kv, hv⟩ ⟨sw, dw, kw, hw⟩
    refine ⟨sv.add sw, ?_, fun x hx => by simp [kv x hx, kw x hx], add_mem_HarmOn hv hw⟩
    funext x
    rw [coordDivergence_op.add_pi
      (sv.differentiable (by simp) x) (sw.differentiable (by simp) x), dv, dw,
      Pi.zero_apply, add_zero]
  smul_mem' := by
    rintro c v ⟨sv, dv, kv, hv⟩
    exact ⟨sv.const_smul c, by rw [coordDivergence_op.const_smul_pi, dv, smul_zero],
      fun x hx => by simp [kv x hx], smul_mem_HarmOn c hv⟩

private theorem space_mono {B K K' : Set R3} (h : K ⊆ K') : space B K ≤ space B K' := by
  rintro v ⟨s, d, k, hv⟩
  exact ⟨s, d, fun x hx => k x (mt (@h _) hx), hv⟩

variable {a : R3} {r R : ℝ} {S : Submodule ℝ (R3 → R3)}

section Padding
-- We use fewer than 15 generators, so pad by adding trimmed
-- translations with successively larger supports.

private theorem trimmed {t : ℝ} (hr : 0 < r) (h : r < R) (ht : t ≤ r)
    (hv : IsHarGrad3 v) :
    trim a r R v ∈ space (ball a t) (closedBall a R) :=
  ⟨(Bog.trim_full ℝ a hr h).global le_rfl hv.smooth,
    trim_sol hr h hv,
    fun _ hx => zero_of_support (trim_support hr h) hx,
    ⟨v, hv, (trim_eqOn hr h).mono (ball_subset_ball ht)⟩⟩

private theorem extra {b : ℝ} (hr : 0 < r) (hb : r ≤ b) (h : b < R) :
    ∃ v ∈ space (ball a r) (closedBall a R),
      v ∉ space (ball a r) (closedBall a b) := by
  obtain ⟨t, ht, ht'⟩ := exists_between h
  have ht0 := (hr.trans_le hb).trans ht
  let e : R3 := unitVec 0
  refine ⟨_, trimmed ht0 ht' (hb.trans ht.le) (.const e), ?_⟩
  let x := a + t • e
  have hx : dist x a = t := by
    simp [x, e, dist_eq_norm, norm_smul, abs_of_pos ht0]
  rintro ⟨_, _, hs, _⟩
  have hz := hs x (by rw [mem_closedBall, hx]; exact not_le.mpr ht)
  rw [Bog.trim_inside ht0 ht' (mem_closedBall.mpr hx.le)] at hz
  simpa [e] using congrArg norm hz

open Submodule Module in
private theorem pad_aux {b : ℝ} (hr : 0 < r) (hb : r ≤ b) (h : b < R)
    [FiniteDimensional ℝ S] (hS : S ≤ space (ball a r) (closedBall a b)) (n : ℕ) :
    ∃ T ≥ S, T ≤ space (ball a r) (closedBall a R) ∧ FiniteDimensional ℝ T ∧
      finrank ℝ T = finrank ℝ S + n := by
  induction n generalizing R with
  | zero =>
    exact ⟨S, le_rfl, hS.trans (space_mono (closedBall_subset_closedBall h.le)), ‹_›, rfl⟩
  | succ n ih =>
    obtain ⟨t, ht, ht'⟩ := exists_between h
    obtain ⟨T, hST, hT, fd, dim⟩ := ih ht
    obtain ⟨v, hv, hv'⟩ := extra (a := a) hr (hb.trans ht.le) ht'
    have hnv : v ∉ T := fun h => hv' (hT h)
    refine ⟨T ⊔ ℝ ∙ v, hST.trans le_sup_left,
      sup_le (hT.trans (space_mono (closedBall_subset_closedBall ht'.le)))
        ((span_singleton_le_iff_mem ..).mpr hv), inferInstance, ?_⟩
    have hz : v ≠ 0 := by rintro rfl; exact hnv T.zero_mem
    have e := finrank_sup_add_finrank_inf_eq T (ℝ ∙ v)
    rw [(disjoint_span_singleton_of_notMem hnv).eq_bot, finrank_bot, add_zero,
      finrank_span_singleton hz, dim, add_assoc] at e
    exact e

private theorem pad {b : ℝ} (hr : 0 < r) (hb : r ≤ b) (h : b < R)
    {ι : Type} [Fintype ι] (g : ι → R3 → R3)
    (hg : ∀ i, g i ∈ space (ball a r) (closedBall a b)) (hc : Fintype.card ι ≤ 15) :
    ∃ S, IsControlSpace (ball a r) (ball a R) S ∧ ∀ i, g i ∈ S := by
  let T := Submodule.span ℝ (range g)
  have hd : Module.finrank ℝ T ≤ 15 := (finrank_range_le_card (R := ℝ) g).trans hc
  have hT : T ≤ space (ball a r) (closedBall a b) :=
    Submodule.span_le.mpr (range_subset_iff.mpr hg)
  obtain ⟨t, ht, ht'⟩ := exists_between h
  have : FiniteDimensional ℝ T := FiniteDimensional.span_of_finite ℝ (finite_range g)
  obtain ⟨S, hTS, hS, fd, dim⟩ := pad_aux hr hb ht hT (15 - Module.finrank ℝ T)
  have ha : ∀ v ∈ S, Admissible (ball a r) (closedBall a t) v := fun _ hv => hS hv
  exact ⟨S, ⟨fd, dim.trans (Nat.add_sub_of_le hd),
    fun v hv => (ha v hv).smooth,
    fun v hv => (ha v hv).sol,
    ⟨_, isCompact_closedBall a t, closedBall_subset_ball ht',
      fun v hv => (ha v hv).support⟩,
    fun v hv => (ha v hv).harmonic⟩,
    fun i => hTS (Submodule.subset_span (mem_range_self i))⟩

end Padding

/-- Generated on a region. -/
def Local (S : Submodule ℝ (R3 → R3)) (U : Set R3) (v : R3 → R3) : Prop :=
  ∃ w, Generated S w ∧ EqOn w v U

variable {U : Set R3}

theorem Local.zero : Local S U 0 :=
  ⟨0, .leaf S.zero_mem, fun _ _ => rfl⟩

theorem Local.add (hv : Local S U v) (hw : Local S U w) : Local S U (v + w) := by
  obtain ⟨_, hv, ev⟩ := hv
  obtain ⟨_, hw, ew⟩ := hw
  exact ⟨_, hv.add hw, fun _ hx => congrArg₂ (· + ·) (ev hx) (ew hx)⟩

theorem Local.scale (c : ℝ) (hv : Local S U v) : Local S U (c • v) := by
  obtain ⟨_, hv, ev⟩ := hv
  exact ⟨_, hv.scale c, fun _ hx => congrArg (c • ·) (ev hx)⟩

theorem Local.bracket (hU : IsOpen U)
    (hv : Local S U v) (hw : Local S U w) : Local S U (lieBracket v w) := by
  obtain ⟨_, hv, ev⟩ := hv
  obtain ⟨_, hw, ew⟩ := hw
  exact ⟨_, hv.bracket hw, bracket_eqOn hU ev ew⟩

theorem Local.sum {ι : Type} (s : Finset ι) {g : ι → R3 → R3}
    (h : ∀ i, Local S U (g i)) : Local S U (∑ i ∈ s, g i) :=
  Finset.sum_induction _ _ (fun _ _ => Local.add) Local.zero (fun i _ => h i)

private theorem seed_of_instruments (hU : IsOpen U) (h : ∀ i, Local S U (instrument i)) :
    Seed (Local S U) := by
  refine ⟨Local.add, fun c => Local.scale c, Local.bracket hU, ?_, h none⟩
  intro a
  convert Local.sum Finset.univ (fun i => (h (some i)).scale (a i)) using 1
  funext x
  rw [Finset.sum_apply]
  exact (sum_unitVec a).symm

/-- Control space ready for synthesis: required short fields and
exact germ generation on a region covering their support. -/
structure Ready (a : R3) (r R s t : ℝ) (S : Submodule ℝ (R3 → R3)) : Prop where
  control : IsControlSpace (ball a r) (ball a R) S
  rs : r < s
  st : s < t
  seed : Seed (Local S (ball a t))
  base : ∃ v, Generated S v ∧ tsupport v ⊆ ball a t ∧ EqOn v D (ball a s)

theorem ready (a : R3) (hr : 0 < r) (h : r < R) :
    ∃ s t S, Ready a r R s t S := by
  -- Radii r < s < u < t < b < R
  obtain ⟨t, hrt, ht⟩ := exists_between h
  obtain ⟨b, htb, hb⟩ := exists_between ht
  obtain ⟨s, hrs, hst⟩ := exists_between hrt
  obtain ⟨u, hsu, hut⟩ := exists_between hst
  have tpos := hr.trans hrt
  have spos := hr.trans hrs
  let g : Option (Option (Fin 3)) → R3 → R3 := fun
    | none => trim a s u D
    | some i => trim a t b (instrument i)
  have hg : ∀ i, g i ∈ space (ball a r) (closedBall a b) := by
    rintro (_ | i)
    · exact space_mono (closedBall_subset_closedBall (hut.trans htb).le)
        (trimmed spos hsu hrs.le D_harmonic)
    · exact trimmed tpos htb hrt.le (instrument_harmonic i)
  obtain ⟨S, hS, hm⟩ := pad hr (hrt.trans htb).le hb g hg (by simp)
  have hf i : Local S (ball a t) (instrument i) :=
    ⟨_, .leaf (hm (some i)), trim_eqOn tpos htb⟩
  exact ⟨s, t, S, hS, hrs, hst, seed_of_instruments isOpen_ball hf,
    _, .leaf (hm none), (trim_support spos hsu).trans (closedBall_subset_ball hut),
    trim_eqOn spos hsu⟩

theorem Ready.short {s t : ℝ} (h : Ready a r R s t S) :
    ∀ i, ∃ v, Generated S v ∧ tsupport v ⊆ ball a t ∧ EqOn v (slot i) (ball a s) := by
  rintro (_ | i)
  · exact h.base
  obtain ⟨_, hv, kv, ev⟩ := h.base
  obtain ⟨_, hw, ew⟩ := h.seed.const (invD (-unitVec i))
  refine ⟨_, hw.bracket hv, lieBracket_op.tsupport_right.trans kv, ?_⟩
  rw [slot, ← const_D]
  exact bracket_eqOn isOpen_ball (ew.mono (ball_subset_ball h.st.le)) ev

/-! ## Univariate C^k approximation -/

section Poly
open Polynomial

private theorem primitive (p : ℝ[X]) : ∃ q, derivative q = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p, rfl⟩ := hp
    obtain ⟨q, rfl⟩ := hq
    exact ⟨p + q, map_add ..⟩
  | monomial n c =>
    refine ⟨monomial (n + 1) (c / ↑(n + 1)), ?_⟩
    rw [derivative_monomial, Nat.add_sub_cancel, div_mul_cancel₀ _ (by positivity)]

private theorem anchored (p : ℝ[X]) (c : ℝ) :
    ∃ q, derivative q = p ∧ q.eval 0 = c := by
  obtain ⟨q, rfl⟩ := primitive p
  exact ⟨q + C (c - q.eval 0), by simp, by simp⟩

private theorem smooth_eval (p : ℝ[X]) : ContDiff ℝ ∞ (fun x => p.eval x) := by
  simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) p ∞

-- Weierstrass and integrating back.
private theorem approx_scalar {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {T : ℝ} (ht : 1 ≤ T) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ[X], ∀ j ≤ k, ∀ x ∈ Icc (-T) T,
      ‖iteratedDeriv j (fun y => f y - p.eval y) x‖ ≤ ε := by
  induction k generalizing ε f with
  | zero =>
    obtain ⟨p, hp⟩ :=
      exists_polynomial_near_of_continuousOn (-T) T f hf.continuous.continuousOn ε hε
    refine ⟨p, fun j hj x hx => ?_⟩
    rw [Nat.eq_zero_of_le_zero hj, iteratedDeriv_zero, norm_sub_rev]
    exact (hp x hx).le
  | succ k ih =>
    have ht0 : 0 < T := zero_lt_one.trans_le ht
    have hδ : 0 < ε / T := div_pos hε ht0
    obtain ⟨p, hp⟩ := ih (contDiff_infty_iff_deriv.mp hf).2 hδ
    obtain ⟨q, hq, hz⟩ := anchored p (f 0)
    let g y := f y - q.eval y
    have hg : Differentiable ℝ g := (hf.sub (smooth_eval q)).differentiable (by simp)
    have hd : deriv g = fun y => deriv f y - p.eval y := by
      funext y
      rw [show deriv g y = _ from deriv_sub (hf.differentiable (by simp) y)
        ((smooth_eval q).differentiable (by simp) y), q.deriv, hq]
    refine ⟨q, fun j hj x hx => ?_⟩
    change ‖iteratedDeriv j g x‖ ≤ ε
    cases j with
    | zero =>
      have hz : g 0 = 0 := sub_eq_zero.mpr hz.symm
      have hbd y (hy : y ∈ Icc (-T) T) : ‖deriv g y‖ ≤ ε / T := by
        rw [hd]
        simpa only [iteratedDeriv_zero] using hp 0 (Nat.zero_le k) y hy
      have he := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le (fun y _ => hg y) hbd
        (show 0 ∈ Icc (-T) T from ⟨neg_nonpos.mpr ht0.le, ht0.le⟩) hx
      rw [hz, sub_zero, sub_zero] at he
      rw [iteratedDeriv_zero]
      exact he.trans ((mul_le_mul_of_nonneg_left (abs_le.mpr hx) hδ.le).trans_eq
        (div_mul_cancel₀ ε ht0.ne'))
    | succ j =>
      rw [iteratedDeriv_succ', hd]
      exact (hp j (Nat.le_of_succ_le_succ hj) x hx).trans (div_le_self hε.le ht)

private theorem poly_local (h : Seed (Local S U)) (p : ℝ[X])
    {e b : R3} (he : ‖e‖ = 1) (hb : dot e b = 0) :
    Local S U (fun x => p.eval (dot e x) • b) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add, add_smul]
    exact hp.add hq
  | monomial n c =>
    simp only [eval_monomial, ← smul_smul]
    exact (h.shear he hb n).scale c

end Poly

/-! ## Approximation -/

/-- The local or global approximation goal as a closure predicate. -/
private def Approx (S : Submodule ℝ (R3 → R3)) (U : Set R3) (k : ℕ) (v : R3 → R3) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ w, Generated S w ∧ JetBoundOn k 1 1 (v - w) U ε

namespace Approx

variable {k : ℕ}

private theorem of_local (hU : IsOpen U) (hv : Local S U v) : Approx S U k v := by
  obtain ⟨w, hw, e⟩ := hv
  intro ε hε
  refine ⟨w, hw, fun x hx => ?_⟩
  have he : v - w =ᶠ[nhds x] 0 :=
    (hU.eventually_mem hx).mono fun _ hy => sub_eq_zero.mpr (e hy).symm
  exact (JetBoundAt.zero_of_notMem (notMem_tsupport_iff_eventuallyEq.mpr he)).weaken hε.le

private theorem add (hv : Approx S U k v) (hw : Approx S U k w) :
    Approx S U k (v + w) := by
  intro ε hε
  obtain ⟨v', hv', ev⟩ := hv _ (half_pos hε)
  obtain ⟨w', hw', ew⟩ := hw _ (half_pos hε)
  refine ⟨_, hv'.add hw', ?_⟩
  rw [add_sub_add_comm]
  exact (ev.add ew).weaken (add_halves ε).le

private theorem sum {ι : Type} [Fintype ι] {f : ι → R3 → R3}
    (hU : IsOpen U) (h : ∀ i, Approx S U k (f i)) :
    Approx S U k (∑ i, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) (of_local hU Local.zero) (fun i _ => h i)

private theorem limit
    (h : ∀ ε : ℝ, 0 < ε → ∃ w, Approx S U k w ∧ JetBoundOn k 1 1 (v - w) U ε) :
    Approx S U k v := by
  intro ε hε
  obtain ⟨w, hw, ev⟩ := h _ (half_pos hε)
  obtain ⟨u, hu, ew⟩ := hw _ (half_pos hε)
  refine ⟨u, hu, ?_⟩
  rw [← sub_add_sub_cancel v w u]
  exact (ev.add ew).weaken (add_halves ε).le

section

variable (hU : IsOpen U) (h : Seed (Local S U))
  {T : ℝ} (ht : 1 ≤ T) (hUT : U ⊆ closedBall 0 T)
include hU h ht hUT

-- Local approximation steps: polynomial shears give smooth shears;
-- then these give curls.
private theorem shear {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {e b : R3} (he : ‖e‖ = 1) (hb : dot e b = 0) :
    Approx S U k (fun x => f (dot e x) • b) := by
  apply limit
  intro ε hε
  let L := dotCLM ℝ e
  have hLx (x) : ‖L x‖ ≤ 1 * ‖x‖ := (norm_dot_le e x).trans_eq (by rw [he])
  have hL : ‖L‖ * 1 ≤ 1 := by
    rw [mul_one]
    exact L.opNorm_le_bound zero_le_one hLx
  let J := ContinuousLinearMap.toSpanSingleton ℝ b
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt hε ‖J‖
  obtain ⟨p, hp⟩ := approx_scalar hf ht k (show 0 < δ / (k + 1) by positivity)
  refine ⟨_, of_local hU (poly_local h p he hb), fun x hx => ?_⟩
  have hxT : ‖x‖ ≤ T := mem_closedBall_zero_iff.mp (hUT hx)
  have hx' : L x ∈ Icc (-T) T := abs_le.mp ((hLx x).trans (by simpa using hxT))
  have hj : JetBoundAt k 1 1 (fun y => f y - p.eval y) (L x) δ :=
    unit_jet (hf.sub (smooth_eval p)) (fun j hj => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact hp j hj _ hx')
  apply (((hj.precomp L hL).map J).weaken hδε.le).congr
  exact Eventually.of_forall fun _ => (map_sub J _ _).symm

private theorem curl_approx {B : R3 → R3} (hB : ContDiff ℝ ∞ B)
    (hs : tsupport B ⊆ U) : Approx S U 2 (curl B) := by
  apply limit
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt hε 9
  obtain ⟨L, hL⟩ := exists_gt (T * 2)
  have hL0 : 0 < L := lt_trans (by positivity) hL
  have hLT : T < L / 2 := (lt_div_iff₀ (by norm_num)).mpr hL
  have hs' : Function.support B ⊆ closedBall 0 T := subset_closure.trans (hs.trans hUT)
  obtain ⟨N, hN⟩ := error_small hL0 hLT hs' hB 3 hδ
  have he := (curl_diff hB (contDiff_perTrunc ..) hN).weaken hδε.le
  refine ⟨_, ?_, fun x hx => he x (ball_subset_perBox L
    (closedBall_subset_ball hLT (hUT hx)))⟩
  rw [waves]
  apply sum hU
  intro m
  obtain ⟨a, ha, ea⟩ := exists_axis (perFreq L m)
  rw [wave_cas _ _ _ ea]
  exact shear hU h ht hUT (smooth_cas.comp (contDiff_const.mul contDiff_id))
    ha (transverse_amp _ _ _ ea)

end

end Approx

/-! ## Global approximation via localization -/

namespace Ready

variable {s t : ℝ} (h : Ready a r R s t S)
include h

private theorem smooth (hv : Generated S v) : ContDiff ℝ ∞ v := by
  induction hv with
  | leaf hv => exact h.control.smooth _ hv
  | add _ _ hu hv => exact hu.add hv
  | scale c _ hv => exact hv.const_smul c
  | bracket _ _ hu hv => exact contDiff_trAdv (hu := hu) lieBracket_op hv (by simp)

/-- Approximation on the larger ball gives global approximation of
the bracket with a short field. -/
private theorem bracket (hv : Generated S v) (hs : tsupport v ⊆ ball a t)
    (hw : ContDiff ℝ ∞ w) (ha : Approx S (ball a t) 2 w) :
    Approx S univ 1 (lieBracket v w) := by
  obtain ⟨A, hA⟩ := bcOn_of_compact (k := 2) (isCompact_closedBall a t)
    (fun _ _ => (h.smooth hv).contDiffAt.of_le (nat_le_infty _))
  have hj : JetBoundOn 2 1 1 v (ball a t) |A| :=
    fun x hx => (hA x (ball_subset_closedBall hx)).weaken (le_abs_self A)
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt hε (12 * |A|)
  obtain ⟨u, hu, he⟩ := ha δ hδ
  exact ⟨_, hv.bracket hu,
    (bracket_diff (abs_nonneg _) hδ.le hs hj hw (h.smooth hu) he).weaken hδε.le⟩

private theorem potential {B : R3 → R3} (hB : ContDiff ℝ ∞ B)
    (hs : tsupport B ⊆ ball a s) :
    Approx S univ 1 (curl B) := by
  obtain ⟨T, hT⟩ := (isBounded_ball (x := a) (r := t)).subset_closedBall 0
  choose v hv kv ev using h.short
  rw [← localize hB isOpen_ball hs ev]
  apply Approx.sum isOpen_univ
  intro i
  have sm := test_smooth hB i
  have sp : tsupport (test i B) ⊆ ball a t :=
    test_support.trans (hs.trans (ball_subset_ball h.st.le))
  exact h.bracket (hv i) (kv i) (contDiff_curl sm (by simp))
    (Approx.curl_approx isOpen_ball h.seed (le_max_left 1 T)
      (hT.trans (closedBall_subset_closedBall (le_max_right _ _))) sm sp)

theorem density (hr : 0 < r) (hv : ContDiff ℝ ∞ v) (hd : coordDivergence v = 0)
    (hs : ∀ x ∉ ball a r, v x = 0)
    (ε : ℝ) (hε : 0 < ε) : ∃ w, Generated S w ∧ CloseC1 ε w v := by
  have hs' : tsupport v ⊆ closedBall a r :=
    support_of_zero isClosed_closedBall
      (fun x hx => hs x (fun hy => hx (ball_subset_closedBall hy)))
  obtain ⟨sm, sp, e⟩ := bog_potential hr hv hd hs'
  have hp := h.potential sm (sp.trans (closedBall_subset_ball h.rs))
  rw [e] at hp
  obtain ⟨w, hw, he⟩ := hp ε hε
  refine ⟨w, hw, ?_, ?_⟩
  · intro x
    rw [dist_comm, dist_eq_norm]
    exact (he x trivial).norm_le
  · intro x
    have hj := (he x trivial).fderiv_le zero_lt_one le_rfl
    rw [fderiv_sub (hv.differentiable (by simp) x) ((h.smooth hw).differentiable (by simp) x),
      div_one] at hj
    rwa [dist_comm, dist_eq_norm]

end Ready

end Build.Qual

/-- Global C¹ generation by Lie words in compact extensions. -/
theorem qual_density (x : R3) (r R : ℝ) (hr : 0 < r) (hrR : r < R) :
    ∃ S, IsControlSpace (ball x r) (ball x R) S ∧
      ∀ v : R3 → R3, ContDiff ℝ ∞ v → coordDivergence v = 0 →
        (∀ y ∉ ball x r, v y = 0) →
        ∀ ε : ℝ, 0 < ε → ∃ w : R3 → R3, Generated S w ∧ CloseC1 ε w v := by
  obtain ⟨_, _, _, hs⟩ := Build.Qual.ready x hr hrR
  exact ⟨_, hs.control, fun _ => hs.density hr⟩

end VorticityPreparation.PotentialSynthesis

end

end OAI.MathematicalPhysics.NavierStokes
