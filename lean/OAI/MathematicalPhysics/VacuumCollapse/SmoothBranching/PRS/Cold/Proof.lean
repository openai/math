module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cold.Relay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.RoofQual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabS2Past
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabWorkshopRunAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Green.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabWorkshopStateAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorBall
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Fast spaces and their detection by twists

Proof of both outward spectral APIs.
PRS II.C–D, IV.D, VI.B.1.

* Read coordinates and show independence of level.
* Give abstract criteria for gap and for dimension change, respectively.
* Realize the criteria using twisted wave problems. This includes the
  construction of regular test forcings from high-order fast data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cold

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix

section

open Set Ground Ha Micro

open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {I : Type}

/-! ## Choosing a microphone

Point readings separate states; while a partial list is not injective,
append another point reading increasing the rank.
-/

private abbrev Reading (I : Type) := Bool × V 3 × I

private abbrev point (p : Reading I) : Phase (I → ℝ) →ₗ[ℝ] ℝ where
  toFun v := (if p.1 then v.1 else v.2) p.2.1 p.2.2
  map_add' _ _ := by split <;> rfl
  map_smul' _ _ := by split <;> rfl

private theorem separates {v : Phase (I → ℝ)} (hv : v ≠ 0) :
    ∃ p : Reading I, point p v ≠ 0 := by
  contrapose! hv
  ext x j
  · exact hv (true, x, j)
  · exact hv (false, x, j)

variable {m n : ℕ} {F F' : Submodule ℝ (Phase (I → ℝ))}

private abbrev reader (p : Fin m → Reading I) : Phase (I → ℝ) →ₗ[ℝ] Fin m → ℝ :=
  LinearMap.pi (fun i => point (p i))

private theorem append_one (p : Fin m → Reading I)
    (hp : SurjOn (reader p) F univ)
    (hm : m < Module.finrank ℝ F) :
    ∃ q : Fin (m + 1) → Reading I, SurjOn (reader q) F univ ∧
      ∀ i : Fin m, q i.castSucc = p i := by
  have h : ¬Function.Injective ((reader p).domRestrict F) := fun h =>
    hm.not_ge (by simpa using LinearMap.finrank_le_finrank_of_injective h)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot'] at h
  push Not at h
  obtain ⟨⟨v, hv⟩, hv0, hne⟩ := h
  change reader p v = 0 at hv0
  obtain ⟨r, hr⟩ := separates (show v ≠ 0 from fun hv' => hne (Subtype.ext hv'))
  refine ⟨Fin.snoc p r, ?_, by simp⟩
  intro y _
  obtain ⟨w, hw, e⟩ := hp (mem_univ (fun i : Fin m => y i.castSucc))
  refine ⟨w + ((y (Fin.last m) - point r w) / point r v) • v,
    F.add_mem hw (F.smul_mem _ hv), ?_⟩
  ext i
  change point (Fin.snoc (α := fun _ => Reading I) p r i) _ = _
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hr, add_sub_cancel]
  | cast i =>
    rw [Fin.snoc_castSucc, map_add, map_smul,
      show point (p i) v = 0 from congrFun hv0 i, smul_zero, add_zero]
    exact congrFun e i

private theorem append_many (p : Fin m → Reading I)
    (hp : SurjOn (reader p) F univ) (hm : m ≤ n) (hn : n ≤ Module.finrank ℝ F) :
    ∃ q : Fin n → Reading I, SurjOn (reader q) F univ ∧
      ∀ i : Fin m, q (i.castLE hm) = p i := by
  induction n, hm using Nat.le_induction with
  | base => exact ⟨p, hp, fun _ => rfl⟩
  | succ n hm ih =>
    obtain ⟨q, hq, e⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨r, hr, e'⟩ := append_one _ hq hn
    exact ⟨r, hr, fun i => (e' _).trans (e i)⟩

variable [Fintype I]

private theorem extend_reader [FiniteDimensional ℝ F] (p : Fin m → Reading I)
    (hp : SurjOn (reader p) F univ) (hm : m ≤ n) (hn : Module.finrank ℝ F = n) :
    ∃ S : Mic F n, ∀ v i, S.read v (Fin.castLE hm i) = reader p v i := by
  obtain ⟨q, hq, e⟩ := append_many p hp hm hn.ge
  refine ⟨⟨reader q, fun i => ⟨(q i).1, (q i).2.1, (q i).2.2, fun _ => rfl⟩,
    ?_, mapsTo_univ .., ?_, hq⟩, fun v i => congrArg (fun r => point r v) (e i)⟩
  · let C := max 1 (embedC 3 (20 - 1))
    have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left ..)
    refine ⟨C, hC, ?_⟩
    intro v A h
    have ha := Phase.gauge_valid.nonneg h
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC.le ha)]
    intro i
    have hs : TorBall (sob (20 - 1)) (if (q i).1 then v.1 else v.2) A := by
      split
      · exact (Phase.gauge_of_le h (by norm_num : (20 : ℝ) - 1 ≤ 20)).1
      · exact h.2
    exact (norm_le_pi_norm _ (q i).2.2).trans ((hs.norm_le_sob (by norm_num) (q i).2.1).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) ha))
  · rw [injOn_iff_injective]
    change Function.Injective ((reader q).domRestrict F)
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simpa using hn)).2
    intro y
    obtain ⟨v, hv, hv'⟩ := hq (mem_univ y)
    exact ⟨⟨v, hv⟩, hv'⟩

private theorem mic_exists [FiniteDimensional ℝ F] (hn : Module.finrank ℝ F = n) :
    Nonempty (Mic F n) := by
  let p : Fin 0 → Reading I := Fin.elim0
  obtain ⟨S, _⟩ := extend_reader p
    (fun _ _ => ⟨0, F.zero_mem, Subsingleton.elim ..⟩) (Nat.zero_le n) hn
  exact ⟨S⟩

private theorem mic_extend (R : Mic F m) (hle : m ≤ n) (h : F ≤ F')
    [FiniteDimensional ℝ F'] (hn : Module.finrank ℝ F' = n) :
    ∃ S : Mic F' n, ∀ v i, S.read v (Fin.castLE hle i) = R.read v i := by
  choose b x j e using R.point
  have he : R.read = reader (fun i => (b i, x i, j i)) :=
    LinearMap.ext fun v => funext fun i => e i v
  rw [he]
  apply extend_reader _ _ _ hn
  rw [← he]
  exact R.bij.surjOn.mono h Subset.rfl

/-! ## Bootstrap fast spaces by density -/

open Green Filter Topology

section General

variable {E : Type} [AddCommGroup E] [Module ℝ E]
  {p q : Gauge E} {A : Module.End ℝ E} {r : ℝ}

/-- Finite-dimensional subspaces are closed. -/
private theorem mem_of_tendsto {V : Submodule ℝ E} [FiniteDimensional ℝ V]
    (hp : p.Valid) (hs : p.Separated) (hv : ∀ x ∈ V, p.mem x)
    {x : E} (hx : p.mem x) {f : ℕ → E} (hf : ∀ n, f n ∈ V)
    (ht : p.Tendsto f atTop x) : x ∈ V := by
  let := hp.normed hs
  let i : V →ₗ[ℝ] hp.Space := Submodule.inclusion (show V ≤ hp.dom from fun _ => hv _)
  have hconv : Tendsto (fun n => i ⟨_, hf n⟩) atTop (𝓝 ⟨_, hx⟩) := hp.tendsto_iff.mpr ht
  obtain ⟨⟨y, hy⟩, e⟩ := i.range.closed_of_finiteDimensional.mem_of_tendsto hconv
    (.of_forall fun n => ⟨_, rfl⟩)
  rwa [← show y = x from congrArg Gauge.Valid.Space.val e]

private theorem past_le (h : ∀ x C, q x C → p x C) :
    Past q A r ≤ Past p A r :=
  Submodule.span_mono fun _ ⟨x, ⟨c, h0, hq⟩, e⟩ =>
    ⟨x, ⟨c, h0, fun n hn => h _ _ (hq n hn)⟩, e⟩

private theorem stable_le (h : ∀ x C, q x C → p x C) :
    Stable q A r ≤ Stable p A r :=
  Submodule.span_mono fun _ ⟨c, hc⟩ => ⟨c, fun n => h _ _ (hc n)⟩

/-- Intertwine the low and high projection and close by density. -/
private theorem past_eq (h : ∀ x C, q x C → p x C)
    (hd : ∀ x, p.mem x → ∃ f : ℕ → E, (∀ n, q.mem (f n)) ∧ p.Tendsto f atTop x)
    [FiniteDimensional ℝ (Past q A r)] {lo hi : Module.End ℝ E}
    (hp : p.Valid) (hs : p.Separated) (hl : Projects p A r lo)
    (hb : (p.op p).mem lo) (hh : Projects q A r hi)
    (hsplit : ∀ x, q.mem x → x - hi x ∈ Stable q A r) :
    Past q A r = Past p A r := by
  apply le_antisymm (past_le h)
  intro x hx
  have hm := past_mem hp hx
  obtain ⟨f, hf, ht⟩ := hd x hm
  apply mem_of_tendsto hp hs (fun _ hy => past_mem hp (past_le h hy)) hm
    (fun n => hh.mem (f n))
  obtain ⟨C, hc, hb⟩ := hb
  intro ε hε
  filter_upwards [ht (ε / (C + 1)) (by positivity)] with n hn
  have e := hl.kill (stable_le h (hsplit _ (hf n)))
  rw [map_sub, hl.fixes (past_le h (hh.mem _)), sub_eq_zero] at e
  have bound := hb hn
  rw [map_sub, hl.fixes hx, e] at bound
  exact hp.mono bound (by field_simp; linarith)

end General

private theorem dense_states [StateAPI] {c : Shop} (hc : c.Good)
    (hst : ∃ st, c.Accepts st) (s : ℝ)
    (x : Phase (I → ℝ)) (hx : (c.state 32 0).mem x) :
    ∃ f : ℕ → Phase (I → ℝ), (∀ n, (c.state s 0).mem (f n)) ∧
      (c.state 32 0).Tendsto f atTop x := by
  obtain ⟨st, hst⟩ := hst
  let D : Drum := ⟨1, st, 0, 1⟩
  have hd : D.Good c := ⟨zero_lt_one, hst.out, hst.inner 0⟩
  refine ⟨_, ?_, StateAPI.low_tendsto hc hd (by norm_num) hx⟩
  intro n
  exact StateAPI.low_state hc ⟨zero_lt_one, hst.out, hst.inner 0⟩ hx s

private theorem clean32 [PastAPI] [DecidableEq I] {l : Machine I} {c : Shop} {P r : ℝ}
    (h : l.Post c P r) (hc : l.Cold c P 32 0) :
    Clean (c.state 32 0) (c.state 32 0) (l.monoMap c P) 0 := by
  have hr := h.ready.reg
  rw [Machine.threshold] at hr
  simpa using PastAPI.clean h (by norm_num) (by linarith) hc

public theorem makeAPI [PastAPI] [Dichotomy] [StateAPI] : API where
  exists_mic _ := mic_exists
  extend_mic R hle h _ := mic_extend R hle h
  fd h _ hc hb := ((clean32 h hc).ancient (mul_pos hb (zero_lt_one.trans_le h.period))).fd
  higher {I} _ _ {l c P r β s} h hst hc hb hg hs hr hh := by
    have pos := mul_pos hb (zero_lt_one.trans_le h.period)
    have hi := PastAPI.clean h (le_trans (by norm_num) hs) hr hh
    rw [zero_mul] at hi
    have le (x : Phase (I → ℝ)) (C : ℝ) (hx : c.state s 0 x C) := Shop.state_of_le hx hs
    have gap := Disjoint.mono (past_le le) (stable_le le) hg
    obtain ⟨_, low⟩ := (clean32 h hc).split pos hg
    obtain ⟨_, high⟩ := hi.split pos gap
    have := high.fd
    exact ⟨gap, past_eq le (dense_states h.ready.shop hst s)
      Shop.state_valid Shop.state_sep low.projects ⟨_, low.proj_bound⟩
      high.projects (fun _ => high.stable)⟩

/-! ## Complex multiplier gap test

Suppose a scalar multiplier `z` has modulus `exp r`, and we have a gap
slightly below (at rate `s < r`). To show `z` is not an eigenvalue
it suffices to solve
`z q = A (q - y)` for every real `y` in that fast space:
the gap splitting projection commutes with `A` on `q`, and this proves
surjectivity of `A - z` on a finite dimensional space containing all
potential eigenvectors.
-/

section Tests

variable {E : Type} [AddCommGroup E] [Module ℝ E] {p : Gauge E}
  {A : Module.End ℝ E} {r s M : ℝ}

open Real (exp)

private theorem avoid_test (h : Split p p A s M) (z : ℂ) (hz : exp s ≤ ‖z‖)
    (ht : ∀ y ∈ Past p A s, ∃ q : Cx E, (∀ w, p.mem (q w)) ∧
      ∀ w : ℂ, q (w * z) = A (q w - w.re • y)) :
    Avoid p A z := by
  let W := Cx.subspace (Past p A s)
  let L := Cx.map A - z • (LinearMap.id (R := ℂ))
  let l : W →ₗ[ℂ] W := L.restrict fun q hq =>
    W.sub_mem (fun w => h.bij.mapsTo (hq w)) (W.smul_mem _ hq)
  have hreal (x) (hx : x ∈ Past p A s) : ∃ qof : W, (l qof).val = Cx.single x := by
    obtain ⟨y, hy, rfl⟩ := h.bij.surjOn hx
    obtain ⟨q, hm, he⟩ := ht y hy
    refine ⟨⟨Cx.map (Green.proj p A s) q, fun w => h.projects.mem _⟩, Cx.ext fun w => ?_⟩
    change A (Green.proj p A s (q w)) - Green.proj p A s (q (w * z)) = _
    rw [Cx.single_apply, he, map_sub, map_sub, map_smul, map_smul,
      h.comm (hm w), h.projects.fixes hx, sub_sub_cancel]
  have surj : Function.Surjective l := by
    rintro ⟨x, hx⟩
    obtain ⟨u, hu⟩ := hreal x.re (hx _)
    obtain ⟨v, hv⟩ := hreal x.im (hx _)
    exact ⟨u + Complex.I • v, Subtype.ext (by
      rw [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower, hu, hv]
      exact x.split.symm)⟩
  intro x hx he
  have := h.fd
  have hz' : (⟨x, h.eigen hz hx he⟩ : W) = 0 := by
    apply LinearMap.injective_iff_surjective.mpr surj
    rw [map_zero]
    exact Subtype.ext (sub_eq_zero.mpr he.symm)
  exact congrArg Subtype.val hz'

/-- Prove the gap by testing sufficiently regular states, using one
lower rate at some unspecified gap. -/
private theorem gap_test [PastAPI] [API] [Dichotomy] [DecidableEq I]
    {l : Machine I} {c : Shop} {P r β s : ℝ}
    (h : l.Post c P r) (hst : ∃ st, c.Accepts st)
    (hc : l.Cold c P 32 0) (hb : 0 < β)
    (hs : 32 ≤ s) (hr : s ≤ r + 1) (hh : l.Cold c P s 0)
    (ht : ∀ (z : ℂ), ‖z‖ = exp (β * P) →
      ∀ y : Phase (I → ℝ), (c.state s 0).mem y →
        ∃ q : Cx (Phase (I → ℝ)), (∀ w, (c.state 32 0).mem (q w)) ∧
          ∀ w : ℂ, q (w * z) = l.monoMap c P (q w - w.re • y)) :
    Gap l c P β := by
  have hP := zero_lt_one.trans_le h.period
  have pos := mul_pos hb hP
  have clean := clean32 h hc
  obtain ⟨r, _, hr0, h1, h2, g, _⟩ := clean.gaps le_rfl pos
  obtain ⟨_, split⟩ := clean.split hr0 g
  have e := API.higher h hst hc (div_pos hr0 hP) (by
    rw [Gap, div_mul_cancel₀ _ hP.ne']; exact g) hs hr hh
  rw [Fast, div_mul_cancel₀ _ hP.ne'] at e
  refine (clean.ancient pos).gap_iff.mpr fun z hz =>
    avoid_test split z (hz ▸ Real.exp_le_exp.mpr (h1.trans h2).le)
      (fun _ hy => ht z hz.symm _ (past_mem Shop.state_valid (e.2.symm ▸ hy)))

/-! ## Real sign test -/

/-- Left inverse estimate at any real multiplier on a gap circle.
Apply Green to the two-sided geometric sequence. -/
private theorem coercive (hp : p.Valid) (h : Split p p A s M)
    {x : ℝ} (hx : |x| = exp s) {v : E} (hv : p.mem v)
    {b : ℝ} (hb : p (x • v - A v) b) :
    p.norm v ≤ (M / exp s) * b := by
  have he := Real.exp_pos s
  have hne := abs_pos.mp (hx.symm ▸ he)
  have hw (n : ℤ) : |x ^ n| = weight s n := by
    rw [abs_zpow, hx, weight, mul_comm, Real.exp_mul, Real.rpow_intCast]
  let u (n : ℤ) := x ^ n • v
  have hu : (full p s).mem u := by
    obtain ⟨c, hc⟩ := hv
    exact ⟨c, hp.nonneg hc, fun n _ => by rw [mul_comm, ← hw]; exact hp.smul _ hc⟩
  have hd : full p s (defect A u) (b / exp s) := by
    refine ⟨div_nonneg (hp.nonneg hb) he.le, fun n _ => ?_⟩
    have hd := hp.smul (x ^ (n-1)) hb
    dsimp [defect_apply, u]
    rw [map_smul]
    rw [smul_sub, smul_smul, zpow_sub₀ hne, zpow_one, div_mul_cancel₀ _ hne,
      abs_div, hw, hx, div_mul_eq_mul_div, mul_comm _ b] at hd
    rw [zpow_sub₀ hne, zpow_one, div_mul_eq_mul_div]
    exact hd
  have bound := full_at (h.green_bound.2 hd) 0
  rw [green_defect hp h.gap hu] at bound
  simpa [u, div_mul_eq_mul_div, mul_div_assoc] using hp.norm_le bound

private theorem coercive_near (hp : p.Valid) (h : Split p p A s M)
    {x : ℝ} (hx : |x| = exp s) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ y : ℝ in 𝓝 x, ∀ v, p.mem v → ∀ b, p (y • v - A v) b →
      p.norm v ≤ K * b := by
  let C := M / exp s
  refine ⟨2 * C, by have := h.nonneg; unfold C; positivity, ?_⟩
  have ht : Tendsto (fun y => C * |x - y|) (𝓝 x) (𝓝 0) := by
    simpa using (show ContinuousAt (fun y => C * |x - y|) x from by fun_prop).tendsto
  filter_upwards [ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with y hy v hv b hb
  have hb' := hp.add (hp.smul (x-y) (hp.self hv)) hb
  rw [sub_smul, sub_add_sub_cancel] at hb'
  have h1 : p.norm v ≤ C * (|x-y| * p.norm v + b) := coercive hp h hx hv hb'
  linarith only [h1, mul_le_mul_of_nonneg_right hy.le (hp.norm_nonneg v)]

/--
Semantics: `R x a v` indicates a solve at multiplier `x`, driven by `a`
times some fixed column, reading one under some fixed observation,
with initial state `v`. Subtracting any two such solves (after
scaling to the same input) gives homogeneous evolution by `A`,
and the observation on such differences is controlled by initial size.
-/
private structure Differences (p : Gauge E) (A : Module.End ℝ E)
    (R : ℝ → ℝ → E → Prop) (C : ℝ) : Prop where
  mem : ∀ ⦃x a v⦄, R x a v → p.mem v
  nonneg : 0 ≤ C
  diff : ∀ ⦃x a v y b w⦄, R x a v → R y b w → ∀ c d : ℝ, c * a = d * b →
    A (c • v - d • w) = c • x • v - d • y • w ∧
    |c - d| ≤ C * p.norm (c • v - d • w)

variable {R : ℝ → ℝ → E → Prop} {C x a : ℝ} {v : E}

private theorem differences_ne (D : Differences p A R C)
    (hp : p.Valid) (h : Split p p A s M)
    (hx : |x| = exp s) (hv : R x a v) : a ≠ 0 := by
  rintro rfl
  obtain ⟨he, hb⟩ := D.diff hv hv 1 0 (by simp)
  simp at he hb
  have hc := coercive hp h hx (D.mem hv) (b := 0) (by rw [he, sub_self]; exact hp.zero)
  rw [mul_zero] at hc
  rw [hc.antisymm (hp.norm_nonneg _), mul_zero] at hb
  exact not_le.mpr zero_lt_one hb

/-- Compare responses at two nearby multipliers by scaling both
to the unit column. Coercivity controls the difference, hence the
difference of reciprocal amplitudes, by (distance in multiplier)
times a constant from the *fixed* response at the base point. -/
private theorem differences_trap (D : Differences p A R C)
    (hp : p.Valid) (h : Split p p A s M)
    (hx : |x| = exp s) (hv : R x a v) :
    ∃ L, ∀ᶠ y : ℝ in 𝓝 x, ∀ b w, R y b w → b ≠ 0 →
      |a⁻¹ - b⁻¹| ≤ L * |y - x| := by
  obtain ⟨K, _, hk⟩ := coercive_near hp h hx
  refine ⟨C * K * (|a⁻¹| * p.norm v), ?_⟩
  have ha := differences_ne D hp h hx hv
  filter_upwards [hk] with y hy b w hw hb
  obtain ⟨he, ht⟩ := D.diff hv hw a⁻¹ b⁻¹ (by rw [inv_mul_cancel₀ ha, inv_mul_cancel₀ hb])
  rw [mul_right_comm (C * K), mul_assoc, mul_assoc C]
  refine ht.trans (mul_le_mul_of_nonneg_left (hy _ ?_ _ ?_) D.nonneg)
  · exact hp.sub_mem (hp.smul_mem _ (D.mem hv)) (hp.smul_mem _ (D.mem hw))
  · rw [he, smul_sub, smul_comm y b⁻¹, sub_sub_sub_cancel_right, smul_comm a⁻¹,
      ← sub_smul]
    exact hp.smul _ (hp.smul _ (hp.self (D.mem hv)))

private theorem sign_test (D : Differences p A R C) (hp : p.Valid)
    {J : Set ℝ} (hJ : IsPreconnected J)
    (hs : ∀ x ∈ J, ∃ s M, |x| = exp s ∧ Split p p A s M)
    (ht : ∀ x ∈ J, ∃ a v, R x a v)
    {x y a b : ℝ} {v w : E} (hx : x ∈ J) (hy : y ∈ J)
    (ha : R x a v) (hb : R y b w) : 0 < a * b := by
  choose! u z hz using ht
  have hn t (h : t ∈ J) : u t ≠ 0 := by
    obtain ⟨_, _, e, hs⟩ := hs t h
    exact differences_ne D hp hs e (hz t h)
  have e t c q (h : t ∈ J) (hc : R t c q) : c = u t := by
    obtain ⟨_, _, e, hs⟩ := hs t h
    obtain ⟨_, ht⟩ := differences_trap D hp hs e hc
    simpa [sub_eq_zero] using ht.self_of_nhds _ _ (hz t h) (hn t h)
  rw [e x a v hx ha, e y b w hy hb]
  have hc : ContinuousOn (fun t => (u t)⁻¹) J := by
    intro t h
    obtain ⟨_, _, e, hs⟩ := hs t h
    obtain ⟨L, ht⟩ := differences_trap D hp hs e (hz t h)
    have hL : Tendsto (fun y => L * |y - t|) (𝓝[J] t) (𝓝 0) := by
      simpa using (show ContinuousWithinAt (fun y => L * |y - t|) J t from
        by fun_prop).tendsto
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hL)
    filter_upwards [ht.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y ht hy
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact ht _ _ (hz y hy) (hn y hy)
  have hu : ContinuousOn u J := by
    change ContinuousOn u⁻¹ J at hc
    simpa using hc.inv₀ (fun t h => inv_ne_zero (hn t h))
  by_contra! h
  have : (0 : ℝ) ∈ u '' J := by
    rcases mul_nonpos_iff.mp h with h|h
    · exact hJ.intermediate_value hy hx hu ⟨h.2, h.1⟩
    · exact hJ.intermediate_value hx hy hu h
  obtain ⟨t, ht, eq⟩ := this
  exact hn t ht eq

end Tests

open Real (exp)

/-- Opposite real signs at two multipliers in a connected set force
a drop in fast rank between bounding rates. Indeed if rank stayed
the same every intermediate rate would also be a gap, giving
nonvanishing of the real response and continuity in the multiplier. -/
private theorem drop_test [PastAPI] [Dichotomy] [DecidableEq I]
    {l : Machine I} {c : Shop} {P r α β : ℝ}
    (h : l.Post c P r) (hc : l.Cold c P 32 0)
    (hα : 0 < α) (hβ : α ≤ β) (hg : Gap l c P β)
    {J : Set ℝ} (hJ : IsPreconnected J)
    (hz : ∀ x ∈ J, |x| ∈ Icc (exp (α * P)) (exp (β * P)))
    {R : ℝ → ℝ → Phase (I → ℝ) → Prop} {C : ℝ}
    (D : Differences (c.state 32 0) (l.monoMap c P) R C)
    (ht : ∀ x ∈ J, ∃ a v, R x a v)
    {x y a b : ℝ} {v w : Phase (I → ℝ)} (hx : x ∈ J) (hy : y ∈ J)
    (ha : R x a v) (hb : R y b w) (hs : a * b ≤ 0) :
    rank l c P β < rank l c P α := by
  by_contra! hle
  have hP := zero_lt_one.trans_le h.period
  have pos := mul_pos hα hP
  have clean := clean32 h hc
  have := (clean.ancient pos).fd
  have e := Submodule.eq_of_le_of_finrank_le (fast_anti l c hP.le hβ) hle
  refine hs.not_gt (sign_test D clean.vp hJ ?_ ht hx hy ha hb)
  intro z hmem
  obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc
    (mul_le_mul_of_nonneg_right hβ hP.le) Real.continuous_exp.continuousOn (hz z hmem)
  obtain ⟨M, hM⟩ := clean.split (pos.trans_le hs.1) <| Disjoint.mono
    ((past_anti clean.vp hs.1).trans e.ge) (stable_mono clean.vp hs.2) hg
  exact ⟨s, M, hs'.symm, hM⟩

end

section
open SmoothBranching.Extensions

open _root_.Set Ha WJ Storm
open Real (exp)
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I]

open Ground _root_.Filter Topology

variable {L : Ground (LC I ℝ)} {P r s : ℝ} {k : ℕ}

private theorem uncurry_germ {E : Type} {f g : Ground E}
    {t : ℝ} (h : f =ᶠ[𝓝 t] g) (x : V 3) :
    f.uncurry =ᶠ[𝓝 (tx t x)] g.uncurry := by
  have ht : Tendsto (fun y : V 4 => y 0) (𝓝 (tx t x)) (𝓝 t) := by
    simpa using (continuous_apply 0).tendsto (tx t x)
  filter_upwards [ht.eventually h] with y e
  exact congrFun e _

/-! ## Twist extension for test forcing -/

private theorem twist_extension (hP : 0 < P) {z : ℂ} (hz : z ≠ 0)
    {f : Ground (I → ℂ)} (hf : f.Class k univ)
    (hp : f.Per univ) (hs : InBall r f) (h0 : f =ᶠ[𝓝 0] 0) (h1 : f =ᶠ[𝓝 P] 0) :
    ∃ g, Probe r P z k g ∧ EqOn g f (Icc 0 P) := by
  let g : Ground (I → ℂ) := fun t => z ^ ⌊t / P⌋ • f (t - ⌊t / P⌋ * P)
  have ht : Twist P z g := by
    intro t
    dsimp [g]
    rw [add_div, div_self hP.ne', Int.floor_add_one,
      Int.cast_add, Int.cast_one, add_mul, one_mul, add_sub_add_right_eq_sub,
      zpow_add₀ hz, zpow_one, smul_smul, mul_comm z]
  have he {t} (hm : t ∈ Ico 0 P) : g t = f t := by
    have : ⌊t / P⌋ = 0 := Int.floor_eq_zero_iff.mpr
      ⟨div_nonneg hm.1 hP.le, (div_lt_one hP).mpr hm.2⟩
    simp [g, this]
  have hg {t} (hm : t ∈ Ico 0 P) : g =ᶠ[𝓝 t] f := by
    rcases hm.1.eq_or_lt with e|h
    · subst t
      have hp : Tendsto (fun t => t + P) (𝓝 0) (𝓝 P) := by
        simpa using (continuous_id.add_const P).tendsto 0
      filter_upwards [h0, hp.eventually h1, hp.eventually_const_lt hP, gt_mem_nhds hP]
        with t h0 h1 htp ht'
      rcases lt_or_ge t 0 with hn|hn
      · apply smul_right_injective _ hz
        dsimp only
        rw [← ht, he ⟨htp.le, by linarith⟩, h1, h0]
        simp
      · exact he ⟨hn, ht'⟩
    · filter_upwards [Ioo_mem_nhds h hm.2] with t ht using he ⟨ht.1.le, ht.2⟩
  have hc : g.Class k (Ico 0 P) := fun _ hm x =>
    (hf _ (mem_univ _) x).congr_of_eventuallyEq (uncurry_germ (hg hm) x)
  refine ⟨g, ⟨?_, ?_, ht, ?_⟩, ?_⟩
  · intro t _ x
    obtain ⟨n, hn, _⟩ := existsUnique_sub_zsmul_mem_Ico hP t 0
    have hd : MapsTo (· + -(n * P)) {t} (Ico 0 P) :=
      mapsTo_singleton.mpr (by simpa [zsmul_eq_mul, sub_eq_add_neg] using hn)
    have e : g = z ^ n • advance (-(n * P)) g := by
      funext t
      rw [Pi.smul_apply, advance_apply, ← ht.int hz, neg_add_cancel_right]
    rw [e]
    exact (hc.advance hd t rfl x).const_smul (z ^ n)
  · intro t _ x q
    simp only [g, Pi.smul_apply, hp _ (mem_univ _) x q]
  · intro t x hx
    simp [g, hs _ x hx]
  · intro t hm
    rcases hm.2.eq_or_lt with e|h
    · subst t
      simpa [he (show 0 ∈ Ico 0 P from ⟨le_rfl, hP⟩),
        h0.eq_of_nhds, h1.eq_of_nhds] using ht 0
    · exact he ⟨hm.1, h⟩

/-! ## Interior cut -/

variable {u v : Ground (I → ℝ)}

private theorem pair_germ {t : ℝ} (h : u =ᶠ[𝓝 t] v) : u.pair t = v.pair t :=
  Prod.ext h.eq_of_nhds (funext fun x =>
    EventuallyEq.deriv_eq (h.mono fun _ e => congrFun e x))

private theorem op_germ {t : ℝ} {T : Set ℝ}
    (hu : u.Class 2 T) (hv : v.Class 2 T)
    (ht : T ∈ 𝓝 t) (he : u =ᶠ[𝓝 t] v) :
    (mach L .off).op u =ᶠ[𝓝 t] (mach L .off).op v := by
  filter_upwards [ht, he.eventually_nhds] with t ht he
  funext x
  rw [mach_off _ hu ht, mach_off _ hv ht]
  change u =ᶠ[𝓝 t] v at he
  have e := uncurry_germ he x
  have hj : u.j2 t x = v.j2 t x := Prod.ext
    (Prod.ext (congrFun he.eq_of_nhds x) (funext fun _ => e.pd_eq))
    (funext fun i => funext fun j => e.pds_eq (l := [i,j]))
  rw [hj]

private theorem clip (hP : 0 < P)
    (hu : (mach L .off).Sol (fshop r) s (Icc 0 (2*P)) 0 u)
    (hc : u.Class k (Ioo 0 (2*P))) :
    ∃ v : Ground (I → ℝ), v.Class k univ ∧ v.Per univ ∧ InBall r v ∧
      v =ᶠ[𝓝 0] 0 ∧ v =ᶠ[𝓝 P] u := by
  obtain ⟨d, hd, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Ioo_mem_nhds hP (by linarith : P < 2*P))
  let χ : ContDiffBump P := ⟨d / 2, d, half_pos hd, half_lt_self hd⟩
  let v : Ground (I → ℝ) := fun t => χ t • u t
  have hoff {t} (ht : t ∉ Ioo 0 (2*P)) : v =ᶠ[𝓝 t] 0 := by
    have e : t ∉ tsupport χ := by rw [χ.tsupport_eq]; exact fun hm => ht (h hm)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp e] with x hx
    simp [v, hx]
  refine ⟨v, ?_, ?_, ?_, hoff (fun h => (lt_irrefl _ h.1)), ?_⟩
  · intro t _ x
    by_cases ht : t ∈ Ioo 0 (2*P)
    · have hχ : ContDiff ℝ k (fun y : V 4 => χ (y 0)) :=
        (χ.contDiff (n := k)).comp (contDiff_apply ..)
      exact hχ.contDiffAt.smul (hc t ht x)
    · exact contDiffAt_const.congr_of_eventuallyEq (uncurry_germ (hoff ht) x)
  · intro t _ x q
    by_cases ht : t ∈ Ioo 0 (2*P)
    · obtain ⟨_, hw⟩ := hu.wave
      exact (congrArg (χ t • ·) ((hw.pair _ (Ioo_subset_Icc_self ht)).1.per x q))
    · rw [(hoff ht).eq_of_nhds]; rfl
  · intro t x hx
    by_cases ht : t ∈ Ioo 0 (2*P)
    · rw [show v t x = χ t • u t x from rfl,
        (hu.fits t (Ioo_subset_Icc_self ht)).1.2 x hx, smul_zero]
    · rw [(hoff ht).eq_of_nhds]; rfl
  · filter_upwards [χ.eventuallyEq_one] with t ht
    simp [v, ht]

private structure Regular (r : ℝ) (k : ℕ) (V : Ground (I → ℂ)) : Prop where
  smooth : V.Class k univ
  per : V.Per univ
  supp : InBall r V

private theorem op_zero (hu : (mach L .off).Sol (fshop r) s (Icc 0 (2*P)) 0 u) :
    EqOn ((mach L .off).op u) 0 (Icc 0 (2*P)) :=
  fun _ ht => funext fun x => hu.eqn _ ht (mem_univ x)

/--
Produce a regular twisted test forcing `G`: agreeing on the first period
with the wave operator applied to the clipped field `V`. The latter
starts at zero and ends unchanged from the homogeneous evolution `u`
started on the double slab.
-/
private theorem cut_probe (hP : 0 < P) {z : ℂ} (hz : z ≠ 0)
    (hL : L.Class k univ) (hp : L.Per univ)
    (hu : (mach L .off).Sol (fshop r) s (Icc 0 (2*P)) 0 u)
    (hc : u.Class (k + 2) (Ioo 0 (2*P))) :
    ∃ V G, Regular r (k + 2) V ∧ Probe r P z k G ∧
      EqOn G (op L .off V) (Icc 0 P) ∧
      (∀ w, (pairing V w).pair 0 = 0) ∧
      ∀ w, (pairing V w).pair P = w.re • u.pair P := by
  obtain ⟨v, hv, hvp, hvs, h0, h1⟩ := clip hP hu hc
  let V := pairing.symm (Cx.single v)
  have e (w) : pairing V w = w.re • v := by
    rw [pairing.apply_symm_apply, Cx.single_apply]
  have hV : Regular r (k + 2) V := by
    refine ⟨Class_of_pairing ?_, Per_of_pairing ?_, InBall.of_pairing ?_⟩ <;>
      intro w <;> rw [e]
    · exact hv.smul _
    · exact fun t ht x q => congrArg (w.re • ·) (hvp t ht x q)
    · exact hvs.smul _
  have hd : Regular r k (op L .off V) := by
    rw [op_off _ (hV.smooth.of_le (by omega))]
    exact ⟨Class_wcC hL hV.smooth, per_wcC hp hV.per, hV.supp.wcC L⟩
  have hv' := hv.of_le (show 2 ≤ k + 2 by omega)
  have hvan (t₀) (h : (mach L .off).op v =ᶠ[𝓝 t₀] 0) :
      op L .off V =ᶠ[𝓝 t₀] 0 := by
    filter_upwards [h] with t ht
    funext x
    refine project_ext fun w => ?_
    rw [← pairing_project, pairing_op, e, map_smul, Pi.smul_apply, ht]
    simp
  have hext := twist_extension hP hz hd.smooth hd.per hd.supp
    (hvan 0 (by simpa using op_germ (L := L) hv' .zero univ_mem h0))
    (hvan P (by
      have h := Icc_mem_nhds hP (by linarith : P < 2*P)
      refine (op_germ (hv'.mono (subset_univ _)) hu.smooth h h1).trans ?_
      exact mem_of_superset h (fun _ ht => op_zero hu ht)))
  obtain ⟨G, hG, he⟩ := hext
  have hv1 := hv'.of_le (by decide : 1 ≤ 2)
  refine ⟨V, G, hV, hG, he, fun w => ?_, fun w => ?_⟩ <;>
    rw [e, hv1.pair_smul _ (mem_univ _)]
  · rw [pair_germ h0, pair_zero, smul_zero]
  · rw [pair_germ h1]

private theorem coefficients (h : (mach L .off).Post (fshop r) P s) :
    L.Per univ ∧ ∀ t x, (L t x).a 0 0 = -1 := by
  obtain ⟨_, hr⟩ := h.ready
  refine ⟨?_, fun t x => (hr.path.hyp t (mem_univ t)).time x⟩
  have inj : Function.Injective (LC.toComplex (I := I)) := by
    intro a b e
    rw [LC.toComplex, LC.toComplex, Prod.mk.injEq, Prod.mk.injEq] at e
    exact Prod.ext e.1 (Prod.ext (funext fun i => Matrix.ext fun j v =>
      Complex.ofReal_injective (Matrix.ext_iff.mpr (congrFun e.2.1 i) j v))
      (Matrix.ext fun j v => Complex.ofReal_injective (Matrix.ext_iff.mpr e.2.2 j v)))
  exact fun t ht x q => inj ((hr.path.tor t ht).per x q)

/-! ## Differences estimate for the real border -/

open MeasureTheory

variable {ψ col : Ground (I → ℝ)}

private theorem readL_smul (c : ℝ) : readL P ψ (c • u) = c * readL P ψ u := by
  simp only [readL, Ground.uncurry_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c,
    ← Finset.mul_sum, integral_const_mul]

private theorem readL_sub (hψ : ContinuousOn ψ.uncurry (cell P))
    (hu : u.Class 1 (Icc 0 P)) (hv : v.Class 1 (Icc 0 P)) :
    readL P ψ (u - v) = readL P ψ u - readL P ψ v := by
  have hi {w : Ground (I → ℝ)} (hw : w.Class 1 (Icc 0 P)) :
      IntegrableOn (fun x => ∑ i, ψ.uncurry x i * w.uncurry x i) (cell P) := by
    have hc : ContinuousOn w.uncurry (cell P) :=
      hw.contDiffOn.continuousOn.mono (fun _ hx => hx.1)
    apply ContinuousOn.integrableOn_compact (compact_cell _)
    fun_prop
  simpa only [readL, Ground.uncurry_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    using integral_sub (hi hu) (hi hv)

private def response (m : Machine I) (c : Shop) (P : ℝ) (ψ col : Ground (I → ℝ))
    (x a : ℝ) (v : Phase (I → ℝ)) : Prop :=
  ∃ u, m.Sol c 32 (Icc 0 P) (a • col) u ∧ readL P ψ u = 1 ∧
    trace 0 u = v ∧ trace P u = x • v

section Estimate

variable [RunAPI] {m : Machine I} {c : Shop}

private theorem response_bound (h : m.Post c P s)
    (hψ : ContinuousOn ψ.uncurry (cell P)) :
    ∃ B, 0 ≤ B ∧ ∀ u, m.Sol c 32 (Icc 0 P) 0 u →
      |readL P ψ u| ≤ B * (c.state 32 0).norm (u.pair 0) := by
  have hP := zero_lt_one.trans_le h.period
  have hs : m.Reaches s 32 := by
    have := h.ready.reg
    rw [Machine.threshold] at this
    exact Or.inl (by linarith)
  obtain ⟨K, he⟩ := ((h.ready.mono (subset_univ _)).can hs).estimate hP
    Machine.aligned_zero (by norm_num)
  obtain ⟨D, hd⟩ := (compact_cell _).exists_bound_of_continuousOn hψ
  let C := volume.real (cell P) * Fintype.card I * |D| * (Micro.embedC 3 32 * K)
  refine ⟨|C|, abs_nonneg _, fun u hu => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self C)
    (Shop.state_valid.norm_nonneg _))
  unfold C
  rw [mul_assoc, mul_assoc (Micro.embedC _ _)]
  refine readL_bound (abs_nonneg _) (fun _ hx => (hd _ hx).trans (le_abs_self _)) ?_
  intro x hx
  have hm := hu.pair_mem (left_mem_Icc.mpr hP.le)
  have hw := he.hom (hu.of_le (by norm_num)) (Shop.state_valid.self hm).2
  exact (hw.pair _ hx.1).1.norm_le_sob (by norm_num) (sp x)

private theorem trace_cycle (h : m.Post c P s)
    (hu : m.Sol c 32 (Icc 0 P) 0 u) :
    m.monoMap c P (trace 0 u) = trace P u := by
  have hp := zero_lt_one.trans_le h.period
  rw [hu.class_one.trace_eq (left_mem_Icc.mpr hp.le),
    hu.class_one.trace_eq (right_mem_Icc.mpr hp.le)]
  exact ((h.ready.mono (subset_univ _)).eq_cycle hp Machine.aligned_zero
    (hu.of_le (by norm_num)) rfl).symm

private theorem response_diff (h : m.Post c P s)
    (hψ : ContinuousOn ψ.uncurry (cell P)) (col : Ground (I → ℝ)) :
    ∃ B, Differences (c.state 32 0) (m.monoMap c P) (response m c P ψ col) B := by
  obtain ⟨B, hb, he⟩ := response_bound h hψ
  have hp := left_mem_Icc.mpr (zero_le_one.trans h.period)
  refine ⟨B, ?_, hb, ?_⟩
  · rintro _ _ _ ⟨u, hu, _, rfl, _⟩
    rw [hu.class_one.trace_eq hp]
    exact hu.pair_mem hp
  · rintro x a _ y b _ ⟨u, hu, ru, rfl, eu⟩ ⟨v, hv, rv, rfl, ev⟩ i j e
    have hw := (hu.smul i).sub (hv.smul j)
    rw [smul_smul, smul_smul, e, sub_self] at hw
    have em := trace_cycle h hw
    simp only [map_sub, map_smul, eu, ev] at em
    have hr := he _ hw
    rw [readL_sub hψ (hu.class_one.smul _) (hv.class_one.smul _),
      readL_smul, readL_smul, ru, rv, mul_one, mul_one] at hr
    rw [← hw.class_one.trace_eq hp, map_sub, map_smul, map_smul] at hr
    exact ⟨by simpa only [map_sub, map_smul] using em, hr⟩

end Estimate

/-! ## Machine realization and seams -/

variable [QualAPI] {U V : Ground (I → ℂ)} {z : ℂ}

private theorem regular_sol (hP : 0 < P) (h : Regular r k U) (hk : 33 ≤ k)
    (L : Ground (LC I ℝ)) (w : ℂ) :
    (mach L .off).Sol (fshop r) 32 (Icc 0 P) (pairing (op L .off U) w) (pairing U w) := by
  simpa using QualAPI.sol hP (s := 32) (by decide)
    ((h.smooth.of_le hk).mono (subset_univ _)) (fun t _ => h.per t (mem_univ _)) h.supp L .off w

private theorem probe_sol (hP : 0 < P) (h : Probe r P z 100 U)
    (L : Ground (LC I ℝ)) (w : ℂ) :
    (mach L .off).Sol (fshop r) 32 (Icc 0 P) (pairing (op L .off U) w) (pairing U w) :=
  regular_sol hP ⟨h.smooth, h.per, h.supp⟩ (by decide) L w

private theorem trace_seam (h : Probe r P z 100 U) (w : ℂ) :
    trace P (pairing U w) = trace 0 (pairing U (w*z)) := by
  have hc := h.smooth.of_le (by decide : 1 ≤ 100)
  rw [(Class_pairing hc _).trace_eq (mem_univ P),
    (Class_pairing hc _).trace_eq (mem_univ 0), QualAPI.seam h.twist w]

private theorem border_response (hP : 0 < P)
    (hψ : ContinuousOn ψ.uncurry (cell P)) {x : ℝ} {a : ℂ}
    (h : Border L r P ψ col x a) :
    ∃ v, response (mach L .off) (fshop r) P ψ col x a.re v := by
  obtain ⟨U, hU, hr, he⟩ := h
  refine ⟨_, pairing U 1, (probe_sol hP hU L 1).congr_force ?_, ?_, rfl, ?_⟩
  · intro t ht y _
    funext i
    rw [pairing_apply, he ht]
    simp
  · have hc : ContinuousOn U.uncurry (cell P) :=
      hU.smooth.contDiffOn.continuousOn.mono (fun _ _ => mem_univ _)
    have e : pairing U 1 = (fun t x i => (U t x i).re) :=
      funext fun _ => funext fun _ => funext fun _ => pairing_re ..
    rw [e, ← read_re hψ hc, hr, Complex.one_re]
  · rw [trace_seam hU, show 1 * (x : ℂ) = x • (1 : ℂ) by simp, map_smul, map_smul]

variable [RunAPI]

/-- Subtract the clipped field from the twisted test solution to
deduce the required algebraic relation at the seam. -/
private theorem jump (h : (mach L .off).Post (fshop r) P s)
    (hU : Probe r P z 100 U) (hV : Regular r k V) (hk : 33 ≤ k)
    (he : EqOn (op L .off U) (op L .off V) (Icc 0 P))
    (h0 : ∀ w, (pairing V w).pair 0 = 0)
    {y : Phase (I → ℝ)}
    (h1 : ∀ w, (pairing V w).pair P =
      w.re • (mach L .off).monoMap (fshop r) P (-y)) :
    ∃ q : Cx (Phase (I → ℝ)), (∀ w, ((fshop r).state 32 0).mem (q w)) ∧
      ∀ w : ℂ, q (w * z) =
        (mach L .off).monoMap (fshop r) P (q w - w.re • y) := by
  have hp := zero_lt_one.trans_le h.period
  have hleft := left_mem_Icc.mpr hp.le
  refine ⟨Cx.map (trace 0) (pairing U), fun w => ?_, fun w => ?_⟩
  · have hu := probe_sol hp hU L w
    rw [Cx.map_apply, hu.class_one.trace_eq hleft]
    exact hu.pair_mem hleft
  · have hv := regular_sol hp hV hk L w
    have sol : (mach L .off).Sol (fshop r) 32 (Icc 0 P) 0 (pairing U w - pairing V w) := by
      refine ((probe_sol hp hU L w).sub hv).congr_force ?_
      intro t ht x _
      rw [Pi.sub_apply, Pi.sub_apply, pairing_project, pairing_project, he ht, sub_self]
      rfl
    have e := trace_cycle h sol
    rw [map_sub, hv.class_one.trace_eq hleft, h0, sub_zero,
      map_sub, hv.class_one.trace_eq (right_mem_Icc.mpr hp.le),
      h1, trace_seam hU, map_neg, smul_neg, sub_neg_eq_add] at e
    rw [Cx.map_apply, Cx.map_apply, map_sub, map_smul, e, add_sub_cancel_right]

public theorem makeRelay [PastAPI] [Green.Dichotomy] [API] : RelayAPI where
  drop h hc hα hβ hg _ _ hψ _ _ hxy hz ht _ _ ha hb hs := by
    have hP := zero_lt_one.trans_le h.period
    obtain ⟨_, ha⟩ := border_response hP hψ ha
    obtain ⟨_, hb⟩ := border_response hP hψ hb
    refine drop_test h hc hα hβ hg isPreconnected_Icc hz
      (response_diff h hψ _).choose_spec ?_
      (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) ha hb hs
    intro t hm
    obtain ⟨_, ht⟩ := ht t hm
    exact ⟨_, border_response hP hψ ht⟩
  gap {I} _ _ {L r P s β k} h hst hc hh hL hk hs hβ ht := by
    refine gap_test h hst hc hβ ?_ ?_ hh ?_
    · have : 0 ≤ (k : ℝ) := by positivity
      linarith
    · linarith
    intro z he y hy
    have hz : z ≠ 0 := norm_pos_iff.mp (he.symm ▸ Real.exp_pos _)
    have hp := zero_lt_one.trans_le h.period
    have hp' : 0 < 2 * P := by positivity

    -- Double slab to put the tested seam time in the interior.
    let n := k + 99
    have hn : (20 : ℝ) ≤ n := by exact_mod_cast (by omega : 20 ≤ n)
    have hn' : (n : ℝ) ≤ k + 100 := by unfold n; push_cast; linarith
    have ready := h.ready.mono (subset_univ (Icc 0 (2 * P)))
    let u := (mach L .off).solve (fshop r) 0 (2*P) (-y, 0)
    obtain ⟨hu, hu0⟩ := (ready.can (Or.inl (by linarith))).solve hp'
      Machine.aligned_zero hn
      (Shop.state_mem_of_le (Shop.state_valid.neg_mem hy) hn') Shop.force_valid.zero_mem
    change u.pair 0 = -y at hu0
    have hu1 : u.pair P = (mach L .off).monoMap (fshop r) P (-y) :=
      (h.ready.mono (subset_univ _)).eq_cycle hp Machine.aligned_zero
        ((hu.of_le hn).mono (Icc_subset_Icc_right (by linarith))) hu0

    obtain ⟨hper, htime⟩ := coefficients h
    have boot := QualAPI.boot hp' (s := n) (by omega) hu.smooth hu.wave
      (hL.mono (subset_univ _)) (fun t _ => hper t (mem_univ _)) (fun t _ => htime t)
      .zero (fun _ _ _ _ => rfl) (op_zero hu)
    obtain ⟨V, G, hV, hG, eq, h0, h1⟩ := cut_probe hp hz (k := k)
      (hL.of_le (by omega)) hper hu (boot.of_le (by omega))
    obtain ⟨U, hU, he⟩ := ht z he G hG
    refine jump h hU hV (by omega) (he.symm ▸ eq) h0 (fun w => ?_)
    exact (h1 w).trans (congrArg (w.re • ·) hu1)

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Cold.makeRelay
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Cold.makeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cold
