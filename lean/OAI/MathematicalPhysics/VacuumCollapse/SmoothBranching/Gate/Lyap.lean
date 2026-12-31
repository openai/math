module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Profile
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Periodic fading gives the gate Lyapunov test

See Profile. Obtain the fiber metric by solving directly its inhomogeneous
linear periodic Lyapunov ODE. Rule out nonzero homogeneous periodic solutions,
verify symmetry and prove strict positivity, all by pairing with transported
vectors, since all such vectors vanish along a common future sequence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix

open scoped Matrix Matrix.Norms.Elementwise Topology
open Function Filter

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] public section

/-- Generator for weighted wave transport; ℓ is the frequency power. -/
def gen (q : Coeff E) (k : V 4) (a ℓ : ℝ) (v : E) : E :=
  (2 * (q.1 *ᵥ k) 0)⁻¹ •
    (q.2.2 (pureJet k v) + (∑ i, (q.2.1 i *ᵥ k) i) • v)
  - (ℓ * a) • v

def Fades (G : ℝ → E → E) : Prop :=
  ∃ T : ℝ, 0 < T ∧ ∃ c : ℝ, c < 1 ∧
    ∀ u : ℝ → E, (∀ t, HasDerivAt u (G t (u t)) t) → ∀ s, ‖u (s + T)‖ ≤ c * ‖u s‖

end

section Ode

variable {A : ℝ → E →L[ℝ] E} {b : E} {u v : ℝ → E} {s : ℝ}

private def Sol (A : ℝ → E →L[ℝ] E) (b : E) (u : ℝ → E) : Prop :=
  ∀ t, HasDerivAt u (A t (u t) + b) t

private theorem Sol.der (h : Sol A 0 u) (t : ℝ) : HasDerivAt u (A t (u t)) t := by
  simpa only [add_zero] using h t

private theorem Sol.unique (hu : Sol A b u) (hv : Sol A b v)
    (hA : Continuous A) (h : u s = v s) : u = v :=
  funext fun t => unique_linear_ode (b := fun _ => b)
    isPreconnected_univ hA.continuousOn
    (fun t _ => (hu t).hasDerivWithinAt) (fun t _ => (hv t).hasDerivWithinAt)
    (Set.mem_univ _) h (Set.mem_univ t)

private theorem Sol.add (hu : Sol A 0 u) (hv : Sol A b v) :
    Sol A b (fun t => u t + v t) :=
  fun t => by rw [map_add, add_assoc]; exact (hu.der t).add (hv t)

private theorem Sol.smul (hu : Sol A 0 u) (c : ℝ) : Sol A 0 (fun t => c • u t) :=
  fun t => by rw [map_smul, add_zero]; exact (hu.der t).const_smul c

private theorem Sol.per {P : ℝ} (hu : Sol A b u) (hA : Continuous A)
    (pa : Periodic A P) (h : u P = u 0) : Periodic u P := by
  have sh : Sol A b (fun t => u (t + P)) :=
    fun t => by rw [← pa t]; exact (hu _).comp_add_const
  exact congrFun (sh.unique hu hA (s := 0) (by rwa [zero_add]))

variable [FiniteDimensional ℝ E]

private theorem solve (hA : Continuous A) (b : E) (s : ℝ) (x : E) :
    ∃ u, u s = x ∧ Sol A b u := by
  obtain ⟨u, hu, h⟩ := exists_linear_ode (b := fun _ => b)
    isPreconnected_univ hA.continuousOn continuousOn_const (Set.mem_univ s) x
  exact ⟨u, hu, fun t => (h t trivial).hasDerivAt Filter.univ_mem⟩

private theorem solve_per {P : ℝ} (hA : Continuous A) (pa : Periodic A P)
    (hn : ∀ u, Sol A 0 u → Periodic u P → u 0 = 0)
    (b : E) : ∃ u, Sol A b u ∧ Periodic u P := by
  choose u init sol using solve hA 0 0
  let L : E →ₗ[ℝ] E := {
    toFun := fun x => u x P
    map_add' := fun x y => congrFun ((sol _).unique ((sol x).add (sol y))
      hA (s := 0) (by simp only [init])) P
    map_smul' := fun c x => congrFun ((sol _).unique ((sol x).smul c)
      hA (s := 0) (by simp only [init])) P
  }
  let K := LinearMap.id - L
  have hk : Injective K := (injective_iff_map_eq_zero K).mpr fun x hx => by
    have eq : u x P = u x 0 := (sub_eq_zero.mp hx).symm.trans (init _).symm
    exact (init _).symm.trans (hn _ (sol _) ((sol _).per hA pa eq))
  obtain ⟨v, hv, sv⟩ := solve hA b 0 0
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective hk (v P)
  change x - u x P = v P at hx
  have h := (sol x).add sv
  refine ⟨_, h, h.per hA pa ?_⟩
  rw [hv, init, add_zero, ← hx, add_sub_cancel]

end Ode

open ContinuousLinearMap

private theorem fade {A : ℝ → E →L[ℝ] E} (h : Fades fun t => A t) :
    ∃ τ : ℕ → ℝ, Tendsto τ atTop atTop ∧
      ∀ u, Sol A 0 u → Tendsto (u ∘ τ) atTop (𝓝 0) := by
  obtain ⟨T, hT, c, hc, hu⟩ := h
  refine ⟨fun n => n * T, tendsto_natCast_atTop_atTop.atTop_mul_const' hT, fun u su => ?_⟩
  let d := max c 0
  have hd : 0 ≤ d := le_max_right ..
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hd (max_lt hc zero_lt_one)
  refine squeeze_zero_norm (a := fun n => d ^ n * ‖u 0‖) ?_ ?_
  · intro n
    change ‖u (n * T)‖ ≤ _
    induction n with
    | zero => rw [Nat.cast_zero, zero_mul, pow_zero, one_mul]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, pow_succ', mul_assoc]
      exact (hu u su.der _).trans (mul_le_mul (le_max_left ..) ih (norm_nonneg _) hd)
  · simpa only [zero_mul] using ht.mul_const ‖u 0‖

/-- Lyapunov homogeneous evolution generator on bilinear forms. -/
private def adj : (E →L[ℝ] E) →L[ℝ] Fiber E →L[ℝ] Fiber E :=
  -(compL ℝ E E (E →L[ℝ] ℝ)).flip -
  (compL ℝ E (E →L[ℝ] ℝ) (E →L[ℝ] ℝ)).comp (compL ℝ E E ℝ).flip

section Pair

variable {A : ℝ → E →L[ℝ] E} {B : ℝ → Fiber E} {f : Fiber E}
    {u v : ℝ → E} {P : ℝ}

private theorem adj_eq (A : E →L[ℝ] E) (B : Fiber E) (x y : E) :
    adj A B x y = -B (A x) y - B x (A y) := rfl

private theorem pair_deriv (sB : Sol (fun t => adj (A t)) f B) (su : Sol A 0 u)
    (sv : Sol A 0 v) (t : ℝ) :
    HasDerivAt (fun t => B t (u t) (v t)) (f (u t) (v t)) t := by
  refine (((sB t).clm_apply (su.der t)).clm_apply (sv.der t)).congr_deriv ?_
  simp only [add_apply, adj_eq]
  abel

private theorem Sol.cont {b : E} (su : Sol A b u) : Continuous u :=
  continuous_iff_continuousAt.mpr fun t => (su t).continuousAt

private theorem Sol.bound (b : E) (hP : 0 < P) (su : Sol A b u)
    (pu : Periodic u P) : ∃ C, ∀ t, ‖u t‖ ≤ C := by
  obtain ⟨C, h⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 0 + P)).exists_bound_of_continuousOn
    su.cont.continuousOn
  refine ⟨C, fun t => ?_⟩
  obtain ⟨s, hs, e⟩ := (pu.image_Icc hP 0).symm.subset (Set.mem_range_self t)
  exact e ▸ h s hs

private theorem dec_const {τ : ℕ → ℝ} {g : ℝ → ℝ}
    (ht : Tendsto (g ∘ τ) atTop (𝓝 0))
    (hd : ∀ t, HasDerivAt g 0 t) (s : ℝ) : g s = 0 :=
  tendsto_nhds_unique tendsto_const_nhds (ht.congr fun n =>
    is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) (τ n) s)

private theorem dec_pos {τ : ℕ → ℝ} {g : ℝ → ℝ} (hτ : Tendsto τ atTop atTop)
    (ht : Tendsto (g ∘ τ) atTop (𝓝 0))
    (hd : ∀ t, deriv g t < 0) (s : ℝ) : 0 < g s := by
  have anti := strictAnti_of_deriv_neg hd
  obtain ⟨t, st⟩ := exists_gt s
  exact lt_of_le_of_lt
    (le_of_tendsto ht ((hτ.eventually (eventually_ge_atTop t)).mono fun _ h => anti.antitone h))
    (anti st)

variable (hP : 0 < P) {τ : ℕ → ℝ}
    (fadeτ : ∀ u, Sol A 0 u → Tendsto (u ∘ τ) atTop (𝓝 0))

include hP fadeτ

private theorem pair_lim (sB : Sol (fun t => adj (A t)) f B) (pB : Periodic B P)
    (su : Sol A 0 u) (sv : Sol A 0 v) :
    Tendsto ((fun t => B t (u t) (v t)) ∘ τ) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := sB.bound _ hP pB
  refine squeeze_zero_norm (a := fun n => C * ‖u (τ n)‖ * ‖v (τ n)‖) (fun n => ?_) ?_
  · exact (le_opNorm₂ _ _ _).trans (by gcongr; exact hC _)
  · simpa only [norm_zero, mul_zero] using!
      ((fadeτ _ su).norm.const_mul C).mul (fadeτ _ sv).norm

variable [FiniteDimensional ℝ E]

private theorem null_per (hA : Continuous A)
    (sB : Sol (fun t => adj (A t)) 0 B) (pB : Periodic B P) :
    B 0 = 0 := by
  ext x y
  obtain ⟨u, rfl, su⟩ := solve hA 0 0 x
  obtain ⟨v, rfl, sv⟩ := solve hA 0 0 y
  exact dec_const (pair_lim hP fadeτ sB pB su sv) (pair_deriv sB su sv) _

private theorem positive (hτ : Tendsto τ atTop atTop) (hA : Continuous A)
    (pf : PosFiber f) (sB : Sol (fun t => adj (A t)) (-f) B)
    (pB : Periodic B P) (t : ℝ) : PosFiber (B t) := by
  constructor
  · intro x y
    obtain ⟨u, rfl, su⟩ := solve hA 0 t x
    obtain ⟨v, rfl, sv⟩ := solve hA 0 t y
    refine sub_eq_zero.mp (dec_const (τ := τ) (g := fun t =>
      B t (u t) (v t) - B t (v t) (u t)) ?_ (fun t => ?_) t)
    · simpa only [sub_zero] using! (pair_lim hP fadeτ sB pB su sv).sub
        (pair_lim hP fadeτ sB pB sv su)
    · exact ((pair_deriv sB su sv t).sub (pair_deriv sB sv su t)).congr_deriv (sub_eq_zero.mpr
        (congrArg Neg.neg (pf.symm ..)))
  · intro x hx
    obtain ⟨u, rfl, su⟩ := solve hA 0 t x
    refine dec_pos hτ (pair_lim hP fadeτ sB pB su su) (fun s => ?_) t
    rw [(pair_deriv sB su su s).deriv]
    refine neg_neg_of_pos (pf.pos _ (fun e => hx ?_))
    simpa only [zero_smul] using congrFun (su.unique (su.smul 0) hA (s := s) (by simp [e])) t

end Pair

private theorem Sol.cd {A : ℝ → E →L[ℝ] E} {b : E} {u : ℝ → E}
    (su : Sol A b u) (hA : Continuous A) : ContDiff ℝ 1 u :=
  contDiff_one_iff_deriv.mpr ⟨fun t => (su t).differentiableAt, by
    rw [funext fun t => (su t).deriv]
    exact (hA.clm_apply su.cont).add continuous_const⟩

public theorem Fades.lyapunov [StressAPI] [FiniteDimensional ℝ E]
    {A : ℝ → E →L[ℝ] E} {P : ℝ} (h : Fades fun t => A t)
    (hP : 0 < P) (hA : Continuous A) (pa : Periodic A P) :
    ∃ B : ℝ → Fiber E,
      ContDiff ℝ 1 B ∧ Periodic B P ∧ (∀ t, PosFiber (B t)) ∧
      ∀ t x, x ≠ 0 → deriv B t x x + 2 * B t x (A t x) < 0 := by
  obtain ⟨τ, hτ, hfade⟩ := fade h
  have ca : Continuous (fun t => adj (A t)) := adj.continuous.comp hA
  obtain ⟨f, pf⟩ := StressAPI.exists_posFiber E
  obtain ⟨B, sB, pB⟩ := solve_per ca (pa.comp adj)
    (fun _ => null_per hP hfade hA) (-f)
  have pos := positive hP hfade hτ hA pf sB pB
  refine ⟨B, sB.cd ca, pB, pos, fun t x hx => ?_⟩
  rw [(sB t).deriv, add_apply, add_apply, neg_apply, neg_apply, adj_eq, (pos t).symm _ x]
  linarith only [pf.pos x hx]

private def jetMap : V 4 →L[ℝ] E →L[ℝ] Jet1 E :=
  LinearMap.toContinuousLinearMap {
    toFun := fun k => (0 : E →L[ℝ] E).prod
      (ContinuousLinearMap.pi fun i => k i • ContinuousLinearMap.id ℝ E)
    map_add' := fun k l => ContinuousLinearMap.ext fun v =>
      Prod.ext (add_zero (0 : E)).symm (funext fun i => add_smul (k i) (l i) v)
    map_smul' := fun c k => ContinuousLinearMap.ext fun v =>
      Prod.ext (smul_zero c).symm (funext fun i => mul_smul c (k i) v)
  }

private def genMap (q : Coeff E) (k : V 4) (a ℓ : ℝ) : E →L[ℝ] E :=
  (2 * (q.1 *ᵥ k) 0)⁻¹ •
    (q.2.2.comp (jetMap k) + (∑ i, (q.2.1 i *ᵥ k) i) • ContinuousLinearMap.id ℝ E)
  - (ℓ * a) • ContinuousLinearMap.id ℝ E

private theorem genMap_cont {q : ℝ → Coeff E} {k : ℝ → V 4} {a ℓ : ℝ}
    (hq : Continuous q) (hk : Continuous k)
    (hh : ∀ t, 0 < ((q t).1 *ᵥ k t) 0) :
    Continuous (fun t => genMap (q t) (k t) a ℓ) := by
  have hf := continuous_pi_iff.mp (hq.fst.matrix_mulVec hk) 0
  have hd := continuous_finsetSum Finset.univ fun i _ => continuous_pi_iff.mp
    ((continuous_pi_iff.mp hq.snd.fst i).matrix_mulVec hk) i
  have hc := (hf.const_mul 2).inv₀ fun t => mul_ne_zero two_ne_zero (hh t).ne'
  exact (hc.smul ((hq.snd.snd.clm_comp (jetMap.continuous.comp hk)).add
    (hd.smul continuous_const))).sub continuous_const

private theorem gen_alg (b d h m a w y : ℝ) :
    b + (d / h - (2 * m + 1) * a) * w + y / h =
      b + 2 * ((2 * h)⁻¹ * (y + d * w) - ((m + 1 / 2) * a) * w) := by ring

public theorem damping_of_fades [FiniteDimensional ℝ E] [StressAPI]
    {p : V 4 → Coeff E} {γ k : ℝ → V 4} {P a : ℝ} {m : ℕ}
    (hP : 0 < P)
    (hp : Continuous (p ∘ γ))
    (per : Periodic (p ∘ γ) P)
    (ham : Hamilton P (fun x => (p x).1) (fun x => (p x).2.1) γ k a)
    (h : Fades (fun t => gen (p (γ t)) (k t) a (m + 1 / 2))) :
    Damping P p γ k a m := by
  let A := fun t => genMap ((p ∘ γ) t) (k t) a (m + 1 / 2)
  have pa : Periodic A P := fun t => by unfold A; rw [per t, ham.periodic_k t]
  obtain ⟨B, cb, pb, pos, neg⟩ := Fades.lyapunov (A := A) h hP
    (genMap_cont hp ham.smooth_k.continuous ham.future) pa
  refine ⟨B, cb, pb, pos, fun t v hv => ?_⟩
  dsimp only
  rw [gen_alg]
  have hn := neg t v hv
  change deriv B t v v + 2 * B t v (gen (p (γ t)) (k t) a (m + 1 / 2) v) < 0 at hn
  rw [gen, map_sub, map_smul, map_smul, map_add, map_smul] at hn
  exact hn

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate
