module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairingFlatSections
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairingCurrentTest
import OAI.NumberTheory.Transcendence.Shared.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Primitive kernel
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairing
open Topology Filter Matrix Set FiberVariation
open scoped Matrix.Norms.Operator

variable {n Y : Type} [DecidableEq n] [Fintype n] {C : FiberVariation n Y}

open OAI.NumberTheory.Transcendence Polynomial Asymptotics

lemma fill {s : Set ℂ} (hs : sᶜ.Finite) {f : ℂ → ℂ}
    (a : AnalyticOnNhd ℂ f s)
    (h : ∀ c ∉ s, Tendsto (fun z => (z-c)*f z) (𝓝[≠] c) (𝓝 0))
    {N : ℕ} (b : f =O[cocompact ℂ] (· ^ N)) :
    ∃ p : ℂ[X], ∀ z ∈ s, f z = p.eval z := by
  let g c := (𝓝[≠] c).limUnder f
  have e : EqOn g f s := fun z hz =>
    ((a z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  have op : IsOpen s := isClosed_compl_iff.mp hs.isClosed
  have d z (hz : z ∈ s) := (a z hz).differentiableAt
  have m z (hz : z ∈ s) : DifferentiableAt ℂ g z :=
    (d z hz).congr_of_eventuallyEq (eventually_of_mem (op.mem_nhds hz) (fun _ hz => e hz))
  have dg : Differentiable ℂ g := by
    intro c
    by_cases hz : c ∈ s
    · exact m c hz
    have u : s ∈ 𝓝[≠] c := nhdsNE_le_cofinite c hs
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (eventually_of_mem u m) (continuousWithinAt_compl_self.mp ?_)).differentiableAt
    have tf : Tendsto f (𝓝[≠] c) (𝓝 (g c)) := by
      apply Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_isLittleO
        (eventually_of_mem u d)
      rw [isLittleO_iff_tendsto (by intro x hx; rw [inv_eq_zero, sub_eq_zero] at hx; simp [hx])]
      have ht : Tendsto (fun z => z-c) (𝓝[≠] c) (𝓝 0) := by
        simpa using (show Tendsto (fun z => z) (𝓝[≠] c) (𝓝 c) from tendsto_id'.mpr nhdsWithin_le_nhds).sub_const c
      have t := (h c hz).sub (ht.mul_const (f c))
      rw [zero_mul, sub_zero] at t
      exact t.congr (fun x => by rw [div_inv_eq_mul]; ring)
    exact tf.congr' (eventually_of_mem u (fun _ h => (e h).symm))
  have bg : g =O[Bornology.cobounded ℂ] (· ^ N) := by
    rw [Metric.cobounded_eq_cocompact]
    exact b.congr' (eventually_of_mem (cocompact_le_cofinite hs) (fun _ h => (e h).symm)) .rfl
  obtain ⟨p,-,hp⟩ := dg.exists_polynomial_of_isBigO bg
  exact ⟨p, fun _ h => (e h).symm.trans (hp _)⟩

lemma far_rate (x : Y) (v : n → ℂ)
    (b : ‖(C.z x)⁻¹ • ((C.atInfinity x)⁻¹.val *ᵥ v)‖ ≤ 1)
    (hz : 1 ≤ ‖C.z x‖) (i : n) :
    ‖((C.P x)⁻¹.val *ᵥ v) i‖ ≤ ‖C.z x‖ ^ ((C.δ i).toNat + 1) := by
  have e : (C.P x)⁻¹ =
      gradeUnit C.δ (.mk0 _ (C.nz x)) * (C.atInfinity x)⁻¹ := by
    rw [atInfinity, _root_.mul_inv_rev, mul_inv_cancel_left]
  rw [e, Units.val_mul, ← mulVec_mulVec, gradeUnit_val, mulVec_diagonal,
    Units.val_zpow_eq_zpow_val, Units.val_mk0, norm_mul, norm_zpow, pow_succ]
  rw [norm_smul, norm_inv, inv_mul_le_iff₀ (zero_lt_one.trans_le hz), mul_one] at b
  refine mul_le_mul ?_ ((norm_le_pi_norm _ i).trans b) (norm_nonneg _) (by positivity)
  rw [← zpow_natCast]
  exact zpow_le_zpow_right₀ hz (by omega)

variable {f γ : Y → n → ℂ} {g : ℂ → n → ℂ}

lemma near_light (e : ∀ x, g (C.z x) = (C.P x)⁻¹.val *ᵥ γ x)
    {c} (h : WithinBound C (some c) γ) (i : n) :
    Tendsto (fun z => (z-c) * g z i) (𝓝[≠] c) (𝓝 0) := by
  obtain ⟨l,el,t⟩ := h
  rw [tide] at el
  rw [← el, tendsto_map'_iff]
  exact (tendsto_pi_nhds.mp t i).congr (fun x => by rw [Function.comp_apply, e]; rfl)

lemma far_light (e : ∀ x, g (C.z x) = (C.P x)⁻¹.val *ᵥ γ x)
    (m : C.Moderate f) (h : WithinBound C none (γ-f)) (i : n) :
    ∃ N : ℕ, (fun z => g z i) =O[cocompact ℂ] (· ^ N) := by
  obtain ⟨l,el,t⟩ := h
  rw [tide] at el
  obtain ⟨k,K,m⟩ := m
  have z : Tendsto C.z l (cocompact ℂ) := el.le
  have r := (tendsto_norm_cocompact_atTop.comp z).eventually (eventually_ge_atTop 1)
  refine ⟨max ((C.δ i).toNat + 1) k, isBigO_iff.mpr ⟨1+|K|, ?_⟩⟩
  rw [← el, eventually_map]
  have t' := t.norm
  rw [norm_zero] at t'
  filter_upwards [r,m.filter_mono (map_le_iff_le_comap.mp z),
    t'.eventually (ge_mem_nhds zero_lt_one)] with x hz m b
  rw [e, norm_pow, add_mul, one_mul,
    ← sub_add_cancel (γ x) (f x), mulVec_add, Pi.add_apply]
  refine (norm_add_le ..).trans (add_le_add ((far_rate x _ b hz i).trans
    (pow_le_pow_right₀ hz (le_max_left ..))) ?_)
  exact ((norm_le_pi_norm _ i).trans m).trans (mul_le_mul (le_abs_self _)
    (pow_le_pow_right₀ hz (le_max_right ..)) (pow_nonneg (norm_nonneg _) _) (abs_nonneg _))

variable [TopologicalSpace Y]

lemma kernel (h : C.Good) (clean : C.Clean) {A : C.Wave}
    (ha : A.Tuned) (la : A.Logs) (p : A.Prim γ) :
    ∃ x : n → ℂ[X], ∀ y, γ y = (C.P y).val *ᵥ fun i => (x i).eval (C.z y) := by
  obtain ⟨g,a,e⟩ := read_out h p.agrees (fun _ _ hy => (p.derivative hy).differentiableAt)
  have d := sound_soft ha p
  have light : WithinBound C none (γ-A.f) := by
    have eq : (soft A γ).res = γ-A.f := by
      funext x
      simp [FormPair.res, FormPair.t, FormPair.u, soft, blank]
    rw [← eq]
    exact (d.clear_far h).2
  have aux (i) : ∃ p : ℂ[X], ∀ z ∈ range C.z, g z i = p.eval z := by
    obtain ⟨N,b⟩ := far_light e ha.moderate light i
    exact fill h.finite (fun z hz => analyticAt_pi_iff.mp (a z hz) i)
      (fun _ hc => near_light e (d.clear_near h clean la blank_logs hc).2 i) b
  choose x hx using aux
  exact ⟨x, fun y => (rewind e y).trans
    (congrArg _ (funext (fun i => hx i _ (mem_range_self _))))⟩
