module

public import OAI.NumberTheory.Langlands.ArchGL.Two.Profile
public import OAI.NumberTheory.Langlands.LocalChar.ZigzagDefs
import OAI.NumberTheory.Langlands.ArchGL.Two.Jet
import OAI.NumberTheory.Langlands.HilbRep.SmoothComplete
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Crossing via holomorphic derivative
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL.Two

open Arch LocalChar Jet Filter Topology
open scoped ContDiff

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  (χ η : Fin 2 → LocalChar K) (k : ℕ)

private lemma holo_ratio :
    (ratio χ).holo = (χ 0).holo - (χ 1).holo - 1 := by
  simp only [ratio, top, bottom, div_eq_mul_inv, holo_mul, holo_inv, holo_normPow]
  ring

private lemma mult_cross
    (h0 : η 0 = χ 0 * holPow K (-k))
    (h1 : η 1 = χ 1 * holPow K k)
    (a d : Kˣ) :
    mult η a d =
      ((bottom χ (a*d) : ℂ) * archEmb K d ^ k) *
        ((ratio χ * holPow K (-k)) a : ℂ) := by
  have hi (c : LocalChar K) (x : Kˣ) : c⁻¹ x = (c x)⁻¹ := rfl
  simp [hi, mult_eq, ratio, top, bottom, h0, h1, coe_holPow, div_eq_mul_inv]
  field_simp

omit [LocalFld K] [IsArch K] in
private lemma right_ne (p : MGL 2 K) (z) (hz : z ≠ 0) : right p z ≠ 0 := by
  obtain ⟨g, rfl⟩ := exists_row hz
  rw [← row_mul]
  exact row_ne _

variable [HasArchCell]

private abbrev F (u : (principal χ).Smooth) (x : K × K) := prof χ x u

section
variable [NormedAlgebra ℝ K] [FiniteDimensional ℝ K]

private lemma weight (u) : Weight (F χ u) (ratio χ) where
  smooth _ hx := contDiffAt_prof χ hx u
  scale _ _ _ := prof_smul ..

private lemma jet_clm (z : K) :
    ∃ L : (principal χ).Smooth →L[ℂ] ℂ, ∀ u, L u = jet k (0, 1) (F χ u) (1, z) := by
  induction k generalizing z with
  | zero => exact ⟨prof χ (1, z), fun _ => rfl⟩
  | succ k ih =>
    choose A hA using ih
    have ex (v : K) : ∃ L : (principal χ).Smooth →L[ℂ] ℂ,
        ∀ u, L u = fderiv ℝ (jet k (0, 1) (F χ u)) (1, z) (0, v) := by
      let B := fun t : ℝ => (t⁻¹ : ℝ) • (A (z + t • v) - A z)
      have h : Tendsto (fun t u => B t u) (𝓝[≠] 0)
          (𝓝 (fun u => fderiv ℝ (jet k (0, 1) (F χ u)) (1, z) (0, v))) := by
        refine tendsto_pi_nhds.mpr fun u => ?_
        simpa [B, hA, Prod.smul_mk, Prod.mk_add_mk] using
          (line ((weight χ u).smooth.jet k (0, 1)) (x := (1, z))
            (by simp) (0, v)).tendsto_slope_zero
      exact ⟨continuousLinearMapOfTendsto B h, fun _ => rfl⟩
    obtain ⟨L,hL⟩ := ex 1
    obtain ⟨M,hM⟩ := ex (archI K)
    refine ⟨(absDegree K : ℂ)⁻¹ • (L - Complex.I • M), fun u => ?_⟩
    simp [hL, hM, jet_succ, D, Prod.smul_mk, div_eq_inv_mul]

private lemma jet_cov
    (hk : (χ 0).holo - (χ 1).holo = k)
    (h0 : η 0 = χ 0 * holPow K (-k))
    (h1 : η 1 = χ 1 * holPow K k)
    (p) (a d : Kˣ) (hp : Tri p a d) (u) :
    jet k (0, 1) (F χ ((principal χ).sρ p u)) (1, 0) =
      mult η a d * jet k (0, 1) (F χ u) (1, 0) := by
  let c : K := p 1 0 / d
  have hv : right p (0, 1) = (d : K) • (c, 1) := by
    ext <;> simp [right_apply, c, hp.bot]
    field_simp
  have hx : right p (1, 0) = (a : K) • (1, 0) := by
    ext <;> simp [right_apply, hp.top, hp.zero]
  have hn : ((1, 0) : K × K) ≠ 0 := by simp
  have hf := weight χ u
  rw [jet_chain hf.smooth (weight χ _).smooth (right p) (right_ne p)
        _ (fun z _ => prof_sρ χ p z u) _ _ _ hv _ _ hn,
    hp.det, hx, (hf.jet k _).scale a _ hn,
    ← projective hf k (by rw [holo_ratio,hk]) hn (0, 1) (c, 1) c (by ext <;> simp),
    mult_cross χ η k h0 h1, ← mul_assoc]

private lemma jet_upper (u) (z : K) :
    jet k (0, 1) (F χ ((principal χ).sρ (upper z) u)) (1, 0) =
    jet k (0, 1) (F χ u) (1, z) := by
  simpa [right_apply] using jet_chain (weight χ u).smooth
    (weight χ ((principal χ).sρ (upper z) u)).smooth (right (upper z))
    (right_ne _) _ (fun x _ => prof_sρ χ _ x u)
    (0, 1) (0, 1) 1 (by simp [right_apply]) k (1, 0) (by simp)

private def emb (z : K) : ℂ := Complex.exp (archEmb K z)

omit [HasArchCell] [FiniteDimensional ℝ K] in
private lemma emb_line (z w : K) :
    HasDerivAt (fun t : ℝ => emb (z + t • w)) (emb z * archEmb K w) 0 := by
  simp only [emb, Algebra.smul_def, algebraMap_real, map_add, map_mul, archEmb_realHom]
  simpa using! (((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const (archEmb K w)).const_add
    (archEmb K z)).cexp

private lemma jet_emb (u) (z : K) (c : ℂ)
    (h : ∀ᶠ y in 𝓝 z, ev χ (upper y) u = c * emb y) :
    jet k (0, 1) (F χ u) (1, z) = c * emb z := by
  induction k generalizing z with
  | zero => exact (prof_upper χ z u).trans h.self_of_nhds
  | succ k ih =>
    have d (w : K) : fderiv ℝ (jet k (0, 1) (F χ u)) (1, z) (0, w) =
        c * (emb z * archEmb K w) := by
      refine (line ((weight χ u).smooth.jet k (0, 1)) (by simp) (0,w)).unique
        (((emb_line z w).const_mul c).congr_of_eventuallyEq ?_)
      have ht : Tendsto (fun t : ℝ => z + t • w) (𝓝 0) (𝓝 z) := by
        simpa using (show Continuous (fun t : ℝ => z + t • w) from by fun_prop).tendsto 0
      filter_upwards [ht.eventually (eventually_eventually_nhds.mpr h)] with t ht
      rw [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
      exact ih _ ht
    rw [jet_succ, D, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, d, d, archEmb_archI]
    rcases absDegree_arch K with r|r <;> simp [r]
    linear_combination (-(c * emb z)/2) * Complex.I_mul_I

private lemma jet_special :
    ∃ u, ∀ n : ℕ, jet k (0, 1) (F χ u) (1, n) = if n = 0 then 1 else 0 := by
  let b : ContDiffBump (0 : K) := ⟨1/3, 1/2, by norm_num, by norm_num⟩
  let E : K →L[ℝ] ℂ :=
    (archEmb K).toAddMonoidHom.toRealLinearMap (continuous_archEmb K) |>.toContinuousLinearMap
  obtain ⟨u,hu⟩ := exists_upper χ (fun y => b y * emb y)
    ((Complex.ofRealCLM.contDiff.comp b.contDiff).mul E.contDiff.cexp)
    ((b.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)).mul_right)
  refine ⟨u, fun n => ?_⟩
  split
  next h =>
    subst n
    rw [Nat.cast_zero, jet_emb χ k u 0 1]
    · simp [emb]
    filter_upwards [b.eventuallyEq_one] with y hy
    simp [hu, hy]
  next h =>
    rw [jet_emb χ k u n 0, zero_mul]
    have hn : ‖(n : K)‖ = n := by simpa using (norm_algebraMap' K (n : ℝ))
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    have hn2 : b.rOut < dist (n : K) 0 := by simp [b,hn]; linarith
    filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds hn2)] with y hy
    change b.rOut < dist y 0 at hy
    simp [hu, b.zero_of_le_dist hy.le]

end

public lemma cross_map (hk : (χ 0).holo - (χ 1).holo = k)
    (h0 : η 0 = χ 0 * holPow K (-k))
    (h1 : η 1 = χ 1 * holPow K k) :
    ∃ T : (principal χ).Smooth →L[ℂ] (principal η).Smooth,
      (∀ g u, T ((principal χ).sρ g u) = (principal η).sρ g (T u)) ∧
        ∃ u, ∀ n : ℕ, ev η (upper n) (T u) = if n = 0 then 1 else 0 := by
  let := archAlgebra K
  have : FiniteDimensional ℝ K := .of_locallyCompactSpace ℝ
  obtain ⟨L,hL⟩ := jet_clm χ k 0
  obtain ⟨T,hT,h⟩ := frobenius η (principal χ) L (by
    simp only [hL]
    exact jet_cov χ η k hk h0 h1)
  obtain ⟨u,hu⟩ := jet_special χ k
  refine ⟨T,hT,u, fun n => ?_⟩
  rw [← hu n, ← jet_upper, ← hL, ← h, hT, ev_sρ, one_mul]

end OAI.NumberTheory.Langlands.ArchGL.Two
