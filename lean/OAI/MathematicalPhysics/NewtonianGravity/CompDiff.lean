module

public import OAI.MathematicalPhysics.NewtonianGravity.Estimates
import OAI.MathematicalPhysics.NewtonianGravity.IntegralConv

/-!
# Lipschitz composition

First- and second-order estimates for composition differences in $C^k$.

Estimate the integral of the derivative along a line segment in $C^k$, subtracting
a candidate linear approximation if desired. For the second-order estimate, apply
the first-order one to each integrand.

The first-order estimate is also given in asymptotic form at the end.
-/

public section
noncomputable section

open Set Filter Metric
open scoped ContDiff Topology

namespace OAI.MathematicalPhysics.NewtonianGravity

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- Explicit constant in the composition estimates. -/
@[expose] def lipCoeff (k : ℕ) (M : ℝ) := 2 ^ k * k.factorial * max 1 M ^ k

theorem lipCoeff_pos (k : ℕ) (M : ℝ) : 0 < lipCoeff k M :=
  mul_pos (mul_pos (pow_pos (by norm_num) _) (Nat.cast_pos.mpr k.factorial_pos))
    (pow_pos (one_pos.trans_le (le_max_left ..)) _)

section Exact

variable {k : ℕ} {x : E} {M N δ ε r s : ℝ} {a b c : E → F} {f : F → G} {S : Set F}

/-! ### Integral argument -/

open AffineMap

private theorem integral_bound {p : E × ℝ → G} (hr : 0 < r)
    (hp : ∀ t ∈ uIcc (0 : ℝ) 1, ContDiffAt ℝ k p (x, t))
    (hb : ∀ t ∈ uIcc (0 : ℝ) 1, CScaled k r (fun y => p (y, t)) x M) :
    CScaled k r (fun y => ∫ t in (0 : ℝ)..1, p (y, t)) x M := by
  refine CScaled.of_rescale hr.ne' ?_
  rw [show M = |(1 : ℝ) - 0| * M by simp]
  refine cBound_intervalIntegral ?_ (fun t ht => (hb t ht).rescale)
  intro t ht
  let g (z : E × ℝ) := (x + r • z.1, z.2)
  exact ContDiffAt.comp (f := g) _ (by simpa [g] using hp t ht)
    ((contDiffAt_const.add (contDiffAt_const.smul contDiffAt_fst)).prodMk contDiffAt_snd)

private theorem line_mem {u v : F} {t : ℝ} (ht : t ∈ uIcc (0 : ℝ) 1) :
    lineMap v u t ∈ segment ℝ u v := by
  rw [segment_symm, segment_eq_image_lineMap]
  rw [uIcc_of_le zero_le_one] at ht
  exact ⟨_, ht, rfl⟩

private theorem sub_eq_integral {u v : F} (D : F →L[ℝ] G)
    (hf : ∀ z ∈ segment ℝ u v, ContDiffAt ℝ ↑(k+1) f z) :
    f u - f v - D (u - v) =
      (∫ t in (0 : ℝ)..1, fderiv ℝ f (lineMap v u t) - D) (u - v) := by
  have hn : ((k+1 : ℕ) : ℕ∞ω) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hc : ContinuousOn (fun t => fderiv ℝ f (lineMap v u t)) (uIcc (0 : ℝ) 1) :=
    fun _ ht => (((hf _ (line_mem ht)).continuousAt_fderiv hn).comp
      hasDerivAt_lineMap.continuousAt).continuousWithinAt
  rw [intervalIntegral.integral_sub hc.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul, sub_apply]
  rw [segment_symm] at hf
  rw [← secantL_apply hf hn]
  rfl

private theorem via_integral {D : E → F →L[ℝ] G} (hr : 0 < r)
    (hf : ∀ z ∈ segment ℝ (a x) (b x), ContDiffAt ℝ ↑(k+1) f z)
    (ha : ContDiffAt ℝ k a x) (hb : ContDiffAt ℝ k b x) (hD : ContDiffAt ℝ k D x)
    (hd : CScaled k r (fun y => a y - b y) x δ)
    (h : ∀ t ∈ uIcc (0 : ℝ) 1,
      CScaled k r (fun y => fderiv ℝ f (lineMap (b y) (a y) t) - D y) x M) :
    CScaled k r (fun y => f (a y) - f (b y) - D y (a y - b y)) x (2 ^ k * M * δ) := by
  let L (z : E × ℝ) := lineMap (b z.1) (a z.1) z.2
  let p (z : E × ℝ) := fderiv ℝ f (L z) - D z.1
  have hp (t) (ht : t ∈ uIcc (0 : ℝ) 1) : ContDiffAt ℝ k p (x, t) := by
    have hL : ContDiffAt ℝ k L (x, t) := by
      have ha' := ha.comp (x, t) contDiffAt_fst
      have hb' := hb.comp (x, t) contDiffAt_fst
      simp only [L, lineMap_apply_module']
      exact (contDiffAt_snd.smul (ha'.sub hb')).add hb'
    have hf' := hf _ (line_mem ht)
    exact ((hf'.fderiv_right (by simp)).comp (f := L) (x, t) hL).sub
      (hD.comp (x, t) contDiffAt_fst)
  refine ((integral_bound hr hp h).clm_apply hd).congr ?_
  have hev := eventually_segment (fun z hz => (hf z hz).eventually (by simp))
  exact ((ha.continuousAt.prodMk_nhds hb.continuousAt).eventually hev).mono
    fun _ hy => sub_eq_integral _ hy

private theorem cd (ha : CScaled k r (fun y => a y - a x) x M) :
    ContDiffAt ℝ k a x := by
  simpa only [sub_add_cancel] using (ha.add (CScaled.const (a x))).contDiffAt

private theorem line_bound {c d : E → F} {t : ℝ}
    (ha : CScaled k r (fun y => a y - c y) x M) (hb : CScaled k r (fun y => b y - d y) x M)
    (ht : t ∈ uIcc (0 : ℝ) 1) :
    CScaled k r (fun y => lineMap (b y) (a y) t - lineMap (d y) (c y) t) x M := by
  rw [uIcc_of_le zero_le_one] at ht
  simpa only [abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2), ← add_mul,
    sub_add_cancel, one_mul, lineMap_apply_module, smul_sub, sub_add_sub_comm]
    using (hb.const_smul (1 - t)).add (ha.const_smul t)

private theorem line_bound_center {t : ℝ}
    (ha : CScaled k r (fun y => a y - a x) x M) (hb : CScaled k r (fun y => b y - b x) x M)
    (ht : t ∈ uIcc (0 : ℝ) 1) :
    CScaled k r (fun y => lineMap (b y) (a y) t - lineMap (b x) (a x) t) x M :=
  line_bound (c := fun _ => a x) (d := fun _ => b x) ha hb ht

omit [CompleteSpace G] in
private theorem deriv_bound {z : F} (hf : CScaled (k+1) s f z N) (hs : 0 < s) :
    CScaled k s (fderiv ℝ f) z (N / s) := by
  simpa only [abs_of_pos hs] using hf.fderiv hs.ne'

/-! ### Exact estimates -/

/-- Difference of compositions, in terms of the difference of inner maps. -/
theorem CScaled.comp_sub (hr : 0 < r) (hs : 0 < s)
    (hf : ∀ z ∈ segment ℝ (a x) (b x), CScaled (k+1) s f z N)
    (ha : CScaled k r (fun y => a y - a x) x (M * s))
    (hb : CScaled k r (fun y => b y - b x) x (M * s))
    (hd : CScaled k r (fun y => a y - b y) x δ) :
    CScaled k r (fun y => f (a y) - f (b y)) x
      (lipCoeff k M * N * (δ / s)) := by
  rw [show lipCoeff k M * N * (δ / s)
      = 2 ^ k * (k.factorial * (N / s) * (max 1 M)^k) * δ by
    unfold lipCoeff
    simp only [div_eq_mul_inv]
    ac_rfl]
  let D (_ : E) : F →L[ℝ] G := 0
  have hv := via_integral (D := D) hr (fun z hz => (hf z hz).contDiffAt) (cd ha) (cd hb)
    contDiffAt_const hd (M := k.factorial * (N / s) * (max 1 M)^k)
  simp only [D, sub_zero, zero_apply] at hv
  exact hv fun t ht => (deriv_bound (hf _ (line_mem ht)) hs).comp_factor
    (f := fun y => lineMap (b y) (a y) t) (line_bound_center ha hb ht) hs

/-- Second-order estimate with derivative taken at a third input. -/
theorem CScaled.comp_sub_rem (hr : 0 < r) (hs : 0 < s)
    (hf : ∀ z ∈ S, CScaled (k+2) s f z N)
    (ha : CScaled k r (fun y => a y - a x) x (M * s))
    (hb : CScaled k r (fun y => b y - b x) x (M * s))
    (hc : CScaled k r (fun y => c y - c x) x (M * s))
    (hd : CScaled k r (fun y => a y - b y) x δ)
    (hac : CScaled k r (fun y => a y - c y) x ε)
    (hbc : CScaled k r (fun y => b y - c y) x ε)
    (hS : Convex ℝ S) (has : a x ∈ S) (hbs : b x ∈ S) (hcs : c x ∈ S) :
    CScaled k r (fun y => f (a y) - f (b y) - fderiv ℝ f (c y) (a y - b y)) x
      (2 ^ k * lipCoeff k M * N * (ε / s) * (δ / s)) := by
  rw [show 2 ^ k * lipCoeff k M * N * (ε / s) * (δ / s)
      = 2 ^ k * (lipCoeff k M * (N / s) * (ε / s)) * δ by
    simp only [div_eq_mul_inv]
    ac_rfl]
  have hf' (z) (hz : z ∈ S) := ((hf _ hz).of_le (Nat.le_succ _)).contDiffAt
  refine via_integral hr (fun z hz => hf' z (hS.segment_subset has hbs hz)) (cd ha) (cd hb)
    (((hf' _ hcs).fderiv_right (by simp)).comp x (cd hc)) hd ?_
  intro t ht
  have hL := hS.segment_subset has hbs (line_mem ht)
  refine CScaled.comp_sub (a := fun y => lineMap (b y) (a y) t) hr hs
    (fun z hz => deriv_bound (hf z (hS.segment_subset hL hcs hz)) hs)
    (line_bound_center ha hb ht) hc ?_
  simpa only [lineMap_same_apply] using line_bound hac hbc ht

theorem CScaled.comp_sub_quad (hr : 0 < r) (hs : 0 < s)
    (hf : ∀ z ∈ segment ℝ (a x) (b x), CScaled (k+2) s f z N)
    (ha : CScaled k r (fun y => a y - a x) x (M * s))
    (hb : CScaled k r (fun y => b y - b x) x (M * s))
    (hd : CScaled k r (fun y => a y - b y) x δ) :
    CScaled k r (fun y => f (a y) - f (b y) - fderiv ℝ f (b y) (a y - b y)) x
      (2 ^ k * lipCoeff k M * N * (δ / s) ^ 2) := by
  rw [sq, ← mul_assoc]
  refine CScaled.comp_sub_rem hr hs hf ha hb hb hd hd ?_
    (convex_segment ..) (left_mem_segment ..) (right_mem_segment ..) (right_mem_segment ..)
  simp only [sub_self]
  exact CScaled.zero.mono hd.nonneg

private theorem scale1 {a : E → F} (ha : CBound k a x M) :
    CScaled k 1 a x (M * 1) :=
  (mul_one M).symm ▸ cScaled_one.mpr ha

/-- Difference of compositions, in terms of the difference of inner maps. -/
theorem CBound.comp_sub
    (hf : ∀ z ∈ segment ℝ (a x) (b x), CBound (k+1) f z N)
    (ha : CBound k (fun y => a y - a x) x M)
    (hb : CBound k (fun y => b y - b x) x M)
    (hd : CBound k (fun y => a y - b y) x δ) :
    CBound k (fun y => f (a y) - f (b y)) x
      (lipCoeff k M * N * δ) := by
  simpa only [div_one, cScaled_one] using CScaled.comp_sub (a := a) (b := b)
    one_pos one_pos (fun z hz => cScaled_one.mpr (hf z hz))
    (scale1 ha) (scale1 hb) (cScaled_one.mpr hd)

/-- Second-order estimate with derivative taken at a third input. -/
theorem CBound.comp_sub_rem
    (hf : ∀ z ∈ S, CBound (k+2) f z N)
    (ha : CBound k (fun y => a y - a x) x M)
    (hb : CBound k (fun y => b y - b x) x M)
    (hc : CBound k (fun y => c y - c x) x M)
    (hd : CBound k (fun y => a y - b y) x δ)
    (hac : CBound k (fun y => a y - c y) x ε)
    (hbc : CBound k (fun y => b y - c y) x ε)
    (hS : Convex ℝ S) (has : a x ∈ S) (hbs : b x ∈ S) (hcs : c x ∈ S) :
    CBound k (fun y => f (a y) - f (b y) - fderiv ℝ f (c y) (a y - b y)) x
      (2 ^ k * lipCoeff k M * N * ε * δ) := by
  simpa only [div_one, cScaled_one] using CScaled.comp_sub_rem (a := a) (b := b) (c := c)
    one_pos one_pos (fun z hz => cScaled_one.mpr (hf z hz))
    (scale1 ha) (scale1 hb) (scale1 hc) (cScaled_one.mpr hd)
    (cScaled_one.mpr hac) (cScaled_one.mpr hbc) hS has hbs hcs

theorem CBound.comp_sub_quad
    (hf : ∀ z ∈ segment ℝ (a x) (b x), CBound (k+2) f z N)
    (ha : CBound k (fun y => a y - a x) x M)
    (hb : CBound k (fun y => b y - b x) x M)
    (hd : CBound k (fun y => a y - b y) x δ) :
    CBound k (fun y => f (a y) - f (b y) - fderiv ℝ f (b y) (a y - b y)) x
      (2 ^ k * lipCoeff k M * N * δ ^ 2) := by
  simpa only [div_one, cScaled_one] using CScaled.comp_sub_quad (a := a) (b := b)
    one_pos one_pos (fun z hz => cScaled_one.mpr (hf z hz))
    (scale1 ha) (scale1 hb) (cScaled_one.mpr hd)

end Exact

/-! ### Asymptotic estimate -/

open Asymptotics

variable {ι : Type*} {k : ℕ} {l : Filter ι} {x : ι → E}
  {r s w ε : ι → ℝ} {a b : ι → E → F} {f : ι → F → G}

/-- A perturbation of size ε before composition costs one derivative and the
natural factor w/s. -/
theorem CMov.comp_sub
    (hf : CMov (k+1) l (fun i => b i (x i)) s f w)
    (hb : CMov k l x r b s)
    (hd : CEst k l x r (fun i y => a i y - b i y) ε)
    (he : ε =o[l] s) (hk : 1 ≤ k) :
    CEst k l x r (fun i y => f i (a i y) - f i (b i y)) (fun i => w i * ε i / s i) := by
  obtain ⟨d, hd', N, hN, hf'⟩ := hf.est.bound_ball
  -- Both inputs stay in the tube.
  have sp : ∀ᶠ z in near l x r, 0 < s z.1 := tendsto_fst_near.eventually hf.pos
  have hlo := hd.jet_near.isBigO.trans_isLittleO (he.comp_tendsto tendsto_fst_near)
  have hla : (fun z => a z.1 z.2 - b z.1 (x z.1)) =o[near l x r] (fun z => s z.1) := by
    simpa only [Function.comp_def, sub_add_sub_cancel] using hlo.add (hb.littleO hk)
  -- Get a common bound for input jets.
  have ha : CMov k l x r a s := by
    simpa only [sub_add_cancel] using (hd.mov.mono he.isBigO).add hb
  obtain ⟨M, _, hab⟩ := (ha.prodMk hb).near.est.jet.bound
  obtain ⟨D, hD, hd⟩ := hd.bound
  refine ⟨hb.pos, lipCoeff k M * N * D, mul_pos (mul_pos (lipCoeff_pos ..) hN) hD, ?_⟩
  filter_upwards [tendsto_fst_near.eventually hf', lt_of_littleO hla sp hd',
    lt_of_littleO (hb.littleO hk) sp hd', hab, hd, near_pos, sp]
    with z hf' hla hlb hab hd hr hs
  rw [← dist_eq_norm, ← mem_ball] at hla hlb
  rw [abs_of_pos hs] at hab
  have hc := CScaled.comp_sub hr hs (fun y hy =>
    hf' y ((convex_ball ..).segment_subset hla hlb hy)) hab.fst hab.snd hd
  simp only [sub_sub_sub_cancel_right] at hc
  refine hc.mono ?_
  apply le_of_eq
  rw [abs_div, abs_mul, abs_of_pos hs]
  simp only [div_eq_mul_inv]
  ac_rfl

end OAI.MathematicalPhysics.NewtonianGravity
