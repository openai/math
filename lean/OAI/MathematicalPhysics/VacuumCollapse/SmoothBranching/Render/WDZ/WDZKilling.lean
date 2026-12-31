module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.WDZ.WDZRay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth

/-!
# Damping rigidity

A test-field argument along null rays. By the Killing equation, the
pairing of a Killing vector field with the phase covector is constant.
Assume the field has the bound natural for the adjoint equation: weight
times size bounded by a constant times inverse radius. Choose an outgoing
ray (so inverse radius remains bounded), and apply damping of order
one to conclude vanishing.

This bypasses decaying or non-decaying symmetries in special models:
we only need to exclude Killing fields with this bound on the whole
punctured domain.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.WDZ

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Cyl _root_.Matrix Damping Micro
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "T" => V 4
local notation "P" => T × T
local notation "Dom" => Set.prod X X

variable {g : Tensor} {u : VField} {Ω : T → ℝ} {c C A : ℝ} {z : P}

private lemma annihilate (h : Road g) (hz : z ∈ Dom) (hp : pcar g z = 0)
    (hl : Coord.lieDeriv u (met g) z.1 = 0) :
    fderiv ℝ u z.1 (hamVF (pcar g) z).1 ⬝ᵥ z.2 +
      u z.1 ⬝ᵥ (hamVF (pcar g) z).2 = 0 := by
  let v := velocity g z
  have m := h.sliced hz.1
  have e (J : Mat 4 4) : bil (met g z.1 * J) v v = (J *ᵥ v) ⬝ᵥ z.2 := by
    rw [bil, ← mulVec_mulVec, ← bil, bil_comm m.isSymm, bil]
    exact congr_arg _ (mulVec_inv_mulVec₀ m.det_ne z.2)
  have e' (J : Mat 4 4) : bil (Jᵀ * met g z.1) v v = (J *ᵥ v) ⬝ᵥ z.2 := by
    rw [← e, show Jᵀ * met g z.1 = (met g z.1 * J)ᵀ by rw [transpose_mul, m.isSymm.eq],
      bil_transpose]
  have b := congr_arg (fun a => bil a v v) hl
  dsimp only [Coord.lieDeriv] at b
  rw [add_bil, add_bil, e', e, jacmat_mulVec, zero_bil] at b
  rw [h.fst hz hp, h.snd_pair hz hp, map_smul, smul_dotProduct, smul_eq_mul]
  unfold v at b
  linear_combination (rad z.1 / rad z.2) * b

private lemma outgoing (h : Road g) (hc : 0 < c) (hb : HamiltonBound Ω c C 1 g)
    (pos : ∀ x ∈ X, 0 < Ω x)
    (hz : z ∈ Dom) (hp : pcar g z = 0) (ht : z.1 0 ≠ 0)
    {f : ℝ → P} (f₀ : f 0 = z) (dom : ∀ t, f t ∈ Dom)
    (hf : ∀ t, HasDerivAt f (hamVF (pcar g) (f t)) t)
    (pf : ∀ t, pcar g (f t) = 0) (t : ℝ) (tp : 0 < t) :
    ∃ r, |z.1 0| ≤ rad (f r).1 ∧
      rad (f r).2 * Ω z.1 ≤ C * Real.exp (-c * t) * (rad z.2 * Ω (f r).1) := by
  obtain ⟨r, rt, s, d⟩ : ∃ r : ℝ, |r| = t ∧
      0 ≤ Real.sign r * z.1 0 * velocity g z 0 ∧
      0 ≤ z.1 0 * r * velocity g z 0 := by
    rcases le_total 0 (z.1 0 * velocity g z 0) with hr | hr
    · refine ⟨t, abs_of_pos tp, by rw [Real.sign_of_pos tp, one_mul]; exact hr, ?_⟩
      rw [mul_comm _ t, mul_assoc]
      exact mul_nonneg tp.le hr
    · refine ⟨-t, by rw [abs_neg, abs_of_pos tp], ?_, ?_⟩
      · rw [Real.sign_of_neg (neg_neg_of_pos tp), mul_assoc]
        exact mul_nonneg_of_nonpos_of_nonpos (by norm_num) hr
      rw [mul_comm _ (-t), mul_assoc]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hr

  let F (t) := f (t * r)
  have Z₀ : F 0 = z := by simpa [F] using f₀
  have Z₁ : F 1 = f r := by simp [F]
  have df (t) : HasDerivAt F (r • hamVF (pcar g) (F t)) t := by
    simpa using! (hf _).scomp t ((hasDerivAt_id' t).mul_const r)
  refine ⟨r, ?_, ?_⟩
  · have m := h.monotone convex_univ (f := F)
      (fun _ _ => dom _) (fun _ _ => pf _) (fun _ _ => (df _).hasDerivWithinAt)
      (mem_univ 0) (d := z.1 0) (by rwa [Z₀])
      (mem_univ 0) (mem_univ 1) zero_le_one
    dsimp only at m
    rw [Z₀, Z₁] at m
    have b : |z.1 0| * |z.1 0| ≤ |z.1 0| * |(f r).1 0| := by
      rw [abs_mul_abs_self, ← abs_mul]
      exact m.trans (le_abs_self _)
    exact (le_of_mul_le_mul_left b (abs_pos.mpr ht)).trans
      ((norm_le_pi_norm _ _).trans (norm_le_rad _))
  have x := rad_pos_iff.mpr hz.1
  have y := rad_pos_iff.mpr hz.2
  have neg : -c * rad z.1 * rad z.2 ≤ 0 := by
    rw [neg_mul, neg_mul, neg_nonpos]; positivity
  have b := hb r F (fun _ _ => dom _) (fun _ _ => df _) (by rwa [Z₀])
    (by rw [Z₀]; exact neg.trans s) (1/2) (by constructor <;> norm_num)

  have x' := rad_pos_iff.mpr (dom r).1
  rw [Z₀, Z₁, rt, show (1:ℝ)/2 + 1/2 = 1 by norm_num, Real.rpow_one] at b
  apply (div_le_iff₀ (mul_pos y (pos _ (dom r).1))).mp
  exact le_of_eq_of_le (by field_simp [pos _ (dom r).1]) b

lemma pair_zero (h : Road g) (hc : 0 < c) (hb : HamiltonBound Ω c C 1 g)
    (pos : ∀ x ∈ X, 0 < Ω x) (ha : 0 ≤ A)
    (du : ∀ x ∈ X, DifferentiableAt ℝ u x)
    (hl : ∀ x ∈ X, Coord.lieDeriv u (met g) x = 0)
    (bound : ∀ x ∈ X, rad x * Ω x * rad (met g x *ᵥ u x) ≤ A)
    (hz : z ∈ Dom) (hp : pcar g z = 0) (ht : z.1 0 ≠ 0) :
    u z.1 ⬝ᵥ z.2 = 0 := by
  obtain ⟨f, f₀, dom, hf, pf⟩ := h.complete hz hp
  have d (t) : HasDerivAt (fun r => u (f r).1 ⬝ᵥ (f r).2) 0 t := by
    have m := ((du _ (dom t).1).hasFDerivAt.comp_hasDerivAt t (hf t).fst).dotProduct (hf t).snd
    exact (annihilate h (dom t) (pf t) (hl _ (dom t).1)) ▸ m
  obtain ⟨_, _, B, hB, speed⟩ := h.speed_bounds
  have bound' (p) (hd : p ∈ Dom) (hp : pcar g p = 0) :
      rad p.1 * Ω p.1 * |u p.1 ⬝ᵥ p.2| ≤ A * (B * rad p.2) := by
    have e : u p.1 ⬝ᵥ p.2 = (met g p.1 *ᵥ u p.1) ⬝ᵥ velocity g p := by

      rw [dotProduct_comm _ (velocity g p), ← bil, bil_comm (h.sliced hd.1).isSymm, bil,
        velocity, mulVec_inv_mulVec₀ (h.sliced hd.1).det_ne]
    rw [e]
    apply (mul_le_mul_of_nonneg_left (abs_dotProduct_le ..)
      (mul_nonneg (rad_nonneg _) (pos _ hd.1).le)).trans
    rw [← mul_assoc]
    exact mul_le_mul (bound _ hd.1) (speed p hd hp).2 (rad_nonneg _) ha
  have decay (t) (tp : 0 < t) :
      (|z.1 0| * Ω z.1) * |u z.1 ⬝ᵥ z.2| ≤
        (A * B * C * rad z.2) * Real.exp (-c * t) := by
    obtain ⟨r, lo, hi⟩ := outgoing h hc hb pos hz hp ht f₀ dom hf pf t tp
    have e := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
      (fun t => (d t).deriv) 0 r
    rw [f₀] at e
    rw [e]
    have p := pos _ (dom r).1
    have p₀ := pos _ hz.1
    apply le_of_mul_le_mul_right _ p
    linear_combination
      Ω z.1 * |u (f r).1 ⬝ᵥ (f r).2| * Ω (f r).1 * lo +
      Ω z.1 * bound' _ (dom r) (pf r) + A * B * hi

  have e := ge_of_tendsto
    ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))).const_mul _)
    ((eventually_gt_atTop 0).mono decay)
  rw [mul_zero] at e
  by_contra ne
  exact (mul_pos (mul_pos (abs_pos.mpr ht) (pos _ hz.1)) (abs_pos.mpr ne)).not_ge e

private lemma span {M : Mat 4 4} (h : Lorentz M) {v : T}
    (hv : ∀ ξ, bil M ξ ξ = 0 → v ⬝ᵥ ξ = 0) : v = 0 := by
  obtain ⟨B, hB⟩ := h.exists_eta
  have d : Bᵀ.det ≠ 0 := by rw [det_transpose]; exact det_ne_of_pull_eta hB
  let y := Bᵀ *ᵥ v
  apply mulVec_injective_iff_det_ne.mpr d
  rw [mulVec_zero]
  have eq (i : Fin 4) (hi : i ≠ 0) : y i = 0 ∧ y 0 = 0 := by
    have a (r : ℝ) (hr : r*r = 1) : y 0 + y i * r = 0 := by
      have e := hv (B *ᵥ (Pi.single 0 1 + Pi.single i r)) (by
        rw [← bil_pull, hB]
        simp [eta, bil, add_dotProduct, mulVec_diagonal, hi, hi.symm, hr])
      rwa [dotProduct_mulVec, ← mulVec_transpose, dotProduct_add, dotProduct_single,
        dotProduct_single, mul_one] at e
    constructor <;> linarith [a 1 (by norm_num), a (-1) (by norm_num)]
  exact funext fun i => if hi : i = 0 then hi.symm ▸ (eq 1 (by decide)).2 else (eq i hi).1

open scoped Topology

theorem noKilling (h : Road g) (hc : 0 < c) (hb : HamiltonBound Ω c C 1 g)
    (pos : ∀ x ∈ X, 0 < Ω x) (ha : 0 ≤ A)
    (du : ∀ x ∈ X, DifferentiableAt ℝ u x)
    (hl : ∀ x ∈ X, Coord.lieDeriv u (met g) x = 0)
    (bound : ∀ x ∈ X, rad x * Ω x * rad (met g x *ᵥ u x) ≤ A) (x) (hx : x ∈ X) :
    u x = 0 := by
  have reg (x : T) (ht : x 0 ≠ 0) : u x = 0 := by
    have hx : x ≠ 0 := fun e => ht (by rw [e]; rfl)
    refine span (h.sliced hx).inv (fun ξ hp => ?_)
    by_cases ne : ξ = 0
    · simp [ne]
    have hz : (x, ξ) ∈ Dom := ⟨hx, ne⟩
    exact pair_zero h hc hb pos ha du hl bound hz ((Road.p_zero hz).mpr hp) ht
  by_cases t : x 0 = 0
  · have g₁ : Tendsto (fun s : ℝ => x + s • (Pi.single 0 1:T)) (𝓝[>] 0) (𝓝 x) := by
      have e : ContinuousWithinAt (fun s : ℝ => x + s • (Pi.single 0 1:T)) (Ioi 0) 0 := by
        fun_prop
      simpa [ContinuousWithinAt] using e
    apply tendsto_nhds_unique ((du x hx).continuousAt.tendsto.comp g₁)
    exact tendsto_const_nhds.congr' (mem_of_superset self_mem_nhdsWithin
      fun s (hs : 0 < s) => (reg _ (by simp [t, hs.ne'])).symm)
  exact reg _ t

open EAlg WJ

/-- Lower order coefficient of D in coordinates before radial
reshuffling (i.e., on the physical-density rather than normalized
density side). -/
def inflation (g : Tensor) (w : VField) (x : T) : Mat 4 10 :=
  chr (j1 g x) + (rad x)⁻¹ • lump (w x)

theorem noWeightedKilling {w y : VField} (h : Road g) (hc : 0 < c)
    (hb : HamiltonBound Ω c C 1 g) (l : Log Ω w) (ha : 0 ≤ A)
    (dy : ∀ x ∈ X, DifferentiableAt ℝ y x)
    (hk : ∀ x ∈ X, (inflation g w x)ᵀ *ᵥ y x -
      ∑ i, (q i)ᵀ *ᵥ pd i y x = 0)
    (bound : ∀ x ∈ X, rad x * rad (y x) ≤ A)
    (x) (hx : x ∈ X) : y x = 0 := by
  let u t := (met g t)⁻¹ *ᵥ ((Ω t)⁻¹ • y t)
  let v t := met g t *ᵥ u t
  have du (t) (ht : t ∈ X) : DifferentiableAt ℝ u t :=
    (((h.cd ht).matrix_inv (h.sliced ht).det_ne).differentiableAt
      (by decide)).matrix_mulVec (((l.diff t ht).inv (l.pos _ ht).ne').smul (dy t ht))
  have yv (t) (ht : t ∈ X) : y t = Ω t • v t := by
    unfold v u
    rw [mulVec_inv_mulVec₀ (h.sliced ht).det_ne, smul_inv_smul₀ (l.pos _ ht).ne']

  have b (t) (ht : t ∈ X) : rad t * Ω t * rad (v t) ≤ A := by
    simpa only [yv t ht, rad_smul, abs_of_pos (l.pos _ ht), ← mul_assoc] using bound t ht
  have hl (t) (ht : t ∈ X) : Coord.lieDeriv u (met g) t = 0 := by
    have dg : DifferentiableAt ℝ g t :=
      let ⟨_, c⟩ := h.cg
      ((CdBall.isCd c).contDiffAt ht).differentiableAt (by decide)
    have dv : DifferentiableAt ℝ v t :=
      ((h.cd ht).differentiableAt (by decide)).matrix_mulVec (du t ht)
    unfold met
    rw [← lie_j1 dg, lie_killing_j1 dg (h.sliced ht).det_ne (du t ht)]
    suffices killing (j1 g t) (j1 v t) = 0 by
      change EAlg.mat (_ • killing _ (j1 v t)) = 0
      rw [this, smul_zero, map_zero]
    refine (smul_eq_zero.mp ?_).resolve_left (l.pos _ ht).ne'
    change Ω t • ((chr (j1 g t))ᵀ *ᵥ v t - ∑ i, (q i)ᵀ *ᵥ pd i v t) = 0
    have e : y =ᶠ[𝓝 t] Ω • v := Eventually.mono (isOpen_X.mem_nhds ht) yv
    have p i : pd i y t =
        (rad t)⁻¹ • w t i • Ω t • v t + Ω t • pd i v t := by
      rw [e.pd_eq, pd_smul (l.diff t ht) dv, ← mul_smul (w t i), mul_comm _ (Ω t),
        ← l.eq t ht, mul_smul, inv_smul_smul₀ (rad_pos_iff.mpr ht).ne']

    rw [← hk t ht, yv t ht]
    simp only [p, inflation, lump, transpose_add, add_mulVec, transpose_smul,
      transpose_sum, smul_mulVec, sum_mulVec, mulVec_add, mulVec_smul, smul_sub,
      Finset.sum_add_distrib, smul_add, Finset.smul_sum]
    simp only [smul_comm (Ω t) (rad t)⁻¹, smul_comm (Ω t) (w t _)]
    abel
  rw [yv x hx]
  unfold v
  rw [noKilling h hc hb l.pos ha du hl b x hx, mulVec_zero, smul_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.WDZ
