module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box.Listen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box.Point

/-!
# Duality under a segment prior
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box

open Real Set Kernel
open Complex (I)

namespace Panel

variable {ι : Type} {p : Panel ι} {M : ℕ} {L : ℝ}

theorem Span.segment (e : p.Span M L) (high : 2*(M:ℝ) ≤ p.lo) :
    p.Weight M L (fun z => (1 + rangeDist p.Y p.b z)^M) := by
  have bp := e.toForm.bpos
  have pos (z) : 0 < 1 + rangeDist p.Y p.b z := add_pos_of_pos_of_nonneg
    zero_lt_one Metric.infDist_nonneg
  have rd (z : ℂ) (x : ℝ) (hx : |x - p.Y| ≤ p.b) :
      rangeDist p.Y p.b z ≤ ‖z-I*x‖ :=
    (Metric.infDist_le_dist_of_mem (mem_image_of_mem (fun t : ℝ => I*t) (show x ∈ Recovery.window p.Y p.b from hx))).trans
      (dist_eq_norm ..).le
  constructor
  · exact fun z => pow_pos (pos z) _
  · intro z
    apply pow_le_pow_left₀ (pos z).le
    exact add_le_add (by norm_num) (rd _ _ (by simp [bp.le]))
  intro z hz hx
  have zn : z.re ≤ 0 := by linarith [e.shift]
  have near : rangeDist p.Y p.b z ≤ -z.re := by
    refine (rd z z.im ?_).trans ?_
    · simpa [offset] using (Complex.abs_im_le_norm (p.offset z)).trans (hz.trans (by linarith))
    · rw [show z-I*z.im = z.re by apply Complex.ext <;> simp,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos zn]
  calc
    _ ≤ exp (-z.re)^M := pow_le_pow_left₀ (pos z).le (by linarith [add_one_le_exp (-z.re)]) _
    _ ≤ _ := by
      rw [← exp_nat_mul, exp_le_exp]
      have hz' := mul_le_mul_of_nonpos_right high hx
      have hm : (0:ℝ) ≤ M := by positivity
      have : M * p.θ ≤ M * L := mul_le_mul_of_nonneg_left
        (by linarith [e.cap, e.right, e.L1]) hm
      linarith [e.L1, mul_nonneg hm (by linarith [e.L1] : 0 ≤ L)]

def pairPanel (Y R D ℓ h θ a : ℝ) (u : ι → ℝ) (f g : ι → ℂ) : Panel ι where
  Y := Y
  b := R
  d := D-θ
  θ := θ
  a := a
  h := h
  lo := h
  w := 8*ℓ
  J := tone R
  u i := 6*ℓ + u i
  v i := -u i
  f := f
  g := g

private theorem pair_span {Y R D ℓ h θ a : ℝ} (L1 : 1 ≤ L)
    (h0 : 10^8 * ((M : ℝ)+1) ≤ h)
    (hi : h ≤ ℓ) (hiℓ : ℓ ≤ log R / 100)
    (R0 : 1 ≤ R)
    (room : 10^8 * ((M : ℝ)+1)*L ≤ h * min R (D-θ))
    (θ0 : 0 ≤ θ) (a0 : 0 ≤ a) (cap : a + θ ≤ 1)
    (u : ι → ℝ) (hu : ∀ i, u i ∈ Icc 0 ℓ)
    (f g : ι → ℂ) (amp : ∀ i j, ‖f i * g j‖ ≤ exp ((6*ℓ + u i - u j - h)*θ)) :
    (pairPanel Y R D ℓ h θ a u f g).Span M L := by
  have mp : (0:ℝ) ≤ M := by positivity
  have lp : 0 < L := by linarith
  have h1 : 1 ≤ h := by linarith
  have hp : 0 < h := by linarith
  have rp : 0 < R := by linarith
  have A := room.trans (mul_le_mul_of_nonneg_left (min_le_left ..) hp.le)
  have B := room.trans (mul_le_mul_of_nonneg_left (min_le_right ..) hp.le)
  have C : 10^8 * ((M : ℝ)+1)*log R ≤ h*R :=
    mul_le_mul h0 ((Real.log_le_sub_one_of_pos rp).trans (by linarith))
      (log_nonneg R0) hp.le
  have dp : 0 < D-θ := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) B) hp.le
  refine ⟨⟨R0,dp,θ0,a0,cap,h1,h1,?_,?_,?_,tone_click rp⟩,L1,?_,?_,?_⟩
  all_goals simp only [pairPanel,t,gain]
  · linarith
  · intro i j
    obtain ⟨_,_⟩ := hu i
    obtain ⟨_,_⟩ := hu j
    constructor <;> linarith
  · simpa only [sub_eq_add_neg] using amp
  · linarith
  · linarith [mul_pos hp rp]
  · linarith [mul_pos hp dp]


theorem ofPair (air : ∀ T, Air T) : GainDual := by
  intro ι _ _ T U M Y L R D ℓ h θ a left prior L1 h0 hi hiℓ R0 room θ0 a0 cap u hu f g amp A hA d
  let p := pairPanel Y R D ℓ h θ a u f g
  have e : p.Span M L := pair_span L1 h0 hi hiℓ R0 room θ0 a0 cap u hu f g amp
  let N := ⌊exp p.w⌋₊
  have eq : A = p.arithmetic T N - p.arithmetic U N := by
    ext i j
    rw [hA, Matrix.sub_apply, arithmetic, arithmetic, Matrix.of_apply, Matrix.of_apply]
    rw [← mul_sub]
    simp only [N,p,pairPanel,t,gain,wave,← Finset.sum_sub_distrib,
      ← sub_mul, mul_assoc, cone, ← sub_eq_add_neg]
  refine ⟨p.column, fun P ζ hζ => ?_⟩
  have high : 2*(M:ℝ) ≤ p.lo := by
    change _ ≤ h
    linarith [show (0:ℝ) ≤ M by positivity]
  obtain ⟨φ,test,kill,hφ⟩ := e.contrast (air T) (air U) left (e.segment high) prior le_rfl P hζ
  refine ⟨φ, ?_, kill, ?_⟩
  · have reg : p.region = box Y R D := by simp [region,p,pairPanel, add_sub_cancel]
    rw [reg] at test
    have cost : d * p.cost ≤ 10^10*d*ℓ*exp (8*ℓ*(a+θ))/R := by
      have dn : 0 ≤ d := Nat.cast_nonneg _
      have rp : 0 < R := e.toForm.bpos
      have hp : 0 < h := e.toForm.hp
      have : 0 ≤ ℓ := hp.le.trans hi
      simp only [p,pairPanel,Panel.cost]
      calc
        _ = (8*10^7)*d*ℓ*exp (8*ℓ*(a+θ))/R := by ring
        _ ≤ _ := by gcongr; norm_num
    exact ⟨test.zero, fun x => (test.bound x).trans cost, fun x y =>
      (test.lip x y).trans (mul_le_mul_of_nonneg_right cost dist_nonneg)⟩
  · rw [eq]
    exact hφ

end Panel

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box
