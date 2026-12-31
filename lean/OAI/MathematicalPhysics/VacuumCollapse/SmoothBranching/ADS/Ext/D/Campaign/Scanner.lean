module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.GRatesStaff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloBinderForm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRSiloWardenLowTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK.ORoot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Meridian scanner

ADS `dann`, slit tests in the annular regime. Covectors on (or
infinitesimally near) the future graph, with non-negligible axial
component, pair with the first meridian vector at exact price zero.
Also quantitative inclination and axial bounds for cone tests on
the reef.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc T.Glide Geo
open scoped Matrix
variable [Zoom]

/-! ## Null-frame algebra -/

private theorem sign_test (t0 t1 t2 t3 q0 q1 q2 q3 : K)
    (ht : -2 * t0 * t1 + t2 ^ 2 + t3 ^ 2 < 0)
    (ht0 : 1 ≤ t0)
    (hn : -2 * q0 * q1 + q2 ^ 2 + q3 ^ 2 = 0)
    (hf : 0 ≤ - t0 * q1 - t1 * q0 + t2 * q2 + t3 * q3)
    (hp : Price 0 q1) (hl : Low 0 q2) :
    Low 0 q0 ∧ q0 < 0 := by
  have h : q2 ^ 2 ≤ 2 * q0 * q1 := by linarith [sq_nonneg q3]
  have hlow : Low 0 q0 := by zprice +sign [h, sq_nonneg q2, hl, hp]
  refine ⟨hlow, ?_⟩
  by_contra! hnn
  have hne : q0 ≠ 0 := by zprice [hlow]
  have hs := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hne) ht
  have ht' : 0 ≤ t0 := zero_le_one.trans ht0
  have hpos := mul_nonneg (mul_nonneg ht' hnn) hf
  linarith only [hs, hpos, congrArg (t0 ^ 2 * ·) hn,
    sq_nonneg (t0*q2 - q0*t2), sq_nonneg (t0*q3 - q0*t3)]

private theorem in_frame (A : KMat 4 4) (a b : KV 4) :
    let t := a ᵥ* A
    let q := b ᵥ* A
    a ⬝ᵥ (A * Meridian.nullGram * Aᵀ) *ᵥ b =
      -t 0 * q 1 - t 1 * q 0 + t 2 * q 2 + t 3 * q 3 := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.mulVec_transpose]
  dsimp only
  generalize a ᵥ* A = t, b ᵥ* A = q
  simp [Meridian.nullGram, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

private theorem in_frame_self (A : KMat 4 4) (p : KV 4) :
    let q := p ᵥ* A
    p ⬝ᵥ (A * Meridian.nullGram * Aᵀ) *ᵥ p =
      -2 * q 0 * q 1 + q 2 ^ 2 + q 3 ^ 2 := by
  dsimp only
  rw [in_frame]; ring

private theorem test (A g : KMat 4 4) (h : g⁻¹ = A * Meridian.nullGram * Aᵀ)
    (hg : g⁻¹ 0 0 < 0) (ht : 1 ≤ A 0 0)
    (p : KV 4) (hp : Price 0 (p ᵥ* A)) (hl : Low 0 ((p ᵥ* A) 2))
    (hn : p ⬝ᵥ g⁻¹ *ᵥ p = 0) (hf : 0 ≤ (g⁻¹ *ᵥ p) 0) :
    Low 0 ((p ᵥ* A) 0) ∧ (p ᵥ* A) 0 < 0 := by
  let t := Pi.single 0 1 ᵥ* A
  let q := p ᵥ* A
  refine sign_test (t 0) (t 1) (t 2) (t 3) (q 0) (q 1) (q 2) (q 3) ?_ ?_ ?_ ?_ ?_ hl <;>
    dsimp only [t, q]
  · rw [← in_frame_self, ← h]; simpa [Matrix.mulVec] using hg
  · simpa [Matrix.vecMul] using ht
  · rw [← in_frame_self, ← h, hn]
  · rw [← in_frame, ← h]; simpa using hf
  · zprice [hp]

/-! ## Meridian -/

variable {b : Ann K} {w : ℝ} {u : KV 4}

private theorem phi_eq (x : KV 4) (ξ : KV 3) (r : K) :
    ktx r ξ ⬝ᵥ AxK.axis x = Hall.pPhi x ξ := by
  simp [dotProduct, Fin.sum_univ_four, AxK.axis, vec4, ktx, Hall.pPhi]
  rw [show Fin.cons (α := fun _ : Fin 4 => K) r ξ 2 = ξ 1 from Fin.cons_succ _ _ 1]
  ring

private theorem exact_shell (hb : b.Regular w) (hu : u ∈ b.pocketBand)
    (hg : (b.gCart (b.pocketChart u))⁻¹ 0 0 < 0) {neg : Bool} (hs : Mer.Staff b u neg)
    (ξ : KV 3) (r : K) (hp : Price 0 (ktx r ξ))
    (hn : quadForm (b.gCart (b.pocketChart u)) (ktx r ξ) = 0)
    (hf : 0 ≤ ((b.gCart (b.pocketChart u))⁻¹ *ᵥ ktx r ξ) 0)
    (hl : Low 0 (Hall.pPhi (b.pocketChart u) ξ)) :
    Low 0 ((ktx r ξ ᵥ* mer b u neg) 0) ∧ (ktx r ξ ᵥ* mer b u neg) 0 < 0 := by
  refine test _ _ hs.g_inv hg hs.time _ (by zprice [hp, hs.price]) ?_ hn hf
  change Low 0 (ktx r ξ ⬝ᵥ (mer b u neg).col 2)
  rw [hs.axis, dotProduct_smul, phi_eq]
  have hc : |b.gPocket u 1 1 - 1| ≤ 1 / 10000 := by
    simpa [keta] using hb.close hu 1 1
  obtain ⟨ha,hb'⟩ := abs_le.mp hc
  have h0 : 0 < b.gPocket u 1 1 := by linarith
  zprice +sign [hc, h0, hl]

private theorem shell (hb : b.Regular w) (hu : u ∈ b.pocketBand)
    (hg : (b.gCart (b.pocketChart u))⁻¹ 0 0 < 0) {neg : Bool} (hs : Mer.Staff b u neg)
    (ξ : KV 3) (r : K) (hp : Price 0 (ktx r ξ))
    (hn : quadForm (b.gCart (b.pocketChart u)) (ktx r ξ) = 0)
    (hf : 0 ≤ ((b.gCart (b.pocketChart u))⁻¹ *ᵥ ktx r ξ) 0)
    (hl : Low 0 (Hall.pPhi (b.pocketChart u) ξ))
    {s : K} (hr : High 0 (s - r)) :
    let p := ktx s ξ
    let a := (p ᵥ* mer b u neg) 0
    Price 0 p ∧ ExactPrice 0 a ∧ a < 0 := by
  dsimp only
  have hr' : High 0 (ktx s ξ - ktx r ξ) := by
    rw [show ktx s ξ - ktx r ξ = Matrix.vecCons (s-r) 0 from ?_]
    · zprice [hr]
    · ext i
      cases i using Fin.cases <;> simp [ktx]
  have hps : Price 0 (ktx s ξ) := by zprice [hr', hp]
  have hex := exact_shell hb hu hg hs ξ r hp hn hf hl
  refine ⟨hps, ?_⟩
  have him : High 0 ((ktx s ξ - ktx r ξ) ᵥ* mer b u neg) := by zprice [hr', hs.price]
  rw [Matrix.sub_vecMul] at him
  have hj : High 0 ((ktx s ξ ᵥ* mer b u neg) 0 - (ktx r ξ ᵥ* mer b u neg) 0) := by
    rw [← Pi.sub_apply]; zprice [him]
  zprice +sign [hj, hex, hps, hs.price]

/-- The meridian pairing pins these momenta to the dynamically
useful part of the slit; the `High` margin allows actual slit tests
rather than just a graph. -/
theorem mer_neg [Silo.Warden.LowTheory] [StaffTheory]
    (hb : b.Regular w) (hu : u ∈ b.pocketBand)
    (healthy : Healthy (b.gCart (b.pocketChart u)))
    {ξ : KV 3} (hξ : ExactPrice 0 ξ)
    (hp : Low 0 (Hall.pPhi (b.pocketChart u) ξ))
    {r} (hr : High 0 (r + OpticK.root (b.gCart (b.pocketChart u)) ξ)) (neg : Bool) :
    let p := ktx r ξ
    let v := (mer b u neg).col 0
    Price 0 p ∧ ExactPrice 0 (p ⬝ᵥ v) ∧ p ⬝ᵥ v < 0 := by
  refine shell hb hu healthy.time_neg ((StaffTheory.line hb).staff hu neg)
    ξ (-(OpticK.root (b.gCart (b.pocketChart u)) ξ)) ?_ ?_ ?_ hp ?_
  · change Price _ (Matrix.vecCons _ _)
    zprice [hξ, healthy.root_exact hξ]
  · exact healthy.root_quad ξ
  · exact (healthy.root_transverse (by zprice [hξ])).le
  · simpa only [sub_neg_eq_add] using hr

/-! ## Cone inclination -/

/-- Through the reef, the N-or-D aperture enforces substantial inclination.
Model widths include small margins, allowed here at much more than their cost. -/
theorem cone_inclination {h : Hall K} {x : KV 4} {ξ : KV 3}
    (reef : |h.R x - 0.005| ≤ 0.00001)
    {μ : K} (hc : h.Cone μ x ξ) (hm : μ ≤ 0.001) :
    0.001 ≤ |Hall.inclination x ξ| := by
  have hs := hc.2.trans hm
  simp only [Hall.signal, max_le_iff, min_le_iff] at hs
  rcases hs.2 with h₁|⟨-, h₁⟩
  · linarith only [(abs_le.mp reef).1, (abs_le.mp h₁).2, le_abs_self (Hall.inclination x ξ)]
  · linarith only [h₁]

theorem cone_phi {h : Hall K} (hs : 0 < h.s) {x : KV 4} {ξ : KV 3}
    (reef : |h.R x - 0.005| ≤ 0.00001)
    {μ : K} (hc : h.Cone μ x ξ) (hm : μ ≤ 0.001) (hu : ξ ⬝ᵥ ξ = 1) :
    0.001 ≤ |Hall.pPhi x ξ| := by
  have hl : Hall.length ξ = 1 := by rw [Hall.length, hu]; exact K.sqrt_one
  have hr : 1 < Hall.radius x := by
    have : 0 < h.R x := by linarith only [(abs_le.mp reef).1]
    linarith only [(div_pos_iff_of_pos_right hs).mp this]
  have hi := cone_inclination reef hc hm
  rw [Hall.inclination, hl, mul_one, abs_div, abs_neg] at hi
  have hra := hr.trans_le (le_abs_self _)
  linarith only [(le_div_iff₀ (zero_lt_one.trans hra)).mp hi, hra]

theorem cone_test {h : Hall K} {X : K} {w : ℝ} (hh : h.Margin X w)
    {x : KV 4} {ξ : KV 3}
    (reef : |h.R x - 0.005| ≤ 0.00001)
    {μ : K} (hc : h.Cone μ x ξ) (hm : μ ≤ h.eta + 10000 / X) (hu : ξ ⬝ᵥ ξ = 1) :
    0.0001 ≤ |Hall.inclination x ξ| ∧ 0.00001 ≤ |Hall.pPhi x ξ| ∧ Low 0 (Hall.pPhi x ξ) := by
  have h1 : 10000 / X ≤ 0.0001 := by
    zprice +sign [hh.X_exact, hh.x_pos, hh.X_pos]
  have h2 : μ ≤ 0.001 := by linarith only [hm, hh.eta_tiny, h1]
  have hp := cone_phi hh.s_pos reef hc h2 hu
  exact ⟨le_trans (by norm_num) (cone_inclination reef hc h2),
    le_trans (by norm_num) hp, by zprice +sign [hp]⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign
