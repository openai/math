module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Zalcman
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Degree

/-!
# The dyadic contradiction

Under dyadic magnification the time increments must be small but nonsummable.
The selected profiles won't allow this. Along the central line the form of
the coordinates gives a second-order recurrence in the limit (positive
combination of symmetric samples detects the time derivative).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Dyad

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise

open scoped Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

variable {c : Cell} {d : Device} {tail : Filter X} {z : ℕ → Zoom}

open SmoothBranching SmoothBranching.Extensions
open scoped SmoothBranching.RealArith

/-- Comparison with the two Euler modes t and 1/t. For such a sum,
difference across scale 4 equals 5/2 times difference across scale 2,
both detecting the derivative. Here we leave strict room in the coefficient. -/
private def Contrast (τ : ℝ → ℝ) :=
  9 * (τ 2⁻¹ - τ 2) < 4 * (τ 4⁻¹ - τ 4)

private lemma contrast {τ : ℝ → ℝ} {a b c k D : ℝ}
    (hk : 0 < k) (h : ∀ t : ℝ, 0 < t → t * (k * τ t) = a + (b + c*t)*t)
    (d : HasDerivAt τ D 1) (neg : D < 0) : Contrast τ := by
  have e : (fun t => t * (k * τ t)) =ᶠ[𝓝 1] fun t => a + (b + c*t)*t :=
    (eventually_gt_nhds one_pos).mono h
  have u := hasDerivAt_id' (1:ℝ)
  have e₁ := (u.mul (d.const_mul k)).unique
    (((((u.const_mul c).const_add b).mul u).const_add a).congr_of_eventuallyEq e)
  apply (mul_lt_mul_iff_right₀ hk).mp
  rarith [e₁, h 1 one_pos, h 2 two_pos, h _ (inv_pos_of_pos two_pos),
    h 4 (by norm_num), h 4⁻¹ (by norm_num), hk * neg]

variable {q : Coeff} {H : X → X}

private lemma fraction {f : X → ℝ} (h : Fraction q f)
    (shape : Constant q ∨ LinearQ q) (pos : Positive past q) :
    ∃ a b c : ℝ, ∀ t : ℝ, 0 < t → t * (Q q base * f (t • base)) = a + (b + c*t)*t := by
  obtain ⟨p,e,hp⟩ := h
  have ok (t : ℝ) (ht : 0 < t) := e (t • base) (pos _ (smul_past ht base_mem)).ne'
  rcases shape with hc|lin
  · refine ⟨0,p.1,p.2.1 ⬝ᵥ base,fun t ht => ?_⟩
    rw [hc.value,← hc.value (t • base),ok _ ht,Q,hp hc,dotProduct_smul,smul_eq_mul]
    rarith
  · refine ⟨p.1,p.2.1 ⬝ᵥ base,p.2.2 * bil (eta 4) base base,fun t ht => ?_⟩
    have scale : t * Q q base = Q q (t • base) := by
      rw [lin.value,lin.value,dotProduct_smul,smul_eq_mul]
    rw [← mul_assoc,scale,ok _ ht,Q,dotProduct_smul,smul_eq_mul,bil_smul_smul]
    rarith

private lemma rational (h : RationalMap q H) (loc : Local H base)
    (shape : Constant q ∨ LinearQ q) (pos : Positive past q)
    (B : Matrix4) (d : 0 < ((B * jacmat H base) *ᵥ vertical) 0) :
    Contrast (fun t => (B *ᵥ H (t • base)) 0) := by
  have hf := h.affine B 0
  simp only [zero_add] at hf
  obtain ⟨a,b,c,e⟩ := fraction (hf 0) shape pos
  have dx : HasDerivAt (fun t : ℝ => t • base) base 1 := by
    simpa only [one_smul] using (hasDerivAt_id' (1:ℝ)).smul_const base
  have dy : HasFDerivAt H (fderiv ℝ H base) ((1:ℝ) • base) := by
    rw [one_smul]
    exact (loc.1.differentiableAt one_ne_zero).hasFDerivAt
  have df := (hasDerivAt_const (1:ℝ) B).matrix_mulVec (dy.comp_hasDerivAt 1 dx)
  rw [zero_mulVec, zero_add, ← jacmat_mulVec, mulVec_mulVec] at df
  refine contrast (pos _ base_mem) e (hasDerivAt_pi.mp df 0) ?_
  unfold base at *
  rwa [mulVec_neg,Pi.neg_apply,neg_lt_zero]

/-- Samples within each dyad. -/
private def sample (z : ℕ → Zoom) (n : ℕ) (t : ℝ) := (z n).f (t • base) 0

variable {l : Filter ℕ}

private lemma transfer {τ : ℝ → ℝ} {f : ℕ → ℝ → ℝ} {r : ℕ → ℝ}
    (hr : Tendsto r l (𝓝 0)) (p : ∀ᶠ n in l, 0 < r n)
    (lim : ∀ t : ℝ, 0 < t →
      Tendsto (fun n => (r n)⁻¹ * (f n t - f n 1)) l (𝓝 (τ t)))
    (c : Contrast τ) :
    ∀ᶠ n in l, |f n 2⁻¹ - f n 1| < 1 ∧ Contrast (f n) := by
  have t₂ := lim _ (inv_pos_of_pos two_pos)
  have t := hr.mul t₂
  rw [zero_mul] at t
  have h := ((t₂.sub (lim _ two_pos)).const_mul 9).eventually_lt
    (((lim 4⁻¹ (by norm_num)).sub (lim 4 (by norm_num))).const_mul 4) c
  filter_upwards [p,t.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by simp)), h] with n hn s g
  constructor
  · change |r n * ((r n)⁻¹ * _)| < 1 at s
    rwa [mul_inv_cancel_left₀ hn.ne'] at s
  · apply (mul_lt_mul_iff_right₀ (inv_pos_of_pos hn)).mp
    rarith [g]

private lemma trend {unit : ℕ → ℝ} (p : Profile c d l z past base q unit)
    (shape : Constant q ∨ LinearQ q) :
    ∀ᶠ n in l, |sample z n 2⁻¹ - sample z n 1| < 1 ∧ Contrast (sample z n) := by
  have pos := p.vague.positive
  obtain ⟨b,H,h⟩ := p.collapse (Tested.homogeneous pos p.sharp shape)
  obtain ⟨B,hB,t⟩ := h.fine
  have sm := h.zero.norm
  rw [norm_zero] at sm
  refine transfer sm (h.frames.mono fun _ hi => norm_pos_iff.mpr hi.2.nz) ?_
    (rational h.rational h.loc shape pos B hB)
  intro s hs
  unfold sample
  simp only [one_smul]
  exact tendsto_pi_nhds.mp (t _ (smul_past hs base_mem)) 0

private lemma impossible {f : ℕ → ℝ → ℝ}
    (deep : Tendsto (fun n => f n 1) atTop atTop)
    (step : ∀ n t, f (n+1) t = f n (2⁻¹*t))
    (h : ∀ᶠ n in atTop, |f n 2⁻¹ - f n 1| < 1 ∧ Contrast (f n)) : False := by
  let a n := f n 1
  let g n := 5 * (a (n+1) + a (n+2)) - 4 * (a n + a (n+3))
  obtain ⟨N,h⟩ := eventually_atTop.mp h
  have small n (hn : N ≤ n) : |a (n+1) - a n| < 1 := by
    simpa only [a,step n 1,mul_one] using (h _ hn).1
  have dec n (hn : N ≤ n) : g (n+1) ≤ g n := by
    have gap := (h (n+2) (by omega)).2
    dsimp [g,a]
    -- rewrite in f n then use the contrast at the central index
    have sample₂ t : f (n+2) t = f n (2⁻¹*(2⁻¹*t)) := by rw [step (n+1),step]
    unfold Contrast at gap
    simp only [sample₂] at gap
    rw [step (n+3), step (n+2), step (n+2), sample₂, sample₂, sample₂, step n]
    norm_num at gap ⊢
    rarith [gap]
  have upper n (hn : N ≤ n) : g n ≤ g N := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact (dec m hm).trans ih
  have bound n (hn : N ≤ n) : a n ≤ (g N + 12)/2 := by
    have u := upper n hn
    change 5 * (a (n+1) + a (n+2)) - 4 * (a n + a (n+3)) ≤ g N at u
    obtain ⟨i,-⟩ := abs_lt.mp (small n hn)
    obtain ⟨j,-⟩ := abs_lt.mp (small (n+1) (by omega))
    obtain ⟨-,k⟩ := abs_lt.mp (small (n+2) (by omega))
    rarith [i,j,k,u]
  obtain ⟨n,hn,big⟩ := ((eventually_ge_atTop N).and
    (deep.eventually (eventually_gt_atTop ((g N + 12)/2)))).exists
  exact big.not_ge (bound _ hn)

private lemma vol_step (c : Cell)
    (h : ∀ n x, (z (n+1)).f x = (z n).f ((2:ℝ)⁻¹ • x)) (n : ℕ) (x : X) :
    (z (n+1)).volume c x = (z n).volume c ((2:ℝ)⁻¹ • x) / 2^4 := by
  rw [Zoom.volume,Zoom.volume,funext (h n),jac_smul,det_smul,Fintype.card_fin,abs_mul,
    abs_of_pos (pow_pos (inv_pos_of_pos two_pos) _),inv_pow,div_eq_inv_mul,mul_assoc]

private lemma along_profile [CurvatureAPI] [ConformalAPI]
    (echo : Echo c tail) (dev : d.Valid c)
    (bl : Blowup c tail atTop z past) (u : Ends) :
    ∃ q unit, Profile c d (along u) z past base q unit := by
  refine profile (u := u.val) echo dev open_past convex_past.isPreconnected base_mem ?_ ?_
  · refine ⟨bl.zoom.filter_mono u.2,fun x hx => (bl.flat _ hx).mono fun _ p =>
      ⟨p.1.filter_mono (prod_mono u.2 le_rfl), p.2.mono_left (prod_mono u.2 le_rfl)⟩,
      fun x hx => (bl.deep _ hx).mono_left (prod_mono u.2 le_rfl)⟩
  · intro y hy
    obtain ⟨r,h,g⟩ := bl.good echo dev hy
    exact ⟨r,h,g.filter_mono (prod_mono u.2 le_rfl)⟩

theorem contradiction [CurvatureAPI] [ConformalAPI] [Frames] (echo : Echo c tail)
    (escape : Tendsto (fun x => x 0) tail atTop)
    (bl : Blowup c tail atTop z past)
    (dyad : ∀ n x, (z (n+1)).f x = (z n).f ((2:ℝ)⁻¹ • x)) : False := by
  obtain ⟨d,dev⟩ := Frames.device c echo.vacuum.1
  choose q unit p using along_profile echo dev bl
  have select := Degree.select (smul_past (inv_pos_of_pos two_pos)) (vol_step c dyad)
    open_past ⟨_,base_mem⟩ (fun u => (p u).vague) (fun u => (p u).small)
  apply impossible (f := sample z)
  · simp only [sample, one_smul]
    exact escape.comp (at_point (bl.deep _ base_mem))
  · intro n t
    rw [sample,sample,dyad,smul_smul]
  · refine ev_ultra fun u hu => trend (p ⟨u,hu⟩) ?_
    exact select.imp (fun e => e _) (fun e => e _)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Dyad
