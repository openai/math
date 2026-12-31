module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Stdlim

/-!
# Leading coefficients in hypervectors

`Lead x s y` means that `s` is a positive scale and `x/s` has shadow `y`. E.g. in an energy
estimate at probes, we can often read off the leading coefficient of a term at scale
`p.A ^ 2`, and check positivity etc. just on this coefficient, working over the reals.
The point of this predicate is compositionality: if e.g. `Lead x s y` and `Lead x' s' y'`,
then `Lead (x • x') (s*s') (y • y')`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Ultra Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The coefficient of `x` to leading order at positive scale `s` is `y`. -/
structure Lead (x : Hy E) (s : Hy ℝ) (y : E) : Prop where
  pos : Ev (0 < s)
  near : Near (𝓝 y) (s⁻¹ • x)

variable {s t : Hy ℝ} {x x' : Hy E} {y y' : E}

lemma lead_one : Lead x 1 y ↔ Near (𝓝 y) x := by
  constructor
  · intro h; simpa only [inv_one, one_smul] using h.near
  · intro h; exact ⟨.of_forall one_pos, by simpa only [inv_one, one_smul]⟩

namespace Lead

lemma unique (h : Lead x s y) (h' : Lead x s y') : y = y' :=
  h.near.unique h'.near

lemma congr (h : Lead x s y) (hx : Ev (x = x')) : Lead x' s y :=
  ⟨h.pos, h.near.congr (hx.mono fun e => congrArg (s⁻¹ • ·) e)⟩

lemma congr_scale (h : Lead x s y) (hs : Ev (s = t)) : Lead x t y :=
  ⟨(h.pos.and hs).mono fun ⟨p,e⟩ => p.trans_eq e,
    h.near.congr (hs.mono fun e => congrArg (fun a => a⁻¹ • x) e)⟩

private lemma ev_norm_le (hs : Ev (0 < s)) (C : ℝ) :
    Ev (‖s⁻¹ • x‖ ≤ C) ↔ Ev (|‖x‖| ≤ C * |s|) := by
  have aux {P Q : Hy Prop} (h : Ev (P ↔ Q)) : Ev P ↔ Ev Q :=
    ⟨fun g => (h.and g).mono fun ⟨e,p⟩ => e.mp p,
     fun g => (h.and g).mono fun ⟨e,q⟩ => e.mpr q⟩
  apply aux
  exact hs.mono fun p => by
    rw [abs_norm, abs_of_pos p, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.le),
      inv_mul_le_iff₀ p, mul_comm]

lemma bound (h : Lead x s y) : ‖x‖ ≲ s :=
  let ⟨C,c,hb⟩ := h.near.bounded
  ⟨C,c,(ev_norm_le h.pos C).mp (hb.mono fun e => e.le)⟩

protected lemma «exists» [ProperSpace E] (hs : Ev (0 < s)) (hx : ‖x‖ ≲ s) :
    ∃ y, Lead x s y := by
  obtain ⟨C,-,hx⟩ := hx
  obtain ⟨y,hy⟩ := exists_near_of_norm_le ((ev_norm_le hs C).mpr hx)
  exact ⟨y,hs,hy⟩

lemma little (h : Lead x s 0) : ‖x‖ ≺₀ s := by
  intro C c
  apply (ev_norm_le h.pos C).mp
  simpa only [Ev, Metric.mem_closedBall, dist_zero_right] using
    Metric.nhds_basis_closedBall.tendsto_right_iff.mp h.near C c

lemma of_little (hs : Ev (0 < s)) (hx : ‖x‖ ≺₀ s) : Lead x s 0 := by
  refine ⟨hs, Metric.nhds_basis_closedBall.tendsto_right_iff.mpr fun C c => ?_⟩
  simpa only [Ev, Metric.mem_closedBall, dist_zero_right] using
    (ev_norm_le hs C).mpr (hx c)

lemma eq_zero (h : Lead x s y) (hx : ‖x‖ ≺₀ s) : y = 0 :=
  h.unique (of_little h.pos hx)

lemma same_order (h : Lead x s y) (hy : y ≠ 0) : ‖x‖ ≐ s :=
  ⟨h.bound, Classical.byContradiction fun hn => hy (h.eq_zero (StrictBound.little hn))⟩

/-! ### Operations -/

lemma refl (hs : Ev (0 < s)) : Lead s s 1 :=
  ⟨hs, (Near.const (1 : ℝ)).congr (hs.mono fun p => (inv_mul_cancel₀ p.ne').symm)⟩

lemma const (a : E) : Lead a 1 a :=
  lead_one.mpr (.const _)

protected lemma zero (hs : Ev (0 < s)) : Lead 0 s (0 : E) :=
  ⟨hs, by simp only [smul_zero]; exact .const _⟩

lemma add (h : Lead x s y) (h' : Lead x' s y') : Lead (x + x') s (y + y') :=
  ⟨h.pos, by simp only [smul_add]; exact h.near.add h'.near⟩

lemma sub (h : Lead x s y) (h' : Lead x' s y') : Lead (x - x') s (y - y') :=
  ⟨h.pos, by simp only [smul_sub]; exact h.near.sub h'.near⟩

lemma neg (h : Lead x s y) : Lead (-x) s (-y) :=
  ⟨h.pos, by simp only [smul_neg]; exact h.near.neg⟩

lemma eq_of_sub (h : Lead x s y) (h' : Lead x' s y') (hx : ‖x - x'‖ ≺₀ s) : y = y' :=
  sub_eq_zero.mp ((h.sub h').eq_zero hx)

lemma congr_little (h : Lead x s y) (hx : ‖x - x'‖ ≺₀ s) : Lead x' s y := by
  simpa only [sub_sub_cancel, sub_zero] using h.sub (of_little h.pos hx)

lemma map {g : E → F} (h : Lead x 1 y) (hg : ContinuousAt g y) :
    Lead (g x) 1 (g y) :=
  lead_one.mpr ((lead_one.mp h).map_nhds hg)

/-- Continuous positively homogeneous maps. -/
lemma hom {g : E → F} (h : Lead x s y) (hg : ContinuousAt g y)
    (hhom : ∀ c : ℝ, 0 ≤ c → ∀ x, g (c • x) = c • g x) :
    Lead (g x) s (g y) :=
  ⟨h.pos, (h.near.map_nhds hg).congr
    (h.pos.mono fun p => hhom _ (inv_nonneg.mpr p.le) _)⟩

lemma clm (h : Lead x s y) (g : E →L[ℝ] F) : Lead (g x) s (g y) :=
  h.hom g.continuous.continuousAt (fun _ _ _ => map_smul g _ _)

lemma norm (h : Lead x s y) : Lead ‖x‖ s ‖y‖ :=
  h.hom continuous_norm.continuousAt fun c hc _ => by rw [norm_smul, Real.norm_of_nonneg hc]; rfl

lemma clm_apply {g : Hy (E →L[ℝ] F)} {g' : E →L[ℝ] F}
    (hg : Lead g s g') (h : Lead x t y) : Lead (g x) (s * t) (g' y) := by
  refine ⟨(hg.pos.and h.pos).mono (fun ⟨p,q⟩ => mul_pos p q), ?_⟩
  refine (hg.near.clm_apply h.near).congr (.of_forall ?_)
  intro i
  rw [smul_apply, map_smul, mul_inv, mul_smul]

lemma smul {c : Hy ℝ} {c' : ℝ} (hc : Lead c s c') (h : Lead x t y) :
    Lead (c • x) (s * t) (c' • y) :=
  (hc.clm (ContinuousLinearMap.lsmul ℝ ℝ)).clm_apply h

lemma const_smul (h : Lead x s y) (c : ℝ) : Lead (c • x) s (c • y) := by
  simpa only [one_mul] using (const c).smul h

lemma prodMk {a : Hy F} {b : F} (h : Lead x s y) (g : Lead a s b) :
    Lead (x,a) s (y,b) :=
  ⟨h.pos, h.near.prodMk g.near⟩

lemma fst {a : Hy (E × F)} {b : E × F} (h : Lead a s b) : Lead a.1 s b.1 :=
  ⟨h.pos, h.near.fst⟩

lemma snd {a : Hy (E × F)} {b : E × F} (h : Lead a s b) : Lead a.2 s b.2 :=
  ⟨h.pos, h.near.snd⟩

lemma sum {ι : Type*} (hs : Ev (0 < s)) (w : Finset ι)
    {a : Hy (ι → E)} {b : ι → E} (h : ∀ i ∈ w, Lead (a i) s (b i)) :
    Lead (∑ i ∈ w, a i) s (∑ i ∈ w, b i) := by
  classical
  induction w using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .zero hs
  | @insert i w hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun _ hm => h _ (Finset.mem_insert_of_mem hm))

section Pi
variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)]
variable {a : Hy (∀ i, E i)} {b : ∀ i, E i}

lemma pi (hs : Ev (0 < s)) (h : ∀ i, Lead (a i) s (b i)) : Lead a s b :=
  ⟨hs, near_pi.mpr fun i => (h i).near⟩

lemma apply (h : Lead a s b) (i : ι) : Lead (a i) s (b i) :=
  ⟨h.pos, h.near.apply i⟩

end Pi

/-! ### Scalars -/

variable {x x' : Hy ℝ} {y y' : ℝ}

lemma bound_real (h : Lead x s y) : x ≲ s :=
  (abs_same x).2.trans h.bound

lemma little_real (h : Lead x s 0) : x ≺₀ s :=
  (abs_same x).2.trans_little h.little

lemma of_little_real (hs : Ev (0 < s)) (hx : x ≺₀ s) : Lead x s 0 :=
  of_little hs ((abs_same x).1.trans_little hx)

lemma eq_zero_real (h : Lead x s y) (hx : x ≺₀ s) : y = 0 :=
  h.unique (of_little_real h.pos hx)

lemma exists_real (hs : Ev (0 < s)) (hx : x ≲ s) : ∃ y, Lead x s y :=
  Lead.exists hs ((abs_same x).1.trans hx)

lemma abs (h : Lead x s y) : Lead |x| s |y| :=
  h.norm

lemma mul (h : Lead x s y) (h' : Lead x' t y') : Lead (x * x') (s * t) (y * y') :=
  h.smul h'

lemma pow (h : Lead x s y) (n : ℕ) : Lead (x ^ n) (s ^ n) (y ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .const _
  | succ n ih => simp only [pow_succ]; exact ih.mul h

lemma inv (h : Lead x s y) (hy : y ≠ 0) : Lead x⁻¹ s⁻¹ y⁻¹ :=
  ⟨h.pos.mono fun p => inv_pos.mpr p, by
    simpa only [smul_eq_mul, mul_inv] using h.near.inv hy⟩

lemma div (h : Lead x s y) (h' : Lead x' t y') (hy : y' ≠ 0) :
    Lead (x / x') (s / t) (y / y') := by
  simp only [div_eq_mul_inv]; exact h.mul (h'.inv hy)

lemma le (h : Lead x s y) (h' : Lead x' s y') (hx : Ev (x ≤ x')) : y ≤ y' :=
  h.near.le h'.near ((h.pos.and hx).mono fun ⟨p,le⟩ =>
    mul_le_mul_of_nonneg_left le (inv_nonneg.mpr p.le))

lemma nonneg (h : Lead x s y) (hx : Ev (0 ≤ x)) : 0 ≤ y :=
  (Lead.zero h.pos).le h hx

lemma ev_lt (h : Lead x s y) (h' : Lead x' s y') (hy : y < y') : Ev (x < x') :=
  (h.pos.and (h.near.ev_lt h'.near hy)).mono fun ⟨p,lt⟩ =>
    (mul_lt_mul_iff_right₀ (inv_pos.mpr p)).mp lt

lemma ev_pos (h : Lead x s y) (hy : 0 < y) : Ev (0 < x) :=
  (Lead.zero h.pos).ev_lt h hy

end Lead

lemma Lead.trans_scale {r : ℝ} (h : Lead x s y) (g : Lead s t r) :
    Lead x t (r • y) := by
  refine ⟨g.pos, (g.near.smul h.near).congr ?_⟩
  exact h.pos.mono fun p => by
    rw [smul_eq_mul, mul_smul, smul_inv_smul₀ p.ne']

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
