module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.Sample
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Weak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# Corrected flow convergence

Last step of the kernel results. The short-segment estimates for
the generator yield primitive estimates on whole intervals via
a maximum principle (stepping back from a maximum along a short
segment). Thus we can apply the small-primitive criterion for ODEs in
`Bichar`.

We also show raw convergence in the low-amplitude regime.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Bichar Ultra _root_.Filter
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix
open scoped ChartNotation

open ContinuousLinearMap

local notation "Z" => ℝ × Phase
open _root_.Set

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Choosing parameters -/

structure Prepared (s : Scale) (n : ℕ) : Prop where
  small : s.r ^ (0.09 : ℝ) ≤ s.K⁻¹
  bend : (s.K ^ n + s.K) * s.K * s.η ^ 2 ≤ s.r ^ (1.2 : ℝ)
  bite : s.K ^ n * s.η ≤ (s.K ^ (n+5))⁻¹
  pay : ((s.K ^ (n+5))⁻¹ + 2 * (s.K ^ (n+5))⁻¹ * s.K) * (1 + s.K ^ n * s.K) ≤ s.K⁻¹
  vert {g₀ g₁ D x} (hl : LocalData s g₀ g₁ D x) :
    ‖g₁ x - g₀ x‖ ≤ s.K⁻¹ ∧
    ∀ p : V 3, s.K⁻¹ ≤ ‖p‖ → ‖p‖ ≤ s.K →
      ‖vertical (Scene.tool.statCorr g₀ g₁ s D) (x,p)‖ ≤ s.K⁻¹

/-- First choose a power `n` budgeting pointwise costs.
Then request stronger parameters to obtain short-segment averages
saving `n+5` powers. Also request some auxiliary inequalities. -/
structure Ready (n m : ℕ) : Prop where
  point : Pointwise Scene.tool n
  le : n ≤ m
  passes : Passes (n+5) m
  prepared {s : Scale} : s.Good m → (m : ℝ) ≤ s.K → Prepared s n

lemma grows {x : Hy ℝ} (h : Near atTop x) : 1 ≺ x := by
  rintro ⟨C,-,e⟩
  obtain ⟨i,a,b⟩ := (e.and (h.mem (Ioi_mem_atTop C))).exists_point
  exact (not_lt_of_ge (by simpa using (le_abs_self _).trans a)) (show C < @x i from b)

namespace Rich

variable {s : Hy Scale} {m : Hy ℕ} (h : Rich s m)
include h

lemma pay (n : ℕ) :
    Ev (((s.K^(n+5))⁻¹ + 2 * (s.K^(n+5))⁻¹ * s.K) * (1 + s.K^n * s.K) ≤ s.K⁻¹) := by
  have q := grows (near_atTop.mpr fun c => (h.huge.const_lt c).mono le_of_lt)
  simp only [pow_add]
  ugrow [q,h.K_pos,h.good.mono fun h => one_le_pow₀ h.K_gt.le (n := n)]

lemma vert {g₀ g₁ : Hy Met} {D : Hy (X → ℝ)} {x : Hy X} (hl : Ev (LocalData s g₀ g₁ D x)) :
    Ev (‖g₁ x - g₀ x‖ ≤ s.K⁻¹ ∧
      ∀ p : V 3, s.K⁻¹ ≤ ‖p‖ → ‖p‖ ≤ s.K →
        ‖vertical (Scene.tool.statCorr g₀ g₁ s D) (x,p)‖ ≤ s.K⁻¹) := by
  have i := h.point_input hl
  refine Ev.and ?_ ?_
  · have w : Within s.r x x := h.r_pos.mono fun h => by simp [(Real.rpow_pos_of_pos h _).le]
    ugrow [(i.data _ w).incr.val,h.small,h.K_bound,h.K_pos]
  · simp only [ev_forall,ev_imp]
    intro p a b
    have hp : ‖p‖ ≐[fund s] 1 := by ugrow [a,b,h.K_bound,h.K_pos]
    unfold Device.statCorr
    ugrow [(tool_basic.bounds i hp).vert.val,h.small,h.r_pos,h.K_bound,h.K_pos]

lemma prep (n : ℕ) : Ev (Prepared s n) := by
  have sm : Ev (s.r ^ (0.09 : ℝ) ≤ s.K⁻¹) := by ugrow [h.K_bound,h.K_pos,h.r_pos,h.small]
  have be : Ev ((s.K ^ n + s.K) * s.K * s.η ^ 2 ≤ s.r ^ (1.2 : ℝ)) := by
    ugrow [h.K_power n,h.K_bound,h.r_pos,h.small,h.η_le]
  have bi : Ev (s.K ^ n * s.η ≤ (s.K ^ (n+5))⁻¹) := by
    ugrow [h.K_power n,h.r_pos,h.small,h.η_le,h.K_power (n+5),
      show Ev (0 < s.K ^ (n+5)) from h.K_pos.mono fun p => pow_pos p _]
  have v : Ev (∀ g₀ g₁ D x, LocalData s g₀ g₁ D x →
      ‖g₁ x - g₀ x‖ ≤ s.K⁻¹ ∧
      ∀ p : V 3, s.K⁻¹ ≤ ‖p‖ → ‖p‖ ≤ s.K →
        ‖vertical (Scene.tool.statCorr g₀ g₁ s D) (x,p)‖ ≤ s.K⁻¹) := by
    simp only [ev_forall,ev_imp]
    exact fun _ _ _ _ => h.vert
  filter_upwards [sm,be,bi,h.pay n,v] with i a b c d e using ⟨a,b,c,d,e _ _ _ _⟩

end Rich

lemma ready : ∃ n m, Ready n m := by
  obtain ⟨n, hn⟩ := tool_basic.point.exists
  have p : ∀ᶠ m in atTop, ∀ s, Scale.Good s m → (m : ℝ) ≤ s.K → Prepared s n := by
    refine eventually_iff_near.mpr fun m hm => ?_
    simp only [ev_forall, ev_imp]
    exact fun _ hg hl => Rich.prep ⟨hm,hl,hg⟩ n
  obtain ⟨m,hp,hpass,le⟩ := (p.and ((passes (n+5)).and (eventually_ge_atTop n))).exists
  exact ⟨n,m,hn,le,hpass,hp _⟩

/-! ## Short steps control primitives -/

open MeasureTheory intervalIntegral

variable {a b : ℝ}

structure Steps (a b η ρ C : ℝ) (f : ℝ → E) : Prop where
  cont : ContinuousOn f (uIcc a b)
  bound : ∀ t ∈ uIcc a b, ‖f t‖ ≤ C
  rate : 0 < ρ
  bite : C * η ≤ ρ
  step : ∀ t ∈ uIcc a b, ∃ l, 0 < l ∧ l ≤ η ∧
    (t-l ∈ uIcc a b → ‖∫ u in (0:ℝ)..1, f (t-l*u)‖ ≤ ρ)

namespace Steps

variable {η ρ C : ℝ} {f : ℝ → E} (h : Steps a b η ρ C f)
include h

lemma forward {x y : ℝ} (hx : x ∈ uIcc a b) (hy : y ∈ uIcc a b) (hle : x ≤ y) :
    ‖∫ u in x..y, f u‖ ≤ ρ + 2*ρ*(y-x) := by
  have sub := uIcc_subset_uIcc hx hy
  have hi {p q : ℝ} (hp : p ∈ uIcc a b) (hq : q ∈ uIcc a b) :=
    (h.cont.mono (uIcc_subset_uIcc hp hq)).intervalIntegrable (μ := volume)
  have hc := continuousOn_primitive_interval' (hi hx hy) left_mem_uIcc
  obtain ⟨t,ht,hm⟩ := isCompact_uIcc.exists_isMaxOn (nonempty_uIcc) (hc.norm.sub
    (show ContinuousOn (fun t => 2*ρ*(t-x)) _ from (by fun_prop)))
  have ht' := sub ht
  obtain ⟨l,hl,hη,g⟩ := h.step _ ht'
  rw [uIcc_of_le hle] at ht
  rcases le_total x (t-l) with far | near
  · have htl := Icc_subset_uIcc ⟨far,(sub_le_self t hl.le).trans ht.2⟩
    have e := integral_add_adjacent_intervals (hi hx (sub htl)) (hi (sub htl) ht')
    have ef := smul_integral_comp_sub_mul (a := 0) (b := 1) f l t
    rw [mul_zero,mul_one,sub_zero] at ef
    have hm := hm htl
    simp only [mem_ofPred, Pi.sub_apply, ← e, ← ef] at hm
    replace hm := hm.trans (sub_le_sub (norm_add_le ..) le_rfl)
    rw [norm_smul,Real.norm_of_nonneg hl.le] at hm
    linarith only [hm, mul_pos hl h.rate, mul_le_mul_of_nonneg_left (g (sub htl)) hl.le]
  · rw [← sub_le_iff_le_add]
    refine (hm right_mem_uIcc).trans ?_
    simp only [Pi.sub_apply]
    have hd := sub_nonneg.mpr ht.1
    have hp := h.rate
    refine (sub_le_self _ (by positivity)).trans ?_
    refine (norm_integral_le_of_norm_le_const (fun _ hu =>
      h.bound _ (uIcc_subset_uIcc hx ht' (uIoc_subset_uIcc hu)))).trans ?_
    rw [abs_of_nonneg hd]
    exact (mul_le_mul_of_nonneg_left (by linarith) ((norm_nonneg _).trans (h.bound x hx))).trans h.bite

lemma any {x y : ℝ} (hx : x ∈ uIcc a b) (hy : y ∈ uIcc a b) :
    ‖∫ u in x..y, f u‖ ≤ ρ + 2*ρ*|b-a| := by
  have hp := h.rate
  rcases le_total x y with le | le
  · refine (h.forward hx hy le).trans ?_
    gcongr
    rw [← max_sub_min_eq_abs]
    exact sub_le_sub hy.2 hx.1
  · rw [integral_symm,norm_neg]
    refine (h.forward hy hx le).trans ?_
    gcongr
    rw [← max_sub_min_eq_abs]
    exact sub_le_sub hx.2 hy.1

end Steps

variable {n m : ℕ}

lemma Steps.good [CompleteSpace E] [CompleteSpace F]
    {f : ℝ → E} {g : ℝ → F} {s : Scale}
    (h : Steps a b s.η (s.K ^ (n+5))⁻¹ (s.K ^ n) f)
    (hp : Prepared s n) (hlen : |b-a| ≤ s.K)
    (L : E →L[ℝ] F) (hl : ∀ x, ‖L x‖ ≤ ‖x‖)
    (he : EqOn g (L ∘ f) (uIcc a b)) :
    PrimGood g a b s.K⁻¹ := by
  have hk := (abs_nonneg _).trans hlen
  intro u hu
  refine le_trans ?_ hp.pay
  gcongr
  · have sub := uIcc_subset_uIcc_left hu
    rw [intervalIntegral.integral_congr (show EqOn g (fun t => L (f t)) _ from he.mono sub),
      L.intervalIntegral_comp_comm (h.cont.mono sub).intervalIntegrable]
    refine (hl _).trans ((h.any left_mem_uIcc hu).trans ?_)
    gcongr
  · refine (le_abs_self _).trans ((norm_setIntegral_le_of_norm_le_const
      (μ := volume) (s := uIoc a b) (f := fun t => ‖g t‖)
      (C := s.K^n) (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_lt_top) ?_).trans ?_)
    · intro t ht
      have hm := uIoc_subset_uIcc ht
      rw [norm_norm, he hm]
      exact (hl _).trans (h.bound t hm)
    · rw [measureReal_def,Real.volume_uIoc,ENNReal.toReal_ofReal (abs_nonneg _)]
      gcongr

lemma bend {c v : ℝ → E} {N l t u : ℝ}
    (d : ∀ x ∈ uIcc a b, HasDerivAt c (v x) x)
    (dd : ∀ x ∈ uIcc a b, ∃ y, HasDerivAt v y x ∧ ‖y‖ ≤ N)
    (hM : 0 ≤ N) (ht : t ∈ uIcc a b) (hl : 0 ≤ l) (he : t-l ∈ uIcc a b)
    (hu : u ∈ Icc (t-l) t) :
    ‖c u - (c t + (u-t) • v t)‖ ≤ N * l^2 := by
  have sub := (Icc_subset_uIcc).trans (uIcc_subset_uIcc he ht)
  have len {x} (hx : x ∈ Icc (t-l) t) : ‖x-t‖ ≤ l := abs_le.mpr (by constructor <;> linarith [hx.1,hx.2])
  have dv (x) (hx : x ∈ Icc (t-l) t) : ‖v x - v t‖ ≤ N*l := by
    refine ((convex_uIcc a b).norm_image_sub_le_of_norm_deriv_le
      (fun x hx => (dd x hx).choose_spec.1.differentiableAt)
      (fun x hx => (dd x hx).choose_spec.1.deriv.symm ▸ (dd x hx).choose_spec.2) ht (sub hx)).trans ?_
    exact mul_le_mul_of_nonneg_left (len hx) hM
  let f x := c x - (c t + (x-t) • v t)
  have df (x) (hx : x ∈ Icc (t-l) t) : HasDerivAt f (v x-v t) x := by
    apply (d x (sub hx)).sub
    simpa only [one_smul] using
      (((hasDerivAt_id' x).sub_const t).smul_const (v t)).const_add (c t)
  have h := (convex_Icc (t-l) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (df x hx).hasDerivWithinAt) dv (right_mem_Icc.mpr (by linarith)) hu
  rw [show f t = 0 by simp [f], sub_zero] at h
  rw [sq,← mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (len hu) (by positivity))

/-- From `Assay` get small curve averages going backward by
an adaptive time step (to fit the normalization / length
in the original tests). -/
lemma assay_steps {c v : ℝ → Z} {H : Z → E} {s : Scale}
    (hs : s.Good m) (hp : Prepared s n)
    (d : ∀ t ∈ uIcc a b, HasDerivAt c (v t) t)
    (dd : ∀ t ∈ uIcc a b, ∃ y, HasDerivAt v y t ∧ ‖y‖ ≤ (s.K ^ n + s.K) * s.K)
    (hv : ∀ t ∈ uIcc a b, 1 ≤ ‖posCLM (v t)‖ ∧ ‖v t‖ ≤ s.K)
    (hc : ContinuousOn (H ∘ c) (uIcc a b))
    (hb : ∀ t ∈ uIcc a b, ‖H (c t)‖ ≤ s.K ^ n)
    (ha : ∀ t ∈ uIcc a b, Assay (n+5) s (c t) H) :
    Steps a b s.η (s.K ^ (n+5))⁻¹ (s.K ^ n) (H ∘ c) := by
  have hk := hs.K_pos
  have hη := hs.η_pos
  refine ⟨hc,hb,by positivity,hp.bite,?_⟩
  intro t ht
  let k := ‖posCLM (v t)‖⁻¹
  have hk' := lt_of_lt_of_le zero_lt_one (hv t ht).1
  have p : 0 < k := inv_pos.mpr hk'
  have u : k ≤ 1 := inv_le_one_of_one_le₀ (hv t ht).1
  let l := k * s.η
  have hl : 0 < l := mul_pos p hη
  have cap : l ≤ s.η := mul_le_of_le_one_left hη.le u
  refine ⟨l,hl,cap,fun he => ?_⟩
  have maps : MapsTo (fun x => t-l*x) band (Icc (t-l) t) := fun x hx =>
    ⟨sub_le_sub le_rfl (mul_le_of_le_one_right hl.le hx.2),
      sub_le_self _ (mul_nonneg hl.le hx.1)⟩
  refine ha t ht (-(k • v t)) ?_ ?_ (fun x => c (t-l*x)) ?_ ?_
  · rw [norm_neg,norm_smul,Real.norm_of_nonneg p.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) u).trans (hv t ht).2
  · rw [map_neg,map_smul,norm_neg,norm_smul,Real.norm_of_nonneg p.le]
    exact inv_mul_cancel₀ hk'.ne'
  · exact hc.comp (by fun_prop)
      (maps.mono_right (Icc_subset_uIcc.trans (uIcc_subset_uIcc he ht)))
  · intro x hx
    rw [Lab.seg,smul_neg,smul_smul,←neg_smul,
      show -(x*s.η*k) = t-l*x-t by dsimp [l]; ring]
    refine (bend d dd (by positivity) ht hl.le he (maps hx)).trans (le_trans ?_ hp.bend)
    gcongr

/-! ## On a ray -/

def phaseRestriction : (Z →L[ℝ] Phase) →L[ℝ] (Phase →L[ℝ] Phase) :=
  (compL ℝ _ _ _).flip (inr ℝ _ _)

lemma phaseRestriction_norm (T : Z →L[ℝ] Phase) : ‖phaseRestriction T‖ ≤ ‖T‖ := by
  apply opNorm_le_bound _ (norm_nonneg _)
  intro x
  exact (T.le_opNorm (0,x)).trans_eq (by simp [Prod.norm_def])

lemma phaseRestriction_eq {f : Z → Phase} {z : Z} (h : DifferentiableAt ℝ f z) :
    phaseRestriction (fderiv ℝ f z) = fderiv ℝ (fun e => f (z.1,e)) z.2 :=
  (h.hasFDerivAt.comp (f := fun e => (z.1,e)) _
    ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id ..))).fderiv.symm

/-- Conditions along a ray that will enable `assay_steps`. -/
structure Checkpoint (n : ℕ) (s : Scale) (g₀ g₁ : Met) (c : Corr) (z : Z) : Prop where
  ref_cd : ContDiffAt ℝ 1 (field g₀) z
  cd : ContDiffAt ℝ 1 (cField g₁ c) z
  ref_der : ‖fderiv ℝ (field g₀) z‖ ≤ s.K
  value : ‖cField g₁ c z‖ ≤ s.K
  bound : ‖fderiv ℝ (fieldError g₀ g₁ c) z‖ ≤ s.K ^ n
  assay : Assay (n+5) s z (fderiv ℝ (fieldError g₀ g₁ c))

namespace Checkpoint

variable {s : Scale} {g₀ g₁ : Met} {c : Corr} {z : Z}
    (h : Checkpoint n s g₀ g₁ c z)
include h

lemma sub :
    fderiv ℝ (fieldError g₀ g₁ c) z =
      fderiv ℝ (cField g₁ c) z - fderiv ℝ (field g₀) z :=
  fderiv_sub h.cd.differentiableAt_one h.ref_cd.differentiableAt_one

lemma proj :
    phaseRestriction (fderiv ℝ (fieldError g₀ g₁ c) z) =
      cMat g₁ c z - fieldD g₀ z := by
  rw [h.sub,map_sub,phaseRestriction_eq h.cd.differentiableAt_one,
    phaseRestriction_eq h.ref_cd.differentiableAt_one]
  rfl

lemma cost : ‖fderiv ℝ (cField g₁ c) z‖ ≤ s.K ^ n + s.K := by
  have hb := h.bound
  rw [h.sub] at hb
  exact (norm_le_norm_sub_add ..).trans (add_le_add hb h.ref_der)

omit h

lemma prim (hs : s.Good m) (hp : Prepared s n) {e : Phase}
    (hlen : |b-a| ≤ s.K)
    (h : ∀ t ∈ uIcc a b, CLives g₁ c a e t ∧
      Checkpoint n s g₀ g₁ c (t,cRay g₁ c a e t)) :
    PrimGood (dErr g₁ c (fieldD g₀) a e) a b s.K⁻¹ := by
  let path (t : ℝ) := (t,cRay g₁ c a e t)
  let v t : Z := (1,cField g₁ c (path t))
  let H := fderiv ℝ (fieldError g₀ g₁ c)
  have cp t (ht : t ∈ uIcc a b) : Checkpoint n s g₀ g₁ c (path t) := (h t ht).2
  have d t (ht : t ∈ uIcc a b) : HasDerivAt path (v t) t := (hasDerivAt_id' t).prodMk (h t ht).1.deriv
  have vel t (ht : t ∈ uIcc a b) : ‖v t‖ ≤ s.K :=
    max_le (by simpa [v] using hs.K_gt.le) (cp t ht).value
  refine (assay_steps (H := H) hs hp d ?_ ?_ ?_
    (fun t ht => (cp t ht).bound)
    (fun t ht => (cp t ht).assay)).good hp hlen
      phaseRestriction phaseRestriction_norm (fun t ht => (cp t ht).proj.symm)
  · intro t ht
    have h := (cp t ht).cd.differentiableAt_one.hasFDerivAt.comp_hasDerivAt t (d t ht)
    refine ⟨_, (hasDerivAt_const ..).prodMk h, ?_⟩
    rw [Prod.norm_def]
    simp only [norm_zero,max_eq_right (norm_nonneg _)]
    exact (le_opNorm ..).trans (mul_le_mul (cp t ht).cost (vel t ht)
      (norm_nonneg _) ((norm_nonneg _).trans (cp t ht).cost))
  · intro t ht
    refine ⟨?_,vel t ht⟩
    exact le_trans (by change 1 ≤ ‖(1 : ℝ)‖; simp) (norm_le_pi_norm _ 0)
  · intro t ht
    exact (((cp t ht).cd.sub (cp t ht).ref_cd).continuousAt_fderiv one_ne_zero
      |>.comp (d t ht).continuousAt).continuousWithinAt

end Checkpoint

/-! ## Background -/

lemma near_size {x : Hy ℝ} {a : ℝ} (h : Near (𝓝 a) x) : x ≲ 1 := by
  have := near_nhds_iff.mp h
  simp only [Real.dist_eq] at this
  ugrow [this]

lemma near_nz {x : Hy ℝ} {a : ℝ} (h : Near (𝓝 a) x) (ha : a ≠ 0) : x ≐ 1 := by
  have := near_nhds_iff.mp h
  simp only [Real.dist_eq] at this
  ugrow [this, Ev.of_forall ha]

omit [NormedSpace ℝ E] in
lemma near_move {x y : Hy E} {a : E} (h : Near (𝓝 a) x) (d : ‖y-x‖ ≺ 1) : Near (𝓝 a) y :=
  h.trans_dist (near_zero_iff.mpr (by simpa only [dist_eq_norm,norm_sub_rev] using d))

lemma near_jet_size {f : Hy (E → F)} {f₀ : E → F} {x : Hy E} {x₀ : E}
    (hf : TendsCAt n uf @f f₀ x₀) (hx : Near (𝓝 x₀) x) :
    Near (𝓝 (jnorm n f₀ x₀)) (jnorm n f x) := by
  induction n with
  | zero => simp only [jnorm_zero]; exact (hf.near hx).norm
  | succ n ih =>
    simp only [jnorm_succ]
    exact (ih (hf.of_le (by exact_mod_cast n.le_succ))).max (hf.near_jet hx le_rfl).norm

variable {U : Set X} {g : Met} {g₀ g₁ : Hy Met} {x : Hy X}

lemma Halo.move (hx : Halo U x) {y : Hy X} (d : ‖y-x‖ ≺ 1) : Halo U y :=
  let ⟨_,h,n⟩ := hx
  ⟨_,h,near_move n d⟩

namespace Background

variable (h : Background U g g₀ g₁)
include h

lemma det (hx : Halo U x) : (g₀ x).det ≐ 1 := by
  obtain ⟨z,hz,n⟩ := hx
  exact near_nz (((h.tends _ hz).near n).map_nhds continuousAt_id.matrix_det)
    (h.sliced _ hz).det_ne

lemma inv (hx : Halo U x) : (g₀ x)⁻¹ 0 0 ≐ 1 := by
  obtain ⟨z,hz,n⟩ := hx
  exact near_nz (((h.tends _ hz).near n).map_nhds
    ((continuousAt_id.matrix_inv (h.sliced _ hz).det_ne).matrix_elem 0 0))
    (h.sliced _ hz).inv_neg.ne

lemma cd (hx : Halo U x) : Ev (ContDiffAt ℝ 60 g₀ x) :=
  let ⟨_,hz,n⟩ := hx
  (h.tends _ hz).ev_contDiffAt n (by decide)

lemma jet (hx : Halo U x) : jnorm 60 g₀ x ≲ 1 :=
  let ⟨_,hz,n⟩ := hx
  near_size (near_jet_size (n := 60) (h.tends _ hz) n)

lemma around (hx : Halo U x) : Ev (∀ᶠ y in 𝓝 x, Sliced (g₀ y) ∧ Sliced (g₁ y)) := by
  obtain ⟨z,hz,n⟩ := hx
  obtain ⟨s,hs,h⟩ := exists_set_of_near (fun y => Sliced (g₀ y) ∧ Sliced (g₁ y))
    (fun y ny => (h.inputs _ ⟨z,hz,ny⟩).mono fun g => ⟨g.1,g.2.1⟩)
  filter_upwards [n.mem (eventually_eventually_nhds.mpr hs),h] with i g h
  exact g.mono h

lemma reg : ∀ z ∈ U, Regular g z :=
  fun _ hz => ⟨(h.tends _ hz).contDiffAt.of_le (by decide),
    (h.op.eventually_mem hz).mono h.sliced⟩

lemma reg₁ : ∀ z ∈ U, ∀ᶠ y in uf ×ˢ 𝓝 z, Regular (@g₁ y.1) y.2 := by
  intro z hz
  refine (eventually_prod_near (Regular g₁)).mpr fun y ny => ?_
  have hy : Halo U y := ⟨z,hz,ny⟩
  filter_upwards [h.around hy,h.inputs _ hy] with i s d
  exact ⟨d.2.2.of_le (by decide),s.mono fun _ g => g.2⟩

lemma base (d : ∀ y : Hy X, Halo U y → ‖g₁ y - g₀ y‖ ≺ 1) :
    BaseLimit uf @g₁ g U where
  op := h.op
  regular := h.reg
  eventually_regular := h.reg₁
  metric z hz := .zero
    ((tendsto_prod_near g₁ _).mpr fun y ny =>
      near_move ((h.tends _ hz).near ny) (d y ⟨z,hz,ny⟩))
    ((h.reg₁ _ hz).mono fun _ h => h.cd.continuousAt)
    ((h.op.eventually_mem hz).mono fun _ hy => (h.reg _ hy).cd.continuousAt)

lemma two : TendsCOn 2 uf @g₀ g U :=
  fun _ hz => (h.tends _ hz).of_le (by decide)

lemma field_one : TendsCOn 1 uf (fun i => field (@g₀ i)) (field g) (phaseOver U) :=
  fun _ hz => tends_field (h.two _ hz.1) (h.sliced _ hz.1) hz.2

end Background

structure HerePhase (U : Set X) (z : Hy Z) : Prop where
  halo : Halo U (posCLM z)
  size : ‖z.2.2‖ ≐ 1

lemma back_here (z : Z) : atPhase (posCLM z) z.2.2 = z := pack.apply_symm_apply z

lemma near_fd {f : Hy (E → F)} {f₀ : E → F} {y : Hy E} {y₀ : E}
    (hf : TendsCAt 1 uf @f f₀ y₀) (hy : Near (𝓝 y₀) y) :
    Near (𝓝 (fderiv ℝ f₀ y₀)) (fderiv ℝ f y) :=
  hy.index_pair.map (hf.tendsto_fderiv le_rfl)

lemma herePhase {z : Hy Z} {z₀ : Z} (hz : z₀ ∈ phaseOver U) (hn : Near (𝓝 z₀) z) :
    HerePhase U z :=
  ⟨⟨_,hz.1,hn.map_nhds posCLM.continuous.continuousAt⟩,
    near_nz hn.snd.snd.norm (norm_ne_zero_iff.mpr hz.2)⟩

lemma vert_eq {c : Corr} {z : X} (h : c.Regular 1 z) {p : V₃} (hp : p ≠ 0) :
    vertical c (z,p) = fderiv ℝ (c.bwd z) p - .id ℝ _ := by
  have d : DifferentiableAt ℝ (c.bwd z) p :=
    (h.symm.cd hp).differentiableAt_one.comp p
      (differentiableAt_const z |>.prodMk differentiableAt_id)
  have e := fderiv_fun_sub d differentiableAt_id
  rw [fderiv_id] at e
  exact e

lemma tends_of_vert {c : Hy Corr}
    (reg : ∀ y : Hy X, Halo U y → Ev (c.Regular 1 y))
    (small : ∀ y : Hy X, Halo U y → ∀ p : Hy V₃, ‖p‖ ≐ 1 → ‖vertical c (y,p)‖ ≺ 1) :
    TendsCorr uf @c Corr.unit U := by
  suffices TendsCorr uf (fun i => (@c i).symm) Corr.unit U from this.symm
  apply tendsCorr_of_vert (fun _ _ => Corr.regular_unit ..)
  · intro z hz
    exact (eventually_prod_near (c.symm.Regular 1)).mpr fun _ n =>
      (reg _ ⟨_,hz,n⟩).mono Corr.Regular.symm
  intro z hz p hp
  refine (tendsto_prod_near (fun a : Q => fderiv ℝ (c.bwd a.1) a.2) _).mpr ?_
  intro a n
  have ha : Halo U a.1 := ⟨z,hz,n.fst⟩
  have he : Ev (vertical c a = fderiv ℝ (c.bwd a.1) a.2 - .id ℝ _) := by
    filter_upwards [reg _ ha,n.snd.ev_ne (.const _) hp] with i h p using vert_eq h p
  rw [show Corr.unit.fwd z = id from rfl,fderiv_id]
  refine near_move (.const _) ?_
  vgrow [he,small _ ha _ (near_nz n.snd.norm (norm_ne_zero_iff.mpr hp))]

/-! ## Statistical convergence -/

structure Trial (n m : ℕ) (U : Set X) (g : Met) (g₀ g₁ : Hy Met)
    (s : Hy Scale) (D : Hy (X → ℝ)) : Prop
    extends Stat m U g g₀ g₁ s D where
  ready : Ready n m

namespace Trial
open Ultra.Extensions

variable {s : Hy Scale} {D : Hy (X → ℝ)}
    (h : Trial n m U g g₀ g₁ s D)

local notation "K" => s.K
local notation "c" => Scene.tool.statCorr g₀ g₁ s D
local notation "ci" => (fun i => Scene.tool.statCorr (@g₀ i) (@g₁ i) (@s i) (@D i))

include h

lemma big : 1 ≺ K := grows h.large

lemma pos : Ev (0 < K) := h.good.mono Scale.Good.K_pos

lemma enough : Ev ((m : ℝ) ≤ K) := near_atTop.mp h.large m

lemma prep : Ev (Prepared s n) := (h.good.and h.enough).mono fun p => h.ready.prepared p.1 p.2

lemma footprint : s.r ^ (0.09 : ℝ) ≺ 1 := by
  ugrow [h.prep.mono Prepared.small,h.big,h.good.mono Scale.Good.r_pos]

lemma move (hx : Halo U x) {y : Hy X} (d : Ev (‖y-x‖ ≤ 2*s.r ^ (0.09 : ℝ))) :
    Halo U y := hx.move (by ugrow [d,h.footprint])

lemma point (hx : Halo U x) : Ev (PointData s g₀ g₁ D x) := by
  obtain ⟨cd,l,u⟩ := h.scale x hx
  have hd : Ev (K⁻¹ ≤ |(g₀ x).det|) := by ugrow [h.det hx,h.big]
  have hi : Ev (K⁻¹ ≤ |(g₀ x)⁻¹ 0 0|) := by ugrow [h.inv hx,h.big]
  have hj : Ev (jnorm 60 g₀ x ≤ K) := by ugrow [h.jet hx,h.big,h.pos]
  have lo : Ev (K⁻¹ ≤ D x) := by ugrow [l,cd.left,h.big]
  have up : Ev (jnorm 60 D x ≤ K) := by ugrow [u,h.big,h.pos]
  filter_upwards [hd,hi,hj,lo,up,cd,h.cd hx,h.inputs _ hx,h.test _ hx]
    with i d j g l u w f t r
  exact ⟨t.1,t.2.1,d,j,f,t.2.2,g,r.osc.jet.le,r.ric.jet.le,w.2,l,u⟩

lemma data (hx : Halo U x) : Ev (LocalData s g₀ g₁ D x) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun d => h.point (h.move hx d)

lemma bounds (hx : Halo U x) : Ev (PointBounds n s g₀ g₁ D c x) := by
  filter_upwards [h.good,h.enough,h.data hx] with i g l d
  exact h.ready.point.bounds (g.mono h.ready.le) ((Nat.cast_le.mpr h.ready.le).trans l) d

lemma high {k : Hy ℕ}
    (hk : ∀ y : Hy X, Halo U y → Ev (High k g₀ g₁ D (fun _ => s.r) y))
    (hx : Halo U x) : Ev ((c).Regular k x) := by
  have a : Ev (∀ y, ‖y-x‖ ≤ 2*s.r ^ (0.09 : ℝ) → High k g₀ g₁ D (fun _ => s.r) y) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun d => hk _ (h.move hx d)
  exact ((h.bounds hx).and a).mono fun p => p.1.high p.2

lemma corr_reg : ∀ z ∈ U, ∀ᶠ y in uf ×ˢ 𝓝 z, (ci y.1).Regular 2 y.2 :=
  fun _ hz => (eventually_prod_near ((c).Regular 2)).mpr fun _ ny =>
    (h.bounds ⟨_,hz,ny⟩).mono PointBounds.regular

omit [NormedSpace ℝ E] in
lemma tiny {u : Hy E} (hu : Ev (‖u‖ ≤ K⁻¹)) : ‖u‖ ≺ 1 := by ugrow [hu,h.big]

lemma base : BaseLimit uf @g₁ g U := h.toBackground.base fun _ hx =>
  h.tiny ((h.prep.and (h.data hx)).mono fun p => (p.1.vert p.2).1)

lemma corr : TendsCorr uf ci Corr.unit U := by
  apply tends_of_vert («c» := c)
    (fun _ hx => (h.bounds hx).mono fun b => regular_of_le b.regular (by decide))
  intro y hy p hp
  have l : Ev (K⁻¹ ≤ ‖p‖) := by ugrow [hp,h.big]
  have u : Ev (‖p‖ ≤ K) := by ugrow [hp,h.big,h.pos]
  apply h.tiny
  filter_upwards [h.prep,h.data hy,l,u] with i a d l u using (a.vert d).2 p l u

variable {z : Hy Z} {z₀ : Z}

lemma spot (hz : HerePhase U z) : Ev (Spot s g₀ g₁ D z) := by
  have l : Ev (K⁻¹ ≤ ‖z.2.2‖) := by ugrow [hz.size,h.big]
  have u : Ev (‖z.2.2‖ ≤ K) := by ugrow [hz.size,h.big,h.pos]
  have t : Ev (∀ y, ‖y-posCLM z‖ ≤ s.r ^ (0.09 : ℝ) → Test s g₀ g₁ y) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun d =>
      h.test _ (hz.halo.move (by ugrow [d,h.footprint]))
  filter_upwards [h.data hz.halo,l,u,t] with i a l u t using ⟨a,t,l,u⟩

lemma err (hz : HerePhase U z) :
    Ev (‖cField g₁ c z - field g₀ z‖ ≤ K⁻¹ ∧
      ‖fderiv ℝ (fieldError g₀ g₁ c) z‖ ≤ K^n) := by
  filter_upwards [h.bounds hz.halo,h.spot hz] with i b e
  rw [← back_here z]
  exact ⟨b.value e.lower e.upper,b.deriv e.lower e.upper⟩

lemma near_field (hz : z₀ ∈ phaseOver U) (hn : Near (𝓝 z₀) z) :
    Near (𝓝 (field g z₀)) (cField g₁ c z) :=
  near_move ((h.field_one _ hz).near hn) (h.tiny (h.err (herePhase hz hn)).left)

lemma generator : GeneratorLimit uf @g₁ ci g U :=
  fun _ hz => (tendsto_prod_near (cField g₁ c) _).mpr fun _ => h.near_field hz

lemma lite : Lite uf @g₁ g U := lite_of_cField h.base h.corr h.generator

omit [NormedSpace ℝ E] in
lemma cap {u : Hy E} {u₀ : E} (hu : Near (𝓝 u₀) u) : Ev (‖u‖ ≤ K) := by
  ugrow [near_size hu.norm,h.big,h.pos]

lemma check (hz : z₀ ∈ phaseOver U) (hn : Near (𝓝 z₀) z) :
    Ev (Checkpoint n s g₀ g₁ c z) := by
  have f := h.field_one _ hz
  have cd := generatorCD_of_regular («ci» := ci) h.base h.corr_reg _ hz
  have p := herePhase hz hn
  filter_upwards [f.ev_contDiffAt hn (by decide),hn.index_pair.ev cd,
    h.cap (near_fd f hn),h.cap (h.near_field hz hn),(h.err p).right,h.spot p,h.good,h.enough]
    with i f cd j v e sp g l
  exact ⟨f,cd,j,v,e,h.ready.passes _ _ _ _ _ g l sp⟩

omit h in
lemma time {u v t : Hy ℝ} (hu : Near (𝓝 a) u) (hv : Near (𝓝 b) v)
    (ht : Ev (t ∈ uIcc u v)) : ∃ r ∈ uIcc a b, Near (𝓝 r) t := by
  have l := hu.min hv
  have g := hu.max hv
  have ht' : Ev (t ∈ Icc (min a b - 1) (max a b + 1)) := by
    filter_upwards [l.mem (le_mem_nhds (sub_one_lt _)), g.mem (ge_mem_nhds (lt_add_one _)), ht]
      with i p q d
    exact ⟨le_trans p d.1,le_trans d.2 q⟩
  obtain ⟨r,-,n⟩ := isCompact_Icc.exists_near ht'
  exact ⟨r,⟨l.le n ht.left,n.le g ht.right⟩,n⟩

lemma ray_good {e : Phase} (hr : Through g U a e b)
    {v w : Hy ℝ} {q : Hy Phase}
    (hv : Near (𝓝 a) v) (hq : Near (𝓝 e) q) (hw : Near (𝓝 b) w) :
    Ev (PrimGood (dErr g₁ c (fieldD g₀) v q) v w K⁻¹) := by
  have f : Ev (∀ t ∈ uIcc v w, CLives g₁ c v q t ∧
      Checkpoint n s g₀ g₁ c (t,cRay g₁ c v q t)) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    obtain ⟨r,rt,n⟩ := time hv hw ht
    have seg := hr.sub rt
    refine Ev.and (h.lite.tends_clives h.corr seg hv.tendsto hq.tendsto n.tendsto) ?_
    have nf : Near (𝓝 (ray g a e r)) (cRay g₁ c v q t) :=
      h.lite.tendsto_cRay h.corr seg hv.tendsto hq.tendsto n.tendsto
    exact h.check seg.phase_finish (n.prodMk nf)
  filter_upwards [h.good,h.prep,h.cap (hw.sub hv),f] with i g p l f
  exact Checkpoint.prim g p l f

/-- The convergence now follows. Reference coefficients in the
primitive comparison criterion come from the smoother sequence `g₀`,
so that the error is the one for which we have a rate.
C⁰ convergence of the corrected generator has guaranteed that
when we perturb the ray we track the limiting one, so in particular
we always stay where the estimates work. -/
theorem plus : Plus uf @g₁ ci g U := by
  apply plus_of_reference h.base h.corr h.generator h.corr_reg h.two
  intro a e b hr δ hδ
  refine (eventually_prod_near (fun y : ℝ × Phase × ℝ =>
    PrimGood (dErr g₁ c (fieldD g₀) y.1 y.2.1) y.1 y.2.2 δ)).mpr ?_
  intro y ny
  have d : Ev (K⁻¹ ≤ δ) := by ugrow [h.big, Ev.of_forall hδ]
  filter_upwards [h.ray_good hr ny.fst ny.snd.fst ny.snd.snd,d] with i h d
  exact fun t ht => (h t ht).trans d

end Trial

theorem Ready.statistical (h : Ready n m) : Scene.tool.Statistical m where
  plus s := Trial.plus ⟨s,h⟩
  high s hk _ hx := Trial.high ⟨s,h⟩ hk hx

/-! ## Low amplitude -/

lemma tends_perturb (B : Budget)
    (f g : Hy (E → F)) {f₀ : E → F} {y : E} (hf : TendsCAt 1 uf @f f₀ y)
    (h : ∀ x : Hy E, Near (𝓝 y) x → Ev (ContDiffAt ℝ 1 (g - f) x) ∧
      ‖(g-f) x‖ ≺[B] 1 ∧ ‖fderiv ℝ (g-f) x‖ ≺[B] 1) :
    TendsCAt 1 uf @g f₀ y := by
  have ht : TendsCAt 1 uf (fun i => @g i - @f i) (fun _ => 0) y := by
    apply tends_one contDiffAt_const
    · exact (eventually_prod_near (fun z => ContDiffAt ℝ 1 (g-f) z)).mpr
        fun x n => (h x n).1
    · refine (tendsto_prod_near (g-f) _).mpr fun x n => near_nhds_iff.mpr ?_
      simpa only [dist_zero_right] using (h x n).2.1.strict
    · rw [fderiv_fun_const,Pi.zero_apply]
      refine (tendsto_prod_near (fderiv ℝ (g-f)) _).mpr fun x n => near_nhds_iff.mpr ?_
      simpa only [dist_zero_right] using (h x n).2.2.strict
  simpa only [Pi.sub_apply,sub_add_cancel,zero_add] using ht.add hf

-- Here we take a budget allowing subpower losses (in particular
-- logarithmic). Without averaging, even the first derivatives of
-- the error and correction are small. So we get ordinary local C¹
-- convergence for the generator and momentum change.

namespace Small

variable {r : Hy ℝ} {δ : ℝ} (h : Small U g g₀ g₁ r δ)
include h

local notation "B" => Budget.subpow 0 r⁻¹
local notation "A" => (r ^ δ)
local notation "c" => Scene.tool.corr g₀ g₁ (fun _ => 1) (fun _ => r)
local notation "ci" => (fun i => Scene.tool.corr (@g₀ i) (@g₁ i) (fun _ => 1) (fun _ => @r i))

lemma huge : Huge 0 r⁻¹ := by
  intro x hx
  obtain ⟨u,he⟩ := std_zero_iff.mp hx
  ugrow [he,h.small,h.pos]

lemma ne : Ev (r ≠ 0) := h.pos.mono fun p => p.ne'

lemma thin : r ≺[B] 1 := by ugrow [h.huge.one_strict,h.pos]

lemma log : Real.log r ≲[B] 1 := by
  have := h.huge.log_subpow
  simp only [Real.log_inv] at this
  ugrow [this]

lemma a_pos : Ev (0 < A) := h.pos.mono fun p => Real.rpow_pos_of_pos p _

lemma light : A ≺[B] 1 := by
  have hi := h.huge.one_strict_rpow (.const δ) (.of_forall h.gain)
  have e : Ev (r⁻¹ ^ δ = A⁻¹) := h.pos.mono fun p => Real.inv_rpow p.le _
  ugrow [e,hi,h.a_pos]

lemma gjet (hx : Halo U x) : JetAt B 60 1 g₀ x :=
  ⟨h.cd hx,Budget.of_bound _ (h.jet hx)⟩

lemma incr (hx : Halo U x) : BoostJet B 50 r (A*r) (g₁-g₀) x := by
  apply BoostJet.of_jnorm h.ne
  · filter_upwards [h.cd hx,h.inputs _ hx] with i d e
    exact (e.2.2.sub d).of_le (by decide)
  · have e : Ev (r ^ (1+δ) = r*A) :=
      h.pos.mono fun p => by rw [Real.rpow_add p,Real.rpow_one]
    ugrow [e,h.osc _ hx]

lemma duo (hx : Halo U x) : Duo B 33 r A g₀ g₁ x where
  nonzero := h.ne
  small := by ugrow [h.light,h.thin]
  sym₀ := (h.around hx).mono fun h => h.mono fun _ h => h.1.isSymm
  sym₁ := (h.around hx).mono fun h => h.mono fun _ h => h.2.isSymm
  det := Budget.of_bound _ (h.det hx).2
  reg := .of_jet (jcut (h.gjet hx) (by decide)) h.thin.bound
  diff := (h.incr hx).cut (by decide)

lemma data (hx : Halo U x) :
    Data B 33 r A (Real.sqrt r) g₀ g₁ (fun _ => 1) (fun _ => r) x where
  sliced₀ := (h.inputs _ hx).left
  sliced₁ := (h.inputs _ hx).right.left
  det := by ugrow [h.det hx]
  inv := by ugrow [h.inv hx]
  reg := jcut (h.gjet hx) (by decide)
  incr := (h.incr hx).cut (by decide)
  src := by
    apply (h.duo hx).of_ric (by ugrow [h.light,h.pos])
    apply Budget.Bound.trans (.of_le (.of_forall (jnorm_nonneg ..))
      (.of_forall (jnorm_mono (show 33 ≤ 50 by decide))))
    ugrow [h.ric _ hx,h.pos]
  D_pos := .of_forall one_pos
  e_pos := h.pos
  D_size := ⟨.rfl,.rfl⟩
  e_size := ⟨.rfl,.rfl⟩
  D_jet := .const (by vgrow [])
  e_jet := .const (by vgrow [])

lemma input (hx : Halo U x) :
    Input B 1 r A (Real.sqrt r) g₀ g₁ (fun _ => 1) (fun _ => r) x where
  ε_pos := h.pos
  small := h.thin
  log := h.log
  A_pos := h.a_pos
  amp := by ugrow [h.light,h.pos,h.thin]
  τ_pos := by ugrow [h.pos]
  lo := by ugrow [h.pos,h.thin]
  hi := .rfl
  data y d := by
    unfold Within at d
    exact h.data (hx.move (by ugrow [d,h.small,h.pos]))

lemma base : BaseLimit uf @g₁ g U := by
  refine h.toBackground.base fun y hy => Budget.StrictBound.strict (b := B) ?_
  ugrow [(h.incr hy).val,h.light,h.thin]

lemma bounds (hx : Halo U x) {p : Hy V₃} (hp : ‖p‖ ≐ 1) :
    Bounds B 1 r A (Real.sqrt r) g₀ g₁ c x p :=
  tool_basic.bounds (h.input hx) (by ugrow [hp])

lemma corr : TendsCorrOne uf ci Corr.unit U := by
  suffices TendsCorrOne uf (fun i => (ci i).symm) Corr.unit U from this.symm
  refine ⟨fun _ _ => Corr.regular_unit .., fun z hz => ?_, fun z hz p hp => ?_⟩
  · exact (eventually_prod_near ((c).symm.Regular 1)).mpr fun y n =>
      (tool_basic.reg (h.input ⟨z,hz,n⟩)).mono fun r => regular_of_le r.symm (by decide)
  · apply tends_perturb B Prod.snd (fun a => (c).bwd a.1 a.2) contDiffAt_snd.tendsCAt
    intro y n
    have w := (h.bounds ⟨z,hz,n.fst⟩
      (near_nz n.snd.norm (norm_ne_zero_iff.mpr hp))).small
    refine ⟨w.cd h.ne, ?_, ?_⟩
    · change ‖correction c y‖ ≺[B] 1
      ugrow [w.val,h.light,h.thin]
    · change ‖fderiv ℝ (correction c) y‖ ≺[B] 1
      vgrow [w.deriv.val,h.ne,h.light]

lemma field_limit : TendsCOn 1 uf (fun i => cField (@g₁ i) (ci i)) (field g) (phaseOver U) := by
  intro z hz
  apply tends_perturb B (field g₀) (cField g₁ c) (h.field_one _ hz)
  intro y n
  have p := herePhase hz n
  have w := h.bounds p.halo p.size
  have v := w.value
  have d := w.deriv
  simp only [back_here] at v d
  refine ⟨v.cd h.ne, ?_, ?_⟩
  · change ‖fieldError g₀ g₁ c y‖ ≺[B] 1
    ugrow [v.val,h.light,h.thin,h.pos]
  · change ‖fderiv ℝ (fieldError g₀ g₁ c) y‖ ≺[B] 1
    ugrow [d.val,h.light]

lemma raw : Plus uf @g₁ (fun _ => Corr.unit) g U :=
  (plus_iff_unit h.corr).mp (plus_of_tends_generator h.base h.corr.corr h.field_limit)

end Small

/-! ## Provider -/

theorem provider : API where
  works :=
    let ⟨_,m,h⟩ := ready
    ⟨Scene.tool,tool_basic,m,h.statistical⟩
  ho := fun h => Small.raw h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Geometry.Kernel.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel
