module

public import Mathlib.Analysis.Complex.Schwarz

/-!
# Translation-invariant mean
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta

open Set Filter Topology

variable {X Y : Type}

private lemma meanFilter (l : Filter X) [l.NeBot] :
    ∃ M : (X → ℝ) →ₗ[ℝ] ℝ, ∀ (f : X → ℝ) {a b},
      (∀ᶠ x in l, f x ∈ Icc a b) → M f ∈ Icc a b := by
  let u := Ultrafilter.of l
  let F := (u : Filter X)
  let S : Submodule ℝ (X → ℝ) :=
    { carrier := {f | ∃ c, Tendsto f F (𝓝 c)}
      zero_mem' := ⟨_, tendsto_const_nhds⟩
      add_mem' := by rintro f g ⟨_,hf⟩ ⟨_,hg⟩; exact ⟨_, hf.add hg⟩
      smul_mem' := by rintro c f ⟨_,hf⟩; exact ⟨_, hf.const_smul c⟩ }
  have tend (f : S) : Tendsto f.val F (𝓝 (F.limUnder f.val)) := by
    obtain ⟨c,hc⟩ := f.prop
    rwa [hc.limUnder_eq]
  let L : S →ₗ[ℝ] ℝ :=
    { toFun := fun f => F.limUnder f.val
      map_add' := fun f g => ((tend f).add (tend g)).limUnder_eq
      map_smul' := fun c f => ((tend f).const_smul c).limUnder_eq }
  obtain ⟨M,hM⟩ := L.exists_extend
  refine ⟨M, ?_⟩
  intro f a b hf
  obtain ⟨c,hc,ht⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map f)
    (le_principal_iff.mpr (Ultrafilter.of_le l hf))
  change Tendsto f F (𝓝 c) at ht
  have hd := LinearMap.congr_fun hM ⟨f,c,ht⟩
  change M f = F.limUnder f at hd
  rwa [hd, ht.limUnder_eq]

/-- Positive normalized functional on bounded functions, linearly extended. -/
structure Average (X : Type) where
  r : (X → ℝ) →ₗ[ℝ] ℝ
  bound : ∀ (f : X → ℝ) {a b}, (∀ x, f x ∈ Icc a b) → r f ∈ Icc a b

private lemma cesaro :
    ∃ M : Average ℕ, ∀ (f : ℕ → ℝ) {a b}, (∀ x, f x ∈ Icc a b) →
      M.r (fun n => f (n+1)) = M.r f := by
  obtain ⟨U,hU⟩ := meanFilter (atTop : Filter ℕ)
  let m : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
    { toFun := fun f n => (∑ i ∈ Finset.range n, f i)/n
      map_add' := by intros; ext; simp [Finset.sum_add_distrib, add_div]
      map_smul' := by intros; ext; simp [← Finset.mul_sum, mul_div_assoc] }
  have hb (f : ℕ → ℝ) {a b} (hf : ∀ x, f x ∈ Icc a b) :
      U (m f) ∈ Icc a b := by
    apply hU
    filter_upwards [eventually_gt_atTop 0] with n hn
    constructor
    · apply (le_div_iff₀ (by positivity)).mpr
      simpa [mul_comm] using Finset.sum_le_sum (s := Finset.range n) fun x _ => (hf x).1
    · apply (div_le_iff₀ (by positivity)).mpr
      simpa [mul_comm] using Finset.sum_le_sum (s := Finset.range n) fun x _ => (hf x).2
  refine ⟨⟨U.comp m, hb⟩, ?_⟩
  intro f a b hf
  rw [← sub_eq_zero, ← map_sub]
  by_contra H
  obtain ⟨ε,hε,ε'⟩ := exists_between (abs_pos.mpr H)
  apply ε'.not_ge
  rw [abs_le]
  apply hU
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((b-a)/ε))] with n hn hn'
  replace hn' := (div_le_iff₀ hε).mp hn'
  change (∑ i ∈ Finset.range n, (f (i+1) - f i)) / n ∈ _
  rw [Finset.sum_range_sub]
  rcases hf 0 with ⟨h1,h2⟩
  rcases hf n with ⟨h3,h4⟩
  have h : 0 < (n : ℝ) := by positivity
  exact ⟨(le_div_iff₀ h).mpr (by linarith), (div_le_iff₀ h).mpr (by linarith)⟩

def pre (g : Y → X) : (X → ℝ) →ₗ[ℝ] (Y → ℝ) where
  toFun f y := f (g y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [AddCommGroup X]

def Average.Invariant (M : Average X) (x : X) : Prop :=
  ∀ (f : X → ℝ) {a b}, (∀ x, f x ∈ Icc a b) → M.r (fun y => f (y+x)) = M.r f

private lemma finiteInvariant (s : Finset X) : ∃ M : Average X, ∀ x ∈ s, M.Invariant x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨⟨LinearMap.proj 0, fun _ _ _ hf => hf 0⟩, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨M,hM⟩ := ih
    obtain ⟨U,hU⟩ := cesaro
    let l : (X → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
      LinearMap.pi (fun n => M.r.comp (pre (· + n • x)))
    refine ⟨⟨U.r.comp l, fun _ _ _ hf => U.bound _ fun _ => M.bound _ fun _ => hf _⟩, ?_⟩
    intro y hy f a b hf
    change U.r (l _) = U.r (l _)
    rcases Finset.mem_insert.mp hy with he | hy'
    · subst y
      refine Eq.trans ?_ (hU (l f) (fun _ => M.bound _ fun _ => hf _))
      apply congrArg
      funext n
      change M.r (fun z => f (z+n • x+x)) = M.r (fun z => f (z+(n+1) • x))
      simp [add_smul, add_assoc]
    · apply congrArg
      funext n
      refine Eq.trans ?_ (hM y hy' _ (fun z => hf (z+n • x)))
      change M.r (fun z => f (z+n • x+y)) = M.r (fun z => f (z+y+n • x))
      simp [add_right_comm]

/-- Translation invariant mean. No properties required on unbounded functions other than
linearity. -/
structure Mean (X : Type) [AddCommGroup X] extends Average X where
  trans : ∀ x, toAverage.Invariant x

instance : Nonempty (Mean X) := by
  choose M hM using finiteInvariant (X := X)
  obtain ⟨U,hU⟩ := meanFilter (atTop : Filter (Finset X))
  let L := LinearMap.pi (fun s => (M s).r)
  refine ⟨⟨⟨U.comp L, fun _ _ _ hf => hU _ (.of_forall fun s => (M s).bound _ hf)⟩, ?_⟩⟩
  intro x f a b hf
  change U (L _) = U (L _)
  rw [← sub_eq_zero, ← map_sub, ← mem_singleton_iff, ← Icc_self]
  apply hU
  filter_upwards [eventually_ge_atTop ({x} : Finset X)] with s hs
  change (M s).r _ - (M s).r f ∈ _
  rw [hM s x (Finset.singleton_subset_iff.mp hs) f hf, sub_self]
  exact ⟨le_rfl,le_rfl⟩

namespace Mean

variable (M : Mean X)

def push [AddCommGroup Y] (T : X ≃+ Y) : Mean Y where
  r := M.r.comp (pre T)
  bound := fun _ _ _ hf => M.bound _ (fun _ => hf _)
  trans := by
    rintro y f a b hf
    obtain ⟨x,rfl⟩ := T.surjective y
    have h := M.trans x (fun x => f (T x)) fun _ => hf _
    simp only [map_add] at h
    exact h

@[simp] theorem push_r [AddCommGroup Y] (T : X ≃+ Y) (f : Y → ℝ) :
    (M.push T).r f = M.r (fun x => f (T x)) := rfl

@[simp] theorem r_const (a : ℝ) : M.r (fun _ => a) = a := by
  simpa using M.bound (fun _ => a) (fun _ => ⟨le_rfl,le_rfl⟩)

theorem r_add (f g : X → ℝ) :
    M.r (fun x => f x + g x) = M.r f + M.r g := map_add M.r f g

theorem r_sub (f g : X → ℝ) :
    M.r (fun x => f x - g x) = M.r f - M.r g := map_sub M.r f g

theorem r_mul (a : ℝ) (f : X → ℝ) :
    M.r (fun x => a * f x) = a * M.r f := map_smul M.r a f

theorem r_sum {ι : Type} (s : Finset ι) (f : ι → X → ℝ) :
    M.r (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, M.r (f i) := by
  rw [← map_sum]
  simp only [← Finset.sum_apply]

theorem r_congr {f g : X → ℝ} (h : ∀ x, f x = g x) :
    M.r f = M.r g := congrArg _ (funext h)

theorem abs_r_le {f : X → ℝ} {b : ℝ} (hf : ∀ x, |f x| ≤ b) : |M.r f| ≤ b :=
  abs_le.mpr (M.bound f fun x => abs_le.mp (hf x))

open ComplexConjugate

def c : (X → ℂ) →ₗ[ℂ] ℂ where
  toFun f := ⟨M.r (fun x => (f x).re), M.r (fun x => (f x).im)⟩
  map_add' := by intros; apply Complex.ext <;> simp [M.r_add]
  map_smul' := by
    intro a f
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, M.r_add, M.r_sub, M.r_mul]

@[simp] theorem re_c (f : X → ℂ) : (M.c f).re = M.r (fun x => (f x).re) := rfl

@[simp] theorem im_c (f : X → ℂ) : (M.c f).im = M.r (fun x => (f x).im) := rfl

@[simp] theorem c_const (a : ℂ) : M.c (fun _ => a) = a := by apply Complex.ext <;> simp

@[simp] theorem c_conj (f : X → ℂ) : M.c (fun x => conj (f x)) = conj (M.c f) := by
  apply Complex.ext
  · simp
  · simp only [im_c, Complex.conj_im]
    exact map_neg M.r _

@[simp] theorem c_real (f : X → ℝ) : M.c (fun x => ↑(f x)) = ↑(M.r f) := by apply Complex.ext <;> simp

theorem c_add (f g : X → ℂ) :
    M.c (fun x => f x + g x) = M.c f + M.c g := map_add M.c f g

theorem c_sub (f g : X → ℂ) :
    M.c (fun x => f x - g x) = M.c f - M.c g := map_sub M.c f g

theorem c_mul (a : ℂ) (f : X → ℂ) :
    M.c (fun x => a * f x) = a * M.c f := map_smul M.c a f

theorem c_sum {ι : Type} (s : Finset ι) (f : ι → X → ℂ) :
    M.c (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, M.c (f i) := by
  rw [← map_sum]
  simp only [← Finset.sum_apply]

theorem c_congr {f g : X → ℂ} (h : ∀ x, f x = g x) :
    M.c f = M.c g := congrArg _ (funext h)

theorem norm_c_le {f : X → ℂ} {b : ℝ} (hf : ∀ x, ‖f x‖ ≤ b) : ‖M.c f‖ ≤ b := by
  rcases eq_or_ne (M.c f) 0 with he | he
  · rw [he,norm_zero]
    exact (norm_nonneg _).trans (hf 0)
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr he)
  have h : ‖M.c f‖ * ‖M.c f‖ = (M.c (fun x => conj (M.c f) * f x)).re := by
    rw [M.c_mul,mul_comm (conj _),Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,sq]
  rw [h, M.re_c]
  refine le_of_abs_le (M.abs_r_le fun x => (Complex.abs_re_le_norm _).trans ?_)
  rw [norm_mul, Complex.norm_conj]
  gcongr
  exact hf x

theorem c_trans (t : X) (f : X → ℂ) {b : ℝ} (hf : ∀ x, ‖f x‖ ≤ b) :
    M.c (fun x => f (x+t)) = M.c f := by
  apply Complex.ext
  · exact M.trans t (fun x => (f x).re)
      fun x => abs_le.mp ((Complex.abs_re_le_norm _).trans (hf x))
  · exact M.trans t (fun x => (f x).im)
      fun x => abs_le.mp ((Complex.abs_im_le_norm _).trans (hf x))

end Mean

open Metric

private lemma ballAux {E : Type} [PseudoMetricSpace E] {f : E → ℂ} {x : E} {B : ℝ}
    (hb : ∀ y ∈ ball x 1, ‖f y‖ ≤ B) : MapsTo f (ball x 1) (closedBall (f x) (2*B)) := by
  intro y hy
  rw [mem_closedBall, dist_eq_norm_sub, two_mul]
  exact (norm_sub_le ..).trans (add_le_add (hb y hy) (hb x (mem_ball_self one_pos)))

/-- Unit-radius Schwarz. -/
lemma schwarz {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x y : E} {B : ℝ} (hd : DifferentiableOn ℂ f (ball x 1))
    (hb : ∀ z ∈ ball x 1, ‖f z‖ ≤ B) (hy : ‖y-x‖ < 1) :
    ‖f y - f x‖ ≤ 2*B * ‖y-x‖ := by
  simpa only [div_one, dist_eq_norm_sub] using
    Complex.dist_le_div_mul_dist_of_mapsTo_ball hd (ballAux hb)
      (show y ∈ ball x 1 from mem_ball_iff_norm.mpr hy)

private lemma slope_estimate {f : ℂ → ℂ} {x y : ℂ} {B : ℝ}
    (hd : DifferentiableOn ℂ f (ball x 1)) (hb : ∀ z ∈ ball x 1, ‖f z‖ ≤ B)
    (hy : ‖y-x‖ < 1) (he : y ≠ x) :
    ‖slope f x y - deriv f x‖ ≤ 2*(2*B) * ‖y-x‖ := by
  rw [← dslope_of_ne f he, ← dslope_same]
  refine schwarz ((Complex.differentiableOn_dslope (ball_mem_nhds _ one_pos)).mpr hd)
    (fun z hz => ?_) hy
  simpa using Complex.norm_dslope_le_div_of_mapsTo_ball hd (ballAux hb) hz

lemma Mean.c_differentiable (M : Mean X) {f : ℂ → X → ℂ}
    (hd : ∀ x, Differentiable ℂ (fun z => f z x))
    (hb : ∀ z, ∃ B : ℝ, ∀ w ∈ ball z 1, ∀ x, ‖f w x‖ ≤ B) :
    Differentiable ℂ (fun z => M.c (f z)) := by
  intro z
  obtain ⟨B,hB⟩ := hb z
  suffices HasDerivAt (fun z => M.c (f z)) (M.c (fun x => deriv (fun z => f z x) z)) z
    from this.differentiableAt
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  have h : Tendsto (fun w => 2*(2*B) * ‖w-z‖) (𝓝[≠] z) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using ((show Continuous (fun x => ‖x-z‖) from by fun_prop).tendsto z).const_mul (2*(2*B))
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z one_pos),
    self_mem_nhdsWithin] with w hw hw'
  rw [slope_def_module, ← map_sub, ← map_smul, ← map_sub]
  refine M.norm_c_le fun x => ?_
  exact slope_estimate (hd x).differentiableOn (fun z hz => hB z hz x)
    (mem_ball_iff_norm.mp hw) hw'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta
