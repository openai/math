module

public import OAI.Analysis.AsymptoticField.Symbol.Basic
public import OAI.Analysis.Calculus.JetBounds.Special
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import OAI.Analysis.Calculus.JetBounds.Integral
import OAI.Analysis.Calculus.JetBounds.CompositionDifference


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

public section

namespace Symbol
open Filter
open Set
open scoped Topology

variable [Scale]
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {d : Depth} {σ : ℝ} {r A B : RepresentativeSequence ℝ} {x : RepresentativeSequence E}

/-! ## Composition -/

section
variable {f : RepresentativeSequence (E → F)} {g : RepresentativeSequence (F → G)}

/-- Composition: only positive-order control needed on the inner function. -/
lemma GJetAt.comp (hg : GJetAt d σ B g (fun i => f i (x i)) A) (hf : HAt d σ r f x B) :
    GJetAt d σ r (fun i y => g i (f i y)) x A := by
  apply of_jetNorm
  intro k hk
  obtain ⟨ρ, a, hρ, ha, hg⟩ := hg.realize hk
  obtain ⟨s, hs, hf'⟩ := (hf.weaken hρ).sharp hk
  refine ⟨s, a, hs, ha, ?_⟩
  filter_upwards [hg, hf.smooth k hk, hf'] with i hg hs hf
  exact hg.comp' hs hf

lemma HAt.comp (hg : HAt d σ B g (fun i => f i (x i)) A) (hf : HAt d σ r f x B) :
    HAt d σ r (fun i y => g i (f i y)) x A :=
  of_center (hg.center.comp hf)

end

/-! ## Elementary functions -/

private lemma to_mul {u v : RepresentativeSequence ℝ} {c : ℝ} (hc : c ≠ 0) (h : u ≼ v) :
    u ≼ (fun i => c * v i) :=
  h.trans ((Growth.mul_left_const c⁻¹ (Growth.refl _)).congr
    (holds_of_all fun _ => inv_mul_cancel_left₀ hc _))

private lemma pos_mag {u v : RepresentativeSequence ℝ} (h : u ≼ v) (hu : Ev i, u i ≠ 0) :
    Ev i, 0 < |v i| := by
  filter_upwards [h 1 one_pos, hu] with i h hi
  exact pos_of_mul_pos_right ((abs_pos.mpr hi).trans_le h) (scalePower_pos ..).le

private lemma inv_growth {u v : RepresentativeSequence ℝ} (h : u ≼ v) (hu : Ev i, u i ≠ 0) :
    v⁻¹ ≼ u⁻¹ := by
  intro ε hε
  filter_upwards [hu, pos_mag h hu, h ε hε] with i hu hv hi
  rw [Pi.inv_apply, Pi.inv_apply, Real.norm_eq_abs, abs_inv, abs_inv,
    ← div_eq_mul_inv, le_div_iff₀ (abs_pos.mpr hu), inv_mul_le_iff₀ hv]
  exact hi.trans_eq (mul_comm ..)

namespace HAt

lemma inv {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {f : RepresentativeSequence (E → 𝕜)} (hf : HAt d σ r f x A) (hn : Ev i, A i ≠ 0)
    (hx : A ≼ (fun i => ‖f i (x i)‖)) :
    GJetAt d σ r (fun i y => (f i y)⁻¹) x (A⁻¹) := by
  apply GJetAt.of_jetNorm
  intro k hk
  obtain ⟨ρ, hρ, he⟩ := (hf.weaken (to_mul (c := 2⁻¹) (by norm_num) hx)).sharp hk
  refine ⟨ρ, _, hρ, Growth.mul_left_const 2 (inv_growth hx hn), ?_⟩
  filter_upwards [hf.smooth k hk, pos_mag hx hn, he] with i hs hi he
  rw [abs_of_nonneg (norm_nonneg _)] at hi
  rw [Pi.inv_apply, ← div_eq_mul_inv]
  apply jetAt_inv_half hs hi le_rfl
  rwa [abs_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)), ← div_eq_inv_mul] at he

lemma cexp {f : RepresentativeSequence (E → ℂ)} (hf : HAt d σ r f x 1)
    (hx : (fun i => Real.exp (f i (x i)).re) ≼ A) :
    GJetAt d σ r (fun i y => Complex.exp (f i y)) x A := by
  apply GJetAt.of_jetNorm
  intro k hk
  obtain ⟨ρ, hρ, he⟩ := hf.sharp hk
  refine ⟨ρ, _, hρ, Growth.mul_left_const (Real.exp 1) hx, ?_⟩
  filter_upwards [hf.smooth k hk, he] with i hs hi
  rw [Pi.one_apply, abs_one] at hi
  rw [← Real.exp_add]
  exact (jetAt_cexp hs).weaken (Real.exp_le_exp.mpr (by gcongr))

lemma exp {f : RepresentativeSequence (E → ℝ)} (hf : HAt d σ r f x 1)
    (hx : (fun i => Real.exp (f i (x i))) ≼ A) :
    GJetAt d σ r (fun i y => Real.exp (f i y)) x A := by
  have h := hf.map_const Complex.ofRealCLM
  exact (h.cexp hx).map_const Complex.reCLM

lemma cis {f : RepresentativeSequence (E → ℝ)} (hf : HAt d σ r f x 1) :
    GJetAt d σ r (fun i y => Complex.exp ((f i y : ℂ) * Complex.I)) x 1 := by
  have hi := hf.map_const (ContinuousLinearMap.toSpanSingleton ℝ Complex.I)
  exact hi.cexp (by simpa [Complex.real_smul] using Growth.const (1 : ℝ))

lemma sin {f : RepresentativeSequence (E → ℝ)} (hf : HAt d σ r f x 1) :
    GJetAt d σ r (fun i y => Real.sin (f i y)) x 1 := by
  simpa using hf.cis.map_const Complex.imCLM

lemma sqrt {f : RepresentativeSequence (E → ℝ)} (hf : HAt d σ r f x A)
    (hp : Ev i, 0 < f i (x i)) (hx : A ≼ (fun i => f i (x i))) :
    GJetAt d σ r (fun i y => √(f i y)) x (fun i => √(f i (x i))) := by
  refine GJetAt.comp (g := fun _ => Real.sqrt) ?_ hf
  refine .of_jetNorm fun _ _ => ⟨_, _, to_mul (c := 2⁻¹) (by norm_num) hx,
    Growth.mul_left_const (h := (Growth.refl _)) 2, ?_⟩
  internal i
  rw [abs_of_pos (by positivity), ← div_eq_inv_mul]
  exact jetAt_sqrt_half hp

lemma smoothTransition {f : RepresentativeSequence (E → ℝ)} (hf : HAt d σ r f x 1)
    (hσ : 2 ≤ σ) :
    GJetAt d σ r (fun i y => Real.smoothTransition (f i y)) x 1 := by
  have h : GJetAt d 2 1 (fun _ => Real.smoothTransition) (fun i => f i (x i)) 1 := by
    apply GJetAt.of_jetNorm
    intro k _
    refine ⟨_, _, to_mul (c := 1 / 2048) (by norm_num) (Growth.refl _),
      Growth.const 36, holds_of_all fun i => ?_⟩
    rw [Pi.one_apply, mul_one, abs_of_pos (by norm_num)]
    exact jetAt_smoothTransition _
  exact (h.mono le_rfl hσ (Growth.refl _)).comp hf

/-! ## Differentiation -/

/-- A standard constant-factor loss of radius in the ordinary jet
estimate lets us use differentiation even at nonstandard orders.
Apply this after centering to include high-only bounds. -/
lemma fderiv {d' : Depth} {f : RepresentativeSequence (E → F)} (hf : HAt d σ r f x A)
    (hd : ∀ k ∈ d', (fun i => k i + 1) ∈ d) (hr : Ev i, r i ≠ 0) :
    GJetAt d' σ r (fun i => _root_.fderiv ℝ (f i)) x (A / r) := by
  apply GJetAt.of_jetNorm
  intro k hk
  obtain ⟨ρ, a, hρ, ha, he⟩ := hf.center.realize (hd k hk)
  let c := (1 / 2 : ℝ) ^ max 1 σ
  have hc : 0 < c := by unfold c; positivity
  have hs : r ≼ fun i => c * |ρ i| :=
    to_mul hc.ne' (hρ.trans (Growth.self_mag _))
  rw [div_eq_mul_inv]
  refine ⟨_, _, hs, ha.mul (inv_growth hs hr), ?_⟩
  filter_upwards [pos_mag hρ hr, he] with i hi he
  rw [abs_of_pos (mul_pos hc hi), Pi.mul_apply, Pi.inv_apply, ← div_eq_mul_inv]
  have hh := he.fderiv_shrink hi (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show _root_.fderiv ℝ (fun y => f i y - f i (x i)) = _root_.fderiv ℝ (f i) from
      funext fun _ => fderiv_sub_const _] at hh

lemma fderiv_all {f : RepresentativeSequence (E → F)} (h : HAt .all σ r f x A)
    (hr : Ev i, r i ≠ 0) :
    GJetAt .all σ r (fun i => _root_.fderiv ℝ (f i)) x (A / r) :=
  h.fderiv (fun _ _ => Depth.mem_all _) hr

lemma fderiv_std {f : RepresentativeSequence (E → F)} (h : HAt .std σ r f x A)
    (hr : Ev i, r i ≠ 0) :
    GJetAt .std σ r (fun i => _root_.fderiv ℝ (f i)) x (A / r) :=
  h.fderiv (fun _ => Depth.std_succ) hr

end HAt

/-! ## Differences -/

section
variable {f : RepresentativeSequence (E → F)} {y : RepresentativeSequence E}

/-- Gain in a high-only estimate on reducing the length scale. -/
lemma HAt.rescale (hf : HAt d σ r f x A) {a : RepresentativeSequence ℝ} (ha : a ≼ 1) :
    HAt d σ (a * r) f x (a * A) where
  smooth := hf.smooth
  high k hk := by
    obtain ⟨ρ, hρ, hb⟩ := hf.sharp hk
    obtain ⟨c, hc, he⟩ := ha.slack
    refine ⟨_, (hc.growth_div a).mul hρ, Growth.of_le ?_⟩
    internal i [hb, he]
    rw [Pi.one_apply, abs_one, mul_one, Real.norm_eq_abs] at he
    rw [Real.norm_of_nonneg jetSeminorm_nonneg, Pi.mul_apply, abs_mul, Pi.div_apply,
      abs_div, hc.abs, Pi.mul_apply, abs_mul]
    exact (jetSeminorm_shrink (div_nonneg (abs_nonneg _) (hc.nonneg i))
      ((div_le_one (hc.pos i)).mpr he)).trans <|
      mul_le_mul (div_le_self (abs_nonneg _) (hc.one_le i)) hb jetSeminorm_nonneg (abs_nonneg _)

lemma HAt.differentiableAt (hf : HAt d σ r f x A) (hd : 1 ∈ d) :
    Ev i, DifferentiableAt ℝ (f i) (x i) := by
  have h := hf.smooth 1 hd
  internal i
  exact h.differentiableAt (by simp)

lemma HAt.lipschitz_segment
    (hf : ∀ z : RepresentativeSequence E, (Ev i, z i ∈ segment ℝ (x i) (y i)) → HAt d σ r f z A)
    (hd : 1 ∈ d) (hr : Ev i, r i ≠ 0) :
    (fun i => f i (y i) - f i (x i)) ≼ A / r * mag (y - x) := by
  refine Growth.sub_of_fderiv_bound (holds_of_all fun _ => convex_segment ..)
    (holds_of_all fun _ => left_mem_segment ..) (holds_of_all fun _ => right_mem_segment ..) ?_ ?_
  · nonstandard
    exact fun z hz => (hf z hz).differentiableAt hd
  · intro z hz
    exact ((hf z hz).fderiv (d' := .upto 0)
      (fun _ hj => d.lower hd ((Depth.mem_upto.mp hj).mono fun _ h => Nat.succ_le_succ h)) hr).value

lemma Growth.segment {z : RepresentativeSequence E} (hx : x ≼ A) (hy : y ≼ A)
    (hz : Ev i, z i ∈ _root_.segment ℝ (x i) (y i)) : z ≼ A := by
  have hz' : z - y ≼ A := (hx.sub hy).mono (by
    internal i
    rw [Pi.sub_apply, Pi.sub_apply, ← dist_eq_norm_sub, ← dist_eq_norm_sub]
    exact segment_subset_closedBall_right _ _ hz)
  simpa only [sub_add_cancel] using hz'.add hy

end

section
variable {d' : Depth} {C : RepresentativeSequence ℝ}
  {f : RepresentativeSequence (F → G)} {g v : RepresentativeSequence (E → F)}

/-- If `g` is perturbed by `v`, controlled at size `B`, and both have
jet cost at most `A`, then postcomposing by `f` of cost `C` at scale
`A` along the segment results in a perturbation of size `C/A * B`.
The outer function needs one more derivative than the output depth. -/
lemma HAt.comp_diff (hg : HAt d σ r g x A)
    (hv : GJetAt d σ r v x B)
    (hBA : B ≼ A)
    (hA : Ev i, A i ≠ 0)
    (hd : ∀ k ∈ d, (fun i => k i + 1) ∈ d')
    (hf : ∀ t : RepresentativeSequence ℝ, (Ev i, t i ∈ uIcc (0 : ℝ) 1) →
      HAt d' σ A f (fun i => g i (x i) + t i • v i (x i)) C) :
    GJetAt d σ r (fun i y => f i (g i y + v i y) - f i (g i y)) x (C / A * B) := by
  let b i y := g i y + v i y
  have hb : HAt d σ r b x A := hg.add (hv.toHAt.weaken hBA)
  refine .of_jetNorm fun k hk => ?_

  -- First fix a working outer radius, uniform on the whole segment.
  let P i s z y := ContDiffAt ℝ (k i + 1 : ℕ) (f i) y ∧
    JetBoundAt (k i) σ s (_root_.fderiv ℝ (f i)) y (z * |(C / A) i|)
  obtain ⟨s, c, hs, hc, hseg⟩ := realize_radius A
    (fun i s z => ∀ t ∈ uIcc (0 : ℝ) 1, P i s z (g i (x i) + t • v i (x i))) (by
      intro ε hε
      nonstandard
      exact fun t ht => ((hf t ht).smooth _ (hd _ hk)).and (((hf t ht).fderiv hd hA).jetAt hk hε))

  -- Now use the inner estimates for both endpoints with cost `s`.
  let Q i ρ z := JetBoundAt (k i) σ ρ (fun y => f i (b i y) - f i (g i y)) (x i)
    (c i * |(C / A) i| * (z * |B i|))
  have h (ε) (hε : 0 < ε) : Ev i, Q i (|r i| / scalePower ε i) (scalePower ε i) := by
    filter_upwards [hg.smooth k hk, hb.smooth k hk, hseg, (hg.weaken hs).hle hk hε,
      (hb.weaken hs).hle hk hε, hv.jetAt hk hε] with i sg sb seg jg jb jv
    have p : ∀ y ∈ segment ℝ (g i (x i)) (b i (x i)), P i |s i| (c i) y := by
      rw [segment_eq_image_lineMap]
      rw [uIcc_of_le zero_le_one] at seg
      rintro _ ⟨t, ht, rfl⟩
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
      simpa only [b, add_sub_cancel_left] using seg t ht
    exact jetAt_comp_sub_of_deriv sg sb jg jb (fun y hy => (p y hy).1) (fun y hy => (p y hy).2)
      (by simpa [b] using jv.le)
  obtain ⟨ρ, e, hρ, he, hj⟩ := realize_radius r Q h
  exact ⟨ρ, _, hρ, (hc.mul_abs_growth (C / A)).mul (he.mul_abs_growth B), hj⟩

end

/-! ## Integration -/

namespace GJetAt

variable {g : RepresentativeSequence (ℝ → E → F)} {a b : RepresentativeSequence ℝ}

/-- Interval integration; assumes joint regularity as for ordinary jets.
See also `intervalIntegral_joint` if there are joint estimates. -/
lemma intervalIntegral
    (hs : ∀ k ∈ d, Ev i, ∃ V ∈ 𝓝 (x i), SpatialContDiffOn (k i : ℕ) (g i) (uIcc (a i) (b i) ×ˢ V))
    (hg : ∀ t : RepresentativeSequence ℝ, (Ev i, t i ∈ uIcc (a i) (b i)) →
      GJetAt d σ r (fun i => g i (t i)) x A) :
    GJetAt d σ r (fun i y => ∫ t in a i..b i, g i t y) x ((b - a) * A) := by
  apply of_jetAt
  intro k hk ε hε
  have H : Ev i, ∀ t ∈ uIcc (a i) (b i),
      JetBoundAt (k i) σ (|r i| / scalePower ε i) (g i t) (x i) (scalePower ε i * |A i|) := by
    nonstandard
    exact fun t ht => (hg t ht).jetAt hk hε
  filter_upwards [H, hs k hk] with i H hs
  obtain ⟨_, hx, hh⟩ := hs
  rw [Pi.mul_apply, abs_mul, mul_left_comm]
  exact SpatialContDiffOn.jetAt_interval_const hh hx H

lemma intervalIntegral_joint
    (hg : ∀ t : RepresentativeSequence ℝ, (Ev i, t i ∈ uIcc (a i) (b i)) →
      GJetAt d σ r (fun i => Function.uncurry (g i)) (fun i => (t i, x i)) A) :
    GJetAt d σ r (fun i y => ∫ t in a i..b i, g i t y) x ((b - a) * A) :=
  intervalIntegral (by
    intro k hk
    have hs : Ev i, ∀ t ∈ uIcc (a i) (b i),
        ContDiffAt ℝ (k i : ℕ) (Function.uncurry (g i)) (t, x i) := by
      nonstandard
      exact fun t ht => (hg t ht).smooth k hk
    exact hs.mono fun _ => compact_joint_cx isCompact_uIcc)
    fun t ht => (hg t ht).comp ((HAt.const t).prodMk HAt.id)

end GJetAt
end Symbol

end

end OAI.Analysis.AsymptoticField
