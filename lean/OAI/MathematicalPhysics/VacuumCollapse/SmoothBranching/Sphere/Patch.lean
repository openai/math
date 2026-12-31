module

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT

/-!
# One-dimensional gluing and implicit zero selection

Some auxiliaries for parameter-dependent constructions in spherical CSS steering.
* `Sphere.nearZero`: canonical implicit function; one solver along the entire family.
* `Sphere.glue_real`: the real line admits a two-color cover subordinated to any open cover,
  hence local choices admitting binary interpolation have a global choice.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false
noncomputable section

open Topology Filter Set
open scoped ContDiff

section nearZero
open Extensions

variable {E F G : Type*}

/-- The root closest to zero if defined uniquely. -/
def nearZero [NormedAddCommGroup F] [Zero G] (R : E × F → G) (x : E) : F :=
  Classical.epsilon (fun v => R (x, v) = 0 ∧ ∀ w, R (x, w) = 0 → ‖w‖ ≤ ‖v‖ → w = v)

lemma nearZero_eq [NormedAddCommGroup F] [Zero G] {R : E × F → G} {x : E} {v : F}
    (hv : R (x, v) = 0)
    (hu : ∀ w, R (x, w) = 0 → ‖w‖ ≤ ‖v‖ → w = v) : nearZero R x = v := by
  obtain ⟨he, he'⟩ : R (x, nearZero R x) = 0 ∧
      ∀ w, R (x, w) = 0 → ‖w‖ ≤ ‖nearZero R x‖ → w = nearZero R x :=
    Classical.epsilon_spec
      (p := fun v => R (x, v) = 0 ∧ ∀ w, R (x, w) = 0 → ‖w‖ ≤ ‖v‖ → w = v) ⟨v, hv, hu⟩
  exact (le_total _ _).elim (hu _ he) (fun h => (he' _ hv h).symm)

lemma nearZero_zero [NormedAddCommGroup F] [Zero G] {R : E × F → G} {x : E}
    (h : R (x, 0) = 0) : nearZero R x = 0 :=
  nearZero_eq h fun _ _ h => by simpa using h

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {ι : Type*} {l : Filter ι} {R : ι → E × F → G} {R₀ : E × F → G} {x : E} {n : ℕ∞ω}

lemma nearZero_tends (h : TendsCAt n l R R₀ (x, 0)) (hn : 1 ≤ n)
    (he : R₀ (x, 0) = 0)
    (hd : (fderiv ℝ (fun v => R₀ (x, v)) 0).IsInvertible) :
    TendsCAt n l (fun i => nearZero (R i)) (nearZero R₀) x ∧
      (∀ᶠ z in l ×ˢ 𝓝 x, R z.1 (z.2, nearZero (R z.1) z.2) = 0) ∧
      (∀ᶠ u in 𝓝 x, R₀ (u, nearZero R₀ u) = 0) ∧
      (∀ᶠ z in l ×ˢ 𝓝 (x, (0 : F)), R z.1 z.2 = 0 → z.2.2 = nearZero (R z.1) z.2.1) ∧
      (∀ᶠ p in 𝓝 (x, (0 : F)), R₀ p = 0 → p.2 = nearZero R₀ p.1) := by
  obtain ⟨g, g₀, hg, he, hs, hs₀, hu, hu₀⟩ := h.exists_implicit hn he hd
  have eq : ∀ᶠ z in l ×ˢ 𝓝 x, g z.1 z.2 = nearZero (R z.1) z.2 := by
    obtain ⟨s, hs', t, ht, hst⟩ := mem_prod_iff.mp hu
    rw [nhds_prod_eq] at ht
    obtain ⟨u, hu', v, hv, huv⟩ := mem_prod_iff.mp ht
    obtain ⟨r, hr, hv⟩ := Metric.mem_nhds_iff.mp hv
    have hgr := hg.tendsto
    rw [he] at hgr
    filter_upwards [hs, prod_mem_prod hs' hu',
      hgr (Metric.ball_mem_nhds _ hr)] with z hs hz hr
    refine (nearZero_eq hs fun w hw hn =>
      hst (a := (z.1, z.2, w)) ⟨hz.1, huv ⟨hz.2, hv ?_⟩⟩ hw).symm
    rw [Metric.mem_ball, dist_zero_right]
    exact hn.trans_lt (by rw [← dist_zero_right]; exact hr)
  have eq₀ : g₀ =ᶠ[𝓝 x] nearZero R₀ := by
    rw [nhds_prod_eq] at hu₀
    obtain ⟨u, hu', v, hv, huv⟩ := mem_prod_iff.mp hu₀
    obtain ⟨r, hr, hv⟩ := Metric.mem_nhds_iff.mp hv
    have hgr := hg.contDiffAt.continuousAt.tendsto
    rw [he] at hgr
    filter_upwards [hs₀, hu', hgr (Metric.ball_mem_nhds _ hr)] with z hs hz hr
    refine (nearZero_eq hs fun w hw hn => huv (a := (z, w)) ⟨hz, hv ?_⟩ hw).symm
    rw [Metric.mem_ball, dist_zero_right]
    exact hn.trans_lt (by rw [← dist_zero_right]; exact hr)
  refine ⟨hg.congr eq eq₀, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hs, eq] with z hs eq
    rwa [← eq]
  · filter_upwards [hs₀, eq₀] with z hs eq
    rwa [← eq]
  · filter_upwards [hu,
      (tendsto_fst.prodMk (continuousAt_fst.tendsto.comp tendsto_snd)).eventually eq] with z h eq
    exact fun he => (h he).trans eq
  · filter_upwards [hu₀, continuousAt_fst.eventually eq₀] with z h eq
    exact fun he => (h he).trans eq

lemma nearZero_contDiff (h : ContDiffAt ℝ n R₀ (x, 0)) (hn : 1 ≤ n)
    (he : R₀ (x, 0) = 0)
    (hd : (fderiv ℝ (fun v => R₀ (x, v)) 0).IsInvertible) :
    ContDiffAt ℝ n (nearZero R₀) x ∧
      (∀ᶠ u in 𝓝 x, R₀ (u, nearZero R₀ u) = 0) ∧
      (∀ᶠ p in 𝓝 (x, (0 : F)), R₀ p = 0 → p.2 = nearZero R₀ p.1) := by
  obtain ⟨ht, -, he, -, hu⟩ := nearZero_tends (l := pure ()) h.tendsCAt hn he hd
  exact ⟨ht.contDiffAt, he, hu⟩

end nearZero

/-! ## Binary patching -/

private lemma oneColor {α : Type*} {A : ℝ → α → Prop}
    (ha : ∀ x, ∃ a, ∀ᶠ y in 𝓝 x, A y a)
    {S : ℝ → Prop} (hd : ∀ x y, x < y → ∃ z, S z ∧ x < z ∧ z < y) :
    ∃ f : ℝ → α, (∀ x, A x (f x)) ∧
      ∀ x, ¬S x → ∀ᶠ y in 𝓝 x, f y = f x := by
  classical
  have hall (x) : ∃ a l u, S l ∧ S u ∧ x ∈ Ioo l u ∧ ∀ y ∈ Ioo l u, A y a := by
    obtain ⟨a, ha⟩ := ha x
    obtain ⟨l, u, ⟨hl, hu⟩, h⟩ := mem_nhds_iff_exists_Ioo_subset.mp ha
    obtain ⟨l', hl, hl', hl''⟩ := hd _ _ hl
    obtain ⟨u', hu, hu', hu''⟩ := hd _ _ hu
    exact ⟨a, l', u', hl, hu, ⟨hl'', hu'⟩, fun _ hy =>
      h ⟨hl'.trans hy.1, hy.2.trans hu''⟩⟩
  choose a l u hl hu hx hA using hall
  obtain ⟨c, hc⟩ := isLindelof_univ.indexed_countable_subcover
    (fun x => Ioo (l x) (u x)) (fun _ => isOpen_Ioo)
    (fun x _ => mem_iUnion.mpr ⟨x, hx x⟩)
  have ex (x) := mem_iUnion.mp (hc (mem_univ x))
  let i x := Nat.find (ex x)
  refine ⟨fun x => a (c (i x)), fun x => hA _ _ (Nat.find_spec (ex x)), ?_⟩
  intro x hS
  have hmem : Ioo (l (c (i x))) (u (c (i x))) ∈ 𝓝 x :=
    isOpen_Ioo.mem_nhds (Nat.find_spec (ex x))
  have hmiss : ∀ᶠ y in 𝓝 x, ∀ j ∈ Iio (i x), y ∉ Ioo (l (c j)) (u (c j)) := by
    refine (eventually_all_finite (finite_Iio _)).2 fun j hj => ?_
    have hn := Nat.find_min (ex x) hj
    have hx : x ∈ (Icc (l (c j)) (u (c j)))ᶜ := by
      rintro ⟨hl', hu'⟩
      apply hn
      exact ⟨hl'.lt_of_ne fun h => hS (h ▸ hl _), hu'.lt_of_ne fun h => hS (h ▸ hu _)⟩
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
    exact fun h => hy ⟨h.1.le, h.2.le⟩
  filter_upwards [hmem, hmiss] with y hmem hmiss
  rw [show i y = i x from (Nat.find_eq_iff _).2 ⟨hmem, hmiss⟩]

private lemma smoothSeparator (U V : Set ℝ) (hu : IsOpen U) (hv : IsOpen V)
    (h : ∀ x, x ∈ U ∨ x ∈ V) :
    ∃ χ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, x ∉ U → ∀ᶠ y in 𝓝 x, χ y = 1) ∧
      (∀ x, x ∉ V → ∀ᶠ y in 𝓝 x, χ y = 0) := by
  obtain ⟨f, rfl, hf, hf'⟩ := hu.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨g, rfl, hg, hg'⟩ := hv.exists_contDiff_support_eq (n := ⊤)
  have hp (x) : f x + g x ≠ 0 := by
    have h₁ := (hf' (mem_range_self x)).1
    have h₂ := (hg' (mem_range_self x)).1
    rcases h x with hf | hg
    · exact (add_pos_of_pos_of_nonneg (h₁.lt_of_ne (Function.mem_support.mp hf).symm) h₂).ne'
    · exact (add_pos_of_nonneg_of_pos h₁ (h₂.lt_of_ne (Function.mem_support.mp hg).symm)).ne'
  let p x := 3 * (g x / (f x + g x)) - 1
  have hcd : ContDiff ℝ ∞ p :=
    (contDiff_const.mul (hg.div (hf.add hg) hp)).sub contDiff_const
  refine ⟨_, Real.smoothTransition.contDiff.comp hcd,
    fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_, ?_⟩
  · intro x hx
    have hf : f x = 0 := Function.notMem_support.mp hx
    have hg : g x ≠ 0 := by simpa [hf] using hp x
    have ht : p x ∈ Ioi 1 := by norm_num [p, hf, hg]
    filter_upwards [hcd.continuous.continuousAt (isOpen_Ioi.mem_nhds ht)] with y hy
    exact Real.smoothTransition.one_of_one_le (mem_Ioi.mp hy).le
  · intro x hx
    have ht : p x ∈ Iio 0 := by norm_num [p, Function.notMem_support.mp hx]
    filter_upwards [hcd.continuous.continuousAt (isOpen_Iio.mem_nhds ht)] with y hy
    exact Real.smoothTransition.zero_of_nonpos (mem_Iio.mp hy).le

/-- `A x a` says datum `a` is usable near `x`, likewise `B`. The two families individually
cover the line, and on any overlap we can blend data with a smooth cutoff parameter. At one
endpoint of the blend, the value doesn't use the first datum; at the other, it doesn't use
the second. Then a global selection is possible. We do not prescribe data types: e.g., a
"datum" may be a whole family of tangent solutions local in the primary parameter. -/
lemma glue_real {α β γ : Type*} {A : ℝ → α → Prop} {B : ℝ → β → Prop}
    (ha : ∀ x, ∃ a, ∀ᶠ y in 𝓝 x, A y a)
    (hb : ∀ x, ∃ b, ∀ᶠ y in 𝓝 x, B y b)
    (mix : α → β → ℝ → ℝ → γ)
    (h0 : ∀ a b b' x, mix a b x 0 = mix a b' x 0)
    (h1 : ∀ a a' b x, mix a b x 1 = mix a' b x 1) :
    ∃ f : ℝ → γ, ∀ x, ∃ a b χ, A x a ∧ B x b ∧ ContDiff ℝ ∞ χ ∧
      (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧ f =ᶠ[𝓝 x] fun y => mix a b y (χ y) := by
  obtain ⟨a, ha, hla⟩ := oneColor ha (S := Irrational) (fun _ _ => exists_irrational_btwn)
  have hd (x y : ℝ) (h : x < y) : ∃ z, ¬ Irrational z ∧ x < z ∧ z < y := by
    obtain ⟨q, h⟩ := exists_rat_btwn h
    exact ⟨q, fun h => h ⟨q, rfl⟩, h⟩
  obtain ⟨b, hb, hlb⟩ := oneColor hb hd
  let U := {x | ∀ᶠ y in 𝓝 x, a y = a x}
  let V := {x | ∀ᶠ y in 𝓝 x, b y = b x}
  have hu : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    change ∀ᶠ y in 𝓝 x, a y = a x at hx
    filter_upwards [hx, hx.eventually_nhds] with y he hy
    rw [← he] at hy
    exact hy
  have hv : IsOpen V := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    change ∀ᶠ y in 𝓝 x, b y = b x at hx
    filter_upwards [hx, hx.eventually_nhds] with y he hy
    rw [← he] at hy
    exact hy
  have h (x) : x ∈ U ∨ x ∈ V := by
    by_cases hx : ¬ Irrational x
    · exact .inl (hla x hx)
    · exact .inr (hlb x hx)
  obtain ⟨χ, hc, hc', goneA, goneB⟩ := smoothSeparator U V hu hv h
  refine ⟨fun x => mix (a x) (b x) x (χ x), fun x =>
    ⟨_, _, χ, ha x, hb x, hc, hc', ?_⟩⟩
  refine EventuallyEq.trans (g := fun y => mix (a x) (b y) y (χ y)) ?_ ?_
  · by_cases hx : x ∈ U
    · filter_upwards [show ∀ᶠ y in 𝓝 x, a y = a x from hx] with y he
      rw [he]
    · filter_upwards [goneA x hx] with y he
      rw [he]
      exact h1 ..
  · by_cases hx : x ∈ V
    · filter_upwards [show ∀ᶠ y in 𝓝 x, b y = b x from hx] with y he
      rw [he]
    · filter_upwards [goneB x hx] with y he
      rw [he]
      exact h0 ..

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
