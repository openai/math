module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Topology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Basic operations on weights

We prove permanence properties of weights, including pointwise
operations and passage to limits with uniform bounds. Most of these
are statements on `ScaledWeight`, applicable also to the abbreviation
`Weight`. See also `Weight.iff` (or `weight_iff`) which eliminates
scale from its definition.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound Filter Topology
open scoped ENNReal

universe a

namespace BSD.P3.Vol

variable {ι : Type a} {C : ι → Type*} [∀ i, Category (C i)]
    [∀ i, Preadditive (C i)] [∀ i, CostCat (C i)]
    {X Y Z : ∀ i, C i}
    {u v T w w' : ι → ℝ} {F G : ∀ i, X i ⟶ Y i}

alias Weight.iff := weight_iff

namespace ScaledWeight

/-- Produce cost bounds for a size-dependent test whose index set
and parameter may differ from the original ones. -/
theorem test (hf : ScaledWeight u T w F)
    {κ : Type*} {v : κ → ℝ} (r : κ → ι)
    (hu : Poly v (fun i => u (r i)))
    (h : κ → ℝ) (hh : Poly v h) :
    ∃ p : κ → ℝ, Poly v p ∧ (∀ i, 0 ≤ p i) ∧ ∀ i,
      ocost (F (r i)) (w (r i) + scale (T (r i)) * p i) ≤
        ENNReal.ofReal (Real.exp (-(scale (T (r i)) * h i))) := by
  obtain ⟨P, hP⟩ := hf
  refine ⟨fun i => P (|u (r i)| + max 1 (h i)), by growth_bound, fun i => by positivity,
    fun i => (hP _ _ (le_max_left ..)).trans ?_⟩
  gcongr
  exact le_max_right ..

/-- Test at polynomially bounded costs after arbitrary reindexing.
This can be useful for combining estimates involving a number of
additional sizes selected depending on the cost: throughout the proof
of the test bound these are just functions on the new index set.
See examples below e.g. `ScaledWeight.add`. -/
theorem of_test
    (H : ∀ (κ : Type a) (v : κ → ℝ) (r : κ → ι), Poly v (fun i => u (r i)) →
      ∀ h : κ → ℝ, Poly v h → (∀ i, 1 ≤ h i) →
      ∃ p : κ → ℝ, Poly v p ∧ ∀ i,
        ocost (F (r i)) (w (r i) + scale (T (r i)) * p i) ≤
          ENNReal.ofReal (Real.exp (-(scale (T (r i)) * h i)))) :
    ScaledWeight u T w F := by
  obtain ⟨p, ⟨P, hP⟩, hp⟩ := H (ι × Set.Ici (1 : ℝ))
    (fun i => |u i.1| + |(i.2 : ℝ)|) Prod.fst (by growth_bound)
    (fun i => i.2) (by growth_bound) (fun i => i.2.property)
  refine ⟨P, fun i h hh => (ocost_mono _ ?_).trans (hp (i, ⟨h, hh⟩))⟩
  have hh' : 0 ≤ h := zero_le_one.trans hh
  gcongr
  have := (le_abs_self _).trans (hP (i, ⟨h, hh⟩))
  simpa [abs_of_nonneg, hh', add_nonneg] using this

theorem reindex (hf : ScaledWeight u T w F) {κ : Type*} (r : κ → ι) :
    ScaledWeight (fun i => u (r i)) (fun i => T (r i)) (fun i => w (r i))
      (fun i => F (r i)) := by
  obtain ⟨P, hP⟩ := hf
  exact ⟨P, fun i => hP (r i)⟩

theorem mono (hf : ScaledWeight u T w F) (hu : Poly v u) :
    ScaledWeight v T w F := by
  apply of_test; intro κ z r hr h hh _
  obtain ⟨p, hp, -, hF⟩ := hf.test r (hr.trans (hu.comp r)) h hh
  exact ⟨p, hp, hF⟩

theorem congr (hf : ScaledWeight u T w F) (h : ∀ i, F i = G i) :
    ScaledWeight u T w G := funext h ▸ hf

/-- Compare costs without necessarily comparing morphisms. -/
theorem of_ocost_le (hf : ScaledWeight u T w F)
    {D : ι → Type*} [∀ i, Category (D i)] [∀ i, Preadditive (D i)] [∀ i, CostCat (D i)]
    {U V : ∀ i, D i} {G : ∀ i, U i ⟶ V i}
    (h : ∀ i t, ocost (G i) t ≤ ocost (F i) t) :
    ScaledWeight u T w G := by
  obtain ⟨P, hP⟩ := hf
  exact ⟨P, fun i t ht => (h i _).trans (hP i t ht)⟩

/-- Relax the weight bound. -/
theorem of_le (hf : ScaledWeight u T w F) (h : ∀ i, w i ≤ w' i) :
    ScaledWeight u T w' F := by
  obtain ⟨P, hP⟩ := hf
  exact ⟨P, fun i t ht => (ocost_mono _ (add_le_add (h i) le_rfl)).trans (hP i t ht)⟩

theorem of_le_scaled (hf : ScaledWeight u T w F)
    {p : ι → ℝ} (hp : Poly u p) (h : ∀ i, w i ≤ w' i + scale (T i) * p i) :
    ScaledWeight u T w' F := by
  apply of_test; intro κ z r hr t ht _
  obtain ⟨q, hq, -, hF⟩ := hf.test r hr t ht
  refine ⟨_, (hr.trans (hp.comp r)).add hq, fun i => (ocost_mono _ ?_).trans (hF i)⟩
  rw [mul_add, ← add_assoc]
  exact add_le_add (h _) le_rfl

/-- Any polynomial slack in comparing weight bounds is harmless. -/
theorem of_le_add (hf : ScaledWeight u T w F)
    {p : ι → ℝ} (hp : Poly u p) (h : ∀ i, w i ≤ w' i + p i) :
    ScaledWeight u T w' F := by
  refine hf.of_le_scaled hp.abs (fun i => (h i).trans ?_)
  exact add_le_add le_rfl ((le_abs_self (p i)).trans (le_mul_of_one_le_left
    (abs_nonneg _) (one_le_scale _)))

/-- Cost nonpositive at stated weight (e.g. maps with ordinary norm control). -/
theorem of_ocost_zero (h : ∀ i, ocost (F i) (w i) = 0) :
    ScaledWeight u T w F :=
  ⟨0, fun i t _ => by simp [h]⟩

theorem zero : ScaledWeight u T w (fun i => (0 : X i ⟶ Y i)) :=
  of_ocost_zero (fun _ => ocost_zero _)

theorem neg (hf : ScaledWeight u T w F) :
    ScaledWeight u T w (fun i => -F i) :=
  hf.of_ocost_le (fun _ _ => (ocost_neg ..).le)

theorem id : ScaledWeight u T (fun _ => 0) (fun i => 𝟙 (X i)) :=
  of_ocost_zero (fun _ => ocost_id _ le_rfl)

/-- Budget for two cost steps. -/
theorem add_allowance {s h : ℝ} (hs : 1 ≤ s) :
    ENNReal.ofReal (Real.exp (-(s * (h+1)))) +
      ENNReal.ofReal (Real.exp (-(s * (h+1)))) ≤
        ENNReal.ofReal (Real.exp (-(s * h))) := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc
    _ = Real.exp (-(s * (h+1))) * 2 := (mul_two _).symm
    _ ≤ Real.exp (-(s * (h+1))) * Real.exp s := by
      gcongr
      linarith [Real.add_one_le_exp s]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem comp {G : ∀ i, Y i ⟶ Z i} (hf : ScaledWeight u T w F)
    (hg : ScaledWeight u T w' G) :
    ScaledWeight u T (fun i => w i + w' i) (fun i => F i ≫ G i) := by
  apply of_test; intro κ z r hr h hh _
  obtain ⟨p, hp, -, hF⟩ := hf.test r hr (fun i => h i + 1) (by growth_bound)
  obtain ⟨q, hq, -, hG⟩ := hg.test r hr (fun i => h i + 1) (by growth_bound)
  refine ⟨_, hp.add hq, fun i => ?_⟩
  rw [mul_add, add_add_add_comm]
  exact (ocost_comp ..).trans ((add_le_add (hF i) (hG i)).trans
    (add_allowance (one_le_scale _)))

theorem add (hf : ScaledWeight u T w F) (hg : ScaledWeight u T w G) :
    ScaledWeight u T w (fun i => F i + G i) := by
  apply of_test; intro κ z r hr h hh _
  obtain ⟨p, hp, -, hF⟩ := hf.test r hr (fun i => h i + 1) (by growth_bound)
  obtain ⟨q, hq, -, hG⟩ := hg.test r hr (fun i => h i + 1) (by growth_bound)
  refine ⟨fun i => max (p i) (q i) + 1, by growth_bound, fun i => ?_⟩
  refine (ocost_add _ _ ?_).trans ((add_le_add (hF i) (hG i)).trans
    (add_allowance (one_le_scale _)))
  rw [mul_add, mul_one, ← add_assoc, Real.exp_add _ (scale _)]
  refine le_trans (b := _ * 2) ?_ (mul_le_mul_of_nonneg_left
    (show 2 ≤ Real.exp (scale (T (r i))) by
      linarith [one_le_scale (T (r i)), Real.add_one_le_exp (scale (T (r i)))])
    (by positivity))
  rw [mul_two]
  gcongr
  · exact le_max_left ..
  · exact le_max_right ..

theorem add_max (hf : ScaledWeight u T w F) (hg : ScaledWeight u T w' G) :
    ScaledWeight u T (fun i => max (w i) (w' i)) (fun i => F i + G i) :=
  (hf.of_le (fun _ => le_max_left ..)).add (hg.of_le (fun _ => le_max_right ..))

theorem sub (hf : ScaledWeight u T w F) (hg : ScaledWeight u T w G) :
    ScaledWeight u T w (fun i => F i - G i) := by
  simp only [sub_eq_add_neg]; exact hf.add hg.neg

section Linear

variable {𝕜 : Type*} [RCLike 𝕜] [∀ i, Linear 𝕜 (C i)] [∀ i, CostLinear 𝕜 (C i)]
variable {a : ι → 𝕜}

theorem smul (hf : ScaledWeight u T w F) {b : ι → ℝ}
    (ha : ∀ i, ‖a i‖ ≤ Real.exp (b i)) :
    ScaledWeight u T (fun i => b i + w i) (fun i => a i • F i) := by
  obtain ⟨P, hP⟩ := hf
  refine ⟨P, fun i t ht => (ocost_smul _ _ ?_).trans (hP i t ht)⟩
  rw [add_assoc, Real.exp_add (b i)]
  exact mul_le_mul_of_nonneg_right (ha i) (Real.exp_pos _).le

theorem smul_moderate (hf : ScaledWeight u T w F)
    (ha : Moderate u (fun i => ‖a i‖)) :
    ScaledWeight u T w (fun i => a i • F i) := by
  refine (hf.smul ?_).of_le_add ha.ell (fun i => (add_comm _ _).le)
  intro i
  rw [exp_ell, abs_norm]
  exact le_add_of_nonneg_left zero_le_one

end Linear

theorem of_surjective {κ : Type*} {r : κ → ι} (hr : Function.Surjective r)
    (hf : ScaledWeight (fun i => u (r i)) (fun i => T (r i)) (fun i => w (r i))
      (fun i => F (r i))) :
    ScaledWeight u T w F := by
  obtain ⟨P, hP⟩ := hf
  refine ⟨P, fun i => ?_⟩
  obtain ⟨j, rfl⟩ := hr i
  exact hP j

theorem cases (p : ι → Prop)
    (ht : ScaledWeight (fun i : Subtype p => u i) (fun i => T i) (fun i => w i) (fun i => F i))
    (hf : ScaledWeight (fun i : {i // ¬ p i} => u i) (fun i => T i) (fun i => w i) (fun i => F i)) :
    ScaledWeight u T w F := by
  obtain ⟨P, hp⟩ := ht
  obtain ⟨Q, hq⟩ := hf
  refine ⟨P + Q, fun i t h => ?_⟩
  by_cases hi : p i
  · refine (ocost_mono _ ?_).trans (hp ⟨i, hi⟩ t h)
    rw [Growth.add_apply]
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · refine (ocost_mono _ ?_).trans (hq ⟨i, hi⟩ t h)
    rw [Growth.add_apply]
    gcongr
    exact le_add_of_nonneg_left (by positivity)

theorem ite (p : ι → Prop) [DecidablePred p]
    (hf : ScaledWeight u T w F) (hg : ScaledWeight u T w G) :
    ScaledWeight u T w (fun i => if p i then F i else G i) := by
  refine cases p ?_ ?_
  · exact (hf.reindex Subtype.val).congr (fun i => (_root_.ite_eq_left i.property).symm)
  · exact (hg.reindex Subtype.val).congr (fun i => (_root_.ite_eq_right i.property).symm)

/-- Stability under limits with uniform estimates. -/
theorem limit {J : ι → Type*} {l : ∀ i, Filter (J i)} [∀ i, (l i).NeBot]
    {G : ∀ i, J i → (X i ⟶ Y i)}
    (hg : ScaledWeight (fun x : Sigma J => u x.1) (fun x => T x.1)
      (fun x => w x.1) (fun x => G x.1 x.2))
    (hf : ∀ i, Tendsto (G i) (l i) (𝓝 (F i))) :
    ScaledWeight u T w F := by
  obtain ⟨P, hp⟩ := hg
  refine ⟨P + 1, fun i t h => ?_⟩
  refine ocost_le_of_tendsto (s := w i + scale (T i) * P (|u i| + t))
    (hf i) ?_ (Eventually.of_forall (fun j => hp ⟨i,j⟩ t h))
  rw [Growth.add_apply, Growth.one_apply]
  gcongr
  exact lt_add_one _

/-- It suffices to test bounds on countable sequences of indices. -/
theorem of_seq (hf : ∀ r : ℕ → ι, ScaledWeight (fun n => u (r n)) (fun n => T (r n))
    (fun n => w (r n)) (fun n => F (r n))) : ScaledWeight u T w F := by
  by_contra! h
  unfold ScaledWeight at h
  push Not at h
  choose i t ht h using fun n : ℕ => h ((2 + Growth.id) ^ n)
  obtain ⟨P, hP⟩ := hf i
  obtain ⟨n, hn⟩ := P.power
  refine (h n).not_ge ((ocost_mono _ ?_).trans (hP n _ (ht n)))
  gcongr
  have : 0 ≤ |u (i n)| + t n := add_nonneg (by positivity) (zero_le_one.trans (ht n))
  simpa [this] using hn _ this

/-- Change scale. Sufficient that the two scales are polynomially
comparable at the new parameter. -/
theorem rescale {T' : ι → ℝ} (hf : ScaledWeight u T w F)
    (h : Poly v u)
    (hfwd : Poly v (fun i => scale (T' i) / scale (T i)))
    (hbwd : Poly v (fun i => scale (T i) / scale (T' i))) :
    ScaledWeight v T' w F := by
  apply of_test; intro κ z r hr t ht _
  obtain ⟨p, hp, -, hF⟩ := hf.test r (by growth_bound : Poly z _)
    (fun i => scale (T' (r i)) / scale (T (r i)) * t i) (by growth_bound)
  refine ⟨fun i => scale (T (r i)) / scale (T' (r i)) * p i, by growth_bound, fun i => ?_⟩
  simpa only [← mul_assoc, mul_div_cancel₀ _ (scale_pos _).ne'] using hF i

theorem weight (hf : ScaledWeight u T w F) (h : Poly v u) (hT : Poly v T) :
    Weight v w F := by
  refine hf.rescale h ?_ ?_
  · simp only [scale_zero]
    apply (Poly.const v 1).of_le'
    intro i
    rw [abs_of_pos (by positivity)]
    exact (div_le_self zero_le_one (one_le_scale _))
  · simp only [scale_zero, div_one]
    exact (Poly.const v 1).max hT

theorem mul {F G : ∀ i, End (X i)}
    (hf : ScaledWeight u T w (fun i => (F i : X i ⟶ X i)))
    (hg : ScaledWeight u T w' (fun i => (G i : X i ⟶ X i))) :
    ScaledWeight u T (fun i => w i + w' i) (fun i => ((F i * G i : End (X i)) : X i ⟶ X i)) :=
  (hg.comp hf).of_le (fun _ => (add_comm _ _).le)

end ScaledWeight

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
