module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Interval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Nuclear
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Topology.Instances.EReal.Lemmas
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Semict


@[expose] public section
noncomputable section
universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det

open _root_.CategoryTheory CategoryTheory Filter BSD.P3.Vol BSD.Bound
open scoped ENNReal Topology

variable {P : Probe.{u}} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]
variable {X Y Z W : Ban 𝕜 P}

/-! ## Filling and interval costs -/

section
omit [P.Saturated]

theorem fill_mono (f : X ⟶ Y) (g : Y ⟶ Z) {a a' : ℝ} (ha : a ≤ a') :
    fill f g a' ≤ fill f g a := by
  exact Impl.fill_mono f g ha

theorem fill_of_mono (f : X ⟶ Y) (g : Y ⟶ Z) [Mono g.hom] (a : ℝ) :
    fill f g a = 0 := by
  exact Impl.fill_of_mono f g a

lemma liftCost_mono (f : X ⟶ Y) {a a' : ℝ} (ha : a ≤ a') :
    liftCost f a' ≤ liftCost f a := fill_mono _ _ ha

theorem alpha_mono (f : X ⟶ Y) (g : Y ⟶ Z) {a a' : ℝ} (ha : a ≤ a') (b : ℝ) :
    alpha f g a' b ≤ alpha f g a b := by
  exact Impl.alpha_mono f g ha b

end

theorem alpha_change (f f' : X ⟶ Y) (g g' : Y ⟶ Z) (a b : ℝ) :
    alpha f g (a+2) b ≤ alpha f' g' a b + ocost (f-f') (-b) + ocost (g-g') (-b) := by
  exact Impl.alpha_change f f' g g' a b

section
variable {X' Y' Z' : Ban 𝕜 P}

/-- Retract estimate (in particular applies to isomorphisms). -/
theorem alpha_retract
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'}
    {i : Y ⟶ Y'} {j : Z ⟶ Z'} {p : X' ⟶ X} {q : Y' ⟶ Y} {d : ℝ}
    (hgi : g ≫ j = i ≫ g') (hfp : f' ≫ q = p ≫ f) (hiq : i ≫ q = 𝟙 _)
    (hi : ocost i 0 = 0) (hj : ocost j 0 = 0)
    (hp : ocost p d = 0) (hq : ocost q d = 0) (a b : ℝ) :
    alpha f g (a+d) b ≤ alpha f' g' a b := by
  exact Impl.alpha_retract hgi hfp hiq hi hj hp hq a b

theorem fill_retract
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'}
    {i : Y ⟶ Y'} {j : Z ⟶ Z'} {p : X' ⟶ X} {q : Y' ⟶ Y} {d : ℝ}
    (hgi : g ≫ j = i ≫ g') (hfp : f' ≫ q = p ≫ f) (hiq : i ≫ q = 𝟙 _)
    (hi : ocost i 0 = 0) (hp : ocost p d = 0) (a : ℝ) :
    fill f g (a+d) ≤ fill f' g' a := by
  exact Impl.fill_retract hgi hfp hiq hi hp a

end

section
omit [P.Saturated]

/-- Cost of approximate cycles bounded by the decrease of filling costs. -/
theorem alpha_le_fill_diff {f : X ⟶ Y} {g : Y ⟶ Z} {i : Z ⟶ W}
    (hfg : f ≫ g = 0) (hgi : g ≫ i = 0) {a b : ℝ} (hab : a ≤ b) :
    alpha f g a b + fill f g (b+5) + fill g i (b+5) ≤
      fill f g (a-5) + fill g i (a-5) := by
  exact Impl.alpha_le_fill_diff hfg hgi hab

theorem alpha_sum_le {f : X ⟶ Y} {g : Y ⟶ Z} {i : Z ⟶ W}
    (hfg : f ≫ g = 0) (hgi : g ≫ i = 0) {k : ℕ} (hk : 6 ≤ k)
    {t : ℝ} (ht : t ≤ 2^k/5 - 5) :
    ∑' n : ℕ, alpha f g (2^(n+k)/5) (2^(n+k)) ≤ 20 * (fill f g t + fill g i t) := by
  exact Impl.alpha_sum_le hfg hgi hk ht

end

/-- Iterate approximate lifts on residual cycles to get an exact lift. -/
theorem fill_le_alpha {f : X ⟶ Y} {g : Y ⟶ Z}
    (hfg : f ≫ g = 0) {k : ℕ} (hk : 2 ≤ k) :
    fill f g (2^k) ≤ ∑' n : ℕ, alpha f g (2^(n+k)/4) (2^(n+k)) := by
  exact Impl.fill_le_alpha hfg hk

theorem tendsto_fill_of_alpha {f : X ⟶ Y} {g : Y ⟶ Z}
    (hfg : f ≫ g = 0) {k : ℕ}
    (hs : ∑' n : ℕ, alpha f g (2^(n+k)/4) (2^(n+k)) ≠ ⊤) :
    Tendsto (fill f g) atTop (𝓝 0) := by
  exact Impl.tendsto_fill_of_alpha hfg hs

section
omit [P.Saturated]

theorem exact_of_tendsto_fill {f : X ⟶ Y} {g : Y ⟶ Z}
    (hfg : f.hom ≫ g.hom = 0) (hs : Tendsto (fill f g) atTop (𝓝 0)) :
    (ShortComplex.mk f.hom g.hom hfg).Exact := by
  exact Impl.exact_of_tendsto_fill hfg hs

theorem isIso_of_tendsto_fill {f : X ⟶ Y}
    (hf : Tendsto (fill f (0 : Y ⟶ Y)) atTop (𝓝 0))
    (hc : Tendsto (fill (0 : X ⟶ X) f) atTop (𝓝 0)) :
    IsIso f := by
  exact Impl.isIso_of_tendsto_fill hf hc

end

/-! ## Determinants -/

theorem refAvg_tendsto {f : X ⟶ X} [IsIso f] (hf : Pivot f) :
    Tendsto (refAvg f) atTop (𝓝 (D f).toReal) := by
  exact Impl.refAvg_tendsto hf

theorem D_comp {f g : X ⟶ X} [IsIso f] [IsIso g] (hf : Pivot f) (hg : Pivot g) :
    D (f ≫ g) = D f + D g := by
  exact Impl.D_comp hf hg

theorem D_comp_real {f g : X ⟶ X} [IsIso f] [IsIso g] (hf : Pivot f) (hg : Pivot g) :
    (D (f ≫ g)).toReal = (D f).toReal + (D g).toReal := by
  exact Impl.D_comp_real hf hg

theorem D_inv {f : X ⟶ X} [IsIso f] (hf : Pivot f) :
    D (inv f) = -D f := by
  exact Impl.D_inv hf

theorem D_conjugate {f : X ⟶ X} (hf : Pivot f) (e : X ≅ Y) :
    D (e.inv ≫ f ≫ e.hom) = D f := by
  exact Impl.D_conjugate hf e

theorem D_real (f : X ⟶ X) : D f.real = D f := by
  exact Impl.D_real f

/-- Fundamental size estimate. -/
theorem abs_D_add {f : X ⟶ X} [IsIso f] (hf : Pivot f) :
    |(D f).toReal + (ocost (inv f - 𝟙 X) 0).toReal| ≤
      202 * (massCost (f - 𝟙 X) 0).toReal := by
  exact Impl.abs_D_add hf

theorem D_le {f : X ⟶ X} (hf : Pivot f) :
    D f ≤ ((1000 * (massCost (f - 𝟙 X) 0).toReal : ℝ) : EReal) := by
  exact Impl.D_le hf

theorem D_pos_le {f : X ⟶ X} (hf : Pivot f) :
    (D f).toENNReal ≤ 1000 * massCost (f - 𝟙 X) 0 := by
  exact Impl.D_pos_le hf

theorem liftCost_le_ocost {f : X ⟶ X} [IsIso f] {t : ℝ} (ht : 1 ≤ t) :
    liftCost f t ≤ ocost (inv f - 𝟙 X) 0 := by
  exact Impl.liftCost_le_ocost (f := f) ht

theorem liftCost_ne_top {f : X ⟶ X} [IsIso f] (hf : Pivot f) {t : ℝ} (ht : 1 ≤ t) :
    liftCost f t ≠ ⊤ := by
  exact Impl.liftCost_ne_top hf ht

theorem D_perturb {f g : X ⟶ X} [IsIso f] [IsIso g] (hf : Pivot f) (hg : Pivot g)
    {t : ℝ} (ht : 2 ≤ t) :
    |(D g).toReal - (D f).toReal - (liftCost f t).toReal| ≤
      1000 * ((massCost (g - f) t).toReal + (liftCost g (t-1)).toReal) := by
  exact Impl.D_perturb hf hg ht

/-- Upper semicontinuity for convergence in nuclear mass. -/
theorem D_usc {ι : Type*} {F : ι → (X ⟶ X)} {l : Filter ι} {g : X ⟶ X}
    (hg : Pivot g) (hF : ∀ᶠ i in l, Pivot (F i))
    (hm : Tendsto (fun i ↦ massCost (F i - g) 0) l (𝓝 0))
    {a : EReal} (ha : D g < a) :
    ∀ᶠ i in l, D (F i) < a := by
  exact Impl.D_usc hg hF hm ha

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det
