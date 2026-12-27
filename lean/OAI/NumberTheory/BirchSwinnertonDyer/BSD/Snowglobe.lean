module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfMetric

/-!
Small ultraproduct helpers: subobject distances; finite window graph transfer.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter Topology ENNReal

namespace BSD.SharedCat.Ultra

variable {I : Type*} {C : I → Type*}
  [∀ i, Category* (C i)] [∀ i, Abelian (C i)] [∀ i, Length (C i)]
  (u : Ultrafilter I)

open scoped ERankMetric

lemma std_tendsto_esize
    (X : (std C u).Raw) (S : ∀ i, Subobject (X.rep i)) :
    Tendsto (fun i => ENNReal.ofReal (size (S i))) u
      (𝓝 (esize ((std C u).rawCut X S))) :=
  (std C u).tendsto_esize ..

lemma std_tendsto_edefect
    (X : (std C u).Raw) (S T : ∀ i, Subobject (X.rep i)) :
    Tendsto (fun i => ENNReal.ofReal (dirDist (S i) (T i))) u
      (𝓝 (edefect ((std C u).rawCut X S) ((std C u).rawCut X T))) := by
  simp only [dirDist_eq_defect]
  exact (std C u).tendsto_edefect ..

lemma std_tendsto_edist
    (X : (std C u).Raw) (S T : ∀ i, Subobject (X.rep i)) :
    Tendsto (fun i => edist (S i) (T i)) u
      (𝓝 (edist ((std C u).rawCut X S) ((std C u).rawCut X T))) := by
  simp_rw [edist_eq_edefect_add, edist_dist, dist_eq_dirDist_add,
    ofReal_add (dirDist_nonneg ..) (dirDist_nonneg ..)]
  exact (std_tendsto_edefect ..).add (std_tendsto_edefect ..)

lemma std_rawCut_tendsto
    (X : (std C u).Raw) {J : Type*} {l : Filter J}
    {S : J → ∀ i, Subobject (X.rep i)} {T : ∀ i, Subobject (X.rep i)}
    {r : J → ℝ} (hr : Tendsto r l (𝓝 0))
    (h : ∀ᶠ j in l, ∀ i, dist (S j i) (T i) ≤ r j) :
    Tendsto (fun j => (std C u).rawCut X (S j)) l (𝓝 ((std C u).rawCut X T)) := by
  rw [tendsto_iff_edist_tendsto_0]
  have r' : Tendsto (fun j => ENNReal.ofReal (r j)) l (𝓝 0) := by
    simpa only [Function.comp_def, ofReal_zero] using (continuous_ofReal.tendsto _).comp hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r'
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [h] with j hj
  refine le_of_tendsto (std_tendsto_edist u X (S j) T) (.of_forall fun i => ?_)
  rw [edist_dist]
  exact ofReal_le_ofReal (hj i)

end BSD.SharedCat.Ultra

namespace BSD.P3.Timepiece.Escapement

open BSD.SharedCat
open CategoryTheory.Category Subobject

/--
A rewrite-entry certificate. In a finite box, one can modify a cell contribution
modulo the ideal (`U`) to land in the output strip (`V`); ambiguity is killed by
reading out the desired cell. Here in arrow form.
-/
def Sparkle {C : Type*} [Category* C] [Abelian C] {W X : C}
    (a : W ⟶ X) (b : X ⟶ W) (U V : Subobject X) (m : W ⟶ W) : Prop :=
  (∃ f, imageSubobject (a - f) ≤ U ∧ imageSubobject f ≤ V ∧ f ≫ b = m) ∧
    V ⊓ U ≤ kernelSubobject b

namespace Sparkle

section
variable {C : Type*} [Category* C] [Abelian C] {W X W' X' : C}

private lemma isub {f g : W ⟶ X} {T : Subobject X}
    (hf : imageSubobject f ≤ T) (hg : imageSubobject g ≤ T) :
    imageSubobject (f - g) ≤ T := by
  have : kernelSubobject T.proj = T := by rw [← pull_bot, pull_proj_bot]
  rw [← this, image_le_kernel_iff] at hf hg ⊢
  rw [Preadditive.sub_comp, hf, hg, sub_zero]

lemma natural
    {a : W ⟶ X} {b : X ⟶ W} {U V : Subobject X} {m : W ⟶ W}
    {a' : W' ⟶ X'} {b' : X' ⟶ W'} {U' V' : Subobject X'} {m' : W' ⟶ W'}
    (h : Sparkle a b U V m) (h' : Sparkle a' b' U' V' m')
    (θ : W ⟶ W') (η : X ⟶ X')
    (ha : a ≫ η = θ ≫ a') (hb : b ≫ θ = η ≫ b')
    (hu : U.push η ≤ U') (hv : V.push η ≤ V') :
    m ≫ θ = θ ≫ m' := by
  obtain ⟨⟨f, F, G, rfl⟩, _⟩ := h
  obtain ⟨⟨f', F', G', rfl⟩, k⟩ := h'
  rw [assoc, hb, ← assoc, ← assoc θ, ← sub_eq_zero, ← Preadditive.sub_comp,
    ← image_le_kernel_iff]
  refine (_root_.le_inf ?_ ?_).trans k
  · apply isub
    · rw [image_comp]
      exact (push_mono _ G).trans hv
    exact (imageSubobject_comp_le ..).trans G'
  · rw [show f ≫ η - θ ≫ f' = θ ≫ (a' - f') - (a - f) ≫ η by
      rw [Preadditive.comp_sub, Preadditive.sub_comp, ha]; abel]
    apply isub
    · exact (imageSubobject_comp_le ..).trans F'
    · rw [image_comp]
      exact (push_mono _ F).trans hu

end

lemma raw {I : Type*} {C : I → Type*} [∀ i, Category* (C i)] [∀ i, Abelian (C i)]
    (u : Ultra C) (W X : u.Raw)
    {a : ∀ i, W.rep i ⟶ X.rep i} {b : ∀ i, X.rep i ⟶ W.rep i}
    {U V : ∀ i, Subobject (X.rep i)} {m : ∀ i, W.rep i ⟶ W.rep i}
    (h : ∀ i, Sparkle (a i) (b i) (U i) (V i) (m i)) :
    Sparkle (u.rawArrow W X a) (u.rawArrow X W b)
      (u.rawCut X U) (u.rawCut X V) (u.rawArrow W W m) := by
  choose f F G H using fun i => (h i).1
  refine ⟨⟨u.rawArrow W X f, ?_, ?_, ?_⟩, ?_⟩
  · apply (congrArg (fun g : W ⟶ X => imageSubobject g ≤ u.rawCut X U)
        (u.rawArrow_sub W X a f)).mp
    rw [← u.rawCut_image]
    exact u.rawCut_mono _ F
  · rw [← u.rawCut_image]
    exact u.rawCut_mono _ G
  · rw [u.rawArrow_comp_rawArrow]
    exact congrArg _ (funext H)
  · rw [← u.rawCut_kernel, ← u.rawCut_inf]
    exact u.rawCut_mono _ fun i => (h i).2

end Sparkle
end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
