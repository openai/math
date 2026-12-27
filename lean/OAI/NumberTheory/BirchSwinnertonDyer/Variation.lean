module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.FourierBasic

/-!
# Bounded variation API: operations and real-valued bounds

Use `VariationBound f s C` for a *real-valued* certificate that the total variation
on `s` is at most `C`. Without numerical bounds use Mathlib's `BoundedVariationOn`.
See also `BV` for measure-analytic lemmas, including the L1 translation bound.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter
open scoped ENNReal NNReal

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {E F : Type*}
variable {s t : Set α} {a b C D : ℝ}

/-- Total variation on `s` is at most `C`. -/
structure VariationBound [PseudoMetricSpace E] (f : α → E) (s : Set α) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  le : eVariationOn f s ≤ ENNReal.ofReal C

section Metric

variable [PseudoMetricSpace E] [PseudoMetricSpace F] {f g : α → E}

namespace VariationBound

lemma bv (h : VariationBound f s C) : BoundedVariationOn f s :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.le

lemma mono (h : VariationBound f s C) (le : C ≤ D) : VariationBound f s D :=
  ⟨h.nonneg.trans le, h.le.trans (ENNReal.ofReal_le_ofReal le)⟩

lemma mono_set (h : VariationBound f s C) (hst : t ⊆ s) : VariationBound f t C :=
  ⟨h.nonneg, (eVariationOn.mono f hst).trans h.le⟩

lemma congr (h : VariationBound f s C) (he : EqOn f g s) : VariationBound g s C :=
  ⟨h.nonneg, (eVariationOn.congr he.symm).trans_le h.le⟩

lemma toReal_le (h : VariationBound f s C) : (eVariationOn f s).toReal ≤ C := by
  simpa only [ENNReal.toReal_ofReal h.nonneg] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h.le

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BoundedVariationOn.variationBound (h : BoundedVariationOn f s) :
    VariationBound f s (eVariationOn f s).toReal :=
  ⟨ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal h).symm.le⟩

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BoundedVariationOn.exists_variationBound (h : BoundedVariationOn f s) :
    ∃ C, VariationBound f s C := ⟨_, h.variationBound⟩

lemma dist_le (h : VariationBound f s C) {x y : α} (hx : x ∈ s) (hy : y ∈ s) :
    dist (f x) (f y) ≤ C :=
  (h.bv.dist_le hx hy).trans h.toReal_le

lemma sum_dist_le_of_monotoneOn (h : VariationBound f s C) {n : ℕ} {u : ℕ → α}
    (hu : MonotoneOn u (Iic n)) (hus : ∀ i ≤ n, u i ∈ s) :
    ∑ i ∈ Finset.range n, dist (f (u (i + 1))) (f (u i)) ≤ C := by
  apply (ENNReal.ofReal_le_ofReal_iff h.nonneg).mp
  rw [ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  simp only [← edist_dist]
  exact (eVariationOn.sum_le_of_monotoneOn_Iic hu hus).trans h.le

lemma sum_dist_le (h : VariationBound f s C) (n : ℕ) {u : ℕ → α}
    (hu : Monotone u) (hus : ∀ i, u i ∈ s) :
    ∑ i ∈ Finset.range n, dist (f (u (i + 1))) (f (u i)) ≤ C :=
  h.sum_dist_le_of_monotoneOn (hu.monotoneOn _) fun i _ ↦ hus i

lemma sum_Ico_dist_le (h : VariationBound f s C) {m n : ℕ} {u : ℕ → α}
    (hu : MonotoneOn u (Icc m n)) (hus : ∀ i ∈ Icc m n, u i ∈ s) :
    ∑ i ∈ Finset.Ico m n, dist (f (u (i + 1))) (f (u i)) ≤ C := by
  apply (ENNReal.ofReal_le_ofReal_iff h.nonneg).mp
  rw [ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  simp only [← edist_dist]
  exact (eVariationOn.sum_le_of_monotoneOn_Icc hu hus).trans h.le

lemma of_forall_sum_le (hC : 0 ≤ C) (h : ∀ (n : ℕ) (u : ℕ → α), Monotone u → (∀ i, u i ∈ s) →
    ∑ i ∈ Finset.range n, dist (f (u (i + 1))) (f (u i)) ≤ C) :
    VariationBound f s C := by
  refine ⟨hC, iSup_le ?_⟩
  rintro ⟨n, u, hu, hus⟩
  simpa only [ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg), ← edist_dist]
    using ENNReal.ofReal_le_ofReal (h n u hu hus)

lemma of_tendsto {ι : Type*} {F : ι → α → E} {l : Filter ι} [NeBot l] {c : ι → ℝ}
    (hv : ∀ᶠ i in l, VariationBound (F i) s (c i))
    (hf : ∀ x ∈ s, Tendsto (fun i ↦ F i x) l (nhds (f x))) (hc : Tendsto c l (nhds C)) :
    VariationBound f s C := by
  refine of_forall_sum_le (ge_of_tendsto hc (hv.mono fun i h ↦ h.nonneg)) ?_
  intro n u hu hus
  exact le_of_tendsto_of_tendsto
    (tendsto_finsetSum _ fun j _ ↦ (hf _ (hus _)).dist (hf _ (hus _))) hc
    (hv.mono fun i h ↦ h.sum_dist_le n hu hus)

lemma const (x : E) (s : Set α) : VariationBound (fun _ ↦ x) s 0 := by
  apply of_forall_sum_le le_rfl
  simp

lemma of_dist_le (h : VariationBound f s C) {g : α → F}
    (hgf : ∀ x ∈ s, ∀ y ∈ s, dist (g x) (g y) ≤ dist (f x) (f y)) :
    VariationBound g s C := by
  refine of_forall_sum_le h.nonneg fun n u hu hus ↦ le_trans ?_ (h.sum_dist_le n hu hus)
  exact Finset.sum_le_sum fun _ _ ↦ hgf _ (hus _) _ (hus _)

lemma of_dist_le_mul (h : VariationBound f s C) {g : α → F} {K : ℝ} (hK : 0 ≤ K)
    (hgf : ∀ x ∈ s, ∀ y ∈ s, dist (g x) (g y) ≤ K * dist (f x) (f y)) :
    VariationBound g s (K * C) := by
  refine of_forall_sum_le (mul_nonneg hK h.nonneg) fun n u hu hus ↦
    le_trans ?_ (mul_le_mul_of_nonneg_left (h.sum_dist_le n hu hus) hK)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ ↦ hgf _ (hus _) _ (hus _)

lemma comp_lipschitz (h : VariationBound f s C) {g : E → F} {K : ℝ≥0}
    (hg : LipschitzWith K g) : VariationBound (fun x ↦ g (f x)) s (K * C) :=
  h.of_dist_le_mul K.coe_nonneg fun _ _ _ _ ↦ hg.dist_le_mul _ _

variable {G : Type*} [PseudoMetricSpace G]

lemma of_dist_le_add (hf : VariationBound f s C) {g : α → F} (hg : VariationBound g s D)
    {h : α → G} (hh : ∀ x ∈ s, ∀ y ∈ s,
      dist (h x) (h y) ≤ dist (f x) (f y) + dist (g x) (g y)) :
    VariationBound h s (C + D) := by
  refine of_forall_sum_le (add_nonneg hf.nonneg hg.nonneg) fun n u hu hus ↦
    le_trans ?_ (add_le_add (hf.sum_dist_le n hu hus) (hg.sum_dist_le n hu hus))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ hh _ (hus _) _ (hus _)

lemma of_dist_le_mul_add_mul (hf : VariationBound f s C) {g : α → F}
    (hg : VariationBound g s D) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {h : α → G} (hh : ∀ x ∈ s, ∀ y ∈ s,
      dist (h x) (h y) ≤ a * dist (f x) (f y) + b * dist (g x) (g y)) :
    VariationBound h s (a * C + b * D) := by
  apply of_forall_sum_le (add_nonneg (mul_nonneg ha hf.nonneg) (mul_nonneg hb hg.nonneg))
  intro n u hu hus
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (hf.sum_dist_le n hu hus) ha)
    (mul_le_mul_of_nonneg_left (hg.sum_dist_le n hu hus) hb))
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ hh _ (hus _) _ (hus _)

lemma comp_monoOn (hf : VariationBound f s C) {φ : β → α} {t : Set β}
    (hm : MonotoneOn φ t) (hφ : MapsTo φ t s) :
    VariationBound (fun x ↦ f (φ x)) t C :=
  ⟨hf.nonneg, (eVariationOn.comp_le_of_monotoneOn f φ hm hφ).trans hf.le⟩

lemma comp_mono (hf : VariationBound f univ C) {φ : β → α} (hm : Monotone φ) :
    VariationBound (fun x ↦ f (φ x)) univ C :=
  hf.comp_monoOn (hm.monotoneOn _) (mapsTo_univ _ _)

lemma comp_antiOn (hf : VariationBound f s C) {φ : β → α} {t : Set β}
    (hm : AntitoneOn φ t) (hφ : MapsTo φ t s) :
    VariationBound (fun x ↦ f (φ x)) t C :=
  ⟨hf.nonneg, (eVariationOn.comp_le_of_antitoneOn f φ hm hφ).trans hf.le⟩

lemma comp_anti (hf : VariationBound f univ C) {φ : β → α} (hm : Antitone φ) :
    VariationBound (fun x ↦ f (φ x)) univ C :=
  hf.comp_antiOn (hm.antitoneOn _) (mapsTo_univ _ _)

end VariationBound

namespace BoundedVariationOn
open _root_.BoundedVariationOn

lemma congr (hf : BoundedVariationOn f s) (he : EqOn f g s) :
    BoundedVariationOn g s :=
  (hf.variationBound.congr he).bv

lemma const (x : E) (s : Set α) : BoundedVariationOn (fun _ ↦ x) s :=
  (VariationBound.const x s).bv

lemma comp_monoOn (hf : BoundedVariationOn f s) {φ : β → α} {t : Set β}
    (hm : MonotoneOn φ t) (hφ : MapsTo φ t s) :
    BoundedVariationOn (fun x ↦ f (φ x)) t :=
  (hf.variationBound.comp_monoOn hm hφ).bv

lemma comp_mono (hf : BoundedVariationOn f univ) {φ : β → α} (hm : Monotone φ) :
    BoundedVariationOn (fun x ↦ f (φ x)) univ :=
  (hf.variationBound.comp_mono hm).bv

lemma comp_antiOn (hf : BoundedVariationOn f s) {φ : β → α} {t : Set β}
    (hm : AntitoneOn φ t) (hφ : MapsTo φ t s) :
    BoundedVariationOn (fun x ↦ f (φ x)) t :=
  (hf.variationBound.comp_antiOn hm hφ).bv

lemma comp_anti (hf : BoundedVariationOn f univ) {φ : β → α} (hm : Antitone φ) :
    BoundedVariationOn (fun x ↦ f (φ x)) univ :=
  (hf.variationBound.comp_anti hm).bv

end BoundedVariationOn

end Metric

section Add

variable [SeminormedAddCommGroup E] {f g : α → E}

namespace VariationBound

lemma add (hf : VariationBound f s C) (hg : VariationBound g s D) :
    VariationBound (fun x ↦ f x + g x) s (C + D) :=
  hf.of_dist_le_add hg fun _ _ _ _ ↦ dist_add_add_le _ _ _ _

lemma neg (hf : VariationBound f s C) :
    VariationBound (fun x ↦ -f x) s C :=
  hf.of_dist_le fun _ _ _ _ ↦ (dist_neg_neg _ _).le

lemma sub (hf : VariationBound f s C) (hg : VariationBound g s D) :
    VariationBound (fun x ↦ f x - g x) s (C + D) :=
  hf.of_dist_le_add hg fun _ _ _ _ ↦ dist_sub_sub_le _ _ _ _

lemma norm (hf : VariationBound f s C) :
    VariationBound (fun x ↦ ‖f x‖) s C :=
  hf.of_dist_le fun _ _ _ _ ↦ by simpa only [← dist_eq_norm] using dist_norm_norm_le _ _

lemma abs {f : α → ℝ} (hf : VariationBound f s C) :
    VariationBound (fun x ↦ |f x|) s C :=
  hf.norm

lemma ofReal {f : α → ℝ} (hf : VariationBound f s C) :
    VariationBound (fun x ↦ (f x : ℂ)) s C :=
  hf.of_dist_le fun _ _ _ _ ↦ (Complex.isometry_ofReal.dist_eq _ _).le

lemma re {f : α → ℂ} (hf : VariationBound f s C) :
    VariationBound (fun x ↦ (f x).re) s C :=
  hf.of_dist_le fun x _ y _ ↦ by
    rw [Real.dist_eq, ← Complex.sub_re, dist_eq_norm]
    exact Complex.abs_re_le_norm _

lemma im {f : α → ℂ} (hf : VariationBound f s C) :
    VariationBound (fun x ↦ (f x).im) s C :=
  hf.of_dist_le fun x _ y _ ↦ by
    rw [Real.dist_eq, ← Complex.sub_im, dist_eq_norm]
    exact Complex.abs_im_le_norm _

lemma sup {f g : α → ℝ} (hf : VariationBound f s C) (hg : VariationBound g s D) :
    VariationBound (fun x ↦ max (f x) (g x)) s (C + D) :=
  hf.of_dist_le_add hg fun _ _ _ _ ↦ by
    simp only [Real.dist_eq]
    exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le
      (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))

lemma inf {f g : α → ℝ} (hf : VariationBound f s C) (hg : VariationBound g s D) :
    VariationBound (fun x ↦ min (f x) (g x)) s (C + D) :=
  hf.of_dist_le_add hg fun _ _ _ _ ↦ by
    simp only [Real.dist_eq]
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le
      (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))

end VariationBound

namespace BoundedVariationOn
open _root_.BoundedVariationOn

lemma add (hf : BoundedVariationOn f s) (hg : BoundedVariationOn g s) :
    BoundedVariationOn (fun x ↦ f x + g x) s :=
  (hf.variationBound.add hg.variationBound).bv

lemma neg (hf : BoundedVariationOn f s) :
    BoundedVariationOn (fun x ↦ -f x) s :=
  hf.variationBound.neg.bv

lemma sub (hf : BoundedVariationOn f s) (hg : BoundedVariationOn g s) :
    BoundedVariationOn (fun x ↦ f x - g x) s :=
  (hf.variationBound.sub hg.variationBound).bv

lemma norm (hf : BoundedVariationOn f s) :
    BoundedVariationOn (fun x ↦ ‖f x‖) s :=
  hf.variationBound.norm.bv

lemma abs {f : α → ℝ} (hf : BoundedVariationOn f s) :
    BoundedVariationOn (fun x ↦ |f x|) s :=
  hf.variationBound.abs.bv

lemma ofReal {f : α → ℝ} (hf : BoundedVariationOn f s) :
    BoundedVariationOn (fun x ↦ (f x : ℂ)) s :=
  hf.variationBound.ofReal.bv

lemma re {f : α → ℂ} (hf : BoundedVariationOn f s) :
    BoundedVariationOn (fun x ↦ (f x).re) s :=
  hf.variationBound.re.bv

lemma im {f : α → ℂ} (hf : BoundedVariationOn f s) :
    BoundedVariationOn (fun x ↦ (f x).im) s :=
  hf.variationBound.im.bv

lemma sup {f g : α → ℝ} (hf : BoundedVariationOn f s) (hg : BoundedVariationOn g s) :
    BoundedVariationOn (fun x ↦ max (f x) (g x)) s :=
  (hf.variationBound.sup hg.variationBound).bv

lemma inf {f g : α → ℝ} (hf : BoundedVariationOn f s) (hg : BoundedVariationOn g s) :
    BoundedVariationOn (fun x ↦ min (f x) (g x)) s :=
  (hf.variationBound.inf hg.variationBound).bv

end BoundedVariationOn

lemma BoundedVariationOn.exists_bound (hf : BoundedVariationOn f s) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ s, ‖f x‖ ≤ C := by
  rcases s.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact ⟨0, le_rfl, by simp [h]⟩
  obtain ⟨D, hD⟩ := hf.exists_variationBound
  refine ⟨‖f x‖ + D, add_nonneg (norm_nonneg _) hD.nonneg, fun y hy ↦ ?_⟩
  apply (norm_le_norm_add_norm_sub (f x) _).trans
  rw [← dist_eq_norm]
  gcongr
  exact hD.dist_le hx hy

variable {ι : Type*} {S : Finset ι} {F : ι → α → E}

lemma VariationBound.sum {c : ι → ℝ}
    (h : ∀ i ∈ S, VariationBound (F i) s (c i)) :
    VariationBound (fun x ↦ ∑ i ∈ S, F i x) s (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using VariationBound.const (0 : E) s
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

lemma BoundedVariationOn.sum (h : ∀ i ∈ S, BoundedVariationOn (F i) s) :
    BoundedVariationOn (fun x ↦ ∑ i ∈ S, F i x) s :=
  (VariationBound.sum (fun i hi ↦ (h i hi).variationBound)).bv

end Add

section SMul

variable [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
variable [SMul E F] [IsBoundedSMul E F] {f : α → E} {g : α → F}

lemma VariationBound.smul (hf : VariationBound f s C) (hg : VariationBound g s D)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf' : ∀ x ∈ s, ‖f x‖ ≤ a) (hg' : ∀ x ∈ s, ‖g x‖ ≤ b) :
    VariationBound (fun x ↦ f x • g x) s (b * C + a * D) := by
  apply hf.of_dist_le_mul_add_mul hg hb ha
  intro x hx y hy
  apply (dist_triangle _ (f y • g x) _).trans
  apply add_le_add
  · apply (IsBoundedSMul.dist_pair_smul' ..).trans
    rw [dist_zero_right, mul_comm]
    gcongr
    exact hg' _ hx
  · apply (IsBoundedSMul.dist_smul_pair' ..).trans
    rw [dist_zero_right]
    gcongr
    exact hf' _ hy

lemma BoundedVariationOn.smul (hf : BoundedVariationOn f s) (hg : BoundedVariationOn g s) :
    BoundedVariationOn (fun x ↦ f x • g x) s := by
  obtain ⟨a, ha, hf'⟩ := hf.exists_bound
  obtain ⟨b, hb, hg'⟩ := hg.exists_bound
  exact (hf.variationBound.smul hg.variationBound ha hb hf' hg').bv

lemma VariationBound.const_smul (hg : VariationBound g s D) (c : E) :
    VariationBound (fun x ↦ c • g x) s (‖c‖ * D) :=
  hg.of_dist_le_mul (norm_nonneg _) fun _ _ _ _ ↦ by
    rw [← dist_zero_right]
    exact IsBoundedSMul.dist_smul_pair' ..

lemma VariationBound.smul_const (hf : VariationBound f s C) (c : F) :
    VariationBound (fun x ↦ f x • c) s (‖c‖ * C) :=
  hf.of_dist_le_mul (norm_nonneg _) fun _ _ _ _ ↦ by
    rw [← dist_zero_right, mul_comm]
    exact IsBoundedSMul.dist_pair_smul' ..

lemma BoundedVariationOn.const_smul (hg : BoundedVariationOn g s) (c : E) :
    BoundedVariationOn (fun x ↦ c • g x) s :=
  (hg.variationBound.const_smul c).bv

lemma BoundedVariationOn.smul_const (hf : BoundedVariationOn f s) (c : F) :
    BoundedVariationOn (fun x ↦ f x • c) s :=
  (hf.variationBound.smul_const c).bv

end SMul

section Mul

variable [SeminormedRing E] {f g : α → E}

lemma VariationBound.mul (hf : VariationBound f s C) (hg : VariationBound g s D)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf' : ∀ x ∈ s, ‖f x‖ ≤ a) (hg' : ∀ x ∈ s, ‖g x‖ ≤ b) :
    VariationBound (fun x ↦ f x * g x) s (b * C + a * D) :=
  hf.smul hg ha hb hf' hg'

lemma BoundedVariationOn.mul (hf : BoundedVariationOn f s) (hg : BoundedVariationOn g s) :
    BoundedVariationOn (fun x ↦ f x * g x) s :=
  hf.smul hg

lemma VariationBound.const_mul (hf : VariationBound f s C) (c : E) :
    VariationBound (fun x ↦ c * f x) s (‖c‖ * C) :=
  hf.const_smul c

lemma VariationBound.mul_const (hf : VariationBound f s C) (c : E) :
    VariationBound (fun x ↦ f x * c) s (‖c‖ * C) :=
  hf.smul_const c

lemma BoundedVariationOn.const_mul (hf : BoundedVariationOn f s) (c : E) :
    BoundedVariationOn (fun x ↦ c * f x) s :=
  hf.const_smul c

lemma BoundedVariationOn.mul_const (hf : BoundedVariationOn f s) (c : E) :
    BoundedVariationOn (fun x ↦ f x * c) s :=
  hf.smul_const c

lemma BoundedVariationOn.pow (hf : BoundedVariationOn f s) (n : ℕ) :
    BoundedVariationOn (fun x ↦ f x ^ n) s := by
  induction n with
  | zero => simpa using BoundedVariationOn.const (1 : E) s
  | succ n ih => simpa only [pow_succ] using ih.mul hf

end Mul

section Control

variable [PseudoMetricSpace E] {f : α → E}

lemma VariationBound.of_control (v : α → ℝ) (hC : 0 ≤ C)
    (hinc : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → dist (f y) (f x) ≤ v y - v x)
    (htot : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → v y - v x ≤ C) :
    VariationBound f s C := by
  apply of_forall_sum_le hC
  intro n u hu hus
  calc
    _ ≤ ∑ i ∈ Finset.range n, (v (u (i+1)) - v (u i)) :=
      Finset.sum_le_sum fun i _ ↦ hinc _ (hus _) _ (hus _) (hu (Nat.le_succ _))
    _ = v (u n) - v (u 0) := Finset.sum_range_sub (v ∘ u) n
    _ ≤ C := htot _ (hus _) _ (hus _) (hu (Nat.zero_le _))

lemma MonotoneOn.variationBound {f : α → ℝ} (hf : MonotoneOn f s)
    (hab : a ≤ b) (ha : ∀ x ∈ s, a ≤ f x) (hb : ∀ x ∈ s, f x ≤ b) :
    VariationBound f s (b - a) := by
  refine VariationBound.of_control f (sub_nonneg.mpr hab) ?_ ?_
  · intro x hx y hy hxy
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hf hx hy hxy))]
  · intro x hx y hy _
    exact sub_le_sub (hb y hy) (ha x hx)

lemma AntitoneOn.variationBound {f : α → ℝ} (hf : AntitoneOn f s)
    (hab : a ≤ b) (ha : ∀ x ∈ s, a ≤ f x) (hb : ∀ x ∈ s, f x ≤ b) :
    VariationBound f s (b - a) := by
  simpa [sub_eq_add_neg, add_comm] using (hf.neg.variationBound (neg_le_neg hab)
    (fun x hx ↦ neg_le_neg (hb x hx)) (fun x hx ↦ neg_le_neg (ha x hx))).neg

/-- A monotone real function whose increments dominate distances. -/
lemma VariationBound.exists_control (h : VariationBound f s C) :
    ∃ v : α → ℝ, Monotone v ∧ (∀ x, v x ∈ Icc 0 C) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≤ y → dist (f y) (f x) ≤ v y - v x := by
  refine ⟨fun x ↦ (eVariationOn f (s ∩ Iic x)).toReal, ?_, ?_, ?_⟩
  · intro x y hxy
    exact ENNReal.toReal_mono (h.bv.mono inter_subset_left)
      (eVariationOn.mono _ (inter_subset_inter_right _ (Iic_subset_Iic.mpr hxy)))
  · exact fun _ ↦ ⟨ENNReal.toReal_nonneg, (h.mono_set inter_subset_left).toReal_le⟩
  intro x hx y hy hxy
  let t := s ∩ Icc x y
  have ht : BoundedVariationOn f t := h.bv.mono inter_subset_left
  apply (ht.dist_le (show y ∈ t from ⟨hy, hxy, le_rfl⟩) ⟨hx, le_rfl, hxy⟩).trans
  rw [le_sub_iff_add_le, add_comm, ← ENNReal.toReal_add (h.bv.mono inter_subset_left) ht]
  apply ENNReal.toReal_mono (h.bv.mono inter_subset_left)
  refine (eVariationOn.add_le_union _ fun _ hi _ hj ↦ le_trans hi.2 hj.2.1).trans ?_
  apply eVariationOn.mono
  exact union_subset (fun _ hi ↦ ⟨hi.1, le_trans hi.2 hxy⟩) (fun _ hi ↦ ⟨hi.1, hi.2.2⟩)

end Control

section Indicator

variable [SeminormedAddCommGroup E] {f : α → E}

/-- Extending by zero costs at most two endpoint jumps. -/
lemma VariationBound.indicator (hf : VariationBound f s C) (hs : s.OrdConnected)
    (ha : 0 ≤ a) (hb : ∀ x ∈ s, ‖f x‖ ≤ a) :
    VariationBound (s.indicator f) univ (C + 2 * a) := by
  classical
  obtain ⟨v, _, hv, hinc⟩ := hf.exists_control
  have hC := hf.nonneg
  let w := fun x => if x ∈ s then v x else if ∃ y ∈ s, y ≤ x then C + a else -a
  have hw (x) : -a ≤ w x ∧ w x ≤ C + a := by
    obtain ⟨hx, hx'⟩ := hv x
    unfold w
    split_ifs <;> constructor <;> linarith
  refine of_control w (by positivity) ?_ (fun x _ y _ _ ↦ by linarith [(hw x).1, (hw y).2])
  intro x _ y _ hxy
  dsimp [w]
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx, _root_.ite_eq_left hx]
    by_cases hy : y ∈ s
    · rw [indicator_of_mem hy, _root_.ite_eq_left hy]
      exact hinc x hx y hy hxy
    · rw [indicator_of_notMem hy, dist_zero_left, _root_.ite_eq_right hy, _root_.ite_eq_left ⟨x, hx, hxy⟩]
      linarith [hb x hx, (hv x).2]
  rw [indicator_of_notMem hx, _root_.ite_eq_right hx]
  by_cases hy : y ∈ s
  · have hn : ¬∃ z ∈ s, z ≤ x := by
      rintro ⟨z, hz, hzx⟩
      exact hx (hs.out hz hy ⟨hzx, hxy⟩)
    rw [indicator_of_mem hy, dist_zero_right, _root_.ite_eq_left hy, _root_.ite_eq_right hn]
    linarith [hb y hy, (hv y).1]
  rw [indicator_of_notMem hy, dist_self, _root_.ite_eq_right hy]
  by_cases h : ∃ z ∈ s, z ≤ x
  · rw [_root_.ite_eq_left h]
    obtain ⟨z, hz, hzx⟩ := h
    rw [_root_.ite_eq_left ⟨z, hz, hzx.trans hxy⟩, sub_self]
  · rw [_root_.ite_eq_right h]
    split <;> linarith

lemma VariationBound.indicator_const (hs : s.OrdConnected) (x : E) :
    VariationBound (s.indicator fun _ ↦ x) univ (2 * ‖x‖) := by
  simpa using (const x s).indicator hs (norm_nonneg x) (fun _ _ ↦ le_rfl)

lemma BoundedVariationOn.indicator (hf : BoundedVariationOn f s) (hs : s.OrdConnected) :
    BoundedVariationOn (s.indicator f) univ := by
  obtain ⟨a, ha, hb⟩ := hf.exists_bound
  exact (hf.variationBound.indicator hs ha hb).bv

lemma BoundedVariationOn.indicator_const (hs : s.OrdConnected) (x : E) :
    BoundedVariationOn (s.indicator fun _ ↦ x) univ :=
  (VariationBound.indicator_const hs x).bv

end Indicator

end OAI.NumberTheory.BirchSwinnertonDyer
