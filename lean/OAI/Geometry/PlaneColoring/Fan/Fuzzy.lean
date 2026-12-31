module
import Mathlib.Analysis.InnerProductSpace.Continuous

public import OAI.Geometry.PlaneColoring.Fan.Phase
public import OAI.Geometry.PlaneColoring.Fan.Frame.Angles

/-!
# Open and fuzzy semicircles

Translating bin combinatorics to signs of inner products.
-/

open OAI.Tactic

public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Fan

open Set FiniteModel Filter _root_.Topology
open scoped RealInnerProductSpace

private lemma inner_arc {θ φ : ℝ} (h : φ ∈ Ioo θ (θ+3)) :
    ⟪ray φ, ray (θ - 3/2)⟫ < 0 := by
  have ht : |φ - (θ + 3/2)| < 3/2 := abs_lt.mpr (by constructor <;> linarith [h.1,h.2])
  rw [show θ - 3/2 = θ + 3/2 - 3 by ring, ray_sub_three, inner_neg_right, neg_neg_iff_pos]
  exact (inner_ray_pos (by linarith)).mpr ht

namespace Frame

variable {H : Cover} {l : Lot} (f : Frame H l)
variable {d : D} {a b : Bin} {θ φ : ℝ} {p : ℝ → Prop} {t : Bool}

lemma inner_arc_of_bin (ha : a.ok l) (hb : b.ok l) (hin : a.inner b)
    (hθ : θ ∈ f.bin a) (hφ : φ ∈ f.bin b) :
    ⟪ray φ, ray (θ - 3/2)⟫ < 0 := by
  have ho := f.bin_opp ha hθ
  rw [Bin.inner_iff] at hin
  split at hin
  next h =>
    rw [ite_eq_left h] at ho
    exact inner_arc ⟨f.bin_lt ha hb hin.1 hθ hφ, f.bin_lt hb ha.opp hin.2 hφ ho⟩
  next h =>
    rw [ite_eq_right h] at ho
    rcases hin with hab|hbo
    · exact inner_arc ⟨f.bin_lt ha hb hab hθ hφ,
        by linarith [(f.bin_mem ha.opp ho).1, (f.bin_mem hb hφ).2]⟩
    rw [← ray_add_six φ]
    exact inner_arc ⟨by linarith [(f.bin_mem ha hθ).2,(f.bin_mem hb hφ).1],
      by linarith [f.bin_lt hb ha.opp hbo hφ ho]⟩

lemma inner_neg_of_bin (hd : d.ok l) (hb : b.ok l) (hin : d.even.inner b)
    (hφ : φ ∈ f.bin b) : ⟪ray φ, ray (f.angle d)⟫ < 0 := by
  have := f.inner_arc_of_bin hd.even hb hin (θ := f.angle d + 3/2) (by simp) hφ
  simpa using this

lemma inner_iff (hd : d.ok l) (hb : b.ok l) (hφ : φ ∈ f.bin b) :
    d.even.inner b ↔ ⟪ray φ, ray (f.angle d)⟫ < 0 := by
  refine ⟨fun h => f.inner_neg_of_bin hd hb h hφ, fun neg => ?_⟩
  have pos : 0 < ⟪ray φ, ray (f.angle d.opp)⟫ := by
    rw [f.ray_angle_opp hd, inner_neg_right]; linarith
  rcases hd.even.cases b with h|rfl|h|rfl
  · exact h
  · rw [bin_even, mem_singleton_iff] at hφ
    rw [hφ, inner_ray_quarter] at neg; exact (lt_irrefl _ neg).elim
  · rw [D.even_opp] at h
    exact (pos.asymm (f.inner_neg_of_bin hd.opp hb h hφ)).elim
  · rw [D.even_opp, bin_even, mem_singleton_iff] at hφ
    rw [hφ, inner_ray_quarter] at pos; exact (lt_irrefl _ pos).elim

lemma inInner_iff (hd : d.ok l) (hp : ∀ ⦃x y⦄, ray x = ray y → p x → p y) :
    f.InInner d.even p ↔ ∃ θ, ⟪ray θ, ray (f.angle d)⟫ < 0 ∧ p θ := by
  constructor
  · rintro ⟨b,hb,hin,φ,hφ,h⟩
    exact ⟨φ,f.inner_neg_of_bin hd hb hin hφ,h⟩
  · rintro ⟨θ,neg,h⟩
    obtain ⟨b,hb,φ,hφ,e⟩ := f.exists_bin hd.hpos θ
    exact ⟨b,hb,(f.inner_iff hd hb hφ).mpr (by rwa [e]),φ,hφ,hp e.symm h⟩

end Frame

lemma D.ok.fuzzy_cases {l : Lot} {d : D} (hd : d.ok l) (t : Bool) (b : Bin) :
    d.fuzzy t b ∨ d.opp.fuzzy t b := by
  rcases hd.even.cases b with hin|rfl|hin|rfl
  · exact .inl (.inl hin)
  · cases t
    · exact .inl (.inr rfl)
    · exact .inr (.inr (congrArg D.even hd.opp_opp.symm))
  · rw [D.even_opp] at hin; exact .inr (.inl hin)
  · rw [D.even_opp]
    cases t
    · exact .inr (.inr rfl)
    · exact .inl (.inr rfl)

lemma shift_perp_neg (θ : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪ray (θ+3/2), ray (shift θ false ε)⟫ < 0 := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with ε h
  rcases h with ⟨lo,hi⟩
  simp only [shift, Bool.false_eq_true, ↓reduceIte]
  rw [inner_ray_neg (abs_le.mpr (by constructor <;> linarith))]
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

lemma shift_perp_pos (θ : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ⟪ray (θ+3/2), ray (shift θ true ε)⟫ := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with ε h
  rcases h with ⟨lo,hi⟩
  simp only [shift, ↓reduceIte]
  rw [inner_ray_pos (abs_le.mpr (by constructor <;> linarith))]
  exact abs_lt.mpr (by constructor <;> linarith)

lemma ray_shift_neg {θ θ'} (e : ray θ = -ray θ') (t ε) :
    ray (shift θ t ε) = -ray (shift θ' t ε) := by
  rw [shift, shift, ray_add, ray_add, e, neg_mul]

namespace Frame

variable {H : Cover} {l : Lot} (f : Frame H l)
variable {d : D} {b : Bin} {φ : ℝ} {p : ℝ → Prop} {t : Bool}

lemma eventual_inner_neg (hd : d.ok l) (hb : b.ok l) (hf : d.fuzzy t b)
    (hφ : φ ∈ f.bin b) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪ray φ, ray (shift (f.angle d) t ε)⟫ < 0 := by
  rcases hf with hin|rfl
  · exact (tendsto_const_nhds.inner
      ((continuous_ray.tendsto _).comp (shift_tendsto (f.angle d) t))).eventually
      (gt_mem_nhds (f.inner_neg_of_bin hd hb hin hφ))
  rw [bin_even, mem_singleton_iff] at hφ
  subst φ
  cases t
  · exact shift_perp_neg _
  · filter_upwards [shift_perp_pos (f.angle d.opp)] with ε h
    rw [ray_shift_neg (f.ray_angle_opp hd), inner_neg_right, neg_pos] at h
    exact h

lemma fuzzy_iff (hd : d.ok l) (hb : b.ok l) (hφ : φ ∈ f.bin b) :
    d.fuzzy t b ↔ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪ray φ, ray (shift (f.angle d) t ε)⟫ < 0 := by
  refine ⟨fun hf => f.eventual_inner_neg hd hb hf hφ, fun neg => ?_⟩
  refine (hd.fuzzy_cases t b).resolve_right fun hf => ?_
  obtain ⟨ε,n,p⟩ := (neg.and (f.eventual_inner_neg hd.opp hb hf hφ)).exists
  rw [ray_shift_neg (f.ray_angle_opp hd), inner_neg_right] at p; linarith

lemma inFuzzy_iff (hd : d.ok l) (hp : ∀ ⦃x y⦄, ray x = ray y → p x → p y) :
    f.InFuzzy d t p ↔
      ∃ θ, (∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪ray θ, ray (shift (f.angle d) t ε)⟫ < 0) ∧ p θ := by
  constructor
  · rintro ⟨b,hb,hf,φ,hφ,h⟩
    exact ⟨φ,f.eventual_inner_neg hd hb hf hφ,h⟩
  · rintro ⟨θ,neg,h⟩
    obtain ⟨b,hb,φ,hφ,e⟩ := f.exists_bin hd.hpos θ
    exact ⟨b,hb,(f.fuzzy_iff hd hb hφ).mpr (by rwa [e]),φ,hφ,hp e.symm h⟩

lemma inFuzzy_def (hd : d.ok l) :
    f.InFuzzy d t p ↔
      f.InInner d.even p ∨ f.InBin (if t then d.opp else d).even p := by
  constructor
  · rintro ⟨b,hb,h|rfl,hp⟩
    · exact .inl ⟨b,hb,h,hp⟩
    · exact .inr hp
  · rintro (⟨b,hb,h,hp⟩|hp)
    · exact ⟨b,hb,.inl h,hp⟩
    · refine ⟨_, D.ok.even ?_, .inr rfl, hp⟩
      split
      · exact hd.opp
      · exact hd

lemma inFuzzy_cover (hd : d.ok l) (hp : ∀ ⦃x y⦄, ray x = ray y → p x → p y) :
    (∃ θ, p θ) ↔ f.InFuzzy d t p ∨ f.InFuzzy d.opp t p := by
  constructor
  · rintro ⟨θ,h⟩
    obtain ⟨b,hb,φ,hφ,e⟩ := f.exists_bin hd.hpos θ
    rcases hd.fuzzy_cases t b with hf|hf
    · exact .inl ⟨b,hb,hf,φ,hφ,hp e.symm h⟩
    · exact .inr ⟨b,hb,hf,φ,hφ,hp e.symm h⟩
  · rintro (⟨_,_,_,θ,_,h⟩|⟨_,_,_,θ,_,h⟩) <;> exact ⟨θ,h⟩

@[simp] lemma inBin_even : f.InBin d.even p ↔ p (f.angle d + 3/2) := by simp [InBin]

end Frame
end OAI.Geometry.PlaneColoring.Fan
