module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Flame
import OAI.Analysis.Langlands.Age.Convolve
import OAI.Analysis.Langlands.Age.Support

/-! # Localization for convolution tiles -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open TimeGroup Set Age _root_.MeasureTheory
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}
variable {a b c : Age R.G}

def Spectrum.ray (R : Spectrum ι) : Age R.G →ₗ[ℝ] ℝ where
  toFun f := ∫ z, f.sig z ∂kappa R.G
  map_add' f g := by
    simp [integral_add f.regular.integrable g.regular.integrable]
  map_smul' c f := by simp [integral_const_mul]

lemma ray_def (f : Age R.G) : R.ray f = ∫ z, f.sig z ∂kappa R.G := rfl

lemma ray_nonneg {f : Age R.G} (h : 0 ≤ f) : 0 ≤ R.ray f :=
  integral_nonneg (Age.sig_nonneg.mpr h)

lemma ray_slide (f : Age R.G) (t) : R.ray (f.slide t) = R.ray f := by
  simp [ray_def, Age.slide, Age.sig_left, integral_mul_left_eq_self]

namespace Flame

lemma int_conv (_x : Flame R a) (y : Flame R b) (z) :
    Integrable (fun v => a v * b (v⁻¹*z)) (kappa R.G) := by
  obtain ⟨B,hB⟩ := b.bounded
  exact conv_integrable a.integrable y.cont.measurable hB _

lemma conv_add_left (x : Flame R a) (y : Flame R b) (h : Flame R c) :
    (a+b).convolve c = a.convolve c + b.convolve c := by
  ext z
  simp [convolve_apply (x.add y).compact h.compact,
    convolve_apply x.compact h.compact, convolve_apply y.compact h.compact, add_mul,
    integral_add (x.int_conv h z) (y.int_conv h z)]

lemma conv_add_right (x : Flame R a) (y : Flame R b) (h : Flame R c) :
    a.convolve (b+c) = a.convolve b + a.convolve c := by
  ext z
  simp [convolve_apply x.compact (y.add h).compact,
    convolve_apply x.compact y.compact, convolve_apply x.compact h.compact, mul_add,
    integral_add (x.int_conv y z) (x.int_conv h z)]

lemma conv_zero_left (x : Flame R a) : Age.convolve 0 a = 0 := by
  ext z; simp [convolve_apply .zero x.compact]

lemma conv_zero_right (x : Flame R a) : a.convolve 0 = 0 := by
  ext z; simp [convolve_apply x.compact .zero]

theorem conv_local (x : Flame R a) (y : Flame R b)
    {K L : Set R.Time} (cK : IsCompact K) (cL : IsCompact L)
    (sa : Function.support (⇑a) ⊆ K) (sb : Function.support (⇑b) ⊆ L)
    (P : Age R.G → Prop) (z : P 0)
    (plus : ∀ {f g}, R.Tile f → R.Tile g → P f → P g → P (f+g))
    (loc : ∀ u ∈ K, ∀ v ∈ L, ∃ V ∈ 𝓝 u, ∃ W ∈ 𝓝 v, ∀ f g, Flame R f → Flame R g →
      Function.support (⇑f) ⊆ V → Function.support (⇑g) ⊆ W → P (f.convolve g)) :
    P (a.convolve b) := by
  refine rectangles x y cK cL sa sb (fun f g => P (f.convolve g))
    (fun g hg => (hg.conv_zero_left).symm ▸ z) (fun f hf => (hf.conv_zero_right).symm ▸ z)
    ?_ ?_ loc
  · intro f g h hf hg hh p q
    rw [hf.conv_add_left hg hh]
    exact plus (hf.tile hh) (hg.tile hh) p q
  · intro f g h hf hg hh p q
    rw [hf.conv_add_right hg hh]
    exact plus (hf.tile hg) (hf.tile hh) p q

end Flame
end OAI.NumberTheory.Langlands.BlochKato.SR
