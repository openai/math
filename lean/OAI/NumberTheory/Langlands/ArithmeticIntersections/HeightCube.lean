module

public import OAI.NumberTheory.Langlands.WaveHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.EnergyQuad
import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# Third differences of height

Translation invariance of the disjoint-cost polarization in the base point.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.MeasureTheory TimeGroup
open scoped ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (S : Set Nat.Primes) (h : Nat.Primes → Measure G)

section

variable {F H J : TimeGroup G → ℝ}

private lemma cast_add {α : Type*} (F H : α → ℝ) :
    (fun x => ((F+H) x : ℂ)) = (fun x => (F x : ℂ)) + (fun x => (H x : ℂ)) :=
  funext fun _ => Complex.ofReal_add _ _

lemma modeEnergy_cube (hF : Integrable F (kappa G)) (hH : Integrable H (kappa G))
    (hJ : Integrable J (kappa G)) :
    modeEnergy S h (F+H+J) + (modeEnergy S h F + modeEnergy S h H + modeEnergy S h J) =
    modeEnergy S h (F+H) + modeEnergy S h (F+J) + modeEnergy S h (H+J) := by
  simp only [modeEnergy, cast_add]
  exact spectralEnergy_cube _ hF.ofReal hH.ofReal hJ.ofReal

lemma modeEnergy_add_ne_top (hF : Integrable F (kappa G)) (hH : Integrable H (kappa G))
    (hF' : modeEnergy S h F ≠ ∞) (hH' : modeEnergy S h H ≠ ∞) :
    modeEnergy S h (F+H) ≠ ∞ := by
  rw [modeEnergy, cast_add]
  exact spectralEnergy_add_ne_top _ hF.ofReal hH.ofReal hF' hH'

lemma modeEnergy_sub_ne_top (hF : Integrable F (kappa G)) (hH : Integrable H (kappa G))
    (hF' : modeEnergy S h F ≠ ∞) (hH' : modeEnergy S h H ≠ ∞) :
    modeEnergy S h (F-H) ≠ ∞ := by
  have e : (fun x => ((F-H) x : ℂ)) = (fun x => (F x : ℂ)) - (fun x => (H x : ℂ)) :=
    funext fun _ => Complex.ofReal_sub _ _
  rw [modeEnergy, e]
  exact spectralEnergy_sub_ne_top _ hF.ofReal hH.ofReal hF' hH'

end

variable {S h} {H : ℝ → Profile G → ℝ≥0∞} {w : ℝ} {f g k : Profile G}

private lemma width_left (hw : (f+g).mass < w) : f.mass < w :=
  (Profile.mass_le_mass le_self_add).trans_lt hw

private lemma width_right (hw : (f+g).mass < w) : g.mass < w :=
  (Profile.mass_le_mass le_add_self).trans_lt hw

private lemma width_mid (hw : (f+g+k).mass < w) : (f+k).mass < w :=
  width_left (g := g) (by rwa [add_right_comm])

private lemma width_last (hw : (f+g+k).mass < w) : (g+k).mass < w :=
  width_right (f := f) (by rwa [← add_assoc])

lemma HasAffineHeight.add_ne_top (ha : HasAffineHeight H (_root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.modeEnergy S h))
    (hw : (f+g).mass < w) (hf : H w f ≠ ∞) (hg : H w g ≠ ∞) :
    H w (f+g) ≠ ∞ := by
  rw [ha.finite_iff_signal hw, Profile.signal_add, Profile.coe_add]
  exact modeEnergy_add_ne_top S h f.signal.integrable g.signal.integrable
    ((ha.finite_iff_signal (width_left hw)).mp hf)
    ((ha.finite_iff_signal (width_right hw)).mp hg)

lemma HasAffineHeight.left_ne_top (ha : HasAffineHeight H (_root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.modeEnergy S h))
    (hw : (f+g).mass < w) (hfg : H w (f+g) ≠ ∞) (hg : H w g ≠ ∞) :
    H w f ≠ ∞ := by
  rw [ha.finite_iff_signal (width_left hw)]
  have hsub := modeEnergy_sub_ne_top S h (f+g).signal.integrable g.signal.integrable
    ((ha.finite_iff_signal hw).mp hfg)
    ((ha.finite_iff_signal (width_right hw)).mp hg)
  rwa [Profile.signal_add, Profile.coe_add, add_sub_cancel_right] at hsub

lemma HasAffineHeight.sub_ne_top (ha : HasAffineHeight H (_root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.modeEnergy S h))
    (hw : f.mass < w) (hf : H w f ≠ ∞) (hg : H w g ≠ ∞) (hgf : g ≤ f) :
    H w (f-g) ≠ ∞ :=
  ha.left_ne_top (g := g) (by rwa [tsub_add_cancel_of_le hgf])
    (by rwa [tsub_add_cancel_of_le hgf]) hg

private lemma sum_cube_aux {M : Type*} [AddCommMonoid M] {a b c d e f g a' b' c' d' e' f' g' : M}
    (h : a + (b+c+d) = e + f + g)
    (h' : a' + (b'+c'+d') = e' + f' + g') :
    (a+a') + ((b+b') + (c+c') + (d+d')) = (e+e') + (f+f') + (g+g') := by
  calc
    _ = (a + (b+c+d)) + (a' + (b'+c'+d')) := by ac_rfl
    _ = _ := by rw [h, h']; ac_rfl

private lemma ofReal_cube_aux {a b c d e f g : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (h : a + (b+c+d) = e + f + g) :
    ENNReal.ofReal a + (ENNReal.ofReal b + ENNReal.ofReal c + ENNReal.ofReal d) =
    ENNReal.ofReal e + ENNReal.ofReal f + ENNReal.ofReal g := by
  simp only [← ENNReal.ofReal_add hb hc, ← ENNReal.ofReal_add (add_nonneg hb hc) hd,
    ← ENNReal.ofReal_add ha (add_nonneg (add_nonneg hb hc) hd), ← ENNReal.ofReal_add he hf,
    ← ENNReal.ofReal_add (add_nonneg he hf) hg, h]

lemma HasAffineHeight.cube (ha : HasAffineHeight H (_root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.modeEnergy S h))
    (hw : (f+g+k).mass < w) :
    H w (f+g+k) + (H w f + H w g + H w k) =
    H w (f+g) + H w (f+k) + H w (g+k) := by
  have hfg := width_left hw
  have hf := width_left hfg
  have hg := width_right hfg
  have hk := width_right hw
  have hfk := width_mid hw
  have hgk := width_last hw
  rw [ha _ _ hw, ha _ _ hf, ha _ _ hg, ha _ _ hk, ha _ _ hfg, ha _ _ hfk, ha _ _ hgk]
  unfold energyHeight
  apply sum_cube_aux
  · have nn {x : Profile G} (hx : x.mass < w) :
        0 ≤ (w-x.mass) * x.moment :=
      mul_nonneg (sub_nonneg.mpr hx.le) x.moment_nonneg
    refine ofReal_cube_aux (nn hw) (nn hf) (nn hg) (nn hk) (nn hfg) (nn hfk) (nn hgk) ?_
    simp only [Profile.mass_add, Profile.moment_add]
    ring
  · simp only [Profile.signal_add, Profile.coe_add]
    exact modeEnergy_cube S h f.signal.integrable g.signal.integrable k.signal.integrable

lemma HasAffineHeight.cube_diff (ha : HasAffineHeight H (_root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.modeEnergy S h))
    (hw : (f+g+k).mass < w) (hf : H w f ≠ ∞) (hg : H w g ≠ ∞) (hk : H w k ≠ ∞) :
    (H w (f+g)).toReal + (H w (f+k)).toReal - (H w (f+g+k)).toReal - (H w f).toReal =
    (H w g).toReal + (H w k).toReal - (H w (g+k)).toReal := by
  have hfg := ha.add_ne_top (width_left hw) hf hg
  have hfk := ha.add_ne_top (width_mid hw) hf hk
  have hgk := ha.add_ne_top (width_last hw) hg hk
  have hfgk := ha.add_ne_top hw hfg hk
  have e := congrArg ENNReal.toReal (ha.cube hw)
  simp only [ENNReal.toReal_add, ENNReal.add_ne_top, hf, hg, hk, hfg, hfk, hgk, hfgk, ne_eq,
    not_false_eq_true, and_self] at e
  linear_combination -e

lemma HasAffineHeight.wave_pureJump_disjoint_add
    (ha : HasAffineHeight H (_root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.modeEnergy S h)) {W : LieWave G}
    (hc : HasWaveCost (_root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.modeEnergy S h) W) (hj : W.PureJump)
    (hw : (f+g+k).mass < w) (hf : H w f ≠ ∞) (hg : H w g ≠ ∞) (hk : H w k ≠ ∞)
    (hd : ∀ᵐ z ∂kappa G, g z * k z = 0) :
    (H w (f+g)).toReal + (H w (f+k)).toReal - (H w (f+g+k)).toReal - (H w f).toReal =
      ∫ z, corr g.signal k.signal z ∂W.Ω :=
  (ha.cube_diff hw hf hg hk).trans
    (ha.wave_pureJump_disjoint hc hj (width_last hw) hg hk hd).2.2

end OAI.NumberTheory.Langlands.ArithmeticIntersections
