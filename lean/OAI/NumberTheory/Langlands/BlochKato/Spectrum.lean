module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Prefix
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Splice
public import OAI.NumberTheory.Langlands.BlochKato.Centering

/-!
# Propagating spectra

Elementary identities from cellwise existence of affine spectral
expansions. Includes prefix splicing and a convenient whole-model
twist identity.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam Model
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {M N : F.Model} {x y : F.Generic}

namespace Section.Fam.Model

lemma SpectralOn.euler_eq {v} (h : M.SpectralOn x y v) (d) :
    (twist d M).euler x y =
      M.euler x y + polar (M.chargesOn x y) (B.D.deg d)
        - ⟪v, B.cls d⟫ + (rk y - rk x) * B.form d :=
  h d

lemma SpectralOn.center {v} (h : M.SpectralOn x y v) {d} (hd : B.D.deg d = 0) :
    (twist d M).euler x y =
      M.euler x y - ⟪v, B.cls d⟫ + (rk y - rk x) * B.form d := by
  rw [h.euler_eq, hd]
  simp [polar]

lemma SpectralOn.twisted [F.Sound] [RRAPI] {v} (h : M.SpectralOn x y v)
    (hc : F.Cell x y) (d) :
    (twist d M).SpectralOn x y (v + (rk y - rk x) • B.cls d) := by
  intro e
  rw [← twist_add,h (e+d),h d,F.rr.chargesOn_twist M hc,
    B.form_add,B.cross_eq_polar,map_add,map_add,inner_add_right,inner_add_left,
    real_inner_smul_left,real_inner_comm (B.cls d) (B.cls e)]
  simp only [polar,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end Section.Fam.Model

lemma Surface.ext_inner (hd : DenseRange B.score.vec) {v w : B.score.Space} (C : ℝ)
    (h : ∀ d, B.D.deg d = 0 → ⟪v, B.cls d⟫ - ⟪w, B.cls d⟫ ≤ C) : v = w := by
  have k (t) : ⟪v-w,t⟫ ≤ C := by
    induction t using (B.denseRange_center hd).induction_on with
    | hp => exact isClosed_le (by fun_prop) continuous_const
    | ih d => rw [inner_sub_left]; exact h d.val d.property
  by_contra ne
  have p : ‖v-w‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne))
  have a := k (((C+1)/‖v-w‖^2) • (v-w))
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq, div_mul_cancel₀ _ p] at a
  linarith

namespace Transverse

variable (F) in
structure HasSpectra : Prop extends F.AdmFacts where
  dense : DenseRange B.score.vec
  expansion {M : F.Model} (hm : M.Admissible) {x y} (hc : F.Cell x y) :
    ∃ v, M.SpectralOn x y v

namespace HasSpectra

lemma of_affine (h : F.Affine) (hd : DenseRange B.score.vec) : HasSpectra F :=
  ⟨h.toAdmFacts,hd,fun {_} hm {_ _} hc => ⟨_,h.formula hm hc⟩⟩

variable [F.Sound] [RRAPI] (h : HasSpectra F) (hm : M.Admissible)
include h hm

lemma pref (hx : F.Regular x) : M.SpectralOn ⊥ x (M.spectral x) :=
  spectral_spec (h.expansion hm (F.rr.regular_bot.cell hx bot_le))

lemma all : M.SpectralOn ⊥ ⊤ (M.spectral ⊤) := h.pref hm F.rr.regular_top

lemma shifted (d) (hx : F.Regular x) :
    (Twists.twist d M).spectral x = M.spectral x + rk x • B.cls d := by
  apply spectral_eq h.dense
  simpa only [rk_bot,sub_zero] using
    (h.pref hm hx).twisted (F.rr.regular_bot.cell hx bot_le) d

lemma formula (hc : F.Cell x y) : M.SpectralOn x y (M.spectral y - M.spectral x) := by
  obtain ⟨v,hv⟩ := h.expansion hm hc
  suffices v = M.spectral y - M.spectral x from this ▸ hv
  apply Surface.ext_inner h.dense (M.euler ⊥ x + M.euler x y - M.euler ⊥ y)
  intro d hd
  have k := (stamp_link (h.twist hm d).finite (F.rr.regular_bot.cell hc.left bot_le) hc).nonneg
  rw [← euler, ← euler, ← euler,(h.pref hm hc.left).center hd,(h.pref hm hc.right).center hd,
    hv.center hd] at k
  rw [inner_sub_left]
  linarith only [k]

lemma bot : M.spectral ⊥ = 0 := by
  apply spectral_eq h.dense
  simpa only [sub_self] using h.formula hm
    (F.rr.regular_bot.cell F.rr.regular_bot (by exact le_rfl))

variable [AxisAPI]

lemma splice [OrdinaryAPI] (hn : N.Admissible) (hle : M ≤ N) (hx : F.Regular x) :
    (M.spec N x).spectral ⊤ - M.spectral ⊤ = N.spectral x - M.spectral x := by
  apply Surface.ext_inner h.dense
    ((M.spec N x).euler ⊥ ⊤ - M.euler ⊥ ⊤ - (N.euler ⊥ x - M.euler ⊥ x))
  intro d hd
  have k := gain_spec ((Twists.twist d).monotone hle) hx
    (h.twist hm d).finite (h.twist hn d).finite
  rw [← F.ord.spec_twist] at k
  change (Twists.twist d N).euler ⊥ x - (Twists.twist d M).euler ⊥ x ≤
    (Twists.twist d (M.spec N x)).euler ⊥ ⊤ - (Twists.twist d M).euler ⊥ ⊤ at k
  rw [(h.pref hm hx).center hd,(h.pref hn hx).center hd,(h.all hm).center hd,
    (h.all (hm.spec hn hle hx)).center hd] at k
  rw [inner_sub_left,inner_sub_left]
  linarith only [k]

lemma modular (hn : N.Admissible) :
    (M ⊔ N).spectral ⊤ + (M ⊓ N).spectral ⊤ = M.spectral ⊤ + N.spectral ⊤ := by
  apply Surface.ext_inner h.dense
    ((M ⊔ N).euler ⊥ ⊤ + (M ⊓ N).euler ⊥ ⊤ - (M.euler ⊥ ⊤ + N.euler ⊥ ⊤))
  intro d hd
  have k := (stamp_join (h.twist hm d).finite (h.twist hn d).finite).nonneg
  rw [← map_sup,← map_inf, chi, chi, chi, chi,
    ← euler, ← euler, ← euler, ← euler, (h.all hm).center hd, (h.all hn).center hd,
    (h.all (h.sup hm hn)).center hd, (h.all (h.inf hm hn)).center hd] at k
  rw [inner_add_left,inner_add_left]
  linarith only [k]

variable [BasicAPI]

lemma diamond (k : M.Diamond x y) :
    M.spectral (x ⊔ y) + M.spectral (x ⊓ y) = M.spectral x + M.spectral y := by
  apply Surface.ext_inner h.dense
    (M.euler ⊥ (x ⊔ y) + M.euler ⊥ (x ⊓ y) - (M.euler ⊥ x + M.euler ⊥ y))
  intro d hd
  have p := (stamp_diamond (h.twist hm d).finite (k.twist_center hd)).nonneg
  rw [(h.pref hm k.sup).center hd, (h.pref hm k.inf).center hd,
    (h.pref hm k.left).center hd,(h.pref hm k.right).center hd] at p
  rw [inner_add_left,inner_add_left]
  linarith only [p, congrArg (· * B.form d) (Ranked.rk_sup_add_rk_inf x y)]

lemma chi_twist (d) :
    (Twists.twist d M).chi.toReal =
      M.chi.toReal + polar M.charges (B.D.deg d)
        - ⟪M.spectral ⊤, B.cls d⟫ + B.form d := by
  rw [chi, chi, h.all hm d, M.charges_all, F.basic.rk_top, rk_bot, sub_zero, one_mul]

end HasSpectra

end Transverse
end OAI.NumberTheory.Langlands.BlochKato
