module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.SeamSymm
public import OAI.NumberTheory.Langlands.GField.Rgb
public import OAI.NumberTheory.Langlands.MotionArtin
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamTools

/-!
# Short seams and finite colors

`e.Sash l h b`: positive, height ≤ b in x units, support on [l,h], short.
`e.piece F σ`: cut out one color at level F. `e.MonoHue F σ`: concentrated on this color.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open TopologicalSpace
open Real (exp)

namespace Seam

variable {K : Type*} [Group K] [TopologicalSpace K]

structure Sash (e : Seam K) (l h b : ℝ) : Prop where
  nonneg : 0 ≤ e
  lo_hi : l ≤ h
  thick : 0 ≤ b
  short : h - l < Real.log 2
  le : ∀ z, e z ≤ b
  span : ∀ z, e z ≠ 0 → z.1.toAdd ∈ Set.Icc l h

namespace Sash

variable {e f : Seam K} {l h b : ℝ}

lemma compact [CompactSpace K] (he : e.Sash l h b) : HasCompactSupport e :=
  InBox.compact (T := max (-l) h) fun _ hz =>
    abs_le.mpr ⟨(neg_le.mp (le_max_left ..)).trans (he.span _ hz).1,
      (he.span _ hz).2.trans (le_max_right ..)⟩

lemma subedge (he : e.Sash l h b) (hf : 0 ≤ f) (hle : f ≤ e) : f.Sash l h b where
  nonneg := hf
  lo_hi := he.lo_hi
  thick := he.thick
  short := he.short
  le z := (hle z).trans (he.le z)
  span z hz := he.span z (ne_of_gt ((lt_of_le_of_ne (hf z) (Ne.symm hz)).trans_le (hle z)))

lemma smul (he : e.Sash l h b) {r : ℝ} (hr : 0 ≤ r) : (r • e).Sash l h (r*b) where
  nonneg := smul_nonneg hr he.nonneg
  lo_hi := he.lo_hi
  thick := mul_nonneg hr he.thick
  short := he.short
  le z := mul_le_mul_of_nonneg_left (he.le z) hr
  span z hz := he.span z (right_ne_zero_of_mul hz)

lemma mono (he : e.Sash l h b) {c : ℝ} (hb : b ≤ c) : e.Sash l h c :=
  ⟨he.nonneg, he.lo_hi, he.thick.trans hb, he.short, fun z => (he.le z).trans hb, he.span⟩

lemma flip (he : e.Sash l h b) : e.flip.Sash (-h) (-l) (exp h * b) where
  nonneg := flip_nonneg.mpr he.nonneg
  lo_hi := neg_le_neg he.lo_hi
  thick := mul_nonneg (Real.exp_pos _).le he.thick
  short := by linarith [he.short]
  le z := by
    rw [flip_apply]
    by_cases hz : e z⁻¹ = 0
    · rw [hz,mul_zero]; exact mul_nonneg (Real.exp_pos _).le he.thick
    · exact mul_le_mul (Real.exp_le_exp.mpr (he.span _ hz).2) (he.le _) (he.nonneg _)
        (Real.exp_pos _).le
  span z hz := by
    rw [flip_apply] at hz
    have hz' := he.span _ (right_ne_zero_of_mul hz)
    exact ⟨neg_le.mp hz'.2, le_neg.mp hz'.1⟩

end Sash
end Seam

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]

@[expose] def color (F : GField) : TimeGroup K →ₜ* F.G :=
  (GalCompact.artin K F).comp (ContinuousMonoidHom.snd _ _)

lemma color_apply (F : GField) (z : TimeGroup K) :
    color K F z = F.proj (TimeGroup.gal K z) := rfl

@[simp] lemma res_color {F E : GField} (h : F ≤ E) (z : TimeGroup K) :
    GField.res h (color K E z) = color K F z :=
  GField.res_proj ..

@[expose] def colorLevel (F : GField) : OpenNormalSubgroup K :=
  ⟨⟨(GalCompact.artin K F).toMonoidHom.ker,
    (isOpen_discrete {1}).preimage (GalCompact.artin K F).continuous⟩,
    MonoidHom.normal_ker _⟩

variable {K}

lemma mem_colorLevel {F : GField} {g : K} :
    g ∈ colorLevel K F ↔ GalCompact.artin K F g = 1 := Iff.rfl

namespace Seam

@[expose] def MonoHue (e : Seam K) (F : GField) (σ : F.G) : Prop :=
  ∀ z, e z ≠ 0 → color K F z = σ

variable {e f : Seam K} {F E : GField} {σ : F.G}

lemma MonoHue.res (he : e.MonoHue F σ) (h : E ≤ F) : e.MonoHue E (GField.res h σ) :=
  fun z hz => by rw [← res_color K h, he z hz]

lemma MonoHue.subedge (he : e.MonoHue F σ) (hf : 0 ≤ f) (hle : f ≤ e) :
    f.MonoHue F σ :=
  fun z hz => he z (ne_of_gt ((lt_of_le_of_ne (hf z) (Ne.symm hz)).trans_le (hle z)))

lemma MonoHue.smul (he : e.MonoHue F σ) (r : ℝ) : (r • e).MonoHue F σ :=
  fun z hz => he z (right_ne_zero_of_mul hz)

lemma MonoHue.flip (he : e.MonoHue F σ) : e.flip.MonoHue F σ⁻¹ := by
  intro z hz
  rw [flip_apply] at hz
  rw [← he z⁻¹ (right_ne_zero_of_mul hz), map_inv, inv_inv]

open Classical

private def tinted (e : Seam K) (U : Clopens (AbsGal ℚ)) (z : TimeGroup K) : ℝ :=
  if TimeGroup.gal K z ∈ U then e z else 0

private lemma across_tinted (e : Seam K) (U : Clopens (AbsGal ℚ)) (j : ℕ) :
    Across (cone 4) j (balanced (tinted e U)) (e.weight j) := by
  intro g
  by_cases h : GalCompact.gal K g ∈ U
  · have : traceAt g (balanced (tinted e U)) = traceAt g e.bal := by
      ext t
      exact congrArg (exp (t / 2) * ·) (ite_eq_left h)
    rw [this]
    exact e.bound j g
  · have : traceAt g (balanced (tinted e U)) = 0 := by
      ext t
      exact (congrArg (exp (t / 2) * ·) (ite_eq_right h)).trans (mul_zero _)
    rw [this]
    exact JetBound.zero.weaken (e.weight_nonneg j)

private lemma factors_tinted {L : OpenNormalSubgroup K} (he : e.Level L)
    (F : GField) (s : Set F.G) :
    Factors (tinted e (F.rgb s)) (L ⊓ colorLevel K F) := by
  intro t g k hk
  simp only [tinted, GField.mem_rgb, he t g k hk.1]
  change (if GalCompact.artin K F (g*k) ∈ s then _ else _) =
         (if GalCompact.artin K F g ∈ s then _ else _)
  simp [mem_colorLevel.mp hk.2]

def tint (e : Seam K) (U : Clopens (AbsGal ℚ)) : Seam K :=
  ⟨tinted e U, by
    obtain ⟨L,he⟩ := e.exists_level
    obtain ⟨F,s,rfl⟩ := (GField.eventually_rgb U).exists
    exact ⟨_,factors_tinted he F s⟩,
    fun j => ⟨_,across_tinted e U j⟩⟩

lemma tint_apply (e : Seam K) (U : Clopens (AbsGal ℚ)) (z : TimeGroup K) :
    e.tint U z = if TimeGroup.gal K z ∈ U then e z else 0 := by rfl

lemma Level.tint {L : OpenNormalSubgroup K} (he : e.Level L)
    (F : GField) (s : Set F.G) :
    (e.tint (F.rgb s)).Level (L ⊓ colorLevel K F) :=
  factors_tinted he F s

variable (U V : Clopens (AbsGal ℚ))

lemma weight_tint (e : Seam K) (j : ℕ) : (e.tint U).weight j ≤ e.weight j :=
  weight_le (across_tinted e U j)

lemma tint_mono (h : e ≤ f) : e.tint U ≤ f.tint U := by
  intro z
  rw [tint_apply, tint_apply]
  split
  · exact h _
  · exact le_rfl

lemma tint_nonneg (h : 0 ≤ e) : 0 ≤ e.tint U := by
  intro z
  rw [zero_apply, tint_apply]
  exact ite_nonneg (h _) le_rfl

lemma tint_le (h : 0 ≤ e) : e.tint U ≤ e := by
  intro z
  rw [tint_apply]
  split
  · exact le_rfl
  · exact h _

lemma tint_tint (e : Seam K) : (e.tint U).tint V = e.tint (U ⊓ V) := by
  ext z
  by_cases h : TimeGroup.gal K z ∈ V <;>
    simp [tint_apply,show ∀ x, x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V from fun _ => Iff.rfl,h]

lemma tint_compl (e : Seam K) : e.tint Uᶜ = e - e.tint U := by
  ext z
  simp only [tint_apply, show ∀ x, x ∈ Uᶜ ↔ x ∉ U from fun _ => Iff.rfl, sub_apply]
  split_ifs <;> simp

set_option backward.isDefEq.respectTransparency.types false in
lemma add_tint (e f : Seam K) : (e + f).tint U = e.tint U + f.tint U := by
  ext z
  simp only [tint_apply, add_apply]
  split <;> simp

set_option backward.isDefEq.respectTransparency.types false in
lemma smul_tint (e : Seam K) (r : ℝ) : (r • e).tint U = r • e.tint U := by
  ext z
  simp only [tint_apply, smul_apply]
  split <;> simp

variable {l h b : ℝ}

lemma Sash.tint (he : e.Sash l h b) : (e.tint U).Sash l h b :=
  he.subedge (tint_nonneg U he.nonneg) (tint_le U he.nonneg)

@[expose] def piece (e : Seam K) (F : GField) (σ : F.G) : Seam K :=
  e.tint (F.rgb {σ})

set_option backward.isDefEq.respectTransparency.types false in
lemma piece_apply (e : Seam K) (F : GField) (σ : F.G) (z : TimeGroup K) :
    e.piece F σ z = if color K F z = σ then e z else 0 := by
  simp [piece, tint_apply, color_apply]

lemma piece_mono (he : e ≤ f) (F : GField) (σ : F.G) :
    e.piece F σ ≤ f.piece F σ :=
  tint_mono _ he

lemma piece_nonneg (he : 0 ≤ e) (F : GField) (σ : F.G) :
    0 ≤ e.piece F σ :=
  tint_nonneg _ he

lemma piece_le (he : 0 ≤ e) (F : GField) (σ : F.G) :
    e.piece F σ ≤ e :=
  tint_le _ he

lemma Sash.piece (he : e.Sash l h b) (F : GField) (σ : F.G) :
    (e.piece F σ).Sash l h b :=
  he.tint _

lemma monoHue_piece (e : Seam K) (F : GField) (σ : F.G) : (e.piece F σ).MonoHue F σ := by
  intro z hz
  contrapose! hz
  simp [piece_apply, hz]

lemma MonoHue.piece_eq (he : e.MonoHue F σ) : e.piece F σ = e := by
  ext z
  rw [piece_apply]
  split
  · rfl
  · exact (not_ne_iff.mp (mt (he z) ‹_›)).symm

lemma MonoHue.le_piece (he : e.MonoHue F σ) (hle : e ≤ f) :
    e ≤ f.piece F σ :=
  he.piece_eq.ge.trans (piece_mono hle F σ)

lemma MonoHue.eq (he : e.MonoHue F σ) {τ : F.G} (ht : e.MonoHue F τ)
    (hn : e ≠ 0) : σ = τ := by
  obtain ⟨z,hz⟩ : ∃ z, e z ≠ 0 := by
    by_contra! h
    exact hn (e.ext _ h)
  rw [← he _ hz, ← ht _ hz]

lemma flip_piece (e : Seam K) (F : GField) (σ : F.G) :
    (e.piece F σ).flip = e.flip.piece F σ⁻¹ := by
  ext z
  simp [piece_apply, flip_apply, inv_eq_iff_eq_inv, mul_ite]

lemma sum_piece (e : Seam K) (F : GField) :
    ∑ σ, e.piece F σ = e := by
  ext z
  change eval z (∑ σ, e.piece F σ) = e z
  rw [map_sum]
  change ∑ σ, e.piece F σ z = e z
  simp [piece_apply]

end Seam
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
