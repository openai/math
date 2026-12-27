module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plateau
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Nulls


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P1 P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

/-- Balanced signal ignores the Galois label. -/
def NoColor (p : Seam) : Prop := ∀ g h, p.signal g = p.signal h

/-- A label-independent family with uniformly compact support
and uniformly bounded variation. -/
structure CompactBV {I : Type} (p : I → Seam) : Prop where
  nocolor : ∀ i, NoColor (p i)
  support : ∃ R, ∀ i z, p i z ≠ 0 → |z.t| ≤ R
  variation : ∃ C, ∀ i, (p i).HasVariation C

namespace NoColor

variable {p q : Seam}

lemma iff_raw : NoColor p ↔ ∀ t g h, p ⟨t, g⟩ = p ⟨t, h⟩ := by
  simp only [NoColor, funext_iff, Profile.signal, Profile.bal, mul_right_inj' (Real.exp_ne_zero _)]
  exact ⟨fun H t g h => H g h t, fun H g h t => H t g h⟩

lemma raw (hp : NoColor p) {z z' : TimeAxis} (h : z.t = z'.t) : p z = p z' := by
  obtain ⟨t, g⟩ := z
  obtain ⟨s, g'⟩ := z'
  cases h
  exact iff_raw.mp hp ..

lemma atLevel (hp : NoColor p) (F : Level) : p.AtLevel F :=
  fun _ _ h => hp.raw (by simpa using congrArg TimeType.t h)

lemma zero : NoColor 0 := by intro g h; simp

lemma add (hp : NoColor p) (hq : NoColor q) : NoColor (p + q) := by
  intro g h
  simp [hp g h, hq g h]

lemma neg (hp : NoColor p) : NoColor (-p) := by
  intro g h
  simp [hp g h]

lemma sub (hp : NoColor p) (hq : NoColor q) : NoColor (p - q) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

lemma smul (hp : NoColor p) (c : ℝ) : NoColor (c • p) := by
  intro g h
  simp [hp g h]

lemma transpose (hp : NoColor p) : NoColor p.transpose := by
  intro g h
  simp [Profile.signal_transpose, hp g⁻¹ h⁻¹]

lemma U (hp : NoColor p) (z : TimeAxis) : NoColor (p.U z) := by
  intro g h
  simp [Profile.signal_U, hp (g * z.g⁻¹) (h * z.g⁻¹)]

lemma plateau (a b c d : ℝ) : NoColor (Seam.plateau a b c d) :=
  iff_raw.mpr (by simp)

lemma bump (x r : ℝ) : NoColor (Seam.bump x r) :=
  (plateau _ _ _ _).smul _

end NoColor

namespace CompactBV

variable {I : Type} {p q : I → Seam}

lemma short (hp : CompactBV p) (u : I → ℝ) : Seam.Short u p := by
  obtain ⟨R, hR⟩ := hp.support
  exact ⟨_, Lin.const _ _, hR⟩

lemma compact (hp : CompactBV p) (i : I) : (p i).Compact :=
  (hp.short 0).compact i

lemma const {p : Seam} (hp : NoColor p) (hc : p.Compact) :
    CompactBV (fun _ : I => p) where
  nocolor _ := hp
  support := hc.imp (fun _ h _ => h)
  variation := p.bv.exists_hasVariation.imp (fun _ h _ => h)

lemma zero : CompactBV (fun _ : I => (0 : Seam)) :=
  const .zero .zero

lemma reindex {J : Type} (hp : CompactBV p) (r : J → I) :
    CompactBV (fun j => p (r j)) where
  nocolor _ := hp.nocolor _
  support := hp.support.imp (fun _ h _ => h _)
  variation := hp.variation.imp (fun _ h _ => h _)

lemma neg (hp : CompactBV p) : CompactBV (fun i => -p i) where
  nocolor i := (hp.nocolor i).neg
  support := by simpa using hp.support
  variation := hp.variation.imp (fun _ h i => (h i).neg)

lemma add (hp : CompactBV p) (hq : CompactBV q) : CompactBV (fun i => p i + q i) where
  nocolor i := (hp.nocolor i).add (hq.nocolor i)
  support := by
    obtain ⟨R, hR⟩ := hp.support
    obtain ⟨S, hS⟩ := hq.support
    refine ⟨max R S, fun i z hz => ?_⟩
    by_cases h : p i z = 0
    · exact le_max_of_le_right (hS i z (by simpa [h] using hz))
    · exact le_max_of_le_left (hR i z h)
  variation := by
    obtain ⟨C, hC⟩ := hp.variation
    obtain ⟨D, hD⟩ := hq.variation
    exact ⟨_, fun i => (hC i).add (hD i)⟩

lemma sub (hp : CompactBV p) (hq : CompactBV q) : CompactBV (fun i => p i - q i) := by
  simp only [sub_eq_add_neg]
  exact hp.add hq.neg

lemma sum {α : Type*} {s : Finset α} {p : α → I → Seam} (hp : ∀ j ∈ s, CompactBV (p j)) :
    CompactBV (fun i => ∑ j ∈ s, p j i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using zero
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hp _ (Finset.mem_insert_self ..)).add (ih (fun k hk => hp k (by simp [hk])))

lemma smul (hp : CompactBV p) {c : I → ℝ} {C : ℝ} (hc : ∀ i, |c i| ≤ C) :
    CompactBV (fun i => c i • p i) where
  nocolor i := (hp.nocolor i).smul _
  support := hp.support.imp (fun _ h i z hz => h i z (fun he => hz (by simp [he])))
  variation := by
    obtain ⟨D, hD⟩ := hp.variation
    exact ⟨C * D, fun i => ((hD i).smul _).mono
      (mul_le_mul_of_nonneg_right (hc i) (hD i).nonneg)⟩

lemma const_smul (hp : CompactBV p) (c : ℝ) : CompactBV (fun i => c • p i) :=
  hp.smul (fun _ => le_rfl)

lemma transpose (hp : CompactBV p) : CompactBV (fun i => (p i).transpose) where
  nocolor i := (hp.nocolor i).transpose
  support := hp.support.imp (fun _ h i z hz => by
    simpa using h i z⁻¹ (by simpa using hz))
  variation := hp.variation.imp (fun _ h i => (h i).transpose)

lemma rev (hp : CompactBV p) : CompactBV (fun i => rev (p i)) := hp.transpose

lemma U (hp : CompactBV p) (z : TimeAxis) : CompactBV (fun i => (p i).U z) where
  nocolor i := (hp.nocolor i).U z
  support := by
    obtain ⟨R, hR⟩ := hp.support
    refine ⟨R + |z.t|, fun i y hy => ?_⟩
    have h := hR i (y * z⁻¹) (by simpa using hy)
    rw [← sub_add_cancel y.t z.t]
    exact (abs_add_le ..).trans (add_le_add (by simpa [sub_eq_add_neg] using h) le_rfl)
  variation := hp.variation.imp (fun _ h i => (h i).U z)

lemma plateau_variation (a b c d : ℝ) :
    VariationBound (trPlateau a b c d) Set.univ 2 := by
  have h (a b) : VariationBound (trStep a b) Set.univ 1 := by
    simpa using ((trStep.mono a b).monotoneOn Set.univ).variationBound zero_le_one
      (fun _ _ => trStep.nonneg ..) (fun _ _ => trStep.le_one ..)
  have hn (a b x) : ‖trStep a b x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (trStep.nonneg ..)]
    exact trStep.le_one ..
  rw [show (2 : ℝ) = 1 * 1 + 1 * 1 by norm_num]
  exact (h _ _).mul ((h _ _).comp_anti (φ := fun x => -x) (fun _ _ => neg_le_neg))
    zero_le_one zero_le_one (fun _ _ => hn ..) (fun _ _ => hn ..)

lemma plateau {a b c d : I → ℝ} {A D : ℝ} (ha : ∀ i, A ≤ a i) (hd : ∀ i, d i ≤ D) :
    CompactBV (fun i => Seam.plateau (a i) (b i) (c i) (d i)) where
  nocolor _ := .plateau _ _ _ _
  support := by
    refine ⟨max (-A) D, fun i z hz => ?_⟩
    obtain ⟨l, r⟩ := Seam.plateau_support hz
    exact abs_le.mpr ⟨(neg_le.mp (le_max_left ..)).trans ((ha i).trans l.le),
      (r.le.trans (hd i)).trans (le_max_right ..)⟩
  variation := ⟨_, fun i => Profile.hasVariation_of_raw
    (fun _ hz => (Seam.plateau_support hz).2.le.trans (hd i))
    (fun _ => by simp only [Seam.plateau_apply]; exact plateau_variation ..)⟩

open Real

lemma controlled (hp : CompactBV p) {u : I → ℝ}
    (h : ∀ k, ∃ C, ∀ i t, |iteratedDeriv k ((p i).signal 1) t| ≤ exp (C * (1 + |u i|))) :
    Controlled u p := by
  obtain ⟨F⟩ : Nonempty Level := inferInstance
  refine (hp.short u).controlled (a := 0) ⟨F, fun i => (hp.nocolor i).atLevel F⟩
    ⟨fun i => (p i).smooth.hasDecay (by norm_num), fun k => ?_⟩
  choose C hC using h
  obtain ⟨D, hD⟩ := ((Set.finite_Iic k).image C).bddAbove
  refine Seam.expLin_norm_of_le (((Lin.const u 1).add (Lin.refl u).abs).const_mul D).exp (fun i => ?_)
  apply decayNorm_le (exp_pos _).le
  intro l hl g t
  rw [hp.nocolor i g 1, zero_mul, exp_zero, one_mul, Real.norm_eq_abs]
  exact (hC l i t).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (hD ⟨l, hl, rfl⟩) (by positivity)))

lemma bound (hp : CompactBV p) (a : ℝ) :
    ∃ C, ∀ i, Profile.Bound a C (p i) := by
  obtain ⟨R, hR⟩ := hp.support
  obtain ⟨C, hC⟩ := hp.variation
  refine ⟨exp (|a| * R) * C, fun i z => ?_⟩
  by_cases h : p i z = 0
  · simpa [h] using mul_nonneg (exp_pos (|a| * R)).le (hC i).nonneg
  have := hR i z h
  exact mul_le_mul (exp_le_exp.mpr (mul_le_mul (le_abs_self _) this (abs_nonneg _) (abs_nonneg _)))
    ((hC i).abs_bal_le z) (abs_nonneg _) (exp_pos _).le

end CompactBV

/-- Property needed for the witnesses: label-independent and moderate decay rate one. -/
structure SingleRate {I : Type} (u : I → ℝ) (p : I → Seam) : Prop where
  nocolor : ∀ i, NoColor (p i)
  decay : Seam.CtrlDecay u p 1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM
