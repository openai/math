module

public import OAI.NumberTheory.Langlands.BlochKato.Convolution.Price
public import OAI.NumberTheory.Langlands.Regularize
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSupports
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutAxis
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutCylinder
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutCylSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.SoftPassive

/-!
# Pricing by corrected heights
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Convolution.Price

open ArithmeticIntersections.Packet Set
open scoped Pointwise

variable {S : Space} {g : S.Gauge} {J J₁ J₂ : Cut S → ℝ}
  {u v : Set Wire} {C : ℝ}

theorem adjust_ne_bot (g : S.Gauge) (J : Cut S → ℝ) (X : Cut S) : adjust g J X ≠ ⊥ := by
  simp [adjust, sub_eq_add_neg, EReal.add_eq_bot_iff]

theorem adjust_eq_top (g : S.Gauge) (J : Cut S → ℝ) (X : Cut S) :
    adjust g J X = ⊤ ↔ g.cut X = ⊤ := by
  rw [adjust, ← top_le_iff, EReal.le_sub_iff_add_le] <;> simp

theorem le_adjust (g : S.Gauge) (J : Cut S → ℝ) (X : Cut S) (x : ℝ) :
    (x : EReal) ≤ adjust g J X ↔ ((x + J X : ℝ) : EReal) ≤ g.cut X := by
  rw [adjust, EReal.le_sub_iff_add_le, EReal.coe_add] <;> simp

theorem Correct.zero {X} (h : Correct g J u C)
    (hx : Apart u X) (hx' : g.Flat X) :
    adjust g J X = 0 := by
  rw [adjust, h.neutral hx hx', hx']
  simp

theorem Correct.sound (h : Correct g J u C) : Sound (adjust g J) g u C where
  ne_bot := adjust_ne_bot g J
  bot := by
    rw [← Cut.axis_empty, adjust, g.cut_axis, h.axis]
    simp
  submod := h.submod
  prod X Y := by
    rw [adjust, g.cut_prod, h.prod, EReal.coe_ennreal_add, sub_eq_add_neg,
      ← EReal.coe_neg, neg_add, EReal.coe_add, EReal.coe_neg, EReal.coe_neg, add_add_add_comm]
    rfl
  local_set := h.local_set
  nonneg := h.nonneg
  neutral := h.zero
  lower {A X} ha ha' hx := by
    have hl := (le_abs_self _).trans (h.lipschitz X A)
    have hd : dist X A = X.rk - A.rk := by
      have : dist A X = _ := rdist_of_le hx
      rw [dist_comm]; exact this
    rw [h.neutral ha ha', sub_zero, hd] at hl
    rw [le_adjust]
    refine le_trans (EReal.coe_le_coe_iff.mpr ?_)
      (by rw [EReal.coe_zero]; exact EReal.coe_ennreal_nonneg _ : ((0 : ℝ) : EReal) ≤ _)
    linarith only [hl]

/-- Correcting height by paired references preserves the total-pricing
rule for a cross. -/
theorem CorrectCross.sumLaw (hc : CorrectCross g J J₁ J₂ u v)
    (h : SumLaw (fun x => g.cut x) (fun x => g.cut x) (fun x => g.cut x) ∅ ∅)
    {C₁ C₂} (h₁ : Correct g J₁ u C₁) (h₂ : Correct g J₂ v C₂) :
    SumLaw (adjust g J) (adjust g J₁) (adjust g J₂) u v := by
  intro K L A B hA hB ba bb X Y hx hy hxy hf hf'
  have hxy' : Apart ((∅ : Set Wire), A, X) ((∅ : Set Wire), B, Y) := by
    have h := hxy.symm.snd.symm.snd
    have h' := ((h.supported_left.apart (supports_self ∅)).prod h).symm
    exact ((h'.supported_left.apart (supports_self ∅)).prod h').symm
  have ha : g.cut A ≠ ⊤ := by rw [hA, g.cut_axis]; simp
  have hb : g.cut B ≠ ⊤ := by rw [hB, g.cut_axis]; simp
  rw [Ne, adjust_eq_top] at hf hf'
  have fx := EReal.coe_ennreal_eq_top_iff.not.mpr hf
  have fy := EReal.coe_ennreal_eq_top_iff.not.mpr hf'
  have e := h A B hA hB ba bb hx hy hxy' fx fy
  have h0 : J₁ A = 0 := hA.symm ▸ h₁.axis K
  have h0' : J₂ B = 0 := hB.symm ▸ h₂.axis L
  dsimp only at e
  unfold adjust
  rw [e, hc A B X Y hx hy ba bb hxy ha hb hf hf', h0, h0',
    ← EReal.coe_toReal fx (EReal.coe_ennreal_ne_bot _),
    ← EReal.coe_toReal fy (EReal.coe_ennreal_ne_bot _)]
  simp only [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
  ring

variable {I : Ivl S} {Y : Cut S}

/-- Amplifying a finite-price constraint carries its pairing exactly. -/
theorem Correct.cylinder (h : Correct g J u C)
    (bi : I.Bare) (hi : Apart u I) (hi' : g.FlatI I)
    (hy : I.Has Y) (hy' : g.cut Y ≠ ⊤)
    {P : Ivl S} (bp : P.Bare) (hp : Apart (u, I, Y) P) (hp' : g.FlatI P) :
    J (I.rect P Y P.hi) = J Y * P.rk := by
  have hi'' : J I.hi = 0 := h.neutral hi.hiK hi'.2
  have aux {X : Cut S} (hx : g.Flat X) : g.cut X ≠ ⊤ := by rw [hx]; simp
  have ha : Apart (u, I.hi, Y) ((∅ : Set Wire), P.hi, P.lo) := by
    have hd := hp.symm
    have hd' := (hd.fst.prod (hd.snd.fst.hiK.prod hd.snd.snd)).symm
    exact (hd'.supported_left.apart (supports_self ∅)).prod (hd'.hiK.prod hd'.loK)
  rw [Ivl.rect, Ivl.tensor_lo, ← sup_assoc,
    sup_eq_left.mpr (Cut.tensor_mono hy.1 le_rfl),
    h.passive _ _ _ _ hy.2 P.le bi bp ha (aux hi'.2) (aux hp'.2) hy' (aux hp'.1), hi'']
  simp [Ivl.rk]

private theorem Correct.overhead (h : Correct g J u C)
    (bi : I.Bare) (hi : Apart u I) (hi' : g.FlatI I)
    (hy : I.Has Y) {a : ℝ} (ha : a < adjust g J Y) :
    ∃ c : ℝ, ((a + c : ℝ) : EReal) < g.cut Y ∧
      ∀ ⦃P : Ivl S⦄, P.Bare → Apart (u, I, Y) P → g.FlatI P →
        J (I.rect P Y P.hi) ≤ c * P.rk := by
  by_cases hf : g.cut Y = ⊤
  · refine ⟨C * I.rk, by rw [hf, EReal.coe_ennreal_top]; exact EReal.coe_lt_top _, ?_⟩
    intro P bp hp hp'
    let K := I ⊗ᵥ P
    let Z := I.rect P Y P.hi
    have hz : K.Has Z := hy.cyl P
    have hf : J K.lo = 0 := h.neutral (hi.tensorI hp.symm.fst.symm).loK (hi'.tensor hp').1
    have hd : dist Z K.lo = K.size Z := by rw [dist_comm]; exact rdist_of_le hz.1
    have hr : K.rk = I.rk * P.rk := Ivl.rk_tensor bp hp.symm.snd.fst
    have hs := hz.size_le
    have hb := (le_abs_self _).trans (h.lipschitz Z K.lo)
    rw [hd, hf, sub_zero] at hb
    rw [mul_assoc, ← hr]
    exact hb.trans (mul_le_mul_of_nonneg_left hs h.nonneg)
  · refine ⟨J Y, ?_, fun _ bp hp hp' => (h.cylinder bi hi hi' hy hf bp hp hp').le⟩
    rw [← not_le, adjust, EReal.sub_le_iff_le_add, ← EReal.coe_add] at ha
    · exact not_le.mp ha
    all_goals simp

theorem Correct.reset_of_reset (h : Correct g J u C) {passive}
    (reset : Reset (fun x => g.cut x) g u passive) :
    Reset (adjust g J) g u passive := by
  intro I bi hi hi' Y hy a ha
  obtain ⟨c, hc, hb⟩ := h.overhead bi hi hi' hy ha
  obtain ⟨K, hK, hk⟩ := reset bi hi hi' hy _ hc
  refine ⟨K + C, add_nonneg hK h.nonneg, ?_⟩
  intro P bp hp hp' pp X hx
  rw [le_adjust]
  refine le_trans (EReal.coe_le_coe_iff.mpr ?_) (hk bp hp hp' pp hx)
  linarith only [hb bp hp hp', (le_abs_self _).trans (h.lipschitz X (I.rect P Y P.hi))]

private theorem ofReal {x : ℝ} (hx : 0 ≤ x) :
    ((ENNReal.ofReal x : ENNReal) : EReal) = x := by
  rw [EReal.coe_ennreal_ofReal, max_eq_left hx]

theorem gauge_reset (g : S.Gauge) (u) :
    Reset (fun x => g.cut x) g u g.SplitI := by
  intro I _ _ hi' Y hy a ha
  rcases le_total a 0 with ha' | ha'
  · refine ⟨0, le_rfl, ?_⟩
    intro P _ _ _ _ X _
    rw [zero_mul, sub_zero]
    exact (EReal.coe_nonpos.mpr
      (mul_nonpos_of_nonneg_of_nonpos P.rk_nonneg ha')).trans (EReal.coe_ennreal_nonneg _)
  · rw [← ofReal ha'] at ha
    obtain ⟨c, hc, h⟩ := g.cyl_reset hi'.2 hy (EReal.coe_ennreal_lt_coe_ennreal_iff.mp ha)
    refine ⟨c, hc, ?_⟩
    intro P bp hp _ pp X _
    have he := h pp bp hp.symm.snd.fst hp.symm.snd.snd X
    rw [← ENNReal.ofReal_mul P.rk_nonneg, ← EReal.coe_ennreal_le_coe_ennreal_iff,
      ofReal (mul_nonneg P.rk_nonneg ha'), EReal.coe_ennreal_add,
      ofReal (mul_nonneg hc dist_nonneg)] at he
    rw [EReal.coe_sub, EReal.sub_le_iff_le_add]
    · exact he
    · exact .inl (EReal.coe_ne_bot _)
    · exact .inl (EReal.coe_ne_top _)

/-- Reset stability for the corrected price. -/
theorem Correct.reset (h : Correct g J u C) :
    Reset (adjust g J) g u g.SplitI :=
  h.reset_of_reset (gauge_reset g u)

end OAI.NumberTheory.Langlands.BlochKato.Convolution.Price
