module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Soft


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
open scoped ENNReal

namespace BSD.P3.Vol

/-- Rank, for a category where finite rank implies control on
how operator costs increase as the radius shrinks. -/
class ShrinkRank (C : Type*) [Category C] [Preadditive C] [CostCat C] where
  rk {X Y : C} (f : X ⟶ Y) : ℝ≥0∞
  zero {X Y : C} : rk (0 : X ⟶ Y) = 0
  add_le {X Y : C} (f g : X ⟶ Y) : rk (f+g) ≤ rk f + rk g
  comp_left {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : rk (f ≫ g) ≤ rk f
  comp_right {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : rk (f ≫ g) ≤ rk g
  shrink {X Y : C} (f : X ⟶ Y) (t : ℝ) {δ : ℝ} (h : 0 ≤ δ) :
    ocost f t ≤ ocost f (t+δ) + rk f * ENNReal.ofReal (1+δ)

variable {C : Type*} [Category C] [Preadditive C] [CostCat C] [ShrinkRank C]

attribute [simp] ShrinkRank.zero

namespace ShrinkRank

variable {X Y : C}

theorem sum_le {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    rk (∑ i ∈ s, f i) ≤ ∑ i ∈ s, rk (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h]
    exact (add_le ..).trans (add_le_add le_rfl ih)

end ShrinkRank

end BSD.P3.Vol
namespace BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C]

/-- Prefix approximants for outputs with log precision `|t|`. -/
structure RankDeck (Y : C) where
  cut : ℝ → (Y ⟶ Y)
  zero : cut 0 = 0

attribute [simp] RankDeck.zero

def RankDeck.tail {Y : C} (D : RankDeck Y) (t : ℝ) : Y ⟶ Y := 𝟙 _ - D.cut t
@[simp] lemma RankDeck.tail_zero {Y : C} (D : RankDeck Y) : D.tail 0 = 𝟙 _ := by simp [RankDeck.tail]

variable [CostCat C] [ShrinkRank C]
open ShrinkRank (rk)
variable {ι : Type*} {X Y Z : ι → C} {u v w : ι → ℝ} {D : ∀ i, RankDeck (Y i)}

def LightCuts (u : ι → ℝ) (D : ∀ i, RankDeck (Y i)) : Prop :=
  ∃ P : Growth, ∀ i t, rk ((D i).cut t) ≤ ENNReal.ofReal (P (|u i| + |t|))

namespace LightCuts
theorem reindex (h : LightCuts u D) {κ : Type*} (r : κ → ι) :
    LightCuts (fun j => u (r j)) (fun j => D (r j)) :=
  let ⟨P,hP⟩ := h; ⟨P, fun _ => hP _⟩

theorem mono (h : LightCuts u D) (hu : Poly v u) : LightCuts v D := by
  obtain ⟨P,hP⟩ := h
  obtain ⟨Q,hQ⟩ := hu
  refine ⟨P.comp (Q + Growth.id), fun i t => (hP i t).trans
    (ENNReal.ofReal_le_ofReal (P.mono ?_))⟩
  exact add_le_add ((hQ i).trans (Q.mono (by simp)))
    (le_trans (by simp) (le_max_right ..))

end LightCuts

/-- Strong weight estimate: approximability on the weight scale
by polynomial-rank prefix truncation. At `t = 0`, the ordinary
weight estimate itself. -/
structure Strong (u w : ι → ℝ) (D : ∀ i, RankDeck (Y i)) (f : ∀ i, X i ⟶ Y i) : Prop where
  light : LightCuts u D
  tails : Weight (fun p : ι × ℝ => u p.1) (fun p => w p.1 - |p.2|)
    (fun p => f p.1 ≫ (D p.1).tail p.2)

namespace Strong

variable {w' : ι → ℝ} {f f' : ∀ i, X i ⟶ Y i}

theorem weight (h : Strong u w D f) : Weight u w f := by
  simpa using h.tails.reindex (fun i => (i,0))

theorem reindex (h : Strong u w D f) {κ : Type*} (r : κ → ι) :
    Strong (fun j => u (r j)) (fun j => w (r j)) (fun j => D (r j)) (fun j => f (r j)) :=
  ⟨h.light.reindex r, h.tails.reindex (fun p : κ × ℝ => (r p.1,p.2))⟩

theorem congr (h : Strong u w D f) (hf : ∀ i, f i = f' i) : Strong u w D f' :=
  funext hf ▸ h

theorem mono (h : Strong u w D f) (hu : Poly v u) : Strong v w D f :=
  ⟨h.light.mono hu, h.tails.mono (hu.comp Prod.fst)⟩

theorem of_le_add (h : Strong u w D f) {p : ι → ℝ} (hp : Poly u p)
    (hw : ∀ i, w i ≤ w' i + p i) : Strong u w' D f :=
  ⟨h.light, h.tails.of_le_add (hp.comp Prod.fst) (fun i => by linarith [hw i.1])⟩

theorem of_le (h : Strong u w D f) (hw : ∀ i, w i ≤ w' i) : Strong u w' D f :=
  h.of_le_add (Poly.const _ 0) (by simpa using hw)

theorem zero (h : LightCuts u D) : Strong u w D (fun i => (0 : X i ⟶ Y i)) :=
  ⟨h, by simp only [Limits.zero_comp]; exact ScaledWeight.zero⟩

theorem neg (h : Strong u w D f) : Strong u w D (fun i => -f i) :=
  ⟨h.light, h.tails.neg.congr (by simp)⟩

theorem add (h : Strong u w D f) (h' : Strong u w D f') :
    Strong u w D (fun i => f i + f' i) :=
  ⟨h.light, (h.tails.add h'.tails).congr (by simp)⟩

theorem sub (h : Strong u w D f) (h' : Strong u w D f') :
    Strong u w D (fun i => f i - f' i) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem weight_zero_comp (h : Strong u w D f) {g : ∀ i, Z i ⟶ X i}
    (hg : Weight u (fun _ => 0) g) : Strong u w D (fun i => g i ≫ f i) :=
  ⟨h.light, by simpa using (hg.reindex Prod.fst).comp h.tails⟩

theorem pass (h : Strong u w D f) {E : ∀ i, RankDeck (Z i)} (e : LightCuts u E)
    {g : ∀ i, Y i ⟶ Z i} {a : ∀ i, X i ⟶ Z i}
    (hg : Weight u (fun _ => 0) g)
    (ha : ∀ i t, f i ≫ (D i).tail t ≫ g i = a i ≫ (E i).tail t) :
    Strong u w E a := by
  refine ⟨e, ?_⟩
  simpa [ha] using h.tails.comp (hg.reindex Prod.fst)

theorem push (h : Strong u w D f) {E : ∀ i, RankDeck (Z i)} (e : LightCuts u E)
    {g : ∀ i, Y i ⟶ Z i}
    (hg : Weight u (fun _ => 0) g)
    (he : ∀ i t, (D i).cut t ≫ g i = g i ≫ (E i).cut t) :
    Strong u w E (fun i => f i ≫ g i) :=
  h.pass e hg (by simp [RankDeck.tail, he])

section linear
variable {𝕜 : Type*} [RCLike 𝕜] [Linear 𝕜 C] [CostLinear 𝕜 C]
  {a : ι → 𝕜}

theorem smul (h : Strong u w D f) (ha : ∀ i, ‖a i‖ ≤ Real.exp (w' i)) :
    Strong u (fun i => w' i + w i) D (fun i => a i • f i) := by
  refine ⟨h.light, ?_⟩
  simpa [add_sub_assoc] using h.tails.smul (b := fun i => w' i.1) (a := fun i => a i.1) (fun i => ha i.1)

theorem smul_moderate (h : Strong u w D f) (ha : Moderate u (fun i => ‖a i‖)) :
    Strong u w D (fun i => a i • f i) := by
  refine (h.smul ?_).of_le_add ha.ell (fun _ => (add_comm ..).le)
  intro i
  rw [exp_ell, abs_norm]
  exact le_add_of_nonneg_left zero_le_one

end linear

/-- Polynomial rank approximants, with baseline radius and residual radius
at cost at most one. -/
theorem approximate (h : Strong u w D f) :
    ∃ P Q : Growth, ∀ i, ∀ t : ℝ, 0 ≤ t →
      ∃ a : X i ⟶ Y i,
        rk a ≤ ENNReal.ofReal (P (|u i| + t)) ∧
        ocost (f i - a) (w i - t - 1) ≤ 1 ∧
        ocost a (w i + Q |u i|) ≤ 1 := by
  obtain ⟨P,hP⟩ := h.light
  let g i t := f i ≫ (D i).cut t
  have hg : Weight (fun p : ι × ℝ => u p.1) (fun p => w p.1 - |p.2|)
      (fun p => f p.1 - g p.1 p.2) := by simpa [g,RankDeck.tail] using h.tails
  have hg' : Weight (fun p : ι × ℝ => u p.1) (fun p => w p.1)
      (fun p => g p.1 p.2) := by
    refine ((h.weight.reindex Prod.fst).sub (hg.of_le ?_)).congr (fun _ => sub_sub_cancel ..)
    intro p
    simp
  obtain ⟨Q,hQ⟩ := weight_iff.mp hg'
  obtain ⟨R,hR⟩ := weight_iff.mp hg
  have he : ENNReal.ofReal (Real.exp (-1)) ≤ 1 :=
    ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  refine ⟨P.comp (Growth.id + 1 + R.comp (Growth.id + 1)),
    Q.comp (Growth.id + 1), fun i t ht => ?_⟩
  let d := t + 1 + R (|u i|+1)
  have hd : |d| = d := abs_of_nonneg (by unfold d; positivity)
  refine ⟨g i d, ((ShrinkRank.comp_right ..).trans (hP i d)).trans (ENNReal.ofReal_le_ofReal (P.mono ?_)), ?_, ?_⟩
  · rw [hd,Growth.add_apply,Growth.add_apply,Growth.comp_apply,Growth.add_apply,
      Growth.id_apply,Growth.one_apply,max_eq_right (by positivity)]
    unfold d
    rw [← add_assoc]
    exact add_le_add (add_assoc ..).symm.le (R.mono (by simp [ht]))
  · rw [show w i - t - 1 = w i - |d| + R (|u i|+1) by rw [hd]; unfold d; ring]
    exact (hR (i,d) 1 le_rfl).trans he
  · rw [Growth.comp_apply,Growth.add_apply,Growth.id_apply,Growth.one_apply,
      max_eq_right (abs_nonneg _)]
    exact (hQ (i,d) 1 le_rfl).trans he

theorem soft (h : Strong u w D f) : Soft u w f where
  weight := h.weight
  bound := by
    obtain ⟨P,Q,hQ⟩ := h.approximate
    refine ⟨1 + (1 + P * (1 + (Growth.id + 1 + Q))), fun i t ht => ?_⟩
    obtain ⟨a,hr,he,ha⟩ := hQ i t ht
    let x := |u i|+t
    have hx : 0 ≤ x := by unfold x; positivity
    let d := x+1+Q x
    have hd : 0 ≤ d := by unfold d; positivity
    rw [Growth.add_apply,Growth.add_apply,Growth.mul_apply,Growth.add_apply,
      Growth.add_apply,Growth.add_apply,Growth.one_apply,Growth.id_apply,max_eq_right hx]
    change _ ≤ ENNReal.ofReal (1+(1+P x * (1+d)))
    rw [← sub_add_cancel (f i) a, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_one]
    refine (ocost_add _ _ (t := w i-t-1) ?_).trans (add_le_add he
      ((ShrinkRank.shrink _ _ hd).trans (add_le_add ?_ ?_)))
    · rw [← mul_two]
      have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      refine le_trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) ?_
      rw [← Real.exp_add,sub_add_cancel]
    · exact (ocost_mono _ (by
        have : Q |u i| ≤ Q x := Q.mono (le_add_of_nonneg_right ht)
        unfold d
        linarith [show t ≤ x from le_add_of_nonneg_left (abs_nonneg _)]
        )).trans ha
    · rw [ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_left hr _

theorem cases (p : ι → Prop)
    (h : Strong (fun i : Subtype p => u i) (fun i => w i) (fun i => D i) (fun i => f i))
    (h' : Strong (fun i : {i // ¬p i} => u i) (fun i => w i) (fun i => D i) (fun i => f i)) :
    Strong u w D f where
  light := by
    obtain ⟨P,hP⟩ := h.light
    obtain ⟨Q,hQ⟩ := h'.light
    refine ⟨P+Q, fun i t => ?_⟩
    rw [Growth.add_apply]
    by_cases e : p i
    · exact (hP ⟨i,e⟩ t).trans (ENNReal.ofReal_le_ofReal (by simp; positivity))
    · exact (hQ ⟨i,e⟩ t).trans (ENNReal.ofReal_le_ofReal (by simp; positivity))
  tails := by
    apply ScaledWeight.cases (fun it => p it.1)
    · exact h.tails.reindex (fun it : {it : ι × ℝ // p it.1} =>
        (⟨it.val.1,it.property⟩, it.val.2))
    · exact h'.tails.reindex (fun it : {it : ι × ℝ // ¬p it.1} =>
        (⟨it.val.1,it.property⟩, it.val.2))

end Strong
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
