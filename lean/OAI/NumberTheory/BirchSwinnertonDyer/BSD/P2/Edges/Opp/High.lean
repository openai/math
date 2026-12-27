module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Slope
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Tensor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.CutGradeTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Grade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Bands

/-!
# Transporting high slopes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Edges.Opp

open H hiding Cut
open SharedCat

open MeasureTheory

variable {A : Arith} {U V : Glass A} {x y z : Cut U} {d : ℝ}

/-- Ambient quotient with slopes ≤ d. -/
structure Ceiling (d : ℝ) (z : Cut U) : Prop where
  rat : Ratl z
  slopes : SlopesGE (layer z ⊤) (-d)

/-- Grade with slopes strictly greater than d. -/
structure UpperPart (d : ℝ) (x y : Cut U) : Prop extends Band x y where
  slopes : SlopesLT (layer x y) (-d)

/-- Preimage in the ambient of the part of slopes strictly greater than d. -/
def high (x : Cut U) (d : ℝ) : Cut U :=
  du _ (betweenGE ⊥ (pr x) (-d))

/-- Part of a cut of slopes at least d. -/
def lit (b : Cut V) (d : ℝ) : Cut V :=
  du _ (betweenGT (pr b) ⊤ (-d))

/-- The integral map grade y/x → quotient by z vanishes by slope bounds. -/
lemma UpperPart.propagate (g : UpperPart d x y) (h : Ceiling d z) (i : x ≤ z) :
    y ≤ z := by
  have l := (rat_top.primal.sat_le_sat_iff g.hi.primal).mpr (show _ from bot_le)
  have u := (h.rat.primal.sat_le_sat_iff g.lo.primal).mpr i
  apply (h.rat.primal.sat_le_sat_iff g.hi.primal).mp
  exact (Subobject.gradeOfLE_eq_zero_iff l u).mp (h.slopes.hom_eq_zero g.slopes _)

private lemma highWins (x : Cut U) (d : ℝ) : Wins ⊥ (pr x) d (pr (high x d)) :=
  (hasRational_bot _).winsGE_neg _

lemma ceiling_high (x : Cut U) (d : ℝ) : Ceiling d (high x d) := by
  refine ⟨(highWins x d).rational, ?_⟩
  rw [SlopesGE,neg_neg]
  exact (highWins x d).H1_zero rat_top.primal le_rfl bot_le

lemma le_high (x : Cut U) (d : ℝ) : x ≤ high x d := (highWins x d).upper

lemma upper_high (hx : Ratl x) (d : ℝ) : UpperPart d x (high x d) := by
  let y := high x d
  have g : Band x y := ⟨hx,(highWins x d).rational,le_high ..⟩
  refine ⟨g, ?_⟩
  have e : betweenGE (pr y) (pr x) (-d) = pr y := by
    let w := g.has.winsGE_neg d
    refine le_antisymm ?_ w.lower
    have w' : Wins (pr y) (pr x) d (pr y) :=
      (highWins x d).restrict bot_le le_rfl le_rfl g.le
    have W : Wins ⊥ (pr x) d (betweenGE (pr y) (pr x) (-d)) :=
      ⟨w.rational,bot_le,w.upper,
        w.value.trans (w'.value.symm.trans (highWins x d).value)⟩
    exact W.le_GE_neg
  have := g.bundle
  rw [slopesLT_iff_ae,ae_iff]
  simp only [not_lt]
  change sigma (layer x y) (Set.Ici (-d)) = 0
  rw [← measureReal_eq_zero_iff,g.tail,e,sub_self]

lemma high_tail (hx : Ratl x) (d : ℝ) :
    (sigma (layer x ⊤)).real (Set.Ici (-d)) = cod (high x d) := by
  rw [hx.band_top.tail,cod_pr]
  change _ - size (⊥ : H.Cut U.obj) = _
  rw [size_bot,sub_zero]
  rfl

private lemma litWins (x : Cut U) (d : ℝ) : Wins (pr x) ⊤ d (pr (lit x d)) :=
  (hasRational_top _).winsGT_neg _

lemma lit_le (x : Cut U) (d : ℝ) : lit x d ≤ x := (litWins x d).lower

lemma rat_lit (x : Cut U) (d : ℝ) : Ratl (lit x d) := (litWins x d).rational

lemma lit_tail (hx : Ratl x) (d : ℝ) :
    (sigma (layer ⊥ x)).real (Set.Ioi (-d)) = size x - size (lit x d) := by
  rw [hx.band_bot.open_tail,size_pr x,size_pr (lit ..),sub_sub_sub_cancel_left]
  rfl

lemma slopes_lit (x : Cut U) (d : ℝ) : SlopesLE (layer ⊥ (lit x d)) (-d) := by
  rw [SlopesLE,neg_neg]
  exact (litWins x d).H0_zero rat_bot.primal le_top le_rfl

lemma ceiling_sat (hx : Ratl x) : Ceiling d x ↔ SlopesGE (sat (pr x) : A.C) (-d) := by
  have e : sigma (layer x ⊤) = sigma (sat (pr x) : A.C) := by
    apply sigma_eq_of_H0_eq
    intro b
    rw [hx.band_top.calls,put_top,hx.primal.H0_sat]
  have : SlopesGE (layer x ⊤) (-d) ↔ SlopesGE (sat (pr x) : A.C) (-d) := by
    rw [slopesGE_iff_ae,e,← slopesGE_iff_ae]
  exact ⟨fun h => this.mp h.slopes, fun h => ⟨hx,this.mpr h⟩⟩

lemma Free.ceiling (hx : Free x) : Ceiling 0 x := by
  have := (free_pr.mp hx).neutral
  rw [ceiling_sat hx.rat, neg_zero]
  exact (semistable_zero _).ge

variable {B : Arith} {W : Glass B} {x' y' : Cut W}

lemma Ceiling.transfer (h : Ceiling d x) (g : Ratl x') (e : put x' ⊤ = put x ⊤) :
    Ceiling d x' := by
  refine ⟨g, ?_⟩
  rw [slopesGE_iff_ae,g.band_top.sigma_eq h.rat.band_top e,← slopesGE_iff_ae]
  exact h.slopes

lemma UpperPart.transfer (h : UpperPart d x y) (g : Band x' y') (e : put x' y' = put x y) :
    UpperPart d x' y' := by
  refine ⟨g, ?_⟩
  have := h.toBand.bundle
  have := g.bundle
  rw [slopesLT_iff_ae,g.sigma_eq h.toBand e,← slopesLT_iff_ae]
  exact h.slopes

lemma Ceiling.pre (f : Drop V U) (h : Ceiling d x) : Ceiling d (pre f x) :=
  h.transfer (h.rat.pre f) (by simpa using put_pre f (x := x) rat_top le_top)

/-- Rectangle cost formula, from the grade tensor formula. -/
lemma cost_rect {y : Cut V} (hx : Ratl x) (hy : Ratl y) :
    cost (x ⊠ y) = cost x * size y + size x * cost y := by
  let e : layer (x ⊠ ⊥) (x ⊠ y) ≅ layer ⊥ x ⊗ layer ⊥ y :=
    cutGradeRightSupIso hx.primal hy.primal rat_bot.primal le_top
  have g := deg_iso e
  have := hx.band_bot.bundle
  have := hy.band_bot.bundle
  rw [rect_bot, (hx.rect hy).band_bot.degree, deg_tensor, hx.band_bot.degree,
    hx.band_bot.mass_eq, hy.band_bot.degree, hy.band_bot.mass_eq] at g
  simpa [mul_comm, add_comm] using g

section
variable [TensorSlope A] {b : Cut V}

lemma Ceiling.plus (h : Ceiling d x) (hb : Free b) : Ceiling d (x ⊞ₑ b) := by
  refine ⟨h.rat.plus hb.rat, ?_⟩
  have := h.rat.band_top.bundle
  have := hb.rat.band_top.bundle
  have g := h.slopes.tensor hb.ceiling.slopes
  rw [neg_zero,add_zero] at g
  rw [← top_plus (U := U) b]
  let e : layer (x ⊞ₑ b) (⊤ ⊞ₑ b) ≅ layer x ⊤ ⊗ layer b ⊤ :=
    cutGradeLeftIso rat_top.primal h.rat.primal bot_le hb.rat.primal
  exact g.of_epi e.inv

lemma Ceiling.plus' (h : Ceiling d x) (hb : Free b) : Ceiling d (b ⊞ₑ x) :=
  swap_plus x b ▸ ((h.plus hb).pre (swapDrop U V))

lemma Free.extend_rect {D : Cut (V ⧓ U)} (hD : Free D)
    (hx : Ratl x) (hi : b ⊠ x ≤ D) (d : ℝ) :
    (lit b (-d)) ⊠ (high x d) ≤ D := by
  let a := lit b (-d)
  let ha : Ratl a := rat_lit ..
  let y := high x d
  have g : UpperPart d x y := upper_high hx d
  have := g.toBand.bundle
  have := ha.band_bot.bundle
  have strong : UpperPart 0 (a ⊠ x) (a ⊠ y) := by
    refine ⟨⟨ha.rect hx, ha.rect g.hi, rect_mono le_rfl g.le⟩, ?_⟩
    have hl : SlopesLE (layer ⊥ a) (- -d) := slopes_lit ..
    have ht := hl.tensor_lt g.slopes
    rw [neg_neg,add_neg_cancel] at ht
    rw [neg_zero]
    let e : layer (a ⊠ x) (a ⊠ y) ≅ layer ⊥ a ⊗ layer x y :=
      cutGradeRightSupIso ha.primal g.hi.primal g.lo.primal g.le
    exact ht.of_mono e.hom
  exact strong.propagate hD.ceiling ((rect_mono (lit_le ..) le_rfl).trans hi)

end

private lemma markov (X : A.C) [Bundle X] (s r : ℝ) {J : Set ℝ} (h : MeasurableSet J)
    (e : ∀ t ∈ J, r ≤ |t-s|) :
    (sigma X).real J * r ≤ deviation X s := by
  rw [deviation_eq_integral, ← smul_eq_mul, ← integral_indicator_const r h]
  exact integral_mono ((integrable_const _).indicator h) (integrable_sigma_abs ..)
    (Set.indicator_le' e (fun _ _ => abs_nonneg _))

lemma lit_markov (hx : Ratl x) (s d : ℝ) :
    (size x - size (lit x (-d))) * (d-s) ≤ deviation (layer ⊥ x) s := by
  have := hx.band_bot.bundle
  rw [← lit_tail hx,neg_neg]
  exact markov _ _ _ measurableSet_Ioi fun _ ht =>
    (sub_le_sub_right (le_of_lt ht) _).trans (le_abs_self _)

lemma high_markov (hx : Ratl x) (s d : ℝ) (zero : put x ⊤ s = 0) :
    (size (high x d) - size x) * (d-s) ≤ cost x - s * cod x := by
  let g := hx.band_top
  have := g.bundle
  have hi : Integrable (fun t => -t) (sigma (layer x ⊤)) := (integrable_sigma _).neg
  have ae : ∀ᵐ t ∂sigma (layer x ⊤), t ≤ -s := by
    rwa [← slopesLE_iff_ae,SlopesLE,neg_neg,g.calls]
  have : (sigma (layer x ⊤)).real (Set.Iio (-d)) * (d-s) ≤
      ∫ t, -t-s ∂sigma (layer x ⊤) := by
    rw [← smul_eq_mul, ← integral_indicator_const (d-s) measurableSet_Iio]
    refine integral_mono_ae ((integrable_const _).indicator measurableSet_Iio)
      (hi.sub (integrable_const _)) ?_
    filter_upwards [ae] with t ht
    by_cases i : t ∈ Set.Iio (-d)
    · rw [Set.indicator_of_mem i]
      exact sub_le_sub_right (le_neg.mpr i.le) _
    · rw [Set.indicator_of_notMem i]
      linarith only [ht]
  rw [sigma_Iio, ← sigma_Ici, high_tail hx, integral_sub hi
      (integrable_const _), integral_neg, ← deg_eq_integral, integral_const,sigma_univ,
      g.mass_eq,top_dirDist,g.degree,cost_top,zero_sub,neg_neg,smul_eq_mul,mul_comm _ s] at this
  simpa only [cod,sub_sub_sub_cancel_left] using this

end BSD.P2.Edges.Opp

end OAI.NumberTheory.BirchSwinnertonDyer
