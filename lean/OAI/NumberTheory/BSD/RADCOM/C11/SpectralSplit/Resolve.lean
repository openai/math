module
public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Split
import OAI.NumberTheory.BSD.RADCOM.C11.SpectralSplit.Quartet
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Restrict
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Tail
import OAI.NumberTheory.BSD.RADCOM.C06.Split.LabelCuts
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.SlopeTail

/-!
# Resolution by a scalar label

For a clean valuation in a sheet, the greatest optimizers constitute
the closed upper tails of a label splitting every flat. Use the projectors
from complementary cuts and the expected scalar law. On restriction to
any flat, the label still has slope law by optimizer compatibility.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Split

open Sheet Sheet.Ob Sheet.Arr OAI.NumberTheory.HeckeWeil.AR Set MeasureTheory

namespace Sparkling

variable {C : Sheet} [C.Length] [C.Complete] {W : C.Ob}
    {b : Deg W.Lat ℝ} (h : Sparkling b)

private def p (b : Deg W.Lat ℝ) (t : ℝ) : W.End :=
  ⟨W.project (b.hi t) ((twist b false).lo (-t)), by wt⟩

include h

private lemma p_spec (t : ℝ) : (p b t).arr.ProjOn W (b.hi t) ∧
    (p b t).arr.ker = (twist b false).lo (-t) := by
  have hd : Disjoint (b.hi t).val ((twist b false).lo (-t)).val :=
    disjoint_iff.mpr (congrArg Subtype.val (h.disjoint t))
  have hs : (b.hi t).val ⊔ ((twist b false).lo (-t)).val = W.full :=
    congrArg Subtype.val (h.sup_top t)
  exact ⟨projOn_project hd hs, ker_project hd hs⟩

private lemma p_mul (s t : ℝ) : p b s * p b t = p b (max s t) := by
  rcases le_total s t with l|l
  · rw [max_eq_right l]
    exact Hom.ext ((h.p_spec s).1.absorb (h.p_spec t).1 (h.full.antitone_hi l))
  · rw [max_eq_left l]
    apply Hom.ext
    refine ((h.p_spec t).1.eq_comp_iff (p b s).on.src).mpr ?_
    rw [(h.p_spec t).2, (h.p_spec s).2]
    exact (h.full_twist false).antitone_lo (neg_le_neg l)

omit h in
private lemma gen : MeasurableSpace.generateFrom (range (Ici (α := ℝ))) =
    (inferInstance : MeasurableSpace ℝ) := (borel_eq_generateFrom_Ici ℝ).symm

private lemma exists_label :
    ∃ J : Label W.End ℝ, J.law = b.slope.μ ∧ ∀ t, J.event (Ici t) = p b t := by
  refine Label.exists_of_pi Ici gen (p b)
    (fun t => by rw [IsIdempotentElem, h.p_mul, max_self])
    (fun s t _ => (h.p_mul s t).trans
      ((congrArg (p b) (max_comm s t)).trans (h.p_mul t s).symm))
    (fun s t => ⟨_, Ici_inter_Ici.symm, (h.p_mul s t).symm⟩) b.slope.μ ?_ ?_
  · rw [Hom.rr_one, show W.rk = b.slope.μ.real univ from h.full.mass.symm,
      Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · intro t
    have hr : rr (p b t) = len (b.hi t) := by
      rw [Hom.rr_eq]
      exact congrArg len (h.p_spec t).1.im
    rw [hr, ← h.full.Ici t, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

section Label

variable {J : Label W.End ℝ} (hp : ∀ t, J.event (Ici t) = p b t)
include hp

private lemma tail (t : ℝ) : J.cut (Ici t) = (b.hi t).val := by
  rw [Label.cut, Label.proj, hp, (h.p_spec t).1.im]

private lemma event (E : Set ℝ) :
    ∃ x : W.Lat, x.val = J.cut E ∧ b.Reg x := by
  have hj : J.cut E ∈ Subtype.val '' {x | b.Reg x} := by
    refine J.cut_induction gen (· ∈ Subtype.val '' {x | b.Reg x})
      (isClosed_Iic.isClosedEmbedding_subtypeVal.isClosedMap _ h.closed) ?_ ?_
      ⟨⊥, h.full.bot, rfl⟩ ⟨⊤, h.full.top, rfl⟩ ?_ E
    · rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      exact ⟨x ⊔ y, h.full.sup hx hy, rfl⟩
    · rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      exact ⟨x ⊓ y, h.full.inf hx hy, rfl⟩
    · rintro _ ⟨t, rfl⟩
      rw [h.tail hp, ← J.ker_proj measurableSet_Ici, Label.proj, hp, (h.p_spec t).2]
      exact ⟨⟨_, h.full.hi_reg t, rfl⟩, ⟨_, (h.full_twist false).lo_reg _, rfl⟩⟩
  obtain ⟨x, hx, he⟩ := hj
  exact ⟨x, he, hx⟩

private lemma stable {x : W.Lat} (hx : b.Reg x) : J.Stable x := by
  refine Label.stable_of_generateFrom gen x.property ?_
  rintro _ ⟨t, rfl⟩
  rw [Label.proj, hp, (h.p_spec t).1.stable_iff x.property, (h.p_spec t).1.im,
    (h.p_spec t).2]
  exact congrArg Subtype.val (h.cover t hx)

private lemma integral [C.Ab] {x : W.Lat} (hx : b.Reg x) :
    b.deg x = ∫ y, y ∂(J.sub x).law := by
  have : Fact (⊥ ≤ x) := ⟨bot_le⟩
  let d := b.interval ⊥ x
  have g : d.Full := h.full.full_interval h.full.bot hx
  have hm : (J.sub x).law = d.slope.μ := by
    apply Measure.ext_of_Ici
    intro t
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change (J.sub x).law.real (Ici t) = d.slope.μ.real (Ici t)
    rw [Label.law_sub_real (h.stable hp hx) measurableSet_Ici, h.tail hp, g.Ici]
    change len (x ⊓ b.hi t) = len (d.hi t).val - len (⊥ : W.Lat)
    rw [len_bot, sub_zero, show (d.hi t).val = _ from h.sub_hi hx t]
  rw [hm]
  change _ = d.slope.moment
  rw [g.moment]
  change b.deg x = b.deg x - b.deg ⊥
  rw [h.full.deg_bot, sub_zero]

end Label

lemma resolve [C.Ab] : ∃ J, Resolution b J := by
  obtain ⟨J, hm, hp⟩ := h.exists_label
  refine ⟨J, ?_, h.event hp, h.stable hp, h.integral hp⟩
  rw [hm]
  exact b.slope.integrable

end Sparkling

public theorem solution : Theorem :=
  ⟨fun h hf => (h.sparkling hf).resolve⟩

end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Split
