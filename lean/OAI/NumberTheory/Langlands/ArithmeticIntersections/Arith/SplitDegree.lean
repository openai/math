module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ClosedSplit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GenForm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ExchangeSum
import OAI.NumberTheory.Langlands.RankedLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Supermodular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Degree and size of a direct summand
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac RankMetric Topology
open Filter

variable {R : Arith} {A B : R.B}

set_option backward.isDefEq.respectTransparency.types false in
lemma d_summand (i : Mor A B) (p : Mor B A) (h : i ≫ₐ p = aid _) :
    (R.asBundle B).d (R.gen.map i).range = (R.asBundle A).deg := by
  have hi : (R.asBundle A).Integral (R.asBundle B) (R.gen.map i) := ⟨i,rfl⟩
  rw [← Mor.push_top, hi.d_retract (g := R.gen.map p) ⟨p,rfl⟩ _ _, Bundle.d_top]
  rw [← AF.map_seq, h, AF.map_aid]
  rfl

lemma Projects.d_add_d {X Y} (h : R.Projects A X Y) :
    (R.asBundle A).d X + (R.asBundle A).d Y = (R.asBundle A).deg := by
  set A' := R.asBundle A
  refine le_antisymm ((A'.d_add_d_le X Y).trans ?_) ?_
  · rw [h.isCompl.sup_eq_top, h.isCompl.inf_eq_bot, A'.d_top, A'.d_bot, add_zero]
  obtain ⟨f, _, rfl, rfl⟩ := h
  have hf : A'.Integral A' (R.gen.map f) := ⟨f,rfl⟩
  have z := hf.exchange ⊤ ⊥
  rw [Mor.push_top, Mor.pull_bot, sup_bot_eq, top_inf_eq, A'.d_top, A'.d_bot, add_zero] at z
  exact z

variable [Coherent R]

theorem tendsto_split_degree {ι : Type*} {F : Filter ι}
    (X Y : ι → Sb (R.gen A)) {g : ι → ℝ}
    (h : ∀ᶠ i in F, R.Projects A (X i) (Y i))
    (deg : ∀ᶠ i in F, (R.asBundle A).d (X i) = g i)
    (small : Tendsto (rk ∘ X) F (𝓝 0)) :
    Tendsto g F (𝓝 0) := by
  have x : Tendsto X F (𝓝 ⊥) := by
    refine tendsto_iff_dist_tendsto_zero.mpr ?_
    simp only [RankMetric.dist_eq_rdist, rdist_eq, sup_bot_eq, inf_bot_eq, Sb.rk_bot,
      sub_zero]
    exact small
  have y : Tendsto Y F (𝓝 ⊤) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (small.congr' ?_)
    filter_upwards [h] with i hi
    rw [RankMetric.dist_eq_rdist, rdist_eq, sup_top_eq, inf_top_eq, Function.comp_apply]
    have v := rk_sup_add_rk_inf (X i) (Y i)
    rw [hi.isCompl.sup_eq_top, hi.isCompl.inf_eq_bot, Sb.rk_bot] at v
    linarith
  set B := R.asBundle A
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have z : B.d ⊤ < ((B.deg - a : ℝ) : EReal) := by rw [B.d_top, EReal.coe_lt_coe_iff]; linarith
    filter_upwards [y.eventually ((Coherent.usc B) _ _ z), h, deg] with i yi hi gi
    by_contra! le
    have : (g i : EReal) + B.d (Y i) < (B.deg : EReal) := by
      calc
        _ ≤ (a : EReal) + B.d (Y i) :=
          add_le_add_left (EReal.coe_le_coe_iff.mpr le) _
        _ < (a : EReal) + ((B.deg - a : ℝ) : EReal) := EReal.add_lt_add_left_coe yi a
        _ = _ := by rw [← EReal.coe_add, add_sub_cancel]
    exact this.ne (by rw [← gi]; exact hi.d_add_d)
  · have z : B.d ⊥ < (b : EReal) := by simpa [B.d_bot] using hb
    filter_upwards [x.eventually ((Coherent.usc B) _ _ z), deg] with i xi gi
    exact EReal.coe_lt_coe_iff.mp (gi ▸ xi)

omit [Coherent R]

lemma gen_summand (i : Mor A B) (p : Mor B A) (h : i ≫ₐ p = aid _) :
    (R.gen.map (p ≫ₐ i)).range = (R.gen.map i).range ∧
    rk ((R.gen.map i).range) = (R.asBundle A).rank := by
  have hi : (R.gen.map i).Monic := Mor.Monic.of_seq (g := R.gen.map p) (by
    rw [← AF.map_seq, h, AF.map_aid]
    exact (IsoA.refl _).hom_monic)
  have hp : (R.gen.map p).Epic := Mor.Epic.of_seq (f := R.gen.map i) (by
    rw [← AF.map_seq, h, AF.map_aid]
    exact (IsoA.refl _).hom_epic)
  rw [AF.map_seq]
  exact ⟨hp.range_seq _, (len R.G).rk_monic hi⟩

/-- The category of bundles is idempotent complete. -/
lemma split_idem {e : Mor A A} (h : e.Idem) :
    ∃ (B : R.B) (i : Mor B A) (p : Mor A B), i ≫ₐ p = aid _ ∧ p ≫ₐ i = e := by
  let : IsBundle (R.obj A) := (R.asBundle A).isBundle
  let f := R.obj.map e
  refine ⟨Bundle.of f.range.obj, f.range.incl, f.factor, ?_, f.factor_incl⟩
  change f.range.incl ≫ₐ f.factor = aid _
  apply f.factor_epic.cancel.mp
  apply f.range.incl_monic.cancel.mp
  rw [Mor.seq_aid, f.factor_incl, ← Mor.seq_assoc f.factor, f.factor_incl, Mor.seq_assoc,
    f.factor_incl]
  exact h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
