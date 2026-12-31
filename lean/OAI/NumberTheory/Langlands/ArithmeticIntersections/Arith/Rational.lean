module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pricing
public import OAI.NumberTheory.Langlands.TensorSq
public import OAI.NumberTheory.Langlands.CocycleBasic
import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.TensorPP.OfCategoryInterchange
import OAI.NumberTheory.Langlands.RankedLimit
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import OAI.NumberTheory.Langlands.Sandwich
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.NumberTheory.Langlands.CocycleCalculus
import OAI.NumberTheory.Langlands.SqReverse
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor

/-! `fc:C:rational` via sandwich extraction. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac
open Bundle WireSys Meter

variable {R : Arith} [R.Ambient] [ChargeTensorAPI]
    (X : R.N)

private theorem extract (u v e : (R.ofN X).Cut)
    (d : ((R.ofN X).tensor (R.ofN X)).Cut)
    (lo : Sb.tensor u u ≤ d)
    (hi : d ≤ Sb.tensor u ⊤ ⊔ Sb.tensor ⊤ v)
    (hd : ((R.ofN X).tensor (R.ofN X)).Rational d)
    (he : (R.ofN X).Rational e)
    (gap : rk (v ⊓ e) < rk (u ⊓ e)) : (R.ofN X).Rational u := by
  let S := R.wires
  let P := S.pair X X
  have l (z : (R.ofN X).Cut) : P.left z = Sb.tensor z ⊤ :=
    (R.wires_cyl z X).trans (Sb.tensor_top ..).symm
  have r (z : (R.ofN X).Cut) : P.right z = Sb.tensor ⊤ z :=
    (R.wires_lcyl X z).trans (Sb.top_tensor ..).symm
  have lo' : P.left u ⊓ P.right u ≤ d := by
    erw [l, r, Sb.tensor_top, Sb.top_tensor, ← Sb.tensor_eq_inf]; exact lo
  let t := d ⊓ P.right e
  have ht : (R.ofN (X ⊗ₒ X)).Rational t := by
    unfold t
    erw [r]
    exact hd.inf ((R.ofN X).rational_top.tensor he)
  have h0 : P.left u ⊓ P.right (u ⊓ e) ≤ t := by
    erw [map_inf, ← inf_assoc]
    exact inf_le_inf lo' le_rfl
  have h1 : t ≤ P.left u ⊔ P.right (v ⊓ e) := by
    erw [P.band_inf]
    refine le_inf (inf_le_left.trans ?_) (inf_le_right.trans le_sup_right)
    erw [l, r]; exact hi

  let a := rk (u ⊓ e) - rk (v ⊓ e)
  have ha : 0 < a := sub_pos.mpr gap
  have pos : 0 < S.mass X := lt_of_lt_of_le
    (lt_of_le_of_lt (S.rk_nonneg (X := X) _) gap)
    (S.rk_le_mass (X := X) _)
  let M := R.ofN (X ⊗ₒ X)
  obtain ⟨c, -, hc⟩ := EReal.exists_between_coe_real
    (bot_lt_iff_ne_bot.mpr (d_ne_bot.mpr ht))
  have lb : ((c / a : ℝ) : EReal) ≤ (R.ofN X).d u := by
    refine ge_of_tendsto ((R.ofN X).degree.tendsto_neg_levy u)
      (Filter.Eventually.of_forall fun s => ?_)
    have cut := EReal.coe_le_coe_iff.mp (hc.le.trans (M.degree.le_neg_levy s t))
    refine EReal.coe_le_coe_iff.mpr ((div_le_iff₀ ha).mpr (cut.trans ?_))
    rw [neg_mul, mul_assoc, neg_le_neg_iff]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos s).le
    exact ((pricing R).fees s).sandwich (X := X) u pos _ _ _ h0 h1
  exact d_ne_bot.mp ((EReal.bot_lt_coe _).trans_le lb).ne'

variable [R.IsDense]

private theorem recover (u v : (R.ofN X).Cut)
    (d : ((R.ofN X).tensor (R.ofN X)).Cut)
    (lo : Sb.tensor u u ≤ d)
    (hi : d ≤ Sb.tensor u ⊤ ⊔ Sb.tensor ⊤ v)
    (hd : ((R.ofN X).tensor (R.ofN X)).Rational d)
    (sep : ¬ u ≤ v) : (R.ofN X).Rational u := by
  let := RankMetric.topologicalLattice (R.ofN X).Cut
  have op : IsOpen {e | rk (v ⊓ e) < rk (u ⊓ e)} := isOpen_lt
    (continuous_rk.comp (continuous_const.inf continuous_id))
    (continuous_rk.comp (continuous_const.inf continuous_id))
  have gap : rk (v ⊓ u) < rk (u ⊓ u) := by
    rw [inf_idem]
    by_contra! h
    exact sep ((eq_of_le_of_rk_ge inf_le_right h) ▸ inf_le_left)
  obtain ⟨_, ⟨w, rfl⟩, gap'⟩ := (R.ofN X).dense.exists_mem_open op ⟨_, gap⟩
  exact extract X u v _ d lo hi hd ((R.ofN X).rational_fiber w) gap'

variable {Y : R.G} {G : Type} [Group G] [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]

omit [ChargeTensorAPI] [R.IsDense] in
private theorem diagonal (u : R.wireSys.Label Y G) (g : G) :
    Sb.tensor (u.cell {g}) (u.cell {g}) ≤ u.edge.cell {1} ∧
    u.edge.cell {1} ≤ Sb.tensor (u.cell {g}) ⊤ ⊔ Sb.tensor ⊤ (u.cell {g}ᶜ) := by
  have joint := u.joint_cyl_lcyl u
  have t := (u.hasMul_cross u).read joint.left joint.right.inv
  have hg := measurableSet_singleton g
  have h1 := measurableSet_singleton (1 : G)
  have l (s) : (u.cyl Y).cell s = Sb.tensor (u.cell s) ⊤ := by
    erw [Sb.tensor_top]
    exact TensorPP.ofCategory_cyl ..
  have r (s) : (u.lcyl Y).cell s = Sb.tensor ⊤ (u.cell s) := by
    erw [Sb.top_tensor]
    exact TensorPP.ofCategory_lcyl ..
  have low : Sb.tensor (u.cell {g}) (u.cell {g}) =
      (u.cyl Y).cell {g} ⊓ (u.lcyl Y).cell {g} := by
    erw [l, r, Sb.tensor_top, Sb.top_tensor, Sb.tensor_eq_inf]
  erw [low, ← l, ← r, t.cell_eq h1, joint.left.cell_eq hg,
    joint.right.cell_eq hg, joint.right.cell_eq hg.compl,
    ← cell_inter _ (measurable_fst hg) (measurable_snd hg),
    ← cell_union _ (measurable_fst hg) (measurable_snd hg.compl)]
  constructor
  · apply cell_mono _ ((measurable_fst hg).inter (measurable_snd hg)) (t.measurable h1)
    rintro ⟨a, b⟩ ⟨(ha : a = g), (hb : b = g)⟩
    change a * b⁻¹ = 1
    rw [ha, hb, mul_inv_cancel]
  · apply cell_mono _ (t.measurable h1) ((measurable_fst hg).union (measurable_snd hg.compl))
    rintro ⟨a, b⟩ (h : a * b⁻¹ = 1)
    by_cases e : b = g
    · left; exact (mul_inv_eq_one.mp h).trans e
    · right; exact e

/-- Finite-group cocycle on a rational interval: if its edges are rational,
so are cells of every splitting. Only the identity edge cell is needed.
We take the subquotient presentation as `Sq`; rationality is on lifts. -/
public theorem rational_of_splits (q : Sq (R.ofN X).gen Y)
    (hb : (R.ofN X).Rational q.lo)
    {p : R.wireSys.Label (Y ⊗ₒ Y) G} {u : R.wireSys.Label Y G}
    (h : R.wireSys.Splits Y p u)
    (he : ((R.ofN X).tensor (R.ofN X)).Rational ((q.tensor q).pull (p.cell {1})))
    (s : Set G) : (R.ofN X).Rational (q.pull (u.cell s)) := by
  change p = u.edge at h
  subst p
  have atom (g : G) : (R.ofN X).Rational (q.pull (u.cell {g})) := by
    by_cases le : u.cell {g} ≤ u.cell ({g}ᶜ)
    · have en := inf_eq_left.mpr le
      rw [← en, ← cell_inter _ (measurableSet_singleton _) (measurableSet_singleton _).compl,
        Set.inter_compl_self, cell_empty]
      exact hb
    have sep : ¬ q.pull (u.cell {g}) ≤ q.pull (u.cell ({g}ᶜ)) :=
      (q.pull_le_pull).not.mpr le
    obtain ⟨lo, hi⟩ := diagonal u g
    refine recover X _ _ _ ?_ ?_ he sep
    · refine le_trans ?_ ((q.tensor q).pull_mono lo)
      erw [Sb.tensor_eq_inf (u.cell _) _, Sq.pull_inf,
        ← Sb.tensor_top, ← Sb.top_tensor, Sq.tensor_pull_cyl, Sq.tensor_pull_lcyl]
      exact le_inf
        ((Sb.tensor_mono le_rfl (q.pull_le_hi _)).trans le_sup_left)
        ((Sb.tensor_mono (q.pull_le_hi _) le_rfl).trans le_sup_left)
    · apply ((q.tensor q).pull_mono hi).trans
      erw [Sq.pull_sup, Sq.tensor_pull_cyl, Sq.tensor_pull_lcyl]
      exact sup_le (sup_le
          ((Sb.tensor_mono le_rfl le_top).trans le_sup_left)
          ((Sb.tensor_mono le_top (q.lo_le_pull _)).trans le_sup_right))
        (sup_le
          ((Sb.tensor_mono le_top le_rfl).trans le_sup_right)
          ((Sb.tensor_mono (q.lo_le_pull _) le_top).trans le_sup_left))
  induction s, s.toFinite using Set.Finite.induction_on with
  | empty => rw [cell_empty]; exact hb
  | @insert a s _ _ ih =>
      rw [Set.insert_eq, cell_union _ (measurableSet_singleton a) s.toFinite.measurableSet,
        q.pull_sup]
      exact (atom a).sup ih

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
