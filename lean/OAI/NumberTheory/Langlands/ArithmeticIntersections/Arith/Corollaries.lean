module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentForm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormScales
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Twist
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMoveDegree
import OAI.NumberTheory.Langlands.SimpleUnit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Corollaries of form descent

* Paper 1 `uni:v-lattice`, phrased for forms between any two bounds.
* Paper 2 `fc:O7:descent`: balanced modification of a positive-rank
  neutral bundle is the action of a line. Line invertibility.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac ENNReal

variable {R : Arith} {X Y : R.G}

namespace DescendsForms

variable (d : DescendsForms R)
include d

theorem interval [FormScales R] (B : R.Bundle) (h : B.Neutral) (p : 0 < B.rank)
    (M N : Form X) (L : Form (X ⊗ₒ B.gen))
    (lo : M.tensor B.form ≤ L) (hi : L ≤ N.tensor B.form)
    (bal : ReplicaForm B.form L) :
    ∃! K, M ≤ K ∧ K ≤ N ∧ K.tensor B.form = L := by
  have f : edist L (N.rep.form.tensor B.form) < ∞ := by
    rw [N.form_rep]
    exact Form.edist_lt_of_le hi
  obtain ⟨K,_,rfl⟩ := d N.rep B h p L f bal
  exact ⟨K, ⟨(Form.le_tRight_iff p ..).mp lo, (Form.le_tRight_iff p ..).mp hi, rfl⟩,
    fun _ e => (Form.eq_tRight_iff p ..).mp e.2.2⟩

omit d in
private theorem undo (M : Form X) (N : Form Y) (e : IsoA X Y)
    (h : M.reframe e = N) : N.reframe e.symm = M := by
  obtain ⟨f,g⟩ := (Form.reframe_eq_iff ..).mp h
  exact (Form.reframe_eq_iff ..).mpr ⟨g,f⟩

theorem line (M : R.Bundle) (h : M.Neutral) (p : 0 < M.rank)
    (N : Form M.gen) (near : edist N M.form < ∞)
    (agree : M.form.tensor N = N.tensor M.form) :
    ∃ L : R.UnitForm, edist L 0 < ∞ ∧ L +ᵥ M.form = N := by
  have old := undo _ _ _ M.form.reframe_tLUnit
  have fin : edist (N.reframe (tLUnit _).symm) (R.unit.form.tensor M.form) < ∞ := by
    rw [← old, Form.edist_reframe]
    exact near
  have bal : ReplicaForm M.form (N.reframe (tLUnit _).symm) := by
    let e := (tLUnit M.gen).symm.tensor (.refl M.gen)
    have eqn : e.trans (spectatorSwap _ _ _) = (tBraid _ _).trans e := by
      unfold e spectatorSwap
      strings
    rw [ReplicaForm, Form.tensor_reframe_left, ← Form.reframe_trans]
    erw [eqn, Form.reframe_trans, Form.reframe_tBraid, agree]
  obtain ⟨L,f,g⟩ := d R.unit M h p _ fin bal
  exact ⟨L,f,undo _ _ _ g.symm⟩

end DescendsForms

/-- All lines invertible: unit forms at finite distance are units of the
tensor-additive monoid, with inverse also at finite distance. -/
class LinesInvertible (R : Arith) : Prop where
  inverse (L : R.UnitForm) : edist L 0 < ∞ → ∃ K, edist K 0 < ∞ ∧ L + K = 0

theorem LinesInvertible.twist [LinesInvertible R]
    (L : R.UnitForm) (h : edist L 0 < ∞) : ∃ D : R.Twist, D.form = L := by
  obtain ⟨K,_,t⟩ := LinesInvertible.inverse L h
  exact ⟨⟨L,K,t⟩,rfl⟩

private theorem neutral (L : R.UnitForm) (e : L.deg = 0) : L.rep.Neutral := by
  refine ⟨e, fun X => ?_⟩
  rw [← X.range_incl]
  by_cases h : X.incl = 0
  · rw [h, Mor.range_zero, Bundle.d_bot]
  rw [(Mor.epic_to_tUnit h).range, Bundle.d_top, show L.rep.deg = 0 from e, EReal.coe_zero]

variable [FormScales R]

private theorem translate (L M N : R.UnitForm) :
    edist (L + M) (L + N) = edist M N := by
  change edist ((L.tensor M).reframe (tLUnit _)) ((L.tensor N).reframe _) = _
  rw [Form.edist_reframe, Form.edist_tLeft_scale, R.rank_unit, ENNReal.ofReal_one, one_mul]

theorem DescendsForms.lines (d : DescendsForms R) (v : R.Place) :
    LinesInvertible R := by
  constructor
  intro L near
  let a := -L.deg / v.weight
  let s := v.path a
  let M := (s + L).rep
  have m : M.Neutral := by
    apply neutral
    change (L.shift v a).deg = 0
    rw [Form.deg_shift, R.rank_unit, mul_one, mul_div_cancel₀ _ v.weight_pos.ne', add_neg_cancel]
  have pos : 0 < M.rank := zero_lt_one.trans_eq R.rank_unit.symm
  have e : M.form = s + L := Form.form_rep _
  have fin : edist (s + 0) M.form < ∞ := by rw [e, translate, edist_comm]; exact near
  have bal : M.form.tensor (s + 0) = (s + 0).tensor M.form := by
    apply (Form.isometry_reframe (tLUnit (tUnit R.G))).injective
    exact @add_comm R.UnitForm _ (M.form : R.UnitForm) (s + 0)
  obtain ⟨K,f,k⟩ := d.line M m pos (s + 0) fin bal
  rw [e] at k
  change K + (s + L) = _ at k
  rw [add_comm K, add_assoc] at k
  exact ⟨K, f, edist_eq_zero.mp (by rw [← translate s, k, edist_self])⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
