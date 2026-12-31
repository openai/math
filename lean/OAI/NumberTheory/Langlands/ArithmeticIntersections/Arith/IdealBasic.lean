module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IdealLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormUnit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BraidSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeBasic
import OAI.NumberTheory.Langlands.SbFactor
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormOperations
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricIntegral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormComponentTopology
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-!
# Ideals

Interpret subobjects using shadows. Metric and algebraic structure.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ideal

open scoped Ac

variable {R : Arith}

variable (I J : R.Ideal)

theorem shadow : R.unit.shadow I.form = I.sub :=
  (R.unit.range_fromForm I.le_unit).symm

theorem incl_monic : I.incl.Monic :=
  R.unit.fromForm_monic I.le_unit

instance torsion : IsTorsion I.quot := by
  change IsTorsion I.sub.quot
  erw [← R.unit.fiber_eq_top, ← I.shadow]
  exact R.unit.fiber_shadow I.le_unit

theorem sub_order : I.sub ≤ J.sub ↔ I ≤ J := by
  rw [← I.shadow, ← J.shadow]
  exact R.unit.shadow_le_shadow I.le_unit J.le_unit

theorem form_le : I.form ≤ J.form ↔ I ≤ J := Iff.rfl

theorem form_one : (1 : R.Ideal).form = 0 := rfl

theorem form_mul : (I * J).form = I.form + J.form := rfl

instance : CommMonoid R.Ideal where
  one_mul K := form_injective (zero_add K.form)
  mul_one K := form_injective (add_zero K.form)
  mul_assoc K L M := form_injective (add_assoc K.form L.form M.form)
  mul_comm K L := form_injective (add_comm K.form L.form)

instance : IsOrderedMonoid R.Ideal where
  mul_le_mul_left K L h M :=
    (form_le _ _).mp (Form.vadd_mono ((form_le K L).mpr h) (le_refl M.form))

theorem mass_eq : I.mass = - I.form.deg := by
  have h := R.deg_exact I.sub.short
  have hs : R.deg I.sub.obj = I.form.deg := by
    rw [← I.shadow]
    exact R.unit.deg_shadow I.le_unit
  rw [R.deg_unit, hs] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem mass_mul : (I * J).mass = I.mass + J.mass := by
  rw [mass_eq, mass_eq, mass_eq]
  change - ((I.form.tensor J.form).reframe (tLUnit _)).deg = _
  rw [Form.deg_reframe, Form.deg_tensor, R.rank_unit, one_mul, mul_one, neg_add_rev]

theorem isometry : Isometry (@form R) := fun _ _ => rfl

instance : IdealMetric R where
  continuous_mul := isometry.isUniformInducing.isInducing.continuous_iff.mpr
    ((Form.isometry_reframe (tLUnit _)).continuous.comp
      (Form.uniformContinuous_tensor.continuous.comp
        ((isometry.continuous.comp continuous_fst).prodMk
          (isometry.continuous.comp continuous_snd))))
  isClosed_le' := by
    change IsClosed {p : R.Ideal × R.Ideal | p.1.form ≤ p.2.form}
    exact isClosed_le (isometry.continuous.comp continuous_fst)
      (isometry.continuous.comp continuous_snd)
  continuous_mass := by
    rw [show @mass R = fun K => -K.form.deg from funext mass_eq]
    exact (Form.continuous_deg.comp isometry.continuous).neg
  mul_le_left K L := by exact (mul_le_mul_right L.le_one K).trans_eq (mul_one _)
  edist_of_le {K L} h := by
    rw [mass_eq, mass_eq, neg_sub_neg]
    exact Form.edist_of_le ((form_le K L).mpr h)
  mass_one := by
    have h := mass_mul (1 : R.Ideal) 1
    rw [mul_one] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  mass_anti K L h := by
    rw [mass_eq, mass_eq, neg_le_neg_iff]
    exact Form.deg_mono ((form_le K L).mpr h)

instance [FormComplete R] : CompleteSpace R.Ideal := by
  apply isometry.isUniformInducing.completeSpace
  have h : Set.range (@form R) = Set.Iic R.unit.form := by
    ext L
    constructor
    · rintro ⟨K,rfl⟩
      exact K.le_unit
    · exact fun m => ⟨⟨L,m⟩,rfl⟩
  rw [h]
  exact isClosed_Iic.isComplete

theorem mass_nonneg : 0 ≤ I.mass := Ideal.mass_one ▸ Ideal.mass_anti I.le_one

variable {X Y Z : R.C}

/-- Action on a subobject of any coherent object. -/
def actSub (U : Sb X) : Sb X := (tRUnit X).hom.push (U.tensor I.sub)

theorem actSub_mono {I J : R.Ideal} (h : I ≤ J) {U V : Sb X} (k : U ≤ V) :
    I.actSub U ≤ J.actSub V :=
  Mor.push_mono _ (Sb.tensor_mono k ((sub_order ..).mpr h))

theorem actSub_top (X : R.C) : I.actSub (⊤ : Sb X) = I.act X := by
  rw [actSub, Sb.top_tensor, sub, AF.sub_range_of_monic _ I.incl_monic, ← Mor.range_seq]
  rfl

private theorem push_tensor_right (f : Mor X Y) (U : Sb X) (V : Sb Z) :
    (f.push U).tensor V = (f ⊗ₐ aid Z).push (U.tensor V) := by
  rw [Sb.push_tensor, Mor.aid_push]

private theorem push_tensor_left (U : Sb X) (f : Mor Y Z) (V : Sb Y) :
    U.tensor (f.push V) = (aid X ⊗ₐ f).push (U.tensor V) := by
  rw [Sb.push_tensor, Mor.aid_push]

theorem actSub_push (f : Mor X Y) (U : Sb X) :
    I.actSub (f.push U) = f.push (I.actSub U) := by
  unfold actSub
  rw [push_tensor_right, ← Mor.seq_push, ← Mor.seq_push]
  congr 1
  strings

theorem push_act (f : Mor X Y) : f.push (I.act X) = I.actSub f.range := by
  rw [← actSub_top, ← actSub_push, Mor.push_top]

theorem smaller {P : R.G} (L : Form P) : I.form +ᵥ L ≤ L := by
  exact (Form.vadd_mono I.le_unit (le_refl L)).trans_eq (zero_vadd R.UnitForm L)

theorem actSub_shadow (A : R.Bundle) {L : Form A.gen} (h : L ≤ A.form) :
    I.actSub (A.shadow L) = A.shadow (I.form +ᵥ L) := by
  have k : L.tensor I.form ≤ (A.tensor R.unit).form :=
    (Form.tensor_mono h I.le_unit).trans_eq (Bundle.tensor_form ..)
  rw [actSub, ← I.shadow, ← Bundle.shadow_tensor _ _ h I.le_unit, Form.vadd_def']
  exact Bundle.push_shadow _ k _ _ _ A.map_tRUnit_hom

theorem act_shadow (A : R.Bundle) :
    I.act A.obj = A.shadow (I.form +ᵥ A.form) := by
  rw [← actSub_top, ← A.shadow_self]
  exact actSub_shadow _ _ le_rfl

theorem sub_mul : (I * J).sub = J.actSub I.sub := by
  rw [← I.shadow, J.actSub_shadow _ I.le_unit, mul_comm, ← (J * I).shadow]
  rfl

theorem actSub_mul (U : Sb X) :
    (I * J).actSub U = J.actSub (I.actSub U) := by
  rw [actSub, sub_mul]
  unfold actSub
  rw [push_tensor_left, push_tensor_right, ← Sb.assoc_push_tensor]
  simp only [← Mor.seq_push]
  congr 1
  strings

theorem act_mul (X : R.C) :
    (I * J).act X = J.actSub (I.act X) := by
  rw [← actSub_top, actSub_mul, actSub_top]

theorem act_comp {f : Mor Y X} {g : Mor Z Y} (h : I.act X ≤ f.range)
    (k : J.act Y ≤ g.range) :
    (I * J).act X ≤ (g ≫ₐ f).range := by
  rw [act_mul, Mor.range_seq]
  exact (actSub_mono (le_refl J) h).trans ((J.push_act f).symm.le.trans (f.push_mono k))

theorem cyl (X : R.C) :
    I.act X = (tRUnit X).hom.push ((tLeft X).sub I.sub) := by
  rw [← actSub_top, actSub, Sb.top_tensor]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ideal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped Ac
variable {R : Arith} {X Y : R.C}

/-- Quotient sequence for pushing along a monic. -/
private theorem push_seq {f : Mor X Y} (h : f.Monic) (U : Sb X)
    (g : f.Sends U (f.push U)) (b : f.push U ≤ f.range) :
    ShortExactA g.onQuot (Sb.quotOfLE b) := by
  refine ⟨Mor.monic_iff_ker.mpr ?_, ?_, Sb.quotOfLE_epic _⟩
  · apply U.proj_epic.pull_injective
    rw [← Mor.ker_seq, g.proj_onQuot, Mor.ker_seq, Mor.pull_bot, Sb.ker_proj, Sb.ker_proj,
      h.pull_push]
  · rw [ExactA.iff_range]
    rw [← U.proj_epic.range_seq, g.proj_onQuot, Mor.range_seq]
    have e := (f.push U).proj_epic.push_pull (Sb.quotOfLE b).ker
    rwa [← Mor.ker_seq, Sb.proj_quotOfLE, Sb.ker_proj] at e

theorem quot_pair {f : Mor X Y} (h : f.Monic) (U : Sb X) :
    ∃ i : Mor U.quot (f.push U).quot,
    ∃ j : Mor (f.push U).quot f.range.quot, ShortExactA i j := by
  have b := f.push_mono (show U ≤ ⊤ from le_top)
  rw [Mor.push_top] at b
  exact ⟨_,_,push_seq h U (Mor.sends_iff_push.mpr le_rfl) b⟩

theorem quot_push (a : IsoA X Y) (U : Sb X) :
    Nonempty (IsoA U.quot (a.hom.push U).quot) := by
  have g : a.hom.Sends U (a.hom.push U) := Mor.sends_iff_push.mpr le_rfl
  have b : a.hom.push U ≤ a.hom.range := by rw [a.hom_epic.range]; exact le_top
  have t := (push_seq a.hom_monic U g b).monic
  refine ⟨(t.isIso (Mor.epic_iff_range.mpr ?_)).iso⟩
  rw [← U.proj_epic.range_seq, g.proj_onQuot, a.hom_epic.range_seq, (Sb.proj_epic _).range]

theorem Ideal.quot_act (I : R.Ideal) (X : R.C) :
    Nonempty (IsoA (I.act X).quot (X ⊗ₒ I.quot)) := by
  rw [I.cyl]
  obtain ⟨e⟩ := quot_push (tRUnit X) ((tLeft X).sub I.sub)
  exact ⟨e.symm.trans ((tLeft_rightExact X).quotComp_isIso I.sub).iso⟩

theorem Ideal.quot_mul (I J : R.Ideal) :
    ∃ i : Mor (J.act I.bundle.obj).quot (I * J).quot,
    ∃ j : Mor (I * J).quot I.quot, ShortExactA i j := by
  unfold quot
  have h : (I * J).sub = I.incl.push (J.act _) := by rw [J.push_act, I.sub_mul]; rfl
  rw [h]
  exact quot_pair I.incl_monic _

namespace IsTorsionSize

variable {r : R.C → ℝ} (h : IsTorsionSize r)
include h

theorem ideal_act (I : R.Ideal) (A : R.Bundle) :
    r (I.act A.obj).quot = A.rank * r I.quot := by
  obtain ⟨e⟩ := I.quot_act A.obj
  rw [← h.tensor A I.quot]
  exact (h.iso e.symm).symm

theorem ideal_mul (I J : R.Ideal) :
    r (I * J).quot = r I.quot + r J.quot := by
  obtain ⟨_,_,s⟩ := I.quot_mul J
  rw [h.add s, h.ideal_act, show I.bundle.rank = 1 from R.rank_unit, one_mul, add_comm]

theorem ideal_le {I J : R.Ideal} (k : I ≤ J) : r J.quot ≤ r I.quot :=
  h.le_of_epic (Sb.quotOfLE_epic ((I.sub_order J).mpr k))

end IsTorsionSize
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ideal

open scoped Ac

variable {R : Arith} (I : R.Ideal)

theorem act_unit : I.act (tUnit R.C) = I.sub := by
  change I.act R.unit.obj = _
  rw [I.act_shadow R.unit, ← I.shadow]
  exact congrArg R.unit.shadow (add_zero I.form)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ideal
