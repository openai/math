module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DarkOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.UnitForm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionFormBounds
public import OAI.NumberTheory.Langlands.Sb.BoxPlusPull
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShadowVAdd
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Diagonal
import OAI.NumberTheory.Langlands.SheetBox
public import OAI.NumberTheory.Langlands.AFExact

/-!
# Combining two darkenings; keeping the lights apart
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ArithmeticIntersections Arith
open scoped Ac

namespace Shade

open CategoryTheory.Langlands

variable {R : Arith} {u v : R.UnitForm}

/-- Independent darkenings. -/
def Apart (u v : R.UnitForm) :=
  R.unit.shadow u ⊔ R.unit.shadow v = ⊤

lemma apart_of_zero (h : IsZeroA ((R.unit.shadow u).quot ⊗ₒ (R.unit.shadow v).quot)) :
    Apart u v := by
  let A := R.unit.shadow u
  let B := R.unit.shadow v
  have he : A.boxPlus B = ⊤ := by
    rw [A.boxPlus_eq_ker, h.eq_to (A.proj ⊗ₐ B.proj), Mor.ker_zero]
  have hi := congrArg (tLUnit _).hom.push he
  rw [Sb.boxPlus, Mor.push_sup, ← Sb.tensor_top, ← Sb.top_tensor,
    Sb.lunit_push_tensor, show tLUnit R.unit.obj = tRUnit R.unit.obj from tLUnit_tUnit, Sb.runit_push_tensor,
    Mor.push_top, (tRUnit _).hom_epic.range] at hi
  exact hi

lemma Apart.split (h : Apart u v) {X : R.C} (a : Sb X) :
    u.eclipse a ⊔ v.eclipse a = a := by
  rw [Form.eclipse, Form.eclipse, ← Mor.push_sup, ← Sb.sup_tensor,
    show _ = ⊤ from h, Sb.lunit_push_tensor]

lemma Apart.combine (h : Apart u v) (hu : u ≤ 0) (hv : v ≤ 0)
    {A : R.Bundle} {a b : Sb A.obj} (ha : a ≤ b ⊔ A.dark u) (hb : a ≤ b ⊔ A.dark v) :
    a ≤ b ⊔ A.dark (u+v) := by
  rw [← h.split a]
  apply sup_le
  · refine (u.eclipse_monotone hb).trans ?_
    rw [u.eclipse_sup, A.eclipse_dark hu hv]
    exact sup_le_sup (u.eclipse_le _) le_rfl
  · refine (v.eclipse_monotone ha).trans ?_
    rw [v.eclipse_sup, A.eclipse_dark hv hu, add_comm]
    exact sup_le_sup (v.eclipse_le _) le_rfl

variable {S : Arith}

lemma map_dark (m : TMap R S) (A : R.Bundle) (hu : u ≤ 0) :
    m.c.sub (A.dark u) = (m.bundle A).dark (m.unitForm u) := by
  rw [Bundle.dark, m.sub_shadow _ (Form.vadd_neg_le_self hu _), m.form_vadd, m.form_bundle]
  rfl

lemma map_sat (m : AddMap R S) {A : R.Bundle} {X : A.Cut} (h : A.Rational X) :
    m.c.sub (A.sat X) = (m.bundle A).sat (m.g.sub X) := by
  symm
  apply Bundle.IsSat.sat_eq
  refine ⟨by rw [m.fiber_sub, h.fiber_sat], ?_⟩
  have := h.isSat.2
  exact IsBundle.of_iso (m.exactC.rightExact.quotComp_isIso _).iso

lemma residue (m : TMap R S) (hu : u ≤ 0) :
    Nonempty (IsoA (m.c (R.unit.shadow u).quot) (S.unit.shadow (m.unitForm u)).quot) := by
  refine ⟨((m.exactC.rightExact.quotComp_isIso _).iso.symm).trans ?_⟩
  rw [← Bundle.unit_dark, map_dark _ _ hu]
  refine ((m.bundle R.unit).quotShadowVAdd ((m.unitForm_mono hu).trans (m.unitForm_zero).le)).trans ?_
  exact ((tRight _).iso m.tc.unit.symm).trans (tLUnit _)

open FundamentalCurve Tower

/-- Old negatives are coprime to the diagonal negative. -/
lemma apart {B : Base} [B.R.NeutralTensor] {T : Tower B} {e : T.Active true}
    (d : e.Diagonal) [d.Good] {u : B.R.UnitForm} (hu : u ≤ 0) (p : Profile T.K) :
    Apart (e.m.unitForm u) (d.negative false (by decide) p) := by
  let L := d.lines false (by decide)
  change Apart _ (L.negative p)
  rcases (L.negative_le p).eq_or_lt with hp | hp
  · rw [hp, Apart, show (0 : e.R.UnitForm) = e.R.unit.form from rfl, Bundle.shadow_self]
    simp
  have pos : 0 < p.mass := by
    have hh := Form.deg_lt_of_lt hp
    rw [← L.negative_zero, L.deg_negative, L.deg_negative] at hh
    simpa using hh
  let w := L.place p pos
  have hf : e.m.IsFresh (w.window (-1) 0) :=
    Active.Diagonal.Good.fresh (d := d) _ _ _ _ _ _
  have : IsTorsion (B.R.unit.shadow u).quot :=
    (B.R.unit.fiber_eq_top _).mp (B.R.unit.fiber_shadow hu)
  obtain ⟨k⟩ := residue e.m.toTMap hu
  apply apart_of_zero
  refine (hf.zero_tensor (B.R.unit.shadow u).quot).of_iso ((tBraid _ _).trans ?_)
  exact ((tLeft _).iso k.symm).trans ((tRight _).iso (w.quotShadowPath zero_le_one))

end Shade
end OAI.NumberTheory.Langlands.BlochKato.TP
