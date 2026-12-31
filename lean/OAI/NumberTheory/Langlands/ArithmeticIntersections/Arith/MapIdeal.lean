module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
public import OAI.NumberTheory.Langlands.BraidPersistence
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IdealBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.UnitForm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionFormBounds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.PlaceAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReplicaBasic

/-!
# Ideal transport lemmas
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R S : Arith}

namespace TMap
variable (f : TMap R S)

lemma ideal_mul (I J : R.Ideal) : f.ideal (I * J) = f.ideal I * f.ideal J :=
  Ideal.form_injective (f.unitForm_add I.form J.form)

lemma sub_act (I : R.Ideal) (A : R.Bundle) :
    f.c.sub (I.act A.obj) = (f.ideal I).act (f.bundle A).obj := by
  rw [I.act_shadow, f.sub_shadow A (I.smaller _), f.form_vadd, f.form_bundle,
    Ideal.act_shadow]
  rfl

lemma quot_ideal (I : R.Ideal) :
    Nonempty (IsoA (f.c I.quot) (f.ideal I).quot) := by
  let i := f.tc.unit.symm
  have h : i.hom.push (f.c.sub I.sub) = (f.ideal I).sub := by
    rw [← I.act_unit]
    erw [f.sub_act I R.unit, Ideal.push_act, i.hom_epic.range, Ideal.actSub_top, Ideal.act_unit]
  obtain ⟨e⟩ := quot_push i (f.c.sub I.sub)
  rw [h] at e
  exact ⟨(f.exactC.rightExact.quotComp_isIso I.sub).iso.symm.trans e⟩
end TMap

namespace Map
variable (f : Map R S)

lemma ideal_mass (I : R.Ideal) : (f.ideal I).mass = I.mass := by
  obtain ⟨i⟩ := f.quot_ideal I
  exact (S.deg_iso i).symm.trans (f.deg_eq _)

lemma law_ideal {X : Type*} [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    {I : (X → ℝ) → R.Ideal} (h : IdealLaw μ I) :
    IdealLaw μ (fun b => f.ideal (I b)) :=
  ⟨fun hb hc => by rw [h.add hb hc, f.ideal_mul],
   fun hb => (f.ideal_mass _).trans (h.mass hb)⟩
variable [EvalMPAPI] {v : R.Place} {w : S.Place} (h : f.place v = w) (e : w.Eval)

omit [EvalMPAPI] in
private lemma le_len {X Y : S.C} (hy : w.IsLocal Y) (i : IsoA X Y) : e.len X ≤ e.len Y := by
  rw [e.len_exact hy ⟨i.hom_monic,i.hom.exact_range,Sb.proj_epic _⟩]
  exact le_add_of_nonneg_right (e.len_nonneg _)

include h
lemma transport_trace {X : R.C} {Y : S.C} (i : IsoA (f.c X) Y) (t : ℝ) :
    (f.eval v w e).trace X t = e.trace Y t := by
  unfold Place.Eval.trace
  rw [f.eval_len h]
  let j := (f.reduceIso h (-t) 0 X).trans ((w.reduce _ _).iso i)
  have hy := w.isLocal_reduce (-t) 0 Y
  exact (le_len e hy j).antisymm (le_len e (hy.of_iso j) j.symm)

lemma loss_ideal (I : R.Ideal) :
    (f.eval v w e).loss I.quot = e.loss (f.ideal I).quot := by
  obtain ⟨i⟩ := f.quot_ideal I
  unfold Place.Eval.loss
  simp_rw [f.transport_trace h e i]

end Map
lemma AddMap.sub_sat_of_rational (f : AddMap R S) (A : R.Bundle) {X : A.Cut}
    (h : A.Rational X) : f.c.sub (A.sat X) = (f.bundle A).sat (f.g.sub X) := by
  symm
  apply Bundle.IsSat.sat_eq
  have b := h.isSat.2
  exact ⟨by rw [f.fiber_sub,h.isSat.1],
    IsBundle.of_iso (f.exactC.rightExact.quotComp_isIso _).iso⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
