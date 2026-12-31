module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormGenerate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Twist
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Rational.SatUniversal

/-! Lattice generation with budgeted arrows. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith
open scoped Ac
variable {R : Arith}

abbrev Tickets (X : R.G) := (U : R.Bundle) → Mor U.gen X → R.Twist → Prop

namespace Tickets
variable {X : R.G} (t : Tickets X)

structure Builds (L : Form X) : Prop where
  has {U f D} : t U f D → U.Budget L.rep f D
  test {Y : R.Bundle} {g : Mor X Y.gen} {E} :
    (∀ U f D, t U f D → U.Budget Y (f ≫ₐ g) (D + E)) →
    L.rep.Budget Y g E

def built (F : Form X) :=
  open Classical in if h : ∃ L, t.Builds L then h.choose else F

lemma arrow (A B : R.Bundle) (f : Mor A.gen B.gen) (D E : R.Twist) :
    (A.twist (-D)).form.Integral (B.twist E).form f ↔
      A.Budget B f (D+E) := by
  rw [Bundle.integral_form, ←Bundle.budget_zero, Bundle.budget_twist_right,
    Bundle.budget_twist_left]
  abel_nf


lemma build [R.Complete] (A : R.Bundle) {t : Tickets A.gen}
    (base : t A (aid _) 0) (bound : R.Twist)
    (cap : ∀ U f D, t U f D → U.Budget A f (D + bound)) :
    t.Builds (t.built A.form) := by
  let I := Σ U, Σ f, {D // t U f D}
  let d (i : I) : Form.Dart A.gen := ⟨_,(i.1.twist (-i.2.2.1)).form,i.2.1⟩
  have l : A.form ≤ (A.twist bound).form := by
    rw [Form.le_iff,Bundle.integral_form]
    have h := cap _ _ _ base
    rwa [zero_add] at h
  obtain ⟨L,s⟩ := Form.exists_spans (d := d) l (fun i =>
    (arrow ..).mpr (cap _ _ _ i.2.2.2))
  unfold built
  split
  next h => exact h.choose_spec
  rename_i h
  exfalso
  refine h ⟨L,?_,?_⟩
  · intro U f D q
    rw [←add_zero D,←arrow, Bundle.form_twist _ 0,Twist.form_zero,
      Form.form_rep, zero_vadd]
    exact s.mem ⟨_,_,_,q⟩
  · intro Y g E b
    rw [Bundle.Budget, ←Bundle.integral_form, Form.form_rep]
    refine s.test ?_ (fun i => (arrow ..).mpr (b _ _ _ i.2.2.2))
    rw [Bundle.integral_form]
    have k := b _ _ _ base
    rwa [zero_add,Mor.aid_seq] at k


end Tickets

lemma budget_offset (A B : R.Bundle) (f : Mor A.gen B.gen) (D : R.Twist) :
    A.Budget B f D ↔ (A.twist (-D)).Integral B f := by
  rw [←Bundle.budget_zero,Bundle.budget_twist_left]
  simp

lemma budget_sub {A : R.Bundle} {X : A.Cut} (r : A.Rational X)
    (U : R.Bundle) (f : Mor U.gen X.obj) (D) :
    U.Budget r.subbundle f D ↔ U.Budget A (f ≫ₐ X.incl) D := by
  rw [budget_offset,budget_offset,r.integral_subbundle_iff]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
