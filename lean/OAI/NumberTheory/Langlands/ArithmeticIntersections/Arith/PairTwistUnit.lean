module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.FormPair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PairTwist
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UISimple
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistDegree

/-!
# Pairing forms and inverse lines
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}

variable {p : Passage U R S}
variable {a : ∀ i, (R i).UnitForm} {c : S.UnitForm}
variable {A : ∀ i, (R i).Bundle} {B : S.Bundle} {b : Bridge p A B}
variable {D : ∀ i, (R i).Twist}

theorem Passage.PairTwist.form {E : S.Twist} (h : p.PairTwist D E) :
    p.unit.FormPair (fun i => (D i).form) E.form := h

namespace Bridge.FormPair

theorem vadd {x : ∀ i, Form (A i).gen} {y : Form B.gen}
    (h : p.unit.FormPair a c) (k : b.FormPair x y) :
    b.FormPair (fun i => a i +ᵥ x i) (c +ᵥ y) := by
  simp only [Form.vadd_def]
  exact (h.tensor k).reframe (b := p.unit.tensor b) (c := b) (f := fun _ => tLUnit _) (g := tLUnit _) b.GenMor_tLUnit

theorem add {x : ∀ i, (R i).UnitForm} {y : S.UnitForm}
    (h : p.unit.FormPair a c) (k : p.unit.FormPair x y) :
    p.unit.FormPair (fun i => a i + x i) (c + y) :=
  h.vadd k

/-- Pair the inverse family. The inverse forms are UI by simplicity
and degree convergence, so get *some* bridge to a bundle `B`. Twist
this bridge by the forward family; the zero form that results at
the sources lets us canonically frame `B` over the generic unit. -/
theorem pair_inverse (h : p.unit.FormPair (fun i => (D i).form) c) :
    ∃ y : S.UnitForm, p.unit.FormPair (fun i => (D i).anti) y ∧ c + y = 0 := by
  let x (i) := (D i).anti
  have := p.coherent_src
  have u : UI U (fun i => (x i).rep) := by
    refine UI.of_line (|c.deg|+1) (.of_forall fun _ => ⟨.refl _⟩) ?_
    filter_upwards [h.tendsto_deg.abs.eventually_le_const (lt_add_one _)] with i hi
    change |(-(D i)).deg| ≤ _
    rw [Twist.deg_neg, abs_neg]
    exact hi
  obtain ⟨B, ⟨b⟩⟩ : ∃ B, Nonempty (Bridge p (fun i => (x i).rep) B) := ⟨_, ⟨p.bridge u⟩⟩
  have k : b.FormPair x B.form := by
    have k := b.formPair
    rw [show (fun i => (x i).rep.form) = x from funext fun i => (x i).form_rep] at k
    exact k
  have hz : (fun i => (D i).form + x i) = (fun _ => 0) :=
    funext fun i => (D i).cancel
  have z : b.FormPair (fun i => (0 : (R i).UnitForm)) (c +ᵥ B.form) := by
    rw [← hz]
    exact h.vadd k
  obtain ⟨d,m⟩ := z
  obtain ⟨j,n⟩ := d.exists_genMor_iso p.unit (fun _ => .refl _)
    (.of_forall fun i => .inl (R i).unit.integral_ofRep)
  have r : p.unit.FormPair x (B.form.reframe j) := by
    have mn : b.GenMor p.unit (fun _ => aid _) j.hom := by
      have v := m.seq n
      simp only [Mor.aid_seq, IsoA.refl_hom] at v
      exact v
    have r := k.reframe (b := b) (c := p.unit) (f := fun _ => .refl _) (g := j) mn
    simp only [Form.reframe_refl] at r
    exact r
  refine ⟨_, r, ?_⟩
  have t := h.add r
  rw [hz] at t
  exact t.unique p.unit.formPair

theorem pair_positive (p : Passage U R S) {D : ∀ i, (R i).Twist}
    (eff : ∀ᶠ i in U.f, 0 ≤ D i)
    (bd : ∃ c : ℝ, ∀ᶠ i in U.f, (D i).deg ≤ c) : ∃ E, p.PairTwist D E := by
  obtain ⟨c, hc⟩ := bd
  have := p.coherent_src
  have u : UI U (fun i => (D i).form.rep) := by
    refine UI.of_line c (.of_forall fun _ => ⟨.refl _⟩) ?_
    filter_upwards [eff,hc] with i hi k
    have g := Twist.deg_mono hi
    rw [Twist.deg_zero] at g
    change |(D i).deg| ≤ _
    rwa [abs_of_nonneg g]
  have h : ∃ y : S.UnitForm, p.unit.FormPair (fun i => (D i).form) y := by
    apply p.unit.comparable_form u (fun _ => .refl _)
    filter_upwards [eff] with i hi
    left
    apply (Bundle.integral_form ..).mp
    rw [Form.form_rep]
    exact (Form.le_iff ..).mp hi
  obtain ⟨y,h⟩ := h
  obtain ⟨y',_,cancel⟩ := h.pair_inverse
  exact ⟨⟨y,y',cancel⟩,h⟩
