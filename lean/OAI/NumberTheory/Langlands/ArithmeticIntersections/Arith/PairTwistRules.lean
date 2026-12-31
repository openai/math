module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PairTwist
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PairTwistUnit

/-!
# Pairing of twists and budgets
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}

variable {p : Passage U R S}
variable {A : ∀ i, (R i).Bundle} {B : S.Bundle}
variable {D : ∀ i, (R i).Twist} {E : S.Twist}

private theorem twist_pair (h : p.PairTwist D E) (b : Bridge p A B) :
    ∃ b' : Bridge p (fun i => (A i).twist (D i)) (B.twist E),
      b.GenMor b' (fun _ => aid _) (aid _) := by
  have hz := h.form.vadd b.formPair
  obtain ⟨d,m⟩ := hz
  obtain ⟨b',n⟩ := d.rebase (C := fun i => (A i).twist (D i)) (D := B.twist E)
    (fun _ => .refl _) (.refl _) (.of_forall fun i => by
      rw [Form.reframe_refl, Form.form_rep, Bundle.form_twist])
    (by rw [Form.reframe_refl, Form.form_rep, Bundle.form_twist])
  have k := m.seq n
  simp only [Mor.aid_seq] at k
  exact ⟨b',k⟩

theorem Passage.has_pairTwistRules (p : Passage U R S) : p.PairTwistRules where
  uniq h h' := Twist.ext (h.form.unique h'.form)
  congr {D D' E} h eq := by
    have f := h.form
    have g : ∀ᶠ i in U.f, (D i).form = (D' i).form :=
      eq.mono fun _ => congrArg Twist.form
    obtain ⟨z,t⟩ := f.between f (fun i => (D' i).form)
      (g.mono fun _ => le_of_eq) (g.mono fun _ => ge_of_eq)
    have hz := le_antisymm (f.mono t (g.mono fun _ => le_of_eq))
      (t.mono f (g.mono fun _ => ge_of_eq))
    subst z
    exact t
  mono h h' := h.form.mono h'.form
  degree h := h.form.tendsto_deg
  zero := p.unit.formPair
  add h h' := h.form.add h'.form
  neg {D E} h := by
    obtain ⟨y,t,hy⟩ := h.form.pair_inverse
    have : y = E.anti := by
      rw [← zero_add y, ← E.cancel, add_comm E.form, add_assoc, hy, add_zero]
    subst y
    exact t
  twist h _ _ b := twist_pair h b
  budget {D E} h {A B A' B'} b b' f hf := by
    obtain ⟨d,m⟩ := twist_pair h b'
    have n : d.GenMor b' (fun _ => aid _) (aid _) :=
      m.inverse (.of_forall fun _ => ⟨Mor.aid_seq _,Mor.aid_seq _⟩)
        (Mor.aid_seq _) (Mor.aid_seq _)
    obtain ⟨g,l,k⟩ := b.exists_genMor_integral d f hf
    have j := l.seq n
    simp only [Mor.seq_aid] at j
    exact ⟨g,j,k⟩
  path br a := ⟨br.line a,br.unit a⟩
  exists_effective := Bridge.FormPair.pair_positive p
