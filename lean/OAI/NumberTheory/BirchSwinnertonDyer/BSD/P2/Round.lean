module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Protocol.Fee

/-!
# Round API

General protocol inequality in a convenient format:
the value of an output is abstracted as a classifier (equivalence relation).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

variable {S : Type*}

namespace Protocol

variable {I O : Type} [LinearOrder O]

structure Round (A : I → Finset S) (B : O → Finset S)
    (X : I → Type) [∀ i, Fintype (X i)] where
  P : ∀ i, Dist (X i)
  y : O → Setoid (∀ i, X i)
  inj {x z} : (∀ o, (y o) x z) → x = z
  predict (o s) (hs : s ∈ B o) {x z} :
    (∀ i, s ∈ A i → x i = z i) → (∀ j < o, (y j) x z) → (y o) x z

namespace Round

variable {A : I → Finset S} {B : O → Finset S}
    {X : I → Type} [∀ i, Fintype (X i)] [Fintype I] [DecidableEq I]
    (r : Round A B X)

def credit (i : I) := (r.P i).cost ⊥

def debit (o : O) := (Dist.pi r.P).debit r.y o

omit [Fintype I] [DecidableEq I] in
lemma credit_nonneg (i : I) : 0 ≤ r.credit i := Dist.cost_nonneg ..

lemma debit_nonneg (o : O) : 0 ≤ r.debit o := Dist.fee_nonneg ..

variable [Fintype O]

def Valid (w : Finset S → ℝ) : Prop :=
  ∑ i, w (A i) * r.credit i ≤ ∑ o, w (B o) * r.debit o


lemma sum_debit : ∑ o, r.debit o = ∑ i, r.credit i := by
  have e : ⨅ o, r.y o = ⊥ :=
    bot_unique fun _ _ h => r.inj (iInf_rel.mp h)
  unfold debit credit
  rw [Dist.sum_debit, e, Dist.pi_cost]

lemma valid_shift (w : Finset S → ℝ) (c : ℝ) :
    r.Valid (fun F => w F + c) ↔ r.Valid w := by
  simp only [Valid, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, sum_debit]
  exact add_le_add_iff_right _

end Round

lemma debit_eq_charge {α : Type} [Fintype α] (p : Dist α) {Y : O → Type}
    (z : α → ∀ o, Y o) (y : O → Setoid α)
    (hy : ∀ o x x', y o x x' ↔ z x o = z x' o) (o : O) :
    p.debit y o = charge p.mass z o := by
  unfold Dist.debit Dist.fee Dist.cost charge
  rw [← Dist.avg_sub]
  congr 1
  funext x
  have h₁ (x') : preRead y o x' x ↔ ∀ j < o, z x' j = z x j := by
    simp only [preRead_iff, hy]
  have h₂ (x') : (preRead y o ⊓ y o) x' x ↔ ∀ j ≤ o, z x' j = z x j := by
    change (preRead y o x' x ∧ y o x' x) ↔ _
    rw [h₁, hy]
    exact ⟨fun ⟨f,g⟩ j h => h.lt_or_eq.elim (f _) (fun e => e.symm ▸ g),
      fun h => ⟨fun j l => h j l.le, h _ le_rfl⟩⟩
  rw [p.pr_congr h₂, p.pr_congr h₁, neg_sub_neg]
  rfl

end Protocol

open Protocol

lemma rounds (w : Finset S → ℝ) : EntropyIneq w ↔
    ∀ (I O : Type) [Fintype I] [DecidableEq I] [Fintype O] [LinearOrder O]
      (A : I → Finset S) (B : O → Finset S) (X : I → Type) [∀ i, Fintype (X i)]
      (r : Round A B X), r.Valid w := by
  classical
  constructor
  · intro h I O _ d _ _ A B X _ r
    obtain rfl : d = (fun i j => Classical.propDecidable (i=j)) := Subsingleton.elim ..
    let z (x) (o) := Quotient.mk (r.y o) x
    have hy (o x x') : r.y o x x' ↔ z x o = z x' o :=
      ⟨Quotient.sound, Quotient.exact⟩
    simp_rw [Round.Valid, Round.credit, Dist.cost_bot, Round.debit,
      debit_eq_charge _ z r.y hy]
    refine h A B X _ (fun i => (r.P i).mass) z (fun i => Dist.pos _) (fun i => Dist.total _) ?_ ?_
    · exact fun x x' e => r.inj fun o => (hy ..).mpr (congrFun e o)
    · exact fun o s hs x x' e f => (hy ..).mp
        (r.predict _ _ hs e (fun j l => (hy ..).mpr (f j l)))
  · intro h I O _ _ _ A B X Y _ p z hp tp inj pred
    let r : Round A B X :=
      { P := fun i => ⟨_, hp i, tp i⟩
        y := fun o => Setoid.ker fun x => z x o
        inj := fun f => inj (funext f)
        predict := fun _ _ hs => pred _ _ hs _ _ }
    have a := h I O A B X r
    simp_rw [Round.Valid, Round.credit, Dist.cost_bot, Round.debit,
      debit_eq_charge _ z r.y (fun _ _ _ => Iff.rfl)] at a
    exact a

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
