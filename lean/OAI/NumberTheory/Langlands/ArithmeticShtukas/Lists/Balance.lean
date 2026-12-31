module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockDefs
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.TurnConfig
import OAI.NumberTheory.Langlands.ArithmeticShtukas.ListsBasic

/-!
# Balanced turns

Combinatorial condition on a folded order used in Paper 4 `tor:mountains`
and Paper 5 `pulse:node`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists
open LatticeModifications

variable {n : ℕ} {Emb : Type} (d : Lists n Emb)

/-- Boolean marker for high positions. -/
def hi : d.Leg → Bool := Sum.isRight

@[simp] lemma hi_inl (i) : d.hi (.inl i) = false := rfl
@[simp] lemma hi_inr (i) : d.hi (.inr i) = true := rfl

/-- Low legs are still in absolute order relative to one another. -/
structure LowOk (f : Fold d.Leg) : Prop where
  turn : ∀ i, f.turn (.inl i) = 0
  order : (f.order.filter (fun i => !(d.hi i))) = List.ofFn Sum.inl

/-- Absolute histogram is right on the chosen set. -/
def GoodHist (J : d.Leg → Bool) : Prop :=
  ((d.order.filter J).map d.letter).Perm d.high

/-- Turned histogram is right, possibly after changing cut.
The sign convention: moving the first leg to the back
*decrements* its turn count. -/
def CycHist (J : d.Leg → Bool) (θ : Equiv.Perm Emb) (f : Fold d.Leg) : Prop :=
  ∃ l r, f.order.filter J = l ++ r ∧
    (r.map (d.turned θ f.turn) ++ l.map (d.turned θ (fun i => f.turn i - 1))).Perm d.high

/-- Right high histogram at some cyclic cut. -/
def Balanced (θ : Equiv.Perm Emb) (f : Fold d.Leg) : Prop :=
  d.CycHist d.hi θ f

lemma order_filter_hi : d.order.filter d.hi = List.ofFn Sum.inr := by
  rw [order, List.filter_append, List.filter_eq_nil_iff.mpr ?_, List.nil_append]
  · exact List.filter_eq_self.mpr (by simp [List.mem_ofFn])
  · simp [List.mem_ofFn]

lemma order_filter_low : d.order.filter (fun i => !(d.hi i)) = List.ofFn Sum.inl := by
  rw [order, List.filter_append, List.filter_eq_self.mpr ?_, List.filter_eq_nil_iff.mpr ?_,
      List.append_nil]
  all_goals simp [List.mem_ofFn]

lemma lowOk_highFold (k : d.High → ℤ) : d.LowOk (d.highFold k) :=
  ⟨fun _ => rfl, d.order_filter_low⟩

lemma goodHist_hi : d.GoodHist d.hi := by
  unfold GoodHist
  rw [order_filter_hi, List.map_ofFn]
  exact d.ofFn_highLetter ▸ List.Perm.refl _

variable {d} {θ : Equiv.Perm Emb}

lemma CycHist.of_perm {f : Fold d.Leg} {J : d.Leg → Bool}
    (h : ((f.order.filter J).map (d.turned θ f.turn)).Perm d.high) : d.CycHist J θ f :=
  ⟨[], _, rfl, by simpa using h⟩

lemma Balanced.highFold {k : d.High → ℤ}
    (h : (List.ofFn fun i =>
      (d.highLetter i).map (θ ^ k i : Equiv.Perm Emb)).Perm d.high) :
    d.Balanced θ (d.highFold k) := by
  apply CycHist.of_perm
  change ((d.order.filter d.hi).map _).Perm _
  rw [order_filter_hi, List.map_ofFn]
  exact h

lemma Balanced.of_high {k : d.High → ℤ}
    (h : ∀ i, (d.highLetter i).map (θ ^ k i : Equiv.Perm Emb) = d.highLetter i) :
    d.Balanced θ (d.highFold k) := by
  apply highFold
  rw [funext h, d.ofFn_highLetter]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists
