module

public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Arr
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Sheet
import OAI.NumberTheory.BSD.RADCOM.Cat.ArrSub
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Induction

/-!
# Closed endomorphism predicates

Transfer to joint label events.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

variable {C : Sheet} [C.Length]

structure EndClosed (P : C.Arr → Prop) : Prop where
  closed : IsClosed {f | P f}
  sub {f g} : P f → P g → Arr.Par f g → P (f - g)
  comp {f g} : P f → P g → P (f ⊚ g)

namespace EndClosed
open Arr

variable {P Q : C.Arr → Prop}

theorem congr (h : EndClosed P) (e : ∀ f, P f ↔ Q f) : EndClosed Q :=
  (funext fun f => propext (e f)) ▸ h

theorem and (h : EndClosed P) (k : EndClosed Q) : EndClosed (fun f => P f ∧ Q f) :=
  ⟨h.closed.inter k.closed,
    fun a b e => ⟨h.sub a.1 b.1 e,k.sub a.2 b.2 e⟩,
    fun a b => ⟨h.comp a.1 b.1,k.comp a.2 b.2⟩⟩

theorem all {ι : Sort*} {R : ι → C.Arr → Prop} (h : ∀ i, EndClosed (R i)) :
    EndClosed (fun f => ∀ i, R i f) where
  closed := by rw [Set.ofPred_forall]; exact isClosed_iInter fun i => (h i).closed
  sub a b e i := (h i).sub (a i) (b i) e
  comp a b i := (h i).comp (a i) (b i)

variable [C.Ranked]

theorem comm (a : C.Arr) : EndClosed (fun f => a ⊚ f = f ⊚ a) where
  closed := isClosed_eq (by fun_prop) (by fun_prop)
  sub h k e := by rw [comp_sub _ e, sub_comp e, h,k]
  comp h k := by rw [← comp_assoc, h, comp_assoc, k, comp_assoc]

variable {A : C.Ob} {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

theorem prod (h : EndClosed P) (J : Label A.End (α × β))
    (ha : ∀ S, P (J.fst.proj S)) (hb : ∀ S, P (J.snd.proj S)) (S) :
    P (J.proj S) := by
  have : P (1 : A.End).arr := by simpa using ha Set.univ
  exact J.event_induction_prod (fun f => P f.arr) (h.closed.preimage (by fun_prop))
    (fun f a => h.sub this a ⟨f.on.src.symm, f.on.tgt.symm⟩) (fun _ _ a b => h.comp a b) ha hb S

theorem map {L : Label A.End α} (h : ∀ S, P (L.proj S)) (f : α → β) (S) :
    P ((L.map f).proj S) := by
  obtain ⟨T,e⟩ := L.event_map_mem f S
  rw [Label.proj, ← e]
  exact h T

theorem recover [Group α] [MeasurableMul₂ α] [MeasurableInv α] (h : EndClosed P)
    {L M N : Label A.End α} (e : L.IsProd M N)
    (m : ∀ S, P (M.proj S)) (n : ∀ S, P (N.proj S)) :
    ∀ S, P (L.proj S) := by
  obtain ⟨J,rfl,r,rfl⟩ := e.inv_right
  exact map (h.prod J n (by rw [r]; exact map m _)) _

end EndClosed
end OAI.NumberTheory.BSD.RADCOM.Sheet
