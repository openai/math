module

public import OAI.NumberTheory.BSD.C06.Lex.WidthPush
public import OAI.NumberTheory.BSD.C12.Test.Short
import OAI.NumberTheory.BSD.Cat.Exact

/-! # Additivity on finite direct sums -/

set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.LexMod
variable {S : LexChart} {C : Stage}

private theorem short_pi {ι : Type} [Finite ι] [DecidableEq ι]
    (F : ι → LexMod S C) (i : ι) :
    Short (single F i)
      (Hom.pi fun j : {j : ι // j ≠ i} => piEval F j) := by
  apply Short.of_pointwise
  intro U
  refine ⟨?_, ?_, ?_⟩
  · intro a b e
    change Pi.single i a = (Pi.single i b : ∀ j, (F j).obj U) at e
    simpa only [Pi.single_eq_same] using congrFun e i
  · rw [Obj.Hom.exact_iff]
    intro x
    constructor
    · rintro ⟨a,rfl⟩
      change (fun j : {j : ι // j ≠ i} => (Pi.single i a : ∀ j, (F j).obj U) j) = 0
      exact funext fun j => Pi.single_eq_of_ne j.property _
    · intro e
      change (fun j : {j : ι // j ≠ i} => x j) = 0 at e
      refine ⟨x i, funext fun j => ?_⟩
      change (Pi.single i (x i) : ∀ j, (F j).obj U) j = x j
      by_cases h : j = i
      · subst j; exact Pi.single_eq_same ..
      · rw [Pi.single_eq_of_ne h]
        exact (congrFun e ⟨j,h⟩).symm
  · intro y
    exact ⟨fun j => if h : j ≠ i then y ⟨j,h⟩ else 0,
      funext (fun j => dite_eq_left j.property)⟩

private theorem short_pi_empty {ι : Type} [IsEmpty ι] (F : ι → LexMod S C) :
    Short (pi F).id (pi F).id := by
  apply Short.of_pointwise
  intro U
  refine ⟨fun _ _ => id, ?_, fun y => ⟨y,rfl⟩⟩
  rw [Obj.Hom.exact_iff]
  intro x
  exact ⟨fun _ => funext fun i => isEmptyElim i, fun _ => ⟨x,rfl⟩⟩

private theorem additive_pi {A : Type*} [AddCancelCommMonoid A]
    (ok : LexMod S C → Prop) (H : LexMod S C → A)
    (pi_ok : ∀ {ι : Type} [Fintype ι] {F}, (∀ i : ι, ok (F i)) → ok (pi F))
    (add : ∀ {F G L : LexMod S C} {p : F.Hom G} {q : G.Hom L},
      Short p q → ok F → ok G → ok L → H G = H F + H L)
    {ι : Type} [Fintype ι] (F : ι → LexMod S C) (hF : ∀ i, ok (F i)) :
    H (pi F) = ∑ i, H (F i) := by
  classical
  induction h : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    have hpi := pi_ok hF
    cases isEmpty_or_nonempty ι
    · rw [Fintype.sum_empty]
      exact add_left_cancel ((add (short_pi_empty F) hpi hpi hpi).symm.trans (add_zero _).symm)
    · let i : ι := Classical.ofNonempty
      have lt : Fintype.card {j : ι // j ≠ i} < n := by
        rw [← h]
        exact Fintype.card_subtype_lt (x := i) (fun h => h rfl)
      rw [add (short_pi F i) (hF _) hpi (pi_ok fun _ => hF _),
        ih _ lt _ (fun _ => hF _) rfl]
      exact (Fintype.sum_eq_add_sum_subtype_ne (fun j => H (F j)) i).symm

end OAI.NumberTheory.BSD.LexMod

namespace OAI.NumberTheory.BSD.Probes.Good
open LexMod

variable {E : Geo} {C : Stage} [C.Tensor] [C.TensorFlat] [C.TensorVol] {s : Scope}
  {P : Probes E C} {k : C.KLin Kalg} (hp : P.Good k)
  [API] [ShortAPI]
include hp

public theorem H_pi {ι : Type} [Fintype ι]
    {F : ι → LexMod (widthChart E s) C}
    (h : (pi F).Regular k) :
    P.H (pi F) = ∑ i, P.H (F i) := by
  obtain ⟨W,hW⟩ := h.hasGood
  refine additive_pi (S := widthChart E s) (fun M => M.IsLinear k.toScalars ∧ M.Good W)
    P.H ?_ ?_ F ?_
  · intro _ _ _ g
    exact ⟨.pi fun i => (g i).1, .pi hW.valid fun i => (g i).2⟩
  · intro _ _ _ _ _ e a b c
    exact hp.H_short e ⟨a.1,a.2.hasGood⟩ ⟨b.1,b.2.hasGood⟩ ⟨c.1,c.2.hasGood⟩
  · have lin := (isLinear_pi_iff (F := F) (K := Kalg)).mp h.linear
    exact fun i => ⟨lin i, (good_pi_iff hW.valid).mp hW i⟩

end OAI.NumberTheory.BSD.Probes.Good
