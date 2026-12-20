module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Wt
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Stationary cocones for stabilization
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WallRep.Stab
open Sheet Sheet.Arr Sheet.Ob Filter

variable {C : Sheet} {X : ℕ → C.Ob} {d : ℕ → C.Arr}

/-- Cocone for an ℕ-chain. -/
structure Cocone (X : ℕ → C.Ob) (d : ℕ → C.Arr) (Y : C.Ob) (x : ℕ → C.Arr) : Prop where
  on (n) : x n :ₒ X n ⟶ Y
  comm (n) : x (n+1) ⊚ d n = x n

namespace Cocone

variable {Y Z : C.Ob} {x z : ℕ → C.Arr}

private theorem down {P : ℕ → Prop} (h : ∀ n, P (n+1) → P n)
    {n m : ℕ} (le : n ≤ m) : P m → P n := by
  induction le with
  | refl => exact id
  | step le ih => exact fun hm => ih (h _ hm)

theorem restrict (cx : Cocone X d Y x) (cz : Cocone X d Z z)
    {n m : ℕ} (le : n ≤ m) {a : C.Arr} (h : a ⊚ x m = z m) :
    a ⊚ x n = z n :=
  down (P := fun k => a ⊚ x k = z k)
    (fun k e => by rw [← cx.comm k, ← comp_assoc, e, cz.comm]) le h

theorem factor (cx : Cocone X d Y x) (cz : Cocone X d Z z)
    (epi : ∀ᶠ n in atTop, (x n).Epi)
    (ker : ∀ᶠ n in atTop, (x n).ker ≤ (z n).ker) :
    ∃ a, (a :ₒ Y ⟶ Z) ∧ ∀ n, a ⊚ x n = z n := by
  have h : ∀ᶠ n in atTop, ∃ a, (a :ₒ Y ⟶ Z) ∧ a ⊚ x n = z n := by
    filter_upwards [epi, ker] with n e k
    have := cx.on n
    have := cz.on n
    obtain ⟨a,_,ea⟩ := (exists_eq_comp_iff e (by wt)).mpr k
    exact ⟨a, by wt, ea⟩
  obtain ⟨N,e,a,ta,ea⟩ := (epi.and h).exists
  refine ⟨a,ta,fun n => ?_⟩
  obtain ⟨m,le,b,tb,eb⟩ := ((eventually_ge_atTop (max N n)).and h).exists
  have := cx.on N
  have eq : a = b := e.cancel (by wt) (by wt)
    (ea.trans (cx.restrict cz (le_of_max_le_left le) eb).symm)
  rw [eq]
  exact cx.restrict cz (le_of_max_le_right le) eb

theorem mono (cx : Cocone X d Y x)
    (td : ∀ n, d n :ₒ X n ⟶ X (n+1)) (md : ∀ n, (d n).Mono)
    (mx : ∀ᶠ n in atTop, (x n).Mono) (n : ℕ) : (x n).Mono := by
  obtain ⟨m,le,hm⟩ := ((eventually_ge_atTop n).and mx).exists
  refine down (P := fun k => (x k).Mono) ?_ le hm
  intro k h
  have := cx.on (k+1)
  have := td k
  rw [← cx.comm k]
  exact h.comp (md k) (by wt)

private theorem build (td : ∀ n, d n :ₒ X n ⟶ X (n+1))
    (N : ℕ) (hi : ∀ n ≥ N, (d n).Iso) :
    ∃ Y x, Cocone X d Y x ∧ ∀ n ≥ N, (x n).Iso := by
  induction N generalizing X d with
  | zero =>
    let x : ℕ → C.Arr := Nat.rec (X 0).id (fun n u => u ⊚ (d n).inv)
    have t (n) : x n :ₒ X n ⟶ X 0 := by
      induction n with
      | zero => exact ⟨rfl,rfl⟩
      | succ n ih => exact ih.comp (show (d n).inv :ₒ _ ⟶ _ from (by have := td n; wt))
    refine ⟨X 0,x,⟨t,?_⟩,?_⟩
    · intro n
      have := t n
      have := td n
      change (x n ⊚ (d n).inv) ⊚ d n = x n
      rwₒ [comp_assoc, (hi n (Nat.zero_le n)).inv_comp, comp_id]
    · intro n
      induction n with
      | zero => exact fun _ => iso_id _
      | succ n ih =>
        have := t n
        have := td n
        exact fun _ => (ih (Nat.zero_le n)).comp (hi n (Nat.zero_le n)).inv (by wt)
  | succ N ih =>
    obtain ⟨Y,x,c,i⟩ := ih (X := fun n => X (n+1)) (d := fun n => d (n+1))
      (fun n => td (n+1)) (fun n hn => hi _ (Nat.succ_le_succ hn))
    refine ⟨Y, fun n => Nat.casesOn n (x 0 ⊚ d 0) x, ⟨?_,?_⟩, ?_⟩
    · rintro (_|n)
      · exact (c.on 0).comp (td 0)
      · exact c.on n
    · rintro (_|n)
      · rfl
      · exact c.comm n
    · rintro (_|n) le
      · exact (Nat.not_succ_le_zero _ le).elim
      · exact i n (Nat.le_of_succ_le_succ le)

theorem build_eventually (td : ∀ n, d n :ₒ X n ⟶ X (n+1))
    (hi : ∀ᶠ n in atTop, (d n).Iso) :
    ∃ Y x, Cocone X d Y x ∧ ∀ᶠ n in atTop, (x n).Iso := by
  obtain ⟨N,h⟩ := eventually_atTop.mp hi
  obtain ⟨Y,x,c,i⟩ := build td N h
  exact ⟨_,_,c,(eventually_ge_atTop N).mono i⟩

end Cocone
end OAI.NumberTheory.BSD.RADCOM.WallRep.Stab
