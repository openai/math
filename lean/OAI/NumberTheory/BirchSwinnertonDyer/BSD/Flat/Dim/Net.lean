module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Sim
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Trivalent networks extracted from Sim witnesses. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section

namespace BSD.Flat.Dim

/-- Signed ternary CSP; with SIMD lanes in L, output pins P. -/
structure Net3 (L P : Type) [Masks L] where
  V : Type
  T : Type
  [fv : Fintype V]
  [ft : Fintype T]
  gate : T → Gate3 L
  read : T → Fin 3 → V
  pin : P → V

namespace Net3

attribute [instance] fv ft

variable {L P : Type} [Masks L] (n : Net3 L P)

/-- Assignments. -/
abbrev Vars := n.V → L → Bool

def pins (x : n.Vars) : L → P → Bool := fun l p ↦ x (n.pin p) l

variable [Add L] [Fintype L]

def sign (x : n.Vars) : ℚ :=
  ∏ t, (n.gate t).eval (fun i ↦ x (n.read t i))

open scoped Classical in
noncomputable def val (y : L → P → Bool) : ℚ :=
  ∑ x, if n.pins x = y then n.sign x else 0

end Net3

end BSD.Flat.Dim

end

namespace BSD.Flat.Dim.Cir.Film

open scoped Classical
open Fintype

variable {Ω L : Type} [Masks L] [AddMonoid L] [Fintype L] (F : Film Ω L)

-- Include constants as variables.
def vars : Ports Ω L :=
  {r | r ∈ F.ports ∨ ∃ b, r = fun _ _ => b}

/-- Free variables: not touched by gates, not constants. -/
def loose : Ports Ω L :=
  {r | r ∈ F.ports ∧ r ∉ F.sheet.ports ∧ ¬ ∃ b, r = fun _ _ => b}

-- When there's a witness, all assignments to loose variables occur.
theorem loose_allowed (ω : Ω) (x : F.loose → L → Bool) :
    ∃ z, ∀ r : F.loose, r.1 z = x r := by
  let f : Oracle Ω L :=
    { run := fun s => if h : s ∈ F.loose then x ⟨s,h⟩ else s ω
      const := fun b => _root_.dite_eq_right (fun h => h.2.2 ⟨_,rfl⟩) }
  have e t i : f.run (F.sheet.read t i) = F.sheet.read t i ω :=
    _root_.dite_eq_right (fun h => h.2.1 ⟨_,_,rfl⟩)
  have pass : F.sheet.pass f := by
    intro t
    simp_rw [e]
    exact F.sheet.actual t ω
  obtain ⟨z,hz,_⟩ := F.cert f pass
  exact ⟨z,fun r => (hz _ r.2.1).symm.trans (_root_.dite_eq_left r.2)⟩

def varConst (b : Bool) : F.vars := ⟨fun _ _ => b, .inr ⟨_,rfl⟩⟩
def varRead (t : F.sheet.T) (i : Fin 3) : F.vars :=
  ⟨F.sheet.read t i,.inl (F.uses ⟨_,_,rfl⟩)⟩

lemma size_vars [Fintype Ω] {c : ℕ}
    (s : F.sheet.size ≤ c) (n : card Ω ≤ 2 ^ (c * card L)) :
    card F.vars ≤ 4*c + 2 := by
  have a : card F.loose ≤ c := by
    cases isEmpty_or_nonempty Ω with
    | inl _ =>
      have : IsEmpty F.loose :=
        ⟨fun r => r.2.2.2 ⟨false,funext (fun ω => isEmptyElim ω)⟩⟩
      simp
    | inr h =>
      obtain ⟨ω⟩ := h
      have q : Function.Surjective (fun z => fun r : F.loose => r.1 z) := by
        intro x
        obtain ⟨z,hz⟩ := F.loose_allowed ω x
        exact ⟨z,funext hz⟩
      have l := (card_le_of_surjective _ q).trans n
      rw [card_fun,card_fun,card_bool,← pow_mul,
        mul_comm (card L), Nat.pow_le_pow_iff_right (by decide)] at l
      exact Nat.le_of_mul_le_mul_right l card_pos
  let g : (Bool ⊕ (F.sheet.T × Fin 3 ⊕ F.loose)) → F.vars :=
    Sum.elim F.varConst (Sum.elim (fun i => F.varRead i.1 i.2) (fun r => ⟨r.1,.inl r.2.1⟩))
  have q : Function.Surjective g := by
    rintro ⟨r,hr⟩
    by_cases b : ∃ b, r = fun _ _ => b
    · obtain ⟨b,rfl⟩ := b; exact ⟨.inl b,rfl⟩
    by_cases t : r ∈ F.sheet.ports
    · obtain ⟨i,j,rfl⟩ := t; exact ⟨.inr (.inl (i,j)),rfl⟩
    have p : r ∈ F.ports := Or.resolve_right hr b
    exact ⟨.inr (.inr ⟨r,p,t,b⟩),rfl⟩
  refine (card_le_of_surjective _ q).trans ?_
  rw [card_sum,card_sum,card_prod,card_fin,card_bool]
  unfold Sheet.size at s
  omega

public lemma size_ports [Fintype Ω] [Fintype F.ports] {c : ℕ}
    (s : F.sheet.size ≤ c) (n : card Ω ≤ 2 ^ (c * card L)) :
    card F.ports ≤ 4*c + 2 :=
  le_trans (card_le_of_injective (fun r => (⟨r.1,.inl r.2⟩ : F.vars))
    (fun _ _ h => Subtype.ext (congrArg (fun r : F.vars => r.1) h))) (F.size_vars s n)

def fixGate (b : Bool) : Gate3 L where
  table _ x := if x 0 = b then 1 else 0
  small _ _ := by split <;> simp
  shift _ := 0
  mask _ := false
  allowed := Masks.no

lemma fix_eval (b : Bool) (x : L → Bool) :
    (fixGate b).eval (fun _ => x) = if x = fun _ => b then 1 else 0 := by
  simp [Gate3.eval, Gate3.atLane, fixGate, Finset.prod_ite_zero, funext_iff]

def assign (ω : Ω) (r : F.vars) := r.1 ω

public lemma unique (x y : Ω) (h : ∀ r ∈ F.ports, r x = r y) : x = y :=
  (F.cert (honest x) (fun t => F.sheet.actual t x)).unique (fun _ _ => rfl) h

lemma inj : Function.Injective F.assign :=
  fun x y h => F.unique x y (fun r p => congrFun h ⟨r,.inl p⟩)

variable [Fintype Ω] {P : Type}

noncomputable def net (p : P → F.vars) : Net3 L P where
  V := F.vars
  T := F.sheet.T ⊕ Bool
  gate := Sum.elim F.sheet.gate fixGate
  read := Sum.elim F.varRead (fun b _ => F.varConst b)
  pin := p

lemma sign (p : P → F.vars) (ω : Ω) :
    (F.net p).sign (F.assign ω) = F.sheet.sign ω := by
  dsimp only [net,Net3.sign]
  rw [prod_sum_type]
  simp [assign,varConst, varRead, fix_eval,Sheet.sign]

lemma range (p : P → F.vars) (x : F.vars → L → Bool)
    (h : (F.net p).sign x ≠ 0) :
    x ∈ Set.range F.assign := by
  have xc b : x (F.varConst b) = fun _ => b := by
    have nz : (fixGate b).eval (fun _ => x (F.varConst b)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp h (Sum.inr b) (Finset.mem_univ _)
    simpa [fix_eval] using nz
  let f : Oracle Ω L :=
    { run := fun r => if h : r ∈ F.vars then x ⟨r,h⟩ else fun _ => false
      const := fun b => (_root_.dite_eq_left (F.varConst b).2).trans (xc b) }
  have e (r : F.vars) : f.run r = x r := _root_.dite_eq_left r.2
  have pass : F.sheet.pass f := by
    intro t
    rw [show (fun i => f.run (F.sheet.read t i)) = _ from funext (fun i => e (F.varRead t i))]
    exact Finset.prod_ne_zero_iff.mp h (Sum.inl t) (Finset.mem_univ _)
  obtain ⟨ω,a,_⟩ := F.cert f pass
  refine ⟨ω, funext ?_⟩
  rintro ⟨r,pr|⟨b,rfl⟩⟩
  · exact (a r pr).symm.trans (e ⟨r, .inl pr⟩)
  · exact (xc b).symm

end BSD.Flat.Dim.Cir.Film

public section
namespace BSD.Flat.Dim

variable {L : Type} [Masks L] [AddMonoid L] [Fintype L] {c : ℕ}

/-- Extraction for bit pins. -/
theorem Sim.net {P : Type} {x : (L → P → Bool) → ℚ} (h : Sim c x) :
    ∃ n : Net3 L P,
      Fintype.card n.V ≤ 4 * c + 2 ∧
      Fintype.card n.T ≤ c + 2 ∧
      n.val = x := by
  classical
  obtain ⟨Ω,_,F,r,s,n,a,k⟩ := Cir.sim_iff.mp h
  let p (i : P) : F.vars :=
    ⟨fun ω l => r ω l i,.inl (a (fun b => b i) ⟨i,_,rfl,rfl⟩)⟩
  refine ⟨F.net p,F.size_vars s n,?_,?_⟩
  · change Fintype.card (F.sheet.T ⊕ Bool) ≤ _
    rw [Fintype.card_sum,Fintype.card_bool]
    exact Nat.add_le_add_right s _
  funext y
  rw [k y,Net3.val]; symm
  refine Fintype.sum_of_injective (κ := (F.net p).Vars) F.assign F.inj _ _ ?_ ?_
  · intro b hb; split
    · exact of_not_not (fun nz => hb (F.range p b nz))
    · rfl
  · intro ω
    rw [F.sign]
    have e : (F.net p).pins (F.assign ω) = r ω := rfl
    rw [e]

end BSD.Flat.Dim

end
end OAI.NumberTheory.BirchSwinnertonDyer
