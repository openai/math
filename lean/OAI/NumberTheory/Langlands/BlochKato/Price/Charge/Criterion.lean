module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Room
import OAI.NumberTheory.Langlands.BlochKato.Price.Pre.Semiring
import OAI.NumberTheory.Langlands.BlochKato.Price.Region
import OAI.NumberTheory.Langlands.BlochKato.Price.Wire
import OAI.NumberTheory.Langlands.BlochKato.Price.Growth

/-!
# Criterion: coarse triangle is enough
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Charge
open scoped Classical
variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}

private lemma follows {C : Pre O K s} {h : C.V → ℝ}
    (act : ∀ i a x, h (C.act i a x) ≤ h x)
    {x y} (le : C.bill x ≤ C.bill y) : h x ≤ h y := by
  obtain ⟨p,hp,a,rfl⟩ := Pre.supply_iff.mp (Pre.bill_le_iff.mp le)
  clear le hp
  induction p using Finset.induction_on with
  | empty => simp
  | @insert i p hi ih =>
    rw [C.op_insert hi, Module.End.mul_apply]
    exact (act _ _ _).trans ih

private lemma finite_tag [Finite s] [Nonempty s] (C : Pre O K s) (h : C.V → ℝ)
    (nn : ∀ x, 0 ≤ h x) (zero : h 0 = 0) (unit : h C.u = 1)
    (prod : ∀ x y, h (C.t x y) = h x * h y)
    (act : ∀ i a x, h (C.act i a x) ≤ h x)
    {B : ℝ} (bound : ∀ x y, h (x+y) ≤ B * max (h x) (h y))
    {p : Finset I} (hp : (↑p : Set I) = s) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ x y, h (C.pair p x y) = soft d (h x) (h y) := by
  let f (a : C.Doc Unit) := h (a.rep ())
  have e (x) : f (C.bill x) = h x := by
    have eq : C.bill ((C.bill x).rep ()) = C.bill x := Pre.note_rep _
    exact (follows act eq.le).antisymm (follows act eq.ge)
  let g : C.Doc Unit →*₀ ℝ := {
    toFun := f
    map_zero' := (e 0).trans zero
    map_one' := (e C.u).trans unit
    map_mul' a b := by
      obtain ⟨a,rfl⟩ := C.bill_surjective a
      obtain ⟨b,rfl⟩ := C.bill_surjective b
      rw [← C.bill_t,e,e,e,prod] }
  have e (x) : g (C.bill x) = h x := e x
  have good : Growth.Good g := by
    refine ⟨fun _ => nn _, fun a b => ?_, B, fun a b => ?_⟩
    · suffices Monotone g from this (le_add_of_nonneg_right b.zero_le)
      intro x y le
      obtain ⟨x,rfl⟩ := C.bill_surjective x
      obtain ⟨y,rfl⟩ := C.bill_surjective y
      rw [e,e]
      exact follows act le
    · obtain ⟨a,rfl⟩ := C.bill_surjective a
      obtain ⟨b,rfl⟩ := C.bill_surjective b
      rw [← C.bill_pair hp,e]
      refine (bound _ _).trans_eq ?_
      simp only [← e,C.bill_tag]
  obtain ⟨d,hd,law⟩ := good.soft_law
  exact ⟨d,hd,fun x y => by simp only [← e,C.bill_pair hp,law]⟩

/-- Build a Charge using only a coarse triangle bound on every finite patch. -/
def make (C : Pre O K s) (h : C.V → ℝ)
    (nn : ∀ x, 0 ≤ h x) (zero : h 0 = 0) (unit : h C.u = 1)
    (prod : ∀ x y, h (C.t x y) = h x * h y)
    (act : ∀ i a x, h (C.act i a x) ≤ h x)
    (bound : ∀ p : Finset I, Active s p → ∃ B, ∀ x y,
      C.Lives p x → C.Lives p y → h (x+y) ≤ B * max (h x) (h y)) :
    Charge C where
  h := h
  nn := nn
  zero := zero
  unit := unit
  prod := prod
  act := act
  tag {p} hp := by
    obtain ⟨B,b⟩ := bound p hp
    have : Nonempty (↑(↑p : Set I)) := by obtain ⟨x,hx⟩ := hp.1; exact ⟨x,hx⟩
    let r := C.region hp.2
    obtain ⟨d,hd,e⟩ := finite_tag r.pre (fun x => h (r.inc x))
      (fun _ => nn _) zero unit (fun _ _ => prod _ _) (fun _ _ _ => act _ _ _)
      (B := B) (fun x y => b (r.inc x) (r.inc y) x.2 y.2) (p := p) rfl
    refine ⟨d,hd, fun x y hx hy => ?_⟩
    have t := e ⟨x,hx⟩ ⟨y,hy⟩
    rw [r.inc_pair (Set.Subset.refl _)] at t
    exact t

/-- Build a Charge by controlling pairing at one patch (e.g. whole extent). -/
def ofPair (C : Pre O K s) (h : C.V → ℝ)
    (nn : ∀ x, 0 ≤ h x) (zero : h 0 = 0) (unit : h C.u = 1)
    (prod : ∀ x y, h (C.t x y) = h x * h y)
    (act : ∀ i a x, h (C.act i a x) ≤ h x)
    (q : Finset I) (B : ℝ)
    (bound : ∀ x y, h (C.pair q x y) ≤ B * max (h x) (h y)) :
    Charge C :=
  make C h nn zero unit prod act fun _ _ =>
    by exact ⟨B, fun x y _ _ => (follows act (C.bill_add_pair q x y)).trans (bound x y)⟩

end Charge

end OAI.NumberTheory.Langlands.BlochKato.Price
