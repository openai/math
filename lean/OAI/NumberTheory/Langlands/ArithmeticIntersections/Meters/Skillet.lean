module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny.TinyPull

/-!
# Pulling dishes from the floor to drawers
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


open Tiny

section
variable {C : Ac.{0}} [Tensor C] [Rows C] {Ω : Type} {S : Ω → LMS C}

/-- A measurable raw calculation. -/
def Hot (e : Dish S) (A : Row C) (x : ∀ i, S i A) : Prop :=
  e.cooks.has x

lemma Hot.iso {e : Dish S} {A B : Row C} {x : ∀ i, S i A} {y : ∀ i, S i B}
    (g : A.Iso B) (h : ∀ i, (S i).act g (x i) = y i) (hy : Hot e B y) : Hot e A x := by
  have : x = fun i => (S i).act g.symm (y i) :=
    funext fun i => by rw [← h,(S i).act_symm_act]
  rw [this]
  exact e.cooks.act hy _

end

variable {rawFog : UFrame ℕ} [RawFree rawFog]
open Arith Measurements Filter
open scoped Ac SG PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] [Full B.R]
variable [HaveSys] {p : Nat.Primes}

namespace Press.Foyer

open Tiny

variable {d : Press B} (j : d.Foyer) (rd : d.Ready)
variable (e : Dish (fun i : d.c.Sky p => (j.k i).S))
variable (n : ℕ)

open Floor

abbrev Cases (d : Press B) (p : Nat.Primes) (n : ℕ) :=
  (i : d.c.Sky p) → ((d.c.harp i).film (d.L n)).price.Recovery


@[implicit_reducible] def cases : Cases d p n :=
  fun i => pull j.R (rd.lawful n i) (rd.results n i) (j.lawful i) (j.res i) (j.k i)

lemma cases_eq : (j.cases rd n : Cases d p n) = d.k n :=
  funext fun i => (j.draws n i _ _).symm

def pan : Dish (fun i : d.c.Sky p => (d.k n i).S) :=
  Eq.rec (motive := fun (k : Cases d p n) _ => Dish (fun i => (k i).S))
    (Tables.dish (take _ _) e) (j.cases_eq rd n)

lemma pan_ind (P : ∀ k : Cases d p n, Dish (fun i => (k i).S) → Prop)
    (h : P (j.cases rd n) (Tables.dish (take _ _) e)) :
    P (d.k n) (j.pan rd e n) :=
  Eq.rec (motive := fun k h => P k (Eq.rec (motive := fun (k' : Cases d p n) _ =>
    Dish (fun i => (k' i).S)) (Tables.dish (take _ _) e) h)) h (j.cases_eq rd n)

lemma pan_σ : (j.pan rd e n).σ = e.σ :=
  j.pan_ind rd e n (fun _ b => b.σ = e.σ) rfl

lemma pan_plump (h : Plump e) : Plump (j.pan rd e n) :=
  j.pan_ind rd e n (fun _ => Plump) (Tables.plump _ h)

lemma pan_semiplump (h : Semiplump e) : Semiplump (j.pan rd e n) :=
  j.pan_ind rd e n (fun _ => Semiplump) (Tables.semiplump _ h)

lemma pan_hot (A : Row (d.L n).cat) (x : ∀ k : Cases d p n, ∀ i, (k i).S A)
    (h : Hot e ((take _ j.R).row A) (x (j.cases rd n))) :
    Hot (j.pan rd e n) A (x (d.k n)) :=
  j.pan_ind rd e n (fun k b => Hot b A (x k)) h


theorem pan_small (i) :
    ((j.pan rd e n).small i).system = (e.small i).system.pull (take (d.L n) j.R) :=
  j.pan_ind rd e n (fun _ b =>
    (b.small i).system = (e.small i).system.pull (take (d.L n) j.R)) rfl

end Press.Foyer
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
