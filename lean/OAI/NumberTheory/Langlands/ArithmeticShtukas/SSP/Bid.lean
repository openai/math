module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Contest
public import OAI.Probability.Langlands.Amal.Pins

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

open Probability.Langlands

/-!
# Scoring criterion at the table

A separation of concerns. We isolate what active slot constructions
must hand to a score argument for `Race.Wins`.
-/

open Filter Topology
open scoped Ac

variable {Λ : Type}

def wrap {A : Ac} [Tensor A] {Ω : Store} {X : Stock A Ω}
    (x : Λ → Shelf X) : Amal.Tuple Λ X.C :=
  ⟨X.F (tUnit A),x⟩

namespace Race

variable {E : RaceFrames} {H : Ac.{0}} [Tensor H] {Ω : Store.{0}} {V : Stock H Ω}

def Loud (q : Race Λ E V) (x : Λ → E.Field → Shelf V) : Prop :=
  ∃ a, 0 < a ∧ ∀ᶠ p in E.pF.f, (q p fun l k => x l ⟨p,k⟩).Loud a

variable {Δ : Type} {D : UFrame Δ}

def Still (q : Race Λ E V) (D : UFrame Δ) (y : Δ → Λ → E.Field → Shelf V) : Prop :=
  ∀ᶠ d in D.f, ∀ᶠ p in E.pF.f, q.Silent p (fun l k => y d l ⟨p,k⟩)

variable [Serre.Available.{0}] [Abel H] [Measured H] [TensorMeasured H]
  {v : V.F.Scales 1} (t : Session (E.tableF D) V v) (r : Session E.fieldF V v)

def served (x : Δ → Λ → E.Field → Shelf V) (l : Λ) : Shelf t.stock :=
  entry t (fun i => x i.1.2.1 l ⟨i.1.2.2,i.2⟩)

/-- The field contents give x at the table (for any choice of representatives). -/
def Plated (contents : Δ → Λ → Shelf r.stock) (x : Λ → Shelf t.stock) : Prop :=
  ∀ a : Δ → Λ → E.Field → Shelf V,
    (∀ d l, entry r (a d l) = contents d l) → served t a = x

/-- Table tuple pair presented in the field (free to choose
representatives), most of the time as a filtered pair. -/
def Striped (x y : Λ → Shelf t.stock) : Prop :=
  ∃ a b, Plated t r a x ∧ Plated t r b y ∧
    ∀ᶠ d in D.f, (wrap (a d)).Filtered (wrap (b d))

variable {t} {A : Ac.{0}} [Tensor A] {X : Stock A (Depot E.sF Ω)} [X.Sound]
  {g : Gate X t.stock} {core : Ω.Region}

/-- A prize admits asymmetric paired readings. -/
def Nominee (q : Race Λ E V)
    (p : Prize Λ g (fun i => i.1.1) core) : Prop :=
  ∃ x y, q.Loud x ∧ q.Still D y ∧
    ∀ σ, ∃ a, Fixed core a ∧ Fixed core (p.color σ) ∧
      g.Sync a (p.color σ) ∧
      Striped t r a (p.color σ) ∧
      (wrap a).Same (wrap (if σ 0 = 0 then served t (fun _ => x) else served t y))

end Race

class BidAPI : Prop where
  loud {Λ : Type} [Finite Λ] {E : RaceFrames} {H : Ac.{0}} [Tensor H]
      {Ω : Store.{0}} {V : Stock H Ω} {q : Race Λ E V} :
    q.Source → ∃ x, q.Loud x
  wins [Serre.Available.{0}] {Λ : Type} [Finite Λ] {E : RaceFrames} {H : Ac.{0}}
      [Tensor H] [Abel H] [Measured H] [TensorMeasured H]
      {Ω : Store.{0}} {V : Stock H Ω} [V.Sound]
      {Δ : Type} {D : UFrame Δ} {v : V.F.Scales 1}
      {t : Session (E.tableF D) V v} {r : Session E.fieldF V v}
      {A : Ac.{0}} [Tensor A] {X : Stock A (Depot E.sF Ω)} [X.Sound]
      {g : Gate X t.stock} {core : Ω.Region}
      {q : Race Λ E V} {p : Prize Λ g (fun i => i.1.1) core} :
    q.Source → q.Nominee r p → q.Wins p

end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
