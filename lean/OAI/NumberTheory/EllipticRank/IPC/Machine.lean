module

public import OAI.NumberTheory.EllipticRank.LEX.Tap
public import OAI.NumberTheory.EllipticRank.LEX.Seat
public import OAI.NumberTheory.EllipticRank.Gems.Shape

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical

/-- A translator machine on this shape grid in this LEX price system. -/
structure Machine (E : Env) (g : Grid) where
  Typed (α : Shape g) (x : E.Ω → α.Label) : Prop
  dummy (α : Shape g) : Station E.C α.Label
  F : Type
  fuel : Station E.C F
  delay : ℝ
  T (f : E.Seat fuel) (α : Shape g) (x : E.Ω → α.Label) : E.Ω → α.Label

namespace Machine

variable {E : Env} {g : Grid} (M : Machine E g)

/-- Compatibility conditions not involving activation or forward propagation fees. -/
structure Works : Prop where
  typed_pi {ι : Type} [Finite ι] {α : ι → Shape g}
      {x : ∀ i, E.Ω → (α i).Label}
      (h : ∀ i, M.Typed (α i) (x i)) :
    M.Typed (.pi α) (fun w r i => x i w r)
  typed_map {α β : Shape g} {x} (hx : M.Typed α x) (a : α.Hom β) :
    M.Typed β (fun w r => a (x w r))

  capacity (α x) (hx : M.Typed α x) (s t : ℝ) (h : s ≤ t) (τ : E.Trace) :
    τ.May (tap x t) (tap x s) ((t - s) * α.vol)

  dummy_rate (α) : E.rate (M.dummy α) = α.vol
  dummy_ht (α) : E.ht (M.dummy α) = 0
  dummy_typed (α) (z : E.Seat (M.dummy α)) : M.Typed α z.sym
  fuel_ht : E.ht M.fuel = 0

  translate (f α x) (hx : M.Typed α x) : M.Typed α (M.T f α x)
  symmetry (π : E.Perm) (f α x) (hx : M.Typed α x) :
    M.T (f.perm π) α (x ∘ π.act) = M.T f α x ∘ π.act
  known (f α x) (hx : M.Typed α x) (τ : E.Trace) :
    τ.Live (tap x + tap f.sym) (M.T f α x)
  linearity (f) {α β : Shape g} {x} (hx : M.Typed α x) (a : α.Hom β)
      (d : ℝ) (τ : E.Trace) :
    τ.May (tap
      ((M.T f β (fun w r => a (x w r))) - (fun w r => a (M.T f α x w r))) d)
      0

/-- Per-shape forward propagation. -/
def Forward (α : Shape g) (fee : ℝ) : Prop :=
  ∀ f x, M.Typed α x → ∀ t b (τ : E.Trace),
    τ.May (tap (M.T f α x) (t + b)) (tap x t + tap f.sym (M.delay * b))
      ((|t| + |b|) * fee)

def Active (α : Shape g) (fee : ℝ) : Prop :=
  ∀ (f : E.Seat M.fuel) (z : E.Seat (M.dummy α)), f.root ≠ z.root →
    α.vol ≤ (Trace.start {f.root, z.root}).H
      (tap z.sym + tap f.sym) (M.T f α z.sym) + fee

end Machine
end OAI.NumberTheory.EllipticRank.IPC
