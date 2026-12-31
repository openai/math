module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Console.Proscenium
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Swatch

/-!
# Dress rehearsal
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith _root_.Filter Measurements Selection Lab Lantern
open scoped SG _root_.Topology

variable {U : UFrame ℕ} {K : LabelKit}
variable {p : Nat.Primes}

namespace Rack
variable (o : Loom K) (c : Crown U o.proto)

abbrev slot (t : PosReal) (A : Lab K) : Stock U :=
  c.shelf (o.grid.part t A)

abbrev lace {X Y Z : Lab o.proto.kit} (g : Gate (X.prod Y) Z) :
    GA (c.shelf X ⋄₉ c.shelf Y) (c.shelf Z) :=
  c.mul X Y ≫₉ c.gate g

def tie (s : Slice) (A : Lab K) :
    GA (slot o c s.lhs A ⋄₉ slot o c s.rhs A) (slot o c s.total A) :=
  lace o c (o.grid.combine s A)

def mix (t) (A B : Lab K) :
    GA (slot o c t A ⋄₉ slot o c t B) (slot o c t (A.prod B)) :=
  lace o c ((o.grid.part t).mul _ _)

def turn (t) {A B : Lab K} (g : Gate A B) :
    GA (slot o c t A) (slot o c t B) :=
  c.gate ((o.grid.part t).gate g)

def Crop {A : Lab K} (x : ∀ t, Gleam p (slot o c t A)) : Prop :=
  ∀ s, ∀ᶠ j in sky U p, ∃ g, Stack.Shows j.n (tie o c s A) g ∧
    j.wire g (j.couple (x s.lhs j) (x s.rhs j)) = x s.total j
end Rack

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rack
variable {o : Loom K} {c : Crown U o.proto} {σ : Script K}

structure Tailor (o : Loom K) (c : Crown U o.proto) (σ : Script K) where
  sample {p : Nat.Primes} (i : σ.samples.Name p) (t) : Gleam p (slot o c t (σ.samples.lab i))
  shot (i : σ.shots.Name) (t) : Grant (slot o c t (σ.shots.lab i))

namespace Tailor

variable (a : Tailor o c σ)

structure PaidUp [VerticalSystem] (E : Finset Nat.Primes) (sch : Story.Schedule) : Prop where
  afford {p : Nat.Primes} (hp : p ∈ E) (i : σ.samples.Name p) (t) : Affordable U (a.sample i t)
  sailed (i t) : (a.shot i t).Sailed E U.f (t.val * σ.shots.mass i)
  paid (i t b) (hb : b ∈ σ.shots.budget i) : (a.shot i t).Paid E sch U.f (t.val * b)
  listed (i t) : (a.shot i t).Listed
  crop_sample {p : Nat.Primes} (hp : p ∈ E) (i : σ.samples.Name p) : Crop o c (a.sample i)
  crop_shot {p : Nat.Primes} (hp : p ∈ E) (i) (h : ℝ) (hn : 0 ≤ h) :
    Crop o c (fun t => (a.shot i t).glimpse p h)

variable {B : Base} [HaveSun] [Full B.R]
variable (d : Console U B) (E : Finset Nat.Primes)

@[no_expose] def tape : Tape (d.mount E o c) σ where
  sample t _ i := Classical.epsilon (d.Recorded (a.sample i t))
  shot t i := Classical.epsilon (d.Projected E (a.shot i t))

@[instance_reducible] def wear : Swatch B o σ := ⟨_, a.tape d E⟩

variable {E a d} {T : PlaceTower} {sch : Story.Schedule} [VerticalSystem]
variable (g : a.PaidUp E sch) (b : d.Broadcasting E T sch)
include g b

lemma PaidUp.sampled (hp : p ∈ E) (i : σ.samples.Name p) (t) :
    d.Recorded (a.sample i t) ((a.tape d E).sample t i) :=
  Classical.epsilon_spec (b.record hp (g.afford hp i t))

lemma PaidUp.filmed (i t) :
    d.Projected E (a.shot i t) ((a.tape d E).shot t i) := by
  obtain ⟨r,hr⟩ := σ.shots.nonempty i
  obtain ⟨x,hx,_⟩ := b.flag (g.sailed i t) (g.paid i t r hr) (g.listed i t)
  exact Classical.epsilon_spec (p := d.Projected E (a.shot i t)) ⟨x,hx⟩

end Tailor
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
