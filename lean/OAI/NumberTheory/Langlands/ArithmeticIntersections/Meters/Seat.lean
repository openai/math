module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PreviewDress

/-!
# Observation at a sample
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith _root_.Filter Measurements Selection Lab Lantern
open scoped SG _root_.Topology

variable {rawFog : UFrame ℕ} [RawFree rawFog] [VerticalSystem]
variable {U : UFrame ℕ} {p : Nat.Primes} {T : PlaceTower}
variable {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C}

/-- One seat from which we see all measured registers at a prime,
in one LMS. -/
structure Seat (T : PlaceTower) (U : UFrame ℕ) (p : Nat.Primes) (S : LMS C)
    extends Look T U p where
  rig : SGFun (Stock U) (Row.core C)
  Sees {A : Stock U} : Gleam p A → S (rig.row A) → Prop
  base (A) : Sees (Gleam.base p A) 0
  congr {A : Stock U} {x} {a b : Gleam p A} :
    Sees a x → (∀ᶠ j in f, a j = b j) → Sees b x
  length {A : Stock U} {x y} {a b : Gleam p A} :
    Sees a x → Sees b y → Tendsto (fun j => dist (a j) (b j)) f (𝓝 (dist x y))
  snow {A : Stock U} {x y} {a b : Gleam p A} :
    Sees a x → Sees b y → (∀ᶠ j in f, Snow (a j) (b j)) → Snow x y
  duo {A B : Stock U} {x y} {a : Gleam p A} {b : Gleam p B} :
    Sees a x → Sees b y → Sees (Gleam.pair a b) (S.act (rig.mulIso A B) (S.mul x y))

  wire {A B : Stock U} {x} {a : Gleam p A} {b : Gleam p B} (g : GA A B) :
    Sees a x → toLook.links g a b → Sees b (S.act (rig.iso g) x)
  afford {A : Stock U} {a : Gleam p A} : Affordable U a → ∃ x, Sees a x

namespace Seat

variable (r : Seat T U p S)

@[no_expose] def read {A : Stock U} (a : Gleam p A) : S (r.rig.row A) :=
  Classical.epsilon (r.Sees a)

lemma sees {A : Stock U} {a : Gleam p A} (h : Affordable U a) : r.Sees a (r.read a) :=
  Classical.epsilon_spec (r.afford h)

lemma square {A : Stock U} {x y} {a b : Gleam p A} {v : ℝ}
    (hx : r.Sees a x) (hy : r.Sees b y)
    (h : Tendsto (fun j => dist (a j) (b j) ^ 2) r.f (𝓝 v)) : dist x y ^ 2 = v := by
  have := r.ne
  exact tendsto_nhds_unique ((r.length hx hy).pow 2) h

lemma unique {A : Stock U} {x y} {a : Gleam p A} (hx : r.Sees a x) (hy : r.Sees a y) :
    x = y := by
  suffices dist x y ^ 2 = 0 by simpa using this
  exact r.square hx hy (by simp [tendsto_const_nhds])

variable {V : UFrame ℕ}

/-- Frame-equated seat; observation of gleams unchanged definitionally. -/
@[implicit_reducible]
def reseat (h : U = V) : Seat T V p S where
  f := r.f
  ne := r.ne
  sky := by subst V; exact r.sky
  v := r.v
  level := r.level
  rig :=
    { obj := r.rig.obj
      map g := r.rig.map (rehomeGate h.symm g)
      map_id := by subst V; exact r.rig.map_id
      map_seq := by subst V; exact r.rig.map_seq
      mul := r.rig.mul
      unit := r.rig.unit
      mul_nat := by subst V; exact r.rig.mul_nat
      assoc := by subst V; exact r.rig.assoc
      braid := by subst V; exact r.rig.braid
      lunit := by subst V; exact r.rig.lunit
      runit := by subst V; exact r.rig.runit }
  Sees := r.Sees
  base := r.base
  congr := r.congr
  length := r.length
  snow := r.snow
  duo := r.duo
  wire := by subst V; exact r.wire
  afford := by subst V; exact r.afford

end Seat
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
