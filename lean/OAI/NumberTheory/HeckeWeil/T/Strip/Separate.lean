module
public import OAI.NumberTheory.HeckeWeil.T.Strip.Input

/-!
# Separate the two shores
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (soft)
open scoped Classical

namespace Strip

open Gen Gen.Ctx

variable {K : Type} [Field K] {C : Tariff K} {P : Price Site C}
variable {r L J : ℝ} {s : Finset Plane} {k : ℕ}

variable {N : Type} [Fintype N] [DecidableEq N]

variable {I O B D : Type}

namespace Cargo

local notation "R" => Rows I O B D

variable (t : Cargo K I O B D N)

/-- Blue bit read at positive shore. -/
def pos (p : t.X) := t.bit p.1

/-- Blue bit indicated at negative shore (singleton indicates dark). -/
def neg (p : t.X) := (p.2.1.map Prod.fst).elim false Sum.isLeft

/-- Activity tag away from positive shore. -/
def loadTag (p : t.X) := t.active p.2

lemma pos_has : (t.fleet r s L J).Has (hub L) t.pos :=
  fun _ _ e => congrArg t.bit (e.1 rfl)

lemma neg_has : (t.fleet r s L J).Has (hub (-J)) t.neg :=
  fun _ _ e => congrArg (fun q : Option R => q.elim false Sum.isLeft) (e.2.1.1 rfl)

lemma tag_has (a) (ha : a ∈ market r s (hub (-J))) : (t.fleet r s L J).Has a t.loadTag :=
  fun _ _ e => mail_tag ha e.2.1

/-- Output with bits agreeing. -/
def aligned (p : t.X) :=
  if t.pos p = t.neg p then t.output p.1 p.2 else 0

lemma agree (p : t.X) (hp : t.aligned p ≠ 0) : t.pos p = t.neg p := by
  by_contra h; simp [aligned, h] at hp

/-- Blue or dark part. -/
def sectionBit (b : Bool) : t.X → K := {p | t.pos p = b}.indicator t.aligned

/-- Active or auxiliary dark part. -/
def splitTag (b : Bool) : t.X → K :=
  {p | t.loadTag p = b}.indicator (t.sectionBit false)

variable [Finite I] [Finite O] [Finite B] [Finite D]

/-- Price in fleet. -/
def ship (P : Price Site C) (r : ℝ) (s : Finset Plane) (L J α : ℝ) :=
  P.score (t.fleet r s L J) (t.tax C α)

namespace Loaded

variable {t} (w : t.Loaded s k) (P) (r)
include w

lemma face_le (L J α : ℝ) :
    t.ship P r s L J α t.aligned ≤
      P.deck (t.base r s J) (t.offset C α) t.output (hub L) 0 := by
  let j (b : Bool) : ℝ := if b then 1 else 0
  have fee : (t.fleet r s L J).Score (fun p => j (t.pos p) + -j (t.neg p)) :=
    .add (.site _ (fun _ _ e => congrArg _ (t.pos_has e)))
      (.site _ (fun _ _ e => congrArg (fun b => -j b) (t.neg_has e)))
  refine P.sc_face (T := Function.uncurry t.output) (w.tax_sc α) fee ?_ ?_
  · rintro ⟨i, (_ | ⟨z, x⟩), (_ | y)⟩ hp <;>
      simp [Function.uncurry, output, Matrix.of_apply] at hp
    · simp [neg, j]; split <;> norm_num
    · simp [hp.1, pos, t.row_bit, neg]
  · intro p; unfold aligned
    cases t.pos p <;> cases t.neg p <;> simp [j, Function.uncurry]

lemma split_cost (hL : 0 < L) (hJ : 0 < J) (α : ℝ) :
    soft (J + C.c) (fun b => t.ship P r s L J α (t.splitTag b)) ≤
      t.ship P r s L J α (t.sectionBit false) + ↑(fog C r s k) :=
  conditional P hL hJ (w.tax_sc α) t.fleet_sup t.tag_has _ _

variable {P}

lemma both_cost (back : Backing P) (hL : 0 < L) (hJ : 0 < J) (α : ℝ) :
    soft (L + J + C.c + C.c)
      (fun b => t.ship P r s L J α (t.sectionBit b) + ↑(fog C r s k)) ≤
      P.deck (t.base r s J) (t.offset C α) t.output (hub L) 0 + ↑(5 * fog C r s k) := by
  have bound := separate back hL hJ (r := r) w.fleet_sep (w.tax_sc (C := C) α)
    t.fleet_sup (T := t.aligned)
    (f := t.pos) (fun _ _ _ _ e => t.pos_has e)
    (fun _ hx _ hy e => (t.agree _ hx).trans ((t.neg_has e).trans (t.agree _ hy).symm)) k
  rw [OAI.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
  refine (add_le_add bound le_rfl).trans ?_
  rw [add_assoc, ← WithBot.coe_add]
  exact add_le_add (w.face_le P r L J α) (WithBot.coe_le_coe.mpr (by linarith))

end Loaded
end Cargo
end Strip

end OAI.NumberTheory.HeckeWeil.T
