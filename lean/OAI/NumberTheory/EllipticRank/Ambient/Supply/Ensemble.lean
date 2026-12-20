module

public import OAI.NumberTheory.EllipticRank.Ambient.Menu.Usher
public import OAI.NumberTheory.RankCircuits.Frost.Coat

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

namespace Rect

open Frost Real NumberField Module DeskTheory Usher

variable {K L J : Type} [Field K] [NumberField K] {S : Scene}
  {P : Setup K S} {α : Type}

local notation "D" => (finrank ℚ K : ℝ)
local notation "C" => (D * Nat.card L)
local notation "ΣK" => Gal(K/ℚ)

def bound (k : Kit K) (u : J → ℝ) (v : ℝ) (p : Letter K L J) : Prop :=
  (∀ j, Frost.Fits k (u j) (p.1 j)) ∧ Frost.Fits k v p.2

theorem fits_mono {k : Kit K} {u v : ℝ} {x : Rod K L}
    (h : Frost.Fits k u x) (l : u ≤ v) : Frost.Fits k v x :=
  fun i => (h i).trans (exp_le_exp.mpr l)

theorem bound_mono {k : Kit K} {u u' : J → ℝ} {v v' : ℝ} {p : Letter K L J}
    (h : bound k u v p) (l : ∀ j, u j ≤ u' j) (l' : v ≤ v') : bound k u' v' p :=
  ⟨fun j => fits_mono (h.1 j) (l j),fits_mono h.2 l'⟩

variable [PrismAPI] [IsGalois ℚ K] [Fintype L] [Fintype J]

variable (P)

def mark (n : ℕ) (s : Stamp) (A : Cols K L J) (d : 𝓞 K) :
    Mark P (Letter K L J) :=
  Mark.all fun σ => Mark.all fun i =>
    (hue P n s σ).pull ((Pi.evalAddMonoidHom _ i).comp (form A d σ))

/-- A batch of letters on a desk, obeying the mark and box constraints
(for stripes take a coherent denominator). Here `u,v` are raw log widths. -/
abbrev Batch (k : Kit K) (n : ℕ) (s : Stamp) (A : Cols K L J) (d : 𝓞 K)
    (u : J → ℝ) (v : ℝ) :=
  Load (mark P n s A d) (bound k u v)

end Rect
end OAI.NumberTheory.EllipticRank.Casting
