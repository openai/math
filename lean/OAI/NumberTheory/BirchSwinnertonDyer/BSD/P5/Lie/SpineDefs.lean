module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.FlowDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol.Bridge

/-!
# Unary evaluation spine

We introduce an abstract interface for carrying path-mask estimates
through Betti evaluation from slots to bead. There are ports at a ladder
of Archimedean pole heights. Sectorwise mixtures of coefficients (motions)
act on-slot at a cost in steps up that ladder, and on-bead.

The basic estimates here are on-slot.

* `Pace`: through all durations, tame at given parameter (+ log duration);
* `Dark`: Pace at n, and ultra-small at N.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie

open P4.Hol

variable {p : Nat.Primes}

structure Spine (O : Ops p) (M : Type*) [Ring M] (s : Log.Shape) where
  /-- Evaluation ports. -/
  port : ℕ → Port O s
  /-- Arithmetic action on bead. -/
  band : M →ₙ+* Matrix s s O.A
  /-- Sector scalars on bead. -/
  theta : Sec ℝ →ₙₐ[ℝ] Matrix s s O.R
  /-- Mixed band action. -/
  mix : Sec M →ₙ+* Matrix s s O.R
  /-- Admissible for shift d (at any source port). -/
  allowed : ℕ → AddSubgroup (Sec M)
  /-- Slot action: source height k to target height l, at duration j. -/
  slot (k l j : ℕ) : Sec M → Matrix ((port l).slot j) ((port k).slot j) O.A

namespace Spine

variable {O : Ops p} {M : Type*} [Ring M] {s : Log.Shape} (S : Spine O M s)

/-- Admissibility between the given heights. -/
def toll (k l : ℕ) (f : Sec M) : Prop := k ≤ l ∧ f ∈ S.allowed (l-k)

abbrev over (k l j : ℕ) (f : Sec M) := O.Rm (S.slot k l j f)

section

variable {I : Type*}

/-- Tame through all slot durations (there is no count over heights here:
we always fix heights). -/
structure Pace (u : I → ℝ) (d : ℕ) (f : I → Sec M) : Prop where
  mem (i) : f i ∈ S.allowed d
  tame (k l : ℕ) (h : k+d ≤ l) :
    O.Tame (paced u) (fun x => S.over k l x.2 (f x.1))

abbrev Base (n : I → ℕ) := S.Pace (fun i => n i)

/-- Slot action at goal duration. -/
abbrev final (k l n : ℕ) := S.over k l (N n)

/-- Also ultra-small at goal. -/
structure Dark (n : I → ℕ) (d : ℕ) (f : I → Sec M) : Prop
    extends S.Pace (fun i => n i) d f where
  ultra (k l : ℕ) (h : k+d ≤ l) : O.Ultra n (fun i => S.final k l (n i) (f i))

end

/-- Spine laws for estimates and evaluation. -/
class Laws : Prop where
  regular (k) : (S.port k).Regular
  split (k) : ∃ x, (S.port k).Shows x (S.mix 1)
  mix_const (m) : S.mix (LocallyConstant.const _ m) = O.Rm (S.band m)
  mix_int (φ : Sec ℤ) :
    S.mix (φ.map (Int.cast : ℤ → M)) = S.theta (φ.map (Int.cast : ℤ → ℝ))
  commute (φ f) : Commute (S.theta φ) (S.mix f)
  allow_mono : Monotone S.allowed
  allow_mul {d e f g} : f ∈ S.allowed d → g ∈ S.allowed e → f * g ∈ S.allowed (d + e)
  one : S.Pace (0 : Unit → ℝ) 0 (fun _ => 1)
  slot_add {k l f g} (j) : S.toll k l f → S.toll k l g →
    S.slot k l j (f+g) = S.slot k l j f + S.slot k l j g
  slot_mul {k l m f g} (j) : S.toll l m f → S.toll k l g →
    S.slot k m j (f*g) = S.slot l m j f * S.slot k l j g
  rel {k l f} : S.toll k l f →
    (S.port k).Rel (S.port l) (fun j => S.over k l j f) (S.mix f)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Spine
