module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.LiftBasic

/-!
# Alphabet of the word problem

`Letter` indexes the shared letters of §§CG, CHwords, CH, **excluding**
hatch. The word problem uses a small translation along the first
q-coordinate and both signs of a fixed-size translation there.
`Letter.elem` gives the prescription as an elementary strict lift.
-/

@[expose] public section

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three

/-- Letters for forward words.

* `small` has normalized Hamiltonian η p₁
* `trans` has ±p₁
* `cube` has ±p₁³
* `linear` is a root group element at time ±1/2

Sign parameter: `true` for the minus sign. -/
inductive Letter (d : ℕ)
  | blank
  | small
  | trans (neg : Bool)
  | cube (neg : Bool)
  | linear (r : Root d) (neg : Bool)
  deriving DecidableEq, Fintype, Inhabited

namespace Letter

variable {d : ℕ}

def shape [NeZero d] : Letter d → Shape d
  | .blank => .ct
  | .small | .trans _ => .lin (.inr 0)
  | .cube _ => .cubic (.inr 0)
  | .linear r _ => r.shape

/-- Nominal time (η = 0). -/
def nominal : Letter d → ℚ
  | .blank | .small => 0
  | .trans neg => if neg then -1 else 1
  | .cube neg => if neg then -3 else 3
  | .linear _ neg => if neg then -(1 / 2) else 1 / 2

variable {K : Type*} [CommRing K] [Algebra ℚ K]

def time (a : Letter d) (η : K) :=
  if a = small then η else algebraMap ℚ K a.nominal

def elem [NeZero d] (a : Letter d) (η : K) : Elem d K :=
  (a.shape, a.time η)

@[simp] lemma time_blank (η : K) : (blank : Letter d).time η = 0 := by
  simp [time, nominal]

@[simp] lemma time_small (η : K) : (small : Letter d).time η = η := by
  simp [time]

lemma time_zero (a : Letter d) : a.time (0 : K) = algebraMap ℚ K a.nominal := by
  by_cases h : a = small
  · simp [h, nominal]
  · rw [time, ite_eq_right h]

lemma map_time {L : Type*} [CommRing L] [Algebra ℚ L] (f : K →+* L) (a : Letter d) (η : K) :
    f (a.time η) = a.time (f η) := by
  rw [time, time]
  split
  · rfl
  · exact DFunLike.congr_fun (Subsingleton.elim (f.comp (algebraMap ℚ K)) (algebraMap ℚ L)) _

end Letter
end OAI.MathematicalPhysics.NewtonianGravity.Three

/-!
## Command alphabet (CG.1)

Alphabet used from the bottom tick to masking. Includes hatch.
For each command we need an inverse **prescription**. Thus we
also include the negative of the small translation (the one sign
suffices at the higher level, in CHwords).

For a letter the prescription as a command agrees with `Letter.elem`.
Thus in CG, unlike CHwords, the small translation is not nominally
zero: it is a nontrivial prescription too.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

inductive Cmd (d : ℕ)
  | letter (a : Letter d)
  | hatch
  | negSmall
  deriving DecidableEq, Fintype, Inhabited

variable {d : ℕ}

namespace Cmd

abbrev blank : Cmd d := .letter .blank

def isHatch (a : Cmd d) : Bool := decide (a = .hatch)

def rev : Cmd d → Cmd d
  | .letter .blank => blank
  | .letter .small => .negSmall
  | .letter (.trans b) => .letter (.trans (!b))
  | .letter (.cube b) => .letter (.cube (!b))
  | .letter (.linear r b) => .letter (.linear r (!b))
  | .hatch => .hatch
  | .negSmall => .letter .small

@[simp] lemma rev_rev (a : Cmd d) : a.rev.rev = a := by
  rcases a with (_ | _ | (_ | _) | (_ | _) | ⟨_, _ | _⟩) | _ | _ <;> rfl

def shape [NeZero d] : Cmd d → Shape d
  | .letter a => a.shape
  | .hatch => .ct
  | .negSmall => Letter.small.shape

@[simp] lemma shape_rev [NeZero d] (a : Cmd d) : a.rev.shape = a.shape := by
  rcases a with (_ | _ | _ | _ | _) | _ | _ <;> rfl

variable {K : Type*} [CommRing K] [Algebra ℚ K]

def time : Cmd d → K → K
  | .letter a => a.time
  | .hatch => fun _ => 0
  | .negSmall => fun η => -η

def elem [NeZero d] (a : Cmd d) (η : K) : Elem d K :=
  (a.shape, a.time η)

lemma time_blank (η : K) : (blank : Cmd d).time η = 0 :=
  Letter.time_blank _

@[simp] lemma time_rev (a : Cmd d) (η : K) : a.rev.time η = -a.time η := by
  have aux (t : ℚ) (b : Bool) :
      algebraMap ℚ K (if !b then -t else t) = -algebraMap ℚ K (if b then -t else t) := by
    cases b
    · exact map_neg _ _
    · exact (neg_eq_iff_eq_neg.mpr (map_neg _ _)).symm
  rcases a with (_ | _ | b | b | ⟨_, b⟩) | _ | _
  · change (blank : Cmd d).time η = -(blank : Cmd d).time η
    rw [time_blank, neg_zero]
  · exact congrArg Neg.neg (Letter.time_small _).symm
  · exact aux 1 b
  · exact aux 3 b
  · exact aux (1 / 2) b
  · exact neg_zero.symm
  · exact (Letter.time_small _).trans (neg_neg _).symm

lemma map_time {K' : Type*} [CommRing K'] [Algebra ℚ K']
    (f : K →+* K') (a : Cmd d) (η : K) :
    f (a.time η) = a.time (f η) := by
  cases a
  · exact Letter.map_time _ _ _
  · exact map_zero _
  · exact map_neg _ _

end Cmd
end OAI.MathematicalPhysics.NewtonianGravity.Three
