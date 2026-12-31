module

public import OAI.NumberTheory.Langlands.TiltOfCp
public import OAI.NumberTheory.Langlands.Tilt.TiltClosed
public import OAI.NumberTheory.Langlands.BLine.Line
public import OAI.NumberTheory.Langlands.Witt.Bracket

/-!
# Cyclotomic disk

We use natural log depths, so `v` on the k-th cyclotomic point is
`p^k * log p` (P5 “Cyclotomic disk”).

Normalize the primitive divisor by a unit so it is `p` modulo a tall
bracket. Contact is agreement of the normalized divisors *up to a unit*.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Cyc

open AG

variable (p : ℕ) [Fact p.Prime]

abbrev K := Tilt p (Cp p)
abbrev O := unitBall (K p)

def openDisk : Set (BLine (K p)) := {x | x 0 < 1}

def punct : Set (BLine (K p)) := {x | 0 < x 0 ∧ x 0 < 1}

variable {p}

def Disk (z : K p) := ‖z‖ < 1
def Good (z : K p) := Disk z ∧ z ≠ 0

def depth (x : BLine (K p)) : ℝ := ((p : ℝ)-1) * (-Real.log (x 0))

def v (z : K p) : ℝ := ((p : ℝ)-1) * (-Real.log ‖z‖)

/-- Frobenius steps. -/
def step (n : ℤ) : (K p) ≃+* K p := pfrobEquiv (K p) p ^ n

variable (p) in
/-- Cyclotomic point at exponent k. -/
def base (k : ℤ) : K p := (step k) ((Tilt.epsRoot p).val - 1)

open Classical in
/-- Clamp to integral. -/
def clip (z : K p) : O p := if h : z ∈ O p then ⟨z, h⟩ else 0

def E (z : K p) : AinfC p := WittVector.teichmuller p (1 + clip z)

def geom (z : K p) : AinfC p := ∑ i ∈ Finset.range p, E z ^ i

open Classical in
/-- Unit factor of the geometric sum after removing the first digit. -/
def tail (z : K p) : (AinfC p)ˣ :=
  if h : ∃ u : (AinfC p)ˣ, geom z = WittVector.teichmuller p (clip z ^ (p-1)) + p * u.val
  then h.choose else 1

/-- Normalized primitive divisor of a disk point. -/
def B (z : K p) : AinfC p := geom z * (tail z)⁻¹.val

/-- Natural log bracket. -/
abbrev ideal (p : ℕ) [Fact p.Prime] (q : ℝ) : Ideal (AinfC p) :=
  Witt.bracket p (K p) (q / Real.log p)

/-- Contact through natural log depth q. -/
def Contact (q : ℝ) (z t : K p) : Prop :=
  ∃ u : (AinfC p)ˣ, B z - u.val * B t ∈ ideal p q

/-- The p-adic power on principal units, in disk coordinates. Extended by the
identity outside the disk so that unit powers act by global isometries. -/
def action (a : ℤ_[p]) (z : K p) : K p :=
  if ‖z‖ < 1 then Filter.limUnder Filter.atTop (fun n => (1+z)^a.appr n - 1) else z

def pow (a : ℤ_[p]ˣ) (z : K p) := action a.val z

end OAI.NumberTheory.Langlands.Cyc
