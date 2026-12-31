module

public import OAI.NumberTheory.Langlands.PulseScene

/-!
# Lattice observations

`Watch Λ A` is just an observation function on a finite register.

* `Bits` supplies the binary activation needed for the initial,
  individual scalar pieces. Independent generator bits suffice.
* `Peak` uses pointwise control in place of the log moment condition.
  Any finite observation satisfies this for some thresholds.
* `Even` is an exact finite translation symmetry; e.g., if
  uniform modulo the denominator lattice.
* `Fed` is bits plus rich monitoring for the installation induction.
  `Wide` asks also for the Galois recolorings (horizontality).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open LatticeModifications Period

variable {ι κ E : Type} [Fintype ι] [DecidableEq ι]

@[ext]
structure Watch (Λ : Period ι) (A : Lab finiteKit) where
  read : A → Λ.rat

variable {Λ : Period ι} {A A' : Lab finiteKit}
variable [Field E] [NumberField E]

namespace Watch

variable (z : Watch Λ A)

def Bit (g : Λ.rat) : Prop :=
  ∃ f : A → A, Function.Involutive f ∧
    ∀ a, z.read a - z.read (f a) = g ∨ z.read a - z.read (f a) = -g

def Bits : Prop :=
  AddSubgroup.closure {g : Λ.rat | z.Bit g} = ⊤

def Peak (L : Lines ι E) (B : ι → ℝ) : Prop :=
  ∃ e : E →+* ℂ, ∀ a i, ‖e (L.coord (z.read a) i)‖ ≤ Real.exp (B i)

def phys (a : A) : ι → ℝ := Λ.phys (z.read a)

def Bound (R : ℝ) : Prop := ∀ a, ‖z.phys a‖ ≤ R

def view {p : ℕ} [Fact p.Prime] (b : GL ι ℚ_[p]) (a : A) : Rel (Λ.fin p) b :=
  digit _ _ ⟨place ℚ_[p] (z.read a), (z.read a).property p⟩

def Even {p : ℕ} [Fact p.Prime] (b : GL ι ℚ_[p]) : Prop :=
  ∀ d, ∃ f : Equiv.Perm A, ∀ a, z.view b (f a) = z.view b a + d

def join (z' : Watch Λ A') : Watch Λ (A.prod A') :=
  ⟨fun a => z.read a.1 + z'.read a.2⟩

def pull (f : A' → A) : Watch Λ A' := ⟨z.read ∘ f⟩

end Watch

namespace Scene

variable (s : Scene ι E κ) [IsGalois ℚ E] [Fintype κ]
  (z : Watch s.Λ A)

def Size (D : ℝ) : Prop :=
  1 ≤ D ∧ ∃ B : ι → ℝ, z.Peak s.L B ∧
    ∀ i, s.L.avg B i ≤ D + s.L.avg s.S.mass i

def MonitorAt (r : ℝ) {p : Nat.Primes} (v : AbovePrime E p) : Prop :=
  s.Good v ∧ ∃ b, s.Large v b r ∧ z.Even b

def FedAt (r : ℝ) : Prop :=
  z.Bits ∧ ∀ g : Gal(E/ℚ), ∃ (p : Nat.Primes) (v : AbovePrime E p),
    v.val.arFrob ℚ = g ∧ s.MonitorAt z r v

def WideAt (r : ℝ) : Prop :=
  ∀ σ, (s.recolor σ).FedAt z r

abbrev Monitor {p : Nat.Primes} (v : AbovePrime E p) := s.MonitorAt z 0 v
abbrev Fed := s.FedAt z 0
abbrev Wide := s.WideAt z 0

end Scene

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
