module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame.DigitScale
public import OAI.NumberTheory.Langlands.Digit.Ordinary
public import OAI.NumberTheory.Langlands.Digit.PPower
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.OnDigit.Model
public import OAI.NumberTheory.Langlands.PrimeFact
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Script

/-!
# Ordinary frames and ordinary digit labels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame

open Digit Filter

variable (o : OrdFrame)

abbrev replica := Replica o.labScale.family

lemma finiteRate (D : o.replica) :
    o.digitScale.FiniteRate (fun i => D.seq i) := by
  obtain ⟨c, hc⟩ := D.ok
  exact ⟨c, hc.mono fun i hi => (div_le_iff₀ (o.R_pos i)).mp hi⟩

abbrev digit (p : ℕ) [Fact p.Prime] (D : o.replica) :
    Geometry (OShell p (fun i => D.seq i)) :=
  o.digitScale.geom p _

lemma digit_mass (p : ℕ) [Fact p.Prime] (D : o.replica) :
    (o.digit p D).mass = o.labScale.rate D.obj.lab := rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame

/-!
# Ordinary digit model
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Digit EN Lab Filter

structure OrdinaryModel (o : OrdFrame) (p : Nat.Primes) (G : Geo o.kit) where
  read (D : o.replica) : OShell p (fun i => D.seq i) → State G D.obj.lab

structure OrdinaryModel.Valid {o p G} (M : OrdinaryModel o p G) (w : ℝ) : Prop where
  pos : 0 < w
  rate (A) : G.rate A = w * o.labScale.rate A
  laws (D : o.replica) [∀ i, PPower p (D.seq i)] : OnDigit w (o.digit p D) (M.read D)
  direct (D E : o.replica) [∀ i, PPower p (D.seq i)] [∀ i, PPower p (E.seq i)] {U V} :
    (o.digit p D).valid U → (o.digit p E).valid V →
      M.read (D.prod E) (fun i => Digit.direct (U i) (V i)) = M.read D U ⊗ₑ M.read E V
  project (D E : o.replica) [∀ i, PPower p (D.seq i)] [∀ i, PPower p (E.seq i)]
      (f : ∀ i, D.seq i →+ E.seq i) (e : Gate D.obj.lab E.obj.lab) {U} :
    D.obj.lab.Reps E.obj.lab e (fun i => f i) →
    (∀ᶠ i in o.U.f, Function.Bijective (f i)) →
    (o.digit p D).valid U →
      M.read E (fun i => Digit.project (f i) (U i)) = push e (M.read D U)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

/-!
# Scripts for ordinary digits with arbitrary shots
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Digit EN Lab Filter

namespace Ordinary

structure Name (o : OrdFrame) (p : Nat.Primes) where
  D : o.replica
  U : OShell p (fun i => D.seq i)

def Name.ok {o p} (n : Name o p) : Prop :=
  (∀ i, PPower p (n.D.seq i)) ∧ (o.digit p n.D).valid n.U

variable (o : OrdFrame)

open Classical in
@[instance_reducible] def samples : Samples o.kit where
  Name := Name o
  lab i := i.D.obj.lab
  sq {p} i :=
    let g := o.digit p i.D
    if i.ok then g.dSq i.U g.std else 0
  lon {p} i := if i.ok then (o.digit p i.D).cost i.U else 0

variable (Y : Shots o.kit)

abbrev OT (p : Nat.Primes) := Term (samples o) Y p

abbrev read {p : Nat.Primes} (D : o.replica) (U : OShell p (fun i => D.seq i)) :
    OT o Y p D.obj.lab :=
  .sample (S := samples o) (p := p) ⟨D, U⟩

inductive Test {p : Nat.Primes} :
    ∀ {A}, OT o Y p A → OT o Y p A → ℝ → Prop where
  | dist (D : o.replica) [∀ i, PPower p (D.seq i)] {U V} :
    (o.digit p D).valid U → (o.digit p D).valid V →
    Test (p := p) (read o Y D U) (read o Y D V) ((o.digit p D).dSq U V)
  | direct (D E : o.replica) [∀ i, PPower p (D.seq i)] [∀ i, PPower p (E.seq i)] {U V} :
    (o.digit p D).valid U → (o.digit p E).valid V →
    Test (p := p)
      (read o Y (D.prod E) (fun i => Digit.direct (U i) (V i)))
      (.tens (read o Y D U) (read o Y E V)) 0
  | project (D E : o.replica) [∀ i, PPower p (D.seq i)] [∀ i, PPower p (E.seq i)]
      (f : ∀ i, D.seq i →+ E.seq i) (e : Gate D.obj.lab E.obj.lab) {U} :
    D.obj.lab.Reps E.obj.lab e (fun i => f i) →
    (∀ᶠ i in o.U.f, Function.Bijective (f i)) →
    (o.digit p D).valid U →
    Test (p := p) (read o Y E (fun i => Digit.project (f i) (U i)))
      (.push e (read o Y D U)) 0

structure Extra where
  test {p : Nat.Primes} {A} : Condition → OT o Y p A → OT o Y p A → ℝ → Prop

@[instance_reducible] def script (E : Extra o Y) : Script o.kit where
  samples := samples o
  shots := Y
  test c x y r := (c = .always ∧ Test o Y x y r) ∨ E.test c x y r

variable {o Y}

def model {E p} {G : Geo o.kit} (P : Acting (script o Y E) p (State G)) :
    OrdinaryModel o p G where
  read D U := P.sample ⟨D, U⟩

end Ordinary

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
