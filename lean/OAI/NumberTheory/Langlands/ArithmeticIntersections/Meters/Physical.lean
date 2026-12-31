module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Cat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Reading
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Script
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Branch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Acting

/-!
# Script demanding physical systems

We use totalized samples, with invalid shell inputs requesting a point of norm
zero. This avoids propagation of validity certificates when transforming
scripts or using the operational conclusions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Digit
open scoped NNReal

namespace Physical

structure Name (p : Nat.Primes) where
  D : ALab finiteKit
  U : DShell p D

def Name.ok {p} (i : Name p) : Prop := PPower p i.D ∧ (physical p i.D).valid i.U

open Classical in
@[instance_reducible] def samples : Samples finiteKit where
  Name := Name
  lab i := i.D.lab
  sq {p} i :=
    let g := physical p i.D
    if i.ok then g.dSq i.U g.std else 0
  lon {p} i := if i.ok then (physical p i.D).cost i.U else 0

@[instance_reducible] def shots : Shots finiteKit where
  Name := Reading
  lab := Reading.lab
  mass := Reading.width
  budget := Reading.budget
  nonempty := Reading.budget_nonempty

def rate (A : Lab finiteKit) : ℝ := Real.log (Nat.card A)

abbrev read {p : Nat.Primes} (D : ALab finiteKit) (U : DShell p D) :
    Term samples shots p D.lab :=
  .sample (S := samples) (p := p) ⟨D, U⟩

inductive Test (T : PlaceTower) {p : Nat.Primes} :
    ∀ {A}, Condition → Term samples shots p A → Term samples shots p A → ℝ → Prop where
  | dist (D : ALab finiteKit) [PPower p D] {U V} :
    (physical p D).valid U → (physical p D).valid V →
    Test T (p := p) .always (read D U) (read D V) ((physical p D).dSq U V)
  | direct (D E : ALab finiteKit) [PPower p D] [PPower p E] {U V} :
    (physical p D).valid U → (physical p E).valid V →
    Test T (p := p) .always
      (read (D.prod E) (Digit.direct U V)) (.tens (read D U) (read E V)) 0
  | project (D E : ALab finiteKit) [PPower p D] (f : D ≃+ E) {U} :
    (physical p D).valid U →
    Test T (p := p) .always
      (read E (Digit.project f U)) (.push (isoGate f) (read D U)) 0
  | cat (r : Reading) (h : ℝ≥0) (D : ALab finiteKit) [PPower p D]
      (d : D →+ DepthRing p (r.b * h)) (z : r.lab → D) {n} (s : r.F ≤ T.K n)
      (v : AbovePrime (T.K n) p) (t : ℝ) :
    0 < h → r.Match (branchEmb T s v) h d z → h ≤ t →
    Test T (p := p) (.sector _ v.1)
      (.push (back r.lab D z) (.tens (.anchor _ 0)
        (read D (catalyst r.a r.b h d))))
      (.tens (.shot (Y := shots) r h) (.anchor _ t))
      (t^2 * rate D.lab)
  | act (L : Lab finiteKit) (f : L → ZMod p) (x h t : ℝ) :
    2 ≤ Nat.card L → Function.Injective f → 0 < h → h ≤ t →
    Test T (p := p) .always
      (.push (back L (primeLab p) f) (.tens (.anchor _ 0)
        (read (primeLab p) (pulse p x (rate L) h))))
      (.tens (.anchor _ h) (.anchor _ t))
      (t^2 * rate (primeLab p).lab)

@[instance_reducible] def script (T : PlaceTower) : Script finiteKit where
  samples := samples
  shots := shots
  test := Test T

/-- Extract physical readings from any act of the script on an entropy geometry. -/
def model {T p} {G : EN.Geo finiteKit} (P : Acting (script T) p (EN.State G)) :
    PhysicalModel p G where
  read D U := P.sample ⟨D, U⟩

end Physical

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

/-!
# Extracting activation laws
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Digit EN

namespace Physical

variable {T : PlaceTower} {p : Nat.Primes} {G : Geo finiteKit}
variable {P : Acting (script T) p (State G)} {w : ℝ}

lemma activates (h : P.GoodAt rate w .always) (hr : HasRate G w) :
    (model P).Activates := by
  intro L hL f hf x t u ht hu
  rw [hr, show Real.log _ = rate (primeLab p).lab from rfl, mul_left_comm,
    ← anchor_zero G L]
  exact h (.test (Test.act L f x t u hL hf ht hu))

open scoped NNReal in
lemma isReading (r : Reading) {t : ℝ≥0} (ht : 0 < t) {n} (s : r.F ≤ T.K n)
    (v : AbovePrime (T.K n) p) (h : P.GoodAt rate w (.sector _ v.1))
    (hr : HasRate G w) :
    (model P).IsReading r (branchEmb T s v) t (P.shot r t) := by
  intro D _ d z hm u hu
  rw [hr, mul_left_comm, ← anchor_zero G r.lab]
  exact h (.test (Test.cat r t D d z s v u ht hm hu))

end Physical

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
