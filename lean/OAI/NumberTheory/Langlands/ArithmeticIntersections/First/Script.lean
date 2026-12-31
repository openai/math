module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Case
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Ordinary
public import OAI.NumberTheory.Langlands.EN.Shift

/-!
# BX ordinary script
Wide or narrow box primitives with height budgets and readings.
Energy measurements against anchors are built into requests.
We test a single (canonical) digit precision for each positive duration H.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open Meters Ordinary Lab
open scoped NNReal

variable {o : OrdFrame}

namespace Case

variable (c : Case o) {p : Nat.Primes}

def gauge (p : Nat.Primes) (H : ℝ) : o.Width := o.ppow p (c.b.precision p H + 1)

def name (ι : c.F →+* Cp p) (H : ℝ) : Name o p :=
  ⟨vecRep c.F c.m (c.gauge p H), slot ι c.m _ c.b.profile H⟩

def shear (p : Nat.Primes) (H : ℝ) :=
  EN.shear (vecLab c.F c.m (c.gauge p H)) (readMap c.F c.m c.W _)

end Case

variable (T : PlaceTower) (C : GField → ℝ) (P : Case o → Prop) {p : Nat.Primes}

abbrev Label := {c // P c}
abbrev Serial (p : Nat.Primes) := OT o (boxShots C P) p

abbrev sh (i : Label P) (H : ℝ≥0) : Serial C P p i.1.tape.lab :=
  Term.shot (Y := boxShots C P) i H

abbrev dname (i : Label P) (H : ℝ) (ι : i.1.F →+* Cp p) :
    Serial C P p (vecLab i.1.F i.1.m (i.1.gauge p H)).lab :=
  Term.sample (S := samples o) (p := p) (i.1.name ι H)

/-- Apply a shear to the joint term between shot and target; require zero distance. -/
inductive Test :
    ∀ {A}, Condition → Serial C P p A → Serial C P p A → ℝ → Prop where
  | low (i : Label P) (H : ℝ≥0) (hH : 0 < H) :
      Test .always
        (.push (EN.shear i.1.tape (.id _)) (.tens (sh C P (p := p) i H) (.anchor _ 0)))
        (.tens (sh C P (p := p) i H) (.anchor _ 0)) 0
  | aim (i : Label P) (H : ℝ≥0) (hH : 0 < H)
      {n} (h : i.1.F ≤ T.K n) (v : AbovePrime (T.K n) p) :
      Test (.sector (T.K n) v.val)
        (.push (i.1.shear p H)
          (.tens (sh C P (p := p) i H) (dname C P i H (through T h v))))
        (.tens (sh C P (p := p) i H) (dname C P i H (through T h v))) 0

abbrev extra : Extra o (boxShots C P) := ⟨Test T C P⟩

abbrev script := Ordinary.script o (boxShots C P) (extra T C P)

variable (o)
abbrev wide (E : Set Nat.Primes) := script T C (fun i : Case o => i.Wide E)

abbrev narrow := script T C (Case.Narrow (o := o))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
