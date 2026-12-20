module

public import OAI.NumberTheory.BSD.C14.Separate.Budget
public import OAI.NumberTheory.BSD.C14.Separate.Separator
public import OAI.NumberTheory.BSD.C14.Separate.Label
public import OAI.NumberTheory.BSD.C14.Signed.Gauge

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C14.Separate
open ShaFiniteness HeckeWeil.AR RankCircuits.EC MeasureTheory

/-- Area under a survival-fraction curve, relative to the zero score.
Use the fixed interval `[-3,3]` to allow room around the score window. -/
def area (a : ℝ → ℝ) : ℝ := (∫ t in Set.Ioc (-3 : ℝ) 3, a t) - 3

/-- Confined to [-1,1]. -/
def Boxed {X : Type*} [Flags X] (x : X) : Prop :=
  anchor (-1) ≤ x ∧ x ≤ anchor 1

variable {σ : Type*}

variable (B : Bank σ)

/-- Input on a bit register. -/
def Input {V : Type*} (I : Finset ℕ) (p : V → B.X) : Prop :=
  ∀ v, B.Step (bits I) (p v)

/-- A finite system of archimedean lenses and averaging/price operation.
We only constrain the latter on neutral step flags.
No consistency between lenses is required for the argument here. -/
structure Market (V : Type*) where
  lens : V → Pt ≃+ Pt
  price (I : Finset ℕ) : (V → B.X) → B.X
  supp {I p} : Input B I p → B.On (bits I) (price I p)
  zero (I) : price I (fun _ => 0) = 0
  mono {I p q} : Input B I p → Input B I q → p ≤ q → price I p ≤ price I q
  trace {I p q} : Input B I p → Input B I q →
    ∀ ⦃c : ℝ⦄, (∀ v, len (p v) - len (q v) ≤ c) → len (price I p) - len (price I q) ≤ c
  act {I p} : Input B I p →
    ∀ ⦃g : Gate⦄, g.On I → price I (fun v => B.act g (p v)) = B.act g (price I p)
  external {I p} : Input B I p →
    ∀ ⦃J x⦄, Disjoint I J → B.Step (bits J) x →
      price (I ∪ J) (fun v => cadd (p v) x) = cadd (price I p) x

/-- Test sites. -/
abbrev Site (u : Param) (d : ℕ) := Fin d → u.Γ

variable {B} {V : Type*} {u : Param} {d : ℕ}

def Close (e : Pt ≃+ Pt) (rad : ℝ) (b b' : Site u d) : Prop :=
  ∀ i, dist (e (Grid.ofPair (b i))) (e (Grid.ofPair (b' i))) ≤ rad

def GridCell (n : ℕ) (offset b : Site u d) : Prop :=
  n • (b - offset) = 0

/-- Inputs for a test. Pay for joins within lens-distance `rad`. -/
structure Listed (M : Market B V) (I : Finset ℕ) (rad err : ℝ)
    (S : Finset (Site u d)) (p : Site u d → V → B.X) : Prop where
  input (b) : Input B I (p b)
  box (b v) : Boxed (p b v)
  localBudget (v) (s : Finset (Site u d)) (hs : s.Nonempty) : s ⊆ S →
    (∀ b ∈ s, ∀ b' ∈ s, Close (M.lens v) rad b b') →
    len (s.sup' hs fun b => p b v) ≤ err

/-- Level cuts of a tested family. -/
def levels (M : Market B V) (I : Finset ℕ) (S : Finset (Site u d))
    (p : Site u d → V → B.X) (t : ℝ) (b : Site u d) : B.L := by
  classical
  exact if b ∈ S then cut (M.price I (p b)) t else ⊥

def HereAll (B : Bank σ) (I : Finset ℕ) (k : Site u d → B.L) : Prop :=
  ∀ b, B.Here (bits I) (k b)

/-- Test (ultimately: span against literal packet rectangles).
`err` should dominate the cost of all rectangles. -/
structure Test (M : Market B V) (I : Finset ℕ) (u : Param) (n d : ℕ)
    (rad err : ℝ) where
  mass : (Site u d → B.L) → ℝ
  mono {k l} : HereAll B I k → HereAll B I l → k ≤ l → mass k ≤ mass l
  submod {k l} : HereAll B I k → HereAll B I l →
    mass (k ⊓ l) + mass (k ⊔ l) ≤ mass k + mass l
  lower {k} : HereAll B I k → ∀ offset, ∀ ⦃c⦄, (∀ b, GridCell n offset b → c ≤ len (k b)) →
    c ≤ mass k
  upper {S p} : Listed M I rad err S p →
    area (fun t => mass (levels M I S p t)) ≤ err + err

/-- Availability of tests in the parameter range of interest. -/
def Available (M : Market B V) (s : Seed) (u : Param) : Prop :=
  ∀ (I : Finset ℕ) {n d : ℕ} (w : ℚ) {a b r : ℝ}, Fits s u n d w a b r →
    Nonempty (Test M I u n d (2*s.C / Real.sqrt w) (1/r))

/-- Separation goal, for active parameter in market with tests. -/
structure Target (M : Market B V) (g : Gauge B) (s : Seed)
    (e : Separator u B) : Prop where
  priced : ∃ p, Input B e.I p ∧ (∀ v, Boxed (p v)) ∧
    ∃ t ∈ Set.Icc (-1 : ℝ) 1, e.X = cut (M.price e.I p) t
  absorbs : e.Absorbs g.toMeter
  detects : e.Detects s.m
  small (b : Reg (Fin s.m)) : Disjoint e.I b.bits →
    ∀ T : Test M (e.I ∪ b.bits) u u.D 1 (2*s.C / Real.sqrt s.f) (1/s.t),
      T.mass (fun z => e.translate fun w => (b w).val • z 0) ≤ len e.X + 0.0005
  many (x : Reg u.Box) : Disjoint e.I x.bits →
    ∀ w : ℝ, u.X ^ 1000000000 ≤ w → w ≤ u.X ^ 4000000000 →
    ∀ T : Test M (e.I ∪ x.bits) u u.D u.d (2*s.C / Real.sqrt w) (1/u.X ^ 40),
      T.mass (fun z => e.translate fun bits => horiz z (x bits)) ≤ len e.X + 1/u.X ^ 10

end OAI.NumberTheory.BSD.C14.Separate
