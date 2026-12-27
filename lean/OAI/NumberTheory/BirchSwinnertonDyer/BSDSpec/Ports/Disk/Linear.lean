module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Potential
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Evaluates


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports

set_option autoImplicit false

open CategoryTheory Laurent

namespace Disk

variable {P : Plaza} {L : Alphabet P} {B : Board L ℂ} {D : Dock B}

/-- Recentering preserved in the entire-series category:
affine change on arrows, additive and respecting composition. -/
def Recenter (C : Canvas B) : Prop :=
  ∃ τ : (z r : ℂ) → ∀ {X Y : C.C}, (X ⟶ Y) → (X ⟶ Y),
    (∀ z r {X Y} (f : X ⟶ Y), C.coeff (τ z r f) = C.shift f z r) ∧
    (∀ z r {X Y} (f g : X ⟶ Y), τ z r (f + g) = τ z r f + τ z r g) ∧
    (∀ z r X, τ z r (𝟙 X) = 𝟙 X) ∧
    (∀ z r {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z), τ z r (f ≫ g) = τ z r f ≫ τ z r g) ∧
    (∀ {X Y} (f : X ⟶ Y), τ 0 1 f = f) ∧
    (∀ z r u v {X Y} (f : X ⟶ Y), τ u v (τ z r f) = τ (z+r*u) (r*v) f)

/-- Matrix realized between indicated gauges on the lanes.
Summed rows, coefficient by coefficient, using coordinates scaled
by exponential of gauge. -/
def Gauged {C : Canvas B} {X Y : D.Obj} {U V : C.C}
    (s t : ℝ → ℝ) (h : C.base U = D.lane X) (k : C.base V = D.lane Y)
    (f : X ⟶ Y) (g : U ⟶ V) : Prop :=
  let p (x : D.ι X) := (Real.exp (s (D.depth X x)) : ℂ) • B.proj (D.slot X) x
  let q (y : D.ι Y) := (Real.exp (t (D.depth Y y)) : ℂ) • B.proj (D.slot Y) y
  ∀ n y, HasSum (fun x => p x ≫ D.entry f y x n)
    ((eqToHom h.symm ≫ C.coeff g n ≫ eqToHom k) ≫ q y)

/-- Complement to `Gauged`. Unconditional total summation of
the scaled entries over Taylor coordinate *and* slots, for
recentered coefficients (includes values).
Here p,q are scaled projections and j are scaled injections.
This formula applies to **perturbations**; not required e.g.
on an unscaled identity. -/
def TotalGauged {C : Canvas B} {X Y : D.Obj} {U V : C.C}
    (s t : ℝ → ℝ) (h : C.base U = D.lane X) (k : C.base V = D.lane Y)
    (f : X ⟶ Y) (g : U ⟶ V) : Prop :=
  let p (x : D.ι X) := (Real.exp (s (D.depth X x)) : ℂ) • B.proj (D.slot X) x
  let q (y : D.ι Y) := (Real.exp (t (D.depth Y y)) : ℂ) • B.proj (D.slot Y) y
  ∃ j : ∀ y, D.slot Y y ⟶ D.lane Y,
    (∀ y, j y ≫ q y = 𝟙 _) ∧ (∀ y y', y ≠ y' → j y ≫ q y' = 0) ∧
    ∀ (z r : ℂ) (n : ℕ),
      let bin (m : ℕ) := (m.choose n : ℂ) * z^(m-n) * r^n
      HasSum (fun (m, x, y) => bin m • (p x ≫ D.entry f y x m ≫ j y))
        (eqToHom h.symm ≫ C.shift g z r n ≫ eqToHom k)

/-- Realization of a pair at prescribed fixed levels.
Determinants after evaluation agree with the principal prescription. -/
structure FixedPair (Q : Pair D) (C : Canvas B) (q : ℤ → ℝ → ℝ)
    (A : BPair C.C) : Prop where
  lanes (i) : C.base (A.R i) = D.lane (Q.R i)
  a (i) : Gauged (q i) (q (i+1)) (lanes i) (lanes _) (Q.a i) (A.a i)
  b (i) : Gauged (q i) (q (i+1+1)) (lanes i) (lanes _) (Q.b i) (A.b i)
  c (i) : Gauged (q i) (q (i+1)) (lanes i) (lanes _) (Q.c i) (A.c i)
  p (i) : Gauged (q i) (q i) (lanes i) (lanes _) (Q.p i) (A.p i)
  total_a (i) : TotalGauged (q i) (q (i+1)) (lanes i) (lanes _) (Q.a i) (A.a i)
  total_b (i) : TotalGauged (q i) (q (i+1+1)) (lanes i) (lanes _) (Q.b i) (A.b i)
  total_c (i) : TotalGauged (q i) (q (i+1)) (lanes i) (lanes _) (Q.c i) (A.c i)
  total_p (i) : TotalGauged (q i) (q i) (lanes i) (lanes _) (Q.p i - 𝟙 _) (A.p i - 𝟙 _)
  price (i z) : B.Priceable ((rows A).pivot i z)
  log_det (i z) : (rows A).u i z = Q.det i z

/-- Same chain homotopy type after realization by any additive
functor into an abelian category (indicated universe). -/
def MatchLevels (C : Canvas B) (A A' : BPair C.C) : Prop :=
  ∀ (V : Type 1) [LargeCategory V] [Abelian V]
    (H : C.C ⥤ V) [H.Additive], Nonempty (A.Reading H) ∧ Nonempty (A'.Reading H) ∧
      ∀ (r : A.Reading H) (r' : A'.Reading H),
        Nonempty (HomotopyEquiv r.chain r'.chain)

/-- Admissible linear schedule for exponent m. -/
def LinearSchedule (m : ℕ) (s : ℤ → ℝ) : Prop :=
  (∀ i : ℤ, 0 < s i ∧ s i ≤ 1 / (2 + |(i : ℝ)|)^m) ∧
  (∀ i, s i / 2 ≤ s (i+1) ∧ s i / 2 ≤ s (i+1+1))

/-- Principal realization and fixed-level comparisons. `Dock.stretch t`
is t times square-root on nonnegative depths. -/
structure FixedLevels (Q : Pair D) (C : Canvas B) (A : BPair C.C) : Prop where
  principal : FixedPair Q C (fun _ => Dock.stretch 1) A
  sqrt (t : ℝ) (pos : 0 < t) :
    ∃ A', FixedPair Q C (fun _ => Dock.stretch t) A' ∧ MatchLevels C A A'
  linear : ∃ m, ∀ s, LinearSchedule m s →
    ∃ A', FixedPair Q C (fun i d => s i * d) A' ∧ MatchLevels C A A'

end Disk

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
