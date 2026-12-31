module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Charts
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Fast

/-!
# Inner processor attachment: specification (§CK.2)

The processor section is a reparametrization of the hatch section.
Its coordinates are a scaled virtual offset and an ordinary encounter
base. Hatch coordinates are also a base, with a level offset U (in
the symmetric gauge, using the full packet placement at the hatch).
`Inner` computes the new base and U/χ.

We budget this map for use on both terminals. We require estimates
after analytic probes: varying ordinary data a little, and virtual
offsets at unit scale.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Plug
open Filter
open scoped FastCore

variable (D : Dim)

/-- Inner map; offset component of output is U/χ. -/
abbrev Inner := ℕ → Setting D → Side → D.WArgs → D.Box

variable {D}
    (S : Setup D) (k : Knobs) (j : ℝ)
    (d : D.Dock) (ch : ℕ → Setting D → D.Charts) (f : Inner D)
    (K : D.Env) (B : ℝ)

structure Valid (n : ℕ) (s : Setting D) (x : D.WArgs) : Prop where
  good : s.Good S k n
  near : S.Near j K n (scaleL n ^ (-2 * k.A)) x.1.1 x.1.2 x.2.1
  bound : ‖x.2.2‖ ≤ B

/-- Size against which the processor action unit is measured. -/
def normal (n : ℕ) := (scaleL n ^ (-k.b) * k.chi n) ^ 2

structure At (C : ℝ) (n : ℕ) (s : Setting D) (side : Side) (x : D.WArgs) : Prop where
  unit : (ch n s).S x.1.1 x.1.2 x.2.1 ∈ Set.Icc (C⁻¹ * normal k n) (C * normal k n)
  attached : let y := f n s side x
    (ch n s).emb side x.1.1 x.1.2 x.2 = d n s side (x.1, y.1, k.chi n • y.2)
  symmetry (g : D.Symmetry) (hg : g.Diag)
      (hx : Valid S k j K B n s (g.coords x)) :
    f n s side (g.coords x) = g.vbox (f n s side x)

/-- Estimates on output `y` after probing `x`. -/
structure Bounds {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : Filter ι) (p : ι → E) (r : ι → ℝ) (n : ι → ℕ)
    (x : ι → E → D.WArgs) (y : ι → E → D.Box) : Prop where
  base : AEst l p r (fun i z => (y i z).1 - (x i z).2.1)
    (fun i => scaleL (n i) ^ (-0.989 * k.A))
  offset : AEst l p r (fun i z => (y i z).2 - (x i z).2.2)
    (fun i => scaleL (n i) ^ (-0.00018 * k.A))
  finer : AEst l p r (fun i z => D.slowData (y i z).1 - D.slowData (x i z).2.1)
    (fun i => scaleL (n i) ^ (-1 + 10 * k.A))

structure On (side : Side) : Prop where
  point : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ s x, Valid S k j K B n s x →
    At S k j d ch f K B C n s side x
  estimates {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] {l : Filter ι} {p : ι → E} {r : ι → ℝ}
      {n : ι → ℕ} {s : ι → Setting D} {x : ι → E → D.WArgs} :
    Tendsto n l atTop →
    (∀ᶠ i in l, Valid S k j K B (n i) (s i) (x i (p i))) →
    AMov l p r (fun i z => ((x i z).1, (x i z).2.1))
      (fun i => scaleL (n i) ^ (-2 * k.A)) →
    AMov l p r (fun i z => (x i z).2.2) 1 →
    Bounds k l p r n x (fun i z => f (n i) (s i) side (x i z))
  predict : NC.Predict (k.lo 22000) (k.hi 22000) 100
    (fun n s x y => Valid S k j K B n s x ∧ y = f n s side x)

/-- Inner map contract (§CK.2). -/
def InnerSpec : Prop :=
  ∀ K, D.Bounded S.idx K → ∀ B side, On S k j d ch f K B side

end OAI.MathematicalPhysics.NewtonianGravity.Three.Plug
