module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Bounds
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Point
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Operations

/-!
# Meromorphic sections in Laurent coordinates

On a surface panel and restriction to a thick curve, the Laurent expansion
at the two sets of marked points of a meromorphic section of a vector bundle,
regular away from those points, is an element of the subspace `Panel.mer`.

Only definitions here. Later: membership iff being an expansion, algebra,
principal parts description of H¹. The expansions use *strict henselian*
germs at each mark, matching the chosen coordinates of bundles.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD


open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Surf BFlag

variable {k : Type} [Field k] {d n : ℕ}

namespace Surf.Jet

variable {w : Option ℕ}

/-- Idempotent indicator of one side. -/
def lamp (b : Side) : Jet k (Mark d) n w := cn (fun s ↦ if s.1 = b then 1 else 0)

/-- Expected expansion of y or w. -/
def axis (b : Side) : Jet k (Mark d) n w := lamp b * t 1 + (1 - lamp b) * (1 - t 1)

/-- Expected expansion of yw, vanishing at both sets of marks. -/
def prodAxis {S : Type} : Jet k S n w := t 1 * (1 - t 1)

end Surf.Jet

namespace Panel

variable (P : Panel k d)

abbrev baseD (n : ℕ) : P.D n ⟶ Sp k := P.ι n ≫ P.π

def xR0 (n : ℕ) : (P.D n).R0 := (P.D n).rawR0 ((P.ι n).rawMap P.F.x)

def axisR0 (b : Side) (n : ℕ) : (P.D n).R0 := (P.D n).rawR0 (P.F.axisD b n)

variable [IsAlgClosed k]

/-- Chosen geometric point at which we expand. -/
def ptD (hn : 0 < n) (s : Mark d) : (P.D n).GeomPt :=
  Scheme.GeomPt.of (P.split.σD hn s)

/-- This jet is the expansion of a raw scalar: each rectangular partial sum
agrees modulo the corresponding power of the local parameter. -/
structure HasExpansion (r : (P.D n).R0) (z : Jet k (Mark d) n) : Prop where
  vert : z.Vert 0
  agree (hn : 0 < n) (s : Mark d) (m : ℕ) :
    (P.ptD hn s).r0 (P.axisR0 s.1 n) ^ m ∣
      (P.ptD hn s).r0 (r -
        ∑ i : Fin n, ∑ j : Fin m,
          (P.baseD n).spR0 (Jet.cf i.val j.val z s) * (P.xR0 n ^ i.val * P.axisR0 s.1 n ^ j.val))

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Space of expansions of meromorphic sections with poles only at the marks.

We allow poles along the divisor of yw, i.e. a section with pole order ≤ m
is a global section twisted by 2m, divided by (yw)^m. We take span for
convenience at this stage; it is unnecessary. -/
def mer (E : (P.D n).TB I) : Submodule k (I → Jet k (Mark d) n) :=
  Submodule.span k
    {z | ∃ m : ℕ, ∃ r, (E.twist (P.HD n ^ (2*m))).Reg r ∧
      ∀ i, P.HasExpansion (r i) (Jet.prodAxis ^ m * z i)}

end Panel
end OAI.AlgebraicGeometry.FunctionFieldBSD
