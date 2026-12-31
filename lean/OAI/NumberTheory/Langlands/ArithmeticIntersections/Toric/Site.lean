module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OAI.NumberTheory.Langlands.GaloisBasic
public import Mathlib.GroupTheory.Torsion
public import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# The sites used for toric packets

Paper 1, Definitions toric:packets; input set of points. We make sites sufficiently
concrete to fix primitive coordinates and their heights, and to have a simple action of
the dyadic roots. A site is either 0, ∞, or a strictly positive rational times a dyadic root.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric

local notation "K" => AlgClosure ℚ

/-- The subgroup of dyadic roots of unity in `AlgClosure ℚ`. -/
def dyadRoots : Subgroup Kˣ := CommGroup.primaryComponent _ 2

/-- A dyadic root of unity. -/
abbrev DyadRoot := ↥dyadRoots

namespace DyadRoot

/-- Inclusion into the algebraic closure. -/
def eval : DyadRoot →* K := Units.coeHom K |>.comp dyadRoots.subtype

@[simp]
theorem eval_ne_zero (ζ : DyadRoot) : eval ζ ≠ 0 := ζ.1.ne_zero

theorem eval_injective : Function.Injective eval :=
  fun _ _ h ↦ Subtype.ext (Units.ext h)

/-- The subgroup of order `2^m`. -/
def grid (m : ℕ) : Subgroup DyadRoot :=
  (rootsOfUnity (2 ^ m) K).subgroupOf dyadRoots

theorem mem_grid {ζ : DyadRoot} {m : ℕ} :
    ζ ∈ grid m ↔ ζ ^ (2 ^ m : ℕ) = 1 := by
  change ζ.1 ^ (2 ^ m : ℕ) = 1 ↔ _
  rw [Subtype.ext_iff]
  rfl

theorem exists_mem_grid (ζ : DyadRoot) : ∃ m, ζ ∈ grid m := ζ.2

/-- `-1` as a dyadic root. -/
def negOne : DyadRoot :=
  ⟨-1, 1, by ext; simp⟩

@[simp]
theorem eval_negOne : eval negOne = -1 := rfl

/-- Galois action. -/
def galois (σ : K ≃ₐ[ℚ] K) : DyadRoot →* DyadRoot :=
  ((Units.map (σ : K →* K)).comp dyadRoots.subtype).codRestrict _ fun ζ ↦ by
    obtain ⟨m, hm⟩ := ζ.2
    refine ⟨m, ?_⟩
    simpa using congrArg (Units.map (σ : K →* K)) hm

@[simp]
theorem eval_galois (σ : K ≃ₐ[ℚ] K) (ζ : DyadRoot) :
    eval (galois σ ζ) = σ (eval ζ) := rfl

end DyadRoot

/-- A site for the packet construction: either a pole of the coordinate
or its inverse, or `q ζ` with `q > 0` rational and `ζ` a dyadic root. -/
inductive Site
  | origin
  | infinity
  | unit (q : {r : ℚ // 0 < r}) (ζ : DyadRoot)
  deriving Inhabited

namespace Site

/-- Primitive numerator. -/
def num : Site → K
  | origin => 0
  | infinity => 1
  | unit q ζ => (q.val.num : K) * DyadRoot.eval ζ

/-- Primitive denominator. -/
def den : Site → K
  | origin => 1
  | infinity => 0
  | unit q _ => q.val.den

/-- Value in the projective line. -/
def value : Site → Option K
  | origin => some 0
  | infinity => none
  | unit q ζ => some ((q.val : K) * DyadRoot.eval ζ)

/-- The log max-norm at infinity of the primitive coordinates. -/
def height : Site → ℝ
  | origin => 0
  | infinity => 0
  | unit q _ => Real.log (max (q.val.num : ℝ) q.val.den)

/-- Galois action. -/
def galois (σ : K ≃ₐ[ℚ] K) : Site → Site
  | origin => origin
  | infinity => infinity
  | unit q ζ => unit q (DyadRoot.galois σ ζ)

/-- Rotation. -/
def rotate (ζ : DyadRoot) : Site → Site
  | origin => origin
  | infinity => infinity
  | unit q η => unit q (ζ * η)

/-- A rational site. -/
def ofRat (q : ℚ) : Site :=
  if h : 0 < q then unit ⟨q, h⟩ 1
  else if h : q < 0 then unit ⟨-q, neg_pos.mpr h⟩ DyadRoot.negOne
  else origin

/-- A torsion site. -/
def ofDyad (ζ : DyadRoot) : Site := unit ⟨1, one_pos⟩ ζ

/-- Determinant of primitive coordinates. -/
def det (P Q : Site) : K := P.num * Q.den - Q.num * P.den

end Site

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric
