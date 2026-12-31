module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Arena
public import OAI.NumberTheory.Langlands.TiltOfCp
public import OAI.NumberTheory.Langlands.OC.Small

/-!
# Lifted sheet API (P1 literal comparison)

Given a projected star in the tilt, produce a coarse (arbitrarily fine)
characteristic-zero sheet on the set of classical points, and analytic
approximations there of specified sharpened scalar functions.

All notions of small coefficients use a common finite extension (quantifier
"for all sufficiently large finite extensions").
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open Filter Topology

open BLine Study

variable {p : ℕ} [Fact p.Prime]

/-- Algebraic coefficients inside `Cp p`. -/
def algField (p : ℕ) [Fact p.Prime] : Subfield (Cp p) :=
  (algebraMap (QpBar p) (Cp p)).fieldRange

def stageImage (E : IntermediateField ℚ_[p] (QpBar p)) : Subfield (Cp p) :=
  E.toSubfield.map (algebraMap _ _)

/-- Sufficiently large finite extensions inside `Cp p`. -/
def stages (p : ℕ) [Fact p.Prime] : Filter (Subfield (Cp p)) :=
  (OC.stages p).map stageImage

variable {S : Study (Tilt p (Cp p))}

/-- Classical points. -/
abbrev SheetDom {k : Type} [NontriviallyNormedField k] [IsUltrametricDist k]
    {S : Study k} (A : S.Star) := {x : k // pt x ∈ A.dom.set}

/-- Scaling of norms. -/
def sheetScale (p N : ℕ) (r : ℝ) : ℝ := r ^ (((p : ℝ) ^ N)⁻¹)

structure DiskLift (p : ℕ) [Fact p.Prime] (N : ℕ) (d : Disk (Tilt p (Cp p)))
    (e : Disk (Cp p)) : Prop where
  alg : e.c ∈ algField p
  dist_le : dist e.c (d.c.val N) ≤ 3 / 4
  r_eq : e.r = sheetScale p N d.r
  thick : 3 / 4 < e.r

structure Sheet (A : S.Star) where
  N : ℕ
  z : SheetDom A → Cp p
  u : SheetDom A → Cp p
  continuous_z : Continuous z
  continuous_u : Continuous u
  norm_z (x) : ‖z x‖ ≤ 1
  norm_u (x) : ‖u x‖ ≤ 1
  z_eq (x) : z x = (A.z x).val N
  u_le (x) : dist (u x) ((A.u x).val N) ≤ 3 / 4
  dist_z (x y) : max (dist (z x) (z y)) (3 / 4) =
    max (sheetScale p N (dist (A.z x) (A.z y))) (3 / 4)
  dist_u (x y) : max (dist (u x) (u y)) (3 / 4) =
    max (sheetScale p N (dist (A.u x) (A.u y))) (3 / 4)
  base : Box (Cp p)
  holes : {d // d ∈ A.base.holes} ≃ {d // d ∈ base.holes}
  outer_lift : DiskLift p N A.base.outer base.outer
  hole_lift (d) : DiskLift p N d.val (holes d).val
  F : Polynomial (Polynomial (Cp p))
  monic : F.Monic
  degree_pos : 0 < F.natDegree
  alg (i j) : (F.coeff i).coeff j ∈ algField p
  coeff_le (i j) : ‖(F.coeff i).coeff j‖ ≤ 1
  maps (x) : pt (z x) ∈ base.set
  equation (x) : (baseEval F (z x)).eval (u x) = 0
  start (x) : HenselData (baseEval F (z x)) ((A.u x).val N) (9 / 10) (3 / 4)
  derivative (x) : 9 / 10 ≤ ‖(Polynomial.derivative (baseEval F (z x))).eval (u x)‖
  surj {a b} : pt a ∈ base.set → (baseEval F a).eval b = 0 →
    ∃ x, z x = a ∧ u x = b
  dense_good : Dense {x | z x ∈ algField p ∧ u x ∈ algField p}
  arena : Arena (Cp p) (SheetDom A)
  reg_z : arena.Reg z
  reg_u : arena.Reg u
  generates (B : Arena (Cp p) (SheetDom A)) : B.Reg z → B.Reg u →
    ∀ ⦃f⦄, arena.Reg f → B.Reg f
  reg_uniform {f} : arena.Reg f → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x y, dist (z x) (z y) ≤ δ → dist (u x) (u y) ≤ δ → dist (f x) (f y) ≤ ε

namespace Sheet

variable {A : S.Star} (L : Sheet A)

abbrev Reg : (SheetDom A → Cp p) → Prop := L.arena.Reg

def Coord (E : Subfield (Cp p)) (x : SheetDom A) : Prop :=
  L.z x ∈ E ∧ L.u x ∈ E

def Over (E : Subfield (Cp p)) (f : SheetDom A → Cp p) : Prop :=
  ∀ ⦃x⦄, L.Coord E x → f x ∈ E

def sep (x y : SheetDom A) : ℝ :=
  max (dist (L.z x) (L.z y)) (dist (L.u x) (L.u y))

end Sheet

class SheetTheory : Prop where
  exists_sheet {p : ℕ} [Fact p.Prime] {S : Study (Tilt p (Cp p))} (A : S.Star) :
    ∀ᶠ N in atTop, ∃ L : Sheet A, L.N = N
  approx {p : ℕ} [Fact p.Prime] {S : Study (Tilt p (Cp p))} {A : S.Star} {a}
      (h : A.Approx a) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ L : Sheet A, L.N = N →
      ∃ f, L.Reg f ∧ (∀ᶠ E in stages p, L.Over E f) ∧ ∀ x, dist (f x) ((a x).val n) ≤ ε

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal
