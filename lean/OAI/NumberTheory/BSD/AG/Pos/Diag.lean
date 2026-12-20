module
public import OAI.NumberTheory.BSD.AG.Pos.PDD
public import OAI.NumberTheory.BSD.AG.Pos.Setup
public import OAI.NumberTheory.BSD.AG.Grade.API
import OAI.NumberTheory.BSD.AG.Pos.Koszul
import OAI.NumberTheory.BSD.AG.Widths.Scale
import OAI.NumberTheory.BSD.AG.Widths.Row
import OAI.NumberTheory.BSD.AG.FMat.Vec

/-!
# Nonnegative good widths

`PDDAPI`: generation for all nonnegative good widths; positivity
(with respect to diagonal lines) for those strictly positive on the
divided block.

We also construct pencils in rank-one widths.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG.stage
open RankCircuits.EC (Geo)
open scoped ComplexOrder

variable {A : Type} [CommRing A]

/-- Domain of diagonal lines in scope. -/
def diagFamily (E : Geo) (u : A) (J : Scope)
    (W : {W // DiagonalWidth W ∧ W.In J}) : Line (stage E A true J) :=
  line E u true J W

class PDDAPI : Prop where
  generated_line (E : Geo) {A : Type} [CommRing A] (u : A)
      {J : Scope} {W : Width} (hw : GoodWidthIn J W) (hu : u^2 = -1 ∨ RealMatrix W)
      (h : 0 ≤ W) :
    (line E u true J W).Generated
  positive_line (E : Geo) {A : Type} [CommRing A] (u : A) [Smooth E A]
      {J : Scope} {W : Width} (hw : GoodWidthIn J W) (hu : u^2 = -1 ∨ RealMatrix W)
      (h : PDD J W) :
    (line E u true J W).vb.Positive (diagFamily E u J)

export PDDAPI (generated_line positive_line)

variable [GradeAPI] (E : Geo) (u : A)

section
variable [PDDAPI] [Smooth E A]
variable {J : Scope} {W : Width}

omit [GradeAPI] in
/-- Twist the PDD result by a fixed line. -/
theorem positive_add_line
    (hw : GoodWidthIn J W) (hu : u^2 = -1 ∨ RealMatrix W) (h : PDD J W)
    {I : Type*} {L : I → Line (stage E A true J)} {C : Line (stage E A true J)}
    (hd : ∀ D, DiagonalWidth D → D.In J → (C + line E u true J D).vb.Positive L) :
    (C + line E u true J W).vb.Positive L :=
  (positive_line E u hw hu h).add_left C (fun D => hd D D.property.1 D.property.2)

theorem positive_line_add {C : Width} (hc : RawWidth true C)
    (hw : GoodWidthIn J W) (hu : u^2 = -1 ∨ RealMatrix W) (h : PDD J W)
    {I : Type*} {L : I → Line (stage E A true J)}
    (hd : ∀ D, DiagonalWidth D → D.In J → (line E u true J (C + D)).vb.Positive L) :
    (line E u true J (C + W)).vb.Positive L := by
  apply VB.Positive.iso _ (rel_line_add E u J hc hw.1.toAGWidth.toRawWidth).iso.symm.vb
  apply positive_add_line E u hw hu h
  intro D hD hs
  exact (hd D hD hs).iso (rel_line_add E u J hc hD.toGoodWidth.toAGWidth.toRawWidth).iso.vb

end

section
variable {t : Bool} (J : Scope) {c : Color} {x : MarkRow}

theorem rel_pencil_two_outer (hx : AGRow t c x) (hu : u^2 = -1 ∨ ∀ i, (x i).im = 0) :
    Rel (line E u t J (2 • FMat.outer x))
      ((2 • Curve.θ (c.geo E)).pull (row E u t J c x)) := by
  rw [Line.nsmul_pull]
  exact rel_line_two_outer E u J hx hu

def pencil_two_outer (hx : AGRow t c x) (hu : u^2 = -1 ∨ ∀ i, (x i).im = 0) :
    Line.Pencil (line E u t J (2 • FMat.outer x)) :=
  ((Curve.pencil _).pull (row E u t J c x)).iso
    (rel_pencil_two_outer E u J hx hu).iso.symm

omit [GradeAPI] in
private theorem rational_two_square {q : ℚ} (hq : 0 ≤ q) :
    ∃ (n : ℕ) (r : ℚ), q = n * (2 * r ^ 2) := by
  let a := q.num.toNat
  let b := q.den
  have hb : (b : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have h : (a : ℚ) = q.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  have eq : (a : ℚ) / b = q := h ▸ q.num_div_den
  refine ⟨a * 2 * b, (2 * (b : ℚ))⁻¹, eq.symm.trans ?_⟩
  push_cast
  field_simp

theorem pencil_q_outer (hx : GoodRow c x) (hu : u^2 = -1 ∨ ∀ i, (x i).im = 0)
    {q : ℚ} (hq : 0 ≤ q) :
    Nonempty (Line.Pencil (line E u true J (q • FMat.outer x))) := by
  obtain ⟨n,r,rfl⟩ := rational_two_square hq
  have eq : ((n : ℚ) * (2 * r ^ 2)) • FMat.outer x = n • (2 • FMat.outer (r • x)) := by
    rw [FMat.outer_smul_of_trivial, mul_smul, Nat.cast_smul_eq_nsmul, mul_smul]
    simp [two_smul]
  rw [eq]
  have hr := (hx.qsmul r).toAGRow
  have hu' : u^2 = -1 ∨ ∀ i, ((r • x) i).im = 0 := by
    apply hu.imp_right
    intro h i
    simp [Rat.smul_def, h]
  exact ⟨((pencil_two_outer E u J hr hu').pow n).iso
    (rel_line_nsmul E u J hr.two_smul_outer.toRawWidth n).iso.symm⟩

theorem pencil_outer (hx : GoodRow c x) (hu : u^2 = -1 ∨ ∀ i, (x i).im = 0) :
    Nonempty (Line.Pencil (line E u true J (FMat.outer x))) := by
  simpa only [one_smul] using pencil_q_outer E u J hx hu zero_le_one

end

end OAI.NumberTheory.BSD.AG.stage
