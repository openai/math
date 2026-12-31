module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Double.Mark
public import OAI.NumberTheory.Langlands.Wires.Window
import OAI.NumberTheory.Langlands.Wires.Lattice
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.SbFactor

/-! # Span after whiskering, inside a window -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Double
open Diagonal Depths
open scoped Ac

variable {D : Cloud} {t d : ℝ} {L X Y : D.N}

def cv (D : Cloud) (t : ℝ) {X Y : D.N} (f : D.W.Mat X Y) :
    Mor (D.W.panel t X) (D.W.panel t Y) :=
  D.W.paneCoeff le_rfl f

theorem incl_cv {f : D.W.Mat X Y} :
    Win.incl.map (cv D t f) = D.W.coeff f t := rfl

theorem cv_seq {Z : D.N} (f : D.W.Mat X Y) (g : D.W.Mat Y Z) :
    cv D t (f ≫ₐ g) = cv D t f ≫ₐ cv D t g :=
  D.W.paneCoeff_seq ..

theorem cv_sub (f g : D.W.Mat X Y) :
    cv D t (f - g) = cv D t f - cv D t g := by
  apply Win.incl_faithful D.C t
  rw [incl_cv, AF.map_sub, incl_cv, incl_cv, D.W.coeff_sub]
  rfl

local notation "ℓ" => len (Win D.C t)
local notation "ex" => Win.incl_exact D.C t
local notation "faith" => Win.incl_faithful D.C t

private theorem len_sub {Z : Win D.C t} (U : Sb Z) :
    (ℓ).sb U = (len D.C).sb (Win.incl.sub U) :=
  (Win.incl_len U.obj).symm.trans
    ((len D.C).isIso ((ex).leftExact.objComp_isIso U))

theorem len_cv_range {c : D.W.Mat X X} (hd : 0 ≤ d) (hd' : d ≤ t)
    (hc : (D.W.coeff c t).range = Depths.D (t-d) _) :
    (ℓ).sb (cv D t c).range = d * D.W.rank X := by
  rw [len_sub, (ex).sub_range, incl_cv]
  erw [hc]
  exact Mark.len_mark _ _ _ _ hd hd'

variable (s : Span D L) (f : D.W.Mat X Y)
    (h : D.W.Mat (X ⊗ₒ L) (Y ⊗ₒ L))

def tread (t : ℝ) (X : D.N) (i : ℕ) :
    Sb (D.W.panel t (X ⊗ₒ L)) :=
  (cv D t (D.R.active.wl X (s.high i))).ker

def stepPort (X : D.N) (i : ℕ) :
    D.W.Mat (X ⊗ₒ L) (X ⊗ₒ s.V i) :=
  D.R.active.wl X (s.port i)

def stepGap (i : ℕ) :
    D.W.Mat (X ⊗ₒ L) (Y ⊗ₒ s.V i) :=
  (h ≫ₐ stepPort s Y i) -
    (stepPort s X i ≫ₐ D.R.active.wr f (s.V i))

private theorem sub_tread (i : ℕ) :
    Win.incl.sub (tread s t X i) = s.onLeft t X i := by
  rw [tread, (ex).sub_ker, incl_cv]
  rfl

theorem tread_gap (i : ℕ) :
    (ℓ).sb ((cv D t (stepGap s f h i)).push (tread s t X (i+1))) =
      s.flaw t f h i := by
  rw [len_sub, (ex).sub_push, incl_cv, sub_tread]
  rfl

theorem tread_excess (i : ℕ)
    {c : D.W.Mat (X ⊗ₒ s.V i) (X ⊗ₒ s.V i)}
    (hc : (D.W.coeff c t).range = Depths.D (t-d) _) :
    let P := (cv D t (stepPort s X i)).push (tread s t X (i+1))
    (ℓ).sb P - (ℓ).sb (P ⊓ (cv D t c).range) = D.W.rank X * s.excess t d i := by
  dsimp only
  rw [len_sub, len_sub (_ ⊓ _), (ex).sub_inf, (ex).sub_range,
    incl_cv, (ex).sub_push, incl_cv, sub_tread]
  erw [hc]
  exact Mark.excess D t d X (s.high (i+1)) (s.port i)

variable {s f h} {δ : ℝ} (g : s.Good t d f h δ)
include g

theorem tread_low : tread s t X 0 = ⊥ := by
  apply (faith).sub_injective
  rw [sub_tread, AF.sub_bot]
  exact Mark.bot D t X _ g.low

theorem tread_top : tread s t X s.n = ⊤ := by
  apply (faith).sub_injective
  rw [sub_tread, AF.sub_top]
  exact Mark.top D t X _ g.top

private theorem tread_grade' (i : ℕ) (hi : i < s.n) (Z : D.N) :
    s.onLeft t Z (i+1) ⊓ (D.W.coeff (stepPort s Z i) t).ker = s.onLeft t Z i :=
  Mark.inf D t Z _ _ _ (g.grade_mono i hi)

theorem tread_grade (i : ℕ) (hi : i < s.n) :
    tread s t X (i+1) ⊓ (cv D t (stepPort s X i)).ker = tread s t X i := by
  apply (faith).sub_injective
  rw [(ex).sub_inf, (ex).sub_ker, incl_cv, sub_tread, sub_tread]
  exact tread_grade' g i hi X

theorem tread_good (i : ℕ) (hi : i < s.n) :
    tread s t X i ≤ (cv D t (stepGap s f h i)).ker := by
  rw [← (faith).sub_le_sub, (ex).sub_ker, incl_cv, sub_tread]
  change s.onLeft t X i ≤ (D.W.coeff (stepGap s f h i) t).ker
  rw [stepGap,
    D.W.coeff_sub, D.W.coeff_seq, D.W.coeff_seq,
    Mor.le_ker_iff, Mor.seq_sub]
  apply sub_eq_zero.mpr
  trans (0 : Mor ..)
  · rw [← Mor.le_ker_iff, Mor.ker_seq, ← Mor.push_le_iff]
    refine (g.filtered i hi.le).trans ?_
    rw [← tread_grade' g i hi Y]
    exact inf_le_right
  · symm
    rw [← Mor.le_ker_iff, Mor.ker_seq, ← tread_grade' g i hi X]
    exact inf_le_right.trans (Mor.ker_le_pull ..)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Double
