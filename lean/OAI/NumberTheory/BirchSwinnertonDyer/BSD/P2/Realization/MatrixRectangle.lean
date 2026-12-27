module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Framem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Stitch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Window
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Rep.Cert.Scalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Certificate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.FrameCompare

/-!
# Rectangle identification of global sections

In an ordinary window and with integral or finite coefficients.
We give the identification with the literal Box windows.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P2.Realization
open Log P3

attribute [local instance 2000] Preorder.smallCategory

variable (R : Realization) [R.World]

/-- Lightweight version of `frameBox`. -/
noncomputable def frameBoxFast :
    (R.frame.restrict (wideRect_le_wide R.ref_nn)).Eqv
      ((R.cert.rectangular Seam).restrict (wideRect_le_rect R.ref_nn)) := by
  exact R.frameBox

@[expose] section

def frameBoxFastm (m : ℕ) [NeZero m] :
    ((R.framem m).restrict (wideRect_le_wide R.ref_nn)).Eqv
      (((R.cert.rectangular Seam).baseChange (R.reduceHom m)
        (R.reduceHom_supported m)).restrict (wideRect_le_rect R.ref_nn)) :=
  R.frameBoxFast.baseChange (R.reduceHom m) (R.reduceHom_supported m)

variable {I : Type} [Finite I]

/-- Supported box diagram in a window. -/
@[instance_reducible]
def rectDeck (B : AxBlock ℝ I) : Rect.Net (I → Pole) (RawOver (R.palette B.s)) :=
  R.supported.win B.range_subset


omit [R.World] in
/-- Stitch hypothesis for a rectangle. -/
theorem stitch_rect (B : AxBlock ℝ I) (d : I → Pole) :
    B.Stitch (RectLayout ℝ Seam R.ref) (WideRectLayout ℝ Seam R.ref_nn)
      (Twist.rectangle d) :=
  B.stitchRect _ rfl

/-- Rectangle Γ comparison, natural in all pole variables. -/
def rectΓ (B : AxBlock ℝ I) :
    rects ⋙ P2.Γ (R.frame.mat B) ≅ R.rectDeck B ⋙ reps _ :=
  NatIso.ofComponents
    (fun d => R.frameBoxFast.toEqv.stitch (R.stitch_rect B d))
    fun {d c} f => R.frameBoxFast.toEqv.stitch_naturality
      (R.stitch_rect B d) (R.stitch_rect B c) ⟨f.le, le_rfl⟩

/-- Rectangle Γ comparison at finite level. -/
def rectΓm (m : ℕ) [NeZero m] (B : AxBlock ℝ I) :
    rects ⋙ P2.Γ ((R.framem m).mat B) ≅ R.rectDeck B ⋙ R.reduceOver m B.s ⋙ reps _ :=
  NatIso.ofComponents
    (fun d => (R.frameBoxFastm m).toEqv.stitch (R.stitch_rect B d))
    fun {d c} f => (R.frameBoxFastm m).toEqv.stitch_naturality
      (R.stitch_rect B d) (R.stitch_rect B c) ⟨f.le, le_rfl⟩

def rectIso (B : AxBlock ℝ I) (d : I → Pole) :
    (P2.Γ (R.frame.mat B)).obj (Twist.rectangle d) ≅
      (reps _).obj ((R.rectDeck B).obj d) :=
  (R.rectΓ B).app d

def rectIsom (m : ℕ) [NeZero m] (B : AxBlock ℝ I) (d : I → Pole) :
    (P2.Γ ((R.framem m).mat B)).obj (Twist.rectangle d) ≅
      (reps _).obj ((R.reduceOver m B.s).obj ((R.rectDeck B).obj d)) :=
  (R.rectΓm m B).app d

variable {ι : Type} (b : Budget ι) (B : ι → AxBlock ℝ I)

@[instance_reducible]
def frectDeck :
    Rect.Net (I → Ctrl b.u Pole) (VP R.plot b (fun i => R.palette (B i).s)) :=
  R.cert.win b (fun i => (B i).range_subset)

omit [R.World] in
theorem fitsRect (d : I → Ctrl b.u Pole) (hw : ∀ i, 0 ≤ mass (d i)) :
    (WideRectLayout ℝ Seam R.ref_nn).Fits b (fun i => (B i).s)
      (fun i => ((Twist.rectangle d).eval i).inflate R.ref (B i).k) :=
  (Twist.fits_wideRect R.ref_nn _ rfl (((Twist.wide_rectangle d).mpr hw).wideWith.le_width)).enlarge
    (fun i => (B i).range_subset)

def frectIso (d : I → Ctrl b.u Pole) (hw : ∀ i, 0 ≤ mass (d i)) :
    (P2.Γ (R.frame.fmat b B)).obj (Twist.rectangle d) ≅
      (reps _).obj ((R.frectDeck b B).obj d) :=
  R.frameBoxFast.toEqv.fstitch b B ((Twist.wide_rectangle d).mpr hw) (R.fitsRect b B d hw)

theorem frectIso_naturality {d d' : I → Ctrl b.u Pole}
    (hw : ∀ i, 0 ≤ mass (d i)) (hw' : ∀ i, 0 ≤ mass (d' i)) (h : d ≤ d') :
    (P2.Γ (R.frame.fmat b B)).map (rects.map (homOfLE h)) ≫ (R.frectIso b B d' hw').hom =
      (R.frectIso b B d hw).hom ≫ (reps _).map ((R.frectDeck b B).map (homOfLE h)) :=
  R.frameBoxFast.toEqv.fstitch_naturality b B
    ((Twist.wide_rectangle d).mpr hw) (R.fitsRect b B d hw)
    ((Twist.wide_rectangle d').mpr hw') (R.fitsRect b B d' hw') ⟨h, le_rfl⟩

end
end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
