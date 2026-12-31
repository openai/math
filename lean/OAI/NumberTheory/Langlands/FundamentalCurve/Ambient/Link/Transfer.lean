module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Link
public import OAI.NumberTheory.Langlands.FundamentalCurve.Rule
import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Lane.Fuse

/-!
Calibration and separation across ambient equivalence.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

variable {k l : Type} [Field k] [Field l]
variable {C : Type 2} [Category.{1} C]
variable {G H : Ground} {F : Frame k G.Z} {F' : Frame l H.Z}
variable {p : F.site.Sh ⥤ C} {q : F'.site.Sh ⥤ C}
variable {S : Tower p} {T : Tower q} {e : Retag k l}

variable [p.IsEquivalence] [q.IsEquivalence] [AllMoves F] [AllMoves F']
variable [IsSite F.site] [IsSite F'.site]
variable [G.Places] [H.Places] [ContinuousConstSMul G.Z G.Pt] [ContinuousConstSMul H.Z H.Pt]
variable [HaveCalibration]

namespace Link

variable (w : Link p q)
include w

section
variable {a b : Bool}
variable {M : Marks G.Pt (F.oneStage a)} {M' : Marks H.Pt (F'.oneStage b)}
variable {N : Marks G.Z (F.twoStage a)} {N' : Marks H.Z (F'.twoStage b)}

/-- Comparison of the two legs by any ambient iso entails the calibrated
comparison, for the motion reading induced by this iso. -/
theorem transfer (h : Calibrates M N) (h' : Calibrates M' N')
    (y : leg p a ≅ leg q b) : Nonempty (Calibrated (w.reading y) M M' N N') :=
  HaveCalibration.calibrated h h' (w.reading y)

end

variable [F.TubeLaw] [F'.TubeLaw]
variable {M : Marks G.Pt (F.oneStage false)} {M' : Marks H.Pt (F'.oneStage false)}
variable {N : Marks G.Z (F.twoStage false)} {N' : Marks H.Z (F'.twoStage false)}

/-- Any comparison of Y descends to the curve. -/
theorem separates (h : Calibrates M N) (h' : Calibrates M' N')
    (y : leg p false ≅ leg q false) :
    ∃! v : leg p true ≅ leg q true, quotient p ≫ v.hom = y.hom ≫ quotient q := by

  obtain ⟨c⟩ := w.transfer h h' y
  let L := w.left y
  let R := w.right false
  obtain ⟨I,e⟩ := (Display.Eqn.view_bijective (L.load 2)).2 (N.ord (.single 1 0))
  have e' : I.view (R.load 2) = N'.ord (.single 1 0) := by
    rw [← across_eqn (i := L.load 2)]
    refine (congrArg (across (L.load 2) (R.load 2)).eqn e).trans ?_
    exact c.ord₂ ⟨by simp,by simp [Pattern.single_zero]⟩
  have l : L.Cuts I :=
    fun X i j => (congrArg (fun J => Display.Eqn.on J (F.point _ X (Context.pair i j))) e).trans
      (h.tube ..).symm
  have r : R.Cuts I :=
    fun X i j => (congrArg (fun J => Display.Eqn.on J (F'.point _ X (Context.pair i j))) e').trans
      (h'.tube ..).symm
  obtain ⟨v,hv⟩ := L.fuse R l r
  change _ = y.hom ≫ 𝟙 _ ≫ quotient q at hv
  rw [Category.id_comp] at hv
  exact ⟨v,hv,fun v' hv' => Iso.ext ((cancel_epi (quotient p)).1 (hv'.trans hv.symm))⟩

end Link
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
