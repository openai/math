module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Positive.Definable.Display
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Map
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.SubdivisionExists

/-!
# Positive diagrams specifying apartment projections
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet.Positive

open Oscillator Filter
open scoped NNRat
open MvPolynomial (aeval)
variable {p : ℕ} [Fact p.Prime] {N L : Type} [Finite L] {I J : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]

variable [Engine] [Nontrivial N]

namespace Definable

lemma graph (p : ℕ) [Fact p.Prime] (a : Apt N) (S : Finset (Cell Plane))
    {C : Cell Plane} (hC : C ∈ S) (t b : ℝ) (T U : Term I) :
    Definable p N I (fun c X => Graph c.w a S C t b (aeval X T) (aeval X U)) := by
  classical
  let r (i : Cell Plane) : S := if h : i ∈ S then ⟨i,h⟩ else ⟨C,hC⟩
  let v (i : Cell Plane) : Term (I ⊕ S) := MvPolynomial.X (.inr (r i))
  refine (ex (and (all fun i : S => display p N a i t b (v i)) <|
    and (null p N t (MvPolynomial.rename Sum.inl T - ∑ i ∈ S, v i))
        (null p N t (MvPolynomial.rename Sum.inl U - v C)))).iff ?_
  intro c X
  simp only [map_sub, map_sum, MvPolynomial.aeval_rename, v, MvPolynomial.aeval_X,
    Function.comp_def, Sum.elim_inl, Sum.elim_inr, Subtype.forall]
  constructor
  · rintro ⟨Y,k⟩
    exact ⟨Y ∘ r,k⟩
  · rintro ⟨Y,k,l,m⟩
    let Z (i : S) := Y i
    have e i (hi : i ∈ S) : Y i = Z (r i) := by simp [Z,r,hi]
    exact ⟨Z,fun i hi => by rw [← e i hi]; exact k i hi,
      by rwa [← Finset.sum_congr rfl e], by rwa [← e C hC]⟩

end Definable


open Assembly Model

/-- Specification of a projection. Free parameters are the input and output signals.
`b` is the finite valuation lower bound on inputs. -/
structure Projects {D : Stage p N κ} (M : Model D.rawData) (a : Apt N)
    (C : Cell Plane) (t b : ℝ) (F : Code N Bool) : Prop where
  sound {w : World D} {X} (h : F.Holds w X) :
    w.Val t (X false) b ∧ w.Val t (X true) b ∧
    (M.cuts w t a).proj C (M.val w t (X false)) = M.val w t (X true)
  complete {w : World D} {X} (hx : w.Val t (X false) b) (hy : w.Live t (X true)) :
    F.Poss w X ↔ (M.cuts w t a).proj C (M.val w t (X false)) = M.val w t (X true)

theorem Projects.total {D : Stage p N κ} {M : Model D.rawData} [Good M]
    {w : World D} {a : Apt N} {C : Cell Plane} {t b : ℝ} {F : Code N Bool}
    (h : Projects M a C t b F) {X} (hx : w.Val t X b) :
    ∃ Y, F.Poss w (fun i => cond i Y X) := by
  obtain ⟨u,k,Y,hy,e⟩ := Good.represent ((M.cuts w t a).proj C (M.val w t X))
  change w.Free u at k
  rw [Good.map_cuts,Good.map_val k.le hx.live] at e
  obtain ⟨v,l,r⟩ := (h.complete (X := fun i => cond i Y X) (hx.extend k.le) hy).mpr e
  exact ⟨_,v,k.trans l,r⟩


/-- Each apartment projection is specified by a countable positive diagram. -/
theorem diagram (p : ℕ) [Fact p.Prime] (a : Apt N) (C : Cell Plane) (t b : ℝ) :
    ∃ F : Code N Bool, ∀ {L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
      [Finite L] [∀ n, Finite (Ls n)] {D : Stage p N κ}
      (M : Model D.rawData) [Good M], Projects M a C t b F := by
  obtain ⟨S,hs,hc⟩ := Cell.exists_isSubdivision_mem (d := C) le_top
  let x := (MvPolynomial.X false : Term Bool)
  let y := (MvPolynomial.X true : Term Bool)
  obtain ⟨F,hF⟩ := (Definable.val p N t b x).and <| (Definable.val p N t b y).and
    (Definable.graph p a S hc t b x y)
  refine ⟨F,fun {L Ω Ls κ _ _ D} M _ => ?_⟩
  have k (w : World D) X := hF ⟨L,Ω,Ls,κ,D,w⟩ X
  simp only [x,y,MvPolynomial.aeval_X] at k
  constructor
  · intro w X h
    obtain ⟨hx,hy,g⟩ := (k w X).mp h
    exact ⟨hx,hy,g.correct hs hc hx.live hy.live⟩
  · intro w X hx hy
    constructor
    · rintro ⟨v,l,h⟩
      exact ((k v X).mp h).2.2.sound hs hc hx.live hy l
    · intro e
      obtain ⟨v,l,g⟩ := (graph_iff hs hc hx hy).mpr e
      have y := (grade_val (M := M) hy b).mp (e ▸ grade_proj a C ((grade_val hx.live b).mpr hx))
      exact ⟨v,l,(k v X).mpr ⟨hx.extend l.le,y.extend l.le,g⟩⟩

end Parapet.Positive

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
