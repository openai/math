module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Seam
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Comparison

/-! The full horizontal product as a rack. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} [Coherent B.R]
open Shutter
variable {G : Type} [Fintype G] {S : SectorRay B G}
open FundamentalCurve.Toric

namespace HB
variable {w : ℝ} {H : HB B.R w}
  (pos : 0 < w) (h : H.Law)

abbrev panel (H : HB B.R w) (d : ℕ) := colB (fun _ : Fin d => H.E)
abbrev panelT (H : HB B.R w) (S : SectorRay B G) {d} (c : Fin d → ℝ) :=
  colB (fun j => H.twist S (c j))

def stack : (d : ℕ) → Rack (H.panel d).gen (Fin d)
  | 0 => rack0 B.R.unit
  | d+1 => consRack (axis pos h) (stack d)

lemma shape (d) (P z) :
    (stack pos h d).shape P z = colBox (fun j => H.pkt (P j) (z j)) := by
  induction d with
  | zero => exact iInf_of_empty _
  | succ d ih =>
    refine (cons_shape (axis pos h) (stack pos h d) P z).trans ?_
    rw [ih]
    rfl

lemma width (d i) : (stack pos h d).width i = w := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact ih j

variable [∀ v : B.R.Place, v.canSpec.Good] [NeutralTensor B.R]
  (l : Local B H) (k : ∀ t, H.Translation S t)

include l k

lemma seams (d c) :
    Seam S (H.panel d) (H.panelT S c) (.refl _) (stack pos h d) c := by
  induction d with
  | zero => exact Seam.empty (A := B.R.unit) c NeutralTensor.unit
  | succ d ih =>
    have a := Seam.cons c (seam pos h l _ (k _)) (ih _)
    convert! a using 1
    apply IsoA.ext
    exact (tMap_aid ..).symm

lemma seam_aux (d c) (A : B.R.Bundle) (n : A.Neutral) :
    Seam S ((H.panel d).tensor A) ((H.panelT S c).tensor A) (.refl _)
      ((stack pos h d).map (ambL _ A)) c := by
  convert! (seams pos h l k d c).extend n using 1
  apply IsoA.ext
  exact (tMap_aid ..).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB
