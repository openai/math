module

public import OAI.NumberTheory.Langlands.EN.Physical
public import OAI.NumberTheory.Langlands.EN.ReadingDefs
public import OAI.NumberTheory.Langlands.FinLaw.EntropyDefs
public import Mathlib.Analysis.Real.Sqrt

/-!
# Comparing uniform readings

Properties of tags of uniform readings (here presented as pieces) in any
generic cone on finite alphabets. Entropies in nats. `w` is the repetition
rate: no positivity assumption is needed (`w ≥ 0` follows).

* Paper 1, `fixed:prediction`: the sharpened distance bound for equal
  target sizes and the prediction lower bound for pairing.
* Paper 4, `heat:reading`: distance bound by conditional entropies,
  pairing at least half the mutual information.
* Paper 8, `lem:threshold-shannon`: pairing at most the mutual
  information (plus the aforementioned distance bound). This module
  concerns readings themselves, not the channel extension.

These bounds should be compared to tag squared norm, which for a
piece is log target size times the repetition rate.
-/

public section

namespace OAI.NumberTheory.Langlands.EN

open FinLaw (unif)

class PredictionResults : Prop where
  /-- Sharpened distance bound, also when the common alphabet size is one
  (then both sides zero). -/
  dist_tag_sq_le {G : Geo finiteKit} [IsCone G] {w : ℝ} (h : HasRate G w)
      {A B C : Lab finiteKit} (p : Piece A B) (q : Piece A C) (he : Nat.card B = Nat.card C) :
    let a := Real.log (Nat.card B)
    let c := (unif A).entropy (fun x => (p x, q x))
    dist (tag G p) (tag G q) ^ 2 ≤ w * (4 * a * (c-a) / c)

  /-- Sharpened prediction estimate including singleton (both sides zero then,
  since `a` is zero). -/
  predict_tag_sharp {G : Geo finiteKit} [IsCone G] {w : ℝ} (h : HasRate G w)
      {A B C : Lab finiteKit} [AddCommGroup C]
      (p : Piece A B) (q : Piece A C) (f : B → C) :
    let a := Real.log (Nat.card C)
    let e := (unif A).entropy (fun x => q x - f (p x))
    w * (a - 2*a*e / (a+e)) ≤ pairing (tag G p) (tag G q)

  predict_tag {G : Geo finiteKit} [IsCone G] {w : ℝ} (h : HasRate G w)
      {A B C : Lab finiteKit} [AddCommGroup C]
      (p : Piece A B) (q : Piece A C) (f : B → C) :
    w * (Real.log (Nat.card C) - 2 * (unif A).entropy (fun x => q x - f (p x))) ≤
      pairing (tag G p) (tag G q)

  pairing_tag_nonneg {G : Geo finiteKit} [IsCone G] {w : ℝ} (h : HasRate G w)
      {A B C : Lab finiteKit} (p : Piece A B) (q : Piece A C) :
    0 ≤ pairing (tag G p) (tag G q)

class ReadingComparisonResults : Prop where
  dist_tag_le {G : Geo finiteKit} [IsCone G] {w : ℝ} (h : HasRate G w)
      {A B C : Lab finiteKit} (p : Piece A B) (q : Piece A C) :
    dist (tag G p) (tag G q) ≤ √(w * (unif A).condEntropy p q) + √(w * (unif A).condEntropy q p)

  le_pairing_tag {G : Geo finiteKit} [IsCone G] {w : ℝ} (h : HasRate G w)
      {A B C : Lab finiteKit} (p : Piece A B) (q : Piece A C) :
    w * (unif A).mutualInfo p q / 2 ≤ pairing (tag G p) (tag G q)

class InformationBoundResults : Prop where
  pairing_tag_le {G : Geo finiteKit} [IsCone G] {w : ℝ} (h : HasRate G w)
      {A B C : Lab finiteKit} (p : Piece A B) (q : Piece A C) :
    pairing (tag G p) (tag G q) ≤ w * (unif A).mutualInfo p q

export PredictionResults (dist_tag_sq_le predict_tag_sharp predict_tag pairing_tag_nonneg)
export ReadingComparisonResults (dist_tag_le le_pairing_tag)
export InformationBoundResults (pairing_tag_le)

end OAI.NumberTheory.Langlands.EN
