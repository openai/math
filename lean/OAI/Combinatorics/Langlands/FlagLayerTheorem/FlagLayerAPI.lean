module

public import OAI.NumberTheory.Langlands.FlagDegree
public import OAI.NumberTheory.Langlands.Degree.HN2
public import OAI.NumberTheory.Langlands.Degree.LovaszDefs

/-!
# Flag degree interface

API for applications.
-/

public section
namespace OAI.Combinatorics.Langlands

open NumberTheory.Langlands

universe u

class FlagLayerTheorem : Prop where
  degree_val {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
    (d : FlagDegree L) (x : L) : d.degree x = d (.ind x)
  degree_hn_l2 {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
    (d : FlagDegree L) : d.degree.hn.L2
  optimal {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
    (d : FlagDegree L) (x : Score2 L) :
    d x - ↑(dist x 0 ^ 2 / 2 : ℝ) ≤ d d.degree.hn2 - ↑(dist d.degree.hn2 0 ^ 2 / 2 : ℝ)
  optimal_gap {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
    (d : FlagDegree L) (x : Score2 L) :
    d x - ↑(dist x 0 ^ 2 / 2 : ℝ) ≤
      d d.degree.hn2 - ↑(dist d.degree.hn2 0 ^ 2 / 2 : ℝ) - ↑(dist x d.degree.hn2 ^ 2 / 2 : ℝ)
  lovasz {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
    (d : FlagDegree L) (x : Score2 L) : d.degree.lovasz x = d x
  dense_ind {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
    (d : FlagDegree L) (h : Dense {x | d x ≠ ⊥}) :
    letI := Ranked.metricSpace L; Dense {x | d (.ind x) ≠ ⊥}

end OAI.Combinatorics.Langlands
