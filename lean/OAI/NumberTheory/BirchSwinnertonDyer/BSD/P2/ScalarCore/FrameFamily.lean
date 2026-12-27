module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MatrixFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProjectiveOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPTensor

/-!
# Family criteria for scalar frames

Family frames give point frames by evaluation after constant-family
restriction. Enlarging support is automatic.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ScalarCore
open CategoryTheory Log

variable {A I : Type}
variable {P S R : Type*} [Ring R]
  [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
  [Apart S] [Nulls S] [Mass P ℝ] [Mass S ℝ]
  [Controls P] [Controls S] [ControlsMass P] [ControlsMass S] [ControlsFlip S]
variable {r : P} {hr : 0 ≤ mass r} {L : Plot R} {M : Support A R}
variable (W : ScalarCore (WideLayout A S hr) L M)

section
variable [Finite I] {ι : Type} (b : Budget ι) (B : ι → AxBlock A I)
variable {G : Rules (Twist I P S)} {G' : Rules (Twist I (Ctrl b.u P) (Ctrl b.u S))}

theorem projFrame_of_family
    (pres : (GeoMap.const P S b.u).PreservesRules G G')
    (h : IsProjectiveFrame 0 0 G' (W.fwide b B))
    (i : ι) :
    IsProjectiveFrame 0 0 G (W.wide (B i)) := by
  have k := h.precomp_zero (GeoMap.const P S b.u) (GeoMap.preservesApart_const ..) pres
  have e := k.map_same (VP.evalOver i)
  exact e

theorem family_enlarge
    (h : IsProjectiveFrame 0 0 G' (W.fwide b (fun i => AxBlock.of (B i).k))) :
    IsProjectiveFrame 0 0 G' (W.fwide b B) := by
  have j (i : ι) : M (AxBlock.of (B i).k).s ≤ M (B i).s := M.mono (B i).range_subset
  have e := h.map_same (VP.enlarge j)
  exact e
end

theorem framed_of_family
    (family : ∀ {I ι : Type} [Finite I] (b : Budget ι) (k : ι → I ↪ A),
      IsProjectiveFrame 0 0 ⊥ (W.fwide b (fun i => AxBlock.of (k i)))) :
    W.Framed where
  family b B := W.family_enlarge b B (family b _)
  point B := W.projFrame_of_family (.basic (0 : Unit → ℝ)) (fun _ => B)
    (fun _ _ _ h => h) (W.family_enlarge _ _ (family _ _)) ()

variable [Edges S] [Triangles S] [GuardSite P S]
  [∀ {ι : Type} (u : ι → ℝ), Edges (Ctrl u S)]
  [∀ {ι : Type} (u : ι → ℝ), Triangles (Ctrl u S)]
  [∀ {ι : Type} (u : ι → ℝ), GuardSite (Ctrl u P) (Ctrl u S)]

theorem goodFrame_of_family
    (site : ∀ u : Unit → ℝ, PreservesSite (Ctrl.const (P := P) u) (Ctrl.const (P := S) u))
    (family : ∀ {I ι : Type} [Finite I] (b : Budget ι) (k : ι → I ↪ A),
      IsProjectiveFrame 0 0 FrameRule (W.fwide b (fun i => AxBlock.of (k i)))) :
    W.GoodFrame where
  family b B := W.family_enlarge b B (family b _)
  point B := W.projFrame_of_family (.basic (0 : Unit → ℝ)) (fun _ => B)
    (GeoMap.preservesFrameRule _ (site _))
    (W.family_enlarge _ _ (family _ _)) ()

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ScalarCore
