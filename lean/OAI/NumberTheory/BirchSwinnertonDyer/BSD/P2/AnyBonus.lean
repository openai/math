module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.NullData
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MatrixFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlaceAtlas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SwitchCtrl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Descent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProjectiveOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.BaseChange
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPTensor

/-!
# Family bonus for the trivial plot

For coefficients allowing arbitrary dependence (as used in
refinement), projective frames at all finite axis windows imply
family frames. This works also with bonus guards.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P2
open Log SharedCat

variable {R : Type*} [Ring R]
variable {ι : Type} (b : Budget ι)

section
variable (S : ι → Subring R)
local notation "D" => VP (Plot.any R) b S

private abbrev view (i : ι) : D ⥤ Obj (RawOver (S i)) :=
  VP.evalOver i ⋙ reps _

private def assemble {X Y : D} (g : ∀ i, (VP.evalOver i).obj X ⟶ (VP.evalOver i).obj Y) :
    X ⟶ Y :=
  ⟨fun i => (g i).raw,fun i => (g i).raw_over,VP.good_any _⟩

private theorem split : TestsSplit (view b S) where
  mono X Y f h := by
    have r (i) : Nonempty (SplitMono ((VP.evalOver i).map f)) :=
      ((mono_reps_iff _).mp (h i)).1
    let e (i) := (r i).some
    refine ⟨⟨assemble b S (fun i => (e i).retraction),?_⟩⟩
    ext i : 1
    exact congrArg Proj.Hom.raw (e i).id
  epi X Y f h := by
    have r (i) : Nonempty (SplitEpi ((VP.evalOver i).map f)) :=
      ((epi_reps_iff _).mp (h i)).1
    let e (i) := (r i).some
    refine ⟨⟨assemble b S (fun i => (e i).section_),?_⟩⟩
    ext i : 1
    exact congrArg Proj.Hom.raw (e i).id

private theorem separates : TestsZero (view b S) := by
  intro X Y f h
  ext i : 1
  have : (VP.evalOver i).map f = 0 := (reps _).map_eq_zero_iff.mp (h i)
  exact congrArg Proj.Hom.raw this

end

variable {A I : Type} [Finite I] {P : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P]
  [Mass P ℝ] [Controls P] [ControlsMass P]
  [HasOrdinary P] [RefinesPole P]
variable {r : P} {hr : 0 ≤ mass r} {M : Support A R}
variable (W : ScalarCore (WideLayout A Seam hr) (Plot.any R) M)
variable (k : ι → AxBlock A I) (B : Bonus P Seam)

omit [Finite I] [RefinesPole P] in
private theorem pres (i : ι) :
    (GeoMap.eval P Seam b.u i).PreservesRules (I := I) (B.family b.u).Rule B.Rule := by
  rintro x y g (h|h)
  · exact Or.inl (h.map _ (PreservesSite.eval ..))
  · right
    cases h with
    | covers l e t =>
      simp
      exact .covers l (Seam.Short.compact e i) (t i)
    | side l e t =>
      simp
      exact .side l (Seam.Short.compact e i) (t i)

theorem ScalarCore.family_any
    (h : ∀ i, IsProjectiveFrame 0 0 B.Rule (W.wide (k i))) :
    IsProjectiveFrame 0 0 (B.family b.u).Rule (W.fwide b k) := by
  refine IsProjectiveFrame.of_test _ (split b _) (separates b _) ?_
  intro i
  exact ((h i).precomp_zero _ (GeoMap.preservesApart_eval i) (pres b B i)).exists_calculates

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
