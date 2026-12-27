module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Sparse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch.Control
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Remove
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dock
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.BranchPose.Formula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch.SpectatorRemoval

/-!
# Removal estimate for sparse ribbons

Needed before proving full frame tameness; later extended via ghosts.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

variable {C : Context} {I : Type} {u : I → ℝ} {b : I → Branch} {X Y : I → Ribbon}
variable (cx : Ctrl C u X) (cy : Ctrl C u Y)
variable (cb : Branch.Ctrl u b X) (fit : ∀ i, (b i).Fits (X i) (Y i))
include cx cy cb fit

theorem removal_cost :
    Wide.Fee.Tame Place.sizeR u (fun i => (b i).fee (X i) (Y i)) :=
  .shift (Wide.PoleCtrl.single cb.place (cb.cost cx.toGeo cy.toGeo fit)).smallPole

lemma Compact.removal (kx : Compact C X) (ky : Compact C Y) :
    Wide.MapTame C.tame Place.sizeR u (fun i => remove C (X i) (Y i) (b i)) := by
  refine kx.map_of_docks ky cx cy ?_
  intro W _ r light e p q hx hy
  obtain ⟨d,hd⟩ := hx.position hy (fun i => fit _) (cb.reindex r e)
  refine Wide.Docks.locally ((Locally.cases d).mono ?_)
  rintro J _ j ⟨i,hi⟩
  let V := W.pull j (W.b.comp j)
  let s : W.Step V := W.pullStep j _ .rfl
  have : Nonempty V.α := ‹Nonempty J›
  obtain ⟨g⟩ := hd s i hi
  exact (hx.step s).docks (hy.step s) (light.comp j) (fun a =>
    (Filter.eventually_ge_atTop (a + g.cost)).mono (fun _ pay => ⟨_,g.onE pay⟩))

lemma Sparse.removal (kx : Sparse X) (ky : Sparse Y) :
    Wide.MapTame C.tame Place.sizeR u (fun i => remove C (X i) (Y i) (b i)) := by
  let s i := ((X i).star.face : Set ℝ) ∪ (Y i).star.face
  have xs i : ((X i).star.face : Set ℝ) ⊆ s i := Set.subset_union_left
  have ys i : ((Y i).star.face : Set ℝ) ⊆ s i := Set.subset_union_right
  let ks := kx.face.union ky.face
  let x := cx.crop s
  let y := cy.crop s
  have m i : (b i).leaf ∈ s i := xs i (fit i).toCover.leaf_X.1
  let h i := (fit i).crop C (m i)
  have cb' : Branch.Ctrl u b (fun i => (X i).crop C (s i)) :=
    cb.of_width (fun i => by simp [width,base_crop_mem _ _ (m i)])
  exact More.Moves.map_tame
    (fun i => (fit i).moves_crop (cx.valid i) (cy.valid i) (xs i) (ys i))
    (cx.good_specs_inc cy (fun i => (cx.valid i).more (xs i))
      (fun i => (cy.valid i).more (ys i)) _)
    (kx.frame_tame cx) (ky.frame_tame cy)
    (Compact.removal x y cb' h (.of_crop ks xs) (.of_crop ks ys))
    (removal_cost x y cb' h)
    (fun i => (h i).remove (x.valid i) (y.valid i))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
