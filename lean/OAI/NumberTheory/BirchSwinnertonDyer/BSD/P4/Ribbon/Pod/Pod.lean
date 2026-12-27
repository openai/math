module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.StepTame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.MapTame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Broadcast
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Aster.Fork
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SpinControl

/-!
# Two-axis capsule and arbitrary-arity switch estimates

For a switch X → Y, at the expense of forgetting all but the
root-connecting spokes, and ordinary restriction. At any one place:

* Patch X critical (pin elsewhere) on leaves other than Y's root,
  and forget these critical leaves. Strict band equality.
* Reset Y by exactly the same bases change, still on leaves
  so strict band equality.
* The asserted switch becomes: switch on sparse shapes (on target
  keep leaf of X root; also keep a deadness witness if necessary),
  then ordinary activation, with no criticality assumed. Both of
  these components already have estimates.
* To see that activation makes sense: the target spectator widths
  dominate those on the corresponding source spectators.

In particular no reciprocal control on any mass or difference is
needed here.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Pod

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Stars

section
variable {X Y : Ribbon} {s : Set ℝ}

lemma keep_le (h : X.star ≤ Y.star) (k : X.star.root ∈ s)
    (d : (Y.keep s).star.mask.Nonempty → Y.star.mask.Nonempty) :
    (X.keep {Y.star.root}).star ≤ (Y.keep s).star := by
  rw [Aster.le_iff_edge]
  constructor
  · intro i m
    obtain ⟨m,e⟩ := (X.mem_face_keep _).mp m
    exact (Y.mem_face_keep _).mpr ⟨h.1 m, e.elim (fun f => .inr (f.symm ▸ k)) .inl⟩
  intro t g p i leaf
  obtain ⟨z,hz,_⟩ := (Y.keep s).star.positive_iff.mp p
  obtain ⟨l,e⟩ := (X.leaf_keep _).mp leaf
  change i = Y.star.root at e; subst i
  have n := l.2.symm
  have l' := (Y.leaf_keep s).mpr ⟨⟨h.1 X.star.root_mem,n⟩,k⟩
  rw [Aster.edge_leaf _ _ _ leaf, root_keep, Aster.edge_leaf _ _ _ l']
  have r : (Y.keep s).star.edge t g Y.star.root = 0 := Aster.edge_root ..
  rw [r, zero_add, root_keep, wind_keep, wind_keep]
  simpa using Aster.reverse_le (d ⟨z,hz⟩) h l
    (t X.star.root - t Y.star.root) (g X.star.root * (g Y.star.root)⁻¹)

lemma keep_pair (h : X.star ≤ Y.star) :
    ∃ j, (X.keep {Y.star.root}).star ≤ (Y.keep {X.star.root,j}).star := by
  by_cases l : Y.star.mask.Nonempty
  · exact ⟨0,keep_le h (by simp) (fun _ => l)⟩
  obtain ⟨j,m,z⟩ := Y.star.exists_zero_wind l
  refine ⟨j,keep_le h (by simp) (fun e => ?_)⟩
  exact ((Aster.mask_iff_alive _).mp e _ ((Y.leaf_keep _).mpr ⟨m,by simp⟩) z).elim

variable (X Y)

abbrev stretch := Y.width + (X.patchWidth {Y.star.root} - X.width)

abbrev v : Place ℚ := .two

abbrev left := X.ghost v {Y.star.root}

abbrev right := Y.reset v.spare (stretch X Y)

variable {X Y} (h : Switch X Y)
include h

lemma stretch_off (i : ℝ) (hi : i ∉ Y.leaves) :
    stretch X Y i = Y.width i := by
  suffices X.patchWidth {Y.star.root} i = X.width i by simp [stretch,this]
  by_cases l : i ∈ X.leaves
  · exact X.patchWidth_mem _ (show i = Y.star.root from
      by_contra fun n => hi (Y.mem_leaves.mpr ⟨h.star.1 (X.mem_leaves.mp l).1,n⟩))
  exact X.patchWidth_off _ l

lemma link : Reset (right X Y) Y v.spare :=
  (Reset.reset _ _ _ (stretch_off h)).symm

lemma base : (left X Y).base ≤ (right X Y).base := by
  intro i
  simp only [left,right,ghost,patch,base_keep,base_reset,stretch,
    Pi.add_apply, Pi.sub_apply, add_sub_cancel_left]
  exact add_le_add (h.base i) le_rfl

lemma move : ∃ j, Switch (left X Y) ((right X Y).keep {X.star.root,j}) := by
  obtain ⟨j,l⟩ := keep_pair h.star
  exact ⟨j,l,base h,h.coeff.imp fun _ _ _ q => ⟨q.same,q.move⟩⟩

end

variable {I : Type} {u : I → ℝ} {C : Context}
variable {X Y : I → Ribbon} (hx : Ctrl C u X) (hy : Ctrl C u Y)
variable (h : ∀ i, Switch (X i) (Y i))

include hx hy h

lemma ctrl : Ctrl C u (fun i => right (X i) (Y i)) :=
  hy.reset_of (.const ..)
    (hy.widths.add ((hx.patchWidth fun i => {(Y i).star.root}).sub hx.widths))
    (fun i j n => stretch_off (h i) j (fun e => n ((Y i).mem_leaves.mp e).1))

public theorem tame :
    Wide.MapTame C.tame Place.sizeR u (fun i => res C (X i) (Y i)) := by
  choose j m using fun i => move (h i)
  let L i := left (X i) (Y i)
  let R i := right (X i) (Y i)
  let s i := ({(X i).star.root, j i} : Set ℝ)
  let Z i := (R i).keep (s i)
  have x : Ctrl C u L := hx.ghost ..
  have y : Ctrl C u R := ctrl hx hy h
  have z : Ctrl C u Z := by
    refine y.keep_of _ (fun i p leaf n => ?_)
    apply le_trans _ (P2.Pole.width_le_width (base (h i) p))
    exact (x.valid i).spectator _ (fun k =>
      n ((R i).leaf_keep (s i) |>.mp
        ⟨(m i).star.1 k, ((R i).mem_leaves.mp leaf).2⟩).2)
  have kx : Sparse L := Dial.sparse ..
  have kz : Sparse Z :=
    ((Log.BoundedCard.ofSingle (fun i => (X i).star.root)).union
      (Log.BoundedCard.ofSingle j)).mono (fun i p k =>
      ((R i).leaf_keep (s i) |>.mp ((Z i).mem_leaves.mp k)).2)
  let a i : Restrict (Z i) (R i) := .keep ..
  let mx i := (m i).link (x.valid i) (z.valid i)
  let ax i := (a i).link (z.valid i) (y.valid i)
  have g : Wide.MapTame C.tame Place.sizeR u (fun i => res C (L i) (R i)) :=
    ((kx.switch_tame kz x z m).comp (restrict_tame z y a)
      x.frame_tame y.frame_tame (x.switchFee_tame z.toGeo (fun i => (m i).star)) (.one ..)
      (fun i => (m i).fits (x.valid i) (z.valid i))
      (fun i => (a i).fits (z.valid i) (y.valid i))).congr fun i =>
        (mx i).comp (ax i)
  refine Wide.MapTame.of_one hx.frame_tame hy.frame_tame
    (hx.switchFee_tame hy.toGeo (fun i => (h i).star))
    (fun i => (h i).fits (hx.valid i) (hy.valid i)) (v := fun _ => v) (.const ..) ?_
  refine (g.localMap (v := fun _ => v) (.const ..)).same (fun i => ?_)
  exact ((hx.valid i).ghost_eq ..).square
    ((link (h i)).spare_eq (y.valid i) (hy.valid i))
    (congrArg (fun f => f.localMap v)
      (((mx i).trans (ax i)).comm
        ((link (h i)).link (y.valid i) (hy.valid i))
        ((hx.valid i).ghost_link ..)
        ((h i).link (hx.valid i) (hy.valid i))))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Pod
