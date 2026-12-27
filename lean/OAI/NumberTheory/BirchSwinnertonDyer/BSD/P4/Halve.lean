module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Shrink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Layout
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWireRefines
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardDefs

/-!
# Colored division geometry at a band
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

/-- X splits into two colors Y and Z at a leaf. Their contact is paid by a guard
(general arithmetic pole) away from the given band place. -/
structure Ribbon.Halves (X Y Z : Ribbon) (i : ℝ) (g : Pole) (v : Place ℚ) : Prop where
  leaf : i ∈ X.leaves
  left : X.Shrink Y
  right : X.Shrink Z
  left_off : ∀ j ∈ X.leaves, j ≠ i → Y.star.spoke j = X.star.spoke j
  right_off : ∀ j ∈ X.leaves, j ≠ i → Z.star.spoke j = X.star.spoke j
  sum : (X.star.spoke i).seam = (Y.star.spoke i).seam + (Z.star.spoke i).seam
  guard : Guards (.ofSeam (Y.star.spoke i).seam) (.ofSeam (Z.star.spoke i).seam) g
  away : apart g (Pole.atBase v)

namespace WX.Pose.Lays

variable {C : Context} {W : WX C} {p : W.Pose} {X Y Z : W.α → Ribbon}
variable (hx : p.Lays X) (hy : p.Lays Y) (hz : p.Lays Z)

lemma shrink_refines (h : ∀ i, (X i).Shrink (Y i)) :
    hx.wireBox.Refines hy.wireBox := by
  refine ⟨rfl,.of_le (hx.w_eq hy fun i => (h i).word)
    (hx.twist_eq hy.toSample fun i => (h i).base).le ?_⟩
  intro t ht
  obtain ⟨a,m,rfl⟩ := hx.mem_ps.mp ht
  exact ⟨_,hy.cut_mem m,hy.cut_le hx m m (fun i => (h i).root.symm)
    (fun i => (h i).spoke _ ((hx.mem_leaves i _).mpr m))⟩

/-- Band box without the indicated leaf. -/
def peel (i : W.I) (v : W.Plc) (k l : W.Depth) : W.Box where
  w := hx.box.w
  ps := hx.wireBox.mark v (l-k) :: (p.nodes.erase i).map hx.cut
  d := (hx.wireBox.boxB v k l).d

variable {i : W.I}

lemma same_peel (m : i ∈ p.leaves) (v : W.Plc) (k l : W.Depth) :
    (hx.wireBox.boxB v k l).Same ((hx.peel i v k l).cut (hx.cut i)) :=
  ⟨⟨rfl,(((List.perm_cons_erase (show i ∈ p.nodes from m)).map hx.cut).cons
     (hx.wireBox.mark v (l-k))).trans (.swap ..)⟩,rfl⟩

lemma peel_eq (h : ∀ j, (X j).Shrink (Y j))
    (off : ∀ j, ∀ y ∈ (X j).leaves, y ≠ W.k j i → (Y j).star.spoke y = (X j).star.spoke y)
    (v : W.Plc) (k l : W.Depth) :
    hx.peel i v k l = hy.peel i v k l := by
  refine Box.ext (hx.w_eq hy fun j => (h j).word) ?_ ?_
  · simp only [peel, WireBox.mark, wireBox_root, List.cons.injEq,
      List.map_inj_left, true_and]
    intro a ha
    have ne : a ≠ i := by
      rintro rfl
      exact p.nodup_nodes.not_mem_erase ha
    have m : a ∈ p.nodes := List.mem_of_mem_erase ha
    exact hx.cut_eq hy m m (fun j => (h j).root)
      (fun j => (off _ _ ((hx.mem_leaves j _).mpr m) (fun e => ne ((W.k j).injective e))).symm)
  · simp only [peel, WireBox.boxB_d, WireBox.pole, wireBox_root,
      wireBox_base, box_d, hx.twist_eq hy.toSample fun j => (h j).base]

lemma halves_cut_add (m : i ∈ p.leaves) (g : W.P) (v : W.Plc)
    (h : ∀ j, (X j).Halves (Y j) (Z j) (W.k j i) (g j) (v j)) :
    hx.cut i = hy.cut i + hz.cut i := by
  have e : hx.seam i = hy.seam i + hz.seam i := by
    apply Ctrl.ext
    funext j
    change hx.seam i j = hy.seam i j + hz.seam i j
    rw [hx.seam_apply m,hy.seam_apply m,hz.seam_apply m,(h j).sum]
  exact Subtype.ext (by rw [coe_cut,e,map_add]; rfl)

end WX.Pose.Lays

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
