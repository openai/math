module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch.Control
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Remove
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ctrl.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.DockBranch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch.SpinRemoval
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.MapTame

/-!
# Removal estimates

At an individual band keep only the hook and leaf (and center);
everything else can be made critical and forgotten; all commutations
already available.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch.Pocket

open Ribbon _root_.CategoryTheory CategoryTheory

variable {C : Context}

section
variable {X Y : Ribbon} {b : Branch} {s : Set ℝ}
  (h : b.Run C X Y) (v : Place ℚ) (l : b.leaf ∈ s) (k : b.hook ∈ s)

include h l

lemma patch :
    b.Ride C (X.patch v s) (Y.patch v s) X Y := by
  have m (z : Ribbon) : (z.patch v s).base b.leaf = z.base b.leaf :=
    z.reset_of_eq _ _ (z.patchWidth_mem _ l)
  refine ⟨⟨h.toFits.rebase _ _ ?_ (m X) (m Y), h.src.patch .., h.tgt.patch ..⟩,
    h,m X,m Y⟩
  intro i n
  have t : X.target i = Y.target i := by
    simp only [target,h.toFits.leaves, Finset.mem_insert,n,false_or]
    split
    · next e => rw [h.spoke i (Y.mem_leaves.mp e)]
    exact h.toFits.width_away i n
  simp only [patchWidth,h.base_away i n,h.toFits.width_away i n,t]

include k

lemma keep :
    b.Ride C (X.ghost v s) (Y.ghost v s) (X.patch v.spare s) (Y.patch v.spare s) :=
  let p := patch h v.spare l
  ⟨⟨p.first.toFits.keep _ l (fun _ => k), h.src.ghost .., h.tgt.ghost ..⟩,
    p.first,rfl,rfl⟩

omit h l k in
lemma foot (hx : X.Valid C) (s) :
    res C (X.ghost v s) (X.patch v.spare s) ≫ res C (X.patch v.spare s) X =
      res C (X.ghost v s) X :=
  ((Restrict.keep ..).link (hx.ghost ..) (hx.patch ..)).comp
    ((Reset.patch ..).symm.link (hx.patch ..) hx)

lemma square :
    ((remove C (X.ghost v s) (Y.ghost v s) b).localMap v).Same
      ((remove C X Y b).localMap v) := by
  apply ghost_same h.src h.tgt v s s
  rw [← foot v h.tgt, ← Category.assoc,
    (keep h v l k).restrict (.keep ..) (.keep ..),
    Category.assoc,
    (patch h v.spare l).reset (Reset.patch ..).symm (Reset.patch ..).symm,
    ← Category.assoc,foot v h.src]

end

variable {I : Type} {u : I → ℝ} {b : I → Branch} {X Y : I → Ribbon}

public theorem tame (h : Ctrl u b X) (hx : Ribbon.Ctrl C u X) (hy : Ribbon.Ctrl C u Y)
    (hf : ∀ i, (b i).Fits (X i) (Y i)) :
    Wide.MapTame C.tame Place.sizeR u (fun i => remove C (X i) (Y i) (b i)) := by
  let r i := (hf i).run (hx.valid i) (hy.valid i)
  let s i := ({(b i).leaf,(b i).hook} : Set ℝ)
  let l (i) : (b i).leaf ∈ s i := .inl rfl
  let k (i) : (b i).hook ∈ s i := .inr rfl
  let v : Place ℚ := .two
  have ks (Z : I → Ribbon) : Sparse (fun i => (Z i).ghost v (s i)) :=
    ((Log.BoundedCard.ofSingle (fun i => (b i).leaf)).union
      (Log.BoundedCard.ofSingle (fun i => (b i).hook))).mono fun i _ m =>
        (((Z i).patch v.spare (s i)).leaf_keep (s i) |>.mp
          (((Z i).ghost v (s i)).mem_leaves.mp m)).2
  refine .of_one hx.frame_tame hy.frame_tame (removal_cost hx hy h hf)
    (fun i => (hf i).remove (hx.valid i) (hy.valid i)) (v := fun _ => v) (.const ..) ?_
  exact ((Sparse.removal (hx.ghost ..) (hy.ghost ..)
    (h.of_width (fun i => by simpa using ((X i).patchWidth_mem _ (l i)).symm))
    (fun i => (keep (r i) v (l i) (k i)).first.toFits) (ks X) (ks Y)).localMap
      (.const ..)).same fun i => square (r i) v (l i) (k i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch.Pocket
