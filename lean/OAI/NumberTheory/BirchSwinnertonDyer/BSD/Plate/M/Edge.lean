module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Pull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.EdgeAccess

/-!
# Extension edges

For a pure ghost `f` of bidegree `(a,b)`, its secondary realization
`f.edge b` is an extension with quotient Betti of target, kernel Betti of
source twisted by `b`. It is supported between target degree `i` and source
degree `i+a-1`. On a ghost diagram arrow (degree zero), it's exactly the
SES of the cone, taking total Betti. The operation interacts with composition
by pushout (if ghost second arrow) up to a sign, or pullback (if ghost first
arrow). The twist is accounted for, i.e. a degree-`(a,b)` arrow pulls Betti
back to Betti twisted by `b`.

See Rail file for edges of classes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M

open Cord Inside

variable {X Y Z : Obj} {f : M X Y} {g : M Y Z} {a b c d : ℤ}

@[no_expose]
def Inside.edges : EdgeLaws model := exists_edgeLaws.some

/-- Betti pull equivariant, with twist. -/
lemma Deg.cord (hf : f.Pure a b) : Y.cordQ.HomQ (X.cordQ.twist b) f.pull :=
  edges.equivariant (d := (a,b)) hf.part_eq


lemma Deg.cord_weight (hf : f.Wt b) : Y.cordQ.HomQ (X.cordQ.twist b) f.pull := by
  induction hf using Deg.induction with
  | zero => rw [pull_zero]; exact hom_zero _ _
  | pure _ _ _ hf h => exact h ▸ hf.cord
  | add _ _ _ _ h k => rw [pull_add]; exact h.add k

/-- Betti pull in specified degrees (post-project, even if not pure). -/
def pullPiece (f : M X Y) (i j : ℤ) :
    Y.BQ.slice i →ₗ[ℚ] X.BQ.slice j :=
  X.BQ.sliceProjLinear ℚ j ∘ₗ f.pull ∘ₗ into _ i

lemma Deg.pullPiece_apply (hf : f.Pure a b) (i j : ℤ) (h : i+a=j) (x) :
    (f.pullPiece i j x : X.BQ) = f.pull x :=
  ((hf.pull_deg (DG.mem_slice.mp x.property)).cast h).eq

lemma Deg.cordPiece (hf : f.Pure a b) (i j : ℤ) :
    (Y.cordNQ i).HomQ ((X.cordNQ j).twist b) (f.pullPiece i j) :=
  ((X.projQ j).twist b).comp (hf.cord.comp (Y.inclQ i))

/-- Arbitrary linear extension of edge assignment at weight b. -/
def edgeL (X Y : Obj) (b : ℤ) :
    M X Y →ₗ[ℚ] Y.cordQ.Ext (X.cordQ.twist b) :=
  (edges.read b).toRatLinearMap

/-- Edge, specified if pure ghost of weight b. -/
def edge (f : M X Y) (b : ℤ) : Y.cordQ.Ext (X.cordQ.twist b) :=
  edgeL X Y b f

@[simp] lemma edgeL_apply (f : M X Y) (b : ℤ) : edgeL X Y b f = f.edge b := rfl

@[simp] lemma edge_zero (b : ℤ) :
    (0 : M X Y).edge b = 0 :=
  map_zero (edgeL X Y b)

@[simp] lemma edge_add (f f' : M X Y) (b : ℤ) :
    (f+f').edge b = f.edge b + f'.edge b :=
  map_add (edgeL X Y b) f f'

@[simp] lemma edge_neg (f : M X Y) (b : ℤ) :
    (-f).edge b = -(f.edge b) :=
  map_neg (edgeL X Y b) f

@[simp] lemma edge_sub (f f' : M X Y) (b : ℤ) :
    (f-f').edge b = f.edge b - f'.edge b :=
  map_sub (edgeL X Y b) f f'

@[simp] lemma edge_smul (r : ℚ) (f : M X Y) (b : ℤ) :
    (r • f).edge b = r • (f.edge b) :=
  map_smul (edgeL X Y b) r f

@[simp] lemma edge_zsmul (r : ℤ) (f : M X Y) (b : ℤ) :
    (r • f).edge b = r • (f.edge b) :=
  map_zsmul (edgeL X Y b) r f

lemma edge_sum {ι : Type*} (s : Finset ι) (f : ι → M X Y) (b : ℤ) :
    (∑ i ∈ s, f i).edge b = ∑ i ∈ s, (f i).edge b :=
  map_sum (edgeL X Y b) f s

namespace Deg

lemma edge_zero_iff (hf : f.Pure a b) (h : f.Ghost) :
    f.edge b = 0 ↔ f = 0 :=
  ⟨edges.detect (d := (a,b)) hf.part_eq h, by rintro rfl; simp⟩

lemma edge_part (hf : f.Pure a b) (h : f.Ghost) (i j : ℤ) (hj : i+a-1=j) :
    ((X.partQ j).twist b).push (f.edge b) = (Y.partQ i).pull (f.edge b) := by
  subst j
  exact edges.part (d := (a,b)) hf.part_eq h i

/-- First arrow ghost: pull back its edge. -/
lemma edge_left (hf : f.Pure a b) (hg : g.Pure c d) (h : f.Ghost)
    (n : ℤ) (hn : b+d=n) :
    (f ≫ᵐ g).edge n = hg.cord.pull (Ext.slide d n hn (f.edge b)) := by
  subst n
  exact edges.left (d := (a,b)) (e := (c,d)) hf.part_eq hg.part_eq h

/-- Second arrow ghost: push out its edge, up to sign. -/
lemma edge_right (hf : f.Pure a b) (hg : g.Pure c d) (h : g.Ghost)
    (n : ℤ) (hn : b+d=n) :
    (f ≫ᵐ g).edge n = tw a ((hf.cord.raise d n hn).push (g.edge d)) := by
  subst n
  exact edges.right (d := (a,b)) (e := (c,d)) hf.part_eq hg.part_eq h

/-- Square-zero rule. -/
lemma ghost_comp (hf : f.Pure a b) (hg : g.Pure c d) (h : f.Ghost) (k : g.Ghost) :
    f ≫ᵐ g = 0 := by
  apply ((hf.comp hg).edge_zero_iff (h.post g)).mp
  rw [hf.edge_left hg h _ rfl, hg.cord.pull_congr (hom_zero ..) (fun _ => k), Hom.pull_zero]

end Deg

/-- On a ghost diagram map the edge is given by cohomology of the cone. -/
lemma edge_cone (u : X ⟶ᵈ Y) (h : u.BQ = 0) :
    (over_twist_zero _).push (u.m.edge 0) = (u.coneSeq h).cls :=
  edges.cone u h

lemma ghost_m {i} (u : X.Hom Y i) :
    u.m.Ghost ↔ u.BQ = 0 := by
  rw [ghost_iff]
  simp [DFunLike.ext_iff]

lemma Deg.edge_after_cone (hg : g.Pure c d) (u : X ⟶ᵈ Y) (h : u.BQ = 0) :
    (u.m ≫ᵐ g).edge d = hg.cord.pull ((u.coneSeq h).twist d).cls := by
  rw [u.pure_m.edge_left hg ((ghost_m u).mpr h) d (zero_add d), (u.coneSeq h).cls_twist d,
    ← edge_cone u h, Ext.slide, LinearEquiv.trans_apply, Over.pushEquiv_apply, Hom.twist_push]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M
