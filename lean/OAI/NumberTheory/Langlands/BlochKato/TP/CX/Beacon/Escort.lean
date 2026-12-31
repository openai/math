module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon.Hop
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LoomTree
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LoomLeaf

/-!
# Cables over trees

Clearance when attaching catalyst and noise to a tree.
Guarded slides between such attachments upon the two triangles
of a cable hop.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
open Scale Studio Twist _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream

variable {G : Type} [Group G] [TopologicalSpace G] [GalCompact G] [Stabilizers G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [HasContact G]
variable {I : Batch}

variable {p : Panel G} {x y z : ℕ} {T : Finset ℕ} {K : Set (HD I G)}
variable {R : Type} [Ring R] {F : Fabric R (HD I G)}
variable {c c' : Cable I G} (S : Finset (Place ℚ))

abbrev Timbers (T) (K : Set (HD I G)) := LoomTree (hRoad I G) T K

private theorem mon_leaf (tree : Timbers T K) (u : p.Use F)
    (ne : x ≠ y) (out : y ∉ T) {e : HS I G} (nn : 0 ≤ e) (hs : e.Short) :
    F.Monic K (seam x y e) :=
  tree.monic_leaf u.loom ne out nn hs.turn

namespace Cable.OK

theorem clearB (h : c.OK p) (u : p.Use F) (tree : Timbers T K)
    (ne : x ≠ y) (out : y ∉ T) :
    (c.fuse S x y z).b.Clear F K :=
  ⟨mon_leaf tree u ne out h.b_nonneg h.b_short, rfl⟩

theorem clearG (h : c.OK p) (u : p.Use F) (tree : Timbers T K)
    (ne : x ≠ z) (out : z ∉ T) :
    (c.fuse S x y z).g.Clear F K := by
  refine ⟨?_, rfl⟩
  rw [flagG]
  exact mon_leaf tree u ne out h.buzz.nonneg h.buzz.short

section
omit [Stabilizers G] [SecondCountableTopology G] [HasContact G]

theorem treeB (h : c.OK p) (tree : Timbers T K)
    (mem : x ∈ T) (out : y ∉ T) (z : ℕ) :
    Timbers (insert y T) ((c.fuse S x y z).b.add K) :=
  tree.insert_seam mem out h.b_nonneg h.b_short h.b_short.turn

theorem treeG (h : c.OK p) (tree : Timbers T K)
    (mem : x ∈ T) (out : z ∉ T) (y : ℕ) :
    Timbers (insert z T) ((c.fuse S x y z).g.add K) := by
  rw [Trip.add, flagG]
  exact tree.insert_seam mem out h.buzz.nonneg h.buzz.short h.buzz.short.turn

end

theorem good (h : c.OK p) (u : p.Use F) (tree : Timbers T K)
    (mem : x ∈ T) (out : y ∉ T) (free : z ∉ T) (r : Room x y z) :
    (c.fuse S x y z).Good F K :=
  ⟨h.clearB S u tree r.xy out, h.clearG S u (h.treeB S tree mem out z)
    r.xz (by simp [r.yz.symm, free])⟩

end Cable.OK

variable [PaletteAPI G] {x' : ℕ} {e : Seam G}
local notation "s" => c.fuse S x y z
local notation "t" => c'.fuse S x' y z
local notation "line" => HS.const I e

private theorem guarded (u : p.Use F)
    (ne : x' ≠ x) (left : x ≠ y) (right : x' ≠ y)
    {a b : HS I G}
    (post : Postcard e) (mem : seam x' x line ∈ K)
    (na : 0 ≤ a) (nb : 0 ≤ b) (sa : a.Short) (sb : b.Short)
    (tri : HTriad (turn line) a b) :
    F.Guard (insert (seam x y a) K) (seam x' y b) := by
  have h := post.trial I p.P
  refine (F.covers_subset ?_).guard
    (u.triangle ne.symm left right (turn_nonneg.mpr h.nonneg)
      na nb h.short.turn sa sb tri)
  rw [seam_turn]
  exact Set.insert_subset (Set.mem_insert_of_mem _ mem)
    (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))

theorem Hop.slideB (h : Hop p e c c') (u : p.Use F) (tree : Timbers T K)
    (mem : seam x' x line ∈ K) (ne : x' ≠ x)
    (l : x ≠ y) (r : x' ≠ y) (out : y ∉ T) :
    Trip.Slides F K (s).b (t).b :=
  ⟨h.left.clearB S u tree l out, h.right.clearB S u tree r out,
    guarded u ne l r h.post mem h.left.b_nonneg h.right.b_nonneg
      h.left.b_short h.right.b_short h.pop⟩

theorem Hop.slideG (h : Hop p e c c') (u : p.Use F) (tree : Timbers T K)
    (mem : seam x' x line ∈ K) (ne : x' ≠ x)
    (l : x ≠ z) (r : x' ≠ z) (out : z ∉ T) :
    Trip.Slides F K (s).g (t).g := by
  refine ⟨h.left.clearG S u tree l out, h.right.clearG S u tree r out, ?_⟩
  rw [Trip.add, Cable.flagG, Cable.flagG]
  exact guarded u ne l r h.post mem h.left.buzz.nonneg h.right.buzz.nonneg
    h.left.buzz.short h.right.buzz.short h.dose

theorem Hop.cross (h : Hop p e c c') (u : p.Use F)
    (ne : x' ≠ x) (l : Room x y z) (r : Room x' y z)
    (eq : K = edge x' x e) :
    Fuse.Cross s t F K := by
  subst K
  have he := h.post.trial I p.P
  have tree : Timbers {x', x} (edge x' x e) :=
    LoomTree.edge ne he.nonneg he.short he.short.turn
  have out : y ∉ ({x', x} : Finset ℕ) := by simp [l.xy.symm, r.xy.symm]
  have free : z ∉ ({x', x} : Finset ℕ) := by simp [l.xz.symm, r.xz.symm]
  have mem : seam x' x line ∈ edge x' x e := rfl
  have lg := h.left.treeG S tree (x := x) (by simp) free y
  have rb := h.right.treeB S tree (Finset.mem_insert_self ..) out z
  constructor
  · exact h.slideB S u tree mem ne l.xy r.xy out
  · unfold Fuse.both Trip.add
    rw [Set.insert_comm _ (s).b.flag, Set.insert_comm _ (t).b.flag]
    exact h.slideB S u lg (Set.mem_insert_of_mem _ mem) ne l.xy r.xy
      (Finset.mem_insert.not.mpr (not_or.mpr ⟨l.yz, out⟩))
  · exact (h.left.good S u tree (by simp) out free l).g
  · exact h.slideG S u rb (Set.mem_insert_of_mem _ mem) ne l.xz r.xz
      (Finset.mem_insert.not.mpr (not_or.mpr ⟨l.yz.symm, free⟩))

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
