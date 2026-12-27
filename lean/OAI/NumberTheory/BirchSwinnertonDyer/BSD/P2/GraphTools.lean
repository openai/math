module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Graph

/-!
# Graph tools for synthetic RR

Null and star predicates, acyclicity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

section

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {s t : Set V}

lemma isAcyclic_induce_mono (h : (G.induce s).IsAcyclic) (ht : t ⊆ s) :
    (G.induce t).IsAcyclic :=
  h.comap ⟨Set.inclusion ht, fun x => x⟩ (Set.inclusion_injective ht)

lemma isAcyclic_of_star {i : V} (h : ∀ x y, G.Adj x y → x = i ∨ y = i) :
    G.IsAcyclic := by
  classical
  have base {v} {w : G.Walk v v} (hw : w.IsCycle) : v = i := by
    by_contra hv
    exact hw.snd_ne_penultimate (((h _ _ (Walk.adj_snd hw.not_nil)).resolve_left hv).trans
      ((h _ _ (Walk.adj_penultimate hw.not_nil)).resolve_right hv).symm)
  intro v w hw
  exact (Walk.adj_snd hw.not_nil).ne
    ((base hw).trans (base (hw.rotate (w.getVert_mem_support 1))).symm)

lemma exists_leaf_of_isAcyclic [Finite V] (h : G.IsAcyclic) {x y : V}
    (he : G.Adj x y) : ∃ i, ∃! j, G.Adj i j := by
  classical
  let C := G.connectedComponentMk x
  have mem {a b} (ha : a ∈ C.supp) (hab : G.Adj a b) : b ∈ C.supp :=
    (ConnectedComponent.eq.mpr hab.symm.reachable).trans ha
  let : Nontrivial C := ⟨⟨⟨x,rfl⟩,⟨y,mem rfl he⟩,fun e => he.ne (congrArg Subtype.val e)⟩⟩
  let : Fintype C := Fintype.ofFinite _
  obtain ⟨i,hi⟩ := (h.isTree_connectedComponent C).exists_vert_degree_one_of_nontrivial
  obtain ⟨j,hj,hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hi
  exact ⟨i,j,hj,fun k hk => congrArg Subtype.val (hu ⟨k,mem i.2 hk⟩ hk)⟩

end

variable {I P S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S] [Nulls S]

namespace SeamTuple

variable {E F : SeamTuple I S} {s t : Set I} {i : I}

lemma NullOn.mono (h : E.NullOn s) (ht : t ⊆ s) : E.NullOn t :=
  fun x hx y hy => h x (ht hx) y (ht hy)

lemma StarOn.mono (h : E.StarOn s i) (ht : t ⊆ s) : E.StarOn t i :=
  NullOn.mono h (Set.sdiff_subset_sdiff_left ht)

lemma Null.nullOn (h : E.Null) (s) : E.NullOn s :=
  (nullOn_univ.mpr h).mono (Set.subset_univ s)

lemma NullOn.starOn (h : E.NullOn s) (i) : E.StarOn s i :=
  h.mono Set.sdiff_subset

lemma starOn_iff : E.StarOn s i ↔
    ∀ x ∈ s, x ≠ i → ∀ y ∈ s, y ≠ i → E x y ∈ nulls S := by
  simp [StarOn, NullOn]

lemma starOn_iff_erase [DecidableEq I] {s : Finset I} :
    E.StarOn s i ↔ E.NullOn ↑(s.erase i) := by
  rw [Finset.coe_erase, StarOn]

lemma NullOn.of_subsingleton (h : s.Subsingleton) : E.NullOn s := by
  intro x hx y hy
  rw [h hx hy]; simp

@[simp] lemma NullOn.empty : E.NullOn ∅ := .of_subsingleton Set.subsingleton_empty

@[simp] lemma NullOn.singleton : E.NullOn {i} := .of_subsingleton Set.subsingleton_singleton

@[simp] lemma StarOn.pair {j} : E.StarOn {i,j} i :=
  (NullOn.singleton (i := j)).mono (by simp)

lemma NullOn.congr (h : E.NullOn s)
    (he : ∀ x ∈ s, ∀ y ∈ s, E x y = F x y) : F.NullOn s :=
  fun x hx y hy => he x hx y hy ▸ h x hx y hy

lemma NullOn.neg (h : E.NullOn s) : (-E).NullOn s :=
  fun x hx y hy => (nulls S).neg_mem (h x hx y hy)

lemma NullOn.add (h : E.NullOn s) (h' : F.NullOn s) : (E+F).NullOn s :=
  fun x hx y hy => (nulls S).add_mem (h x hx y hy) (h' x hx y hy)

lemma NullOn.sub (h : E.NullOn s) (h' : F.NullOn s) : (E-F).NullOn s :=
  fun x hx y hy => (nulls S).sub_mem (h x hx y hy) (h' x hx y hy)

end SeamTuple

namespace Twist

open SimpleGraph

variable [RREnergy S] {D : Twist I P S}

lemma acyclic_of_null {s} (h : D.seam.NullOn s) :
    (D.graph.induce s).IsAcyclic := by
  have e : D.graph.induce s = ⊥ := by
    apply bot_unique
    intro x y hxy
    exact False.elim (hxy (h x x.2 y y.2))
  simp [e]

lemma acyclic_of_star {s i} (h : D.seam.StarOn s i) :
    (D.graph.induce s).IsAcyclic := by
  by_cases hi : i ∈ s
  · apply isAcyclic_of_star (i := ⟨i,hi⟩)
    intro x y hxy
    by_contra! hz
    exact hxy (h x ⟨x.2, fun e => hz.1 (Subtype.ext e)⟩ y ⟨y.2, fun e => hz.2 (Subtype.ext e)⟩)
  · exact acyclic_of_null (SeamTuple.NullOn.mono h <| fun x hx =>
      ⟨hx, by rintro (rfl : x = i); exact hi hx⟩)

lemma exists_leaf {s : Finset I} (ha : (D.graph.induce s).IsAcyclic)
    (hn : ¬ D.seam.NullOn s) :
    ∃ i ∈ s, ∃ j ∈ s, D.graph.Adj i j ∧
      ∀ k ∈ s, k ≠ j → D.seam i k ∈ nulls S := by
  unfold SeamTuple.NullOn at hn
  push Not at hn
  obtain ⟨x,hx,y,hy,hxy⟩ := hn
  obtain ⟨i,j,hij,hu⟩ := exists_leaf_of_isAcyclic ha (x := ⟨x,hx⟩) (y := ⟨y,hy⟩) hxy
  exact ⟨i,i.2,j,j.2,hij,fun k hk ne =>
    not_not.mp fun nh => ne (congrArg Subtype.val (hu ⟨k,hk⟩ nh))⟩

variable [AddCommGroup P] [PartialOrder P] [Mass P ℝ] [Mass S ℝ]
variable {s : Finset I}

namespace Peels

lemma null (h : D.seam.NullOn s) : D.Peels s := .acyclic (acyclic_of_null h)

lemma star {i} (h : D.seam.StarOn s i) : D.Peels s := .acyclic (acyclic_of_star h)

lemma of_acyclic (h : D.graph.IsAcyclic) : D.Peels s := .acyclic (h.induce s)

@[simp] lemma empty : D.Peels ∅ := .null (by simp)
@[simp] lemma singleton (i) : D.Peels {i} := .null (by simp)
@[simp] lemma pair [DecidableEq I] (i j) : D.Peels {i,j} := .star (i := i) (by simp)

/-- Flexible decidable equality version. -/
lemma leaf' [DecidableEq I] {i j} (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j)
    (hz : D.width i = 0) (hl : ∀ k ∈ s, k ≠ j → D.seam i k ∈ nulls S)
    (hp : D.Peels ((s.erase i).erase j)) : D.Peels s := by
  apply leaf hi hj ne hz hl
  convert hp using 1
  ext
  simp

end Peels
end Twist
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
