module

public import OAI.AlgebraicGeometry.Langlands.Betti.Nest.Germ.GermPair
public import Mathlib.Topology.Compactness.Compact

/-! # Fine germs have acyclic nested cochains -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Nest.Germ

open EtaleTheory Filter Topology Function

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {m n : ℕ}
variable (G : Germ X)

/-- Fineness on finite covers. -/
def Fine : Prop :=
  ∀ {I : Type} [Fintype I] (s : I → Set X),
    (∀ i, IsOpen (s i)) → (∀ x, ∃ i, x ∈ s i) →
    ∃ g : I → G.Arrow G id,
      (∀ a, ∑ i, (g i).a a = a) ∧
      (∀ i x, x ∉ s i → ∀ᶠ y in 𝓝 x, ∀ a, (g i).a a ∈ G.ker y)

def act (g : G.Arrow G id) (n) : G.row Set.univ n →+ G.row Set.univ n :=
  g.map (Set.mapsTo_univ ..) n

lemma alt_act (g : G.Arrow G id) (u) :
    (G.co Set.univ).alt n (G.act g n u) = G.act g (n+1) ((G.co Set.univ).alt n u) :=
  CoAb.alt_naturality (G.co _) (G.co _) (G.act g) (g.natural (Set.mapsTo_univ ..)) ..

lemma act_eq (g : G.Arrow G id) (s : Set X)
    (supp : ∀ x, x ∉ s → ∀ᶠ y in 𝓝 x, ∀ a, g.a a ∈ G.ker y) {u v}
    (e : G.restr (Set.subset_univ s) n u = G.restr (Set.subset_univ s) n v) :
    G.act g n u = G.act g n v := by
  obtain ⟨w,ew⟩ := G.surj _ (u-v)
  rw [← sub_eq_zero, ← map_sub, ← ew,restr_π,zero] at e
  rw [← sub_eq_zero, ← map_sub, ← ew, act, Arrow.map_π,zero]
  intro x _
  by_cases h : x ∈ s
  · exact (e x h).mono fun _ _ => g.mem _ _
  · exact (Near.all_entries (supp x h)).mono fun _ _ z => z.2 _

lemma act_sum {I : Type} [Fintype I] (g : I → G.Arrow G id)
    (e : ∀ a, ∑ i, (g i).a a = a) (u) :
    ∑ i, G.act (g i) n u = u := by
  obtain ⟨u,rfl⟩ := G.surj _ u
  simp only [act,Arrow.map_π]
  rw [← map_sum]
  congr 1
  funext t
  simpa only [Finset.sum_apply,id_comp] using e (u t)

lemma fine_exact [CompactSpace X] (h : G.Fine)
    (u) (hu : (G.co Set.univ).alt (n+1) u = 0) :
    ∃ v, (G.co Set.univ).alt n v = u := by
  have localSol (x : X) :
      ∃ v s, IsOpen s ∧ x ∈ s ∧ G.restr (Set.subset_univ s) _
        ((G.co Set.univ).alt n v) = G.restr (Set.subset_univ s) _ u := by
    obtain ⟨v,s,o,hx,_,e⟩ := G.shrink_exact (x := x) univ_mem u hu
    exact ⟨v,s,o,hx,e⟩
  choose v s o hx e using localSol
  obtain ⟨F,c⟩ := isCompact_univ.elim_finite_subcover s o
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hx x⟩)
  have cover x : ∃ i : F, x ∈ s i := by
    obtain ⟨i,hi,xi⟩ := Set.mem_iUnion₂.mp (c (Set.mem_univ x))
    exact ⟨⟨_,hi⟩,xi⟩
  obtain ⟨g,eg,supp⟩ := h (fun i : F => s i) (fun i => o i) cover
  refine ⟨∑ i, G.act (g i) n (v i), ?_⟩
  rw [map_sum]
  refine Eq.trans ?_ (G.act_sum g eg u)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [alt_act]
  exact G.act_eq _ _ (supp i) (e i)

def Separated : Prop := ∀ a, (∀ x, a ∈ G.ker x) → a = 0

lemma fine_qi [CompactSpace X] (h : G.Fine) (k : G.Separated) :
    (Cx.augment (A := G.cx Set.univ) (G.cst Set.univ 1) (G.d_cst _)).QI := by
  apply Cx.qi_augment
  · rw [Cx.augment_zero]
    apply (injective_iff_map_eq_zero _).mpr
    intro a z
    have : G.unit Set.univ a = 0 := by
      rw [unit_apply,← (G.cx _).cls_zero]
      exact (G.cx _).cls_congr z
    exact k a (fun x => (G.unit_zero _ _).mp this x trivial)
  · intro u hu
    obtain ⟨v,e⟩ := G.fine_exact (n := 0) h u hu
    obtain ⟨a,rfl⟩ := G.cst_nil _ v
    rw [alt_cst] at e
    exact ⟨a,e⟩
  · exact fun i => G.fine_exact (n := i+1) h

end OAI.AlgebraicGeometry.Langlands.Betti.Nest.Germ
