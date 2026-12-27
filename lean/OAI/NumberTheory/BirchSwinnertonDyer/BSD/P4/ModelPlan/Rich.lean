module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelPlan.Forest
import Mathlib.Analysis.Real.Cardinality

/-!
# Rich pool systems

We can first designate a rich pool system (each pool countably infinite),
then produce the model on all of it. To run the forest argument, take it
as the top layer of a forest over another rich pool system.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelPlan
open P2 Function

variable {M N P : ModelPlan}

@[expose] public def Rich (M : ModelPlan) : Prop :=
  ∀ x ∈ M.axes, (M.pool x).Infinite

/-- M's pools fit what N requires on these axes. -/
public structure Fits (M N : ModelPlan) : Prop where
  axes : M.axes ⊆ N.axes
  pool : ∀ x ∈ M.axes, N.pool x ⊆ M.pool x

public lemma Fits.refl (M : ModelPlan) : Fits M M :=
  ⟨le_rfl, fun _ _ => le_rfl⟩

public lemma Fits.trans (h : Fits M N) (j : Fits N P) : Fits M P :=
  ⟨h.axes.trans j.axes, fun x hx => (j.pool x (h.axes hx)).trans (h.pool x hx)⟩

public lemma Fits.allows (h : Fits M N) {I : Type} {B : AxBlock ℝ I} (g : M.Allows B) :
    N.Allows B :=
  ⟨fun i => h.axes (g.mem i), fun i => (h.pool _ (g.mem i)).trans (g.pool i)⟩

public lemma Rich.thick (m : M.Rich) (B : AxBlock ℝ Unit) (g : M.Allows B) :
    B.s.Nontrivial :=
  ((m _ (g.mem ())).mono (g.pool ())).nontrivial

public lemma Forest.rich (F : Forest M) (N : ModelPlan) : (F.plan N).Rich := by
  rintro _ ⟨i,rfl⟩
  change (F.pool (F.head i)).Infinite
  rw [F.pool_head]
  have h : Injective (fun n => (F.label (i,n) : ℝ)) :=
    fun _ _ e => congrArg Prod.snd (F.label.injective (Subtype.ext e))
  exact (Set.infinite_range_of_injective h).mono (Set.range_subset_iff.mpr fun n =>
    Set.mem_iUnion.mpr ⟨n,M.mem_pool _⟩)

private def base : ModelPlan where
  axes := Set.univ
  continuum := ⟨⟨fun x => ⟨x, trivial⟩, fun _ _ h => congrArg Subtype.val h⟩⟩
  pool x := {x}
  mem_pool := Set.mem_singleton
  countable_pool := Set.countable_singleton
  pairwise := fun _ _ _ _ h => Set.disjoint_singleton.mpr h
  alphabet := ∅
  cost a := a.poleHeight + 1
  paysCost _ := lt_add_one _
  exact := False

private def forest {I : Type} (s : ℝ ↪ I) (f : I × ℕ ↪ ℝ) : Forest base where
  index := I
  size := s
  label := f.codRestrict _ fun _ => trivial

open Cardinal in
public lemma exists_rich {T : Set ℝ} (hT : T.Countable) :
    ∃ M : ModelPlan, M.Rich ∧ T ⊆ M.axes := by
  classical
  have : Countable T := hT
  have hs : #T < #ℝ := mk_le_aleph0.trans_lt (by simp)
  obtain ⟨g⟩ : Nonempty (ℝ × ℕ ↪ ↥(Tᶜ)) := by
    change #(_) ≤ #(_)
    rw [mk_compl_of_infinite T hs]
    simp
  let f (x : ℝ × ℕ) : ℝ :=
    if x.1 ∈ T ∧ x.2 = 0 then x.1 else g x
  have hf : Injective f := by
    intro x y e
    unfold f at e
    split at e <;> split at e
    · rename_i h k
      exact Prod.ext e (h.2.trans k.2.symm)
    · rename_i h _
      exact ((g y).property (e ▸ h.1)).elim
    · rename_i _ k
      exact ((g x).property (e.symm ▸ k.1)).elim
    · exact g.injective (Subtype.ext e)
  let F := forest (.refl _) ⟨f,hf⟩
  refine ⟨F.plan base,F.rich _,fun x hx => ⟨x,?_⟩⟩
  change f (x,0) = x
  simp [f,hx]

open Cardinal in
private lemma pick (m : M.Rich) (x : M.axes) :
    ∃ f : ℕ × ℕ ↪ M.pool x, f (0,0) = ⟨x,M.mem_pool _⟩ := by
  classical
  obtain ⟨e⟩ : Nonempty (ℕ × ℕ ↪ ℕ) := by
    change #(_) ≤ #(_)
    simp
  let g := e.trans (Set.Infinite.natEmbedding _ (m _ x.property))
  exact ⟨g.trans (Equiv.swap (g (0,0)) ⟨x,M.mem_pool _⟩).toEmbedding,
    Equiv.swap_apply_left ..⟩

/-- Rich pools can always fit a forest over rich pools. -/
public lemma Rich.grow (m : M.Rich) :
    ∃ N : ModelPlan, N.Rich ∧ ∃ F : Forest N, ∀ P, M.Fits (F.plan P) := by
  choose f hf using pick m
  let g (i : (M.axes × ℕ) × ℕ) : ℝ := f i.1.1 (i.1.2,i.2)
  have hg : Injective g := by
    rintro ⟨⟨x,i⟩,j⟩ ⟨⟨y,u⟩,v⟩ e
    change (f x (i,j) : ℝ) = f y (u,v) at e
    obtain rfl : x = y := by
      apply Subtype.ext
      by_contra h
      exact Set.disjoint_iff_forall_ne.mp
        (M.pool_disjoint x.property y.property h)
        (f x (i,j)).property (f y (u,v)).property e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((f x).injective (Subtype.ext e))
    rfl
  obtain ⟨s⟩ := M.continuum
  let G := forest (s.trans ⟨fun x => (x,0),fun _ _ e => congrArg Prod.fst e⟩) ⟨g,hg⟩
  let N := G.plan base
  let F : Forest N := {
    index := M.axes
    size := s
    label := G.head.codRestrict _ fun i => ⟨i,rfl⟩
  }
  have h (x : M.axes) : F.head x = (x : ℝ) := congrArg Subtype.val (hf x)
  refine ⟨N,G.rich _,F,fun P => ⟨fun x hx => ⟨_,h ⟨x,hx⟩⟩,?_⟩⟩
  intro x hx
  let t : M.axes := ⟨x,hx⟩
  change F.pool (t : ℝ) ⊆ M.pool x
  rw [← h t,F.pool_head]
  refine Set.iUnion_subset fun i => ?_
  change G.pool (G.head (t,i)) ⊆ M.pool x
  rw [G.pool_head]
  exact Set.iUnion_subset fun j => Set.singleton_subset_iff.mpr (f t (i,j)).property

public lemma Fits.forest (h : Fits M N) (F : Forest M) :
    ∃ G : Forest N, (F.plan M).Fits (G.plan N) := by
  let e : M.axes ↪ N.axes := ⟨fun x => ⟨x.1,h.axes x.2⟩,fun _ _ e =>
    Subtype.ext (congrArg (fun x : N.axes => x.val) e)⟩
  let G : Forest N := ⟨F.index,F.size,F.label.trans e⟩
  refine ⟨G,le_rfl,?_⟩
  rintro _ ⟨i,rfl⟩
  change G.pool (G.head i) ⊆ F.pool (F.head i)
  rw [G.pool_head,F.pool_head]
  exact Set.iUnion_mono fun n => h.pool _ (F.label (i,n)).property

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelPlan
