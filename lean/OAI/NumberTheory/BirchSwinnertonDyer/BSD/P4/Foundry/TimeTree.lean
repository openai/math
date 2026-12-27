module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelPlan.Rich


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Foundry

open P2 Function

structure Pantry where
  roots : ModelPlan
  style : ℕ → ModelPlan

namespace Rings

abbrev Stamp := ℕ × ℕ × Bool
abbrev Path := {s : List Stamp // s.Pairwise (fun a b => a.1 < b.1)}
abbrev Node (ι : Type) := ι × Path

variable {ι : Type}

def root (i : ι) : Node ι :=
  (i,⟨[], .nil⟩)

def plan (P : Pantry) (s : Node ι) : ModelPlan :=
  (s.2.val.head?.map (fun a => P.style a.2.1)).getD P.roots

def Alive (n : ℕ∞) (s : Node ι) : Prop :=
  ∀ a ∈ s.2.val, n ≤ a.1

lemma alive_root (i : ι) (n : ℕ∞) :
    Alive n (root i) :=
  fun _ h => (List.not_mem_nil h).elim

def prune (n : ℕ∞) (s : Node ι) : Node ι :=
  (s.1,⟨s.2.val.filter (fun a => n ≤ a.1), s.2.2.sublist (List.filter_sublist)⟩)

variable {n m : ℕ∞} {s : Node ι}

lemma Alive.lower (hs : Alive m s) (l : n ≤ m) : Alive n s :=
  fun _ h => l.trans (hs _ h)

lemma Alive.prune_self (hs : Alive n s) : prune n s = s :=
  Prod.ext rfl <| Subtype.ext (List.filter_eq_self.mpr fun _ h => by simpa using hs _ h)

lemma prune_prune (l : n ≤ m) : prune m (prune n s) = prune m s := by
  refine Prod.ext rfl (Subtype.ext ?_)
  simp only [prune,List.filter_filter]
  congr 1
  funext a
  simp
  exact fun ha => l.trans ha

lemma Alive.top_eq (h : Alive ⊤ s) : s = root s.1 :=
  Prod.ext rfl <| Subtype.ext (List.eq_nil_iff_forall_not_mem.mpr fun _ k => by simpa using h _ k)

namespace Alive
variable {n : ℕ} (h : Alive n.succ s) (k : ℕ)

def child (b : Bool) : Node ι :=
  (s.1,⟨(n,k,b) :: s.2.val,
    List.pairwise_cons.mpr ⟨fun _ hz => Nat.cast_le.mp (h _ hz), s.2.2⟩⟩)

lemma child_alive (b : Bool) :
    Alive n (h.child k b) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · exact le_rfl
  exact h.lower (by exact_mod_cast Nat.le_succ n) _ ha

lemma child_retires (b : Bool) :
    ¬ Alive n.succ (h.child k b) :=
  fun f => (Nat.lt_irrefl n) (Nat.cast_le.mp (f _ List.mem_cons_self))

lemma prune_child (b : Bool) :
    prune n.succ (h.child k b) = s := by
  convert h.prune_self using 1
  refine Prod.ext rfl (Subtype.ext ?_)
  simp [child,prune,List.filter_cons]
  exact_mod_cast Nat.lt_succ_self n

lemma twins : h.child k false ≠ h.child k true := by
  simp [child]

end Alive

lemma under_countable (s : Node ι) (n : ℕ∞) :
    Set.Countable {t | prune n t = s} := by
  apply ((Set.countable_singleton s.1).prod (Set.countable_univ (α := Path))).mono
  intro t e
  have eq := congrArg Prod.fst (show prune n t = s from e)
  exact ⟨eq,trivial⟩

end Rings

open Rings

structure Orchard (P : Pantry) where
  index : Type
  size : ℝ ↪ index
  label : Node index → ℝ
  mem (s) : label s ∈ (plan P s).axes
  apart {s t} : s ≠ t → Disjoint ((plan P s).pool (label s)) ((plan P t).pool (label t))

namespace Orchard

variable {P : Pantry} (F : Orchard P) {n m : ℕ∞}

def patch (s : Node F.index) := (plan P s).pool (F.label s)

lemma mem_patch (s) : F.label s ∈ F.patch s := (plan P s).mem_pool _

lemma inj : Injective F.label := by
  intro s t e
  by_contra ne
  exact Set.disjoint_iff_forall_ne.mp (F.apart ne) (F.mem_patch s) (F.mem_patch t) e

def axes (n : ℕ∞) : Set ℝ :=
  F.label '' {s | Alive n s}

def coil (n : ℕ∞) (s : Node F.index) : Set ℝ :=
  ⋃ t ∈ {t | prune n t = s}, F.patch t

open Classical in
def pool (n : ℕ∞) (x : ℝ) : Set ℝ :=
  if h : x ∈ F.axes n then F.coil n h.choose else {x}

variable {s : Node F.index}

lemma pool_key (h : Alive n s) :
    F.pool n (F.label s) = F.coil n s :=
  have k : F.label s ∈ F.axes n := ⟨s,h,rfl⟩
  by rw [pool, _root_.dite_eq_left k, F.inj k.choose_spec.2]

lemma patch_sub (h : Alive n s) :
    F.patch s ⊆ F.pool n (F.label s) := by
  rw [F.pool_key h]
  exact fun _ hp => Set.mem_iUnion₂.mpr ⟨s,h.prune_self,hp⟩

def layer (n : ℕ∞) (N : ModelPlan) : ModelPlan := { N with
  axes := F.axes n
  pool := F.pool n
  mem_pool x := by
    by_cases h : x ∈ F.axes n
    · obtain ⟨s,hs,rfl⟩ := h; exact F.patch_sub hs (F.mem_patch _)
    · simp [pool,h]
  countable_pool x := by
    unfold pool
    split
    · exact (under_countable _ _).biUnion fun t _ => (plan P t).countable_pool _
    · exact Set.countable_singleton _
  continuum := ⟨F.size.trans ⟨fun i =>
    ⟨F.label (root i), _, alive_root i n, rfl⟩,
    fun _ _ e => congrArg Prod.fst (F.inj (congrArg Subtype.val e))⟩⟩
  pairwise := by
    rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩ ne
    change Disjoint (F.pool n _) (F.pool n _)
    rw [F.pool_key hs,F.pool_key ht]
    simp only [coil,Set.disjoint_iUnion_left,Set.disjoint_iUnion_right,_root_.Set.mem_ofPred_eq]
    rintro u rfl v rfl
    exact F.apart (fun e => ne (by rw [e]))
}

variable {N N' : ModelPlan}

lemma retires (l : n ≤ m) (hs : Alive n s) {t} (ht : Alive m t)
    (e : prune m s = t) :
    F.pool n (F.label s) ⊆ F.pool m (F.label t) := by
  rw [F.pool_key hs,F.pool_key ht]
  apply Set.iUnion₂_subset
  intro u hu
  have r : prune m u = t := by rw [← prune_prune l, show prune n u = s from hu, e]
  exact fun _ h => Set.mem_iUnion₂.mpr ⟨u,r,h⟩

lemma fits (l : n ≤ m) :
    (F.layer m N).Fits (F.layer n N') where
  axes := by
    rintro _ ⟨s,h : Alive _ _,rfl⟩
    exact ⟨s,h.lower l,rfl⟩
  pool := by
    rintro _ ⟨s,h : Alive _ _,rfl⟩
    exact F.retires l (h.lower l) h h.prune_self

lemma fits_roots : (F.layer ⊤ N).Fits P.roots where
  axes := by
    rintro _ ⟨s,h : Alive _ _,rfl⟩
    rw [h.top_eq]
    exact F.mem (root s.1)
  pool := by
    rintro _ ⟨s,h : Alive _ _,rfl⟩
    rw [h.top_eq]
    exact F.patch_sub (alive_root _ _)

variable {n : ℕ}

lemma trio {I : Type} {B : AxBlock ℝ I} (h : (F.layer n.succ N).Allows B)
    (x : I) (k : ℕ) :
    ∃ A Y Z, (F.layer n N).Trio B A Y Z ∧
      (P.style k).Allows Y ∧ (P.style k).Allows Z := by
  obtain ⟨s,hs : Alive _ _,e⟩ := h.mem x
  have l : (n : ℕ∞) ≤ n.succ := Nat.cast_le.mpr (Nat.le_succ n)
  let D := F.layer n N
  have g : D.Allows B := (F.fits l).allows h
  let key b := F.label (hs.child k b)
  have a b : key b ∈ D.axes := ⟨_,hs.child_alive k b,rfl⟩
  let Y b : AxBlock ℝ Unit :=
    { k := ⟨fun _ => key b, fun _ _ _ => Subsingleton.elim ..⟩
      s := D.pool (key b)
      mem := fun _ => D.mem_pool _ }
  have allow b : D.Allows (Y b) := ⟨fun _ => a b,fun _ => le_refl _⟩
  have style b : (P.style k).Allows (Y b) :=
    ⟨fun _ => F.mem (hs.child k b), fun _ => F.patch_sub (hs.child_alive k b)⟩
  have sub b : (Y b).s ⊆ B.s := by
    apply (F.retires l (hs.child_alive k b) hs (hs.prune_child k b)).trans
    rw [e]
    exact h.pool x
  have dis b : Disjoint (D.block B.k).s (Y b).s := by
    apply Set.disjoint_left.mpr
    intro z hz hy
    obtain ⟨_,⟨i,rfl⟩,hz⟩ := D.mem_spread.mp hz
    refine Set.disjoint_left.mp (D.pool_disjoint (g.mem i) (a b) ?_) hz hy
    obtain ⟨t,ht,et⟩ := h.mem i
    exact fun eq => hs.child_retires k b ((F.inj (et.trans eq)) ▸ ht)
  exact ⟨_,Y false,Y true, ⟨g,D.allows_block g.mem,allow _,allow _,g.block_sub,
    sub _,sub _,dis _,dis _,D.pool_disjoint (a _) (a _) (F.inj.ne (hs.twins k))⟩,
    style _,style _⟩

end Orchard
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Foundry
