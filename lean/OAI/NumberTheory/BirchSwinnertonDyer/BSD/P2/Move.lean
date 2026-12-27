module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameDefs
public import Mathlib.Data.List.Forall2
public import Mathlib.Data.List.Perm.Subperm


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped List

variable {C : Type*} [Category* C] [Abelian C]
variable {I P T : Type*} {W : Type}
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup W] [PartialOrder W] [Mass P W]

structure Move (e : (I → P) →+o T) (R : ChDiagram T C) (ps : List (Cut T))
    (δ : I → W) : Prop where
  lower' {qs} (hp : ps <+~ qs) {d : T} {b : ℤ} (h : ∀ p : I → P, (∀ i, δ i ≤ mass (p i)) →
    ((KSlot R qs).obj (d - e p)).IsGE b) : ((KSlot R qs).obj d).IsGE b
  upper' {qs} (hp : ps <+~ qs) {d : T} {b : ℤ} (h : ∀ p : I → P, (∀ i, δ i ≤ mass (p i)) →
    ((KSlot R qs).obj (d + e p)).IsLE b) : ((KSlot R qs).obj d).IsLE b

namespace Move

variable {e : (I → P) →+o T} {R : ChDiagram T C} {ps qs : List (Cut T)} {δ ε : I → W}

lemma lower (m : Move e R ps δ) {d : T} {b : ℤ}
    (h : ∀ p : I → P, (∀ i, δ i ≤ mass (p i)) → ((KSlot R ps).obj (d - e p)).IsGE b) :
    ((KSlot R ps).obj d).IsGE b :=
  m.lower' (.refl _) h

lemma upper (m : Move e R ps δ) {d : T} {b : ℤ}
    (h : ∀ p : I → P, (∀ i, δ i ≤ mass (p i)) → ((KSlot R ps).obj (d + e p)).IsLE b) :
    ((KSlot R ps).obj d).IsLE b :=
  m.upper' (.refl _) h

lemma weaken (m : Move e R ps δ) (h : ε ≤ δ) : Move e R ps ε where
  lower' hp _ _ ht := m.lower' hp (fun p hp => ht p (fun i => (h i).trans (hp i)))
  upper' hp _ _ ht := m.upper' hp (fun p hp => ht p (fun i => (h i).trans (hp i)))

lemma subperm (m : Move e R ps δ) (h : ps <+~ qs) : Move e R qs δ where
  lower' hp := m.lower' (h.trans hp)
  upper' hp := m.upper' (h.trans hp)

lemma mem {p} (m : Move e R [p] δ) (h : p ∈ qs) : Move e R qs δ :=
  m.subperm (List.singleton_subperm_iff.mpr h)

lemma zero : Move e R ps 0 where
  lower' _ _ _ ht := by simpa using ht 0 (by simp)
  upper' _ _ _ ht := by simpa using ht 0 (by simp)

lemma of_nonpos (h : δ ≤ 0) : Move e R ps δ := zero.weaken h

variable [IsOrderedAddMonoid W]

lemma add (m : Move e R ps δ) (n : Move e R ps ε) : Move e R ps (δ+ε) where
  lower' h _ _ ht := m.lower' h fun p hp => n.lower' h fun q hq => by
    rw [sub_sub, ← map_add]
    exact ht _ (fun i => by simpa using add_le_add (hp i) (hq i))
  upper' h _ _ ht := m.upper' h fun p hp => n.upper' h fun q hq => by
    rw [add_assoc, ← map_add]
    exact ht _ (fun i => by simpa using add_le_add (hp i) (hq i))

lemma sum {α : Type*} {s : Finset α} {f : α → I → W}
    (h : ∀ a ∈ s, Move e R ps (f a)) :
    Move e R ps (∑ a ∈ s, f a) :=
  Finset.sum_induction f (Move e R ps) (fun _ _ => add) zero h

end Move


/-- Mark/edge authorization for moves. Requires the availability
of arbitrarily large gains on the assigned axis, at the cost (for
edges) of possible loss on the parent axis. -/
structure Allows (e : (I → P) →+o T) (R : ChDiagram T C)
    (M : I → Cut T → Prop) (E : I → I → Cut T → Prop) : Prop where
  mark {i p} (h : M i p) (d : W) :
    ∃ δ, Move e R [p] δ ∧ d ≤ δ i ∧ ∀ j, 0 ≤ δ j
  edge {i j p} (hne : i ≠ j) (h : E i j p) (d : W) :
    ∃ δ, Move e R [p] δ ∧ d ≤ δ i ∧ ∀ k, k ≠ j → 0 ≤ δ k


section Combin

variable {A : Type*}

inductive ArrowOK (M : I → A → Prop) (E : I → I → A → Prop)
    (rank : I → ℕ) (i : I) (a : A) : Prop where
  | mark (h : M i a)
  | edge (j : I) (lt : rank j < rank i) (h : E i j a)

/-- A list with an assignment of axes to its entries. Each entry
is a mark on its axis or an edge directed toward a lower-rank axis. -/
structure Oriented (M : I → A → Prop) (E : I → I → A → Prop)
    (rank : I → ℕ) (ps : List A) (vs : List I) : Prop where
  nodup : vs.Nodup
  rel : List.Forall₂ (ArrowOK M E rank) vs ps

def Rooted (M : I → A → Prop) (E : I → I → A → Prop)
    (ps : List A) (vs : List I) : Prop := ∃ rank, Oriented M E rank ps vs

def Forest (M : I → A → Prop) (E : I → I → A → Prop)
    (ps : List A) : Prop := ∃ vs, Rooted M E ps vs

namespace Oriented

variable {M : I → A → Prop} {E : I → I → A → Prop} {rank : I → ℕ}
variable {ps qs : List A} {vs ws : List I}

lemma length (h : Oriented M E rank ps vs) : vs.length = ps.length :=
  h.rel.length_eq

lemma nil : Oriented M E rank [] [] := ⟨.nil,.nil⟩

lemma cons {i p} (a : ArrowOK M E rank i p) (hi : i ∉ vs)
    (h : Oriented M E rank ps vs) : Oriented M E rank (p::ps) (i::vs) :=
  ⟨.cons hi h.nodup,.cons a h.rel⟩

lemma append (h : Oriented M E rank ps vs) (g : Oriented M E rank qs ws)
    (hd : List.Disjoint vs ws) :
    Oriented M E rank (ps++qs) (vs++ws) :=
  ⟨List.nodup_append.mpr ⟨h.nodup,g.nodup,by rintro _ ha _ hb rfl; exact hd ha hb⟩, List.rel_append h.rel g.rel⟩

lemma of_map {J : Type*} (l : List J) (g : J → I) (p : J → A)
    (hn : (l.map g).Nodup)
    (ha : ∀ j ∈ l, ArrowOK M E rank (g j) (p j)) :
    Oriented M E rank (l.map p) (l.map g) :=
  ⟨hn,by simpa using ha⟩

private lemma obtain_perm {K : I → A → Prop} (h : List.Forall₂ K vs ps)
    (g : ps ~ qs) : ∃ ws, vs ~ ws ∧ List.Forall₂ K ws qs := by
  induction g generalizing vs with
  | nil => exact ⟨_,.refl _,h⟩
  | cons _ _ ih =>
    cases h with
    | cons a h =>
      obtain ⟨_,p,f⟩ := ih h
      exact ⟨_,p.cons _,.cons a f⟩
  | swap =>
    cases h with
    | cons a h =>
      cases h with
      | cons b h => exact ⟨_,.swap _ _ _,.cons b (.cons a h)⟩
  | trans _ _ ih jh =>
    obtain ⟨_,p,f⟩ := ih h
    obtain ⟨_,q,f'⟩ := jh f
    exact ⟨_,p.trans q,f'⟩

private lemma obtain_sublist {K : I → A → Prop} (h : List.Forall₂ K vs ps)
    (g : qs <+ ps) : ∃ ws, ws <+ vs ∧ List.Forall₂ K ws qs := by
  induction g generalizing vs with
  | slnil => exact ⟨_,.refl _,h⟩
  | cons _ _ ih =>
    cases h with
    | cons _ h =>
      obtain ⟨_,p,f⟩ := ih h
      exact ⟨_,p.cons _,f⟩
  | cons_cons _ _ ih =>
    cases h with
    | cons a h =>
      obtain ⟨_,p,f⟩ := ih h
      exact ⟨_,p.cons_cons _,.cons a f⟩

lemma perm (h : Oriented M E rank ps vs) (g : ps ~ qs) :
    ∃ ws, vs ~ ws ∧ Oriented M E rank qs ws := by
  obtain ⟨_,p,f⟩ := obtain_perm h.rel g
  exact ⟨_,p,p.nodup_iff.mp h.nodup,f⟩

lemma subperm (h : Oriented M E rank ps vs) (g : qs <+~ ps) :
    ∃ ws, ws <+~ vs ∧ Oriented M E rank qs ws := by
  obtain ⟨_,p,g⟩ := g
  obtain ⟨_,q,f⟩ := obtain_sublist h.rel g
  obtain ⟨_,q',f'⟩ := obtain_perm f p
  exact ⟨_,⟨_,q',q⟩,q'.nodup_iff.mp (h.nodup.sublist q),f'⟩

lemma arrow (h : Oriented M E rank ps vs) {i} (hi : i ∈ vs) :
    ∃ p ∈ ps, ArrowOK M E rank i p := by
  obtain ⟨⟨k,hk⟩,rfl⟩ := List.mem_iff_get.mp hi
  exact ⟨_,List.get_mem ..,h.rel.get hk (h.length ▸ hk)⟩

lemma rooted (h : Oriented M E rank ps vs) : Rooted M E ps vs := ⟨_,h⟩

lemma forest (h : Oriented M E rank ps vs) : Forest M E ps := ⟨_,h.rooted⟩
end Oriented

variable {M : I → A → Prop} {E : I → I → A → Prop} {ps qs : List A} {vs : List I}

lemma Rooted.nodup (h : Rooted M E ps vs) : vs.Nodup := h.choose_spec.nodup
lemma Rooted.length (h : Rooted M E ps vs) : vs.length = ps.length :=
  h.choose_spec.length
lemma Rooted.forest (h : Rooted M E ps vs) : Forest M E ps := ⟨_,h⟩

lemma Forest.subperm (h : Forest M E ps) (g : qs <+~ ps) :
    Forest M E qs := by
  obtain ⟨_,_,h⟩ := h
  obtain ⟨_,_,h'⟩ := h.subperm g
  exact h'.forest

end Combin


variable {e : (I → P) →+o T} {R : ChDiagram T C} {ps : List (Cut T)}
variable {M : I → Cut T → Prop} {E : I → I → Cut T → Prop}
variable {vs : List I} [IsOrderedAddMonoid W]

/-- Transfer from the leaves inward. Once all higher-rank vertices have
gained enough, spend a new move to get enough gain at the minimum-rank
remaining vertex, including paying back any losses from previous moves.
Can ensure nonnegative gain off the potential recipients. -/
lemma Allows.gain (h : Allows e R M E) {rank : I → ℕ} (s : Finset I)
    (hs : ∀ i ∈ s, ∃ p ∈ ps, ArrowOK M E rank i p)
    (b : I → W) (U : Set I)
    (hu : ∀ i ∈ s, ∀ j ∈ U, ∀ p ∈ ps, rank j < rank i → ¬ E i j p) :
    ∃ δ, Move e R ps δ ∧ (∀ i ∈ s, b i ≤ δ i) ∧ ∀ j ∈ U, 0 ≤ δ j := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | sn
    · exact ⟨0,.zero,by simp,by simp⟩
    obtain ⟨i,hi,hmin⟩ := s.exists_min_image rank sn
    obtain ⟨δ,m,bδ,gδ⟩ := ih _ (Finset.erase_ssubset hi)
      (fun _ hv => hs _ (s.erase_subset i hv))
      (fun _ hv => hu _ (s.erase_subset i hv))
    obtain ⟨p,hp,a⟩ := hs i hi
    obtain ⟨ε,n,bε,gε,gε'⟩ :
        ∃ ε, Move e R [p] ε ∧ b i - δ i ≤ ε i ∧
          (∀ v ∈ U, 0 ≤ ε v) ∧ (∀ v ∈ s, 0 ≤ ε v) := by
      cases a with
      | mark t =>
        obtain ⟨ε,n,bε,gε⟩ := h.mark t (b i - δ i)
        exact ⟨ε,n,bε,fun _ _ => gε _,fun _ _ => gε _⟩
      | edge j lt t =>
        obtain ⟨ε,n,bε,gε⟩ := h.edge (ne_of_apply_ne rank lt.ne') t (b i - δ i)
        refine ⟨ε,n,bε,fun v hv => gε _ ?_,fun v hv => gε _ ?_⟩
        · rintro rfl; exact hu i hi _ hv _ hp lt t
        · rintro rfl; exact lt.not_ge (hmin _ hv)
    refine ⟨δ+ε,m.add (n.mem hp),?_,fun v hv => add_nonneg (gδ v hv) (gε v hv)⟩
    intro v hv
    rcases eq_or_ne v i with rfl | hn
    · exact sub_le_iff_le_add'.mp bε
    · exact (bδ _ (Finset.mem_erase.mpr ⟨hn,hv⟩)).trans (le_add_of_nonneg_right (gε' v hv))

lemma Rooted.gain (h : Rooted M E ps vs) (a : Allows e R M E) (b : I → W) :
    ∃ δ, Move e R ps δ ∧ ∀ i ∈ vs, b i ≤ δ i := by
  classical
  obtain ⟨rank,h⟩ := h
  obtain ⟨δ,m,g,_⟩ := a.gain vs.toFinset (fun i hi => h.arrow (by simpa using hi)) b ∅ (by simp)
  exact ⟨δ,m,by simpa using g⟩

/-- Coarse inertia: thresholds relative to any fixed twist,
only using changes along the indicated rectangular twists. -/
structure EventualInertia (e : (I → P) →+o T) (R : ChDiagram T C) : Prop where
  lower (d : T) : ∃ b : I → W, ∀ (p : I → P) (U : Set I),
    (∀ i ∈ U, b i ≤ mass (p i)) → (R.obj (d - e p)).IsGE U.ncard
  upper (d : T) : ∃ b : I → W, ∀ (p : I → P) (U : Set I),
    (∀ i ∈ U, b i ≤ mass (p i)) →
      (R.obj (d + e p)).IsLE (Nat.card I - (U.ncard : ℤ))

open scoped Classical in
def unitVec {A : Type*} [Zero A] (i : I) (x : A) (j : I) : A :=
  if j = i then x else 0

@[simp] lemma unitVec_same {A : Type*} [Zero A] (i : I) (x : A) :
    unitVec i x i = x := _root_.ite_eq_left rfl

@[simp] lemma unitVec_ne {A : Type*} [Zero A] {i j : I} (h : j ≠ i) (x : A) :
    unitVec i x j = 0 := _root_.ite_eq_right h

lemma unitVec_nonneg (i : I) {p : P} (hp : 0 ≤ p) : 0 ≤ unitVec i p := by
  intro j
  change 0 ≤ unitVec i p j
  unfold unitVec
  split <;> simp [hp]

omit [IsOrderedAddMonoid W] in
@[simp] lemma mass_unitVec [IsOrderedAddMonoid W] (i : I) (p : P) (j : I) :
    mass (unitVec i p j) = unitVec i (mass p) j := by
  by_cases h : j = i <;> simp [h]


def poleCut (e : (I → P) →+o T) (i : I) (p : Cut P) : Cut T :=
  ⟨e (unitVec i p.1),map_nonneg _ (unitVec_nonneg i p.2)⟩

variable {S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S]

@[simp] lemma poleCut_rectangle (i : I) (p : Cut P) :
    poleCut (Twist.rectangleHom (S := S)) i p = unaryCut i p := rfl

namespace Twist

def MarkPred (i : I) (x : Cut (Twist I P S)) : Prop := ∃ p, x = unaryCut i p

def EdgePred (E : Cut S → Prop) (i j : I) (x : Cut (Twist I P S)) : Prop :=
  ∃ s, E s ∧ x = seamCut i j s

abbrev EdgeForest (E : Cut S → Prop) (ps : List (Cut (Twist I P S))) : Prop :=
  Forest MarkPred (EdgePred E) ps

abbrev EdgeRooted (E : Cut S → Prop) (ps : List (Cut (Twist I P S))) (vs : List I) : Prop :=
  Rooted MarkPred (EdgePred E) ps vs

end Twist
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
