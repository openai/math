module

public import OAI.Logic.Langlands.Stage
import OAI.NumberTheory.Langlands.AcBasic
import Mathlib.Order.Filter.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Realizing stages

Following the stage/refinement method, we use paths of refinements to construct
a model directly. Here is a Boolean-valued implementation (explained without
the formalism of Boolean-valued models).

* Nodes are finite paths, starting at any stage, ordered by extension.
* "Eventually" means on a dense open set (containing an open dense set of
  the path poset). Elements are sections over the nodes, required eventually
  to restrict coherently. Equality is eventual equality modulo null arrows;
  predicate membership is eventual membership.
* Witnesses to local lifting glue to an element. Concretely choose a section
  recursively: inherit the previous witness if still valid, else try again.
  In a cone where the input section is coherent, validity and coherence
  propagate. If the premise holds, we can always refine to get validity.

This descends lifting rules and keeps all stage tests, with no countability
restriction. In comparison to trying to find many single generic paths
meeting all dense sets, it lets us stay within the small universe.
-/

noncomputable section

namespace OAI.Logic.Langlands.Stage

open NumberTheory.Langlands

open scoped Ac
open Filter

universe u

variable {C : Ac.{u}} (S : Stage C)

inductive Path : S.I → Type u
  | root (i) : Path i
  | child {i j} (p : Path i) {e} (he : S.refines j i e) : Path j

abbrev Node := Σ i, S.Path i

variable {S}

abbrev root (S : Stage C) (i : S.I) : S.Node := ⟨_, .root i⟩

abbrev child (n : S.Node) {j e} (he : S.refines j n.1 e) : S.Node := ⟨_, n.2.child he⟩

inductive Below (n : S.Node) : S.Node → Prop
  | refl : Below n n
  | step {m} (h : Below n m) {j e} (he : S.refines j m.1 e) : Below n (child m he)

theorem Below.trans {n m k : S.Node} (h : Below n m) (h' : Below m k) : Below n k := by
  induction h' with
  | refl => exact h
  | step _ he ih => exact ih.step he

variable (S)

/-- Dense open filter. -/
def dense : Filter S.Node where
  sets := {A | ∀ n, ∃ m, Below n m ∧ ∀ k, Below m k → k ∈ A}
  univ_sets := fun n => ⟨n,.refl,fun _ _ => trivial⟩
  sets_of_superset h h' := by
    intro n
    obtain ⟨m,h₁,h₂⟩ := h n
    exact ⟨m,h₁,fun k hk => h' (h₂ k hk)⟩
  inter_sets h h' := by
    intro n
    obtain ⟨m,h₁,h₂⟩ := h n
    obtain ⟨l,g₁,g₂⟩ := h' m
    exact ⟨l,h₁.trans g₁,fun k hk => ⟨h₂ k (g₁.trans hk),g₂ k hk⟩⟩

abbrev Sect (X : C) := ∀ n : S.Node, Mor (S.obj n.1) X

variable {S} {X Y Z : C}

/-- Outgoing edges are coherent. -/
def Good (a : S.Sect X) (n : S.Node) : Prop :=
  ∀ {j e} (he : S.refines j n.1 e), a (child n he) = e ≫ₐ a n

/-- Admissible sections. -/
def sections (S : Stage C) (X : C) : AddSubgroup (S.Sect X) where
  carrier := {a | ∀ᶠ n in S.dense, Good a n}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    exact Eventually.of_forall fun _ _ _ _ => (Mor.seq_zero ..).symm
  add_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro a b ha hb
    exact (Eventually.and ha hb).mono (fun n h _ _ he => by
      rw [Pi.add_apply, Pi.add_apply, h.1 he, h.2 he, Mor.seq_add])
  neg_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro a ha
    exact Eventually.mono ha (fun n h _ _ he => by
      rw [Pi.neg_apply, Pi.neg_apply, h he, Mor.seq_neg])

section Gluing

open Classical

variable (R : (n : S.Node) → Mor (S.obj n.1) X → Prop)

/-- Inherit a witness if valid; otherwise try choosing a new one. -/
def retry (n : S.Node) (a : Mor (S.obj n.1) X) : Mor (S.obj n.1) X :=
  if R n a then a else if h : ∃ b, R n b then h.choose else a

theorem retry_spec (n) (h : ∃ b, R n b) (a) : R n (retry R n a) := by
  rw [retry, dite_eq_left h]
  split
  · assumption
  · exact h.choose_spec

def pickPath : {i : S.I} → S.Path i → Mor (S.obj i) X
  | _, .root _ => 0
  | _, @Path.child _ _ i _ p e he =>
      retry R (child ⟨i,p⟩ he) (e ≫ₐ pickPath p)

def pick : S.Sect X := fun n => pickPath R n.2

theorem pick_child (n) {j e} (he : S.refines j n.1 e) :
    pick R (child n he) = retry R (child n he) (e ≫ₐ pick R n) := by
  simp [pick, child, pickPath]

theorem glue
    (hp : ∀ᶠ n in S.dense, ∀ a, R n a →
      ∀ {j e} (he : S.refines j n.1 e), R (child n he) (e ≫ₐ a))
    (hl : ∀ᶠ n in S.dense, ∃ j e, ∃ he : S.refines j n.1 e, ∃ a, R (child n he) a) :
    ∃ a : S.sections X, ∀ᶠ n in S.dense, R n (a.val n) := by
  have hv : ∀ᶠ n in S.dense, R n (pick R n) := by
    intro n
    obtain ⟨m,hm,h⟩ := (hp.and hl) n
    obtain ⟨j,e,he,b,hb⟩ := (h m .refl).2
    refine ⟨_, hm.step he, fun k hk => ?_⟩
    change R k (pick R k)
    induction hk with
    | refl =>
      rw [pick_child]
      exact retry_spec _ _ ⟨b,hb⟩ _
    | step h' he' ih =>
      have hr := (h _ ((Below.refl.step he).trans h')).1 _ ih he'
      rw [pick_child]
      exact retry_spec _ _ ⟨_,hr⟩ _
  have hg : ∀ᶠ n in S.dense, Good (pick R) n :=
    (hp.and hv).mono (fun n h _ _ he => by
      rw [pick_child, retry, ite_eq_left (h.1 _ h.2 he)])
  exact ⟨⟨_,hg⟩,hv⟩

end Gluing

theorem sections_good (a : S.sections X) : ∀ᶠ n in S.dense, Good a.val n := a.property

/-- Postcomposition on admissible sections. -/
def post (S : Stage C) (f : Mor X Y) : S.sections X →+ S.sections Y where
  toFun a :=
    ⟨fun n => a.val n ≫ₐ f, by
      change ∀ᶠ n in S.dense, Good _ n
      exact (sections_good a).mono (fun n h _ _ he => by
        simp only [h he, Mor.seq_assoc])⟩
  map_zero' := Subtype.ext (funext fun _ => Mor.zero_seq ..)
  map_add' _ _ := Subtype.ext (funext fun _ => Mor.add_seq ..)

/-- Subgroup for a predicate. -/
def Pred.sects (p : S.Pred X) : AddSubgroup (S.sections X) where
  carrier := {a | ∀ᶠ n in S.dense, a.val n ∈ p.sub n.1}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    exact Eventually.of_forall fun _ => (p.sub _).zero_mem
  add_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro a b ha hb
    exact (ha.and hb).mono fun _ h => (p.sub _).add_mem h.1 h.2
  neg_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro a ha
    exact ha.mono fun _ h => (p.sub _).neg_mem h

def null (S : Stage C) (X : C) : AddSubgroup (S.sections X) :=
  Pred.sects ⟨fun i => S.nul i _, fun _ => le_rfl, fun h => S.nul_refines h⟩

open QuotientAddGroup

abbrev Point (S : Stage C) (X : C) := S.sections X ⧸ S.null X
abbrev germ : S.sections X →+ S.Point X := mk' _

def act (S : Stage C) (f : Mor X Y) : S.Point X →+ S.Point Y :=
  QuotientAddGroup.map _ _ (S.post f) (by
    intro a ha
    change ∀ᶠ n in S.dense, a.val n ∈ _ at ha
    change ∀ᶠ n in S.dense, a.val n ≫ₐ f ∈ _
    exact ha.mono fun _ => S.nul_seq f)

theorem act_germ (f : Mor X Y) (a : S.sections X) :
    S.act f (germ a) = germ (S.post f a) :=
  map_mk' ..

def modelA (S : Stage C) : ModelA C where
  El := S.Point
  act := S.act
  act_aid := by
    intro X x
    obtain ⟨a, rfl⟩ := mk'_surjective _ x
    rw [act_germ]
    exact congrArg germ (Subtype.ext (funext fun _ => Mor.seq_aid _))
  act_seq := by
    intro _ _ _ f g x
    obtain ⟨a, rfl⟩ := mk'_surjective _ x
    rw [act_germ, act_germ, act_germ]
    exact congrArg germ (Subtype.ext (funext fun _ => (Mor.seq_assoc ..).symm))
  act_add := by
    intro _ _ f g x
    obtain ⟨a, rfl⟩ := mk'_surjective _ x
    rw [act_germ, act_germ, act_germ, ← map_add]
    exact congrArg germ (Subtype.ext (funext fun _ => Mor.seq_add ..))

def Pred.points (p : S.Pred X) : AddSubgroup (S.Point X) :=
  p.sects.map germ

theorem germ_mem (a : S.sections X) (p : S.Pred X) :
    germ a ∈ p.points ↔ ∀ᶠ n in S.dense, a.val n ∈ p.sub n.1 := by
  refine ⟨?_, fun h => ⟨a,h,rfl⟩⟩
  rintro ⟨b,hb,e⟩
  have hab : ∀ᶠ n in S.dense, a.val n - b.val n ∈ S.nul n.1 X :=
    eq_iff_sub_mem.mp e.symm
  change ∀ᶠ n in S.dense, b.val n ∈ p.sub n.1 at hb
  exact (hab.and hb).mono fun n h => by
    simpa using (p.sub n.1).add_mem (p.nul_le _ h.1) h.2

section Detection

variable (A : ∀ i, Mor (S.obj i) X)

def seedPath : {i : S.I} → S.Path i → Mor (S.obj i) X
  | _, .root i => A i
  | _, @Path.child _ _ _ _ p e _ => e ≫ₐ seedPath p

def seed : S.sections X :=
  ⟨fun n => seedPath A n.2, by
    change ∀ᶠ n in S.dense, Good _ n
    exact Eventually.of_forall fun _ _ _ _ => by simp [child, seedPath]⟩

theorem seed_root (i) : (seed A).val (root S i) = A i := by
  simp [seed, root, seedPath]

theorem seed_child (n) {j e} (he : S.refines j n.1 e) :
    (seed A).val (child n he) = e ≫ₐ (seed A).val n := by
  simp [seed, child, seedPath]

theorem seed_mem (p : S.Pred X) (h : ∀ i, A i ∈ p.sub i) :
    germ (seed A) ∈ p.points := by
  rw [germ_mem]
  apply Eventually.of_forall
  rintro ⟨i,path⟩
  induction path with
  | root i =>
    change (seed A).val (root S i) ∈ p.sub i
    rw [seed_root]; exact h i
  | @child i j path e he ih =>
    change (seed A).val (child ⟨i,path⟩ he) ∈ p.sub j
    rw [seed_child]
    exact (p.refines he _).mpr ih

theorem seed_act_mem (f : Mor X Y) (q : S.Pred Y) (i)
    (h : S.act f (germ (seed A)) ∈ q.points) :
    A i ≫ₐ f ∈ q.sub i := by
  have det {n} (hn : Below (root S i) n)
      (hm : (seed A).val n ≫ₐ f ∈ q.sub n.1) : A i ≫ₐ f ∈ q.sub i := by
    induction hn with
    | refl => rw [seed_root] at hm; exact hm
    | step _ he ih =>
      rw [seed_child, Mor.seq_assoc] at hm
      exact ih ((q.refines he _).mp hm)
  rw [act_germ, germ_mem] at h
  obtain ⟨n,hn,hn'⟩ := h (root S i)
  exact det hn (hn' n .refl)

end Detection

theorem detects (f : Mor X Y) (p : S.Pred X) (q : S.Pred Y) :
    (∀ x, x ∈ p.points → S.act f x ∈ q.points) ↔
    ∀ i a, a ∈ p.sub i → a ≫ₐ f ∈ q.sub i := by
  constructor
  · intro h i a ha
    classical
    let A (j) : Mor (S.obj j) X := if e : i = j then e ▸ a else 0
    have hA (j) : A j ∈ p.sub j := by
      by_cases e : i = j
      · subst j; simpa [A] using ha
      · simp [A,e]
    simpa [A] using seed_act_mem A f q i (h _ (seed_mem A p hA))
  · intro h x
    obtain ⟨a,rfl⟩ := mk'_surjective _ x
    rw [act_germ, germ_mem, germ_mem]
    exact fun h' => h'.mono fun _ => h _ _

theorem lifts (f : Mor X Y) (p : S.Pred X) (q : S.Pred Y)
    (h : ∀ i a, a ∈ q.sub i →
      ∃ j e b, S.refines j i e ∧ b ∈ p.sub j ∧ b ≫ₐ f - e ≫ₐ a ∈ S.nul j Y)
    (y) (hy : y ∈ q.points) :
    ∃ x, x ∈ p.points ∧ S.act f x = y := by
  obtain ⟨a,rfl⟩ := mk'_surjective _ y
  rw [germ_mem] at hy
  let R (n : S.Node) (b) :=
    b ∈ p.sub n.1 ∧ b ≫ₐ f - a.val n ∈ S.nul n.1 Y
  obtain ⟨b,hb⟩ := glue R
    ((sections_good a).mono fun n hn c hc _ _ he => by
      refine ⟨(p.refines he _).mpr hc.1, ?_⟩
      rw [hn he, Mor.seq_assoc, ← Mor.seq_sub]
      exact (S.nul_refines he _).mpr hc.2)
    (((sections_good a).and hy).mono fun n hn => by
      obtain ⟨j,e,c,he,hc,heq⟩ := h _ _ hn.2
      exact ⟨j,e,he,c,hc,by rw [hn.1 he]; exact heq⟩)
  refine ⟨germ b, (germ_mem ..).mpr (hb.mono fun _ hn => hn.1), ?_⟩
  rw [act_germ]
  have : ∀ᶠ n in S.dense, b.val n ≫ₐ f - a.val n ∈ S.nul n.1 Y :=
    hb.mono fun _ hn => hn.2
  exact eq_iff_sub_mem.mpr this

def model (S : Stage C) : Model.{u,u} S where
  toModelA := S.modelA
  pred := Pred.points
  map_iff := detects
  lifts := lifts
  mem_top := by
    intro X p h (x : S.Point X)
    obtain ⟨a,rfl⟩ := mk'_surjective _ x
    exact (germ_mem ..).mpr (Eventually.of_forall fun _ => h _ _)
  mem_bot := by
    intro X p h (x : S.Point X)
    refine ⟨?_, fun hx => hx.symm ▸ p.points.zero_mem⟩
    obtain ⟨a,rfl⟩ := mk'_surjective _ x
    intro hx
    have : ∀ᶠ n in S.dense, a.val n ∈ S.nul n.1 X :=
      ((germ_mem a p).mp hx).mono fun _ he => h _ he
    exact (QuotientAddGroup.eq_zero_iff _).mpr this
  mem_inf := by
    intro X p q r h (x : S.Point X)
    change x ∈ r.points ↔ x ∈ p.points ∧ x ∈ q.points
    obtain ⟨a,rfl⟩ := mk'_surjective _ x
    rw [germ_mem, germ_mem, germ_mem, ← eventually_and]
    simp only [h]
  mem_pre := by
    intro X Y f p q h (x : S.Point X)
    change x ∈ p.points ↔ S.act f x ∈ q.points
    obtain ⟨a,rfl⟩ := mk'_surjective _ x
    rw [act_germ, germ_mem, germ_mem]
    simp only [h]
    rfl

/-- Simultaneous representation for all stable predicates. -/
public instance realization : Realization.{u} where
  exists_model S := ⟨S.model⟩

end OAI.Logic.Langlands.Stage
