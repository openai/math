module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWirePose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TameSys
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Patch

/-!
# Working locally on a finite partition

When arity (including spectators) stays bounded, we can choose precise
windows covering families of ribbons. We also reduce to constant layouts.

* `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Locally` predicates of reindexings that hold locally on some finite
  partition of the index set. `Locally.mono`, `.bind` transform/refine.
  For convenience, empty domains are automatically discarded; to use
  `Locally` for gluing you should also give an empty-case proof.
* `Ribbon.Compact` = bounded coeff-inclusive footprint count, `Ribbon.Sparse`
  = bounded active leaf count.
* `Ribbon.Compact.local` reduces to a precise window and pose locally.
  Also two-family and finitely-many variants.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

variable {I : Type}

/-- On a finite partition, stable under nonempty reindexing. -/
def Locally (P : ∀ {J : Type}, (J → I) → Prop) : Prop :=
  ∃ (K : Type) (_ : Finite K) (f : I → K), ∀ {J : Type} [Nonempty J] (r : J → I)
    (a : K), (∀ j, f (r j) = a) → P r

namespace Locally

variable {P Q : ∀ {J : Type}, (J → I) → Prop}

lemma all (h : ∀ {J} [Nonempty J] (r : J → I), P r) : Locally P :=
  ⟨Unit,inferInstance,fun _ => (),fun r _ _ => h r⟩

lemma of_empty [IsEmpty I] : Locally P := all fun r => isEmptyElim (r Classical.ofNonempty)

lemma mono (hp : Locally P) (h : ∀ {J} [Nonempty J] (r : J → I), P r → Q r) :
    Locally Q := by
  obtain ⟨K,_,f,H⟩ := hp
  exact ⟨K,‹_›,f, fun r a he => h r (H r a he)⟩

lemma reindex (hp : Locally P) {J : Type} (r : J → I) :
    Locally (fun s => P (r ∘ s)) := by
  obtain ⟨K,_,f,h⟩ := hp
  exact ⟨K,‹_›,f ∘ r, fun s a he => h (r ∘ s) a he⟩

lemma on_partition {K : Type} [Finite K] (f : I → K)
    (h : ∀ a : K, Locally (fun (r : _ → {i // f i = a}) => P (Subtype.val ∘ r))) :
    Locally P := by
  choose S inst g H using h
  let tag (i : I) : Σ a, S a := ⟨f i,g _ ⟨i,rfl⟩⟩
  have ht {i a} (e : f i = a) : tag i = ⟨a, g _ ⟨i,e⟩⟩ := by cases e; rfl
  refine ⟨_,inferInstance, tag, ?_⟩
  rintro J _ r ⟨a,b⟩ e
  apply H a (fun j => ⟨r j, congrArg Sigma.fst (e j)⟩) b
  intro j; exact eq_of_heq (Sigma.mk.inj ((ht _).symm.trans (e j))).2

lemma bind (hp : Locally P)
    (h : ∀ {J} [Nonempty J] (r : J → I), P r → Locally (fun s => Q (r ∘ s))) :
    Locally Q := by
  obtain ⟨K,_,f,H⟩ := hp
  apply on_partition f
  intro a
  cases isEmpty_or_nonempty {i // f i = a}
  · exact of_empty
  exact h Subtype.val (H _ a Subtype.property)

lemma and (hp : Locally P) (hq : Locally Q) : Locally (fun r => P r ∧ Q r) := by
  obtain ⟨K,_,f,H⟩ := hp
  obtain ⟨L,_,g,G⟩ := hq
  refine ⟨K × L, inferInstance, fun i => (f i,g i), fun r a e => ?_⟩
  exact ⟨H r a.1 (fun i => congrArg Prod.fst (e i)), G r a.2 (fun i => congrArg Prod.snd (e i))⟩

lemma forall_finite {κ : Type} [Finite κ] {p : κ → ∀ {J : Type}, (J → I) → Prop}
    (h : ∀ k, Locally (p k)) :
    Locally (fun r => ∀ k, p k r) := by
  choose K _ f H using h
  refine ⟨∀ k, K k, inferInstance, fun i k => f k i, fun r a e k => ?_⟩
  exact H k r (a k) (fun i => congrFun (e i) k)

lemma cases {K : Type} [Finite K] (f : I → K) :
    Locally (fun r => ∃ a, ∀ j, f (r j) = a) :=
  ⟨K,inferInstance,f,fun _ a h => ⟨a,h⟩⟩

lemma by_cases (p : I → Prop) :
    Locally (fun r => (∀ j, p (r j)) ∨ (∀ j, ¬ p (r j))) := by
  classical
  refine (cases (fun i => decide (p i))).mono ?_
  rintro J _ r ⟨b,h⟩
  cases b
  · exact Or.inr (by simpa using h)
  · exact Or.inl (by simpa using h)

/-- Eliminate locality from a binary gluing rule. -/
lemma elim (hp : Locally P)
    (empty : ∀ {J} [IsEmpty J] (r : J → I), P r)
    (glue : ∀ {J} (r : J → I) (p : J → Prop),
      P (fun j : {j // p j} => r j) → P (fun j : {j // ¬ p j} => r j) → P r) :
    P id := by
  classical
  obtain ⟨K,_,f,H⟩ := hp
  let _ := Fintype.ofFinite K
  suffices ∀ s : Finset K, ∀ {J} (r : J → I), (∀ j, f (r j) ∈ s) → P r from
    this _ id (fun _ => Finset.mem_univ _)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro J r h
    have : IsEmpty J := ⟨fun j => Finset.notMem_empty _ (h j)⟩
    exact empty _
  | @insert k s _ ih =>
    intro J r h
    apply glue r (fun j => f (r j) = k)
    · cases isEmpty_or_nonempty {j // f (r j) = k}
      · exact empty _
      exact H _ k Subtype.property
    exact ih _ (fun j => (Finset.mem_insert.mp (h j)).resolve_left j.property)

/-- Reformulate with no empty fibers. -/
lemma on_fibers (hp : Locally P) :
    ∃ (K : Type) (_ : Finite K) (f : I → K), ∀ a, P (fun i : {i // f i = a} => i.val) := by
  obtain ⟨K,_,f,H⟩ := hp
  refine ⟨Set.range f,inferInstance,Set.rangeFactorization f,?_⟩
  rintro ⟨_,i,rfl⟩
  have : Nonempty {j // Set.rangeFactorization f j = Set.rangeFactorization f i} := ⟨⟨i,rfl⟩⟩
  exact H (J := {j // Set.rangeFactorization f j = Set.rangeFactorization f i}) _ (f i)
    (fun j => congrArg Subtype.val j.property)

end Locally

namespace TameSys
open CategoryTheory

variable {C : Type*} [Category* C] [Preadditive C] {T : TameSys C} [T.Law]
variable {X Y : I → C} {u : I → ℝ}

lemma GoodObj.locally
    (h : Locally (fun r => T.GoodObj (u ∘ r) (X ∘ r))) :
    T.GoodObj u X :=
  h.elim (fun _ => .empty) (fun _ p h g => .glue p h g)

lemma GoodMap.locally {f : ∀ i, X i ⟶ Y i}
    (h : Locally (fun r => T.GoodMap (u ∘ r) (fun i => f (r i)))) :
    T.GoodMap u f :=
  h.elim (fun _ => GoodMap.zero.congr (fun i => isEmptyElim i)) (fun _ p h g => .glue p h g)

/-- Obtain arrows satisfying pointwise requirements by local constructions. -/
lemma exists_locally {P : ∀ i, (X i ⟶ Y i) → Prop}
    (h : Locally (fun r => ∃ g : ∀ j, X (r j) ⟶ Y (r j),
      T.GoodMap (u ∘ r) g ∧ ∀ j, P (r j) (g j))) :
    ∃ g, T.GoodMap u g ∧ ∀ i, P i (g i) := by
  obtain ⟨K,_,f,H⟩ := h.on_fibers
  choose g good p using H
  refine ⟨fun i => g _ ⟨i,rfl⟩, ?_, fun i => p _ ⟨i,rfl⟩⟩
  apply GoodMap.locally
  refine (Locally.cases f).mono ?_
  rintro J _ r ⟨k,e⟩
  apply ((good k).reindex (fun j => ⟨r j,e j⟩)).congr
  intro j
  obtain rfl := e j
  rfl

end TameSys

open Log

namespace Log.BoundedCard

variable {A : Type*} {s : I → Set A}

lemma pull (h : BoundedCard s) {J} (r : J → I) : BoundedCard (s ∘ r) :=
  h.imp fun _ h _ => h _

lemma ofFinite {t : Set A} (h : t.Finite) : BoundedCard (fun _ : I => t) := by
  obtain ⟨m,e⟩ := h.exists_encard_eq_coe
  exact ⟨_, fun _ => e.le⟩

lemma ofSingle (f : I → A) : BoundedCard (fun i => {f i}) :=
  ⟨1,by simp⟩

lemma finset_iff {t : I → Finset A} :
    BoundedCard (fun i => (t i : Set A)) ↔ ∃ n, ∀ i, (t i).card ≤ n := by
  simp [BoundedCard]

lemma iUnion {κ : Type*} [Finite κ] {t : κ → I → Set A} (h : ∀ k, BoundedCard (t k)) :
    BoundedCard (fun i => ⋃ k, t k i) := by
  classical
  let _ := Fintype.ofFinite κ
  suffices ∀ u : Finset κ, BoundedCard (fun i => ⋃ k ∈ u, t k i) by
    simpa using this Finset.univ
  intro u
  induction u using Finset.induction_on with
  | empty => simpa using (ofFinite (I:=I) (A:=A) Set.finite_empty)
  | @insert k _ _ ih => simpa using (h k).union ih

lemma locally (h : BoundedCard s) :
    Locally (fun r => ∃ (n : ℕ) (e : _ → Fin n ↪ A), ∀ j, Set.range (e j) = s (r j)) := by
  obtain ⟨n,f,H⟩ := h.partition
  refine (Locally.cases f).mono ?_
  rintro J _ r ⟨k,hk⟩
  obtain ⟨e,he⟩ := H k
  exact ⟨_, fun j => e ⟨_,hk j⟩, fun j => he _⟩

end Log.BoundedCard

namespace P4

namespace Ribbon

abbrev Compact (C : Context) (X : I → Ribbon) : Prop := BoundedCard (fun i => (X i).axes C)

abbrev Sparse (X : I → Ribbon) : Prop := BoundedCard (fun i => ((X i).leaves : Set ℝ))

variable {C : Context} {X : I → Ribbon} {u : I → ℝ}

lemma Compact.sparse (h : Compact C X) : Sparse X := h.mono (fun i _ e =>
  (X i).face_live _ (((X i).mem_leaves.mp e).1))

lemma Sparse.reindex (h : Sparse X) {J} (r : J → I) : Sparse (X ∘ r) :=
  h.pull r

lemma Compact.reindex (h : Compact C X) {J} (r : J → I) : Compact C (X ∘ r) :=
  h.pull r

lemma sparse_iff : Sparse X ↔ ∃ n, ∀ i, (X i).leaves.card ≤ n :=
  BoundedCard.finset_iff

lemma Sparse.face (h : Sparse X) : BoundedCard (fun i => ((X i).star.face : Set ℝ)) :=
  ((BoundedCard.ofSingle (fun i => (X i).star.root)).union h).mono (fun i => by
    rw [← (X i).insert_leaves,Finset.coe_insert]; simp)

lemma sparse_const (x : Ribbon) : Sparse (fun _ : I => x) :=
  sparse_iff.mpr ⟨_, fun _ => le_refl _⟩

lemma Valid.compact {x : Ribbon} (h : x.Valid C) : Compact C (fun _ : I => x) :=
  BoundedCard.ofFinite h.finite

lemma compact_iff (hv : ∀ i, (X i).Valid C) :
    Compact C X ↔ ∃ n, ∀ i, ((X i).support C.R.ref).card ≤ n := by
  rw [← BoundedCard.finset_iff]
  simp_rw [(hv _).coe_support]

lemma Compact.ctrl (h : Compact C X) (hv : ∀ i, (X i).Valid C) (g : Geo u X) :
    Ctrl C u X := by
  obtain ⟨n,h⟩ := (compact_iff hv).mp h
  exact ⟨g,hv,(Bound.Poly.const u n).of_le' (fun i => by simpa using h i)⟩

end Ribbon

variable {C : Context} {W : WX C}

lemma WX.boundedCard (W : WX C) : BoundedCard W.range :=
  ⟨Fintype.card W.I, fun i => by
    rw [show W.range i = ((Finset.univ.map (W.k i)) : Set ℝ) by simp [WX.range],
      Set.encard_coe_eq_coe_finsetCard]
    simp⟩

lemma WX.Sample.compact {X : W.α → Ribbon} (h : W.Sample X) : Ribbon.Compact C X :=
  W.boundedCard.mono h.axes

/-- Pull window at the same budget. -/
@[instance_reducible]
def WX.subwindow (W : WX C) {J} (r : J → W.α) : WX C :=
  W.pull r (W.b.comp r)

lemma WX.Sample.local_pose {X : W.α → Ribbon} (h : W.Sample X) :
    Locally (fun r => ∃ p : (W.subwindow r).Pose, p.Lays (X ∘ r)) := by
  obtain ⟨f,H⟩ := h.subdivide
  refine (Locally.cases f).mono ?_
  rintro J _ r ⟨p,hp⟩
  exact ⟨p,H r _ (.refl _) p hp⟩

/-- Local families can be constructed in precise windows.
Continuation style to allow a second refinement from within the window. -/
lemma WX.local_block {P : ∀ {J : Type}, (J → I) → Prop} {s : I → Set ℝ}
    (hs : BoundedCard s) (hd : ∀ i, s i ⊆ C.model.axes) (b : Budget I)
    (h : ∀ (V : WX C) (r : V.α → I), let W := V.pull id (b.comp r)
      ∀ [Nonempty W.α], W.range = s ∘ r →
      (∀ i, W.support i = C.model.spread (s (r i))) → Locally (fun t => P (r ∘ t))) :
    Locally P := by
  refine hs.locally.bind ?_
  rintro J _ r ⟨n,k,hk⟩
  let V : WX C := {
    α := J
    I := Fin n
    b := b.comp r
    B := fun j => C.model.block (k j)
    allows := fun j => C.model.allows_block (fun i => hd (r j) (by rw [← hk j]; exact ⟨_,rfl⟩)) }
  exact @h V r ‹Nonempty J› (funext hk) (fun j => congrArg C.model.spread (hk j))

namespace Ribbon

variable {P : ∀ {J : Type}, (J → I) → Prop} {s : I → Set ℝ} {b : Budget I}
  {κ : Type} [Finite κ] {u : I → ℝ}

/-- Locally, pose finitely many ribbons in the precise window on `s`.
After `intro V r W`, the window is W, budget definitionally as requested. -/
lemma local_pose_many (hs : BoundedCard s) (hd : ∀ i, s i ⊆ C.model.axes)
    {X : κ → I → Ribbon} (hc : ∀ k, Ctrl C b.u (X k))
    (hw : ∀ k, b.Light ∨ ∀ i, (X k i).coeff.length = 0)
    (ha : ∀ k i, (X k i).axes C ⊆ s i)
    (h : ∀ (V : WX C) (r : V.α → I), let W := V.pull id (b.comp r)
      ∀ [Nonempty W.α], (∀ i, W.range i = s (r i)) →
      (∀ i, W.support i = C.model.spread (s (r i))) →
      ∀ p : κ → W.Pose, (∀ k, (p k).Lays (X k ∘ r)) → P r) :
    Locally P := by
  refine WX.local_block hs hd b ?_
  intro V r W _ hr he
  have g (k : κ) : W.Sample (X k ∘ r) :=
    ⟨(hc k).comp r, (hw k).imp (fun e => e.reindex (r:=r) (.refl _)) (fun e _ => e _),
      fun i => (ha k _).trans (congrFun hr i).ge⟩
  refine (Locally.forall_finite (fun k => (g k).local_pose)).mono ?_
  intro J _ t e
  choose p hp using e

  exact @h (W.subwindow t) (r ∘ t) ‹Nonempty J› (fun i => congrFun hr (t i))
    (fun i => he _) p hp

lemma Compact.local_many {X : κ → I → Ribbon} (hs : ∀ k, Compact C (X k))
    (hc : ∀ k, Ctrl C u (X k))
    (h : ∀ (V : WX C) (r : V.α → I), let W := V.pull id (.basic (u ∘ r))
      ∀ [Nonempty W.α], (∀ i, W.range i = ⋃ k, (X k (r i)).axes C) →
      (∀ i, W.support i = C.model.spread (⋃ k, (X k (r i)).axes C)) →
      ∀ p : κ → W.Pose, (∀ k, (p k).Lays (X k ∘ r)) → P r) :
    Locally P :=
  local_pose_many (.iUnion hs) (fun i => Set.iUnion_subset (fun k => ((hc k).valid i).subset))
    (b:=.basic u) (fun k => (hc k).mono (Budget.basic u).v_lin)
    (fun _ => Or.inl (Budget.light_basic _)) (fun k _ _ hi => Set.mem_iUnion.mpr ⟨k,hi⟩) h

variable {X Y : I → Ribbon}

lemma local_pose₂ (hs : BoundedCard s) (hd : ∀ i, s i ⊆ C.model.axes)
    (cx : Ctrl C b.u X) (cy : Ctrl C b.u Y)
    (wx : b.Light ∨ ∀ i, (X i).coeff.length = 0) (wy : b.Light ∨ ∀ i, (Y i).coeff.length = 0)
    (ax : ∀ i, (X i).axes C ⊆ s i) (ay : ∀ i, (Y i).axes C ⊆ s i)
    (h : ∀ (V : WX C) (r : V.α → I), let W := V.pull id (b.comp r)
      ∀ [Nonempty W.α], (∀ i, W.range i = s (r i)) →
      (∀ i, W.support i = C.model.spread (s (r i))) →
      ∀ p q : W.Pose, p.Lays (X ∘ r) → q.Lays (Y ∘ r) → P r) :
    Locally P := by
  let Z : Bool → I → Ribbon := fun i => cond i Y X
  refine local_pose_many (b:=b) (X:=Z) hs hd (by rintro (_|_) <;> [exact cx;exact cy])
    (by rintro (_|_) <;> [exact wx;exact wy]) (by rintro (_|_) <;> [exact ax;exact ay]) ?_
  intro V r W _ hr he p hp
  exact h V r hr he (p false) (p true) (hp false) (hp true)

lemma Compact.local₂ (hx : Compact C X) (hy : Compact C Y)
    (cx : Ctrl C u X) (cy : Ctrl C u Y)
    (h : ∀ (V : WX C) (r : V.α → I), let W := V.pull id (.basic (u ∘ r))
      ∀ [Nonempty W.α], (∀ i, W.range i = (X (r i)).axes C ∪ (Y (r i)).axes C) →
      (∀ i, W.support i = C.model.spread ((X (r i)).axes C ∪ (Y (r i)).axes C)) →
      ∀ p q : W.Pose, p.Lays (X ∘ r) → q.Lays (Y ∘ r) → P r) :
    Locally P :=
  local_pose₂ (b:=.basic u) (hx.union hy)
    (fun i => Set.union_subset (cx.valid i).subset (cy.valid i).subset)
    (cx.mono (Budget.basic u).v_lin) (cy.mono (Budget.basic u).v_lin)
    (.inl (Budget.light_basic _)) (.inl (Budget.light_basic _))
    (fun _ => Set.subset_union_left) (fun _ => Set.subset_union_right) h

lemma Compact.local (hx : Compact C X) (cx : Ctrl C u X)
    (h : ∀ (V : WX C) (r : V.α → I), let W := V.pull id (.basic (u ∘ r))
      ∀ [Nonempty W.α], (∀ i, W.range i = (X (r i)).axes C) →
      (∀ i, W.support i = C.model.spread ((X (r i)).axes C)) →
      ∀ p : W.Pose, p.Lays (X ∘ r) → P r) :
    Locally P := by
  apply hx.local₂ hx cx cx
  intro V r W _ hr he p q hp _
  simp only [Set.union_self] at hr he
  exact h V r hr he p hp

end Ribbon
end P4
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
