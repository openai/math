import OAI.CategoryTheory.DG.MarkedTensor
import OAI.CategoryTheory.DG.Multimap

/-!
Morphism properties stable under tensors and composition extend to finite multimaps. DK invariance
allows changes of presentation.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

section
open _root_.CategoryTheory Category MonoidalCategory

universe v u
variable {C : Type u} [Category.{v} C]

/-- Precomposition by some map satisfying a property. -/
def PrecompFactors (P : ∀ {A B : C}, (A ⟶ B) → Prop) {A A' B : C}
    (f : A ⟶ B) (g : A' ⟶ B) : Prop :=
  ∃ t : A' ⟶ A, P t ∧ g = t ≫ f

variable [MonoidalCategory C]

structure TensorStable (P : ∀ {A B : C}, (A ⟶ B) → Prop) : Prop where
  iso {A B} (f : A ⟶ B) [IsIso f] : P f
  comp {A B D} {f : A ⟶ B} {g : B ⟶ D} : P f → P g → P (f ≫ g)
  tensor {A B X Y} {f : A ⟶ X} {g : B ⟶ Y} : P f → P g → P (f ⊗ₘ g)

namespace TensorStable

variable {P : ∀ {A B : C}, (A ⟶ B) → Prop} (h : TensorStable P)
variable {Y Z : C}
include h

theorem of_precompFactors {U : C} {f : Y ⟶ Z} {g : U ⟶ Z} (e : PrecompFactors P f g) (a : P f) :
    P g := by
  obtain ⟨_, p, rfl⟩ := e
  exact h.comp p a

variable [SymmetricCategory C]
variable {I J K : Type} {X : I → C}
variable {R : SubsetDiagram J C} (r : R.Strong)

omit h in
theorem atScope_iff (_h : TensorStable P) (q : SupportedMap R Y) {s} (e : q.support = s) :
    P (q.atSupport e) ↔ P q.map := by
  subst s; rw [SupportedMap.atSupport_rfl]

omit h in
theorem precompFactors_atScope (_h : TensorStable P) (f : Z ⟶ Y) (q : SupportedMap R Y) {s}
    (e : q.support = s) :
    PrecompFactors P f (q.atSupport e) ↔ PrecompFactors P f q.map := by
  subst s; rw [SupportedMap.atSupport_rfl]

include r in
theorem pairAt {q : SupportedMap R Y} {p : SupportedMap R Z} {s}
    (b : DisjointUnion s q.support p.support)
    (l : P q.map) (t : P p.map) : P (q.pairAt p b).map := by
  let := r b
  exact h.comp (h.iso (R.decompose b)) (h.tensor l t)

include r in
theorem pair {q : SupportedMap R Y} {p : SupportedMap R Z} (d : Disjoint q.support p.support)
    (l : P q.map) (t : P p.map) : P (q.pair p d).map :=
  h.pairAt r _ l t

variable (B : IndexedTensor X)

theorem slot (i : I) : P (B.var i).map :=
  h.iso (B.singletonIso i).hom

include r in
theorem packedOn {T} {p : ∀ i ∈ T, SupportedMap R (X i)} (a : ∀ i t, P (p i t).map)
    {s hs q} (b : B.PackedOn p s hs q) : P q.map := by
  induction b with
  | empty => exact h.comp (h.iso R.unit.hom) (h.iso B.diagram.unit.inv)
  | single i t => exact h.comp (a i t) (h.iso (B.singletonIso i).inv)
  | pair _ b _ _ d u v => exact h.comp (h.pair r d u v) (h.iso (B.assemble b).hom)

variable [Finite I]

include r in
theorem packOn {T} {p : ∀ i ∈ T, SupportedMap R (X i)} (d : SupportedMap.DisjointSupportsOn p)
    (a : ∀ i t, P (p i t).map) (s) (hs : s ⊆ T) :
    P (B.packOn p d s hs).map :=
  h.packedOn r B a (B.packedOn ..)

include r in
theorem pack {p : ∀ i, SupportedMap R (X i)} (d : SupportedMap.DisjointSupports p)
    (a : ∀ i, P (p i).map) (s : Set I) :
    P (B.pack p d s).map :=
  h.packOn r B _ (fun i _ => a i) s _

include r in
theorem precompFactors_plug (q : Multimap X Y)
    {p : ∀ i, SupportedMap R (X i)} (d : SupportedMap.DisjointSupports p)
    (a : ∀ i, P (p i).map) :
    PrecompFactors P q.hom (q.substituteSupported p d).map :=
  ⟨_, h.pack r (IndexedTensor.choose X) d a _, rfl⟩

theorem precompFactors_localize [Finite J] {T : J → C} {f : I → J} (inj : Function.Injective f)
    (q : Multimap (fun i => T (f i)) Y) :
    PrecompFactors P q.hom (q.localize (T := T) f inj).map :=
  h.precompFactors_plug (IndexedTensor.choose T).strong q _ (fun i => h.slot _ (f i))

variable [Finite K] {T : K → C} {L : I → Type} [∀ i, Finite (L i)]

theorem precompFactors_ofSupportedMap (f : Z ⟶ Y)
    (q : SupportedMap (IndexedTensor.choose X).diagram Y)
    (s : q.support = Set.univ) :
    PrecompFactors P f (Multimap.ofSupportedMap q s).hom ↔ PrecompFactors P f q.map :=
  h.precompFactors_atScope f q s

theorem precompFactors_subst (q : Multimap X Y) {g : ∀ i, L i → K} (e : Multimap.Split g)
    {p : ∀ i, Multimap (fun j => T (g i j)) (X i)} (a : ∀ i, P (p i).hom) :
    PrecompFactors P q.hom (q.subst (T := T) g p e).hom := by
  unfold Multimap.subst; rw [h.precompFactors_ofSupportedMap]
  exact h.precompFactors_plug (IndexedTensor.choose T).strong q _
    (fun i => h.of_precompFactors (h.precompFactors_localize _ (p i)) (a i))

theorem extend {S : SubsetDiagram I C} (c : S.Strong) {f : ∀ i, S.obj {i} ⟶ X i}
    (a : ∀ i, P (f i)) (s) : P ((B.extend f).app s) := by

  let q (i) : SupportedMap S (X i) := ⟨{i}, f i⟩
  have d : SupportedMap.DisjointSupports q := by intro i j n; simp [q,n]
  have eq : (B.pack q d s).support = s := by ext; simp [q]
  exact (h.atScope_iff (B.pack q d s) eq).mpr (h.pack c B d a s)

variable {V : I → C}

theorem map (D : IndexedTensor V) {f : ∀ i, X i ⟶ V i} (a : ∀ i, P (f i)) (s) :
    P ((B.map D f).app s) :=
  h.extend D B.strong (fun i => h.comp (h.iso (B.singletonIso i).hom) (a i)) s

theorem tensorMap {f : ∀ i, X i ⟶ V i} (a : ∀ i, P (f i)) : P (Multimap.tensorMap f) :=
  h.map _ _ a _

end TensorStable
end

/-! ## Named arrows -/

namespace MarkedDG
open _root_.CategoryTheory Category

variable {W Y Z : MarkedDG} {a : W ⟶ Y} {b : Y ⟶ Z}

theorem qff_tensorStable : TensorStable (C := MarkedDG) QuasiFullyFaithful :=
  ⟨qff_of_iso, QuasiFullyFaithful.comp, QuasiFullyFaithful.tensor⟩

theorem dk_tensorStable : TensorStable (C := MarkedDG) DKEquivalence :=
  ⟨dk_of_iso, DKEquivalence.comp, DKEquivalence.tensor⟩

theorem QuasiFullyFaithful.qff_post (h : QuasiFullyFaithful b) :
    QuasiFullyFaithful (a ≫ b) ↔ QuasiFullyFaithful a :=
  ⟨h.of_comp, fun f => f.comp h⟩

theorem DKEquivalence.qff_pre (h : DKEquivalence a) :
    QuasiFullyFaithful (a ≫ b) ↔ QuasiFullyFaithful b := by
  refine ⟨fun k => ?_, h.qff.comp⟩
  obtain ⟨s, _, v⟩ := h.lift (𝟙 Y)
  have f : QuasiFullyFaithful s := h.qff.of_comp (v.qff (qff_id _))
  have t := v.post b
  rw [id_comp, assoc] at t
  exact t.symm.qff (f.comp k)

theorem DKEquivalence.dk_post (h : DKEquivalence b) : DKEquivalence (a ≫ b) ↔ DKEquivalence a :=
  ⟨h.of_comp_left, fun f => f.comp h⟩

theorem DKEquivalence.dk_pre (h : DKEquivalence a) : DKEquivalence (a ≫ b) ↔ DKEquivalence b :=
  ⟨h.of_comp_right, h.comp⟩

/-- A predicate invariant under `DKEquivalence` pre- or postcomposition. -/
structure DKInvariant (P : ∀ {A B : MarkedDG}, (A ⟶ B) → Prop) : Prop where
  pre {X Y Z} {f : X ⟶ Y} {g : Y ⟶ Z} : DKEquivalence f → (P (f ≫ g) ↔ P g)
  post {X Y Z} {f : X ⟶ Y} {g : Y ⟶ Z} : DKEquivalence g → (P (f ≫ g) ↔ P f)

theorem qff_invariant : DKInvariant QuasiFullyFaithful :=
  ⟨DKEquivalence.qff_pre, fun h => h.qff.qff_post⟩

theorem dk_invariant : DKInvariant DKEquivalence :=
  ⟨DKEquivalence.dk_pre, DKEquivalence.dk_post⟩

variable {I J K : Type} [Finite I] {X V : I → MarkedDG}
variable {L : I → Type}

theorem DKEquivalence.tensorMap {f : ∀ i, X i ⟶ V i} (h : ∀ i, DKEquivalence (f i)) :
    DKEquivalence (Multimap.tensorMap f) :=
  dk_tensorStable.tensorMap h

namespace DKInvariant

variable {P : ∀ {A B : MarkedDG}, (A ⟶ B) → Prop} (s : DKInvariant P)
include s

theorem precompFactors {g : Z ⟶ Y} (h : PrecompFactors DKEquivalence a g) : P g ↔ P a := by
  obtain ⟨_, d, rfl⟩ := h
  exact s.pre d

variable (q : Multimap X Y)

theorem unary {U : Unit → MarkedDG} (u : Multimap U Y) :
    P u.unary ↔ P u.hom :=
  s.pre (dk_of_iso (Multimap.single U ()).inv)

theorem pre_hom {f : ∀ i, V i ⟶ X i} (d : ∀ i, DKEquivalence (f i)) :
    P (q.pre f).hom ↔ P q.hom :=
  s.pre (DKEquivalence.tensorMap d)

theorem post_hom (d : DKEquivalence b) :
    P (q.post b).hom ↔ P q.hom :=
  s.post d

variable [Finite K] {T : K → MarkedDG}

theorem subst [∀ i, Finite (L i)] {g : ∀ i, L i → K} (e : Multimap.Split g)
    {p : ∀ i, Multimap (fun j => T (g i j)) (X i)} (d : ∀ i, DKEquivalence (p i).hom) :
    P (q.subst (T := T) g p e).hom ↔ P q.hom :=
  s.precompFactors (dk_tensorStable.precompFactors_subst q e d)

theorem localize {f : I → K} (inj : Function.Injective f)
    (u : Multimap (fun i => T (f i)) Y) :
    P (u.localize (T := T) f inj).map ↔ P u.hom :=
  s.precompFactors (dk_tensorStable.precompFactors_localize inj u)

variable {q} {f : ∀ i, X i ⟶ V i}

theorem square {r : Multimap V Z}
    (e : q.CommSquare r f b) (d : ∀ i, DKEquivalence (f i)) (k : DKEquivalence b) :
    P q.hom ↔ P r.hom := by
  rw [← s.post_hom q k, e, s.pre_hom r d]

theorem supportedMap_sq {q : SupportedMap (IndexedTensor.choose X).diagram Y}
    {r : SupportedMap (IndexedTensor.choose V).diagram Z}
    (e : q.CommSquare r f b) (d : ∀ i, DKEquivalence (f i)) (k : DKEquivalence b) :
    P q.map ↔ P r.map := by
  calc
    _ ↔ P (q.post b).map := (s.post k).symm
    _ ↔ _ := by
      rw [e]
      exact s.pre (dk_tensorStable.map _ _ d _)

end DKInvariant
end MarkedDG

end

end OAI.CategoryTheory.DG
