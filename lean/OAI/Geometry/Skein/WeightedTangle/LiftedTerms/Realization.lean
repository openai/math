import OAI.Geometry.Skein.WeightedTangle.EnhancedComparison
import OAI.Geometry.Skein.WeightedTangle.LiftedTerms.Grammar

/-!
A realization of enhanced terms projects to the underlying operation and respects the action of
contexts on arrows.
-/

/-! ## Freeness at marked stars -/

namespace OAI.Geometry.Skein.WeightedTangle.LiftedTerms

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction Realization

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open EnhancedComparison
variable {A : OrdinaryTheory} {T : TwistedTheory A} {c : EnhancedBoundary}
variable {n m : ℕ} {x : Fin n → EnhancedBoundary} {y : Fin m → EnhancedBoundary}
universe u

def EnhancedOp.applyToLifts {x : I → EnhancedBoundary} [Finite I] (W : EnhancedOp x c)
    (a : ∀ i, MarkedLift T (x i).boundary) : MarkedLift T c.boundary :=
  MarkedLift.liftOperation W.op W.nondegenerateInputs (fun i => a i)

abbrev EnhancedOp.ResolvedTangle {x : I → EnhancedBoundary} (W : EnhancedOp x c) := ∀ i, i ∈ W.used

structure Model (T : TwistedTheory A) where
  X : EnhancedBoundary → Type u
  markedLift {c : EnhancedBoundary} : X c → MarkedLift T c.boundary
  rel {c : EnhancedBoundary} : X c → X c → Prop
  equiv {c : EnhancedBoundary} : Equivalence (rel (c := c))
  related {c : EnhancedBoundary} {a b : X c} : rel a b → markedLift a = markedLift b
  evaluate {n : ℕ} {x : Fin n → EnhancedBoundary} {c : EnhancedBoundary} (W : EnhancedOp x c) : (∀ i, X (x i)) → X c
  respectsEvaluation {n : ℕ} {x : Fin n → EnhancedBoundary} {c : EnhancedBoundary} (W : EnhancedOp x c) (a : ∀ i, X (x i)) :
    markedLift (evaluate W a) = W.applyToLifts (fun i => markedLift (a i))

  vary {n : ℕ} {x : Fin n → EnhancedBoundary} {c : EnhancedBoundary} (W : EnhancedOp x c) {a b : ∀ i, X (x i)} :
    (∀ i, rel (a i) (b i)) → rel (evaluate W a) (evaluate W b)
  var {n : ℕ} {x : Fin n → EnhancedBoundary} (i : Fin n) (a : ∀ i, X (x i)) :
    rel (evaluate (.var x i) a) (a i)
  sub {n m : ℕ} {x : Fin n → EnhancedBoundary} {y : Fin m → EnhancedBoundary} {c : EnhancedBoundary}
    (W : EnhancedOp x c) (V : ∀ i, EnhancedOp y (x i)) (h) (a : ∀ j, X (y j)) :
    rel (evaluate (W.sub V h) a) (evaluate W (fun i => evaluate (V i) a))

namespace Model

variable (F : Model T)

structure Generators where
  basis {c : EnhancedBoundary} : F.X c → Prop
  elementary {c : EnhancedBoundary} {a : F.X c} : basis a →
    F.markedLift a = .seed (F.markedLift a).toLift
  unique {c : EnhancedBoundary} {a b : F.X c} : basis a → basis b →
    (F.markedLift a).toLift = (F.markedLift b).toLift → F.rel a b

def Generated (B : F.Generators) (a : F.X c) : Prop :=
  ∃ (n : ℕ) (x : Fin n → EnhancedBoundary) (W : EnhancedOp x c) (_ : W.ResolvedTangle)
    (p : ∀ i, F.X (x i)), (∀ i, B.basis (p i)) ∧ F.rel (F.evaluate W p) a

lemma pure {B : F.Generators} (a : F.X c) (h : B.basis a) :
    F.Generated B a :=
  ⟨1, fun _ => c, .var _ 0, fun i => Subsingleton.elim i 0,
    fun _ => a, fun _ => h, F.var ..⟩

end Model

namespace EnhancedOp
variable (r : Fin n → Fin m) (hr : Function.Injective r)
  (W : EnhancedOp (y ∘ r) c)

def rename : EnhancedOp y c :=
  W.sub (fun i => .var y (r i)) (fun _ _ _ hi hj =>
    hr ((Set.mem_singleton_iff.mp hi).symm.trans (Set.mem_singleton_iff.mp hj)))

lemma used_rename (h : W.ResolvedTangle) : (W.rename r hr).used = range r := by
  ext j
  rw [rename, mem_sub]
  exact ⟨fun ⟨i, _, e⟩ => ⟨i, (Set.mem_singleton_iff.mp e).symm⟩,
    fun ⟨i, e⟩ => ⟨i, h i, e.symm⟩⟩

lemma leg_rename (i) (hi : i ∈ W.used) :
    (W.rename r hr).leg (i := r i) ⟨⟨i, hi⟩, rfl⟩ = W.leg hi :=
  W.leg_sub _ _ hi rfl

end EnhancedOp

namespace Model
variable (F : Model T)

lemma rename (r : Fin n → Fin m) (hr : Function.Injective r)
    (W : EnhancedOp (y ∘ r) c) (a : ∀ j, F.X (y j)) :
    F.rel (F.evaluate (W.rename r hr) a) (F.evaluate W (fun i => a (r i))) :=
  F.equiv.trans (F.sub ..) (F.vary W (fun _ => F.var ..))

private lemma stage (r : Fin n → Fin m) (hr : Function.Injective r)
    (W : EnhancedOp x c) (h : W.ResolvedTangle) (a : ∀ i, F.X (x i)) (b : ∀ j, F.X (y j))
    (e : ∀ i, Sigma.mk (x i) (a i) = Sigma.mk (y (r i)) (b (r i))) :

    ∃ V : EnhancedOp y c, V.used = range r ∧ F.rel (F.evaluate V b) (F.evaluate W a) := by
  obtain rfl : x = y ∘ r := funext fun i => congrArg Sigma.fst (e i)
  obtain rfl : a = fun i => b (r i) :=
    funext fun i => eq_of_heq (Sigma.mk.inj (e i)).2
  exact ⟨_, W.used_rename r hr h, F.rename r hr W b⟩

lemma compose {B : F.Generators} (W : EnhancedOp x c) (h : W.ResolvedTangle)
    (a : ∀ i, F.X (x i)) (called : ∀ i, F.Generated B (a i)) :
    F.Generated B (F.evaluate W a) := by
  choose ns ys V hV p b hp using called
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ((i : Fin n) × Fin (ns i))
  let z (j) := ys (e.symm j).1 (e.symm j).2
  let q (j) : F.X (z j) := p (e.symm j).1 (e.symm j).2
  let r (i) (k) := e ⟨i, k⟩
  choose U d eq using fun i => F.stage (r i)
    (fun _ _ eq => eq_of_heq (Sigma.mk.inj (e.injective eq)).2)
    (V i) (hV i) (p i) q (fun k =>
      congrArg (fun j => Sigma.mk _ (p j.1 j.2)) (e.symm_apply_apply ⟨i, k⟩).symm)
  have sep : DisjointSupports fun i => (U i).used := by
    simp only [d]
    rintro i j _ ⟨k, rfl⟩ ⟨l, eq⟩
    exact (Sigma.mk.inj (e.injective eq.symm)).1
  refine ⟨m, z, W.sub U sep, ?_, q, fun _ => b ..,
    F.equiv.trans (F.sub ..) (F.vary W fun i => F.equiv.trans (eq i) (hp i))⟩
  intro j
  obtain ⟨⟨i, k⟩, rfl⟩ := e.surjective j
  exact W.in_sub U sep (h i) ((d i).symm ▸ ⟨k, rfl⟩)

def placedLifts (W : EnhancedOp x c) (h : W.ResolvedTangle) (a : ∀ i, F.X (x i)) (i : Fin n) :
    PlacedLift T c.chamber :=
  ⟨(F.markedLift (a i)).toLift, W.leg (h i)⟩

def source (q : PlacedLift T M) : EnhancedBoundary := ⟨_, _, ⟨q.item.w⟩⟩

def footprint (q : PlacedLift T M) := range q.leg.f

lemma placedLifts_injective (W : EnhancedOp x c) (h : W.ResolvedTangle) (a : ∀ i, F.X (x i)) :
    Function.Injective (F.placedLifts W h a) := by
  intro i j e
  rcases W.nondegenerateInputs ⟨i,h i⟩ with ⟨⟨p⟩⟩ | ⟨-,u⟩
  · have l : range (W.leg (h i)).f = range (W.leg (h j)).f :=
      congrArg footprint e
    by_contra hij
    exact Set.disjoint_left.mp (W.separates (h i) (h j) hij)
      (mem_range_self (f := (W.leg (h i)).f) p) (l ▸ mem_range_self p)
  exact congrArg Subtype.val (u.elim ⟨i, h i⟩ ⟨j, h j⟩)

variable {B : F.Generators}

lemma marks (W : EnhancedOp x c) (h : W.ResolvedTangle) (a : ∀ i, F.X (x i))
    (ha : ∀ i, B.basis (a i)) :
    (F.markedLift (F.evaluate W a)).marks = range (F.placedLifts W h a) := by
  rw [F.respectsEvaluation]
  change (⋃ i : W.used, PlacedLift.post (W.leg i.prop) '' (F.markedLift (a i)).marks) = _
  ext q; rw [mem_iUnion]
  constructor
  · rintro ⟨i, r, u, rfl⟩
    rw [B.elementary (ha i)] at u
    obtain rfl := Set.mem_singleton_iff.mp u
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    refine ⟨⟨i, h i⟩, ⟨(F.markedLift (a i)).toLift, Manifold.Collars.OrientedEmbedding.refl _⟩, ?_,
        rfl⟩
    exact (congrArg MarkedLift.marks (B.elementary (ha i))).symm ▸ Set.mem_singleton _

lemma underlying_eval (W : EnhancedOp x c) (a : ∀ i, F.X (x i)) :
    (F.markedLift (F.evaluate W a)).w = W.evaluate (fun i => (F.markedLift (a i)).w) := by rw [F.respectsEvaluation]; rfl

private lemma separate {a b : Lift T c.boundary}
    {e f : Manifold.Collars.OrientedEmbedding c.chamber.inside M.inside}
    (eq : (⟨a, e⟩ : PlacedLift T M) = ⟨b, f⟩) :
    a = b ∧ e = f := by injection eq; constructor <;> assumption

lemma match_basis (W : EnhancedOp x c) (V : EnhancedOp y c)
    (h : W.ResolvedTangle) (k : V.ResolvedTangle)
    (a : ∀ i, F.X (x i)) (b : ∀ j, F.X (y j))
    (ha : ∀ i, B.basis (a i)) (hb : ∀ j, B.basis (b j))
    (e : F.markedLift (F.evaluate W a) = F.markedLift (F.evaluate V b)) :
    F.rel (F.evaluate W a) (F.evaluate V b) := by
  have d := congrArg MarkedLift.marks e
  rw [F.marks W h a ha, F.marks V k b hb] at d
  choose r l using fun i => (show F.placedLifts W h a i ∈ range (F.placedLifts V k b) from
    d ▸ mem_range_self i)
  have inj : Function.Injective r := by
    intro i j eq; apply F.placedLifts_injective W h a; rw [←l, ←l, eq]
  have surj : Surjective r := by
    intro j
    obtain ⟨i, eq⟩ := (show F.placedLifts V k b j ∈ range (F.placedLifts W h a) from
      d.symm ▸ mem_range_self j)
    exact ⟨i, F.placedLifts_injective V k b ((l i).trans eq)⟩
  obtain rfl : x = y ∘ r := funext fun i => congrArg source (l i).symm
  have g i := separate (c := y (r i)) (l i)
  have aeq := F.vary W (a := fun i => b (r i)) (b := a)
    (fun i => B.unique (hb _) (ha i) (g i).1)
  have aeq' := F.equiv.trans (F.rename r inj W b) aeq
  have we : V = W.rename r inj := by
    have z := congrArg (fun p : MarkedLift T c.boundary => p.w)
      ((F.related aeq').trans e).symm
    rw [F.underlying_eval, F.underlying_eval] at z
    refine EnhancedOp.test ?_ ?_ _ z
    · rw [W.used_rename r inj h]
      exact Set.ext fun j => iff_of_true (k j) (surj j)
    intro j
    obtain ⟨i, rfl⟩ := surj j
    exact fun _ _ => (g i).2.trans (W.leg_rename r inj i (h i)).symm
  rw [we]
  exact F.equiv.symm aeq'

lemma unique {a b : F.X c}
    (ha : F.Generated B a) (hb : F.Generated B b) (e : F.markedLift a = F.markedLift b) :
      F.rel a b := by
  obtain ⟨_, _, W, h, p, s, k⟩ := ha
  obtain ⟨_, _, V, h', p', s', k'⟩ := hb
  rw [←F.related k, ←F.related k'] at e
  exact F.equiv.trans (F.equiv.symm k)
    (F.equiv.trans (F.match_basis W V h h' p p' s s' e) k')

end Model

lemma slots_induction {J : Type} [Finite J] {Z : J → Type u} (R : (∀ j, Z j) → Prop)
    (a : ∀ j, Z j) (ra : R a)
    (step : ∀ (a b : ∀ j, Z j) (j), (∀ k, k ≠ j → b k = a k) → R a → R b)
    (b : ∀ j, Z j) : R b := by
  classical
  let := Fintype.ofFinite J
  let z (s : Finset J) (j : J) := if j ∈ s then b j else a j
  have h (s : Finset J) : R (z s) := by
    induction s using Finset.induction_on with
    | empty => simpa [z] using ra
    | @insert j s _ ih =>
      exact step _ _ j (fun k hk => by simp [z, hk]) ih
  simpa [z] using h Finset.univ

lemma reindex_plug [Finite I] {J : Type} {X : Labels} {g : Prop}
    {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)} {r : J → I}
    (U : Term X g t s) (V : Term X g (fun j => t (r j)) s)
    (hr : Bijective r) (legs : ∀ j, U.placements (r j) = V.placements j)
    (a : ∀ i, ClosedTerm X g (t i)) (e : U.plug a = V.plug (fun j => a (r j)))
    (b : ∀ i, ClosedTerm X g (t i)) :
    U.plug b = V.plug (fun j => b (r j)) := by
  refine slots_induction (fun z => U.plug z = V.plug (fun j => z (r j))) a e ?_ b

  intro a b i allbut eq
  obtain ⟨j, rfl⟩ := hr.2 i
  have d := V.test_partialSubstitution (fun k => a (r k)) j (U.partialSubstitution a (r j))
    ((U.partialSubstitution_placements ..).trans (legs j)) ((U.fill_partialSubstitution a (r j)).trans eq)
  rw [← U.fill_partialSubstitution_at a (r j) b allbut, d]
  exact V.fill_partialSubstitution_at _ _ (fun k => b (r k))
    (fun k hk => allbut (r k) (hk <| hr.1 ·))

abbrev underlyingTerm {x : I → EnhancedBoundary} [Finite I] (X : Labels)
    (f : Insertion (fun i => (x i).boundary) c.boundary) (big : NondegenerateInputs
        (fun i => (x i).chamber) c.chamber) :
    Term X True (fun i => (x i).profile) c.profile :=
  Term.weightZero X (fun i => (x i).forgetWeights_nonempty) c.forgetWeights_nonempty f.forget big

lemma plug_underlyingTerm {x : I → EnhancedBoundary} [Finite I] (X : Labels)
    (f : Insertion (fun i => (x i).boundary) c.boundary) (big)
    (w : ∀ i, DecoratedTangle (x i).boundary) :
    (underlyingTerm X f big).plug (fun i => ClosedTerm.weightZero X (w i).forget) =
      ClosedTerm.weightZero X (f.insert w).forget := by
  let p (v : DecoratedTangle c.boundary.forget) : ClosedTerm X True c.profile :=
    ClosedTerm.weightZero X v
  exact (Term.plug_weightZero f.forget big _).trans (congrArg p (f.forget_decoratedTangle w))

namespace EnhancedOp
variable [Finite I]

abbrev term {x : I → EnhancedBoundary} (W : EnhancedOp x c) (X : Labels) :=
  underlyingTerm (x := fun i : W.used => x i) X W.op W.nondegenerateInputs

abbrev partialSubstitution {x : I → EnhancedBoundary} (W : EnhancedOp x c)
    (a : ∀ i, MarkedLift T (x i).boundary)
    (i : W.used) :=
  (W.term T.labels).partialSubstitution (fun i => (a i).x) i

variable (x) (r : I → Fin n) (hr : Function.Injective r)
    (f : Insertion (fun i => (x (r i)).boundary) c.boundary) (big : NondegenerateInputs
        (fun i => (x (r i)).chamber) c.chamber)

private def idx (i : I) : (extendInputs x r hr f big).used := ⟨r i, in_mount x r hr f big i⟩

private lemma idx_bijective : Bijective (idx x r hr f big) := by
  refine ⟨fun _ _ e => hr (congrArg Subtype.val e), ?_⟩
  rintro ⟨j, h⟩
  rw [used_mount] at h
  obtain ⟨i, rfl⟩ := h
  exact ⟨i, rfl⟩

lemma applyToLifts_mount (a : ∀ j, MarkedLift T (x j).boundary) :
    (extendInputs x r hr f big).applyToLifts a = MarkedLift.liftOperation f big
      (fun i => a (r i)) := by
  let W := extendInputs x r hr f big
  refine MarkedLift.ext rfl ?_ ?_
  · refine reindex_plug (r := idx x r hr f big) (W.term T.labels)
      (underlyingTerm (x := x ∘ r) T.labels f big)
      (idx_bijective x r hr f big)
      (leg_mount x r hr f big)
      (fun i => ClosedTerm.weightZero T.labels (a i).w.forget)
      ?_ (fun i => (a i).x)
    exact (plug_underlyingTerm (x := fun i : W.used => x i) T.labels W.op W.nondegenerateInputs
        (fun i => (a i).w)).trans
      (plug_underlyingTerm (x := x ∘ r) T.labels f big (fun i => (a (r i)).w)).symm

  · change (⋃ i : W.used, PlacedLift.post (W.leg i.prop) '' (a i).marks) =
      ⋃ i, PlacedLift.post (f.placements i) '' (a (r i)).marks
    rw [← (idx_bijective x r hr f big).2.iUnion_comp]
    exact iUnion_congr fun i =>
      congrArg (fun e => PlacedLift.post e '' (a (r i)).marks) (leg_mount x r hr f big i)

lemma partialSubstitution_leg {x : I → EnhancedBoundary} (W : EnhancedOp x c)
    (a : ∀ i, MarkedLift T (x i).boundary)
    (i : W.used) : (W.partialSubstitution a i).placements () = W.leg i.prop :=
  Term.partialSubstitution_placements ..

lemma fill_partialSubstitution {x : I → EnhancedBoundary} (W : EnhancedOp x c)
    (a : ∀ i, MarkedLift T (x i).boundary)
    (i : W.used) : (W.partialSubstitution a i).fill (a i).x = (W.applyToLifts a).x :=
  Term.fill_partialSubstitution ..

lemma partialSubstitution_mount (a : ∀ j, MarkedLift T (x j).boundary) (i : I) :
    (extendInputs x r hr f big).partialSubstitution a ⟨r i, in_mount x r hr f big i⟩ =
      EnhancedComparison.partialSubstitution f big (fun i => a (r i)) i := by
  refine Term.test_partialSubstitution (underlyingTerm (x := x ∘ r) T.labels f big)
    (fun i => (a (r i)).x) i _
    ((partialSubstitution_leg ..).trans (leg_mount x r hr f big i)) ?_
  let q (b : MarkedLift T c.boundary) : ClosedTerm T.labels True c.profile := b.x
  exact (fill_partialSubstitution ..).trans
    (congrArg q (applyToLifts_mount x r hr f big a))

end EnhancedOp

lemma present [Finite I] (x : I → EnhancedBoundary) :
    ∃ (n : ℕ) (y : Fin n → EnhancedBoundary) (r : I ≃ Fin n), x = y ∘ r := by
  obtain ⟨n, ⟨r⟩⟩ := Finite.exists_equiv_fin I
  exact ⟨n, x ∘ r.symm, r, funext fun i => congrArg x (r.symm_apply_apply i).symm⟩

lemma present_family {J : Type} (r : I ≃ J) {Z : J → Type u} (a : ∀ i, Z (r i)) :
    ∃ b : ∀ j, Z j, a = fun i => b (r i) :=
  ⟨Equiv.piCongrLeft Z r a, funext fun i => (r.piCongrLeft_apply_apply Z a i).symm⟩

end

end OAI.Geometry.Skein.WeightedTangle.LiftedTerms

namespace OAI.Geometry.Skein.WeightedTangle.LiftedTerms

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction Realization

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open EnhancedComparison OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
set_option backward.isDefEq.lazyProjDelta false

variable {A : OrdinaryTheory} {T : TwistedTheory A} {G : BareTheory} {R : DenseEmbedding G A}

abbrev zero : Fin 0 → EnhancedBoundary := Fin.elim0

def nullaryOp {c : EnhancedBoundary} (w : DecoratedTangle c.boundary) : EnhancedOp zero c where
  family := .null _ ⟨fun _ => w, .const w⟩
  nondegenerateInputs := fun i => Fin.elim0 i

lemma form_nullaryOp {c : EnhancedBoundary} (w : DecoratedTangle c.boundary)
    (a : ∀ i, MarkedLift T (zero i).boundary) :
    (nullaryOp w).applyToLifts a = MarkedLift.actual T w := by
  refine MarkedLift.ext rfl ?_ ?_
  · have eq := plug_underlyingTerm (x := fun i : (nullaryOp w).used => zero i)
      T.labels (nullaryOp w).op (nullaryOp w).nondegenerateInputs (fun i => (a i).w)
    exact (congrArg ((nullaryOp w).term T.labels).plug (funext fun i => Fin.elim0 i)).trans eq
  exact Set.iUnion_of_empty _

def Model.nullary (F : Model T) {c : EnhancedBoundary} (w : DecoratedTangle c.boundary) : F.X c :=
  F.evaluate (nullaryOp w) (fun i => Fin.elim0 i)

structure EnhancedRealization (D : ForgetfulTheory G) (H : LaurentExpansion R T) where
  model : Model.{1} T
  generators : model.Generators
  anchor {c : EnhancedBoundary} (z : Lift T c.boundary) : D.FF c.boundary → z.ReducesToTangle →
    ∃ a, generators.basis a ∧ model.markedLift a = .seed z
  follow {c : EnhancedBoundary} : model.X c → model.X c → Arrow T.integral c.profile → Prop
  route {c : EnhancedBoundary} {a b : model.X c} {u} (h : follow a b u) :
    ∃ f, u = T.integral.arrow (model.markedLift a).x (model.markedLift b).x f
  ff {c : EnhancedBoundary} (a b : model.X c) (h : D.FF c.boundary) (f) :
    follow a b (T.integral.arrow (model.markedLift a).x (model.markedLift b).x f)
  comp {c : EnhancedBoundary} {a b d : model.X c} {u v} :
    follow a b u → follow b d v → follow a d (v * u)
  related {c : EnhancedBoundary} {a b : model.X c} : model.rel a b →
    follow a b (T.integral.idArrow (model.markedLift a).x)
  slot {n : ℕ} {x : Fin n → EnhancedBoundary} {c : EnhancedBoundary}
    (W : EnhancedOp x c) (a b : ∀ i, model.X (x i)) (i : W.used)
    (rest : ∀ j : Fin n, j ≠ i → a j = b j) {u} :
    follow (a i) (b i) u →
    follow (model.evaluate W a) (model.evaluate W b)
      ((T.action false).applyContext (W.partialSubstitution (fun j => model.markedLift (a j)) i) u)

  reads {c : EnhancedBoundary} {x y : DecoratedTangle c.boundary}
    (f : T.integralHom x.forget y.forget) :
    follow (model.nullary x) (model.nullary y)
      (T.integral.arrow (MarkedLift.actual T x).x (MarkedLift.actual T y).x f) →
    ∀ n, H.expand (T.localizeHom f) n ∈ range (D.map (a := x) (b := y))

namespace EnhancedRealization
variable {D : ForgetfulTheory G} {H : LaurentExpansion R T} (P₀ : EnhancedRealization D H)
variable {c : EnhancedBoundary} {s : Background .lifted M}

/-- Decorated representative of a star in the generated region. -/
def Represents (a : P₀.model.X c) (z : MarkedLift T c.boundary) : Prop :=
  P₀.model.Generated P₀.generators a ∧ P₀.model.markedLift a = z

lemma represents_nullary (x : DecoratedTangle c.boundary) :
    P₀.Represents (P₀.model.nullary x) (.actual T x) :=
  ⟨P₀.model.compose (nullaryOp x) (fun i => Fin.elim0 i) _ (fun i => Fin.elim0 i),
    (P₀.model.respectsEvaluation ..).trans (form_nullaryOp ..)⟩

abbrev atMarkedLift (z : MarkedLift T s) : EnhancedBoundary := ⟨_, _, ⟨z.w⟩⟩

def Realizable (z : MarkedLift T s) : Prop := ∃ a : P₀.model.X (atMarkedLift z), P₀.Represents a z

def LiftsArrow (z z' : MarkedLift T s) (u : Arrow T.integral (atMarkedLift z).profile) : Prop :=
  ∃ a b : P₀.model.X (atMarkedLift z), P₀.Represents a z ∧ P₀.Represents b z' ∧ P₀.follow a b u

lemma liftsArrow_route {z z' : MarkedLift T s} {u} (g : P₀.LiftsArrow z z' u) :
    ∃ f, u = T.integral.arrow z.x z'.x f := by

  suffices ∀ {d : EnhancedBoundary} {z z' : MarkedLift T d.boundary} {a b : P₀.model.X d}
      {u}, P₀.Represents a z → P₀.Represents b z' → P₀.follow a b u →
        ∃ f, u = T.integral.arrow z.x z'.x f by
    obtain ⟨a, b, h, k, v⟩ := g
    exact this h k v
  rintro d z z' a b u ⟨_, rfl⟩ ⟨_, rfl⟩
  exact P₀.route

lemma liftsArrow {z z' : MarkedLift T c.boundary} {u} (h : P₀.LiftsArrow z z' u)
    {a b : P₀.model.X c} (ha : P₀.Represents a z) (hb : P₀.Represents b z') :
    P₀.follow a b u := by
  obtain ⟨d, e, hd, he, f⟩ := h
  have s : P₀.follow a d (T.integral.idArrow (P₀.model.markedLift d).x) := by
    have eq := ha.2.trans hd.2.symm
    have p := P₀.related (P₀.model.unique ha.1 hd.1 eq)
    let pt (z : MarkedLift T c.boundary) : Arrow T.integral c.profile := T.integral.idArrow z.x
    change P₀.follow a d (pt _)
    rw [←eq]
    exact p
  have t := P₀.related (P₀.model.unique he.1 hb.1 (he.2.trans hb.2.symm))
  obtain ⟨f₀, rfl⟩ := P₀.route f
  have v := P₀.comp (P₀.comp s f) t
  erw [Interpretation.mul_idArrow, Interpretation.idArrow_mul] at v
  exact v

lemma liftsArrow_mul {x y z : MarkedLift T s} {u v}
    (h : P₀.LiftsArrow x y u) (k : P₀.LiftsArrow y z v) :
    P₀.LiftsArrow x z (v * u) := by
  obtain ⟨a, b, ha, hb, p⟩ := h
  obtain ⟨_, c, _, hc, _⟩ := id k
  exact ⟨a, c, ha, hc, P₀.comp p (P₀.liftsArrow k hb hc)⟩

section
variable {n : ℕ} {x : Fin n → EnhancedBoundary} (W : EnhancedOp x c)

lemma represents_applyToLifts (h : W.ResolvedTangle)
    {z : ∀ i, MarkedLift T (x i).boundary} {a : ∀ i, P₀.model.X (x i)}
    (ha : ∀ i, P₀.Represents (a i) (z i)) :
    P₀.Represents (P₀.model.evaluate W a) (W.applyToLifts z) :=
  ⟨P₀.model.compose W h a (fun i => (ha i).1),
    (P₀.model.respectsEvaluation ..).trans (congrArg W.applyToLifts (funext fun i => (ha i).2))⟩

lemma realizable_applyToLifts (h : W.ResolvedTangle)
    {z : ∀ i, MarkedLift T (x i).boundary} (g : ∀ i, P₀.Realizable (z i)) :
    P₀.Realizable (W.applyToLifts z) := by
  choose a ha using g
  exact ⟨_, P₀.represents_applyToLifts W h ha⟩

lemma liftsArrow_applyToLifts (h : W.ResolvedTangle)
    (z z' : ∀ i, MarkedLift T (x i).boundary) (i : W.used)
    (rest : ∀ j : Fin n, j ≠ i → z j = z' j) (g : ∀ j, P₀.Realizable (z j))
    {u} (p : P₀.LiftsArrow (z i) (z' i) u) :
    P₀.LiftsArrow (W.applyToLifts z) (W.applyToLifts z') ((T.action false).applyContext
        (W.partialSubstitution z i) u) := by
  choose a ha using g
  obtain ⟨_, d, _, hd, _⟩ := id p

  let b : ∀ j, P₀.model.X (x j) := update a (i : Fin n) d
  have hb (j) : P₀.Represents (b j) (z' j) := by
    by_cases e : j = i
    · subst j; unfold b; rw [update_self]; exact hd
    unfold b; rw [update_of_ne e, ←rest j e]
    exact ha j
  have f := P₀.slot W a b i (fun j e => (update_of_ne e ..).symm)
    (P₀.liftsArrow p (ha i) (hb i))
  have eq : (fun i => P₀.model.markedLift (a i)) = z := funext fun i => (ha i).2
  rw [eq] at f
  exact ⟨_, _, P₀.represents_applyToLifts W h ha, P₀.represents_applyToLifts W h hb, f⟩

end

section
variable [Finite I] {x : I → EnhancedBoundary}
    (f : Insertion (fun i => (x i).boundary) c.boundary)
    (big : NondegenerateInputs (fun i => (x i).chamber) c.chamber)

lemma realizable_emit (z : ∀ i, MarkedLift T (x i).boundary) (g : ∀ i, P₀.Realizable (z i)) :
    P₀.Realizable (MarkedLift.liftOperation f big z) := by
  obtain ⟨n, y, r, rfl⟩ := present x
  obtain ⟨b, rfl⟩ := present_family (Z := fun j => MarkedLift T (y j).boundary) r z
  rw [←EnhancedOp.applyToLifts_mount y r r.injective f big b]
  exact P₀.realizable_applyToLifts _ (fun j => by rw [EnhancedOp.used_mount]; exact r.surjective j)
    (r.surjective.forall.mpr g)

lemma liftsArrow_emit (z z' : ∀ i, MarkedLift T (x i).boundary) (i : I)
    (rest : ∀ j, j ≠ i → z j = z' j) (g : ∀ j, P₀.Realizable (z j))
    {u} (p : P₀.LiftsArrow (z i) (z' i) u) :
    P₀.LiftsArrow (MarkedLift.liftOperation f big z) (MarkedLift.liftOperation f big z')
      ((T.action false).applyContext (partialSubstitution f big z i) u) := by
  obtain ⟨n, y, r, rfl⟩ := present x
  obtain ⟨a, rfl⟩ := present_family (Z := fun j => MarkedLift T (y j).boundary) r z
  obtain ⟨b, rfl⟩ := present_family (Z := fun j => MarkedLift T (y j).boundary) r z'
  erw [←EnhancedOp.applyToLifts_mount y r r.injective f big a,
    ←EnhancedOp.applyToLifts_mount y r r.injective f big b,
    ←EnhancedOp.partialSubstitution_mount y r r.injective f big a]

  refine P₀.liftsArrow_applyToLifts (EnhancedOp.extendInputs y r r.injective f big)
    (fun j => by rw [EnhancedOp.used_mount]; exact r.surjective j)
    a b ⟨r i, _⟩ ?_ (r.surjective.forall.mpr g) p
  rintro j
  obtain ⟨j, rfl⟩ := r.surjective j
  exact fun e => rest j (fun he => e (congrArg r he))

end

/-- Every Laurent arrow clears after multiplying by a power of w. -/
def FinitePole (T : TwistedTheory A) : Prop :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M}
    {x y : ClosedTerm T.labels True s} (f : T.laurent.homology x y),
    ∃ n g, T.Clears n f g

def liftRelation (fp : FinitePole T) : LiftRelation D T where
  Good := P₀.Realizable
  carries x y f := ∃ n g, T.Clears n f g ∧ P₀.LiftsArrow x y (T.integral.arrow x.x y.x g)
  actual w := ⟨_, P₀.represents_nullary (c := ⟨_, _, ⟨w⟩⟩) w⟩
  seed z ff fits := by
    obtain ⟨a, b, e⟩ := P₀.anchor (c := ⟨_, _, ⟨z.w⟩⟩) z ff fits
    exact ⟨a, P₀.model.pure a b, e⟩
  ff := by
    rintro M s x y ff ⟨a, ha⟩ ⟨b, hb⟩ f
    obtain ⟨n, g, p⟩ := fp f
    refine ⟨n, g, p, a, b, ha, hb, ?_⟩
    have aux {c : EnhancedBoundary} {x y : MarkedLift T c.boundary} (a b : P₀.model.X c)
        (f : T.integral.homology x.x y.x)
        (ff : D.FF c.boundary) (hx : P₀.Represents a x) (hy : P₀.Represents b y) :
        P₀.follow a b (T.integral.arrow x.x y.x f) := by
      obtain ⟨_, rfl⟩ := hx
      obtain ⟨_, rfl⟩ := hy
      exact P₀.ff a b ff f
    exact aux a b g ff ha hb

  admissible := by
    rintro M s x y f ⟨_, _, _, a, b, ha, hb, _⟩
    exact ⟨⟨a, ha⟩, b, hb⟩
  comp := by
    rintro M s x y z f g ⟨n, f', rfl, p⟩ ⟨m, g', rfl, q⟩
    refine ⟨m+n, g' ⋄ f', ?_, ?_⟩
    · unfold TwistSystem.Clears
      rw [Morita.cohomComp_assoc, ←Morita.cohomComp_assoc (T.localizeHom g'), ←T.laurentPower_comm,
          Morita.cohomComp_assoc, ←Morita.cohomComp_assoc, T.laurentPower_add,
        T.localizeHom_mul]
    · rw [Interpretation.arrow_mul]
      exact P₀.liftsArrow_mul (y := y) p q

def projectArrow {u : WeightedTangle.Site M} (n : ℤ) (f : Arrow T.integral u) : Arrow T.laurent u :=
  T.laurent.arrow f.src f.tgt (T.laurentPower f.tgt n ⋄ T.localizeHom f.val)

lemma applyContext_project {u : WeightedTangle.Site M} {v : WeightedTangle.Site N}
    (d : Context T.labels True u v)
    (n : ℤ) (f : Arrow T.integral u) :
    (T.action true).applyContext d (projectArrow n f) =
      projectArrow n ((T.action false).applyContext d f) := by
  have eq : (T.action true).act d (T.localizeHom f.val) =
      T.localizeHom ((T.action false).act d f.val) :=
    T.laurent.arrow_injective _ _ (T.action_localization d f).symm
  change T.laurent.arrow (d.fill f.src) (d.fill f.tgt)
    ((T.action true).act d (T.laurentPower f.tgt n ⋄ T.localizeHom f.val)) = _
  rw [FunctorialAction.act_mul, eq, T.act_inversePower]
  rfl

lemma routes (fp : FinitePole T) {x y : MarkedLift T s} {u}
    (p : P₀.LiftsArrow x y u) (n) :
    (P₀.liftRelation fp).routes x y (projectArrow n u) := by
  obtain ⟨g, rfl⟩ := P₀.liftsArrow_route p
  exact ⟨_, ⟨n, g, rfl, p⟩, rfl⟩

def liftCompatibility (fp : FinitePole T) : LiftCompatibility D H where
  toLiftRelation := P₀.liftRelation fp
  preservesLift f big a ok :=
    P₀.realizable_emit (c := atMarkedLift (MarkedLift.liftOperation f big a))
      (x := fun i => atMarkedLift (a i)) f big a ok
  carry f big a b i rest ok := by
    rintro u ⟨_, ⟨n, g, rfl, p⟩, rfl⟩
    have eq := applyContext_project (T := T) (partialSubstitution f big a i) n
      (T.integral.arrow (a i).x (b i).x g)
    exact eq.symm ▸ P₀.routes fp (P₀.liftsArrow_emit
      (c := atMarkedLift (MarkedLift.liftOperation f big a)) (x := fun i => atMarkedLift (a i))
      f big a b i rest ok p) n
  reads := by
    rintro M s x y u ⟨n, g, rfl, p⟩ k
    erw [H.expand_mul, H.laurentPower, Algebra.LaurentSeriesAtInfinity.single_convolution,
        Morita.id_cohomComp]
    let c := atMarkedLift (MarkedLift.actual T x)
    exact P₀.reads (c := c) g (P₀.liftsArrow p (P₀.represents_nullary (c := c) x)
        (P₀.represents_nullary (c := c) y)) _

end EnhancedRealization

end

end OAI.Geometry.Skein.WeightedTangle.LiftedTerms
