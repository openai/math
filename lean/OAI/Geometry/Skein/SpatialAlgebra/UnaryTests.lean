import OAI.Geometry.Skein.SpatialAlgebra.Unary

/-!
Supplying all inputs but one reduces tests on spatial operations to predicates on unary operations.
-/

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
open PhasedTangle EnhancedSewing Set Function OAI.CategoryTheory.DG

variable {h : PhaseMode} {U : Signatures h} {T : Decorations U}
variable {P Q : Topology.Prism}
variable {I J K : Type} {u : I → Color T P} {c : Color T P} {v : J → Color T P}

abbrev unaryInput (c : Color T P) : Unit → Color T P := fun _ => c

open scoped Classical in
def variableSpecialization (x : ∀ i, ObjectFamily (u i)) (i k : I) :
    Operation (unaryInput (u i)) (u k) :=
  update (fun k => Operation.null _ (x k)) i (Operation.var (unaryInput (u i)) ()) k

lemma variableSpecialization_self (x : ∀ i, ObjectFamily (u i)) (i : I) :
    variableSpecialization x i i = Operation.var (unaryInput (u i)) () := by
  simp [variableSpecialization]

lemma variableSpecialization_of_ne (x : ∀ i, ObjectFamily (u i)) {i k : I} (h : k ≠ i) :
    variableSpecialization x i k = Operation.null _ (x k) := by
  simp [variableSpecialization, h]

lemma hit_variableSpecialization (x : ∀ i, ObjectFamily (u i)) (i k : I) :
    () ∈ (variableSpecialization x i k).used ↔ k = i := by
  obtain rfl|ne := eq_or_ne k i
  · rw [variableSpecialization_self]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  · rw [variableSpecialization_of_ne _ ne]; exact iff_of_false id ne

lemma disjointUses_variableSpecialization (x : ∀ i, ObjectFamily (u i)) (i : I) :
    DisjointUses (variableSpecialization x i) := by
  intro k l _ hk hl
  exact ((hit_variableSpecialization ..).mp hk).trans ((hit_variableSpecialization ..).mp hl).symm

lemma evaluate_variableSpecialization (x : ∀ i, ObjectFamily (u i)) (i k : I) :
    (variableSpecialization x i k).evaluate (fun _ => x i) = x k := by
  obtain rfl|ne := eq_or_ne k i
  · rw [variableSpecialization_self]; rfl
  · rw [variableSpecialization_of_ne _ ne]; rfl

namespace Operation

variable [Finite I]

lemma eq_null (z : Operation u c) (h : z.used = ∅) (x : ∀ i, ObjectFamily (u i)) :
    z = Operation.null u (z.evaluate x) := by
  have void (i : z.used) : False := (show i.val ∈ (∅ : Set I) by rw [← h]; exact i.prop)
  symm
  refine Operation.ext h.symm (fun p _ _ _ => ?_) (fun p _ _ _ => ?_) (fun _ _ no => no.elim)
  · exact ((z.op p).underlying_insert (fun i => (x i).get p)).trans
      (congrArg _ (funext fun i => (void i).elim))
  · exact congrArg (z.op p).insert (funext fun i => (void i).elim)

def partialOperation (z : Operation u c) (x : ∀ i, ObjectFamily (u i)) (i : I) :
    Operation (unaryInput (u i)) c :=
  z.sub _ (disjointUses_variableSpecialization x i)

lemma hit_partialOperation (z : Operation u c) (x : ∀ i, ObjectFamily (u i)) (i : I) :
    () ∈ (z.partialOperation x i).used ↔ i ∈ z.used := by
  simp [partialOperation, used_sub, hit_variableSpecialization]

lemma evaluate_partialOperation (z : Operation u c) (x : ∀ i, ObjectFamily (u i)) (i : I) :
    (z.partialOperation x i).evaluate (fun _ => x i) = z.evaluate x :=
  congrArg z.evaluate (show (fun k => (variableSpecialization x i k).evaluate (fun _ => x i)) = x
    from funext (evaluate_variableSpecialization x i))

lemma null_partialOperation (z : Operation u c) (x : ∀ i, ObjectFamily (u i)) {i : I}
    (m : i ∉ z.used) :
    z.partialOperation x i = Operation.null _ (z.evaluate x) := by
  rw [← evaluate_partialOperation z x i]
  apply eq_null
  ext ⟨⟩
  simp [hit_partialOperation, m]

lemma exists_partialApply (z : Operation u c) (x : ∀ i, ObjectFamily (u i)) {i : I}
    (m : i ∈ z.used) :
    ∃ s : Unary (u i) c, s.atInput (unaryInput (u i)) () = z.partialOperation x i :=
  (z.partialOperation x i).exists_unary () (by ext ⟨⟩; simp [hit_partialOperation, m])

def partialApply (z : Operation u c) (x : ∀ i, ObjectFamily (u i)) {i : I} (m : i ∈ z.used) :
    Unary (u i) c :=
  (z.exists_partialApply x m).choose

lemma atInput_partialApply (z : Operation u c) (x : ∀ i, ObjectFamily (u i)) {i : I}
    (m : i ∈ z.used) :
    (z.partialApply x m).atInput (unaryInput (u i)) () = z.partialOperation x i :=
  (z.exists_partialApply x m).choose_spec

lemma emit_partialApply (z : Operation u c) (x : ∀ i, ObjectFamily (u i)) {i : I} (m : i ∈ z.used) :
    (z.partialApply x m).apply (x i) = z.evaluate x :=
  (congrArg (fun w : Operation (unaryInput (u i)) c => w.evaluate (fun _ => x i))
    (z.atInput_partialApply x m)).trans (z.evaluate_partialOperation x i)

lemma partialApply_legAt (z : Operation u c) (x : ∀ i, ObjectFamily (u i)) {i : I} (m : i ∈ z.used)
    (p : P) :
    (z.partialApply x m).legAt p = z.leg p m := by
  have d : () ∈ (variableSpecialization x i i).used := (hit_variableSpecialization ..).mpr rfl
  have e : (variableSpecialization x i i).leg p d = .id .. :=
    Operation.leg_congr (variableSpecialization_self ..) p d rfl
  rw [← Unary.leg_atInput (u := unaryInput (u i)) ()]
  refine (Operation.leg_congr (z.atInput_partialApply x m) p _
    (show () ∈ (z.partialOperation x i).used from (z.hit_partialOperation x i).mpr m)).trans ?_
  unfold partialOperation
  rw [leg_sub _ _ _ _ m d, e, Leg.id_seq]

lemma partialApply_atInput (x : ∀ i, ObjectFamily (u i)) (i : I) (s : Unary (u i) c) :
    (s.atInput u i).partialApply x (Unary.mem_atInput i s) = s := by
  apply Unary.atInput_injective (unaryInput (u i)) ()
  rw [atInput_partialApply, partialOperation, Unary.sub_atInput, variableSpecialization_self,
      ← Unary.atInput_id,
    Unary.post_atInput, Unary.id_seq]

lemma partialApply_var (x : ∀ i, ObjectFamily (u i)) (i : I) :
    (Operation.var u i).partialApply x rfl = Unary.id _ := by
  apply Unary.atInput_injective (unaryInput (u i)) ()
  rw [atInput_partialApply, partialOperation, var_sub, variableSpecialization_self,
      Unary.atInput_id]

lemma sub_congr₀ (z : Operation u c) {w w' : ∀ i, Operation v (u i)}
    {a : DisjointUses w} {a' : DisjointUses w'} (e : ∀ i, w i = w' i) :
    z.sub w a = z.sub w' a' := by
  cases funext e
  rfl

lemma partialApply_pull (z : Operation u c) (x : ∀ i, ObjectFamily (u i)) {i : I} (m : i ∈ z.used)
    (r : Q ⟶ P) :
    (z.partialApply x m).pull r = (z.pull r).partialApply (fun k => (x k).pull r) m := by
  apply Unary.atInput_injective (unaryInput ((u i).pull r)) ()
  rw [← Unary.pull_atInput (u := unaryInput (u i)), atInput_partialApply, partialOperation,
      pull_sub,
    (z.pull r).atInput_partialApply (fun k => (x k).pull r) m, partialOperation]
  apply sub_congr₀
  intro k
  obtain rfl|ne := eq_or_ne k i
  · rw [variableSpecialization_self, variableSpecialization_self]; rfl
  · rw [variableSpecialization_of_ne _ ne, variableSpecialization_of_ne _ ne]; rfl

lemma null_sub₀ (x : ObjectFamily c) (w : ∀ i, Operation v (u i)) (a : DisjointUses w) :
    (Operation.null u x).sub w a = Operation.null v x := by
  refine Operation.ext ?_ (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ no => no.elim)
  ext
  rw [used_sub]
  simp [Operation.null]

variable [Finite J]

omit [Finite I] in
lemma disjointUses_sub₀ {d : K → Color T P}
    (w : ∀ i, Operation v (u i)) (a : DisjointUses w) (w' : ∀ j, Operation d (v j))
      (a' : DisjointUses w') :
    DisjointUses fun i => (w i).sub w' a' := by
  intro i i' k p q
  rw [used_sub] at p q
  obtain ⟨j, hj, kj⟩ := p
  obtain ⟨j', hj', kj'⟩ := q
  have := a' kj kj'
  subst j'; exact a hj hj'

lemma partialApply_sub (z : Operation u c) (w : ∀ i, Operation v (u i)) (a : DisjointUses w)
    {i : I} (m : i ∈ z.used) {j : J} (p : j ∈ (w i).used)
    (x : ∀ j, ObjectFamily (v j)) :
    (z.sub w a).partialApply x (i := j) ⟨⟨i, m⟩, p⟩ =
      ((w i).partialApply x p).seq (z.partialApply (fun k => (w k).evaluate x) m) := by
  let s := (w i).partialApply x p
  let t := z.partialApply (fun k => (w k).evaluate x) m
  let r : Unit → Operation (unaryInput (v j)) (u i) := fun _ => s.atInput _ ()
  have ar : DisjointUses r := fun {_ _ _} _ _ => rfl
  apply Unary.atInput_injective (unaryInput (v j)) ()
  have k : (t.atInput (unaryInput (u i)) ()).sub r ar = (s.seq t).atInput _ () :=
    (Unary.sub_atInput () _ _ ar).trans (Unary.post_atInput () _ _)
  rw [← k]
  unfold t
  let y := fun k => (w k).evaluate x
  rw [atInput_partialApply, atInput_partialApply, partialOperation, partialOperation,
    sub_sub _ _ _ _ _ (disjointUses_sub₀ w a _ _),
    sub_sub _ _ _ _ _ (disjointUses_sub₀ _ (disjointUses_variableSpecialization y i) _ ar)]
  apply sub_congr₀
  intro l
  obtain rfl|ne := eq_or_ne l i
  · rw [variableSpecialization_self, var_sub]
    exact ((w _).atInput_partialApply x p).symm
  · rw [variableSpecialization_of_ne _ ne, null_sub₀]
    exact (w l).null_partialOperation x (fun q => ne (a q p))

end Operation

end

end OAI.Geometry.Skein.SpatialAlgebra

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
open EnhancedSewing Index OAI.CategoryTheory.DG

variable {h : PhaseMode} {U : Signatures h} {T : Decorations U}

structure UnaryTest (T : Decorations U) where
  passes {P Q : Topology.Prism} (a : Color T P) {b : Color T Q} (r : Q ⟶ P)
    (s : Unary (a.pull r) b) : Prop
  step {P Q : Topology.Prism} (a : Color T P) (r : Q ⟶ P) :
    passes a r (.id _)
  seq {P Q R : Topology.Prism} {a : Color T P} {b : Color T Q} {c : Color T R}
    {r : Q ⟶ P} {u : R ⟶ Q} {s : Unary (a.pull r) b} {t : Unary (b.pull u) c} :
    passes a r s → passes b u t → passes a (u ≫ r) ((s.pull u).seq t)
  catchStep {P Q R : Topology.Prism} {a : Color T P} {b : Color T Q}
    {r : Q ⟶ P} {s : Unary (a.pull r) b} (u : R ⟶ Q) :
    passes a (u ≫ r) (s.pull u) → passes a r s

namespace UnaryTest

variable {P Q : Topology.Prism} {a b : Color T P} (C : UnaryTest T)

def OnUnary (s : Unary a b) : Prop := C.passes a (𝟙 P) s

lemma good_of_onUnary {a : Color T P} {b : Color T Q}
    (r : Q ⟶ P) (s : Unary (a.pull r) b) (h : C.OnUnary s) :
    C.passes a r s := by
  have e := C.seq (C.step a r) (show C.passes (a.pull r) (𝟙 _) s from h)
  rw [Unary.pull_id, Unary.id_seq] at e
  exact e

lemma onUnary_id (a : Color T P) : C.OnUnary (.id a) :=
  C.step a _

lemma onUnary_seq {c : Color T P} {s : Unary a b} {t : Unary b c}
    (hs : C.OnUnary s) (ht : C.OnUnary t) :
    C.OnUnary (s.seq t) :=
  C.seq hs ht

lemma onUnary_pointwise (s : Unary a b) (u : Q ⟶ P) (h : C.OnUnary (s.pull u)) : C.OnUnary s :=
  C.catchStep u (C.good_of_onUnary _ _ h)

variable {I J : Type} [Finite I] [Finite J] {u : I → Color T P} {v : J → Color T P}

def OnOperations (z : Operation u b) : Prop :=
  ∀ (x : ∀ i, ObjectFamily (u i)) {i : I} (m : i ∈ z.used), C.OnUnary (z.partialApply x m)

lemma onOperations_var (i : I) : C.OnOperations (.var u i) := by
  intro x _ m
  cases Set.mem_singleton_iff.mp m
  rw [Operation.partialApply_var]
  exact C.onUnary_id _

lemma onOperations_sub {z : Operation u b} {w : ∀ i, Operation v (u i)} {d : DisjointUses w}
    (hz : C.OnOperations z) (hw : ∀ i, C.OnOperations (w i)) :
    C.OnOperations (z.sub w d) := by
  rintro x j ⟨⟨i, m⟩, p⟩
  rw [z.partialApply_sub w d m p]
  exact C.onUnary_seq (hw i x p) (hz _ m)

lemma onOperations_shift (r : I → J) (hr : Function.Injective r)
    {z : Operation (fun i => v (r i)) b} (h : C.OnOperations z) :
    C.OnOperations (z.shift v r hr) :=
  C.onOperations_sub h (fun _ => C.onOperations_var _)

variable {x y z : Index T}

def partialUnary (f : x ⟶ y) (n : ObjectTuple x) (j : y.Pos) {i : x.Pos}
    (m : i ∈ (operations f j).used) :
    Unary ((x.colors i).pull f.base.unop) (y.colors j) :=
  (operations f j).partialApply (fun l => (n l).pull _) m

lemma partialUnary_comp (f : x ⟶ y) (g : y ⟶ z) (n : ObjectTuple x)
    {k : z.Pos} {j : y.Pos} (m : j ∈ (operations g k).used) {i : x.Pos} (p : i ∈
        (operations f j).used) :
    partialUnary (f ≫ g) n k (i := i) ⟨⟨j, m⟩, p⟩ =
      ((partialUnary f n j p).pull g.base.unop).seq (partialUnary g (actOnObjects f n) k m) := by
  unfold partialUnary
  rw [Operation.partialApply_pull]
  exact (operations g k).partialApply_sub (fun l => (operations f l).pull g.base.unop)
    (disjointUses f) m p _

def OnArrows (f : x ⟶ y) : Prop :=
  ∀ (n : ObjectTuple x) (j : y.Pos) {i : x.Pos} (m : i ∈ (operations f j).used),
    C.passes (x.colors i) f.base.unop (partialUnary f n j m)

lemma onArrows_of_onOperations (f : x ⟶ y) (h : ∀ j, C.OnOperations (operations f j)) :
    C.OnArrows f :=
  fun _ j _ m => C.good_of_onUnary _ _ (h j _ m)

lemma onArrows_id (x : Index T) : C.OnArrows (𝟙 x) :=
  C.onArrows_of_onOperations _ (fun _ => C.onOperations_var _)

lemma onArrows_comp {f : x ⟶ y} {g : y ⟶ z} (hf : C.OnArrows f) (hg : C.OnArrows g) :
    C.OnArrows (f ≫ g) := by
  rintro n k i ⟨⟨j, m⟩, p⟩
  rw [partialUnary_comp f g n m p]
  exact C.seq (hf n j p) (hg _ k m)

def ReflectsTest (t : Unary a b) : Prop :=
  ∀ {R} (c : Color T R) (r : P ⟶ R) (s : Unary (c.pull r) a),
    C.passes c r (s.seq t) → C.passes c r s

lemma catch_id (a : Color T P) : C.ReflectsTest (.id a) := by
  intro R c r s h
  rwa [Unary.seq_id] at h

lemma onArrows_cancel (f : x ⟶ y) (g : y ⟶ z) (hg : Active g)
    (h : ∀ (n : ObjectTuple y) (k : z.Pos) {j : y.Pos} (m : j ∈ (operations g k).used),
      C.ReflectsTest (partialUnary g n k m))
    (d : C.OnArrows (f ≫ g)) : C.OnArrows f := by
  intro n j i p
  obtain ⟨k, m⟩ := (active_iff g).mp hg j
  have e := d n k (i := i) ⟨⟨j, m⟩, p⟩
  rw [partialUnary_comp f g n m p] at e
  exact C.catchStep g.base.unop (h (actOnObjects f n) k m _ _ _ e)

lemma onUnary_toArrow {s : Unary a b} (n : ObjectFamily a) (h : C.OnArrows s.toArrow) :
    C.OnUnary s := by
  have e := h n.singleton 0 (Unary.mem_atInput (u := (singleton a).colors) 0 s)
  change C.OnUnary ((s.atInput (singleton a).colors 0).partialApply _ _) at e
  rwa [Operation.partialApply_atInput] at e

end UnaryTest

end

end OAI.Geometry.Skein.SpatialAlgebra
