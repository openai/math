module
import OAI.NumberTheory.BSD.C02.Win.Push
public import OAI.NumberTheory.BSD.C02.Win.Laws

noncomputable section
open OAI.NumberTheory.HeckeWeil G

namespace OAI.NumberTheory.BSD.C02.Win.Box

/-!
## Regular calculus for valid boxes

To realize an algebra satisfying the universal identities we first
transfer a small number of laws of positive primitive logic to this
algebra. This section does that transfer by an HSP-style cover.
-/

namespace Valid

section transfer

structure Test (B : Box.{1}) where
  V : Type 1
  [add : AddCommGroup V]
  [modQ : Module ℚ V]
  val : ∀ I, B I → Submodule ℚ (I → V)

attribute [instance] Test.add Test.modQ

variable {B : Box.{1}}

abbrev Test.space (t : Test B) := subspaces t.V
abbrev family (B : Box.{1}) := pi (Test.space (B := B))

lemma family_full : (family B).AxisFull :=
  full_pi _ fun t => full_subspaces t.V

def substB (B : Box.{1}) (I) (x : B I) : family B I :=
  fun t => t.val I x

def syn (B : Box.{1}) : Rel B (family B) where
  r {I} x u := ∃ t : Term B.L I,
    B.eval (fun _ => id) t = x ∧ (family B).eval (substB B) t = u
  bot _ := ⟨.bot, by rw [eval], by rw [eval]⟩
  top _ := ⟨.top, by rw [eval], by rw [eval]⟩
  inf := by
    rintro I x y u v ⟨s, rfl, rfl⟩ ⟨t, rfl, rfl⟩
    exact ⟨.inf s t, by rw [eval], by rw [eval]⟩
  sup := by
    rintro I x y u v ⟨s, rfl, rfl⟩ ⟨t, rfl, rfl⟩
    exact ⟨.sup s t, by rw [eval], by rw [eval]⟩
  mix := by
    rintro I g x u ⟨s, rfl, rfl⟩
    exact ⟨.mix I g s, by rw [eval], by rw [eval]⟩
  perm := by
    rintro I J e x u ⟨s, rfl, rfl⟩
    exact ⟨.perm I J e s, by rw [eval], by rw [eval]⟩
  slice := by
    rintro I J i x u ⟨s, rfl, rfl⟩
    exact ⟨.slice I J i s, by rw [eval], by rw [eval]⟩
  block := by
    intro I J x u hx
    choose t h k using hx
    exact ⟨.block I J t, by rw [eval]; exact congrArg _ (funext h),
      by rw [eval]; exact congrArg _ (funext k)⟩

lemma vr {I} (x : B I) : (syn B).r x (substB B I x) :=
  ⟨.var x, by rw [eval]; rfl, by rw [eval]⟩

lemma covers (h : B.Valid) : (syn B).Covers where
  lift x := ⟨_, vr x⟩
  eq := by
    rintro I x y u ⟨s, rfl, rfl⟩ ⟨t, rfl, e⟩
    refine h s t ?_ _
    intro V _ _ v
    let p := proj Test.space (⟨V, v⟩ : Test B)
    have d := congrArg (p I) e.symm
    rw [p.map_eval family_full (inj_subspaces V),
      p.map_eval family_full (inj_subspaces V)] at d
    exact d

variable {I J : Slots}

lemma mp (M : Matrix J I ℚ) {x u} (hx : (syn B).r x u) :
    (syn B).r (B.push I J M x) (fun t => (u t).map (act t.V M)) := by
  have e : (family B).push I J M u = (fun t => (u t).map (act t.V M)) :=
    funext fun t =>
      ((proj _ t).map_push family_full (inj_subspaces t.V) I J M u).trans
        (push_subspaces ..)
  rw [← e]
  exact (syn B).push I J M hx

lemma mc (M : Matrix J I ℚ) {x u} (hx : (syn B).r x u) :
    (syn B).r (B.pull I J M x) (fun t => (u t).comap (act t.V M)) := by
  have e : (family B).pull I J M u = (fun t => (u t).comap (act t.V M)) :=
    funext fun t =>
      ((proj _ t).map_pull family_full (inj_subspaces t.V) I J M u).trans
        (pull_subspaces ..)
  rw [← e]
  exact (syn B).pull I J M hx

lemma vr_le {x y : B I} (h : x ≤ y) :
    ∃ u v, (syn B).r x u ∧ (syn B).r y v ∧ u ≤ v :=
  by
    have hx := (syn B).inf (vr x) (vr y)
    rw [inf_eq_left.mpr h] at hx
    exact ⟨_, _, hx, vr y, inf_le_right⟩

end transfer

variable {B : Box.{1}} (h : B.Valid) {I J K : Slots}
include h

lemma full : B.AxisFull := by
  intro I J i z hz
  have e := h.covers.eq_of_eq
    ((syn B).axis I J i ((syn B).slice I J i (vr z)))
    ((syn B).inf (vr z) ((syn B).axis I J i ((syn B).top J)))
    (family_full.axis_slice ..)
  exact ⟨_, e.trans (inf_eq_left.mpr hz)⟩

lemma push_mono (M : Matrix J I ℚ) : Monotone (B.push I J M) := by
  intro x y e
  obtain ⟨_, _, hx, hy, d⟩ := vr_le e
  exact h.covers.le (mp M hx) (mp M hy) fun t => Submodule.map_mono (d t)

lemma pull_mono (M : Matrix J I ℚ) : Monotone (B.pull I J M) := by
  intro x y e
  obtain ⟨_, _, hx, hy, d⟩ := vr_le e
  exact h.covers.le (mc M hx) (mc M hy) fun t => Submodule.comap_mono (d t)

lemma gc (M : Matrix J I ℚ) : GaloisConnection (B.push I J M) (B.pull I J M) :=
  fun x y =>
    ⟨fun e => le_trans
      (h.covers.le (vr x) (mc M (mp M (vr x))) fun _ =>
        Submodule.map_le_iff_le_comap.mp le_rfl)
      (h.pull_mono M e),
     fun e => (h.push_mono M e).trans
       (h.covers.le (mp M (mc M (vr y))) (vr y) fun _ =>
         Submodule.map_le_iff_le_comap.mpr le_rfl)⟩

lemma push_zero (J : Slots) (x : B I) :
    B.push I J 0 x = ⊥ := by
  apply le_bot_iff.mp
  refine h.covers.le (mp _ (vr x)) ((syn B).bot J) ?_
  rintro t _ ⟨_, _, rfl⟩
  exact act_zero _

lemma push_one [DecidableEq I] (x : B I) :
    B.push I I 1 x = x := by
  refine h.covers.eq_of_eq (mp _ (vr x)) (vr x) (funext fun t => ?_)
  rw [show act t.V (1 : Matrix I I ℚ) = LinearMap.id from LinearMap.ext act_one,
    Submodule.map_id]

lemma push_mul (M : Matrix K J ℚ) (N : Matrix J I ℚ) (x : B I) :
    B.push I K (M * N) x = B.push J K M (B.push I J N x) :=
  h.covers.eq_of_eq (mp _ (vr x)) (mp M (mp N (vr x)))
    (funext fun _ => by rw [act_mul', Submodule.map_comp])

lemma push_add_le (M N : Matrix J I ℚ) (x : B I) :
    B.push I J (M + N) x ≤ B.push I J M x ⊔ B.push I J N x := by
  refine h.covers.le (mp _ (vr x)) ((syn B).sup (mp M (vr x)) (mp N (vr x))) ?_
  rintro t _ ⟨v, hv, rfl⟩
  rw [act_add]
  exact Submodule.add_mem_sup ⟨_, hv, rfl⟩ ⟨_, hv, rfl⟩

lemma push_smul_le (c : ℚ) (M : Matrix J I ℚ) (x : B I) :
    B.push I J (c • M) x ≤ B.push I J M x := by
  refine h.covers.le (mp _ (vr x)) (mp _ (vr x)) ?_
  rintro t _ ⟨v, hv, rfl⟩
  rw [act_smul]
  exact Submodule.smul_mem _ _ ⟨_, hv, rfl⟩

lemma mix_eq (g : I.GLQ) (x : B I) :
    B.mix I g x = B.push I I (mat I g) x :=
  h.covers.eq_of_eq ((syn B).mix I g (vr x)) (mp _ (vr x)) rfl

lemma perm_eq (e : I ≃ J) (x : B I) :
    B.perm I J e x = B.push I J (sel e.symm) x := by
  refine h.covers.eq_of_eq ((syn B).perm I J e (vr x)) (mp _ (vr x)) (funext fun t => ?_)
  rw [show act t.V (sel e.symm) =
      (LinearEquiv.piCongrLeft' ℚ (fun _ => t.V) e).toLinearMap from
    LinearMap.ext (act_sel e.symm)]

lemma block_mono : Monotone (B.block I J) := by
  intro x y e
  choose u v hx hy d using fun i => vr_le (e i)
  refine h.covers.le ((syn B).block I J hx) ((syn B).block I J hy) ?_
  intro t z hz i hi
  exact d i t (hz i hi)

abbrev coord (I J : Slots) (i : I) : Matrix J (I.prod J) ℚ :=
  sel (i, ·)

lemma le_block (z : B (I.prod J)) (x : I → B J) :
    z ≤ B.block I J x ↔ ∀ i, B.push _ _ (coord I J i) z ≤ x i := by
  constructor
  · intro e i
    refine (h.push_mono _ e).trans ?_
    refine h.covers.le (mp _ ((syn B).block I J fun j => vr (x j))) (vr (x i)) ?_
    rintro t _ ⟨v, hv, rfl⟩
    rw [coord, act_sel]
    exact hv i trivial
  · intro e
    refine le_trans ?_ (h.block_mono e)
    refine h.covers.le (vr z) ((syn B).block I J fun i => mp (coord I J i) (vr z)) ?_
    intro t v hv i _
    exact ⟨_, hv, act_sel _ _⟩

lemma block_bot (I J : Slots) :
    B.block I J (fun _ => ⊥) = ⊥ := by
  apply le_bot_iff.mp
  refine h.covers.le ((syn B).block I J fun _ => (syn B).bot J) ((syn B).bot _) ?_
  intro t v hv
  exact Submodule.mem_bot _ |>.mpr (funext fun p =>
    congrFun (Submodule.mem_bot _ |>.mp (hv p.1 trivial)) p.2)

abbrev O : Slots := .of Unit

abbrev row (I : Slots) (i : I) : Matrix O I ℚ :=
  sel fun _ => i

lemma le_bot (x : B I) :
    x ≤ ⊥ ↔ ∀ i, B.push _ _ (row I i) x ≤ ⊥ := by
  classical
  constructor
  · intro e i
    rw [le_bot_iff.mp e, (h.gc _).l_bot]
  · intro e
    let M : Matrix (I.prod O) I ℚ := sel Prod.fst
    let N : Matrix I (I.prod O) ℚ := sel (·, ())
    have em : B.push _ _ M x ≤ ⊥ := by
      rw [← h.block_bot I O, h.le_block]
      intro i
      rw [← h.push_mul, coord, sel_mul_sel]
      exact e i
    have nm : N * M = 1 := (sel_mul_sel _ _).trans sel_id
    have ex := h.push_mono N em
    rwa [← h.push_mul, nm, h.push_one, (h.gc _).l_bot] at ex

/-- Freely adjoin variables witnessing a join membership.
This uses an unconditional identity (the `≤` direction suffices):
if we impose in addition y₁ ∈ Y₁ and M x − y₁ ∈ Y₂, then the projection
onto the original variables amounts exactly to imposing M x ∈ Y₁ ⊔ Y₂. -/
lemma extend (M : Matrix J I ℚ) (x : B I) (y z : B J)
    (e : B.push _ _ M x ≤ y ⊔ z) :
    ∃ (K : Slots) (w : B K) (P : Matrix I K ℚ) (Q : Matrix J K ℚ),
      B.push _ _ P w = x ∧ B.push _ _ Q w ≤ y ∧ B.push _ _ (M * P - Q) w ≤ z := by
  let K := Slots.of (I ⊕ J)
  let P : Matrix I K ℚ := sel Sum.inl
  let Q : Matrix J K ℚ := sel Sum.inr
  let R := M * P - Q
  let w := B.pull _ _ P x ⊓ (B.pull _ _ Q y ⊓ B.pull _ _ R z)
  refine ⟨K, w, P, Q, le_antisymm ((h.gc _ _ _).mpr inf_le_left) ?_,
    (h.gc _ _ _).mpr (inf_le_right.trans inf_le_left),
    (h.gc _ _ _).mpr (inf_le_right.trans inf_le_right)⟩
  refine (le_inf le_rfl ((h.gc _ _ _).mp e)).trans ?_
  refine h.covers.le
    ((syn B).inf (vr x) (mc M ((syn B).sup (vr y) (vr z))))
    (mp P ((syn B).inf (mc P (vr x)) ((syn B).inf (mc Q (vr y)) (mc R (vr z))))) ?_
  intro t v hv
  have hx : v ∈ t.val I x := hv.1
  have hm : act t.V M v ∈ t.val J y ⊔ t.val J z := hv.2
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hm
  let u : K → t.V := Sum.elim v a
  have hp : act t.V P u = v := act_sel _ _
  have hq : act t.V Q u = a := act_sel _ _
  have hr : act t.V R u = b := by
    rw [act_sub, act_mul, hp, hq, ← hab, add_sub_cancel_left]
  rw [← hp] at hx
  rw [← hq] at ha
  rw [← hr] at hb
  exact ⟨u, ⟨hx, ha, hb⟩, hp⟩

end Valid

/-! ## The refinement forest and its sections -/

namespace Forest

open Valid Filter

variable (B : Box.{1})

structure Ctx where
  I : Slots
  pred : B I

variable {B}

/-- Refinement with a surjective projection onto the original predicate. -/
structure Edge (X : Ctx B) where
  y : Ctx B
  mat : Matrix X.I y.I ℚ
  onto : B.push _ _ mat y.pred = X.pred

inductive Path : Ctx B → Type 1
  | root (X : Ctx B) : Path X
  | step {X} (p : Path X) (e : Edge X) : Path e.y

variable (B)

/-- Node in the refinement forest (roots are indexed by all predicates). -/
structure Node where
  X : Ctx B
  path : Path X

variable {B}

abbrev Node.child (n : Node B) (e : Edge n.X) : Node B :=
  ⟨_, n.path.step e⟩

def step (n m : Node B) : Prop := ∃ e, m = n.child e

abbrev Below (n m : Node B) := Relation.ReflTransGen step n m

variable (B)

/-- "On a dense open set". -/
def dense : Filter (Node B) where
  sets := {s | ∀ n, ∃ m, Below n m ∧ ∀ p, Below m p → p ∈ s}
  univ_sets n := ⟨n, .refl, fun _ _ => trivial⟩
  sets_of_superset h k n := by
    obtain ⟨m, hm, h'⟩ := h n
    exact ⟨m, hm, fun p hp => k (h' p hp)⟩
  inter_sets h k n := by
    obtain ⟨m, hm, h'⟩ := h n
    obtain ⟨p, hp, k'⟩ := k m
    exact ⟨p, hm.trans hp, fun q hq => ⟨h' q (hp.trans hq), k' q hq⟩⟩

variable {B}

lemma some_below {P : Node B → Prop} (h : ∀ᶠ n in dense B, P n) (n : Node B) :
    ∃ m, Below n m ∧ P m := by
  obtain ⟨m, hm, h'⟩ := h n
  exact ⟨m, hm, h' _ .refl⟩

lemma eventually_of_child {P : Node B → Prop}
    (stable : ∀ᶠ n in dense B, P n → ∀ e, P (n.child e))
    (localize : ∀ᶠ n in dense B, ∃ e, P (n.child e)) :
    ∀ᶠ n in dense B, P n := by
  intro n
  obtain ⟨m, hm, h⟩ := (stable.and localize) n
  obtain ⟨e, he⟩ := (h m .refl).2
  have b : Below m (m.child e) := .single ⟨_, rfl⟩
  refine ⟨_, hm.trans b, ?_⟩
  intro p bp
  change P p
  induction bp with
  | refl => exact he
  | tail b' t ih =>
    obtain ⟨e', rfl⟩ := t
    exact (h _ (b.trans b')).1 ih e'

section raw

variable (B)

abbrev Raw (I : Slots) := (n : Node B) → Matrix I n.X.I ℚ

variable {B} {I J : Slots}

def Coherent (A : Raw B I) : Prop :=
  ∀ᶠ n in dense B, ∀ e, A (n.child e) = A n * e.mat

def recursion
    (r : ∀ X : Ctx B, Matrix I X.I ℚ)
    (s : ∀ (n : Node B) (e : Edge n.X), Matrix I n.X.I ℚ → Matrix I e.y.I ℚ) :
    ∀ {X : Ctx B}, Path X → Matrix I X.I ℚ
  | _, .root X => r X
  | _, .step p e => s ⟨_, p⟩ e (recursion r s p)

lemma raw_rec
    (r : ∀ X : Ctx B, Matrix I X.I ℚ)
    (s : ∀ (n : Node B) (e : Edge n.X), Matrix I n.X.I ℚ → Matrix I e.y.I ℚ) :
    ∃ A : Raw B I,
      (∀ X, A ⟨_, .root X⟩ = r X) ∧
      (∀ n e, A (n.child e) = s n e (A n)) :=
  ⟨fun n => recursion r s n.path,
    fun _ => rfl,
    fun _ _ => rfl⟩

lemma coherent_of_local (P : ∀ (n : Node B), Matrix I n.X.I ℚ → Prop)
    (stable : ∀ᶠ n in dense B, ∀ M, P n M → ∀ e, P (n.child e) (M * e.mat))
    (loc : ∀ᶠ n in dense B, ∃ (e : Edge n.X) (M : Matrix I e.y.I ℚ), P (n.child e) M) :
    ∃ A : Raw B I, Coherent A ∧ ∀ᶠ n in dense B, P n (A n) := by
  classical
  let pick (n : Node B) (M) :=
    if P n M then M else if h : ∃ N, P n N then h.choose else M
  obtain ⟨A, _, stepA⟩ := raw_rec (fun _ => 0) (fun n e M => pick (n.child e) (M * e.mat))
  have eqn (n : Node B) (e) (h : P (n.child e) (A n * e.mat)) :
      A (n.child e) = A n * e.mat := (stepA _ _).trans (ite_eq_left h)
  have good : ∀ᶠ n in dense B, P n (A n) := by
    refine eventually_of_child (stable.mono ?_) (loc.mono ?_)
    · intro n s p e
      rw [eqn _ _ (s _ p e)]
      exact s _ p e
    · rintro n ⟨e, h⟩
      refine ⟨e, ?_⟩
      rw [stepA]
      unfold pick
      split
      · assumption
      · exact h.choose_spec
  exact ⟨A, (stable.and good).mono fun _ h e => eqn _ _ (h.1 _ h.2 e), good⟩

end raw

variable {I J K : Slots}

@[implicit_reducible] def sections (B : Box.{1}) (I : Slots) :
    Submodule ℚ (Raw B I) where
  carrier := { A | Coherent A }
  zero_mem' := by
    change Coherent (0 : Raw B I)
    unfold Coherent
    exact Eventually.of_forall fun _ e => (Matrix.zero_mul e.mat).symm
  add_mem' {A C} ha hc := by
    change Coherent A at ha
    change Coherent C at hc
    unfold Coherent at ha hc
    exact (ha.and hc).mono fun _ h e => by
      rw [Pi.add_apply, h.1 e, h.2 e, Pi.add_apply, Matrix.add_mul]
  smul_mem' c A ha := by
    change Coherent A at ha
    unfold Coherent at ha
    exact ha.mono fun _ h e => by
      rw [Pi.smul_apply, h e, Pi.smul_apply, Matrix.smul_mul]

lemma coherent (A : sections B I) :
    ∀ᶠ n in dense B, ∀ e, A.val (n.child e) = A.val n * e.mat :=
  A.property

def move (M : Matrix J I ℚ) (A : sections B I) : sections B J :=
  ⟨fun n => M * A.val n, (coherent A).mono fun _ h e => by
    dsimp only; rw [h e, Matrix.mul_assoc]⟩

lemma move_move (N : Matrix K J ℚ) (M : Matrix J I ℚ) (A : sections B I) :
    move N (move M A) = move (N * M) A :=
  Subtype.ext (funext fun _ => (Matrix.mul_assoc ..).symm)

variable (h : B.Valid)

def image (n : Node B) (M : Matrix I n.X.I ℚ) : B I :=
  B.push _ _ M n.X.pred

include h in
lemma image_child (n : Node B) (M : Matrix I n.X.I ℚ) (e : Edge n.X) :
    image (n.child e) (M * e.mat) = image n M :=
  (h.push_mul ..).trans (congrArg _ e.onto)

/-- Sections forced to satisfy x. -/
@[implicit_reducible] def sats (x : B I) : Submodule ℚ (sections B I) where
  carrier := { A | ∀ᶠ n in dense B, image n (A.val n) ≤ x }
  zero_mem' := by
    rw [Set.mem_ofPred_eq]
    refine Eventually.of_forall ?_
    intro n
    exact (h.push_zero _ _).trans_le bot_le
  add_mem' ha hc :=
    by
      rw [Set.mem_ofPred_eq] at *
      exact (ha.and hc).mono fun _ hx =>
        (h.push_add_le ..).trans (sup_le hx.1 hx.2)
  smul_mem' c A ha :=
    by
      rw [Set.mem_ofPred_eq] at *
      exact ha.mono fun _ hx => (h.push_smul_le ..).trans hx

lemma mem_sats (x : B I) (A) :
    A ∈ sats h x ↔ ∀ᶠ n in dense B, image n (A.val n) ≤ x := Iff.rfl

lemma sats_mono : Monotone (sats h (I:=I)) :=
  by
    intro x y e A ha
    rw [mem_sats] at *
    exact ha.mono fun _ hx => hx.trans e

lemma move_mem (M : Matrix J I ℚ) {x : B I} {A} (ha : A ∈ sats h x) :
    move M A ∈ sats h (B.push _ _ M x) :=
  by
    rw [mem_sats] at *
    exact ha.mono fun _ hx => (h.push_mul ..).trans_le (h.push_mono _ hx)

lemma sats_sup (x y : B I) : sats h (x ⊔ y) = sats h x ⊔ sats h y := by
  refine le_antisymm ?_ (sup_le (sats_mono h le_sup_left) (sats_mono h le_sup_right))
  intro A ha
  rw [mem_sats] at ha
  let P (n : Node B) (M) := image n M ≤ x ∧ image n (A.val n - M) ≤ y
  have stable : ∀ᶠ n in dense B, ∀ M, P n M → ∀ e, P (n.child e) (M * e.mat) := by
    refine (coherent A).mono ?_
    intro n c M hm e
    unfold P
    rw [c e, ← Matrix.sub_mul, image_child h, image_child h]
    exact hm
  have loc : ∀ᶠ n in dense B, ∃ e, ∃ M, P (n.child e) M := by
    refine ((coherent A).and ha).mono ?_
    rintro n ⟨c, hx⟩
    obtain ⟨_, w, π, M, hπ, h₁, h₂⟩ := h.extend _ _ _ _ hx
    let e : Edge n.X := ⟨⟨_, w⟩, π, hπ⟩
    refine ⟨e, M, h₁, ?_⟩
    rw [c e]
    exact h₂
  obtain ⟨C', hc, hp⟩ := coherent_of_local P stable loc
  let C : sections B I := ⟨C', hc⟩
  exact Submodule.mem_sup.mpr
    ⟨C, (mem_sats h _ _).mpr (hp.mono fun _ e => e.1),
      A - C, (mem_sats h _ _).mpr (hp.mono fun _ e => e.2), add_sub_cancel ..⟩

lemma reflect {x y : B I} (e : sats h x ≤ sats h y) : x ≤ y := by
  classical
  -- At each root choose a matrix mapping into x, onto x if possible.
  have root (X : Ctx B) :
      ∃ M, B.push X.I I M X.pred ≤ x ∧ (X = ⟨I, x⟩ → B.push X.I I M X.pred = x) := by
    by_cases he : X = ⟨I, x⟩
    · subst X
      exact ⟨1, (h.push_one x).le, fun _ => h.push_one x⟩
    · exact ⟨0, (h.push_zero _ _).trans_le bot_le, fun h' => (he h').elim⟩
  choose r hr using root
  obtain ⟨A, rA, sA⟩ := raw_rec r (fun _ f M => M * f.mat)
  let C : sections B I := ⟨A, by
    change Coherent A
    unfold Coherent
    exact Eventually.of_forall sA⟩
  have stepEq (n : Node B) (f : Edge n.X) :
      image (n.child f) (A (n.child f)) = image n (A n) := by
    rw [sA, image_child h]
  have hx (n : Node B) : image n (A n) ≤ x := by
    obtain ⟨X, p⟩ := n
    induction p with
    | root X =>
      rw [rA]
      exact (hr X).1
    | step p f ih => exact (stepEq ⟨_, p⟩ f).trans_le ih
  have hc := (mem_sats h y C).mp (e ((mem_sats h x C).mpr (Eventually.of_forall hx)))
  obtain ⟨n, b, hy⟩ := some_below hc ⟨_, .root ⟨I, x⟩⟩
  suffices image n (A n) = x from this.symm.trans_le hy
  clear hy
  induction b with
  | refl =>
    rw [rA]
    exact (hr _).2 rfl
  | tail _ t ih =>
    obtain ⟨f, rfl⟩ := t
    exact (stepEq _ f).trans ih

lemma sats_inf (x y : B I) : sats h (x ⊓ y) = sats h x ⊓ sats h y := by
  ext
  simp only [Submodule.mem_inf, mem_sats, le_inf_iff, eventually_and]

lemma sats_top : sats h (⊤ : B I) = ⊤ := by
  refine top_unique ?_
  exact fun _ _ => (mem_sats h _ _).mpr (Eventually.of_forall fun _ => le_top)

include h in
lemma image_move (M : Matrix J I ℚ) (A : sections B I) (n) :
    image n ((move M A).val n) = B.push _ _ M (image n (A.val n)) :=
  h.push_mul ..

lemma sats_block (A : sections B (I.prod J)) (x : I → B J) :
    A ∈ sats h (B.block I J x) ↔ ∀ i, move (coord I J i) A ∈ sats h (x i) := by
  simp only [mem_sats, image_move h, h.le_block, eventually_all]

lemma sats_bot (A : sections B I) :
    A ∈ sats h ⊥ ↔ ∀ i, move (row I i) A ∈ sats h ⊥ := by
  simp only [mem_sats, image_move h]
  rw [← eventually_all]
  exact eventually_congr (Eventually.of_forall fun _ => h.le_bot _)

abbrev V := (sections B O) ⧸ sats h ⊥

def run : sections B I →ₗ[ℚ] (I → V h) where
  toFun A i := (sats h ⊥).mkQ (move (row I i) A)
  map_add' A C := by
    ext i
    rw [Pi.add_apply, ← map_add]
    exact congrArg _ (Subtype.ext (funext fun _ => Matrix.mul_add ..))
  map_smul' c A := by
    ext i
    rw [Pi.smul_apply, RingHom.id_apply, ← map_smul]
    exact congrArg _ (Subtype.ext (funext fun n =>
      Matrix.mul_smul _ c (A.val n)))

lemma run_eq_zero (A : sections B I) :
    run h A = 0 ↔ A ∈ sats h ⊥ := by
  rw [sats_bot, funext_iff]
  exact forall_congr' fun _ => Submodule.Quotient.mk_eq_zero _

lemma run_surj : Function.Surjective (run h (I:=I)) := by
  intro v
  choose C hC using fun i => (sats h ⊥).mkQ_surjective (v i)
  let A : Raw B I := fun n => Matrix.of fun i => (C i).val n ()
  have c : Coherent A := by
    unfold Coherent
    refine (eventually_all.mpr fun i => coherent (C i)).mono ?_
    intro n hn e
    ext i j
    exact congrFun (congrFun (hn i e) ()) j
  refine ⟨⟨A, c⟩, funext fun i => Eq.trans ?_ (hC i)⟩
  refine congrArg (sats h ⊥).mkQ (Subtype.ext (funext fun n => ?_))
  ext
  exact sel_mul _ (A n) _ _

def port (J : Slots) (A : sections B I) :
    Matrix J I ℚ →ₗ[ℚ] sections B J where
  toFun M := move M A
  map_add' _ _ := Subtype.ext (funext fun _ => Matrix.add_mul ..)
  map_smul' c M := Subtype.ext (funext fun n => Matrix.smul_mul c M (A.val n))

lemma run_move (M : Matrix J I ℚ) (A : sections B I) :
    run h (move M A) = act (V h) M (run h A) := by
  classical
  funext j
  have e : row J j * M = ∑ i, M j i • row I i := by
    ext
    simp [row, sel_mul, Matrix.sum_apply, sel_apply]
  rw [act_apply]
  change (sats h ⊥).mkQ (move _ _) = _
  rw [move_move, e]
  change (sats h ⊥).mkQ (port O A (∑ i, M j i • row I i)) = _
  rw [map_sum, map_sum]
  simp_rw [map_smul]
  rfl

def model (x : B I) : Submodule ℚ (I → V h) :=
  (sats h x).map (run h)

lemma run_mem (x : B I) (A) :
    run h A ∈ model h x ↔ A ∈ sats h x := by
  constructor
  · rintro ⟨C, hc, e⟩
    have hv : A - C ∈ sats h ⊥ := by
      rw [← run_eq_zero, map_sub, e, sub_self]
    exact sub_add_cancel A C ▸ (sats h x).add_mem (sats_mono h bot_le hv) hc
  · exact fun ha => ⟨_, ha, rfl⟩

lemma model_change [DecidableEq I] [DecidableEq J]
    (M : Matrix J I ℚ) (N : Matrix I J ℚ) (mn : M * N = 1) (nm : N * M = 1)
    (x : B I) :
    model h (B.push _ _ M x) = (model h x).map (act (V h) M) := by
  ext
  constructor
  · rintro ⟨C, hc, rfl⟩
    have ha := move_mem h N hc
    rw [← h.push_mul, nm, h.push_one] at ha
    refine ⟨_, ⟨_, ha, rfl⟩, ?_⟩
    rw [run_move, ← act_mul, mn, act_one]
  · rintro ⟨_, ⟨A, ha, rfl⟩, rfl⟩
    exact ⟨_, move_mem h M ha, run_move ..⟩

set_option backward.isDefEq.respectTransparency false in
def hom : B.Hom (subspaces (V h)) where
  app _ := model h
  map_bot I := by
    ext v
    obtain ⟨A, rfl⟩ := run_surj h v
    rw [run_mem, Submodule.mem_bot, run_eq_zero]
  map_top I := by
    ext v
    obtain ⟨A, rfl⟩ := run_surj h v
    rw [run_mem, sats_top]
    exact iff_of_true Submodule.mem_top Submodule.mem_top
  map_inf I x y := by
    ext v
    obtain ⟨A, rfl⟩ := run_surj h v
    rw [Submodule.mem_inf, run_mem, run_mem, run_mem, sats_inf, Submodule.mem_inf]
  map_sup I x y := by
    rw [model, sats_sup, Submodule.map_sup]
    rfl
  map_mix I g x := by
    classical
    rw [h.mix_eq]
    exact model_change h _ _ (mat_mul_symm I g) (mat_symm_mul I g) x
  map_perm I J e x := by
    classical
    rw [h.perm_eq, model_change h _ (sel e)]
    · rw [show act (V h) (sel e.symm) =
          (LinearEquiv.piCongrLeft' ℚ (fun _ => V h) e).toLinearMap from
        LinearMap.ext (act_sel e.symm)]
    · rw [sel_mul_sel, Equiv.self_comp_symm, sel_id]
    · rw [sel_mul_sel, Equiv.symm_comp_self, sel_id]
  map_block I J x := by
    ext v
    obtain ⟨A, rfl⟩ := run_surj h v
    rw [run_mem, sats_block, mem_block]
    refine forall_congr' fun i => ?_
    rw [← run_mem, run_move, coord, act_sel]

def representation : B.Rep where
  V := V h
  enc := hom h
  inj I := by
    intro x y e
    change model h x = model h y at e
    have f : sats h x = sats h y := by
      ext
      rw [← run_mem, ← run_mem, e]
    exact le_antisymm (reflect h f.le) (reflect h f.ge)

end Forest

public theorem hsp_proof : HSP :=
  ⟨fun h => ⟨⟨Forest.representation h⟩, h.full⟩⟩

end OAI.NumberTheory.BSD.C02.Win.Box
