import OAI.CategoryTheory.DG.SubstitutionSystem
import OAI.Geometry.Skein.Cylinder.BoundaryPrisms

/-!
Ordered input rectangles specify the placement and spacing of cylinders. Substitution and reversal
preserve composability.
-/

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

open OAI.CategoryTheory.DG _root_.CategoryTheory

inductive Mode
  | unspaced | spaced
  deriving DecidableEq

structure RectPrism (P : Topology.Prism) (X Y : Manifold.Collars.OrientedManifold 2) where
  placementPrism : PlacementPrism P X Y
  height : CouponArray.Height P

section
variable {P Q : Topology.Prism} {U V Y : Manifold.Collars.OrientedManifold 2}

namespace RectPrism

def refl (P : Topology.Prism) (U : Manifold.Collars.OrientedManifold 2) : RectPrism P U U :=
  ⟨.refl .., 1⟩

def seq (a : RectPrism P U V) (b : RectPrism P V Y) : RectPrism P U Y :=
  ⟨a.placementPrism.seq b.placementPrism, b.height * a.height⟩

def pull (a : RectPrism P U Y) (r : Q ⟶ P) : RectPrism Q U Y :=
  ⟨a.placementPrism.pull r, a.height.pull r⟩

def rev (a : RectPrism P U Y) : RectPrism P U Y :=
  ⟨a.placementPrism, flipHeight a.height⟩

def erase (a : RectPrism P U Y) : RectPrism P U Y := ⟨a.placementPrism, 1⟩

theorem ext {a b : RectPrism P U Y} (r : a.placementPrism = b.placementPrism)
    (h : a.height = b.height) :
    a = b := by cases a; cases b; congr

theorem seq_refl (a : RectPrism P U Y) : a.seq (refl ..) = a :=
  ext rfl (one_mul _)

theorem refl_seq (a : RectPrism P U Y) : (refl ..).seq a = a :=
  ext rfl (mul_one _)

theorem seq_assoc {Z} (a : RectPrism P U V) (b : RectPrism P V Y) (c : RectPrism P Y Z) :
    (a.seq b).seq c = a.seq (b.seq c) :=
  ext rfl (mul_assoc ..).symm

theorem rev_rev (a : RectPrism P U Y) : a.rev.rev = a :=
  ext rfl (flipHeight_flip _)

theorem rev_refl : (refl P U).rev = refl P U :=
  ext rfl flipHeight_one

theorem rev_seq (a : RectPrism P U V) (b : RectPrism P V Y) :
    (a.seq b).rev = a.rev.seq b.rev :=
  ext rfl (flipHeight_mul ..)

theorem erase_seq (a : RectPrism P U V) (b : RectPrism P V Y) :
    (a.seq b).erase = a.erase.seq b.erase :=
  ext rfl (one_mul _).symm

end RectPrism
end

structure InputRect (P : Topology.Prism) {ι : Type} (X : ι → Manifold.Collars.OrientedManifold 2)
    (Y : Manifold.Collars.OrientedManifold 2) where
  i : ι
  box : RectPrism P (X i) Y

namespace InputRect
variable {ι κ η : Type} {P Q : Topology.Prism} {X : ι → Manifold.Collars.OrientedManifold 2}
  {Z : κ → Manifold.Collars.OrientedManifold 2}
  {U V Y : Manifold.Collars.OrientedManifold 2} {h : PhaseMode} {m : Mode}

def arg {P : Topology.Prism} (X : ι → Manifold.Collars.OrientedManifold 2) (i : ι) :
    InputRect P X (X i) :=
  ⟨i, .refl ..⟩

def post (b : RectPrism P U V) (t : InputRect P X U) : InputRect P X V :=
  ⟨t.i, t.box.seq b⟩

def pre (X : ι → Manifold.Collars.OrientedManifold 2) (r : κ → ι) (t : InputRect P (X ∘ r) Y) :
    InputRect P X Y :=
  ⟨r t.i, t.box⟩

def pull (r : Q ⟶ P) (t : InputRect P X Y) : InputRect Q X Y := ⟨t.i, t.box.pull r⟩

def rev (t : InputRect P X Y) : InputRect P X Y := ⟨t.i, t.box.rev⟩

def erase (t : InputRect P X Y) : InputRect P X Y := ⟨t.i, t.box.erase⟩

theorem post_refl (t : InputRect P X Y) : post (.refl ..) t = t :=
  congrArg (mk t.i) t.box.seq_refl

theorem post_arg (i : ι) (b : RectPrism P (X i) Y) : post b (arg X i) = ⟨i, b⟩ :=
  congrArg (mk i) b.refl_seq

theorem post_post (c : RectPrism P V Y) (b : RectPrism P U V) (t : InputRect P X U) :
    post c (post b t) = post (b.seq c) t :=
  congrArg (mk t.i) (t.box.seq_assoc ..)

theorem rev_rev (t : InputRect P X Y) : rev (rev t) = t :=
  congrArg (mk t.i) t.box.rev_rev

theorem pre_injective (r : κ → ι) (hr : Injective r) :
    Injective (pre (P := P) (Y := Y) X r) := by
  rintro ⟨j, b⟩ ⟨j', b'⟩ e
  obtain rfl : j = j' := hr (congrArg i e)
  cases e
  rfl

def endpointFamily (a : ∀ i, EndpointFamily h (X i) P) (t : InputRect P X Y) :
    EndpointFamily h Y P :=
  t.box.placementPrism.endpointFamily (a t.i)

def boundaryPrism (a : ∀ i, BoundaryPrism h (X i) P) (t : InputRect P X Y) : BoundaryPrism h Y P :=
  t.box.placementPrism.boundaryPrism (a t.i)

theorem endpointFamily_post (a : ∀ i, EndpointFamily h (X i) P) (b : RectPrism P U Y)
    (t : InputRect P X U) :
    endpointFamily a (post b t) = b.placementPrism.endpointFamily (endpointFamily a t) :=
  PlacementPrism.endpointFamily_seq ..

theorem boundaryPrism_post (a : ∀ i, BoundaryPrism h (X i) P) (b : RectPrism P U Y)
    (t : InputRect P X U) :
    boundaryPrism a (post b t) = b.placementPrism.boundaryPrism (boundaryPrism a t) :=
  PlacementPrism.boundaryPrism_seq ..

theorem endpointFamily_arg (a : ∀ i, EndpointFamily h (X i) P) (i : ι) :
    endpointFamily a (arg X i) = a i :=
  PlacementPrism.endpointFamily_refl _

theorem boundaryPrism_arg (a : ∀ i, BoundaryPrism h (X i) P) (i : ι) :
    boundaryPrism a (arg X i) = a i :=
  PlacementPrism.boundaryPrism_refl _

def order (l : List (InputRect P X Y)) : List ι := l.map i

def used (l : List (InputRect P X Y)) : Set ι := {j | j ∈ order l}

theorem used_arg (i : ι) : used [(arg X i : InputRect P X _)] = {i} := by
  ext; simp [used, order, arg]

theorem mem_used (l : List (InputRect P X Y)) (j : ι) :
    j ∈ used l ↔ ∃ t ∈ l, t.i = j := List.mem_map

structure Fit (m : Mode) (l : List (InputRect P X Y)) : Prop where
  distinct : (order l).Nodup
  spaced : m = .spaced → l.Pairwise (fun t u => CouponArray.away t.box.height u.box.height)
  unspaced : m = .unspaced → ∀ t ∈ l, t.box.height = 1

theorem Fit.arg (i : ι) : Fit m [(arg X i : InputRect P X _)] :=
  ⟨by simp [order], fun _ => by simp, fun _ _ hm => by cases List.mem_singleton.mp hm; rfl⟩

def expand (f : ∀ i, List (InputRect P Z (X i))) (t : InputRect P X Y) : List (InputRect P Z Y) :=
  (f t.i).map (post t.box)

def sub (l : List (InputRect P X Y)) (f : ∀ i, List (InputRect P Z (X i))) :
    List (InputRect P Z Y) :=
  l.flatMap (expand f)

theorem order_sub (l : List (InputRect P X Y)) (f : ∀ i, List (InputRect P Z (X i))) :
    order (sub l f) = (order l).flatMap (fun i => order (f i)) := by
  simp only [order, sub, List.map_flatMap, expand, List.map_map, List.flatMap_map]
  rfl

theorem used_sub (l : List (InputRect P X Y)) (f : ∀ i, List (InputRect P Z (X i))) :
    used (sub l f) = {j | ∃ i ∈ used l, j ∈ used (f i)} := by
  ext j
  rw [used, order_sub]
  exact List.mem_flatMap

theorem arg_sub (i : ι) (f : ∀ i, List (InputRect P Z (X i))) :
    sub [arg X i] f = f i := by
  simp [sub, expand, arg, show post (.refl P (X i)) = (id : InputRect P Z _ → _) from
    funext post_refl]

theorem sub_pre (r : κ → ι) (l : List (InputRect P (X ∘ r) Y)) :
    sub l (fun j => [arg X (r j)]) = l.map (pre X r) := by
  delta sub expand
  simp only [List.map_cons, List.map_nil, post_arg]
  exact ComposableAlong.extendedDecoration_singleton l (pre X r)

theorem sub_args (l : List (InputRect P X Y)) : sub l (fun i => [arg X i]) = l :=
  (sub_pre (X := X) id l).trans (List.map_id l)

theorem sub_sub {W : η → Manifold.Collars.OrientedManifold 2} (l : List (InputRect P X Y))
    (f : ∀ i, List (InputRect P Z (X i))) (g : ∀ j, List (InputRect P W (Z j))) :
    sub (sub l f) g = sub l (fun i => sub (f i) g) := by
  delta sub expand
  simp only [List.flatMap_assoc, List.map_flatMap, List.flatMap_map,
    List.map_map, Function.comp_def, post_post]
  rfl

theorem focused (l : List (InputRect P X Y)) (r : κ → ι) (hr : Injective r)
    (hu : used l ⊆ range r) :
    ∃! m, List.map (pre X r) m = l := by

  induction l with
  | nil => exact ⟨[],rfl,fun _ e => List.map_eq_nil_iff.mp e⟩
  | cons t l ih =>
    obtain ⟨i, b⟩ := t
    obtain ⟨j, rfl⟩ := hu (show i ∈ _ from List.mem_cons_self)
    obtain ⟨m, e, un⟩ := ih (fun _ h => hu (List.mem_cons_of_mem _ h))
    refine ⟨⟨j, b⟩ :: m, congrArg _ e, ?_⟩
    rintro (_ | ⟨a,m'⟩) he
    · cases he
    rw [List.map_cons, List.cons.injEq] at he
    exact List.cons.injEq .. |>.mpr ⟨pre_injective _ hr he.1, un _ he.2⟩

theorem Fit.of_pre {r : κ → ι} {l : List (InputRect P (X ∘ r) Y)}
    (h : Fit m (l.map (pre X r))) : Fit m l := by
  refine ⟨?_, fun e => by have p := List.pairwise_map.mp (h.spaced e); exact p,
    fun e t ht => h.unspaced e _ (List.mem_map_of_mem ht)⟩
  apply List.Nodup.of_map r
  have := h.distinct
  rw [order, List.map_map] at this ⊢
  exact this

theorem Fit.sub {l : List (InputRect P X Y)} {f : ∀ i, List (InputRect P Z (X i))}
    (h : Fit m l) (hf : ∀ i, Fit m (f i))
    (hs : DisjointSupports fun i => used (f i)) :
    Fit m (sub l f) := by
  constructor
  · rw [order_sub, List.nodup_flatMap]
    refine ⟨fun i _ => (hf i).distinct, ?_⟩
    refine List.Pairwise.imp ?_ h.distinct
    intro i j ne k h1 h2
    exact ne (hs h1 h2)
  · intro e
    rw [InputRect.sub, List.pairwise_flatMap]
    refine ⟨fun t _ => List.pairwise_map.mpr ?_, List.Pairwise.imp ?_ (h.spaced e)⟩
    · exact List.Pairwise.imp (CouponArray.Separation.away_after _) ((hf _).spaced e)
    · intro t u htu a ha b hb
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hb
      exact CouponArray.Separation.away_before _ _ htu
  · intro e a ha
    obtain ⟨t, ht, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    change t.box.height * b.box.height = 1
    rw [h.unspaced e _ ht, (hf _).unspaced e _ hb, one_mul]

theorem order_pull (l : List (InputRect P X Y)) (r : Q ⟶ P) :
    order (l.map (pull r)) = order l := List.map_map

theorem Fit.pull {l : List (InputRect P X Y)} (h : Fit m l) (r : Q ⟶ P) :
    Fit m (l.map (pull r)) := by
  constructor
  · rw [order_pull]; exact h.distinct
  · intro e; rw [List.pairwise_map]
    exact List.Pairwise.imp (fun hh _ => hh _) (h.spaced e)
  · intro e t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact congrArg (CouponArray.PlacementFamily.pull · r) (h.unspaced e _ hu)

theorem pull_sub (l : List (InputRect P X Y)) (f : ∀ i, List (InputRect P Z (X i))) (r : Q ⟶ P) :
    (sub l f).map (pull r) = sub (l.map (pull r)) (fun i => (f i).map (pull r)) := by
  delta sub expand
  simp only [List.map_flatMap, List.map_map, List.flatMap_map]
  rfl

theorem order_erase (l : List (InputRect P X Y)) :
    order (l.map erase) = order l := List.map_map

theorem Fit.erase {l : List (InputRect P X Y)} (h : Fit m l) : Fit .unspaced (l.map erase) := by
  constructor
  · rw [order_erase]; exact h.distinct
  · intro e; cases e
  · intro _ t ht
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
    rfl

theorem erase_post (b : RectPrism P U Y) (t : InputRect P X U) :
    erase (post b t) = post b.erase (erase t) :=
  congrArg (mk t.i) (t.box.erase_seq b)

theorem erase_sub (l : List (InputRect P X Y)) (f : ∀ i, List (InputRect P Z (X i))) :
    (sub l f).map erase = sub (l.map erase) (fun i => (f i).map erase) := by
  delta sub expand
  simp only [List.map_flatMap, List.map_map, Function.comp_def, List.flatMap_map, erase_post]
  rfl

def turn (l : List (InputRect P X Y)) : List (InputRect P X Y) :=
  l.reverse.map rev

theorem order_turn (l : List (InputRect P X Y)) :
    order (turn l) = (order l).reverse := by
  rw [turn, order, List.map_map, List.map_reverse]
  rfl

theorem turn_turn (l : List (InputRect P X Y)) : turn (turn l) = l := by
  rw [turn, turn, ← List.map_reverse, List.reverse_reverse, List.map_map]
  rw [show rev ∘ rev = (id : InputRect P X Y → _) from funext rev_rev, List.map_id]

theorem Fit.turn {l : List (InputRect P X Y)} (h : Fit m l) : Fit m (turn l) := by
  constructor
  · rw [order_turn, List.nodup_reverse]
    exact h.distinct
  · intro e; rw [InputRect.turn, List.pairwise_map, List.pairwise_reverse]
    exact List.Pairwise.imp (fun hh => flipHeight_away hh) (h.spaced e)
  · intro e t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact (congrArg flipHeight (h.unspaced e _ (List.mem_reverse.mp hu))).trans flipHeight_one

theorem rev_post (b : RectPrism P U Y) (t : InputRect P X U) :
    rev (post b t) = post b.rev (rev t) :=
  congrArg (mk t.i) (t.box.rev_seq b)

theorem rev_arg (i : ι) : rev (arg X i : InputRect P X _) = arg X i :=
  congrArg (mk i) RectPrism.rev_refl

theorem turn_sub (l : List (InputRect P X Y)) (f : ∀ i, List (InputRect P Z (X i))) :
    turn (sub l f) = sub (turn l) (fun i => turn (f i)) := by
  delta turn sub expand
  simp only [List.reverse_flatMap, List.map_flatMap, ← List.map_reverse, List.map_map,
    List.flatMap_map, Function.comp_def, rev_post]
  rfl

theorem composableAlong_sub {l : List (InputRect P X Y)}
    {a b : EndpointFamily h Y P} {s t : ∀ i, EndpointFamily h (X i) P}
    {s' t' : ∀ j, EndpointFamily h (Z j) P}
    (hw : ComposableAlong (endpointFamily s) (endpointFamily t) a l b) (f : ∀ i,
        List (InputRect P Z (X i)))
    (hf : ∀ i, ComposableAlong (endpointFamily s') (endpointFamily t') (s i) (f i) (t i)) :
    ComposableAlong (endpointFamily s') (endpointFamily t') a (sub l f) b :=
  hw.extendedDecorationMap id (expand f) (fun u _ =>
    (hf u.i).map u.box.placementPrism.endpointFamily (post _) (fun v _ => endpointFamily_post s' _ v) (fun v _ => endpointFamily_post t' _ v))

end InputRect

end

end OAI.Geometry.Skein.Cylinder
