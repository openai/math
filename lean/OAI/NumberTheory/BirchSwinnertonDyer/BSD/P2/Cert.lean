module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Prolong
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProjectiveOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.GInv
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plan
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Reflection
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.Tactic.Abel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Widen.Dyad

@[expose] public section
noncomputable section

/-!
# Passage: Coefficient extension property, including at echo
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open SharedCat


namespace Bonus

variable {I P S P' S' W W' : Type} [Finite I]
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
variable [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
variable [AddCommGroup P'] [PartialOrder P'] [IsOrderedAddMonoid P'] [Apart P']
variable [AddCommGroup S'] [PartialOrder S'] [IsOrderedAddMonoid S'] [Apart S'] [Nulls S'] [SeamFlip S']
variable [AddCommGroup W'] [PartialOrder W'] [Mass P' W'] [Mass S' W']
variable [Edges S] [Edges S'] [GuardSite P S] [GuardSite P' S'] [Triangles S] [Triangles S']

structure Travel (φ : GeoMap P S P' S') (B : Bonus P S) (C : Bonus P' S') : Prop where
  site : PreservesSite φ.pole φ.seam
  apart : φ.PreservesApart
  covers {p q s} : B.covers p q s → C.covers (φ.pole p) (φ.pole q) (φ.seam s)
  side {s p q} : B.side s p q → C.side (φ.seam s) (φ.pole p) (φ.pole q)

variable {φ : GeoMap P S P' S'} {B : Bonus P S} {C : Bonus P' S'}

namespace Travel
variable (h : Travel φ B C)
include h

omit h in
lemma extra {I P S P' S' W W' : Type} [Finite I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
    [AddCommGroup P'] [PartialOrder P'] [IsOrderedAddMonoid P'] [Apart P']
    [AddCommGroup S'] [PartialOrder S'] [IsOrderedAddMonoid S'] [Apart S'] [Nulls S'] [SeamFlip S']
    [AddCommGroup W'] [PartialOrder W'] [Mass P' W'] [Mass S' W']
    [Edges S] [Edges S'] [GuardSite P S] [GuardSite P' S'] [Triangles S] [Triangles S']
    {φ : GeoMap P S P' S'} {B : Bonus P S} {C : Bonus P' S'} (h : Travel φ B C) :
    φ.PreservesRules (I := I) B.Extra C.Extra := by
  intro _ _ _ t
  cases t with
  | covers n e s => simp; exact .covers n (h.site.edge e) (h.covers s)
  | side n e s => simp; exact .side n (h.site.edge e) (h.side s)

lemma rule : φ.PreservesRules (I := I) B.Rule C.Rule :=
  fun _ _ _ => Or.imp (fun t => φ.preservesFrameRule h.site t) (fun t => h.extra t)

lemma compact : φ.PreservesRules (I := I) B.Compact C.Compact :=
  fun _ _ _ => Or.imp (fun t => φ.preservesCompactRule h.site t) (fun t => h.extra t)

end Travel
end Bonus

namespace Widen
open Log

-- uniform hypotheses on widening fields

universe u
open Twist Port Filter
open scoped List
attribute [local instance] Abelian.hasFiniteBiproducts

variable {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
variable [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
  [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
variable {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
variable {r : P} {hr : 0 ≤ mass r}
variable {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
  [∀ j, Abelian (C j)] [∀ j, Length (C j)]
variable {I ι : Type} [Finite I]
variable {S : Seed L M hr C}

variable {w : Port S I ι}

namespace Port

lemma prolongsQ (w : Port S I ι) : Prolongs.{u} w w.Q := by
  exact w.prolongs_impl

lemma echo_reflect (w : Port S I ι) : ReflectsGInv w.echo :=
  Log.Complete.reflectsGInv S.sound.complete w.closed w.b

variable (w)

abbrev jump : GeoMap w.poles w.seams w.bump.poles w.bump.seams :=
  GeoMap.reindex P Seam _ w.bump_lin

lemma jump_travel : Bonus.Travel w.jump w.bonus w.bump.bonus :=
  ⟨.reindex (hr := w.bump_lin) ..,fun _ _ h _ => h _,fun h _ => h _,fun h _ => h _⟩

lemma eval_travel {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)] {I ι : Type} [Finite I]
    {S : Seed L M hr C} (w : Port S I ι)
    (x : ι) :
    Bonus.Travel (GeoMap.eval P Seam w.u x) w.bonus S.B :=
  ⟨.eval ..,fun _ _ h => h x,fun h => h x,fun h => h x⟩

lemma const_travel {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)] {I ι : Type} [Finite I]
    {S : Seed L M hr C} (w : Port S I ι) :
    Bonus.Travel (GeoMap.const P Seam w.u) S.B w.bonus :=
  ⟨.const ..,fun _ _ h _ => h,fun h _ => h,fun h _ => h⟩

def greenJump : GreenTwist I w.poles w.seams ⥤ GreenTwist I w.bump.poles w.bump.seams :=
  Monotone.functor (f := fun d => ⟨_, d.prop.reindex _ w.bump_lin⟩)
    (fun _ _ h => w.jump.twistHom.monotone' h)

def pull {B : Type*} [Category* B] [Abelian B]
    {F : w.bump.Cat ⥤ B} (p : Prolong w.bump F) : Prolong w (w.expand ⋙ F) where
  X := (w.jump.tmap I).functor ⋙ p.X
  frame := p.frame.precomp_zero _ w.jump_travel.apart w.jump_travel.compact
  id := Functor.isoWhiskerLeft w.greenJump p.id

lemma prolongsEcho : Prolongs.{u} w w.echo := by
  intro F G _ _ f epi
  obtain ⟨o⟩ := w.bump.prolongsQ f epi
  exact ⟨⟨w.pull o.left,w.pull o.right,
    Functor.whiskerLeft (w.jump.tmap I).functor o.map,
    fun d => o.epi (d.reindex _ w.bump_lin),
    fun d => o.comm (d.reindex _ w.bump_lin)⟩⟩

lemma echo_exists (F : w.bump.Near ⥤ AddCommGrpCat.{u}) [F.Additive] :
    Nonempty (Prolong w (w.echo ⋙ F)) :=
  ⟨(w.prolongsEcho (𝟙 F) (fun _ => inferInstance)).some.left⟩

end Port
end Widen
end BSD.P2

/-!
# Tight: Split intersections of summands
-/

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open SharedCat

namespace Widen
open Log

universe v

variable {C D : Type*} [Category.{v} C] [Category* D] [Preadditive C] [Preadditive D]
variable {A X Y : C} {p q r : A ⟶ A}

/-- The idempotent p expresses a tight (split) meet of the idempotents
q and r. This algebraic criterion ensures the meet property (image
intersection) after any additive functor. It also works without the
idempotence assumption, giving the universal simultaneous-fixed equation. -/
structure Tight (p q r : A ⟶ A) : Prop where
  left : p ≫ q = p
  right : p ≫ r = p
  span : ∃ x y, 𝟙 _ - p = (x - q ≫ x) + (y - r ≫ y)

namespace Tight
variable (h : Tight p q r)
include h

lemma fixed {a : X ⟶ A} (hq : a ≫ q = a) (hr : a ≫ r = a) :
    a ≫ p = a := by
  obtain ⟨x,y,e⟩ := h.span
  symm
  rw [← sub_eq_zero]
  nth_rw 1 [← comp_id a]
  rw [← comp_sub, e,
    comp_add, comp_sub, ← assoc a, hq, sub_self, zero_add, comp_sub, ← assoc a, hr,
    sub_self]

lemma idem : p ≫ p = p := h.fixed h.left h.right

lemma range {a : X ⟶ A} (hq : q ≫ q = q) (hr : r ≫ r = r) :
    RangeLE a p ↔ RangeLE a q ∧ RangeLE a r :=
  ⟨fun ha => ⟨ha.trans (.of_idem h.left), ha.trans (.of_idem h.right)⟩,
   fun ⟨l,s⟩ => .of_idem (h.fixed (l.idem hq) (s.idem hr))⟩

lemma switch {s : A ⟶ A} (hs : s ≫ s = s) (e : SameRange p s) :
    Tight s q r := by
  obtain ⟨t,ht⟩ := e.2
  obtain ⟨x,y,g⟩ := h.span
  refine ⟨by rw [← ht, assoc, h.left], by rw [← ht, assoc, h.right],
    x ≫ (𝟙 _ - s), y ≫ (𝟙 _ - s), ?_⟩
  rw [← assoc, ← assoc r, ← sub_comp, ← sub_comp, ← add_comp, ← g,
    sub_comp, id_comp, comp_sub, comp_id, e.1.idem hs, sub_self, sub_zero]

lemma push {B : D} (m : (A ⟶ A) → (B ⟶ B))
    (add : ∀ x y, m (x+y) = m x + m y)
    (comp : ∀ x y, m (x ≫ y) = m x ≫ m y) :
    Tight (m p) (m q) (m r) := by
  obtain ⟨x,y,e⟩ := h.span
  have sub (a b) : m (a-b) = m a - m b := by rw [eq_sub_iff_add_eq, ← add, sub_add_cancel]
  refine ⟨by rw [← comp, h.left], by rw [← comp, h.right], 𝟙 _ - m (𝟙 A) + m x, m y, ?_⟩
  rw [comp_add, comp_sub, comp_id, ← comp, comp_id, sub_self, zero_add, add_sub_assoc,
    add_assoc, ← comp, ← comp, ← sub, ← sub, ← add, ← e, sub]
  abel

lemma map (F : C ⥤ D) [F.Additive] : Tight (F.map p) (F.map q) (F.map r) :=
  h.push _ (fun _ _ => F.map_add) F.map_comp

end Tight

lemma exists_of_ginv (hq : q ≫ q = q) (i : HasGInv (q ≫ (𝟙 _ - r))) :
    ∃ p, Tight p q r := by
  let f := q ≫ (𝟙 _ - r)
  obtain ⟨g, hg : f ≫ _ = f⟩ := i
  refine ⟨q - f ≫ g ≫ q, ?_, ?_, 𝟙 _ - (𝟙 _ - r) ≫ g ≫ q, g ≫ q, ?_⟩
  · rw [sub_comp, hq, assoc, assoc g, hq]
  · symm
    rw [← sub_eq_zero]
    nth_rw 1 [← comp_id (q - _)]
    rw [← comp_sub, sub_comp, assoc, assoc g, hg, sub_self]
  · rw [comp_sub, comp_id, ← assoc q, sub_comp, id_comp]
    unfold f
    abel

omit [Preadditive C] in
private lemma kernel_exact {F G : C ⥤ AddCommGrpCat.{v}} (f : F ⟶ G)
    (x : C) (a : G.obj x) (h : ((cokernel.π f).app x) a = 0) :
    ∃ b, (f.app x) b = a := by
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition _)
  have e : S.Exact := S.exact_of_g_is_cokernel (cokernelIsCokernel _)
  exact (ShortComplex.ab_exact_iff _).mp (e.map ((evaluation _ _).obj x)) a h

/-- Yoneda test for tight meet existence, via g-inverse. -/
lemma ginv_of_epi_lifts (q r : A ⟶ A) (hq : q ≫ q = q)
    (hl : ∀ (F G : C ⥤ AddCommGrpCat.{v}) [F.Additive] [G.Additive] (π : F ⟶ G),
      (∀ x, Epi (π.app x)) → ∀ b : G.obj A,
        G.map q b = b → G.map r b = b →
        ∃ a, F.map q a = a ∧ F.map r a = a ∧ (π.app A) a = b) :
    HasGInv (q ≫ (𝟙 _ - r)) := by
  let f := q ≫ (𝟙 _ - r)
  let F := preadditiveCoyoneda.obj (.op A)
  let t : F ⟶ F := preadditiveCoyoneda.map f.op
  let G := cokernel t
  let π : F ⟶ G := cokernel.π t
  have epi (x) : Epi (π.app x) := by unfold π; infer_instance
  have : G.Additive := by
    constructor
    intro X Y u v
    rw [← cancel_epi (π.app X), comp_add, ← π.naturality, ← π.naturality,
      ← π.naturality, F.map_add, add_comp]
  have z : (π.app A) f = 0 := by
    have e : t.app A ≫ π.app A = 0 := NatTrans.congr_app (cokernel.condition t) A
    have ht : (t.app A) (𝟙 A) = f := comp_id f
    rw [← ht, ← AddCommGrpCat.comp_apply, e]
    rfl
  obtain ⟨p,pq,pr,hp⟩ := hl F G π epi ((π.app A) q)
    (by rw [← π.naturality_apply, show F.map q q = q from hq])
    (by
      rw [← π.naturality_apply]
      symm
      rw [← sub_eq_zero, ← map_sub]
      convert z using 2
      change q - q ≫ r = f
      rw [show f = _ from comp_sub .., comp_id])
  change A ⟶ A at p
  change p ≫ q = p at pq
  change p ≫ r = p at pr
  obtain ⟨g,hg⟩ := kernel_exact t A (q - p)
    ((map_sub (π.app A).hom q p).trans (sub_eq_zero.mpr hp.symm))
  change f ≫ g = q - p at hg
  exact ⟨g,by
    rw [← assoc, hg, ← assoc, sub_comp, hq, pq, sub_comp, comp_sub p, comp_id, pr,
      sub_self, sub_zero]⟩

end Widen
end BSD.P2

/-!
# Cert: Separated intersection certificates
-/

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open SharedCat


namespace Twist

variable {I P S : Type*}
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S]
  [Apart S] [Nulls S] [SeamFlip S]

/-- A fork of increases from two separated additions on a pair.
Degenerate case included for ease of cutting down to windows. -/
inductive Twig (D : Twist I P S) : Twist I P S → Twist I P S → Prop
  | refl : Twig D D D
  | pair {i j : I} (h : i ≠ j) (a b : Cut S) (s : Separated a.val b.val) :
      Twig D (D + Twist.pair i j a.val) (D + Twist.pair i j b.val)

variable {D E F : Twist I P S}

namespace Twig
variable (t : Twig D E F)
include t

lemma le₁ : D ≤ E := by
  cases t with
  | refl => exact le_rfl
  | pair h a b => exact le_add_of_nonneg_right (pair_nonneg _ _ a.2)

lemma le₂ : D ≤ F := by
  cases t with
  | refl => exact le_rfl
  | pair h a b => exact le_add_of_nonneg_right (pair_nonneg _ _ b.2)

variable {A : Type*}

omit t in
lemma inflate {I P S : Type*} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S]
    [Apart S] [Nulls S] [SeamFlip S] {D E F : Twist I P S} (t : Twig D E F)
    {A : Type*}
    (r : P) (k : I ↪ A) :
    Twig (D.inflate r k) (E.inflate r k) (F.inflate r k) := by
  cases t with
  | refl => exact .refl
  | pair h a b s =>
    simp only [inflate_add,extend_pair]
    exact .pair (k.injective.ne h) _ _ s

omit t in
lemma restrict {I P S : Type*} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S]
    [Apart S] [Nulls S] [SeamFlip S] {D E F : Twist I P S} (t : Twig D E F)
    {A : Type*}
    (k : A ↪ I) : Twig (D.restrict k) (E.restrict k) (F.restrict k) := by
  cases t with
  | refl => exact .refl
  | @pair i j h a b s =>
    rw [restrict_add, restrict_add]
    by_cases ij : i ∈ Set.range k ∧ j ∈ Set.range k
    · rcases ij with ⟨⟨_,rfl⟩,_,rfl⟩
      rw [restrict_pair, restrict_pair]
      exact .pair (ne_of_apply_ne k h) _ _ s
    · rw [restrict_pair_outside _ _ (not_and_or.mp ij),
        restrict_pair_outside _ _ (not_and_or.mp ij), add_zero]
      exact .refl

variable (r : P) (X : Twist I P S)

omit t in
lemma boxplus_right {I P S : Type*} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S]
    [Apart S] [Nulls S] [SeamFlip S]
    {D E F : Twist I P S} (t : Twig D E F) (r : P) (X : Twist I P S) :
    Twig (D.boxplus r X) (E.boxplus r X) (F.boxplus r X) := by
  have w (Y) : (D+Y).boxplus r X = D.boxplus r X + Y := by
    unfold boxplus; abel
  cases t with
  | refl => exact .refl
  | pair h a b s => rw [w,w]; exact .pair h a b s

lemma boxplus_left :
    Twig (X.boxplus r D) (X.boxplus r E) (X.boxplus r F) := by
  rw [boxplus_comm, boxplus_comm _ X, boxplus_comm _ X]
  exact t.boxplus_right ..

variable {ι : Type} [Controls P] [Controls S] [ControlsFlip S]

omit t in
lemma const {I P S : Type*} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S]
    [Apart S] [Nulls S] [SeamFlip S] {D E F : Twist I P S} (t : Twig D E F)
    {ι : Type} [Controls P] [Controls S] [ControlsFlip S]
    (u : ι → ℝ) : Twig (D.const u) (E.const u) (F.const u) := by
  cases t with
  | refl => exact .refl
  | pair h a b s =>
    rcases s with ⟨x,nx,y,ny,i,j,z⟩
    simp only [const_add,const_pair]
    exact .pair h ⟨_,fun _ => a.2⟩ ⟨_,fun _ => b.2⟩
      ⟨Ctrl.const u x,fun _ => nx, Ctrl.const u y, fun _ => ny, fun _ => i,
        fun _ => j, fun _ => z⟩

omit t in
lemma eval {I P S : Type*} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S]
    [Apart S] [Nulls S] [SeamFlip S]
    {ι : Type} [Controls P] [Controls S] [ControlsFlip S]
    {u : ι → ℝ} {Y Z T : Twist I (Ctrl u P) (Ctrl u S)}
    (s : Twig Y Z T) (x : ι) : Twig (Y.eval x) (Z.eval x) (T.eval x) := by
  cases s with
  | refl => exact .refl
  | pair h a b s =>
    rcases s with ⟨_,n,_,m,i,j,z⟩
    simp only [eval_add,eval_pair]
    exact .pair h ⟨_,a.2 x⟩ ⟨_,b.2 x⟩ ⟨_,n x, _,m x,i x,j x,z x⟩

end Twig
end Twist

namespace Widen
open Log Twist

section

variable {I P S : Type*}
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S]
  [Apart S] [Nulls S] [SeamFlip S]

variable {C : Type*} [Category* C] [Preadditive C] {X : C}
variable (G : Twist I P S → Prop) (U : Twist I P S)
  (Leaf : ∀ D : Twist I P S, D ≤ U → (X ⟶ X) → Prop)

inductive Cert : Twist I P S → (X ⟶ X) → Prop
  | leaf {D p} : G D → p ≫ p = p → (i : D ≤ U) → Leaf D i p → Cert D p
  | join {D E F p q r} : G D → Twig D E F → Tight p q r →
      Cert E q → Cert F r → Cert D p

variable {G U Leaf} {D : Twist I P S} {p : X ⟶ X}
namespace Cert
variable (h : Cert G U Leaf D p)
include h

lemma le : D ≤ U := by
  induction h with
  | leaf _ _ i => exact i
  | join _ t _ _ _ i => exact t.le₁.trans i

omit h in
lemma good {I P S : Type*} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S]
    [Apart S] [Nulls S] [SeamFlip S]
    {C : Type*} [Category* C] [Preadditive C] {X : C}
    {G : Twist I P S → Prop} {U : Twist I P S}
    {Leaf : ∀ D : Twist I P S, D ≤ U → (X ⟶ X) → Prop}
    {D : Twist I P S} {p : X ⟶ X} (h : Cert G U Leaf D p) :
    G D := by cases h <;> assumption

omit h in
lemma idem {I P S : Type*} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S]
    [Apart S] [Nulls S] [SeamFlip S]
    {C : Type*} [Category* C] [Preadditive C] {X : C}
    {G : Twist I P S → Prop} {U : Twist I P S}
    {Leaf : ∀ D : Twist I P S, D ≤ U → (X ⟶ X) → Prop}
    {D : Twist I P S} {p : X ⟶ X} (h : Cert G U Leaf D p) :
    p ≫ p = p := by
  cases h with
  | leaf _ e => exact e
  | join _ _ t => exact t.idem

lemma switch {q} (e : q ≫ q = q) (s : SameRange p q)
    (w : Leaf D h.le p → Leaf D h.le q) :
    Cert G U Leaf D q := by
  cases h with
  | leaf d _ i l => exact .leaf d e i (w l)
  | join d t m l r => exact .join d t (m.switch e s) l r

end Cert
end
end Widen
namespace Widen
open Log

-- uniform hypotheses on widening fields

universe u
open Twist Port Filter
open scoped List
attribute [local instance] Abelian.hasFiniteBiproducts

variable {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
variable [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
  [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
variable {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
variable {r : P} {hr : 0 ≤ mass r}
variable {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
  [∀ j, Abelian (C j)] [∀ j, Length (C j)]
variable {I ι : Type} [Finite I]
variable {S : Seed L M hr C}

variable {w : Port S I ι}

namespace Seed

abbrev RawLeaf (S : Seed L M hr C) {U} (u : (WideNullLayout A Seam hr).Good U)
    (D) (i : D ≤ U) (p : S.W.raw u ⟶ S.W.raw u) : Prop :=
  ∃ d, SameRange (S.W.rawMap d u i) p

abbrev RawCert (S : Seed L M hr C) {U} (u : (WideNullLayout A Seam hr).Good U) :=
  Cert (WideLayout A Seam hr).Good U (S.RawLeaf u)

variable {s : Set A}

abbrev HereLeaf (S : Seed L M hr C) {U} (u : (WideNullLayout A Seam hr).On s U)
    (D) (i : D ≤ U) (p : S.W.here u ⟶ S.W.here u) : Prop :=
  ∃ d, SameRange (S.W.hereMap d u i) p

abbrev HereCert (S : Seed L M hr C) {U} (u : (WideNullLayout A Seam hr).On s U) :=
  Cert ((WideLayout A Seam hr).On s) U (S.HereLeaf u)

lemma raw_cert {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)] {S : Seed L M hr C} {s : Set A}
    {D U} {u : (WideNullLayout A Seam hr).On s U} {p}
    (h : S.HereCert u D p) : S.RawCert u.good D p.raw := by
  let F := RawOver.forget (M s)
  induction h with
  | leaf d e i l =>
    obtain ⟨a,h⟩ := l
    refine .leaf d.good ?_ i ⟨a.good, h.map F⟩
    exact (F.map_comp _ _).symm.trans (congrArg F.map e)
  | join d t m _ _ i j => exact .join d.good t (m.map F) i j

end Seed

namespace Port
variable (w)

abbrev Leaf {U : w.twists} (u : U.Green) (D : w.twists) (i : D ≤ U)
    (p : w.green.sec u ⟶ w.green.sec u) : Prop :=
  ∃ d, SameRange (w.green.inc d u i) p

abbrev Assay {U : w.twists} (u : U.Green) :=
  Cert Twist.Wide U (w.Leaf u)

abbrev out (D : w.twists) (x : ι) := (D.eval x).inflate r (w.k x)

lemma out_mono {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)] {I ι : Type} [Finite I]
    {S : Seed L M hr C} (w : Port S I ι) :
    Monotone w.out :=
  fun _ _ h x => inflate_mono _ _ (le_iff_eval.mp h x)

abbrev names (x) := Set.range (w.k x)

lemma wideFits {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)] {I ι : Type} [Finite I]
    {S : Seed L M hr C} (w : Port S I ι)
    {D : w.twists} (d : D.Wide) :
    (WideLayout A Seam hr).Fits w.b w.names (w.out D) :=
  d.fits_wide w.k hr

lemma greenFits {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)] {I ι : Type} [Finite I]
    {S : Seed L M hr C} (w : Port S I ι)
    {D : w.twists} (d : D.Green) :
    (WideNullLayout A Seam hr).Fits w.b w.names (w.out D) :=
  d.fits w.k hr

variable {s : Set A} {D U : w.twists} {u : U.Green}

abbrev examine (x : ι) (k : w.names x ⊆ s) : w.Cat ⥤ RawOver (M s) :=
  VP.evalOver x ⋙ RawOver.enlarge (M.mono k)

lemma cert_here {p} (h : w.Assay u D p) (x) (k : w.names x ⊆ s) :
    S.HereCert (((w.greenFits u).on x).enlarge k) (w.out D x)
      ((w.examine x k).map p) := by
  let F := w.examine x k
  induction h with
  | leaf d e i l =>
    obtain ⟨a,h⟩ := l
    exact .leaf (((w.wideFits d).on x).enlarge k)
      ((F.map_comp _ _).symm.trans (congrArg F.map e))
      (w.out_mono i x) ⟨((w.greenFits a).on x).enlarge k, h.map F⟩
  | join d t m _ _ i j =>
    exact .join (((w.wideFits d).on x).enlarge k) ((t.eval x).inflate _ _)
      (m.map F) i j

lemma cert_raw {p} (h : w.Assay u D p) (x) :
    S.RawCert ((w.greenFits u).good x) (w.out D x) (p.raw x) :=
  S.raw_cert (w.cert_here h x .rfl)

end Port
end Widen
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
