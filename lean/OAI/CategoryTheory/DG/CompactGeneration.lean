import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
A telescope of successive cofibers gives an induction principle for a family of compact generators.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits Preadditive

universe v v' u u'

/-- Exact pairs + suspension calculus. -/
class CofiberCalculus (C : Type u) [Category.{v} C] [Preadditive C] where
  /-- Exact pair (first two maps in a cofiber sequence). -/
  ExactPair : ∀ {x y z : C}, (x ⟶ y) → (y ⟶ z) → Prop

  susp : C ⥤ C
  [equivalence : susp.IsEquivalence]
  [additive : susp.Additive]
  zero {x y z : C} {f : x ⟶ y} {g : y ⟶ z}
    (h : ExactPair f g) : f ≫ g = 0
  left {x y z : C} {f : x ⟶ y} {g : y ⟶ z}
    (h : ExactPair f g) {w : C} (t : w ⟶ y)
    (ht : t ≫ g = 0) : ∃ s, s ≫ f = t
  right {x y z : C} {f : x ⟶ y} {g : y ⟶ z}
    (h : ExactPair f g) {w : C} (t : y ⟶ w)
    (ht : f ≫ t = 0) : ∃ s, g ≫ s = t
  cone {x y : C} (f : x ⟶ y) : ∃ (z : C) (g : y ⟶ z), ExactPair f g
  iso {x y z x' y' z' : C}
    {f : x ⟶ y} {g : y ⟶ z}
    {f' : x' ⟶ y'} {g' : y' ⟶ z'}
    (h : ExactPair f g)
    (a : x ≅ x') (b : y ≅ y') (c : z ≅ z')
    (hf : f ≫ b.hom = a.hom ≫ f') (hg : g ≫ c.hom = b.hom ≫ g') :
    ExactPair f' g'
  shift {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    ExactPair f g ↔ ExactPair (susp.map f) (susp.map g)
  rotate {x y z : C} {f : x ⟶ y} {g : y ⟶ z}
    (h : ExactPair f g) : ∃ t, ExactPair g t ∧ ExactPair t (susp.map f)

attribute [instance] CofiberCalculus.equivalence CofiberCalculus.additive

namespace CofiberCalculus

section Sum
variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D]
variable {I : Type}

def IsSum {x : I → C} {y : C} (a : ∀ i, x i ⟶ y) : Prop :=
  ∀ z : C, Function.Bijective (fun f : y ⟶ z => fun i => a i ≫ f)

namespace IsSum
variable {x : I → C} {y : C} {a : ∀ i, x i ⟶ y}

theorem hom_ext (h : IsSum a) {z : C} {f g : y ⟶ z}
    (e : ∀ i, a i ≫ f = a i ≫ g) : f = g :=
  (h _).injective (funext e)

theorem exists_desc (h : IsSum a) {z : C} (f : ∀ i, x i ⟶ z) :
    ∃ g, ∀ i, a i ≫ g = f i := by
  obtain ⟨g, hg⟩ := (h _).surjective f
  exact ⟨g, congrFun hg⟩

theorem mk
    (ext : ∀ {z : C} (f g : y ⟶ z), (∀ i, a i ≫ f = a i ≫ g) → f = g)
    (desc : ∀ {z : C} (f : ∀ i, x i ⟶ z), ∃ g, ∀ i, a i ≫ g = f i) :
    IsSum a := by
  intro z
  refine ⟨fun _ _ e => ext _ _ (congrFun e), fun f => ?_⟩
  obtain ⟨g, hg⟩ := desc f
  exact ⟨g, funext hg⟩

def isColimit (h : IsSum a) : IsColimit (Cofan.mk y a) :=
  Cofan.IsColimit.mk _ (fun s => (h.exists_desc s.inj).choose)
    (fun s => (h.exists_desc s.inj).choose_spec)
    (fun s _ e => h.hom_ext fun i => (e i).trans ((h.exists_desc s.inj).choose_spec i).symm)

theorem ofIsColimit {c : Cofan x} (h : IsColimit c) : IsSum c.inj :=
  mk (fun f g => Cofan.IsColimit.hom_ext h f g)
    (fun f => ⟨h.desc (Cofan.mk _ f), fun i => h.fac _ ⟨i⟩⟩)

theorem sigma (x : I → C) [HasCoproduct x] : IsSum (Sigma.ι x) :=
  ofIsColimit (colimit.isColimit _)

def iso {y' : C} {a' : ∀ i, x i ⟶ y'} (h : IsSum a) (h' : IsSum a') : y ≅ y' :=
  h.isColimit.coconePointUniqueUpToIso h'.isColimit

theorem ι_iso {y' : C} {a' : ∀ i, x i ⟶ y'} (h : IsSum a) (h' : IsSum a') (i) :
    a i ≫ (h.iso h').hom = a' i :=
  h.isColimit.fac _ ⟨i⟩

theorem of_iso {x' : I → C} {y' : C} {a' : ∀ i, x' i ⟶ y'}
    (h : IsSum a) (e : ∀ i, x i ≅ x' i) (d : y ≅ y')
    (w : ∀ i, a i ≫ d.hom = (e i).hom ≫ a' i) :
    IsSum a' := by
  apply mk
  · intro z f g eq
    rw [← cancel_epi d.hom]
    apply h.hom_ext
    intro i
    rw [← assoc, ← assoc, w, assoc, assoc, eq]
  · intro z f
    obtain ⟨g, hg⟩ := h.exists_desc (fun i => (e i).hom ≫ f i)
    refine ⟨d.inv ≫ g, fun i => ?_⟩
    rw [← cancel_epi (e i).hom, ← assoc, ← w, assoc, Iso.hom_inv_id_assoc, hg]

theorem map (h : IsSum a) (F : C ⥤ D)
    [PreservesColimit (Discrete.functor x) F] :
    IsSum (fun i => F.map (a i)) :=
  ofIsColimit (isColimitCofanMkObjOfIsColimit F x a h.isColimit)

end IsSum

def Sums (F : C ⥤ D) : Prop :=
  ∀ ⦃I : Type⦄ ⦃x : I → C⦄ ⦃y : C⦄ ⦃a : ∀ i, x i ⟶ y⦄,
    IsSum a → IsSum (fun i => F.map (a i))

theorem sums_of_preserves (F : C ⥤ D)
    [∀ I : Type, PreservesColimitsOfShape (Discrete I) F] : Sums F :=
  fun _ _ _ _ h => h.map F

end Sum

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {D : Type u'} [Category.{v'} D] [Preadditive D]

def Compact (p : C) : Prop :=
  ∀ ⦃I : Type⦄ ⦃x : I → C⦄ ⦃y : C⦄ ⦃a : ∀ i, x i ⟶ y⦄,
    IsSum a → ∀ f : p ⟶ y, ∃ (s : Finset I) (g : ∀ i, p ⟶ x i), f = ∑ i ∈ s, g i ≫ a i

theorem Compact.left {p : C} (hp : Compact p)
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [R.Additive] (hR : Sums R) : Compact (L.obj p) := by
  intro I x y a h f
  obtain ⟨s, g, eq⟩ := hp (hR h) (adj.homEquiv _ _ f)
  refine ⟨s, fun i => (adj.homEquiv _ _).symm (g i), ?_⟩
  apply (adj.homEquiv _ _).injective
  rw [eq, adj.homEquiv_unit, R.map_sum, comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← adj.homEquiv_unit, adj.homEquiv_naturality_right, Equiv.apply_symm_apply]

structure CompactGenerators {I : Type} (k : I → C) : Prop where
  compact (i : I) : Compact (k i)
  small (i : I) (x : C) : Small.{0} (k i ⟶ x)
  detect {x y : C} (f : x ⟶ y) :
    (∀ i : I, Function.Bijective (fun g : k i ⟶ x => g ≫ f)) → IsIso f

variable [CofiberCalculus C] [CofiberCalculus D]

/-- Functor takes exact pairs to exact pairs. -/
def Exact (F : C ⥤ D) : Prop :=
  ∀ ⦃x y z : C⦄ ⦃f : x ⟶ y⦄ ⦃g : y ⟶ z⦄, ExactPair f g → ExactPair (F.map f) (F.map g)

def CommutesSuspension (F : C ⥤ D) : Prop :=
  Nonempty (susp ⋙ F ≅ F ⋙ susp)

/-- Generator family closed under positive shifts. -/
def Suspends {I : Type} (k : I → C) : Prop :=
  ∀ i, ∃ j, Nonempty (susp.obj (k i) ≅ k j)

theorem Suspends.map {I : Type} {k : I → C} (h : Suspends k)
    {F : C ⥤ D} (hF : CommutesSuspension F) : Suspends (F.obj ∘ k) := by
  intro i
  obtain ⟨j, ⟨e⟩⟩ := h i
  obtain ⟨c⟩ := hF
  exact ⟨j, ⟨(c.app _).symm ≪≫ F.mapIso e⟩⟩

open Functor in
/-- Commutation passes to a left adjoint by conjugation. -/
theorem CommutesSuspension.left {L : C ⥤ D} {R : D ⥤ C}
    (h : CommutesSuspension R) (adj : L ⊣ R) : CommutesSuspension L := by
  obtain ⟨e⟩ := h
  let s := (susp (C := C)).asEquivalence
  let t := (susp (C := D)).asEquivalence
  exact ⟨(conjugateIsoEquiv (adj.comp t.toAdjunction)
    (s.toAdjunction.comp adj)).symm (calc
      t.inverse ⋙ R
      _ ≅ (t.inverse ⋙ R) ⋙ 𝟭 C := (Functor.rightUnitor _).symm
      _ ≅ (t.inverse ⋙ R) ⋙ s.functor ⋙ s.inverse := isoWhiskerLeft _ s.unitIso
      _ ≅ (t.inverse ⋙ R ⋙ s.functor) ⋙ s.inverse :=
        (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight (Functor.associator _ _ _) _
      _ ≅ (t.inverse ⋙ t.functor ⋙ R) ⋙ s.inverse :=
        isoWhiskerRight (isoWhiskerLeft t.inverse e.symm) s.inverse
      _ ≅ R ⋙ s.inverse := isoWhiskerRight ((Functor.associator _ _ _).symm ≪≫
        isoWhiskerRight t.counitIso R ≪≫ Functor.leftUnitor R) _)⟩

end CofiberCalculus

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits Preadditive

universe v v' u u'

namespace CofiberCalculus

variable {C : Type u} [Category.{v} C] [Preadditive C]

section
variable {I : Type} {x : I → C} {y : C} {a : ∀ i, x i ⟶ y}

/-- Chosen component projections of a coproduct. -/
structure Projections (a : ∀ i, x i ⟶ y) where
  p : ∀ i, y ⟶ x i
  self (i) : a i ≫ p i = 𝟙 _
  other {i j} (h : i ≠ j) : a i ≫ p j = 0

theorem IsSum.hasProjections (h : IsSum a) : Nonempty (Projections a) := by
  classical
  choose p hp using fun j => h.exists_desc (z := x j)
    (fun i => if h : i = j then eqToHom (congrArg _ h) else 0)
  refine ⟨p, fun i => ?_, fun {i j} n => ?_⟩
  · simp [hp]
  · simp [hp, n]

/-- Extensionality for arrows from a compact into a coproduct. -/
theorem Compact.zero {k : C} (c : Compact k) (h : IsSum a)
    (r : Projections a) (f : k ⟶ y) (z : ∀ i, f ≫ r.p i = 0) : f = 0 := by
  obtain ⟨s, g, rfl⟩ := c h f
  refine Finset.sum_eq_zero fun i hi => ?_
  specialize z i
  rw [sum_comp, Finset.sum_eq_single_of_mem i hi, assoc, r.self, comp_id] at z
  · rw [z, zero_comp]
  · intro j _ n
    rw [assoc, r.other n, comp_zero]

end

section Telescope

variable {x : ℕ → C} {y : C} {a : ∀ n, x n ⟶ y}

/-- The telescope differential. -/
def TelescopeDifferential (a : ∀ n, x n ⟶ y) (f : ∀ n, x n ⟶ x (n+1)) (d : y ⟶ y) : Prop :=
  ∀ n, a n ≫ d = a n - f n ≫ a (n+1)

theorem IsSum.hasTelescopeDifferential (s : IsSum a) (f : ∀ n, x n ⟶ x (n+1)) :
    ∃ d, TelescopeDifferential a f d :=
  s.exists_desc _

variable {f : ∀ n, x n ⟶ x (n+1)} {d : y ⟶ y}

theorem TelescopeDifferential.map (h : TelescopeDifferential a f d)
    {D : Type u'} [Category.{v'} D] [Preadditive D] (F : C ⥤ D) [F.Additive] :
    TelescopeDifferential (fun i => F.map (a i)) (fun i => F.map (f i)) (F.map d) := by
  intro i
  rw [← F.map_comp, h, F.map_sub, F.map_comp]

theorem Compact.cancel_telescopeDifferential {k : C} (c : Compact k)
    (s : IsSum a) (h : TelescopeDifferential a f d) (g : k ⟶ y) (z : g ≫ d = 0) :
    g = 0 := by
  obtain ⟨r⟩ := s.hasProjections
  refine c.zero s r g ?_
  intro n
  induction n with
  | zero =>
    have e : d ≫ r.p 0 = r.p 0 := by
      refine s.hom_ext fun i => ?_
      rw [← assoc, h, sub_comp, assoc, r.other (Nat.succ_ne_zero _), comp_zero, sub_zero]
    rw [← e, ← assoc, z, zero_comp]
  | succ n ih =>
    have e : d ≫ r.p (n+1) = r.p (n+1) - r.p n ≫ f n := by
      refine s.hom_ext fun i => ?_
      rw [← assoc, h, sub_comp, comp_sub, assoc, ← assoc _ (r.p n)]
      obtain rfl | n := eq_or_ne i n
      · rw [r.self, r.self, id_comp, comp_id]
      · rw [r.other (Nat.succ_ne_succ_iff.mpr n), r.other n, zero_comp, comp_zero]
    have e' := congrArg (g ≫ ·) e
    rwa [← assoc, z, zero_comp, comp_sub, ← assoc _ (r.p n), ih, zero_comp,
      sub_zero, eq_comm] at e'

/-- Combine finitely many representatives into one representative. -/
private theorem singleRep {z k : C} (b : ∀ n, x n ⟶ z)
    (w : ∀ n, f n ≫ b (n+1) = b n)
    (g : ∀ n, k ⟶ x n) (s : Finset ℕ) :
    ∃ (n : ℕ) (u : k ⟶ x n), u ≫ b n = ∑ i ∈ s, g i ≫ b i := by
  have up (i j : ℕ) (h : i ≤ j) (v : k ⟶ x i) :
      ∃ r, r ≫ b j = v ≫ b i := by
    induction j, h using Nat.le_induction with
    | base => exact ⟨v, rfl⟩
    | succ j _ hj =>
      obtain ⟨r, e⟩ := hj
      exact ⟨r ≫ f j, by rw [assoc, w, e]⟩
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, by rw [zero_comp, Finset.sum_empty]⟩
  | insert i s h ih =>
    obtain ⟨n, u, hu⟩ := ih
    obtain ⟨r, e⟩ := up i _ (le_max_left i n) (g i)
    obtain ⟨r', e'⟩ := up n _ (le_max_right i n) u
    exact ⟨_, r + r', by rw [add_comp, e, e', hu, Finset.sum_insert h]⟩

variable [CofiberCalculus C] {z : C} {p : y ⟶ z}

theorem TelescopeDifferential.fac (h : TelescopeDifferential a f d) (t : ExactPair d p) (n) :
    f n ≫ a (n+1) ≫ p = a n ≫ p := by
  symm
  rw [← sub_eq_zero, ← assoc, ← sub_comp, ← h, assoc, zero t, comp_zero]

/-- Compatible families induce maps out of a telescope. -/
theorem TelescopeDifferential.extend (h : TelescopeDifferential a f d) (s : IsSum a)
    (t : ExactPair d p) {w : C} (c : ∀ n, x n ⟶ w) (e : ∀ n, f n ≫ c (n+1) = c n) :
    ∃ q : z ⟶ w, ∀ n, a n ≫ p ≫ q = c n := by
  obtain ⟨b, hb⟩ := s.exists_desc c
  obtain ⟨q, hq⟩ := right t b <| s.hom_ext fun n => by
    rw [← assoc, h, sub_comp, assoc, hb, hb, e, sub_self, comp_zero]
  exact ⟨q, fun n => by rw [hq, hb]⟩

/-- Each map from a compact into a telescope is represented at a finite stage. -/
theorem Compact.factors_through_stage {k : C} (c : Compact k)
    (s : IsSum a) (h : TelescopeDifferential a f d) (t : ExactPair d p) (v : k ⟶ z) :
    ∃ n g, g ≫ a n ≫ p = v := by
  obtain ⟨q, pq, qd⟩ := rotate t
  obtain ⟨u, rfl⟩ :=
    CofiberCalculus.left pq v (c.cancel_telescopeDifferential (s.map susp) (h.map susp) _
    (by rw [assoc, CofiberCalculus.zero qd, comp_zero]))
  obtain ⟨l, g, rfl⟩ := c s u
  simp only [sum_comp, assoc]
  exact singleRep _ (h.fac t) g l

end Telescope

variable [CofiberCalculus C]
variable {I : Type} {k : I → C}

/-- Containing sums and cones (even without iso-closure). -/
structure ClosedUnderSumsCones (P : C → Prop) : Prop where
  sums : ∀ {J : Type} (x : J → C), (∀ j, P (x j)) →
    ∃ (y : C) (a : ∀ j, x j ⟶ y), IsSum a ∧ P y
  cones : ∀ {x y : C} (f : x ⟶ y), P x → P y →
    ∃ (z : C) (g : y ⟶ z), ExactPair f g ∧ P z

theorem ClosedUnderSumsCones.factor {P : C → Prop} (b : ClosedUnderSumsCones P)
    (hk : CompactGenerators k) (bk : ∀ i, P (k i))
    {x y : C} (f : x ⟶ y) :
    ∃ (t : C) (p : t ⟶ x), P t ∧ p ≫ f = 0 ∧
      ∀ (i : I) (u : k i ⟶ x), u ≫ f = 0 → ∃ v, v ≫ p = u := by
  have := hk.small
  let J := Σ i : I, {u : k i ⟶ x // u ≫ f = 0}
  let r := (equivShrink.{0} J).symm
  obtain ⟨t, a, s, ht⟩ := b.sums (fun j => k (r j).fst) (fun j => bk _)
  obtain ⟨p, hp⟩ := s.exists_desc fun j => (r j).snd.val
  refine ⟨t, p, ht, s.hom_ext (fun j => ?_), ?_⟩
  · rw [comp_zero, ← assoc, hp]
    exact (r j).snd.property
  · have h (j : J) : ∃ v, v ≫ p = j.snd.val := by
      obtain ⟨j', rfl⟩ := r.surjective j
      exact ⟨_, hp j'⟩
    exact fun i u z => h ⟨i, u, z⟩

structure Stage (P : C → Prop) (y : C) where
  obj : C
  toTarget : obj ⟶ y
  property : P obj

/-- Resolution by successive attachment of cones. -/
theorem ClosedUnderSumsCones.resolution {P : C → Prop} (b : ClosedUnderSumsCones P)
    (hk : CompactGenerators k) (bk : ∀ i, P (k i)) (y : C) :
    ∃ (x : ℕ → C) (c : ∀ n, x n ⟶ y) (f : ∀ n, x n ⟶ x (n+1)),
      (∀ n, P (x n)) ∧
      (∀ n, f n ≫ c (n+1) = c n) ∧
      (∀ i (u : k i ⟶ y), ∃ v, v ≫ c 0 = u) ∧
      (∀ n i (u : k i ⟶ x n), u ≫ c n = 0 → u ≫ f n = 0) := by
  obtain ⟨t, p, ht, _, surj⟩ := b.factor hk bk (0 : y ⟶ y)
  have step (s : Stage P y) :
      ∃ (s' : Stage P y) (g : s.obj ⟶ s'.obj), g ≫ s'.toTarget = s.toTarget ∧
        ∀ i (u : k i ⟶ s.obj), u ≫ s.toTarget = 0 → u ≫ g = 0 := by
    obtain ⟨x, f, hx, z, fac⟩ := b.factor hk bk s.toTarget
    obtain ⟨t', g, fg, ht'⟩ := b.cones f hx s.property
    obtain ⟨c', h⟩ := right fg s.toTarget z
    refine ⟨⟨t', c', ht'⟩, g, h, fun i u hu => ?_⟩
    obtain ⟨v, rfl⟩ := fac i u hu
    rw [assoc, zero fg, comp_zero]
  choose next g comm kill using step
  let s : ℕ → Stage P y := Nat.rec ⟨t, p, ht⟩ (fun _ => next)
  exact ⟨fun n => (s n).obj, fun n => (s n).toTarget, fun n => g (s n),
    fun n => (s n).property, fun n => comm (s n),
    fun i u => surj i u (comp_zero), fun n => kill (s n)⟩

/-- Generation by sums and cones. -/
theorem CompactGenerators.generates (hk : CompactGenerators k)
    {P : C → Prop} (b : ClosedUnderSumsCones P) (bk : ∀ i, P (k i)) (y : C) :
    ∃ z, P z ∧ Nonempty (z ≅ y) := by
  obtain ⟨x, c, f, hx, w, surj, kill⟩ := b.resolution hk bk y
  obtain ⟨t, a, s, ht⟩ := b.sums x hx
  obtain ⟨d, h⟩ := s.hasTelescopeDifferential f
  obtain ⟨z, p, tele, hz⟩ := b.cones d ht ht
  obtain ⟨q, hq⟩ := h.extend s tele c w
  have mon (i : I) (v : k i ⟶ z) (e : v ≫ q = 0) : v = 0 := by
    obtain ⟨n, u, rfl⟩ := (hk.compact i).factors_through_stage s h tele v
    rw [assoc, assoc, hq] at e
    rw [← h.fac tele n, ← assoc, kill n i u e, zero_comp]
  have : IsIso q := by
    refine hk.detect q fun i => ⟨?_, ?_⟩
    · intro v v' e
      rw [← sub_eq_zero]
      apply mon i
      rwa [sub_comp, sub_eq_zero]
    · intro v
      obtain ⟨u, rfl⟩ := surj i v
      exact ⟨u ≫ a 0 ≫ p, by simp only [assoc, hq]⟩
  exact ⟨z, hz, ⟨asIso q⟩⟩

/-- Check an object property on generators, using iso, sum and cone closure. -/
theorem CompactGenerators.induction [HasCoproducts.{0} C] (hk : CompactGenerators k)
    {P : C → Prop} (bk : ∀ i, P (k i))
    (iso : ∀ ⦃x y : C⦄, (x ≅ y) → P x → P y)
    (sums : ∀ ⦃J : Type⦄ ⦃x : J → C⦄ ⦃y : C⦄ ⦃a : ∀ i, x i ⟶ y⦄,
      IsSum a → (∀ i, P (x i)) → P y)
    (cones : ∀ ⦃x y z : C⦄ ⦃f : x ⟶ y⦄ ⦃g : y ⟶ z⦄,
      ExactPair f g → P x → P y → P z)
    (x : C) : P x := by
  have b : ClosedUnderSumsCones P := by
    refine ⟨?_, ?_⟩
    · intro J y hy
      exact ⟨_, _, IsSum.sigma y, sums (IsSum.sigma y) hy⟩
    · intro x' y f hx hy
      obtain ⟨z, g, h⟩ := cone f
      exact ⟨z, g, h, cones h hx hy⟩
  obtain ⟨z, hz, ⟨e⟩⟩ := hk.generates b bk x
  exact iso e hz

end CofiberCalculus

end

end OAI.CategoryTheory.DG
