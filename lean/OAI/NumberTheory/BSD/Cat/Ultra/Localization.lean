module
public import OAI.NumberTheory.BSD.Cat.Ultra.Exact
public import OAI.NumberTheory.BSD.Cat.Exact
public import OAI.NumberTheory.BSD.Cat.Zero
public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Defs

/-!
# Lifting arrows through presenting transports

If all objects and cuts of the target of an exact transport lift,
every arrow between two fixed linked targets has a fraction
presentation, obtained by lifting its graph.
This property makes the target the localization at arrows taken
to isomorphisms (second part below). Here we derive lifting properties
for small diagrams and natural transformations.

In particular each arrow lifts literally as long as the object
lifts are flexible.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport
open Obj

variable {ι : Type*} {C : ι → Stage} {D : Stage} (P : Transport C D) [P.Exact]

structure Presents : Prop where
  lift (x : D.Obj) : ∃ X, Nonempty (P.Link X x)
  cut_surj {X x} (l : P.Link X x) : Function.Surjective l.cut

variable {P}

theorem Ultra.presents {u : Ultrafilter ι} {s : ι → ℝ} (h : P.Ultra u s) : P.Presents :=
  ⟨h.lift, h.cut_surj⟩

variable {X Y Z : ∀ i, (C i).Obj} {x y z : D.Obj}

namespace Link
variable {l : P.Link X x}
variable {U : ∀ i, (X i).Cut}

/-- Link a chosen subobject. -/
theorem relCut.exists_sub {a : y ⟶ₒ x} (h : l.relCut U a.range) (ha : Function.Injective a) :
    ∃ m : P.Link (fun i => (U i).sub) y,
      m.relHom l (fun i => (U i).incl) a := by
  let e := a.subIso ha rfl
  refine ⟨_, ((l.sub h).rel_relink e.symm).hom.of_comp_surjective e.symm.surjective ?_⟩
  rw [show a ∘ₒ e.symm.hom = a.range.incl from
    Hom.ext fun t => congrArg a.range.incl (e.apply_symm_apply t)]
  exact l.rel_incl h

/-- Link a chosen quotient. -/
theorem relCut.exists_quot {b : x ⟶ₒ z} (h : l.relCut U b.ker) (hb : Function.Surjective b) :
    ∃ n : P.Link (fun i => (U i).quot) z,
      l.relHom n (fun i => (U i).proj) b :=
  ⟨_, ((l.quot h).rel_relink (b.quotIso hb rfl)).hom.comp (l.rel_proj h)⟩

/-- Two arrows inducing the same arrow agree after precomposition with
a denominator. -/
theorem relHom.equalize {m : P.Link Y y} {f g : ∀ i, X i ⟶ₒ Y i} {a : x ⟶ₒ y}
    (h : l.relHom m f a) (k : l.relHom m g a) :
    ∃ W, ∃ w : P.Link W x, ∃ p, w.relHom l p x.id ∧ ∀ i, f i ∘ₒ p i = g i ∘ₒ p i := by
  have hfg := (h.sub k).ker
  have e : (a - a).ker = x.id.range := by
    rw [sub_self, Hom.ker, Hom.zero_comap]
    exact (Hom.range_eq_top.mpr Function.surjective_id).symm
  rw [e] at hfg
  obtain ⟨w, hw⟩ := hfg.exists_sub Function.injective_id
  exact ⟨_, w, _, hw, fun i => Hom.ext fun t =>
    sub_eq_zero.mp (Hom.mem_ker.mp ((f i - g i).ker.incl_mem t))⟩

variable {m : P.Link Y y} {n : P.Link Z z}
variable {f : ∀ i, X i ⟶ₒ Y i} {g : ∀ i, Y i ⟶ₒ Z i} {a : x ⟶ₒ y} {b : y ⟶ₒ z}

theorem relHom.lexact (h : l.relHom m f a) (k : m.relHom n g b)
    (hf : ∀ i, (f i).LExact (g i)) : a.LExact b :=
  ⟨h.injective fun i => (hf i).1, h.exact k fun i => (hf i).2⟩

theorem relHom.rexact (h : l.relHom m f a) (k : m.relHom n g b)
    (hf : ∀ i, (f i).RExact (g i)) : a.RExact b :=
  ⟨h.exact k fun i => (hf i).1, k.surjective fun i => (hf i).2⟩

end Link

namespace Presents

variable (h : P.Presents) (l : P.Link X x) (m : P.Link Y y)
include h

def rep (x : D.Obj) : ∀ i, (C i).Obj := (h.lift x).choose

def link (x : D.Obj) : P.Link (h.rep x) x := (h.lift x).choose_spec.some

theorem lift_cut (u : x.Cut) : ∃ U, l.relCut U u :=
  h.cut_surj l u

/-- Lift a graph: left fraction presentation with source link
chosen to make the denominator map literally to an identity. -/
theorem fraction (a : x ⟶ₒ y) :
    ∃ Z, ∃ n : P.Link Z x, ∃ p f, n.relHom l p x.id ∧ n.relHom m f a := by
  obtain ⟨U, hU⟩ := h.lift_cut (l.prod m) (x.id.prod a).range
  obtain ⟨n, hn⟩ := hU.exists_sub fun _ _ e => congrArg (x.fst y) e
  exact ⟨_, n, _, _, (l.rel_fst m).comp hn, (l.rel_snd m).comp hn⟩

/-- Dual fraction presentation. -/
theorem fraction' (a : x ⟶ₒ y) :
    ∃ Z, ∃ n : P.Link Z y, ∃ f p, l.relHom n f a ∧ m.relHom n p y.id := by
  let b := a ∘ₒ x.fst y + x.snd y
  have e : b ∘ₒ x.inl y = a := Hom.ext fun _ => add_zero _
  have e' : b ∘ₒ x.inr y = y.id := Hom.ext fun t =>
    show a 0 + t = t by rw [_root_.map_zero, zero_add]
  obtain ⟨U, hU⟩ := h.lift_cut (l.prod m) b.ker
  obtain ⟨n, hn⟩ := hU.exists_quot fun t => ⟨_, DFunLike.congr_fun e' t⟩
  exact ⟨_, n, _, _, e ▸ hn.comp (l.rel_inl m), e' ▸ hn.comp (l.rel_inr m)⟩

/-- A common refinement of two representatives. -/
theorem refine (m : P.Link Y x) :
    ∃ Z, ∃ n : P.Link Z x, ∃ p q, n.relHom l p x.id ∧ n.relHom m q x.id :=
  h.fraction l m x.id

theorem lift_hom_to (a : x ⟶ₒ y) :
    ∃ X, ∃ l : P.Link X x, ∃ f, l.relHom m f a := by
  obtain ⟨_, l, _, _, _, hf⟩ := h.fraction (h.link x) m a
  exact ⟨_, l, _, hf⟩

theorem lift_hom_from (a : x ⟶ₒ y) :
    ∃ Y, ∃ m : P.Link Y y, ∃ f, l.relHom m f a := by
  obtain ⟨_, m, _, _, hf, _⟩ := h.fraction' l (h.link y) a
  exact ⟨_, m, _, hf⟩

theorem lift_hom (a : x ⟶ₒ y) :
    ∃ X Y, ∃ l : P.Link X x, ∃ m : P.Link Y y, ∃ f, l.relHom m f a := by
  obtain ⟨_, l, _, hf⟩ := h.lift_hom_to (h.link y) a
  exact ⟨_, _, l, _, _, hf⟩

theorem lift_parallel_to (a a' : x ⟶ₒ y) :
    ∃ X, ∃ l : P.Link X x, ∃ f f', l.relHom m f a ∧ l.relHom m f' a' := by
  obtain ⟨_, l, _, hf⟩ := h.lift_hom_to (m.prod m) (a.prod a')
  exact ⟨_, l, _, _, (m.rel_fst m).comp hf, (m.rel_snd m).comp hf⟩

theorem lift_parallel (a a' : x ⟶ₒ y) :
    ∃ X Y, ∃ l : P.Link X x, ∃ m : P.Link Y y, ∃ f f', l.relHom m f a ∧ l.relHom m f' a' := by
  obtain ⟨_, l, _, _, hf⟩ := h.lift_parallel_to (h.link y) a a'
  exact ⟨_, _, l, _, _, _, hf⟩

variable {a : x ⟶ₒ y} {b : y ⟶ₒ z}

/-- Lift a short exact sequence with middle link fixed. -/
theorem lift_short (hs : a.Short b) :
    ∃ X Z, ∃ l : P.Link X x, ∃ n : P.Link Z z, ∃ f g,
      l.relHom m f a ∧ m.relHom n g b ∧ ∀ i, (f i).Short (g i) := by
  obtain ⟨U, hU⟩ := h.lift_cut m a.range
  obtain ⟨l, hl⟩ := hU.exists_sub hs.injective
  rw [hs.exact.range] at hU
  obtain ⟨n, hn⟩ := hU.exists_quot hs.surjective
  exact ⟨_, _, l, n, _, _, hl, hn, fun i => (U i).short⟩

theorem lift_lexact (hs : a.LExact b) :
    ∃ X Z, ∃ l : P.Link X x, ∃ n : P.Link Z z, ∃ f g,
      l.relHom m f a ∧ m.relHom n g b ∧ ∀ i, (f i).LExact (g i) := by
  obtain ⟨_, n, g, hn⟩ := h.lift_hom_from m b
  have hk := hn.ker
  rw [← hs.exact.range] at hk
  obtain ⟨l, hl⟩ := hk.exists_sub hs.injective
  exact ⟨_, _, l, n, _, _, hl, hn, fun i => (g i).lexact_ker⟩

theorem lift_rexact (hs : a.RExact b) :
    ∃ X Z, ∃ l : P.Link X x, ∃ n : P.Link Z z, ∃ f g,
      l.relHom m f a ∧ m.relHom n g b ∧ ∀ i, (f i).RExact (g i) := by
  obtain ⟨_, l, f, hl⟩ := h.lift_hom_to m a
  have hk := hl.range
  rw [hs.exact.range] at hk
  obtain ⟨n, hn⟩ := hk.exists_quot hs.surjective
  exact ⟨_, _, l, n, _, _, hl, hn, fun i => (f i).rexact_range⟩

/-- Functions on links descend if constant along refinements. -/
theorem constant {T : Sort*} (t : ∀ {X}, P.Link X x → T)
    (ht : ∀ {X Y} {l : P.Link X x} {m : P.Link Y x} {p}, l.relHom m p x.id → t l = t m)
    (l : P.Link X x) (m : P.Link Y x) : t l = t m := by
  obtain ⟨_, _, _, _, hp, hq⟩ := h.refine l m
  exact (ht hp).symm.trans (ht hq)


variable {X' Y' Z' : ∀ i, (C i).Obj} {T : Sort*}

theorem constant₂ (t : ∀ {X Y}, P.Link X x → P.Link Y y → T)
    (ht : ∀ {X Y X' Y'} {l : P.Link X x} {m : P.Link Y y}
      {l' : P.Link X' x} {m' : P.Link Y' y} {p q},
      l.relHom l' p x.id → m.relHom m' q y.id → t l m = t l' m')
    (l : P.Link X x) (m : P.Link Y y) (l' : P.Link X' x) (m' : P.Link Y' y) :
    t l m = t l' m' :=
  (h.constant (fun k => t k m) (fun hp => ht hp m.rel_id) l l').trans
    (h.constant (fun k => t l' k) (fun hq => ht l'.rel_id hq) m m')

theorem constant₃ (t : ∀ {X Y Z}, P.Link X x → P.Link Y y → P.Link Z z → T)
    (ht : ∀ {X Y Z X' Y' Z'} {l : P.Link X x} {m : P.Link Y y} {n : P.Link Z z}
      {l' : P.Link X' x} {m' : P.Link Y' y} {n' : P.Link Z' z} {p q r},
      l.relHom l' p x.id → m.relHom m' q y.id → n.relHom n' r z.id → t l m n = t l' m' n')
    (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z)
    (l' : P.Link X' x) (m' : P.Link Y' y) (n' : P.Link Z' z) :
    t l m n = t l' m' n' :=
  (h.constant₂ (fun j k => t j k n) (fun hp hq => ht hp hq n.rel_id) l m l' m').trans
    (h.constant (fun k => t l' m' k) (fun hr => ht l'.rel_id m'.rel_id hr) n n')

variable {E : Stage} (F G : AddFun D E)
variable (t : ∀ {X x}, P.Link X x → (F.obj x ⟶ₒ G.obj x))

omit h [P.Exact] in
def IsNatural : Prop :=
  ∀ {X Y x y} {l : P.Link X x} {m : P.Link Y y} {f a},
    l.relHom m f a → t m ∘ₒ F.map a = G.map a ∘ₒ t l

/-- Local criterion using the fraction presentation. -/
theorem natural_at (l : P.Link X x) (m : P.Link Y y)
    (a : x ⟶ₒ y)
    (h₁ : ∀ {W} {w : P.Link W x} {p}, w.relHom l p x.id → t w = t l)
    (h₂ : ∀ {W} {w : P.Link W x} {f}, w.relHom m f a →
      t m ∘ₒ F.map a = G.map a ∘ₒ t w) :
    t m ∘ₒ F.map a = G.map a ∘ₒ t l := by
  obtain ⟨_, _, _, _, hp, hf⟩ := h.fraction l m a
  rw [h₂ hf, h₁ hp]

variable (ht : IsNatural F G t)
include ht

theorem natural (l : P.Link X x) (m : P.Link Y y) (a : x ⟶ₒ y) :
    t m ∘ₒ F.map a = G.map a ∘ₒ t l :=
  h.natural_at F G t l m a
    (fun hp => by simpa only [F.map_id, G.map_id, Hom.comp_id, Hom.id_comp] using (ht hp).symm)
    (fun hf => ht hf)

/-- Descend a natural transformation. -/
def descTrans : F.NatTrans G where
  app x := t (h.link x)
  naturality := h.natural F G t ht _ _

theorem descTrans_app (l : P.Link X x) : (h.descTrans F G t ht).app x = t l := by
  have e := h.natural F G t ht l (h.link x) x.id
  rw [F.map_id, G.map_id] at e
  exact e

omit ht
variable (e : ∀ {X x}, P.Link X x → (F.obj x ≅ₒ G.obj x))
variable (he : IsNatural F G (fun l => (e l).hom))
include he

def descIso : F.NatIso G where
  app x := e (h.link x)
  naturality := h.natural F G _ he _ _

theorem descIso_app (l : P.Link X x) : (h.descIso F G e he).app x = e l := by
  have h' := h.descTrans_app F G _ he l
  exact Iso.ext (without_expected_type DFunLike.congr_fun h')

end Presents

namespace Link

variable {X' Y' : ∀ i, (C i).Obj}
variable {l : P.Link X x} {m : P.Link Y y} {l' : P.Link X' x} {m' : P.Link Y' y}
variable {p : ∀ i, X i ⟶ₒ X' i} {q : ∀ i, Y i ⟶ₒ Y' i}
omit [P.Exact]

theorem map_eq_of_refine {f f'}
    (hp : l.relHom l' p x.id) (hq : m.relHom m' q y.id)
    (e : ∀ i, f' i ∘ₒ p i = q i ∘ₒ f i) : l.map m f = l'.map m' f' :=
  (((l'.rel_map m' f').comp hp).congr_eq (hq.comp (l.rel_map m f)) e).symm

theorem mapIso_eq_of_refine {f : ∀ i, X i ≅ₒ Y i} {f' : ∀ i, X' i ≅ₒ Y' i}
    (hp : l.relHom l' p x.id) (hq : m.relHom m' q y.id)
    (e : ∀ i, (f' i).hom ∘ₒ p i = q i ∘ₒ (f i).hom) :
    l.mapIso m f = l'.mapIso m' f' :=
  Iso.ext (without_expected_type DFunLike.congr_fun (map_eq_of_refine hp hq e))

end Link

end OAI.NumberTheory.ShaFiniteness.Stage.Transport

/-!
# Universal property

A presenting transport exhibits its target as a localization of
its domain. For use with tensor products, the core of the argument
is given abstractly (without additivity): the source of the descended
functor can be a stage or a product of stages.

* `OreData`: abstract fraction argument
* `Factors`: condition for a transport to descend along a presenting one
* `Factors.desc`, `Factors.square`: descended functor and naturality square
-/

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport
open Obj

section Ore

universe v

/-- Suppose objects of `A` have lifts, sent to objects in `E`.
And some arrows of `A` (between lifts) are assigned images in `E`
via the relation `Rel`. These images must respect composition, and
images of identities must be isomorphisms. Finally every arrow in
`A` must be a fraction as in `Presents.fraction`. -/
structure OreData (A : Type*) (E : Stage) where
  Arrow : A → A → Type 1
  id : ∀ x, Arrow x x
  comp {x y z} : Arrow y z → Arrow x y → Arrow x z
  id_comp {x y} (a : Arrow x y) : comp (id y) a = a
  comp_id {x y} (a : Arrow x y) : comp a (id x) = a
  Lift : A → Type v
  sectionLift : ∀ x, Lift x
  image {x} : Lift x → E.Obj
  Rel {x y} (l : Lift x) (m : Lift y) : Arrow x y → (image l ⟶ₒ image m) → Prop
  unique {x y} {l : Lift x} {m : Lift y} {a p q} :
    Rel l m a p → Rel l m a q → p = q
  rel_id {x} (l : Lift x) : Rel l l (id x) (image l).id
  rel_comp {x y z} {l : Lift x} {m : Lift y} {n : Lift z} {a b p q} :
    Rel m n b q → Rel l m a p → Rel l n (comp b a) (q ∘ₒ p)
  bijective {x} {l m : Lift x} {p} : Rel l m (id x) p → Function.Bijective p
  fraction {x y} (l : Lift x) (m : Lift y) (a : Arrow x y) :
    ∃ n p f, Rel n l (id x) p ∧ Rel n m a f

namespace OreData

variable {A : Type*} {E : Stage} (d : OreData A E)
variable {x y z : A}

attribute [local simp] id_comp comp_id

/-- The extension respects all commuting triangles. -/
def Desc (l : d.Lift x) (m : d.Lift y) (a : d.Arrow x y) (r : d.image l ⟶ₒ d.image m) : Prop :=
  ∀ {z} {n : d.Lift z} {c p q}, d.Rel n l c p → d.Rel n m (d.comp a c) q → r ∘ₒ p = q

theorem exists_desc (l : d.Lift x) (m : d.Lift y) (a : d.Arrow x y) :
    ∃ r, d.Desc l m a r := by
  -- Define r by a fraction.
  obtain ⟨w, s, f, hs, hf⟩ := d.fraction l m a
  let e : d.image w ≅ₒ d.image l := ⟨s, d.bijective hs⟩
  let r := f ∘ₒ e.symm.hom
  have hr : r ∘ₒ s = f := Hom.ext fun t => congrArg f (e.symm_apply_apply t)
  refine ⟨r, ?_⟩
  -- Compare with any other triangle by lifting this triangle to the fraction.
  intro z n c p q hp hq
  obtain ⟨v, u, g, hu, hg⟩ := d.fraction n w c
  have h₁ : p ∘ₒ u = s ∘ₒ g := by
    refine d.unique (d.rel_comp hp hu) ?_
    simpa using d.rel_comp hs hg
  have h₂ : q ∘ₒ u = f ∘ₒ g := by
    refine d.unique (d.rel_comp hq hu) ?_
    rw [comp_id]; exact d.rel_comp hf hg
  apply (Hom.cancel_right (d.bijective hu).2).mp
  rw [Hom.assoc, h₁, ← Hom.assoc, hr, h₂]

def desc (l : d.Lift x) (m : d.Lift y) (a : d.Arrow x y) : d.image l ⟶ₒ d.image m :=
  (d.exists_desc l m a).choose

theorem desc_spec (l : d.Lift x) (m : d.Lift y) (a : d.Arrow x y) :
    d.Desc l m a (d.desc l m a) :=
  (d.exists_desc l m a).choose_spec

theorem desc_prop {l : d.Lift x} {m : d.Lift y} {n : d.Lift x} {a p q}
    (hp : d.Rel n l (d.id x) p) (hq : d.Rel n m a q) :
    d.desc l m a ∘ₒ p = q :=
  d.desc_spec l m a hp (by rw [comp_id]; exact hq)

theorem desc_eq {l : d.Lift x} {m : d.Lift y} {a p} (h : d.Rel l m a p) :
    d.desc l m a = p :=
  d.desc_prop (d.rel_id l) h

theorem desc_id (l : d.Lift x) : d.desc l l (d.id x) = (d.image l).id :=
  d.desc_eq (d.rel_id l)

theorem desc_comp (l : d.Lift x) (m : d.Lift y) (n : d.Lift z)
    (b : d.Arrow y z) (a : d.Arrow x y) :
    d.desc l n (d.comp b a) = d.desc m n b ∘ₒ d.desc l m a := by
  -- Find arrows over id, a, ba with common source.
  obtain ⟨v, p, f, hp, hf⟩ := d.fraction l m a
  obtain ⟨w, q, g, hq, hg⟩ := d.fraction v n (d.comp b a)
  have hp' := d.rel_comp hp hq
  have hf' := d.rel_comp hf hq
  rw [comp_id] at hp' hf'
  apply (Hom.cancel_right (d.bijective hp').2).mp
  rw [d.desc_prop hp' hg, Hom.assoc, d.desc_prop hp' hf', d.desc_spec m n b hf' hg]

theorem desc_bijective (l m : d.Lift x) : Function.Bijective (d.desc l m (d.id x)) := by
  have e (l m : d.Lift x) : Function.LeftInverse (d.desc m l (d.id x)) (d.desc l m (d.id x)) := by
    have h := d.desc_comp l m l (d.id x) (d.id x)
    rw [comp_id, desc_id] at h
    exact DFunLike.congr_fun h.symm
  exact ⟨(e l m).injective, Function.RightInverse.surjective (e m l)⟩

def obj (x : A) : E.Obj := d.image (d.sectionLift x)
def map (a : d.Arrow x y) : d.obj x ⟶ₒ d.obj y :=
  d.desc _ _ a

theorem map_id (x : A) : d.map (d.id x) = (d.obj x).id := d.desc_id _

theorem map_comp (b : d.Arrow y z) (a : d.Arrow x y) :
    d.map (d.comp b a) = d.map b ∘ₒ d.map a :=
  d.desc_comp _ _ _ _ _

def iso (l : d.Lift x) : d.image l ≅ₒ d.obj x :=
  ⟨_, d.desc_bijective l (d.sectionLift x)⟩

theorem comm {l : d.Lift x} {m : d.Lift y} {a p} (h : d.Rel l m a p) :
    (d.iso m).hom ∘ₒ p = d.map a ∘ₒ (d.iso l).hom := by
  change d.desc m (d.sectionLift y) (d.id y) ∘ₒ p =
    d.desc (d.sectionLift x) (d.sectionLift y) a ∘ₒ d.desc l (d.sectionLift x) (d.id x)
  rw [← d.desc_eq h, ← desc_comp, ← desc_comp, id_comp, comp_id]

end OreData

end Ore

variable {ι : Type*} {C : ι → Stage} {D E : Stage}
variable (P : Transport C D) (Q : Transport C E)

/-- A transport inverts P-denominators. -/
structure Factors : Prop where
  adm {X} : P.adm X → Q.adm X
  inverts {X Y} (h : P.adm X) (k : P.adm Y) (f : ∀ i, X i ⟶ₒ Y i) :
    Function.Bijective (P.map h k f) → Function.Bijective (Q.map (adm h) (adm k) f)

variable {P Q}
variable {X Y : ∀ i, (C i).Obj} {x y : D.Obj}
variable {l : P.Link X x} {m : P.Link Y y}
variable {f g : ∀ i, X i ⟶ₒ Y i} {a : x ⟶ₒ y}

theorem Link.relHom.comm_inv (h : l.relHom m f a) :
    m.iso.symm.hom ∘ₒ a = P.map l.adm m.adm f ∘ₒ l.iso.symm.hom := by
  rw [← h.eq]
  exact Hom.ext fun _ => m.iso.symm_apply_apply _

theorem Link.relHom.map_bijective_iff (h : l.relHom m f a) :
    Function.Bijective (P.map l.adm m.adm f) ↔ Function.Bijective a := by
  constructor
  · intro e
    rw [← h.eq]
    exact m.iso.bijective.comp (e.comp l.iso.symm.bijective)
  · intro e
    have w : P.map l.adm m.adm f = m.iso.symm.hom ∘ₒ a ∘ₒ l.iso.hom :=
      Hom.ext fun t => by
        rw [← h.comm]
        exact (m.iso.symm_apply_apply _).symm
    rw [w]
    exact m.iso.symm.bijective.comp (e.comp l.iso.bijective)

abbrev Lift (P : Transport C D) (x : D.Obj) := Σ X, P.Link X x

namespace Factors

variable [P.Exact] (k : P.Factors Q) (h : P.Presents)

/-- If two arrows coincide after applying P, they also coincide
after applying Q (equalize and cancel). -/
theorem eq (hf : l.relHom m f a) (hg : l.relHom m g a) :
    Q.map (k.adm l.adm) (k.adm m.adm) f = Q.map (k.adm l.adm) (k.adm m.adm) g := by
  obtain ⟨_, _, _, hp, e⟩ := hf.equalize hg
  have hb := k.inverts _ _ _ (hp.map_bijective_iff.mpr Function.bijective_id)
  apply (Hom.cancel_right hb.2).mp
  rw [← Q.map_comp, ← Q.map_comp, funext e]

/-- Ore data obtained by applying both transports. -/
@[implicit_reducible]
def ore : OreData D.Obj E where
  Arrow := Hom
  id := Obj.id
  comp := Hom.comp
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  Lift := P.Lift
  sectionLift x := ⟨_, h.link x⟩
  image l := Q.obj (k.adm l.2.adm)
  Rel l m a p := ∃ f, l.2.relHom m.2 f a ∧ Q.map _ _ f = p
  unique := by
    rintro _ _ _ _ _ _ _ ⟨_, hf, rfl⟩ ⟨_, hg, rfl⟩
    exact k.eq hf hg
  rel_id l := ⟨_, l.2.rel_id, Q.map_id _⟩
  rel_comp := by
    rintro _ _ _ _ _ _ _ _ _ _ ⟨_, hg, rfl⟩ ⟨_, hf, rfl⟩
    exact ⟨_, hg.comp hf, Q.map_comp ..⟩
  bijective := by
    rintro _ _ _ _ ⟨_, hp, rfl⟩
    exact k.inverts _ _ _ (hp.map_bijective_iff.mpr Function.bijective_id)
  fraction l m a := by
    obtain ⟨_, n, _, _, hp, hf⟩ := h.fraction l.2 m.2 a
    exact ⟨⟨_, n⟩, _, _, ⟨_, hp, rfl⟩, ⟨_, hf, rfl⟩⟩

def preLink (l : P.Link X x) : Q.Link X ((k.ore h).obj x) :=
  ⟨k.adm l.adm, (k.ore h).iso ⟨_, l⟩⟩

theorem pre_relHom (hf : l.relHom m f a) :
    (k.preLink h l).relHom (k.preLink h m) f ((k.ore h).map a) :=
  (Link.relHom_iff ..).mpr ((k.ore h).comm (l := ⟨_, l⟩) (m := ⟨_, m⟩) ⟨_, hf, rfl⟩)

/-- Descend a transport. -/
def desc : AddFun D E where
  obj := (k.ore h).obj
  map := (k.ore h).map
  map_id := (k.ore h).map_id
  map_comp := (k.ore h).map_comp
  map_add a b := by
    obtain ⟨_, _, _, _, _, _, hf, hg⟩ := h.lift_parallel a b
    exact (k.pre_relHom h (hf.add hg)).unique ((k.pre_relHom h hf).add (k.pre_relHom h hg))

def link (l : P.Link X x) : Q.Link X ((k.desc h).obj x) :=
  k.preLink h l

theorem relHom (hf : l.relHom m f a) :
    (k.link h l).relHom (k.link h m) f ((k.desc h).map a) :=
  k.pre_relHom h hf

/-- Naturality square for the descended functor. -/
def square : Square (fun i => i) (fun i => .id (C i)) (k.desc h) P Q where
  adm := k.adm
  app hx := (k.link h (P.root hx)).iso.symm
  naturality hx hy f := (k.relHom h (P.root_rel_map hx hy f)).comm_inv

theorem compat_link (l : P.Link X x) :
    (k.square h).Compat (fun i => (AddFun.id (C i)).root (X i)) ((k.desc h).root x)
      l (k.link h l) :=
  ⟨(k.relHom h l.root_rel.hom).eq⟩

instance [Q.Exact] : (k.desc h).Exact where
  map_lexact hs := by
    obtain ⟨_, _, _, _, _, _, hf, hg, e⟩ := h.lift_lexact (h.link _) hs
    exact (k.relHom h hf).lexact (k.relHom h hg) e
  map_rexact hs := by
    obtain ⟨_, _, _, _, _, _, hf, hg, e⟩ := h.lift_rexact (h.link _) hs
    exact (k.relHom h hf).rexact (k.relHom h hg) e

end Factors

private theorem sub_zero {u : x.Cut} : Subsingleton u.sub ↔ u = ⊥ := by
  constructor
  · intro h
    refine bot_unique fun t ht => ?_
    exact congrArg u.incl (h.allEq ⟨t, ht⟩ 0)
  · rintro rfl
    exact ⟨fun s t => Subtype.ext ((Cut.mem_bot.mp s.2).trans (Cut.mem_bot.mp t.2).symm)⟩

private theorem quot_zero {u : x.Cut} : Subsingleton u.quot ↔ u = ⊤ := by
  constructor
  · intro h
    exact top_unique fun t _ => (u.proj_eq_zero _).mp (h.allEq _ _)
  · intro h
    constructor
    intro s t
    obtain ⟨s, rfl⟩ := u.proj_surjective s
    obtain ⟨t, rfl⟩ := u.proj_surjective t
    rw [Cut.proj_eq_proj, h]
    exact Cut.mem_top

variable [P.Exact] [Q.Exact]

/-- For an exact transport, it suffices to annihilate objects
killed by P. -/
theorem Factors.of_exact (ha : ∀ {X}, P.adm X → Q.adm X)
    (hz : ∀ {X} (h : P.adm X), Subsingleton (P.obj h) → Subsingleton (Q.obj (ha h))) :
    P.Factors Q := by
  have hzero {X x y} (l : P.Link X x) (m : Q.Link X y) (hx : Subsingleton x) :
      Subsingleton y :=
    m.iso.subsingleton (hz l.adm (l.iso.symm.subsingleton hx))
  refine ⟨ha, ?_⟩
  intro X Y h k f hf
  have hp := P.root_rel_map h k f
  have hq := Q.root_rel_map (ha h) (ha k) f
  constructor
  · rw [← Hom.ker_eq_bot, ← sub_zero]
    exact hzero ((P.root h).sub hp.ker) ((Q.root _).sub hq.ker)
      (sub_zero.mpr (Hom.ker_eq_bot.mpr hf.1))
  · rw [← Hom.range_eq_top, ← quot_zero]
    exact hzero ((P.root k).quot hp.range) ((Q.root _).quot hq.range)
      (quot_zero.mpr (Hom.range_eq_top.mpr hf.2))

variable {u : Ultrafilter ι} {s : ι → ℝ}

/-- Exact realizations of a limit factor through a presenting one
(e.g. a rank ultrapower) if their length is strict. -/
theorem Limit.factors [E.Strict] (h : P.Limit u s) (k : Q.Limit u s)
    (ha : ∀ {X}, P.adm X → Q.adm X) : P.Factors Q := by
  apply Factors.of_exact ha
  intro X hX hx
  rw [← vol_eq_zero,
    tendsto_nhds_unique (k.tendsto_vol (Q.root (ha hX))) (h.tendsto_vol (P.root hX))]
  exact vol_eq_zero_of_subsingleton hx


section

open HeckeWeil.AR
private theorem rexact_inv [E.Strict] {x y z : D.Obj} {x' y' z' : E.Obj}
    {a : x ⟶ₒ y} {b : y ⟶ₒ z} {a' : x' ⟶ₒ y'} {b' : y' ⟶ₒ z'}
    (h : a.RExact b) (h' : a'.RExact b') (ha : Function.Bijective a) {r : ℝ}
    (hx : x'.vol = r * x.vol) (hy : y'.vol = r * y.vol) (hz : z'.vol = r * z.vol) :
    Function.Bijective a' := by
  have ez : Subsingleton z := by
    have e : b = 0 := (Hom.cancel_right ha.2).mp (by rw [h.exact.comp_zero, Hom.zero_comp])
    rw [← id_eq_zero]
    apply (Hom.cancel_right h.surjective).mp
    rw [Hom.id_comp, Hom.zero_comp, e]
  have ez' : Subsingleton z' := by
    rw [← vol_eq_zero, hz, vol_eq_zero_of_subsingleton ez, mul_zero]
  have eb' : b' = 0 := Hom.ext fun _ => ez'.allEq _ _
  have er : a'.range = ⊤ := by rw [h'.exact.range, eb', Hom.ker_zero]
  refine ⟨Hom.ker_eq_bot.mp ?_, Hom.range_eq_top.mp er⟩
  have ex : x'.vol = y'.vol := by rw [hx, hy, (Iso.mk a ha).vol_eq]
  apply Eq.symm
  apply eq_of_len_eq bot_le
  rw [Cut.len_bot]
  have t := a'.rank ⊤
  simp [er] at t
  linarith

variable {κ : Type*} {C' : κ → Stage} {R : Transport C' E}

/-- A volume criterion for inverting denominators under a family
of right exact functors. (Gives the field in `P.Factors (R.pre ρ L)`.) -/
theorem inverts_of_vol [E.Strict] [R.Exact]
    (ρ : κ → ι) (L : ∀ i, AddFun (C (ρ i)) (C' i))
    (he : ∀ i, (L i).RExact)
    (ha : ∀ {X}, P.adm X → R.adm fun i => (L i).obj (X (ρ i)))
    {r : ℝ} (hv : ∀ {X} (h : P.adm X), (R.obj (ha h)).vol = r * (P.obj h).vol)
    (h : P.adm X) (k : P.adm Y) (f : ∀ i, X i ⟶ₒ Y i) (hf : Function.Bijective (P.map h k f)) :
    Function.Bijective (R.map (ha h) (ha k) (fun i => (L i).map (f (ρ i)))) := by
  have t := P.adm_quot k (fun i => (f i).range)
  apply rexact_inv
    ((P.root_rel_map h k f).rexact (P.root_rel_map k t (fun i => (f i).range.proj))
      (fun i => (f i).rexact_range))
    ((R.root_rel_map (ha h) (ha k) _).rexact
      (R.root_rel_map (ha k) (ha t) (fun i => (L i).map (f (ρ i)).range.proj))
      (fun i => (L i).map_rexact (f (ρ i)).rexact_range))
    hf (hv h) (hv k) (hv t)

end
end OAI.NumberTheory.ShaFiniteness.Stage.Transport
