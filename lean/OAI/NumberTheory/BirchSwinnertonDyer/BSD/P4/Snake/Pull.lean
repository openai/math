module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Abelian

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TMap
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Exact pulling of diagrams

A `Pull T C D` turns twist diagrams in C into twist diagrams in D.
It reads the value at a projected twist and applies an exact functor
depending on the twist. At any **fixed** cut (one fixed by the
projection, along which the exact functor does not change up to iso),
this commutes with restriction.

This generality is for splitting external products: here the functor
takes external products with some spectator diagram evaluated at
another projected twist. Cuts internal to the main factor are fixed
(which uses that they do not affect the spectator).

`P.u`: the resulting exact functor between diagram categories.
`P.Fixes p`: fixes cut; `P.Frozen ps`: list of cuts.

See Coinc for comparing two Pulls, and Bridge for comparing tuples.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

structure Pull (T C D : Type*) [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category* C] [Abelian C] [Category* D] [Abelian D] where
  τ : TMap T T
  F : T ⥤ C ⥤ D
  left (t : T) : PreservesFiniteLimits (F.obj t)
  right (t : T) : PreservesFiniteColimits (F.obj t)

namespace Pull

attribute [instance] left right

variable {T C D : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category* C] [Abelian C] [Category* D] [Abelian D]
    (P : Pull T C D) {X Y : T ⥤ C} {p q : Cut T} {ps : List (Cut T)}

def u : (T ⥤ C) ⥤ (T ⥤ D) where
  obj X :=
    { obj := fun t => (P.F.obj t).obj (X.obj (P.τ t))
      map := fun {s t} f =>
        (P.F.map f).app _ ≫ (P.F.obj t).map (X.map (homOfLE (P.τ.monotone f.le)))
      map_id := fun t => by simp
      map_comp := fun f g => by
        rw [P.F.map_comp, NatTrans.comp_app, Category.assoc, Category.assoc,
          (P.F.map g).naturality_assoc, ← Functor.map_comp, ← X.map_comp]
        rfl }
  map f :=
    { app := fun t => (P.F.obj t).map (f.app (P.τ t))
      naturality := fun s t g => by
        dsimp
        rw [Category.assoc, (P.F.map g).naturality_assoc, ← Functor.map_comp,
          ← Functor.map_comp, f.naturality] }
  map_id _ := by ext t; exact (P.F.obj t).map_id _
  map_comp _ _ := by ext; exact Functor.map_comp _ _ _

lemma obj_obj (X : T ⥤ C) (t : T) :
    (P.u.obj X).obj t = (P.F.obj t).obj (X.obj (P.τ t)) := rfl

lemma obj_map (X : T ⥤ C) {s t : T} (f : s ⟶ t) :
    (P.u.obj X).map f =
      (P.F.map f).app _ ≫ (P.F.obj t).map (X.map (homOfLE (P.τ.monotone f.le))) := rfl

lemma map_app (f : X ⟶ Y) (t : T) :
    (P.u.map f).app t = (P.F.obj t).map (f.app (P.τ t)) := rfl

instance (t : T) : (P.F.obj t).Additive :=
  (P.F.obj t).additive_of_preserves_binary_products

instance : P.u.Additive where
  map_add := by
    intro X Y f g
    ext t
    exact (P.F.obj t).map_add

private lemma both : PreservesFiniteLimits P.u ∧ PreservesFiniteColimits P.u := by
  apply (P.u.exact_tfae.out 1 4).mp
  intro H h
  exact (IsSES.of_app (i := P.u.map H.f) (p := P.u.map H.g)
    fun t => (h.ses.app (P.τ t)).map (P.F.obj t)).shortExact

instance : PreservesFiniteLimits P.u := P.both.1
instance : PreservesFiniteColimits P.u := P.both.2

/-- A cut fixed by the pull. -/
structure Fixes (p : Cut T) : Prop where
  fixed : P.τ.lin p = p
  iso (t : T) : IsIso (P.F.map (homOfLE (le_add_of_nonneg_right (a := t) p.2)))

/-- A frozen list of cuts. -/
def Frozen (ps : List (Cut T)) : Prop :=
  ∀ p ∈ ps, P.Fixes p

variable {P}

namespace Fixes

lemma plus (h : P.Fixes p) (t : T) : P.τ (t + p) = P.τ t + p := by rw [P.τ.add, h.fixed]

lemma minus (h : P.Fixes p) (t : T) : P.τ (t + -(p : T)) = P.τ t + -(p : T) := by
  rw [P.τ.add, map_neg, h.fixed]

lemma iso' (h : P.Fixes p) {s t : T} (e : s + p = t) (f : s ⟶ t) :
    IsIso (P.F.map f) := by
  subst t
  exact h.iso s

lemma zero : P.Fixes 0 where
  fixed := map_zero _
  iso t := by
    have := isIso_homOfLE (add_zero t).symm
    exact inferInstanceAs (IsIso (P.F.map (homOfLE (add_zero t).ge)))

lemma add (h : P.Fixes p) (k : P.Fixes q) : P.Fixes (p + q) where
  fixed := (map_add _ _ _).trans (by rw [h.fixed, k.fixed]; rfl)
  iso t := by
    let a := homOfLE (le_add_of_nonneg_right (a := t) p.2)
    let b := homOfLE (add_le_add_right (show (p : T) ≤ (p : T) + q from
      le_add_of_nonneg_right q.2) t)
    have : IsIso (P.F.map a) := h.iso t
    have := k.iso' (add_assoc ..) b
    change IsIso (P.F.map (a ≫ b))
    rw [P.F.map_comp]
    infer_instance

end Fixes

section

variable {s t v a b c : T}

/-- Increase the functor and the input independently. -/
def move (P : Pull T C D) (X : T ⥤ C) (st : s ≤ t) (ab : a ≤ b) :
    (P.F.obj s).obj (X.obj a) ⟶ (P.F.obj t).obj (X.obj b) :=
  (P.F.map (homOfLE st)).app _ ≫ (P.F.obj t).map (X.map (homOfLE ab))

lemma move_iso (X : T ⥤ C) (st : s ≤ t) (h : IsIso (P.F.map (homOfLE st))) (ab : a = b) :
    IsIso (P.move X st ab.le) := by
  have := isIso_homOfLE ab
  unfold move
  infer_instance

@[reassoc]
lemma move_move (P : Pull T C D) (X : T ⥤ C)
    (st : s ≤ t) (ab : a ≤ b) (tv : t ≤ v) (bc : b ≤ c) :
    P.move X st ab ≫ P.move X tv bc = P.move X (st.trans tv) (ab.trans bc) := by
  unfold move
  rw [Category.assoc, NatTrans.naturality_assoc, ← Functor.map_comp, ← X.map_comp,
    ← Category.assoc, ← NatTrans.comp_app, ← P.F.map_comp]
  rfl

lemma move_square (P : Pull T C D) (X : T ⥤ C)
    (st : s ≤ t) (ab : a ≤ b) (tv : t ≤ v) (bc : b ≤ c)
    {r d} (sr : s ≤ r) (ad : a ≤ d) (rv : r ≤ v) (dc : d ≤ c) :
    P.move X st ab ≫ P.move X tv bc = P.move X sr ad ≫ P.move X rv dc := by
  rw [move_move, move_move]

@[reassoc]
lemma move_naturality (P : Pull T C D) (f : X ⟶ Y) (st : s ≤ t) (ab : a ≤ b) :
    P.move X st ab ≫ (P.F.obj t).map (f.app b) =
      (P.F.obj s).map (f.app a) ≫ P.move Y st ab := by
  unfold move
  rw [Category.assoc, NatTrans.naturality_assoc, ← Functor.map_comp, f.naturality,
    Functor.map_comp]

lemma move_refl (P : Pull T C D) (X : T ⥤ C) (s : T) (ab : a ≤ b) :
    P.move X (le_refl s) ab = (P.F.obj s).map (X.map (homOfLE ab)) := by
  simp [move]

lemma obj_move (P : Pull T C D) (X : T ⥤ C) (f : s ⟶ t) :
    (P.u.obj X).map f = P.move X f.le (P.τ.monotone f.le) := rfl

end

namespace Fixes

variable (h : P.Fixes p)

/-- Positive twist. -/
def rise (h : P.Fixes p) (X : T ⥤ C) :
    P.u.obj (tw X p) ≅ tw (P.u.obj X) p := by
  let f : P.u.obj (tw X p) ⟶ tw (P.u.obj X) p :=
    { app := fun t => P.move X (le_add_of_nonneg_right p.2) (h.plus t).ge
      naturality := fun s t g => P.move_square X g.le
        (add_le_add_left (P.τ.monotone g.le) (p : T))
        (le_add_of_nonneg_right p.2) (h.plus t).ge
        (le_add_of_nonneg_right p.2) (h.plus s).ge
        (add_le_add_left g.le (p : T)) (P.τ.monotone (add_le_add_left g.le (p : T))) }
  have : ∀ t, IsIso (f.app t) := fun t =>
    move_iso X (le_add_of_nonneg_right p.2) (h.iso t) (h.plus t).symm
  have := NatIso.isIso_of_isIso_app f
  exact asIso f

lemma rise_hom_app (X : T ⥤ C) (t : T) :
    (h.rise X).hom.app t = P.move X (le_add_of_nonneg_right p.2) (h.plus t).ge := rfl

@[reassoc]
lemma rise_map (f : X ⟶ Y) :
    (h.rise X).hom ≫ twMap (P.u.map f) p =
      P.u.map (twMap f p) ≫ (h.rise Y).hom := by
  ext t
  exact P.move_naturality f (le_add_of_nonneg_right p.2) (h.plus t).ge

@[reassoc]
lemma out_rise (X : T ⥤ C) :
    P.u.map (outMul X p) ≫ (h.rise X).hom = outMul (P.u.obj X) p := by
  ext t
  have hp := fun s : T => le_add_of_nonneg_right (a := s) p.2
  have e := P.move_move X (le_refl t) (hp (P.τ t)) (hp t) (h.plus t).ge
  rw [move_refl] at e
  exact e

/-- Negative twist. -/
def dip (h : P.Fixes p) (X : T ⥤ C) :
    tw (P.u.obj X) (-(p : T)) ≅ P.u.obj (tw X (-(p : T))) := by
  have hp := fun s : T => add_le_of_nonpos_right (a := s) (neg_nonpos.mpr p.2)
  let f : tw (P.u.obj X) (-(p : T)) ⟶ P.u.obj (tw X (-(p : T))) :=
    { app := fun t => P.move X (hp t) (h.minus t).le
      naturality := fun s t g => P.move_square X
        (add_le_add_left g.le (-(p : T))) (P.τ.monotone (add_le_add_left g.le (-(p : T))))
        (hp t) (h.minus t).le (hp s) (h.minus s).le
        g.le (add_le_add_left (P.τ.monotone g.le) (-(p : T))) }
  have : ∀ t, IsIso (f.app t) := fun t =>
    move_iso X (hp t) (h.iso' (by simp) _) (h.minus t)
  have := NatIso.isIso_of_isIso_app f
  exact asIso f

lemma dip_hom_app (X : T ⥤ C) (t : T) :
    (h.dip X).hom.app t =
      P.move X (add_le_of_nonpos_right (neg_nonpos.mpr p.2)) (h.minus t).le := rfl

@[reassoc]
lemma dip_map (f : X ⟶ Y) :
    (h.dip X).hom ≫ P.u.map (twMap f (-(p : T))) =
      twMap (P.u.map f) (-(p : T)) ≫ (h.dip Y).hom := by
  ext t
  exact P.move_naturality f (add_le_of_nonpos_right (neg_nonpos.mpr p.2)) (h.minus t).le

@[reassoc]
lemma dip_in (X : T ⥤ C) :
    (h.dip X).hom ≫ P.u.map (inMul X p) = inMul (P.u.obj X) p := by
  ext t
  have hp := fun s : T => add_le_of_nonpos_right (a := s) (neg_nonpos.mpr p.2)
  have e := P.move_move X (hp t) (h.minus t).le (le_refl t) (hp (P.τ t))
  rw [move_refl] at e
  exact e

include h

lemma reg (hx : QSlot.Reg X p) : QSlot.Reg (P.u.obj X) p := by
  intro t
  rw [QSlot.inc, obj_map]
  have := h.iso' (sub_add_cancel t _) (homOfLE (sub_le_self t p.2))
  have := hx.mono_map (homOfLE (P.τ.monotone (sub_le_self t p.2))) (by
    rw [P.τ.sub, h.fixed, sub_add_cancel])
  exact inferInstanceAs (Mono ((P.F.map (homOfLE (sub_le_self t p.2))).app _ ≫
    (P.F.obj t).map (X.map (homOfLE (P.τ.monotone (sub_le_self t p.2))))))

lemma quotient (X : T ⥤ C) :
    QSlot.IsQuotient (P.u.obj X) [p] (P.u.map (QSlot.π X [p])) := by
  intro t
  have eq : P.τ (t - p) + p = P.τ t := by rw [P.τ.sub, h.fixed, sub_add_cancel]
  have ex : ExactPair (QSlot.inc (P.u.obj X) p t)
      ((P.u.map (QSlot.π X [p])).app t) := by
    rw [QSlot.inc, obj_map]
    have := h.iso' (sub_add_cancel t _) (homOfLE (sub_le_self t p.2))
    exact (exactPair_epi_comp_iff
      ((P.F.map (homOfLE (sub_le_self t p.2))).app _)).mpr
      ((QSlot.exact_π_app' X p eq.le eq.ge).map (P.F.obj t))
  refine ⟨?_, inferInstance, fun f hf => ?_⟩
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact ex.zero
  · exact ⟨ex.desc f (hf _ (by simp)), ex.g_desc _ _⟩

end Fixes

namespace Frozen

lemma tail (h : P.Frozen (p :: ps)) : P.Frozen ps :=
  fun _ hq => h _ (List.mem_cons_of_mem _ hq)

lemma sum (h : P.Frozen ps) : P.Fixes ps.sum := by
  induction ps with
  | nil => simpa using Fixes.zero (P := P)
  | cons p ps ih => simpa using (h p (by simp)).add (ih h.tail)

lemma quotient (h : P.Frozen ps) (X : T ⥤ C) :
    QSlot.IsQuotient (P.u.obj X) ps (P.u.map (QSlot.π X ps)) := by
  induction ps with
  | nil =>
    rw [QSlot.π_nil]
    erw [P.u.map_id]
    exact QSlot.isQuotient_nil _
  | cons p ps ih =>
    have a := (h p (by simp)).quotient (QSlot X ps)
    rw [QSlot.π_cons, QSlot.π_nil] at a
    erw [Category.id_comp] at a
    rw [QSlot.π_cons]
    erw [P.u.map_comp]
    exact (ih h.tail).comp a

def iso (h : P.Frozen ps) (X : T ⥤ C) :
    P.u.obj (QSlot X ps) ≅ QSlot (P.u.obj X) ps :=
  (h.quotient X).iso (QSlot.π_isQuotient _ _)

@[reassoc (attr := simp)]
lemma π_iso_hom (h : P.Frozen ps) (X : T ⥤ C) :
    P.u.map (QSlot.π X ps) ≫ (h.iso X).hom = QSlot.π (P.u.obj X) ps := by
  simp [iso]

@[reassoc (attr := simp)]
lemma π_iso_inv (h : P.Frozen ps) (X : T ⥤ C) :
    QSlot.π (P.u.obj X) ps ≫ (h.iso X).inv = P.u.map (QSlot.π X ps) := by
  simp [iso]

lemma regular (h : P.Frozen ps) (x : QSlot.Regular X ps) :
    QSlot.Regular (P.u.obj X) ps := by
  intro p qs sub
  have g : P.Frozen (p :: qs) := fun _ hq => h _ (sub.subset hq)
  exact ((g p (by simp)).reg (x _ _ sub)).of_iso (g.tail.iso X)

end Frozen

section

variable (τ : TMap T T) (L : C ⥤ D) [PreservesFiniteLimits L] [PreservesFiniteColimits L]

/-- Pull along a fixed functor, e.g. forgetful. -/
def const : Pull T C D where
  τ := τ
  F := (Functor.const T).obj L
  left _ := inferInstanceAs (PreservesFiniteLimits L)
  right _ := inferInstanceAs (PreservesFiniteColimits L)

lemma const_fixes (h : τ.lin p = p) : (const τ L).Fixes p :=
  ⟨h, fun _ => inferInstanceAs (IsIso (𝟙 L))⟩

end

end Pull

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
