module
public import OAI.NumberTheory.BSD.AG.Space.Limits
public import Mathlib.Topology.Sets.Opens

/-!
# Point topology and opens
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG
open Filter Topology

/-- Total set of test points. -/
structure Point (X : Space) where
  R : LR
  x : X R

variable {A : Type} [CommRing A] {X Y Z : Space}

@[implicit_reducible] def Hom.point (f : Hom X Y) : Point X → Point Y :=
  fun p => ⟨p.R,f p.x⟩

@[simp] theorem Hom.point_x (f : Hom X Y) (p : Point X) :
    (f.point p).x = f p.x := rfl

instance : TopologicalSpace (Point X) where
  IsOpen U := ∀ ⦃A : Type⦄ [CommRing A] (f : Hom (Spec A) X) (p : Point (Spec A)), f.point p ∈ U →
    ∃ s : A, IsUnit (p.x s) ∧ ∀ q : Point (Spec A), IsUnit (q.x s) → f.point q ∈ U
  isOpen_univ := by
    intro A _ f p _
    exact ⟨1, by simp, fun _ _ => trivial⟩
  isOpen_inter U V h k := by
    rintro A _ f p ⟨x,y⟩
    obtain ⟨s,us,hs⟩ := h f p x
    obtain ⟨t,ut,ht⟩ := k f p y
    refine ⟨s*t, by rw [map_mul]; exact us.mul ut, fun q uq => ?_⟩
    rw [map_mul, IsUnit.mul_iff] at uq
    exact ⟨hs q uq.1, ht q uq.2⟩

  isOpen_sUnion S h := by
    rintro A _ f p ⟨U,hU,x⟩
    obtain ⟨s,us,hs⟩ := h U hU f p x
    exact ⟨s,us,fun q uq => ⟨U,hU,hs q uq⟩⟩

theorem isOpen_point_iff {U : Set (Point X)} :
    IsOpen U ↔ ∀ ⦃A : Type⦄ [CommRing A] (f : Hom (Spec A) X) (p : Point (Spec A)), f.point p ∈ U →
      ∃ s : A, IsUnit (p.x s) ∧ ∀ q : Point (Spec A), IsUnit (q.x s) → f.point q ∈ U :=
  Iff.rfl

theorem Hom.continuous_point (f : Hom X Y) : Continuous f.point := by
  constructor
  intro U h
  apply isOpen_point_iff.mpr
  intro A _ g
  exact isOpen_point_iff.mp h (f.comp g)

theorem principal_at {U : Set (Point (Spec A))} (h : IsOpen U) (p) (hp : p ∈ U) :
    ∃ s : A, IsUnit (p.x s) ∧ ∀ q : Point (Spec A), IsUnit (q.x s) → q ∈ U :=
  isOpen_point_iff.mp h (Hom.id _) p hp

abbrev Open (X : Space) := TopologicalSpace.Opens (Point X)

namespace Open

@[implicit_reducible] def piece (U : Open X) : Piece X where
  has {R} x := (⟨R,x⟩ : Point X) ∈ U

  stable {R T x} hx i := by
    obtain ⟨s,hs,H⟩ :=
      isOpen_point_iff.mp U.2 (test x) ⟨R,RingHom.id R⟩
        (by simpa [Hom.point] using hx)
    exact H ⟨T,i⟩ ((show IsUnit s from hs).map i)

@[implicit_reducible] def space (U : Open X) : Space := U.piece.space

@[implicit_reducible] def incl (U : Open X) : Hom U.space X := U.piece.incl

@[implicit_reducible] def lift (U : Open X) (f : Hom Y X) (h : ∀ p, f.point p ∈ U) : Hom Y U.space :=
  U.piece.lift f (fun {R} x => h ⟨R,x⟩)

@[simp] theorem incl_apply (U : Open X) {R} (x : U.space R) :
    U.incl x = x.1 := rfl

instance [Over A X] (U : Open X) : Over A U.space :=
  overVia A U.incl

@[implicit_reducible] def map {U V : Open X} (h : U ≤ V) : Hom U.space V.space :=
  V.lift U.incl (fun p => h p.x.property)

end Open

@[implicit_reducible] def Hom.pre (f : Hom X Y) (U : Open Y) : Open X :=
  ⟨_,U.2.preimage f.continuous_point⟩


@[simp] theorem Hom.mem_pre {f : Hom X Y} {U : Open Y} {p : Point X} :
    p ∈ f.pre U ↔ f.point p ∈ U := Iff.rfl

@[implicit_reducible] def Hom.restrict (f : Hom X Y) (U : Open Y) :
    Hom (f.pre U).space U.space :=
  U.lift (f.comp (f.pre U).incl) (fun p => p.x.property)

theorem reg_iff {s : Val X} :
    Reg s ↔ ∀ ⦃A : Type⦄ [CommRing A] (f : Hom (Spec A) X),
      Rep (fun _ i => s (f i)) :=
  ⟨by intro h A _ f; exact h f.isPlot,
   by intro h A _ p hp; exact h (ofPlot hp)⟩

/-- Local regularity of a scalar s on X at the test point p. -/
def RegAt (p : Point X) (s : Val X) : Prop :=
  ∃ U : Open X, p ∈ U ∧ Reg (U.incl.val s)

variable {s t : Val X} {p : Point X}

theorem Reg.regAt (h : Reg s) (p : Point X) : RegAt p s :=
  ⟨⊤,trivial,h.pull _⟩

theorem reg_iff_regAt : Reg s ↔ ∀ p, RegAt p s := by
  refine ⟨fun h => h.regAt, fun h => reg_iff.mpr ?_⟩
  intro A _ f
  apply Rep.locality
  intro R i
  let p : Point (Spec A) := ⟨R,i⟩
  obtain ⟨U,hU,hs⟩ := h (f.point p)
  obtain ⟨a,ha,ha'⟩ := isOpen_point_iff.mp U.2 f p hU

  refine ⟨a,ha,?_⟩
  intro B _ g hg
  exact reg_iff.mp hs (U.lift (f.comp (Spec.map g))
    (fun q => ha' ((Spec.map g).point q) (hg.map q.x)))

namespace RegAt

theorem zero : RegAt p 0 := Reg.regAt (regRing X).zero_mem p
theorem one : RegAt p 1 := Reg.regAt (regRing X).one_mem p

theorem shrink {U V : Open X} (hs : Reg (V.incl.val s)) (h : U ≤ V) :
    Reg (U.incl.val s) :=
  hs.pull (Open.map h)

theorem add (h : RegAt p s) (k : RegAt p t) : RegAt p (s+t) := by
  obtain ⟨U,hU,hs⟩ := h
  obtain ⟨V,hV,ht⟩ := k
  exact ⟨U ⊓ V,⟨hU,hV⟩,(regRing _).add_mem
    (shrink hs (U := U ⊓ V) inf_le_left) (shrink ht inf_le_right)⟩

theorem mul (h : RegAt p s) (k : RegAt p t) : RegAt p (s*t) := by
  obtain ⟨U,hU,hs⟩ := h
  obtain ⟨V,hV,ht⟩ := k
  exact ⟨U ⊓ V,⟨hU,hV⟩,(regRing _).mul_mem
    (shrink hs (U := U ⊓ V) inf_le_left) (shrink ht inf_le_right)⟩

theorem neg (h : RegAt p s) : RegAt p (-s) := by
  obtain ⟨U,hU,hs⟩ := h
  exact ⟨U,hU,(regRing _).neg_mem hs⟩


theorem eventually (h : RegAt p s) : ∀ᶠ q in 𝓝 p, RegAt q s := by
  obtain ⟨U,hU,h⟩ := h
  exact mem_of_superset (U.2.mem_nhds hU) (fun q hq => ⟨U,hq,h⟩)

theorem congr (h : RegAt p s) (he : ∀ᶠ q in 𝓝 p, s q.x = t q.x) :
    RegAt p t := by
  obtain ⟨U,hU,hs⟩ := h
  obtain ⟨V,hV,hV',hv⟩ := mem_nhds_iff.mp he
  let W : Open X := U ⊓ ⟨V,hV'⟩
  refine ⟨W,⟨hU,hv⟩, ?_⟩
  have e : W.incl.val s = W.incl.val t :=
    Val.ext _ _ fun {_} x => hV x.property.2
  rw [← e]
  exact shrink hs inf_le_left

theorem pull {s : Val Y} {f : Hom X Y} (h : RegAt (f.point p) s) :
    RegAt p (f.val s) := by
  obtain ⟨U,hU,hs⟩ := h
  exact ⟨f.pre U,hU,hs.pull (f.restrict U)⟩

end RegAt

def regAtRing (p : Point X) : Subring (Val X) where
  carrier := {s | RegAt p s}
  zero_mem' := RegAt.zero
  one_mem' := RegAt.one
  add_mem' := RegAt.add
  mul_mem' := RegAt.mul
  neg_mem' := RegAt.neg


theorem RegAt.eventually_unit (h : RegAt p s) (hp : IsUnit (s p.x)) :
    ∀ᶠ q in 𝓝 p, IsUnit (s q.x) := by
  obtain ⟨U,hU,hs⟩ := h
  have op : IsOpen {q : Point X | q ∈ U ∧ IsUnit (s q.x)} := by
    apply isOpen_point_iff.mpr
    rintro A _ f t ⟨ht,ht'⟩
    obtain ⟨a,ha,ha'⟩ := isOpen_point_iff.mp U.2 f t ht
    let g := U.lift (f.comp (Spec.map (away a)))
      (fun q => ha' ((Spec.map (away a)).point q) ((unit_away a).map q.x))
    obtain ⟨b,hb⟩ := reg_iff.mp hs g
    obtain ⟨⟨c,m⟩,eq⟩ := IsLocalization.surj (Submonoid.powers a) b
    change b * away a m.val = away a c at eq
    have eu (q : Point (Spec A)) (hq : IsUnit (q.x a)) :
        IsUnit (s (f.point q).x) ↔ IsUnit (q.x c) := by
      obtain ⟨i,hi⟩ := factor_away hq
      have e := hb q.R i
      change s (f (i.comp (away a))) = i b at e
      have um : IsUnit (i (away a m.val)) :=
        (IsLocalization.map_units (Localization.Away a) m).map i
      change IsUnit (s (f q.x)) ↔ _
      rw [← hi, e, RingHom.comp_apply, ← eq, map_mul, IsUnit.mul_iff, and_iff_left um]

    refine ⟨a*c, by rw [map_mul]; exact ha.mul ((eu t ha).mp ht'), ?_⟩
    intro q hq
    rw [map_mul, IsUnit.mul_iff] at hq
    exact ⟨ha' q hq.1, (eu q hq.1).mpr hq.2⟩
  exact mem_of_superset (op.mem_nhds (show p ∈ _ from ⟨hU,hp⟩)) (fun _ => And.right)

def Val.inv (s : Val X) : Val X :=
  .ofFun (fun x => Ring.inverse (s x))

theorem Reg.inv {s : Val X} (h : Reg s) (hu : ∀ p : Point X, IsUnit (s p.x)) :
    Reg (s.inv) := by
  rw [reg_iff]
  intro A _ f
  obtain ⟨a,ha⟩ := reg_iff.mp h f
  have ua : IsUnit a := isUnit_of_lr fun R i => ha R i ▸ hu (f.point ⟨R,i⟩)
  refine ⟨Ring.inverse a,fun R i => ?_⟩
  change Ring.inverse (s (f i)) = i (Ring.inverse a)
  dsimp only at ha
  rw [ha]
  exact left_inv_eq_right_inv (Ring.inverse_mul_cancel _ (ua.map i))
    (by rw [← map_mul,Ring.mul_inverse_cancel _ ua,map_one])


theorem RegAt.inv (h : RegAt p s) (hp : IsUnit (s p.x)) : RegAt p (s.inv) := by
  obtain ⟨V,hV,hV',hv⟩ := mem_nhds_iff.mp (h.eventually_unit hp)
  obtain ⟨U,hU,hs⟩ := h
  let W : Open X := U ⊓ ⟨V,hV'⟩
  refine ⟨W,⟨hU,hv⟩,(RegAt.shrink hs inf_le_left).inv ?_⟩
  exact fun q => hV q.x.property.2

/-- Quasi-compact semi-separated spaces: affine diagonal, finite affine
open cover. -/
class QCS (X : Space) : Prop where
  diag : ((Hom.id X).pair (Hom.id X)).IsAff
  cover : ∃ n : ℕ, ∃ U : Fin n → Open X, (∀ i, Affine (U i).space) ∧
    ∀ p : Point X, ∃ i, p ∈ U i

end OAI.NumberTheory.BSD.AG
