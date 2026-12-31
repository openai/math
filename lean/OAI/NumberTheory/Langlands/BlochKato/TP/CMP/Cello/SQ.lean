module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Ob

/-!
# Subquotients with ambient representatives

`SQ` numerator and denominator are arbitrary submodules,
so an admissible class is represented at the ambient level by
x in num, vanishing iff x is in den. We work mostly with these
conditions at representative level and then produce actual objects
and morphisms (`ob`, `lift`, `via`, `push`, `incl`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


open Function

@[ext]
structure SQ (R M : Type) [Ring R] [AddCommGroup M] [Module R M] where
  num : Submodule R M
  den : Submodule R M

namespace SQ

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
variable (s : SQ R M)

def sub := s.den.comap s.num.subtype

def ob : Ob R := Ob.of R (s.num ⧸ s.sub)

def mkLin : s.num →ₗ[R] s.ob := s.sub.mkQ

lemma mkLin_surj : Surjective s.mkLin := s.sub.mkQ_surjective

open scoped Classical in
def cls (x : M) : s.ob := if hx : x ∈ s.num then s.mkLin ⟨x,hx⟩ else 0

lemma cls_coe (x : s.num) : s.cls x = s.mkLin x :=
  dite_eq_left x.property

lemma exists_cls (v : s.ob) : ∃ x ∈ s.num, s.cls x = v := by
  obtain ⟨x,rfl⟩ := s.mkLin_surj v
  exact ⟨x,x.property,s.cls_coe x⟩

variable {x y : M}

lemma cls_val (hx : x ∈ s.num) : s.cls x = s.mkLin ⟨x,hx⟩ :=
  s.cls_coe ⟨x,hx⟩

@[simp] lemma cls_zero : s.cls 0 = 0 :=
  (s.cls_coe 0).trans (map_zero _)

lemma cls_add (hx : x ∈ s.num) (hy : y ∈ s.num) :
    s.cls (x+y) = s.cls x + s.cls y := by
  rw [s.cls_val hx,s.cls_val hy, ← map_add]
  exact s.cls_coe (⟨x,hx⟩ + ⟨y,hy⟩)

lemma cls_sub (hx : x ∈ s.num) (hy : y ∈ s.num) :
    s.cls (x-y) = s.cls x - s.cls y := by
  rw [s.cls_val hx,s.cls_val hy, ← map_sub]
  exact s.cls_coe (⟨x,hx⟩ - ⟨y,hy⟩)

lemma cls_smul (a : R) (hx : x ∈ s.num) : s.cls (a • x) = a • s.cls x := by
  rw [s.cls_val hx,← map_smul]
  exact s.cls_coe (a • (⟨x,hx⟩ : s.num))

lemma cls_eq_zero (hx : x ∈ s.num) :
    s.cls x = 0 ↔ x ∈ s.den := by
  rw [s.cls_val hx]
  exact Submodule.Quotient.mk_eq_zero _

lemma cls_eq (hx : x ∈ s.num) (hy : y ∈ s.num) :
    s.cls x = s.cls y ↔ x - y ∈ s.den := by
  rw [← sub_eq_zero, ← s.cls_sub hx hy, s.cls_eq_zero (s.num.sub_mem hx hy)]

lemma subsingleton_iff : Subsingleton s.ob ↔ s.num ≤ s.den := by
  constructor
  · exact fun h _ hx => (s.cls_eq_zero hx).mp (h.allEq _ _)
  · intro h
    suffices z : ∀ v : s.ob, v = 0 from ⟨fun a b => (z a).trans (z b).symm⟩
    intro v
    obtain ⟨x,hx,rfl⟩ := s.exists_cls v
    exact (s.cls_eq_zero hx).mpr (h hx)

variable {N : Type} [AddCommGroup N] [Module R N]

lemma ext_lin {f g : s.ob →ₗ[R] N}
    (h : ∀ x ∈ s.num, f (s.cls x) = g (s.cls x)) : f = g := by
  apply LinearMap.ext
  intro v
  obtain ⟨x,hx,rfl⟩ := s.exists_cls v
  exact h _ hx

lemma inj {f : s.ob →ₗ[R] N}
    (h : ∀ x ∈ s.num, f (s.cls x) = 0 → x ∈ s.den) : Injective f := by
  refine (injective_iff_map_eq_zero f).mpr (fun v => ?_)
  obtain ⟨x,hx,rfl⟩ := s.exists_cls v
  exact fun hz => (s.cls_eq_zero hx).mpr (h x hx hz)

def lift (f : s.num →ₗ[R] N) (h : ∀ x : s.num, (x:M) ∈ s.den → f x = 0) :
    s.ob →ₗ[R] N :=
  s.sub.liftQ f (fun x => h x)

lemma lift_cls (f : s.num →ₗ[R] N) (h) (hx : x ∈ s.num) :
    s.lift f h (s.cls x) = f ⟨x,hx⟩ := by rw [s.cls_val hx]; rfl

variable (t : SQ R N)

/-- A graph at ambient level inducing values on classes. -/
structure Graph (g : M → N → Prop) : Prop where
  total : ∀ x ∈ s.num, ∃ y ∈ t.num, g x y
  add : ∀ {x y x' y'}, g x y → g x' y' → g (x+x') (y+y')
  smul : ∀ a : R, ∀ {x y}, g x y → g (a • x) (a • y)
  zero : ∀ x ∈ s.num, ∀ y ∈ t.num, g x y → x ∈ s.den → y ∈ t.den

namespace Graph

variable {s t} {g : M → N → Prop} (h : s.Graph t g)

include h

lemma unique {u v : N} (hx : x ∈ s.num) (hu : u ∈ t.num) (hv : v ∈ t.num)
    (gu : g x u) (gv : g x v) : t.cls u = t.cls v := by
  have ge := h.add gu (h.smul (-1) gv)
  rw [neg_one_smul,neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at ge
  exact (t.cls_eq hu hv).mpr
    (h.zero _ (s.num.sub_mem hx hx) _ (t.num.sub_mem hu hv) ge (by simp))

lemma realized : ∃ f : s.ob →ₗ[R] t.ob,
    ∀ x ∈ s.num, ∀ u ∈ t.num, g x u → f (s.cls x) = t.cls u := by
  choose r hr gr using fun x : s.num => h.total x x.property
  let f : s.num →ₗ[R] t.ob :=
    { toFun := fun x => t.cls (r x)
      map_add' := fun x y => by
        rw [← t.cls_add (hr x) (hr y)]
        exact h.unique (x+y).property (hr _) (t.num.add_mem (hr x) (hr y))
          (gr _) (h.add (gr x) (gr y))
      map_smul' := fun a x => by
        change _ = a • _
        rw [← t.cls_smul a (hr x)]
        exact h.unique (a • x).property (hr _) (t.num.smul_mem a (hr x))
          (gr _) (h.smul a (gr x)) }
  refine ⟨s.lift f (fun x hx => (t.cls_eq_zero (hr x)).mpr
      (h.zero x x.property _ (hr x) (gr x) hx)), fun x hx u hu ge => ?_⟩
  rw [s.lift_cls f _ hx]
  exact h.unique hx (hr ⟨x,hx⟩) hu (gr ⟨x,hx⟩) ge

def via : s.ob →ₗ[R] t.ob := h.realized.choose

lemma via_cls {u : N} (hx : x ∈ s.num) (hu : u ∈ t.num) (ge : g x u) :
    h.via (s.cls x) = t.cls u :=
  h.realized.choose_spec x hx u hu ge

end Graph

structure Respects (f : M →ₗ[R] N) : Prop where
  num : ∀ ⦃x⦄, x ∈ s.num → f x ∈ t.num
  den : ∀ ⦃x⦄, x ∈ s.num → x ∈ s.den → f x ∈ t.den

def push (f : M →ₗ[R] N) (h : s.Respects t f) : s.ob →ₗ[R] t.ob :=
  s.lift (t.mkLin.comp (f.restrict h.num)) (by
    intro x hx
    rw [LinearMap.comp_apply, ← t.cls_coe]
    exact (t.cls_eq_zero (h.num x.property)).mpr (h.den x.property hx))

lemma push_cls (f : M →ₗ[R] N) (h) (hx : x ∈ s.num) :
    s.push t f h (s.cls x) = t.cls (f x) := by
  rw [push, s.lift_cls _ _ hx, t.cls_val (h.num hx)]
  rfl

lemma push_inj (f : M →ₗ[R] N) (h)
    (hi : ∀ x ∈ s.num, f x ∈ t.den → x ∈ s.den) :
    Injective (s.push t f h) :=
  s.inj fun x hx hz => hi x hx (by rwa [s.push_cls t _ _ hx, t.cls_eq_zero (h.num hx)] at hz)

lemma push_surj (f : M →ₗ[R] N) (h)
    (he : ∀ y ∈ t.num, ∃ x ∈ s.num, f x - y ∈ t.den) :
    Surjective (s.push t f h) := by
  intro v
  obtain ⟨y,hy,rfl⟩ := t.exists_cls v
  obtain ⟨x,hx,hxy⟩ := he y hy
  exact ⟨s.cls x, (s.push_cls t f h hx).trans ((t.cls_eq (h.num hx) hy).mpr hxy)⟩

instance : PartialOrder (SQ R M) where
  le s t := s.num ≤ t.num ∧ s.den ≤ t.den
  le_refl _ := ⟨le_rfl,le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1,h.2.trans k.2⟩
  le_antisymm _ _ h k := SQ.ext (le_antisymm h.1 k.1) (le_antisymm h.2 k.2)

variable {s} {u v : SQ R M}

def incl (h : s ≤ u) : s.ob →ₗ[R] u.ob :=
  s.push u LinearMap.id ⟨fun _ hx => h.1 hx,fun _ _ hx => h.2 hx⟩

lemma incl_cls (h : s ≤ u) (hx : x ∈ s.num) : incl h (s.cls x) = u.cls x :=
  s.push_cls _ _ _ hx

lemma incl_trans (h : s ≤ u) (k : u ≤ v) :
    incl (h.trans k) = (incl k).comp (incl h) :=
  s.ext_lin (fun x hx => by rw [incl_cls _ hx, LinearMap.comp_apply, incl_cls _ hx,
    incl_cls _ (h.1 hx)])

lemma incl_inj (h : s ≤ u)
    (hi : ∀ x ∈ s.num, x ∈ u.den → x ∈ s.den) :
    Injective (incl h) :=
  s.push_inj _ _ _ hi

lemma incl_surj (h : s ≤ u)
    (he : ∀ y ∈ u.num, ∃ x ∈ s.num, x - y ∈ u.den) :
    Surjective (incl h) :=
  s.push_surj _ _ _ he

lemma incl_exact (h : s ≤ u) (k : u ≤ v)
    (hzero : s.num ≤ v.den)
    (hx : ∀ y ∈ u.num, y ∈ v.den → ∃ x ∈ s.num, x - y ∈ u.den) :
    Exact (incl h) (incl k) := by
  intro a
  constructor
  · obtain ⟨y,hy,rfl⟩ := u.exists_cls a
    rw [incl_cls k hy,v.cls_eq_zero (k.1 hy)]
    intro hz
    obtain ⟨x,hx,hxy⟩ := hx y hy hz
    exact ⟨s.cls x,(incl_cls h hx).trans ((u.cls_eq (h.1 hx) hy).mpr hxy)⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨x,hx,rfl⟩ := s.exists_cls a
    rw [incl_cls h hx,incl_cls k (h.1 hx),v.cls_eq_zero (k.1 (h.1 hx))]
    exact hzero hx

lemma incl_ses (h : s ≤ u) (k : u ≤ v)
    (left : s.den = u.den) (right : u.num = v.num) (center : s.num = u.num ⊓ v.den) :
    SES (incl h) (incl k) := by
  refine ⟨incl_inj h (by rw [left]; exact fun _ _ => id),
    incl_exact h k (by rw [center]; exact inf_le_right) (fun y hy hz =>
      ⟨y,by rw [center]; exact ⟨hy,hz⟩,by simp⟩),
    incl_surj k (fun y hy => ⟨y,by rwa [right],by simp⟩)⟩

end SQ

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
