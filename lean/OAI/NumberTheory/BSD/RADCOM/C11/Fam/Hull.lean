module
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Minimal
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Primitive

/-!
# Small hull of commuting operators

Construct the smallest actor ring containing a small set of
commuting operators and all complex scalars. The result is
inverse-closed; uncountability then gives free frames.
-/

public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

open AG CategoryTheory

section Actor
variable {C : Sheet} [C.Linear KB] {W : C.Ob}

structure Actor (W : C.Ob) where
  A : Type
  [ring : CommRing A]
  [alg : Algebra KB A]
  ff : (Spec KB A).FF
  act : A →ₐ[KB] W.End

attribute [instance] Actor.ring Actor.alg

variable {X : Space KB}

abbrev Actor.op (r : Actor W) (y : Spec KB r.A ⟶ X) : Op W X where
  A := r.A
  y := y
  ff := r.ff
  act := r.act

abbrev Op.actor (P : Op W X) : Actor W where
  A := P.A
  ff := P.ff
  act := P.act

variable [C.Linear ℂ]

structure Actor.Strong (r : Actor W) : Prop where
  inj : Function.Injective r.act
  refl : ∀ a, IsUnit (r.act a) → IsUnit a
  scal (t : ℂ) : algebraMap ℂ W.End t ∈ Set.range r.act

structure Actor.Hull (r : Actor W) (s : Set W.End) : Prop extends r.Strong where
  mem : s ⊆ Set.range r.act
  fromInv (a) : FromInv (s ∪ Set.range (algebraMap ℂ W.End)) (r.act a)

end Actor

local instance : Uncountable ℂ := Complex.ofReal_injective.uncountable

private theorem ring_lift {A B D : Type*} [Ring A] [Ring B] [Ring D]
    (f : B →+* D) (inj : Function.Injective f) (g : A →+* D)
    (h : ∀ a, g a ∈ Set.range f) :
    ∃ φ : A →+* B, ∀ a, f (φ a) = g a := by
  choose b hb using h
  exact ⟨{ toFun := b
           map_one' := inj (by simp [hb])
           map_zero' := inj (by simp [hb])
           map_mul' := fun _ _ => inj (by simp [hb])
           map_add' := fun _ _ => inj (by simp [hb]) }, hb⟩

section
variable {C : Sheet} [C.Linear KB] [C.Linear ℂ] {W : C.Ob}
variable {r : Actor W}

theorem Actor.Strong.units_sub [C.Length] [C.Ranked] (h : r.Strong) (a : r.A) :
    ∃ u v : r.Aˣ, a = u - (v : r.A) := by
  obtain ⟨f,-⟩ := ring_lift r.act.toRingHom h.inj _ h.scal
  exact ActorRing.units_sub r.act.toRingHom f h.refl a

theorem Actor.Strong.lift {B : Type*} [Ring B] [Algebra KB B]
    (h : r.Strong) (f : B →ₐ[KB] W.End) (hf : ∀ a, f a ∈ Set.range r.act) :
    ∃ φ : B →ₐ[KB] r.A, ∀ a, r.act (φ a) = f a := by
  obtain ⟨φ,hφ⟩ := ring_lift r.act.toRingHom h.inj f.toRingHom hf
  exact ⟨⟨φ, fun x => h.inj ((hφ _).trans ((f.commutes x).trans
    (r.act.commutes x).symm))⟩, hφ⟩

theorem Actor.Hull.gen {s : Set W.End} (h : r.Hull s) (t : Set r.A)
    (gen : ∀ x ∈ s, ∃ a, FromInv t a ∧ r.act a = x)
    (scal : ∀ z : ℂ, ∃ a, FromInv t a ∧ r.act a = algebraMap ℂ W.End z) :
    GenInv t := by
  intro a
  have aux : ∀ x ∈ s ∪ Set.range (algebraMap ℂ W.End),
      ∃ a, FromInv t a ∧ r.act a = x := by
    rintro _ (hx|⟨z,rfl⟩)
    · exact gen _ hx
    · exact scal _
  obtain ⟨b,hb,e⟩ := (h.fromInv a).lift r.act h.refl aux
  exact h.inj e ▸ hb

end

namespace FromInv

variable {R : Type*} [Ring R]

private inductive Expr (ι : Type)
  | var : ι → Expr ι
  | zero
  | one
  | add : Expr ι → Expr ι → Expr ι
  | neg : Expr ι → Expr ι
  | mul : Expr ι → Expr ι → Expr ι
  | inv : Expr ι → Expr ι

private def eval {ι : Type} (x : ι → R) : Expr ι → R
  | .var i => x i
  | .zero => 0
  | .one => 1
  | .add a b => eval x a + eval x b
  | .neg a => -(eval x a)
  | .mul a b => eval x a * eval x b
  | .inv a => Ring.inverse (eval x a)

private theorem range_eval (s : Set R) {ι : Type} (x : ι → R) (h : s ⊆ Set.range x) :
    (subring s : Set R) ⊆ Set.range (eval x) := by
  intro a (ha : FromInv s _)
  induction ha with
  | of hx =>
    obtain ⟨i,rfl⟩ := h hx
    exact ⟨.var i, by simp [eval]⟩
  | zero => exact ⟨.zero, by simp [eval]⟩
  | one => exact ⟨.one, by simp [eval]⟩
  | add _ _ ih ik =>
    obtain ⟨b,rfl⟩ := ih
    obtain ⟨c,rfl⟩ := ik
    exact ⟨.add b c, by simp [eval]⟩
  | neg _ ih =>
    obtain ⟨b,rfl⟩ := ih
    exact ⟨.neg b, by simp [eval]⟩
  | mul _ _ ih ik =>
    obtain ⟨b,rfl⟩ := ih
    obtain ⟨c,rfl⟩ := ik
    exact ⟨.mul b c, by simp [eval]⟩
  | inv u _ ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨.inv b, by simp [eval, hb]⟩

theorem small_subring (s : Set R) [Small.{0} s] : Small.{0} (subring s) := by
  have h := range_eval s (fun i : Shrink.{0} s => ((equivShrink s).symm i).val)
    (fun a ha => ⟨equivShrink s ⟨a,ha⟩, by simp⟩)
  exact small_of_injective (Set.inclusion_injective h)

end FromInv

private theorem shrink_subring {R : Type*} [Ring R] (s : Set R) [Small.{0} s]
    (comm : ∀ x ∈ s, ∀ y ∈ s, Commute x y) :
    ∃ (A : Type) (_ : CommRing A) (f : A →+* R),
      Function.Injective f ∧ ∀ x, x ∈ Set.range f ↔ FromInv s x := by
  let T := FromInv.subring s
  let : CommRing T := { (inferInstance : Ring T) with
    mul_comm := fun x y => Subtype.ext
      (FromInv.comm₂ (s := s) x.property y.property comm).eq }
  have : Small.{0} T := FromInv.small_subring s
  let e := (equivShrink.{0} T).symm
  let := e.commRing
  refine ⟨_, this, T.subtype.comp e.ringEquiv.toRingHom,
    Subtype.val_injective.comp e.injective, ?_⟩
  intro x
  constructor
  · rintro ⟨a,rfl⟩
    exact (e a).property
  · intro h
    exact ⟨e.symm ⟨x,h⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩

namespace Actor

variable {C : Sheet} [C.Linear KB] [C.Linear ℂ] [C.Tower KB ℂ]
  [C.Length] [C.Ranked] {W : C.Ob}

/-- Form the minimal actor hull on commuting generators.
Construction: close generators + scalars under ring operations
and unit inverses amongst operators, then shrink to a small ring. -/
theorem exists_hull (s : Set W.End) [Small.{0} s]
    (comm : ∀ x ∈ s, ∀ y ∈ s, Commute x y) :
    ∃ r : Actor W, r.Hull s := by
  let t := s ∪ Set.range (algebraMap ℂ W.End)
  have ct : ∀ x ∈ t, ∀ y ∈ t, Commute x y := by
    rintro _ (hx|⟨z,rfl⟩)
    · rintro _ (hy|⟨z,rfl⟩)
      · exact comm _ hx _ hy
      · exact (Algebra.commutes ..).symm
    · exact fun _ _ => Algebra.commutes ..
  obtain ⟨A,ring,f,inj,hf⟩ := shrink_subring t ct
  have scal z : algebraMap ℂ W.End z ∈ Set.range f :=
    (hf _).mpr (.of (Or.inr ⟨_,rfl⟩))
  have gen a : FromInv t (f a) := (hf _).mp ⟨a,rfl⟩
  have reflect : ∀ a, IsUnit (f a) → IsUnit a := by
    intro a h
    obtain ⟨b,hb⟩ := (hf _).mpr (FromInv.inv h.unit (gen a))
    exact IsUnit.of_mul_eq_one b (inj (by rw [map_mul, map_one, hb]; exact h.unit.mul_inv))
  obtain ⟨ι,hι⟩ := ring_lift f inj _ scal
  let := (ι.comp (algebraMap KB ℂ)).toAlgebra
  have action (x) : f (algebraMap KB A x) = algebraMap KB W.End x :=
    (hι _).trans (Sheet.Ob.Hom.ext (Sheet.Tower.sca W x))
  let r : Actor W := {
    A := A
    ff := ActorRing.ff KB f ι reflect
    act := ⟨f, action⟩ }
  exact ⟨r, ⟨inj, reflect, scal⟩, fun _ hx => (hf _).mpr (.of (Or.inl hx)), gen⟩

end Actor

namespace Op
open C11EC

variable {C : Sheet} [C.Linear KB] [C.Linear ℂ] {W : C.Ob} {I : Type} {P : Op W (mp I)}

theorem minimal_iff : P.Minimal ↔ (∀ i, FiniteXY (P.y ≫ axis i)) ∧
    P.actor.Hull (Set.range P.ax ∪ Set.range P.ay) := by
  constructor
  · intro h
    refine ⟨h.finite, ⟨h.injective, h.reflects, h.scalar⟩, ?_, h.fromInv⟩
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩) <;> exact ⟨_,rfl⟩
  · rintro ⟨f,h⟩
    exact ⟨f,h.inj,h.refl,h.scal,h.fromInv⟩

theorem Minimal.hull (h : P.Minimal) : P.actor.Hull (Set.range P.ax ∪ Set.range P.ay) :=
  (minimal_iff.mp h).2

theorem Minimal.strong (h : P.Minimal) : P.actor.Strong :=
  h.hull.toStrong

theorem minimalService : MinimalService := by
  constructor
  intro C ab len ranked lin lin' tower W I x y eq xx xy yy
  let s := Set.range x ∪ Set.range y
  have comm : ∀ a ∈ s, ∀ b ∈ s, Commute a b := by
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩) _ (⟨j,rfl⟩|⟨j,rfl⟩)
    · exact xx _ _
    · exact xy _ _
    · exact (xy _ _).symm
    · exact yy _ _
  obtain ⟨r,h⟩ := Actor.exists_hull s comm
  choose u hu using fun i => h.mem (Or.inl ⟨i,rfl⟩)
  choose v hv using fun i => h.mem (Or.inr ⟨i,rfl⟩)
  have on i : Curve.aux.On (u i) (v i) := by
    apply h.inj
    simp [Curve.aux, hu, hv, eq, sub_eq_add_neg]
  let P := r.op (axes (fun i => affXY (u i) (v i) (on i)))
  have e (i) : P.y ≫ axis i = affXY (u i) (v i) (on i) := rfl
  have hx : P.ax = x := funext fun i => by
    unfold ax
    rw [e, xcoord_affXY]
    exact hu i
  have hy : P.ay = y := funext fun i => by
    unfold ay
    rw [e, ycoord_affXY]
    exact hv i
  refine ⟨P, minimal_iff.mpr ⟨?_,?_⟩, hx, hy⟩
  · intro i
    rw [e]
    exact finiteXY_affXY ..
  · rw [hx, hy]
    exact h

end Op
end OAI.NumberTheory.BSD.RADCOM.C11
