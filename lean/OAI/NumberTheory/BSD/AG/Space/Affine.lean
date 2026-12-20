module
public import OAI.NumberTheory.BSD.AG.Space.OpenMap
public import Mathlib.Algebra.Ring.Shrink

/-!
# Affine representability

For a space isomorphic to Spec A, one can reason directly with the
global regular function ring. Conversely even when working in a larger
universe, affineness follows from representability by a small ring.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG
open Function

variable {A B : Type} [CommRing A] [CommRing B]
variable {T X Y Z : Space} {R : LR}

@[implicit_reducible] def O.eval (x : X R) : O X →+* R :=
  (Val.eval x).comp O.toVal

@[simp] theorem O.eval_apply (x : X R) (s : O X) :
    O.eval x s = s.val x := rfl

theorem O.isUnit_iff (s : O X) :
    IsUnit s ↔ ∀ p : Point X, IsUnit (s.val p.x) := by
  refine ⟨fun h p => h.map (O.eval p.x),fun h => isUnit_iff_exists_inv.mpr ?_⟩
  exact ⟨⟨_,s.reg.inv h⟩,O.ext (Val.ext _ _ fun {R} x =>
    Ring.mul_inverse_cancel _ (h ⟨R,x⟩))⟩

theorem O.eval_comp_reg (f : Hom X Y) (x : X R) :
    (O.eval x).comp f.reg = O.eval (f x) := rfl

namespace Hom

theorem reg_eq_scalar_eval (f : Hom (Spec A) X) :
    f.reg = (Spec.scalar A).comp f.eval :=
  RingHom.ext fun s => (f.scalar_eval s).symm

theorem eval_comp (g : Hom X Y) (f : Hom (Spec A) X) :
    (g.comp f).eval = f.eval.comp g.reg := rfl


theorem eval_spec (f : Hom (Spec A) X) (g : A →+* B) :
    (f.comp (Spec.map g)).eval = g.comp f.eval :=
  RingHom.ext fun s => eq_of_lr fun _ i =>
    ((f.comp (Spec.map g)).apply_eval s i).trans (f.apply_eval s (i.comp g)).symm

theorem eval_lr (f : Hom (Spec R) X) :
    f.eval = O.eval (f (RingHom.id R : Spec R R)) :=
  RingHom.ext fun s => f.apply_eval s (RingHom.id R : Spec R R)

@[simp] theorem eval_test (x : X R) : (test x).eval = O.eval x := by
  rw [eval_lr,test_id]

theorem ring_injective : Injective (fun f : Hom (Spec A) (Spec B) => f.ring) :=
  LeftInverse.injective Spec.map_ring

theorem ring_comp {C : Type} [CommRing C]
    (g : Hom (Spec B) (Spec C)) (f : Hom (Spec A) (Spec B)) :
    (g.comp f).ring = f.ring.comp g.ring :=
  Spec.map_injective (by rw [Spec.map_comp,Spec.map_ring,Spec.map_ring,Spec.map_ring])

theorem ring_toSpec (f : Hom (Spec B) X) (r : A →+* O X) :
    ((toSpec r).comp f).ring = f.eval.comp r := rfl

end Hom

theorem Spec.scalar_bijective : Bijective (Spec.scalar A) := (Spec.equiv A).bijective


theorem reg_bijective_spec :
    Bijective (fun f : Hom X (Spec A) => f.reg) := by
  constructor
  · intro f g h
    have e : fromSpec f = fromSpec g := congrArg (·.comp (Spec.scalar A)) h
    exact congrArg toSpec e
  · intro r
    refine ⟨toSpec (r.comp (Spec.scalar A)),RingHom.ext fun s => ?_⟩
    obtain ⟨a,rfl⟩ := Spec.scalar_bijective.2 s
    rfl

namespace Affine

variable [hx : Affine X]

instance small : Small.{0} (O X) := by
  obtain ⟨A,_,e,he⟩ := hx.witness
  exact small_of_injective ((he.regEquiv.trans (Spec.equiv A).symm).injective)

theorem reg_bijective : Bijective (fun f : Hom T X => f.reg) := by
  obtain ⟨A,_,e,he⟩ := hx.witness
  constructor
  · intro f g h
    exact he.isIso_inv.isEmbedding.cancel (reg_bijective_spec.1
      (congrArg (·.comp he.inv.reg) h))
  · intro r
    obtain ⟨f,h⟩ := reg_bijective_spec.2 (r.comp he.inv.reg)
    change f.reg = _ at h
    refine ⟨e.comp f,?_⟩
    change f.reg.comp e.reg = _
    rw [h,RingHom.comp_assoc, ← Hom.reg_comp,he.comp_inv]
    rfl

theorem reg_injective {f g : Hom T X} (h : f.reg = g.reg) : f = g :=
  reg_bijective.1 h

theorem reg_surjective (r : O X →+* O T) : ∃ f : Hom T X, f.reg = r :=
  reg_bijective.2 r


theorem eval_injective {f g : Hom (Spec A) X} (h : f.eval = g.eval) : f = g :=
  reg_injective (by rw [f.reg_eq_scalar_eval,g.reg_eq_scalar_eval,h])

theorem eval_surjective (r : O X →+* A) :
    ∃ f : Hom (Spec A) X, f.eval = r := by
  obtain ⟨f,h⟩ := reg_surjective ((Spec.scalar A).comp r)
  exact ⟨f,RingHom.ext fun s => Spec.scalar_bijective.1
    (by rw [f.scalar_eval,h]; rfl)⟩

theorem eval_bijective : Bijective (fun f : Hom (Spec A) X => f.eval) :=
  ⟨fun _ _ => eval_injective,eval_surjective⟩

theorem point_bijective : Bijective (fun x : X R => O.eval x) := by
  constructor
  · intro x y h
    have : test x = test y := eval_injective (by rw [Hom.eval_test,Hom.eval_test]; exact h)
    rw [← test_id x,this,test_id]
  · intro r
    obtain ⟨f,h⟩ := eval_surjective r
    rw [f.eval_lr] at h
    exact ⟨_,h⟩

theorem point_ext {x y : X R} (h : ∀ s : O X, s.val x = s.val y) :
    x = y := point_bijective.1 (RingHom.ext h)

end Affine


theorem Hom.isIso_iff_reg [Affine X] [Affine Y] (f : Hom X Y) :
    f.IsIso ↔ Bijective f.reg := by
  refine ⟨fun h => h.bijective_reg,fun h => ?_⟩
  let e := RingEquiv.ofBijective f.reg h
  obtain ⟨g,hg⟩ := Affine.reg_surjective e.symm.toRingHom
  refine ⟨g,Affine.reg_injective ?_,Affine.reg_injective ?_⟩
  · rw [reg_comp,hg]
    exact RingHom.ext fun s => e.apply_symm_apply s
  · rw [reg_comp,hg]
    exact RingHom.ext fun s => e.symm_apply_apply s

/-- Yoneda criterion, testing on plots. -/
theorem Affine.of_repr_spec {C : Type*} [CommRing C] [Small.{0} C]
    (r : C →+* O X)
    (h : ∀ {A : Type} [CommRing A] (i : C →+* A),
      ∃! f : Hom (Spec A) X, f.eval.comp r = i) :
    Affine X ∧ Bijective r := by
  let e := Shrink.ringEquiv.{0} C
  let k := toSpec (r.comp e.toRingHom)
  have hk : k.IsIso := by
    refine Hom.isIso_of_spec ?_
    intro A _ y
    obtain ⟨f,hf,hu⟩ := h (y.ring.comp e.symm.toRingHom)
    change f.eval.comp r = _ at hf
    refine ⟨f,Hom.ring_injective ?_,?_⟩
    · change (f.eval.comp r).comp e.toRingHom = y.ring
      rw [hf]
      exact RingHom.ext fun a => congrArg y.ring (e.symm_apply_apply a)

    · intro g hg
      change k.comp g = y at hg
      apply hu
      rw [← hg]
      exact RingHom.ext fun a => congrArg (g.eval.comp r) (e.apply_symm_apply a).symm
  refine ⟨hk.affine_iff.mpr inferInstance,?_⟩
  have eq : (fromSpec k).comp e.symm.toRingHom = r :=
    RingHom.ext fun a => congrArg r (e.apply_symm_apply a)
  rw [← eq]
  exact (hk.bijective_reg.comp Spec.scalar_bijective).comp e.symm.bijective

/-- Yoneda criterion, testing on maps from all spaces. -/
theorem Affine.of_repr {C : Type*} [CommRing C] [Small.{0} C]
    (r : C →+* O X)
    (h : ∀ {T : Space} (i : C →+* O T),
      ∃! f : Hom T X, f.reg.comp r = i) :
    Affine X ∧ Bijective r := by
  apply Affine.of_repr_spec
  intro A _ i
  have e (f : Hom (Spec A) X) :
      f.eval.comp r = i ↔ f.reg.comp r = (Spec.scalar A).comp i := by
    rw [f.reg_eq_scalar_eval,RingHom.comp_assoc]
    exact ⟨congrArg _,fun k => RingHom.ext fun a =>
      Spec.scalar_bijective.1 (DFunLike.congr_fun k a)⟩
  simp_rw [e]
  exact h _

end OAI.NumberTheory.BSD.AG
