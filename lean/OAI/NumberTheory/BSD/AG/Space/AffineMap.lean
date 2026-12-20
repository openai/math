module
public import OAI.NumberTheory.BSD.AG.Space.Affine
public import OAI.NumberTheory.BSD.AG.Space.RingPush

/-!
# Cartesian squares of affines

These exactly correspond to ring pushouts.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG

variable {P T X Y Z : Space}
variable {a : Hom P X} {b : Hom P Y} {f : Hom X Z} {g : Hom Y Z}
variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]

namespace Cart
variable [Affine X] [Affine Y] [Affine Z]

private theorem aux (c : Cart a b f g) {U : Type*} [CommRing U] [Small.{0} U]
    {i : O X →+* U} {j : O Y →+* U} (h : RingPush f.reg g.reg i j) :
    Affine P ∧ RingPush f.reg g.reg a.reg b.reg := by
  obtain ⟨k,hk,hk'⟩ := h.lifts a.reg b.reg (congrArg Hom.reg c.comm)
  have : Affine P ∧ Function.Bijective k := by
    apply Affine.of_repr
    intro T r
    obtain ⟨x,hx⟩ := Affine.reg_surjective (r.comp i)
    obtain ⟨y,hy⟩ := Affine.reg_surjective (r.comp j)
    have e : f.comp x = g.comp y := Affine.reg_injective (by
      rw [Hom.reg_comp,Hom.reg_comp,hx,hy,RingHom.comp_assoc,h.comm,RingHom.comp_assoc])
    obtain ⟨w,rfl,rfl⟩ := c.exists_lift _ _ e

    rw [Hom.reg_comp,← hk,← RingHom.comp_assoc] at hx
    rw [Hom.reg_comp,← hk',← RingHom.comp_assoc] at hy
    refine ⟨w,h.hom_ext hx hy,?_⟩
    intro v hv
    change v.reg.comp k = r at hv
    apply c.hom_ext
    · apply Affine.reg_injective
      rw [Hom.reg_comp,Hom.reg_comp,← hk,← RingHom.comp_assoc,hv,← RingHom.comp_assoc,hx]
    · apply Affine.reg_injective
      rw [Hom.reg_comp,Hom.reg_comp,← hk',← RingHom.comp_assoc,hv,← RingHom.comp_assoc,hy]
  rw [← hk,← hk']
  exact ⟨this.1,h.post k this.2⟩

private theorem result (c : Cart a b f g) :
    Affine P ∧ RingPush f.reg g.reg a.reg b.reg := by
  let := f.reg.toAlgebra
  let := g.reg.toAlgebra
  exact c.aux (RingPush.tensor (R := O Z) (S := O X) (T := O Y))

theorem affine_of_affine (c : Cart a b f g) : Affine P := c.result.1

theorem ringPush (c : Cart a b f g) : RingPush f.reg g.reg a.reg b.reg := c.result.2

theorem iff_ringPush [Affine P] :
    Cart a b f g ↔ RingPush f.reg g.reg a.reg b.reg := by
  refine ⟨fun c => c.ringPush,fun h => of_lift_ext (Affine.reg_injective h.comm) ?_ ?_⟩
  · intro T x y e
    obtain ⟨r,d,d'⟩ := h.lifts x.reg y.reg (congrArg Hom.reg e)
    obtain ⟨w,rfl⟩ := Affine.reg_surjective r
    exact ⟨w,Affine.reg_injective d,Affine.reg_injective d'⟩

  · exact fun v w d d' =>
      Affine.reg_injective (h.hom_ext (congrArg Hom.reg d) (congrArg Hom.reg d'))

end Cart

theorem Hom.isAff_of_affine [Affine X] [Affine Y] (f : Hom X Y) : f.IsAff :=
  fun g => (FP.cart g f).affine_of_affine

theorem Hom.isAff_iff [Affine Y] (f : Hom X Y) : f.IsAff ↔ Affine X :=
  ⟨fun h => h.affine,fun _ => f.isAff_of_affine⟩

instance [Affine X] [Affine Y] [Affine Z] : Affine (FP f g) :=
  (FP.cart f g).affine_of_affine

instance [Affine X] [Affine Y] : Affine (X.prod Y) :=
  (cart_prod X Y).affine_of_affine

theorem Cart.ringPush_spec [Affine X] [Affine Y] {f : Hom X (Spec A)} {g : Hom Y (Spec A)}
    (c : Cart a b f g) : RingPush (fromSpec f) (fromSpec g) a.reg b.reg :=
  c.ringPush.pre _ Spec.scalar_bijective.2

theorem Cart.ringPush_base [Affine X] [Affine Y] [Over A X] [Over A Y]
    (c : Cart a b (base A X) (base A Y)) :
    RingPush (algebraMap A (O X)) (algebraMap A (O Y)) a.reg b.reg :=
  c.ringPush_spec

theorem Cart.ringPush_bc [Affine X]
    {b : Hom P (Spec B)} {f : Hom X (Spec A)} {g : A →+* B}
    (c : Cart a b f (Spec.map g)) :
    RingPush (fromSpec f) g a.reg (fromSpec b) :=
  (c.ringPush_spec.flip.side _ Spec.scalar_bijective g rfl).flip

theorem Cart.spec_iff (a : B →+* D) (b : C →+* D) (f : A →+* B) (g : A →+* C) :
    Cart (Spec.map a) (Spec.map b) (Spec.map f) (Spec.map g) ↔ RingPush f g a b := by
  constructor
  · intro c
    have h := c.ringPush_bc.side _ Spec.scalar_bijective f rfl
    change RingPush f g ((Spec.scalar D).comp a) ((Spec.scalar D).comp b) at h
    have k := h.post (Spec.equiv D).symm.toRingHom (Spec.equiv D).symm.bijective
    have e : (Spec.equiv D).symm.toRingHom.comp (Spec.scalar D) = RingHom.id D :=
      RingHom.ext fun _ => (Spec.equiv D).symm_apply_apply _

    rw [← RingHom.comp_assoc,e,← RingHom.comp_assoc b,e] at k
    exact k
  · intro h
    refine Cart.of_lift_ext (congrArg Spec.map h.comm) ?_ ?_
    · intro T x y e
      obtain ⟨k,i,j⟩ := h.lifts (fromSpec x) (fromSpec y) (congrArg fromSpec e)
      exact ⟨toSpec k,congrArg toSpec i,congrArg toSpec j⟩
    · intro T v w i j
      exact congrArg toSpec (show fromSpec v = fromSpec w from
        h.hom_ext (congrArg fromSpec i) (congrArg fromSpec j))

end OAI.NumberTheory.BSD.AG
