module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Flash
public import OAI.NumberTheory.Langlands.TwistSys
public import OAI.NumberTheory.Langlands.Hyper.ExtOne.OneMono
import OAI.NumberTheory.Langlands.Hyper.H.Zero

/-!
# Local complex on a site and its extension classes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {k : Type} [Field k] [CharZero k] {C : Type 1} [CategoryTheory.SmallCategory C]

namespace Hyper

open CategoryTheory

variable {J : GrothendieckTopology C} {L A : Sys k C} {V : Coeff k C}

/-- A term in the grade-two internal piece representing the first cycles. -/
structure Internal.Echo (a : Internal V) (e : Cycle (A.single 0) V 1) : Prop where
  two (X x) : (a.gr X).Homog 2 (e.app X x)
  inj (X) : Function.Injective (e.app X)
  low {X i y} : (a.gr X).Homog 2 y → (V.dg X).Homog i y → i < 1 → y = 0
  range {X y} : (a.gr X).Homog 2 y → (V.dg X).Homog 1 y → (V.dg X).d y = 0 →
    ∃ x, e.app X x = y

namespace Internal.Echo
variable {a : Internal V} {e : Cycle (A.single 0) V 1} (h : a.Echo e)

/-- Injection into grade two. -/
def piece : ExtOne J L A →ₗ[k] H J L (a.piece 2).coeff :=
  ExtOne.into ((a.piece 2).lift e h.two)

lemma incl_piece (x : ExtOne J L A) :
    H.post (a.piece 2).incl (h.piece x) = ExtOne.into e x :=
  H.post_post (a.piece 2).incl ((a.piece 2).lift e h.two) _

lemma homog_piece (x : ExtOne J L A) :
    (H.gr _ _ _).Homog 2 (h.piece x) := (H.degree_post _).homog x.prop

include h

lemma diagonal (x : ExtOne J L A) :
    a.Diag (ExtOne.into e x) ∧ (H.gr _ _ _).Homog 2 (ExtOne.into e x) :=
  Internal.diag_piece_iff.mpr ⟨_,h.homog_piece x,h.incl_piece x⟩

theorem piece_injective :
    Function.Injective (h.piece (J := J) (L := L)) := by
  refine ExtOne.into_injective _ (fun X _ _ w => h.inj X (congrArg Subtype.val w))
    (fun X _ y hy hi => Subtype.ext (h.low y.prop
      (((a.piece 2).incl.degree X).pres hy) hi)) ?_
  intro X y hy dy
  obtain ⟨x,hx⟩ := h.range y.prop (((a.piece 2).incl.degree X).pres hy)
    (congrArg Subtype.val dy)
  exact ⟨x,Subtype.ext hx⟩

theorem into_injective :
    Function.Injective (ExtOne.into (J := J) (L := L) e) :=
  fun _ _ w => h.piece_injective (a.injective_incl 2 (by rw [incl_piece,incl_piece,w]))

end Internal.Echo

lemma Internal.Echo.twist {A : Sys ℂ C} {V : Coeff ℂ C} {a : Internal V}
    {e : Cycle (A.single 0) V 1} (h : a.Echo e)
    {Γ : Type} [Group Γ] (τ : Tag Γ C) (E : _root_.OAI.NumberTheory.Langlands.HeckeLFunctions.Twist Γ) :
    (τ.internal E a).Echo (τ.place E e) where
  two X _ := (TwistBy.homog E _ _ _).mpr fun _ => h.two X _
  inj X _ _ eq := LinearMap.ext fun l => h.inj X (LinearMap.congr_fun eq l)
  low hy ht hi := LinearMap.ext fun l => h.low
    ((TwistBy.homog E _ _ _).mp hy l) ((TwistBy.homog E _ _ _).mp ht l) hi
  range {X y} hy ht dy := by
    have g (l) : ∃ x, e.app X x = y l := h.range
      ((TwistBy.homog E _ _ _).mp hy l) ((TwistBy.homog E _ _ _).mp ht l)
      (LinearMap.congr_fun dy l)
    choose x hx using g
    let v : TwistBy E (A.obj X) :=
      { toFun := x
        map_add' := fun _ _ => h.inj X (by simp [hx])
        map_smul' := fun _ _ => h.inj X (by simp [hx]) }
    exact ⟨v,LinearMap.ext hx⟩

lemma H.loc_of_cls_zero {i} {f : Cycle (L.single 0) V i} (ef : H.cls J f = 0)
    (X x) : Loc J fun Y (u : Y ⟶ X) => ∃ y, (V.dg Y).d y = f.app Y (L.res u x) := by
  obtain ⟨R,a,j,_,dj⟩ := (H.roof_eq_zero ..).mp ef
  refine (R.surj x).mono ?_
  rintro Y u ⟨y,dy,ey⟩
  have ay : a.hom.app _ y = L.res u x := (a.over _ y).trans ey
  have d := dj _ y
  rw [dy,map_zero,add_zero,Cycle.pre_app,LinearMap.comp_apply,ay] at d
  exact ⟨_,d.symm⟩

end Hyper

namespace HeckeLFunctions

open Hyper CategoryTheory

structure Blink (k : Type) [Field k] [CharZero k] (C : Type 1) [SmallCategory C] where
  fiber : C → Flash k
  res {X Y : C} (u : X ⟶ Y) : (fiber Y).Hom (fiber X)
  id (X x) : (res (𝟙 X)).map x = x
  comp {X Y Z : C} (u : X ⟶ Y) (v : Y ⟶ Z) (x) :
    (res (u ≫ v)).map x = (res u).map ((res v).map x)

namespace Blink
variable {J : GrothendieckTopology C} (B : Blink k C)

abbrev V : CDGA k C where
  obj X := (B.fiber X).R
  str X := (B.fiber X).dga
  res u := (B.res u).map
  res_id := B.id
  res_comp := B.comp

abbrev internal : InternalAlg B.V where
  gr X := (B.fiber X).gr 2
  res u := (B.res u).degree 2
  spin X t := (B.fiber X).spin 2 1 t
  d X := (B.fiber X).degree_diff
  one t X := by simpa using (B.fiber X).homog_one 2 t
  mul _ X := (B.fiber X).mult 2 _

lemma upper : B.internal.Upper := fun {X} _ _ _ hi hj h => (B.fiber X).vanish hi hj (.inl h)

/-- Identification with the first cycles of internal grade two. -/
structure Entry (A : Sys k C) where
  m (X) : A.obj X →ₗ[k] (B.fiber X).M
  natural {X Y : C} (u : X ⟶ Y) (x) : (B.res u).m (m Y x) = m X (A.res u x)
  zero (X x) : (B.fiber X).p (m X x) = 0
  inj (X) : Function.Injective (m X)
  range (X y) : (B.fiber X).p y = 0 → ∃ x, m X x = y

namespace Entry
variable {B} {A : Sys k C} (E : B.Entry A)

def cycle : Hyper.Cycle (A.single 0) B.V.coeff 1 :=
  .mk (fun X => (B.fiber X).slip.comp (E.m X)) (by
    intro X Y u x
    change (B.res u).map ((B.fiber Y).slip (E.m Y x)) = (B.fiber X).slip (E.m X (A.res u x))
    apply (B.fiber X).ext <;> simp [E.natural])
    (by
      intro X t x
      rw [A.homog_single,zpow_zero,one_smul]
      exact (B.fiber X).homog_slip _ _ _)
    (by
      intro X x
      rw [A.d_single,LinearMap.zero_apply,map_zero]
      change (B.fiber X).diff ((B.fiber X).slip _) = _
      simp [Flash.diff_eq,E.zero])

lemma echo : B.internal.Echo E.cycle where
  two X x := (B.fiber X).homog_slip _ _
  inj X _ _ eq := E.inj X (congrArg (B.fiber X).c eq)
  low hi hj h := Flash.vanish _ hi hj (.inr ⟨rfl,h⟩)
  range {X y} hi hj dy := by
    change (B.fiber X).diff y = 0 at dy
    rw [Flash.diff_eq,neg_eq_zero] at dy
    apply_fun (B.fiber X).d at dy
    rw [Flash.d_last,map_zero] at dy
    obtain ⟨x,hx⟩ := E.range _ _ dy
    exact ⟨x,(congrArg (B.fiber X).slip hx).trans ((B.fiber X).two_one hi hj)⟩

end Entry

lemma weight_high {i} (hi : 2 < i) {x : RingH J B.V}
    (h : B.internal.Weight i (RingH.ofH.symm x)) : x = 0 := by
  have z : B.internal.proj i = 0 :=
    Hyper.Cycle.ext fun X y => (B.fiber X).high ((B.internal.gr X).homog_proj i y) hi
  apply RingH.ofH.symm.injective
  rw [← h.proj, z, ← zero_smul k (B.internal.proj i),
      H.post_smul,zero_smul,LinearMap.zero_apply,map_zero]

lemma zero_high {i} (hi : 2 < i) {x : RingH J B.V}
    (hx : x ∈ B.internal.diagonal J) (hg : (RingH.signed J B.V).Homog i x) : x = 0 :=
  B.weight_high hi ((B.internal.diag_iff hg).mp hx)

lemma mul_zero_weight {i} (hi : 0 < i) {x y : RingH J B.V}
    (hx : B.internal.Weight 2 (RingH.ofH.symm x))
    (hy : B.internal.Weight i (RingH.ofH.symm y)) : x*y = 0 := by
  refine B.weight_high (lt_add_of_pos_right _ hi) (fun t => ?_)
  let f : (RingH.signed J B.V).Hom (RingH.signed J B.V) := RingH.post (B.internal.actAlg t)
  have vx : f x = (t:k)^(2:ℤ) • x := hx t
  have vy : f y = (t:k)^i • y := hy t
  change f (x*y) = (t:k)^(2+i) • (x*y)
  rw [map_mul,vx,vy,smul_mul_assoc,mul_smul_comm,zpow_add₀ t.ne_zero,mul_smul]

/-- In particular kernel classes annihilate positive diagonal grades. -/
lemma mul_zero {i} (hi : 0 < i) {x y : RingH J B.V}
    (hx : x ∈ B.internal.diagonal J) (hg : (RingH.signed J B.V).Homog 2 x)
    (hy : y ∈ B.internal.diagonal J) (hh : (RingH.signed J B.V).Homog i y) : x*y = 0 :=
  B.zero_high (lt_add_of_pos_right _ hi) (mul_mem hx hy)
    ((RingH.signed J B.V).homog_mul hg hh)

lemma cls_loc {i} {f : Hyper.Cycle ((scalars k C).single 0) B.V.coeff i}
    (h : H.cls J f = 0) (X) :
    Loc J (X := X) fun Y _ =>
      (B.fiber Y).a (f.app Y (.up 1)) = 0 ∧ (B.fiber Y).b (f.app Y (.up 1)) = 0 := by
  refine (H.loc_of_cls_zero h X (.up 1)).mono ?_
  rintro Y _ ⟨v,hv⟩
  change (B.fiber Y).diff v = f.app Y (.up 1) at hv
  simp [← hv,Flash.diff_eq]

end Blink
end HeckeLFunctions
end OAI.NumberTheory.Langlands
