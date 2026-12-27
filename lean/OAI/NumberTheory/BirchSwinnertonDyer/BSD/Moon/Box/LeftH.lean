module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.LeftDerived
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.fan.FanH
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Cohom

/-!
# Cohomology of étale left
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

open Plate

namespace Box

variable {X Y : Land} {f : Y ⟶ X} (hf : Et f) {A : Box X}
  {B B' : Box Y} {e : B ⟶ Box.pull f A} {i : ℤ} {x : X.Pt}

/-- From left of cohomology to cohomology of left. -/
def leftH (B : Box Y) : (left hf B.H).raw (left hf B).H :=
  (rawCocartLeft hf B.H).desc (Hmap (lunit hf B))

theorem closed_leftH (B : Box Y) : (leftH hf B).Closed 0 :=
  (rawCocartLeft hf B.H).closed_desc (deg_lunit hf B).closed_Hmap

theorem leftH_to (B : Box Y) :
    (rp f (leftH hf B)).comp (toLeft hf B.H) = Hmap (lunit hf B) :=
  (rawCocartLeft hf B.H).fac _

theorem leftH_to_apply (y a) :
    leftH hf B (f y) (toLeft hf B.H y a) = Hmap (lunit hf B) y a :=
  DFunLike.congr_fun (DFunLike.congr_fun (leftH_to hf B) y) a

theorem co_lunit (y a) :
    fan.co f B.stalk _ (Hmap (lunit hf B) y a) = toLeft hf B.H y a := by
  rw [← dcl_toLeft,(closed_toLeft hf B).Hmap_dcl]
  exact fan.co_ins ..

theorem co_leftH : ∀ x t, fan.co f B.stalk x (leftH hf B x t) = t :=
  left_ind hf _ (fun _ ↦ by rw [map_zero,map_zero])
    (fun _ _ _ h k ↦ by rw [map_add,map_add,h,k])
    (fun _ _ ↦ by rw [leftH_to_apply,co_lunit])

theorem leftH_co (x t) :
    leftH hf B x (fan.co f B.stalk x t) = t :=
  (fan.co_bij hf.fiber_finite x).1 (co_leftH hf x _)

theorem bij_leftH (B : Box Y) : (leftH hf B).Bij :=
  fun x ↦ Function.bijective_iff_has_inverse.mpr
    ⟨fan.co f B.stalk x,co_leftH hf x,leftH_co hf x⟩

theorem ladj_leftH (e : B ⟶ pull f A) :
    (Hmap (ladj hf e)).comp (leftH hf B) =
      (rawCocartLeft hf B.H).desc (C := A.H) (Hmap e) := by
  apply (rawCocartLeft hf B.H).cancel
  rw [RawCocart.fac,raw.rp_comp,raw.comp_assoc,leftH_to,← Hmap_pb,← Hmap_comp,ladj_fac]

theorem lm_leftH (u : B ⟶ B') :
    (Hmap (lm hf u)).comp (leftH hf B) =
      (leftH hf B').comp (leftMap hf (Hmap u)) := by
  rw [← ladj_comp_lunit,ladj_leftH,Hmap_comp,← desc_leftMap]
  rfl

/-- Cocartesian criterion in any degree: cohomology exhibits the
coproduct on stalks. -/
theorem cocart_et_iff (d : Deg i e) :
    Cocart f e i ↔ ((rawCocartLeft hf B.H).desc (C := A.H) (Hmap e)).Bij := by
  rw [cocart_iff_ladj hf d,(d.ladj hf).iso_iff,← ladj_leftH]
  exact forall_congr' fun x ↦
    ((bij_leftH hf B x).of_comp_iff (Hmap (ladj hf e) x)).symm

include hf

theorem cocart_et_iff₀ (d : Deg 0 e) :
    Cocart f e ↔ RawCocart f (A := A.H) (Hmap e) := by
  rw [cocart_et_iff hf d,rawCocart_iff hf d.closed_Hmap]

theorem Cocart.hmap (k : Cocart f e) : RawCocart f (A := A.H) (Hmap e) :=
  (cocart_et_iff₀ hf k.deg).mp k

/-- Coordinate in cohomology. -/
abbrev leftCoordH (B : Box Y) (y) (p : f y = x) :
    ((left hf B).H.stalk x).Hom (B.H.stalk y) :=
  (leftCoord hf B y p).H

theorem leftCoordH_left (y) (p : f y = x) (t) :
    leftCoordH hf B y p (leftH hf B x t) = leftCoord hf B.H y p t :=
  congrArg (fan.coord y p) (co_leftH hf x t)

@[simp] theorem leftCoordH_lunit (y t) :
    leftCoordH hf B y rfl (Hmap (lunit hf B) y t) = t := by
  rw [← leftH_to_apply,leftCoordH_left,leftCoord_to_same]

theorem leftCoordH_lunit_ne {y z} (p : f z = f y) (ne : z ≠ y) (t) :
    leftCoordH hf B z p (Hmap (lunit hf B) y t) = 0 := by
  rw [← leftH_to_apply,leftCoordH_left,leftCoord_to_ne hf ne]

theorem leftCoordH_lm (u : B ⟶ B') (y) (p : f y = x) (t) :
    leftCoordH hf B' y p (Hmap (lm hf u) x t) =
      Hmap u y (leftCoordH hf B y p t) := by
  obtain ⟨s,rfl⟩ := (bij_leftH hf B x).2 t
  rw [leftCoordH_left,← DG.iHom.comp_apply,← raw.comp_apply,lm_leftH,
    raw.comp_apply,DG.iHom.comp_apply,leftCoordH_left,leftCoord_map]

theorem leftCoordH_ext {s t : (left hf B).H.stalk x}
    (h : ∀ y p, leftCoordH hf B y p s = leftCoordH hf B y p t) : s = t :=
  (fan.co_bij hf.fiber_finite x).1 (fan.ext h)

theorem exists_leftCoordH (a : ∀ y, f y = x → B.H.stalk y) :
    ∃ t, ∀ y p, leftCoordH hf B y p t = a y p :=
  let ⟨s,r⟩ := exists_leftCoord hf a
  ⟨leftH hf B x s,fun _ _ ↦ by rw [leftCoordH_left,r]⟩

theorem lunit_ind (P : ∀ x, (left hf B).H.stalk x → Prop)
    (zero : ∀ x, P x 0) (add : ∀ x s t, P x s → P x t → P x (s+t))
    (single : ∀ y a, P (f y) (Hmap (lunit hf B) y a)) :
    ∀ x t, P x t := by
  intro x t
  obtain ⟨s,rfl⟩ := (bij_leftH hf B x).2 t
  exact left_ind hf (fun x s ↦ P x (leftH hf B x s))
    (fun _ ↦ by rw [map_zero]; exact zero _)
    (fun _ _ _ h k ↦ by rw [map_add]; exact add _ _ _ h k)
    (fun _ _ ↦ by rw [leftH_to_apply]; exact single _ _) x s

theorem monic_lunit : (Hmap (lunit hf B)).Monic :=
  fun y ↦ Function.LeftInverse.injective (leftCoordH_lunit hf y)

theorem left_empty_H (h : x ∉ Set.range f) (t : (left hf B).H.stalk x) :
    t = 0 :=
  leftCoordH_ext hf fun y p ↦ (h ⟨y,p⟩).elim

theorem vanishes_left_iff :
    (left hf B).Vanishes i ↔ B.Vanishes i := by
  constructor
  · exact fun h ↦ (monic_lunit hf).vanishes₀ (deg_lunit hf B).deg_Hmap (h.pull f).raw
  · intro h x t d
    exact leftCoordH_ext hf fun y p ↦
      (h y ((leftCoordH hf B y p).deg₀ d)).trans (map_zero _).symm

theorem Vanishes.left (h : B.Vanishes i) : (left hf B).Vanishes i :=
  (vanishes_left_iff hf).mpr h

theorem ge_left_iff : (left hf B).GE i ↔ B.GE i := by
  rw [ge_iff,ge_iff]
  simp only [vanishes_left_iff hf]

theorem GE.left (h : B.GE i) : (left hf B).GE i := (ge_left_iff hf).mpr h

theorem le_left_iff : (left hf B).LE i ↔ B.LE i := by
  rw [le_iff,le_iff]
  simp only [vanishes_left_iff hf]

theorem LE.left (h : B.LE i) : (left hf B).LE i := (le_left_iff hf).mpr h

theorem single_left_iff : (left hf B).Single i ↔ B.Single i := by
  rw [single_iff,single_iff,ge_left_iff,le_left_iff]

theorem Single.left (h : B.Single i) : (left hf B).Single i :=
  (single_left_iff hf).mpr h

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
