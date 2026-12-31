module

public import OAI.NumberTheory.Langlands.AG.EStamp.Stamp

/-!
# Vertical stamps and effective vertical divisors

If the parameter is good (complement dense on atlas and arrows,
both reduced), these determine each other up to isomorphism.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory

variable {k : Type} [CommRing k] {X : Space k} {G : GD X} {t : Parameter G}
  {u v : EStamp G} {A : CommAlgCat.{0} k}

namespace EStamp

lemma mul_vertical_iff : (u.mul v).Vertical t ↔ u.Vertical t ∧ v.Vertical t := by
  constructor
  · intro h
    exact ⟨fun _ x hx => top_unique ((h x hx).symm.le.trans (u.mul_le_left v x)),
      fun _ x hx => top_unique ((h x hx).symm.le.trans (u.mul_le_right v x))⟩
  · rintro ⟨hu, hv⟩ A x hx
    rw [mul_ideal]
    change u.ideal.val x * v.ideal.val x = ⊤
    rw [hu x hx, hv x hx, Ideal.top_mul]

namespace Vertical

variable (hu : u.Vertical t) (hv : v.Vertical t)

include hu hv in
lemma mul : (u.mul v).Vertical t := mul_vertical_iff.mpr ⟨hu, hv⟩

include hu in
lemma exists_primalFrame (x : X A) (hx : IsUnit (t.val x)) :
    ∃ b : u.L.val.Frame x, (u.e.hom.app x b.vec : A) = 1 := by
  obtain ⟨w, hw⟩ : (1 : A) ∈ u.ideal.val x := (hu x hx).symm.le trivial
  have : u.L.val.IsFrame w := .of_pair (u.e.hom.appL x) hw
  obtain ⟨b, rfl⟩ := this
  exact ⟨b, hw⟩

def primalFrame (x : X A) (hx : IsUnit (t.val x)) : u.L.val.Frame x :=
  (hu.exists_primalFrame x hx).choose

lemma app_primalFrame (x : X A) (hx : IsUnit (t.val x)) :
    (u.e.hom.app x (hu.primalFrame x hx).vec : A) = 1 :=
  (hu.exists_primalFrame x hx).choose_spec

lemma eq_primalFrame (x : X A) (hx : IsUnit (t.val x))
    {w} (h : (u.e.hom.app x w : A) = 1) : w = (hu.primalFrame x hx).vec := by
  let b := hu.primalFrame x hx
  apply b.coeff_injective
  have hw : (u.e.hom.app x w : A) = b.coeff w * u.e.hom.app x b.vec :=
    u.stamp.app_frame b w
  rw [hu.app_primalFrame, mul_one] at hw
  exact hw.symm.trans (h.trans b.coeff_vec.symm)

def primal : VLine t where
  line := u.L
  frame x hx := hu.primalFrame x hx
  map {_ _ x y} φ h hx hy := hu.eq_primalFrame y hy
    ((u.e.hom.naturality φ h _).trans <| (congrArg φ (hu.app_primalFrame x hx)).trans φ.hom.map_one)
  act {_ x y _} h hx hy := hu.eq_primalFrame y hy
    ((u.e.app_act h _).trans (hu.app_primalFrame x hx))

lemma eq_neg : hu.toVDiv = -hu.primal.div := by
  rw [← VLine.div_dual]
  refine (hu.toVLine.div_eq_iff hu.primal.dual).mpr ⟨Iso.refl _, fun _ x hx => ?_⟩
  refine (hu.extends_sec x hx).symm.trans ?_
  apply (hu.primalFrame x hx).dual.coeff_injective
  exact (hu.app_primalFrame x hx).trans (hu.primalFrame x hx).dual.coeff_vec.symm

lemma toVDiv_mul : (hu.mul hv).toVDiv = hu.toVDiv + hv.toVDiv := by
  rw [eq_neg, eq_neg, eq_neg, ← neg_add, neg_inj, ← VLine.div_mul]
  symm
  refine (VLine.div_eq_iff _ _).mpr ⟨Iso.refl _, fun A x hx => (hu.mul hv).eq_primalFrame x hx ?_⟩
  exact (congrArg₂ (· * ·) (hu.app_primalFrame x hx) (hv.app_primalFrame x hx)).trans (mul_one _)

lemma congr : u.Same v → hu.toVDiv = hv.toVDiv := by
  rintro ⟨i, h⟩
  rw [eq_neg, eq_neg, neg_inj, VLine.div_eq_iff]
  refine ⟨i, fun A x hx => hv.eq_primalFrame x hx ?_⟩
  change ((i.hom ≫ v.e).hom.app x (hu.primalFrame x hx).vec : A) = 1
  rw [h, app_primalFrame]

lemma eq_iff (ht : t.Regular) : hu.toVDiv = hv.toVDiv ↔ u.Same v := by
  refine ⟨?_, hu.congr hv⟩
  rw [eq_neg, eq_neg, neg_inj, VLine.div_eq_iff]
  rintro ⟨i, h⟩
  let r : EStamp G := ⟨u.L, i.hom ≫ v.e⟩
  have hs : (r.sec : u.L.dual.sheaf.val.Sec) = u.sec := by
    refine QC.Sec.ext_open u.L.dual.isLine.isBundle ht.reduced t.sec ht.dense (fun A x hx => ?_)
    apply (hu.primalFrame x hx).dual.coeff_injective
    exact (congrArg (v.e.hom.app x) (h x hx)).trans
      ((hv.app_primalFrame x hx).trans (hu.app_primalFrame x hx).symm)
  exact ⟨i, EQC.hom_ext <| QC.hom_ext fun _ x w =>
    congrArg (fun s : u.L.dual.sheaf.val.Sec =>
      QC.happ (E := u.L.bund.val) (N := .unit X) (s.eval x) w) hs⟩

end Vertical

variable {L : ELine G} {s : L.sheaf.val.Sec} (hs : L.sheaf.Inv s)

def viaInv : EStamp G where
  L := L.dual
  e := {
    hom := (QIdeal.Stamp.ofSec L.val s).e
    app_act h v := by
      rw [QIdeal.Stamp.app_ofSec]
      rw [← hs h]
      exact EQC.happ_act L.bund (EQC.unit G) h v _
  }

end EStamp

lemma VDiv.Effective.stamp {D : VDiv t} (h : D.Effective) (ht : t.Good) :
    ∃ u : EStamp G, ∃ hu : u.Vertical t, hu.toVDiv = D := by
  obtain ⟨L, rfl, s, hs⟩ := h
  let u := EStamp.viaInv (hs.inv ht)
  have hap {A} (x : X A) (hx) :
      (u.e.hom.app x (L.frame x hx).dual.vec : A) = 1 := by
    change (QC.happ (E := L.line.val.bund) (N := QC.unit X)
      (L.frame x hx).dual.vec (s.eval x) : A) = 1
    rw [hs x hx]
    exact (L.frame x hx).dual.coeff_vec
  have hu : u.Vertical t := fun _ x hx =>
    (Ideal.eq_top_iff_one _).mpr ⟨(L.frame x hx).dual.vec, hap x hx⟩
  have he : L.dual.div = hu.primal.div :=
    (VLine.div_eq_iff _ _).mpr ⟨Iso.refl _, fun _ x hx => hu.eq_primalFrame x hx (hap x hx)⟩
  exact ⟨u, hu, by rw [hu.eq_neg, ← he, VLine.div_dual, neg_neg]⟩

end OAI.NumberTheory.Langlands.AG
