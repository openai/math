module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Coordinates
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Independence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SelmerSha

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.GalRes

/-!
# The eighty classes
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber

open Common CRep

namespace Setup

variable {F : EC ℚ} (d : Setup F)

abbrev layout : (A F).galPts →+ Tuple F (Ω ℚ) :=
  kcoords F d.c.emb

lemma layout_ρ (g : GalAbs ℚ) (x) :
    d.layout ((A F).galPts.ρ g x) = d.c.act d.c (onQ g) (d.layout x) :=
  kcoords_act F _ d.c d.c _

lemma layout_injective : Function.Injective d.layout :=
  kcoords_injective F d.c.emb

lemma exists_letter (b : Code) :
    ∃ z : (A F).galPts.Z1,
      ∀ g, d.layout (z g) = write d.c d.p d.s b g := by
  have h (g) : ∃ x : (A F).galPts, d.layout x = write d.c d.p d.s b g :=
    (kcoords_image F _ _).mpr (sum_write ..)
  choose z hz using h
  refine ⟨.mk z ?_ ?_,hz⟩
  · apply (IsLocallyConstant.iff_continuous _).mp
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
      (lc_write d.c d.p d.s b) g] with f hf
    exact kcoords_injective F _ ((hz f).trans (hf.trans (hz g).symm))
  · intro f g
    apply d.layout_injective
    rw [map_add,layout_ρ,hz,hz,hz,write_mul]

def z : Code →+ (A F).galPts.Z1 where
  toFun b := (d.exists_letter b).choose
  map_zero' := by
    ext g
    apply d.layout_injective
    refine ((d.exists_letter 0).choose_spec g).trans ?_
    simp
  map_add' x y := by
    ext g
    apply d.layout_injective
    refine ((d.exists_letter (x+y)).choose_spec g).trans ?_
    simp only [Z1.add_apply,map_add, Pi.add_apply,(d.exists_letter _).choose_spec]

lemma layout_z (b g) : d.layout (d.z b g) = write d.c d.p d.s b g :=
  (d.exists_letter b).choose_spec g

def cls : Code →+ (A F).galPts.H1 :=
  CRep.H1.mk.toAddMonoidHom.comp d.z

lemma cls_zero (b) : d.cls b = 0 ↔ 5 ∣ b.1 ∧ Binary.level b.2 := by
  rw [←d.independent]
  refine (H1.mk_eq_zero_iff (d.z b)).trans ⟨?_, ?_⟩
  · rintro ⟨x,h⟩
    refine ⟨d.layout x, sum_kcoords F _ x, fun g => ?_⟩
    rw [← d.layout_z, ←h, ←layout_ρ,←map_sub]
    rfl
  · rintro ⟨v,sum,h⟩
    obtain ⟨x,rfl⟩ : ∃ x, d.layout x = v :=
      (kcoords_image F d.c.emb v).mpr sum
    refine ⟨x,Z1.ext fun g => d.layout_injective ?_⟩
    change d.layout ((A F).galPts.ρ g x - x) = _
    rw [map_sub, layout_ρ,h,d.layout_z]

variable {K : Type} [Field K] [CharZero K]

lemma split (b : Code) (j : Ω ℚ →ₐ[ℚ] Ω K)
    (h : Solves (d.c.map j) (write (d.c.map j) d.p d.s b)) :
    (A F).galResH1 (L := K) j (d.cls b) = 0 := by
  let e := d.c.map j
  obtain ⟨v, sum, hs⟩ := h
  obtain ⟨x,rfl⟩ := (kcoords_image F e.emb v).mpr sum
  change (A F).galResH1 (L := K) j (H1.mk (d.z b)) = _
  rw [GS.galResH1_mk, H1.mk_eq_zero_iff]
  refine ⟨x,Z1.ext (fun g => ?_)⟩
  change (A F).mapPts (onQ g) x - x =
    (A F).mapPts j (d.z b (GalAbs.restrict j g))
  apply kcoords_injective F e.emb
  rw [map_sub, kcoords_act F _ e e, hs, kcoords_act F _ d.c e]
  change write _ _ _ _ _ = d.c.act e j (d.layout _)
  rw [d.layout_z, write_restrict _ _ _ _ _ _ g (GalAbs.restrict_apply j g)]

private lemma factor {G : AV ℚ} {M : Type} [Field M] [a : Algebra ℚ M] [Algebra K M]
    (j : Ω ℚ →ₐ[ℚ] Ω K)
    (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure M)
    (x : G.galPts.H1) (h : G.galResH1 (L := K) j x = 0) :
    G.galResH1 (L := M) i x = 0 := by
  have : IsScalarTower ℚ K M := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact G.galResH1_eq_zero_of_factor (L := K) j i x h

lemma mem_sha [Places ℚ] (b) : d.cls b ∈ (A F).sha := by
  rw [GS.mem_sha_iff]
  rintro (v | v)
  · let j : Ω ℚ →ₐ[ℚ] Ω ℚ_[v.p] := by exact GalAbs.lift ℚ ℚ_[v.p]
    obtain ⟨ht,hq⟩ := d.places v.p (d.c.map j)
    exact factor (G := A F) (a := (Place.finite v).instAlgebraCompletion) (K := ℚ_[v.p]) j _ _
      (d.split b j (writes _ _ _ _ (.inr ht) (.inr hq)))
  · let := v.rclike
    let j : Ω ℚ →ₐ[ℚ] Ω ℝ := by exact GalAbs.lift ℚ ℝ
    obtain ⟨r,_,_⟩ := d.test
    exact factor (G := A F) (a := (Place.infinite v).instAlgebraCompletion) (K := ℝ) j _ _
      (d.split b j (writes _ _ _ _
        (.inr (cycl_split _ _ r.emb)) (.inr (square_split _ _ r.u r.sq))))

variable [Places ℚ]

def visible : Code →+ (A F).Sha :=
  d.cls.codRestrict _ d.mem_sha

lemma visible_zero (b) : d.visible b = 0 ↔ 5 ∣ b.1 ∧ Binary.level b.2 :=
  Subtype.ext_iff.trans (d.cls_zero b)

end Setup

abbrev Label := Five × Bits

def label : Code →+ Label where
  toFun b := (b.1,Binary.reduce b.2)
  map_zero' := by simp
  map_add' := by intros; simp

def reprCode (a : Label) : Code := (a.1.val,Binary.expand a.2)

lemma label_repr (a) : label (reprCode a) = a := by
  simp [label, reprCode,Binary.reduce_expand]

lemma label_zero (b) : label b = 0 ↔ 5 ∣ b.1 ∧ Binary.level b.2 := by
  simp [Prod.ext_iff,label,Binary.reduce_zero,ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma card_label : Nat.card Label = 80 := by
  rw [Nat.card_prod, Binary.card,Nat.card_eq_fintype_card]
  rw [show Fintype.card Five = 5 from ZMod.card 5]

namespace Setup

variable {F : EC ℚ} (d : Setup F) [Places ℚ]

lemma visible_eq_iff (x y) : d.visible x = d.visible y ↔ label x = label y := by
  rw [←sub_eq_zero, ←map_sub, visible_zero, ←label_zero,map_sub,sub_eq_zero]

def showClass : Label →+ (A F).Sha where
  toFun a := d.visible (reprCode a)
  map_zero' := by rw [visible_zero, ← label_zero,label_repr]
  map_add' := by intros; rw [←map_add,visible_eq_iff,map_add,label_repr,label_repr,label_repr]

lemma showClass_label (b) : d.showClass (label b) = d.visible b :=
  (d.visible_eq_iff _ _).mpr (label_repr _)

lemma showClass_injective : Function.Injective d.showClass := by
  intro x y e
  exact ((label_repr x).symm.trans ((d.visible_eq_iff _ _).mp e)).trans (label_repr y)

end Setup
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber
