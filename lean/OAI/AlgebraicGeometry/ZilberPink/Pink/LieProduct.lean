/-
The original formalization records similarities to the sources cited below.
Their notices are reproduced here.

Mathlib.Algebra.Group.Subgroup.Basic
Copyright (c) 2020 Kexing Ying. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kexing Ying
-/

module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.GroupProduct
public import OAI.AlgebraicGeometry.ZilberPink.Pink.RadicalMaps
import OAI.NumberTheory.Transcendence.Groups.Structure.JordanGroup

/-!
# Pairs: subgroups and Lie algebra
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp
variable {G H K L : QGrp}

lemma both_split (x : G) (y : H) : both x y = inl H x * inr G y := by
  rw [inl_apply,inr_apply,← both_mul,mul_one,one_mul]

lemma commute_inl_inr (x : G) (y : H) : Commute (inl H x) (inr G y) := by
  show _ * _ = _ * _
  simp only [inl_apply,inr_apply,← both_mul,mul_one,one_mul]

lemma unip_both (x : G) (y : H) (hx : IsUnip x.val) (hy : IsUnip y.val) :
    IsUnip (both x y).val := by
  rw [both_split]
  exact IsUnip.mul
    (G.closed.map_isUnip _ (inl H).regular_rep hx)
    (H.closed.map_isUnip _ (inr G).regular_rep hy)
    ((commute_inl_inr x y).map (G.pair H).std)

namespace QSub
variable (S : G.QSub) (T : H.QSub)

/-- Product subgroup. -/
def cross : (G.pair H).QSub := fst.pull S ⊓ snd.pull T

lemma mem_cross (x) :
    x ∈ (S.cross T).inside ↔ fst x ∈ S.inside ∧ snd x ∈ T.inside :=
  and_congr (fst.mem_pull ..) (snd.mem_pull ..)

lemma skin_cross (X) :
    X ∈ (S.cross T).skin ↔ fst.d X ∈ S.skin ∧ snd.d X ∈ T.skin := by
  rw [cross,skin_inf,fst.skin_pull,snd.skin_pull]; rfl

lemma cross_mono {S₁ S₂ : G.QSub} {T₁ T₂ : H.QSub} (hs : S₁ ≤ S₂) (ht : T₁ ≤ T₂) :
    S₁.cross T₁ ≤ S₂.cross T₂ := inf_le_inf (fst.pull_mono hs) (snd.pull_mono ht)

lemma Normal.inf {S T : G.QSub} (hs : S.Normal) (ht : T.Normal) : (S ⊓ T).Normal := by
  rw [normal_iff] at *
  exact ⟨fun x h g => ⟨hs.conj_mem x h.1 g,ht.conj_mem x h.2 g⟩⟩

variable {S T}

lemma Normal.cross (hs : S.Normal) (ht : T.Normal) : (S.cross T).Normal :=
  (normal_pull fst hs).inf (normal_pull snd ht)

lemma Drop.cross (hs : S.Drop) (ht : T.Drop) : (S.cross T).Drop := by
  have hn := hs.normal.cross ht.normal
  refine ⟨hn,(le_iff ..).mpr (le_unipotentRadical (S.cross T).le hn ?_)⟩
  intro x hx
  let a := (⟨x,(S.cross T).le hx⟩ : G.pair H)
  obtain ⟨hb,hc⟩ := (S.mem_cross T a).mp hx
  change IsUnip a.val
  rw [← both_unpair a]
  exact unip_both _ _ (hs.unip hb) (ht.unip hc)

lemma cross_bot : (⊥ : G.QSub).cross (⊥ : H.QSub) = ⊥ := by
  refine bot_unique fun x hx => ?_
  rw [mem_cross,mem_bot,mem_bot] at hx
  rw [mem_bot,← both_unpair x,hx.1,hx.2,both_one]

lemma Drop.plus_cross (hs : S.Drop) (ht : T.Drop) (x) :
    x ∈ (S.cross T).plus ↔ fst x ∈ S.plus ∧ snd x ∈ T.plus := by
  rw [(hs.cross ht).mem_plus,mem_cross,hs.mem_plus,ht.mem_plus]
  simp only [map_mul,map_inv,fst.gal,snd.gal]

end QSub

lemma rind_pair : (G.pair H).unipRad = G.unipRad.cross H.unipRad :=
  le_antisymm (le_inf
    ((fst.push_le ..).mp (fst.push_rind surj_fst).le)
    ((snd.push_le ..).mp (snd.push_rind surj_snd).le))
    (G.rind_drop.cross H.rind_drop).le

lemma red_pair (hg : G.Red) (hh : H.Red) : (G.pair H).Red := by
  rw [red_iff,rind_pair,G.red_iff.mp hg,H.red_iff.mp hh,QSub.cross_bot]

lemma d_ext {X Y : (G.pair H).lie} (h : fst.d X = fst.d Y) (k : snd.d X = snd.d Y) :
    X = Y := by
  rw [← sub_eq_zero,← Submodule.mem_bot ℂ,← QSub.skin_bot,← QSub.cross_bot,QSub.skin_cross]
  simp only [map_sub,h,k,sub_self,Submodule.zero_mem,and_self]

lemma d_trivialHom (X) : (trivialHom G H).d X = 0 := by
  have e : (trivialHom G H).kernel = ⊤ :=
    top_unique fun _ _ => ((trivialHom G H).mem_kernel _).mpr rfl
  change X ∈ LinearMap.ker _
  rw [← (trivialHom G H).skin_kernel,e,QSub.skin_top]
  trivial

/-- Pair Lie algebra elements. -/
def bothD : G.lie × H.lie →ₗ[ℂ] (G.pair H).lie :=
  (inl H).d.toLinearMap.coprod (inr G).d.toLinearMap

lemma bothD_eq (p : G.lie × H.lie) :
    bothD p = (inl H).d p.1 + (inr G).d p.2 := rfl

@[simp] lemma fst_bothD (p : G.lie × H.lie) : fst.d (bothD p) = p.1 := by
  have l : fst.comp (inl H) = G.id := Hom.ext_fun fun x => fst_both x 1
  have r : fst.comp (inr G) = trivialHom H G := Hom.ext_fun fun x => fst_both 1 x
  rw [bothD_eq,map_add,← Hom.d_comp,← Hom.d_comp,l,r,d_id,d_trivialHom,add_zero]

@[simp] lemma snd_bothD (p : G.lie × H.lie) : snd.d (bothD p) = p.2 := by
  have l : snd.comp (inl H) = trivialHom G H := Hom.ext_fun fun x => snd_both x 1
  have r : snd.comp (inr G) = H.id := Hom.ext_fun fun x => snd_both 1 x
  rw [bothD_eq,map_add,← Hom.d_comp,← Hom.d_comp,l,r,d_id,d_trivialHom,zero_add]

lemma bothD_unpair (X : (G.pair H).lie) : bothD (fst.d X,snd.d X) = X :=
  d_ext (fst_bothD _) (snd_bothD _)

lemma gal_bothD (σ) (X : G.lie) (Y : H.lie) :
    (G.pair H).lieGal σ (bothD (X,Y)) = bothD (G.lieGal σ X,H.lieGal σ Y) := by
  apply d_ext <;> simp only [Hom.d_gal,fst_bothD,snd_bothD]
