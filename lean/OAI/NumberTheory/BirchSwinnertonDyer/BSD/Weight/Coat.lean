module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GraphTrack
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Sylow

/-!
# Induction on ℓ-group covers

Via finite index subgroups.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight
open CategoryTheory BSD.Plate BSD.Plate.Sing Function

variable {p : ℕ} [hp : Fact p.Prime]

section
variable {G : Type} [Group G]
open Subgroup


private lemma enlarge₀ [Finite G] (P : IsPGroup p G) (H : Subgroup G) (hH : H ≠ ⊤) :
    ∃ J : Subgroup G, H ≤ J ∧ ∃ χ : J →* Multiplicative (ZMod p),
      Surjective χ ∧ ∀ g : J, χ g = 1 ↔ (g : G) ∈ H := by
  obtain ⟨n,hn⟩ := (P.to_subgroup H).exists_card_eq
  obtain ⟨m,hm⟩ := P.exists_card_eq
  have hc : n < m := (pow_lt_pow_iff_right₀ hp.out.one_lt).mp (by
    rw [← hn, ← hm]
    exact lt_of_le_of_ne H.card_le_card_group (mt H.eq_top_of_card_eq hH))
  obtain ⟨J,hJ,le⟩ := Sylow.exists_subgroup_card_pow_succ (hm.symm ▸ pow_dvd_pow p hc) hn
  let N := H.subgroupOf J
  have hN : Nat.card N = p^n :=
    (Nat.card_congr (subgroupOfEquivOfLe le).toEquiv).trans hn
  have hi : N.index = p := mul_left_cancel₀ (Nat.card_pos (α := N)).ne' (by
    rw [N.card_mul_index,hJ,hN,pow_succ])
  have : N.Normal := by
    apply normal_of_index_eq_minFac_card
    rw [hi,hJ]
    have hpr := Nat.minFac_prime (one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero n)).ne'
    exact ((Nat.prime_dvd_prime_iff_eq hpr hp.out).mp
      (hpr.dvd_of_dvd_pow (Nat.minFac_dvd _))).symm
  let e : J ⧸ N ≃* Multiplicative (ZMod p) :=
    mulEquivOfPrimeCardEq hi
      ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_eq_fintype_card.trans (ZMod.card p)))
  refine ⟨J,le,e.toMonoidHom.comp (QuotientGroup.mk' N),
    e.surjective.comp QuotientGroup.mk_surjective, fun g ↦ ?_⟩
  change e (QuotientGroup.mk g) = 1 ↔ g ∈ N
  rw [← map_one e,e.injective.eq_iff,QuotientGroup.eq_one_iff]

private lemma enlarge (H : Subgroup G) [H.FiniteIndex] (hH : H ≠ ⊤)
    (n : ℕ) (hn : ∀ g : G, g^(p^n) ∈ H) :
    ∃ J : Subgroup G, H ≤ J ∧ ∃ χ : J →* Multiplicative (ZMod p),
      Surjective χ ∧ ∀ g : J, χ g = 1 ↔ (g : G) ∈ H := by
  let q := QuotientGroup.mk' H.normalCore
  have : Finite (G ⧸ H.normalCore) := inferInstance
  have qs : Surjective q := QuotientGroup.mk_surjective
  have P : IsPGroup p (G ⧸ H.normalCore) := by
    intro g
    obtain ⟨g,rfl⟩ := qs g
    refine ⟨n, ?_⟩
    rw [← map_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    intro x
    rw [← conj_pow]
    exact hn _
  have hm : (H.map q).comap q = H :=
    comap_map_eq_self ((QuotientGroup.ker_mk' H.normalCore).le.trans H.normalCore_le)
  have ht : H.map q ≠ ⊤ := by
    intro h; apply hH; rw [← hm,h]; rfl
  obtain ⟨J,le,χ,hχ,eχ⟩ := enlarge₀ P _ ht
  let f : (J.comap q) →* J :=
    (q.comp (J.comap q).subtype).codRestrict J fun g ↦ g.2
  have hf : Surjective f := by
    rintro ⟨g,hg⟩; obtain ⟨g,rfl⟩ := qs g
    exact ⟨⟨g,hg⟩,rfl⟩
  refine ⟨_,(map_le_iff_le_comap).mp le,χ.comp f,hχ.comp hf,fun g ↦ ?_⟩
  refine (eχ (f g)).trans ?_
  exact SetLike.ext_iff.mp hm g.val

end

open scoped Common.Analytic
attribute [local instance] PathConnectedSpace.of_locallyPathConnectedSpace

variable {X E : QP K} {u : E ⟶ X}

public structure Turn (u : E ⟶ X) (a : Betti (X.space.pt cx) (ZMod p)) : Prop where
  tracks : Tracks u a
  deg : (Betti _ _).Deg 1 a
  ne_zero : a ≠ 0
  surjective (x) : Function.Surjective (loopHom x a)
  card (x) : Nat.card (u.hom.app cx ⁻¹' {x}) = p


variable [ConnectedSpace (X.space.pt cx)]

private lemma turn_of_kernel [ConnectedSpace (E.space.pt cx)]
    (hu : u.hom.IsEtCover) {x e} (he : u.hom.app cx e = x)
    (χ : FundamentalGroup _ x →* Multiplicative (ZMod p)) (hs : Surjective χ)
    (hk : u.sheetGroup he = χ.ker) : ∃ a : Betti _ (ZMod p), Turn u a := by
  obtain ⟨a,ha,rfl⟩ := (existsUnique_loopHom χ).exists
  have ht := tracks_of_sheetGroup hu he hk
  refine ⟨a,ht,ha,?_,fun x' m ↦ ?_,fun x' ↦ ?_⟩
  · rintro rfl
    obtain ⟨γ,h⟩ := hs (Multiplicative.ofAdd 1)
    apply zero_ne_one (α := ZMod p)
    exact (map_zero (evalLoop γ)).symm.trans (congrArg Multiplicative.toAdd h)
  · obtain ⟨γ,rfl⟩ := hs m
    let t := PathQ.some x' x
    exact ⟨_, evalLoop_conjugate t γ a⟩
  · rw [ht.numSheets₁ hs,Nat.card_eq_fintype_card,ZMod.card]


private lemma refine_sheet [ConnectedSpace (E.space.pt cx)]
    (hu : u.hom.IsEtCover) {x e} (he : u.hom.app cx e = x)
    (hne : u.sheetGroup he ≠ ⊤) (n : ℕ)
    (hpw : ∀ γ : FundamentalGroup _ x, γ^(p^n) ∈ u.sheetGroup he) :
    ∃ (Y : QP K) (v : Y ⟶ X) (w : E ⟶ Y), w ≫ v = u ∧
      v.hom.IsEtCover ∧ ConnectedSpace (Y.space.pt cx) ∧
      (∃ a : Betti _ (ZMod p), Turn w a) ∧
      ∃ y, ∃ hy : v.hom.app cx y = x, u.sheetGroup he < v.sheetGroup hy := by
  have := QP.sheetGroup_finiteIndex hu he
  obtain ⟨J,le,χ,hχ,eχ⟩ := enlarge _ hne n hpw
  have := Subgroup.finiteIndex_of_le le
  obtain ⟨Y,v,hv,c,y,hy,rfl⟩ := QP.realizeSheet J
  obtain ⟨w,hw,hwe⟩ := QP.lift_of_sheetGroup_le hv he hy le
  refine ⟨Y,v,w,hw,hv,c,?_,y,hy,lt_of_le_not_ge le ?_⟩
  · refine turn_of_kernel (QP.etCover_of_comp hu hv hw) hwe
      (χ.comp (v.sheetMap hy).rangeRestrict)
      (hχ.comp (v.sheetMap hy).rangeRestrict_surjective) ?_
    rw [← QP.comap_sheetGroup hv hw hwe he hy]
    ext γ; exact (eχ ((v.sheetMap hy).rangeRestrict γ)).symm
  · intro hs
    obtain ⟨g,h⟩ := hχ (Multiplicative.ofAdd 1)
    exact zero_ne_one (α := ZMod p)
      (congrArg Multiplicative.toAdd (((eχ g).mpr (hs g.2)).symm.trans h))

/-- Induction on connected covers with ℓ-group monodromy.
The step `w` is itself such a cover (`turn.tracks`, `TracksAll.isCoat`). -/
public theorem IsCoat.induct (hu : IsCoat p u)
    (P : ∀ {Y : QP K}, (Y ⟶ X) → Prop)
    (iso : ∀ {Y} (v : Y ⟶ X), IsIso v → P v)
    (step : ∀ {Y D} (v : Y ⟶ X), IsCoat p v → P v →
      ∀ (w : D ⟶ Y) (a : Betti (Y.space.pt cx) (ZMod p)), Turn w a → P (w ≫ v)) :
    P u := by
  obtain ⟨hu,c,x,e,he,n,hpw⟩ := hu
  generalize hh : (u.sheetGroup he).index = m
  induction m using Nat.strong_induction_on generalizing E with
  | _ _ ih =>
    by_cases h : u.sheetGroup he = ⊤
    · exact iso _ (QP.isIso_of_sheetGroup_top hu he h)
    obtain ⟨Y,v,w,rfl,hv,c',⟨a,ha⟩,y,hy,lt⟩ := refine_sheet hu he h n hpw
    have hpw' := fun γ ↦ lt.le (hpw γ)
    refine step v ⟨hv,c',x,y,hy,n,hpw'⟩ ?_ w a ha
    have := QP.sheetGroup_finiteIndex hu he
    exact ih _ ((Subgroup.index_strictAnti lt).trans_eq hh) hv c' y hy hpw' rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight
