module

public import OAI.NumberTheory.Langlands.FRep.Cyclic
public import OAI.NumberTheory.Langlands.FRep.KInd
public import Mathlib.GroupTheory.Nilpotent

/-!
# Relative monomiality in nilpotent groups

Toward Brauer induction (papers 6 and 8). For `G/N` nilpotent we provide an
irreducible induction step: either the restriction to `N` is simple or the given
representation is induced from a proper subgroup containing `N`.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep
open scoped _root_.OAI.GroupTheory.Langlands

open Subgroup

variable {k : Type} [Field k] {G : Type*} [Group G]

namespace Brauer

private theorem successor (N : Subgroup G) [N.Normal] [Group.IsNilpotent (G ⧸ N)]
    (h : N ≠ ⊤) :
    ∃ M : Subgroup G, ∃ h : N < M, ∃ _ : M.Normal, Group.IsNilpotent (G ⧸ M) ∧
      ∃ g : M, (Subgroup.inclusion h.le).range ⊔ zpowers g = ⊤ := by
  have : Nontrivial (G ⧸ N) := QuotientGroup.nontrivial_iff.mpr h
  obtain ⟨z, hz, hz'⟩ : ∃ z ∈ center (G ⧸ N), z ≠ 1 := by
    by_contra! hf
    exact Group.IsNilpotent.center_ne_bot (G ⧸ N) (bot_unique (fun x hx => hf x hx))
  let q := QuotientGroup.mk' N
  let M := (zpowers z).comap q
  have hc : zpowers z ≤ center (G ⧸ N) := zpowers_le.mpr hz
  have hzn : (zpowers z).Normal :=
    ⟨fun x hx g => by rw [(mem_center_iff.mp (hc hx) g), mul_inv_cancel_right]; exact hx⟩
  have hm : M.Normal := hzn.comap q
  have hle : N ≤ M := by
    intro x hx
    change (x : G ⧸ N) ∈ zpowers z
    rw [(QuotientGroup.eq_one_iff _).mpr hx]
    exact one_mem _
  have hlt : N < M := by
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective N z
    have hg' : g ∈ M := by
      change q g ∈ zpowers z
      rw [show q g = z from hg]
      exact mem_zpowers _
    exact lt_of_le_not_ge hle fun he =>
      hz' (hg.symm.trans ((QuotientGroup.eq_one_iff _).mpr (he hg')))
  refine ⟨M, hlt, hm, ?_, ?_⟩
  · apply Group.nilpotent_of_surjective (QuotientGroup.map N M (.id G) hle)
    intro x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M x
    exact ⟨x, rfl⟩
  · apply exists_gen_of_cyclic (q.subgroupComap (zpowers z))
    intro x hx
    have hx' : q x = 1 := congrArg (fun a : zpowers z => a.val) hx
    exact ⟨⟨x, (QuotientGroup.eq_one_iff _).mp hx'⟩, rfl⟩

variable [IsAlgClosed k]

theorem step (N : Subgroup G) [N.Normal] [N.FiniteIndex] [Group.IsNilpotent (G ⧸ N)]
    {X : FRep k G} (hx : X.Simple) :
    (X.comp N.subtype).Simple ∨
      ∃ H : Subgroup G, N ≤ H ∧ H ≠ ⊤ ∧
        ∃ (_ : H.FiniteIndex) (S : FRep k H), (S.ind H.subtype).Iso X := by
  induction hn : N.index using Nat.strong_induction_on generalizing N with
  | h n ih =>
    by_cases he : N = ⊤
    · subst N
      exact .inl (hx.comp_of_surjective (fun g => ⟨⟨g, True.intro⟩, rfl⟩))
    obtain ⟨M, hlt, hm, hm', g, hg⟩ := successor N he
    have := finiteIndex_of_le hlt.le
    rcases ih M.index (hn ▸ index_strictAnti hlt) M rfl with hs | ⟨H, hH, hH'⟩
    swap; · exact .inr ⟨H, hlt.le.trans hH, hH'⟩
    obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero
      (mt (X.comp N.subtype).factors_eq_zero.mp hx.dim_pos.ne')
    by_cases he : i.inertia = ⊤
    swap
    · have := finiteIndex_inertia hi
      exact .inr ⟨i.inertia, i.le_inertia, he, this, _, hx.ind_clifford hi⟩
    apply Or.inl
    have hsm : (g : G) • i = i :=
      (i.mem_inertia _).mp (by rw [he]; trivial)
    have hiso : i.out.Iso (X.comp N.subtype) :=
      hs.iso_res_of_generator i.simple_out (Subgroup.inclusion hlt.le) g
        (MulAut.conjNormal (g : G)⁻¹).toMonoidHom
        (fun n => by ext; simp [mul_assoc]) hg
        (((hx.semisimple_normal N).mem_factors_iff _).mp hi)
        ((i.smul_eq_iff _ _).mp hsm).symm
    exact hiso.simple.mp i.simple_out

lemma map_subtype_lt {H : Subgroup G} (J : Subgroup H) (h : J ≠ ⊤) :
    J.map H.subtype < H := by
  have he : (⊤ : Subgroup H).map H.subtype = H := by rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  exact lt_of_le_of_ne (map_subtype_le J) (fun h' => h (map_subtype_inj.mp (h'.trans he.symm)))

lemma nilpotent_mono {L H : Subgroup G} (h : L ≤ H) (h' : Group.IsNilpotent H) :
    Group.IsNilpotent L :=
  (Group.isNilpotent_congr (subgroupOfEquivOfLe h)).mp inferInstance

private lemma nilpotent_quotient {N : Subgroup G} [N.Normal] (H : Subgroup G)
    (h : Group.IsNilpotent (H.map (QuotientGroup.mk' N))) :
    Group.IsNilpotent (H ⧸ N.subgroupOf H) := by
  let φ := (QuotientGroup.mk' N).comp H.subtype
  have ker : N.subgroupOf H = φ.ker := by
    ext x
    exact (QuotientGroup.eq_one_iff (N := N) (x : G)).symm
  apply (Group.isNilpotent_congr (QuotientGroup.quotientMulEquivOfEq ker)).mpr
  apply (Group.isNilpotent_congr (QuotientGroup.quotientKerEquivRange φ)).mpr
  dsimp only [φ]
  rw [← MonoidHom.map_range, Subgroup.range_subtype]
  exact h

variable (N : Subgroup G) [N.Normal] [N.FiniteIndex]

theorem expandNil (T : AddSubgroup (K k G))
    (hT : ∀ (J : Subgroup G) [J.FiniteIndex], ∀ (h : N ≤ J),
      Group.IsNilpotent (J.map (QuotientGroup.mk' N)) →
      ∀ S : FRep k J, (S.comp (Subgroup.inclusion h)).Simple →
        (S.ind J.subtype).Kcl ∈ T)
    (H : Subgroup G) [H.FiniteIndex] (h : N ≤ H)
    (hH : Group.IsNilpotent (H.map (QuotientGroup.mk' N))) (x : K k H) :
    x.ind H.subtype ∈ T := by
  induction hn : N.index - H.index using Nat.strong_induction_on generalizing H with
  | h n ih =>
    induction x using K.induction with
    | sub _ _ ha hb => rw [map_sub]; exact T.sub_mem ha hb
    | of i =>
      have := nilpotent_quotient H hH
      rcases step (N.subgroupOf H) i.simple_out with hs|⟨J, hJ, hj, hfin, S, e⟩
      · rw [← i.Kcl_out, K.ind_subtype_Kcl]
        exact hT H h hH i.out (hs.comp_of_surjective
          (f := (subgroupOfEquivOfLe h).symm.toMonoidHom) (subgroupOfEquivOfLe h).symm.surjective)
      · let L := J.map H.subtype
        have hL : N ≤ L :=
          fun x hx => ⟨⟨x, h hx⟩, hJ hx, rfl⟩
        have := finiteIndex_of_le hL
        have hlt : L < H := map_subtype_lt J hj
        rw [← i.Kcl_out, ← e.Kcl, ← K.ind_subtype_Kcl, K.ind_subtype_trans]
        have hd : N.index - L.index < n := by
          have := index_antitone hL
          have := index_strictAnti hlt
          omega
        exact ih _ hd L hL (nilpotent_mono (map_mono hlt.le) hH) _ rfl

/-! ### Dimension-zero variant -/

private lemma coatom_cyclic {H : Subgroup G} [H.Normal] (h : IsCoatom H) :
    IsCyclic (G ⧸ H) := by
  have := QuotientGroup.nontrivial_iff.mpr h.1
  obtain ⟨y, hy⟩ := exists_ne (1 : G ⧸ H)
  let U := (zpowers y).comap (QuotientGroup.mk' H)
  have hl : H ≤ U := by
    intro x hx
    change (x : G ⧸ H) ∈ zpowers y
    rw [(QuotientGroup.eq_one_iff _).mpr hx]
    exact one_mem _
  have he : U = ⊤ := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H y
    exact h.2 U (lt_of_le_not_ge hl (fun h' => hy ((QuotientGroup.eq_one_iff _).mpr
      (h' (show x ∈ U from mem_zpowers _)))))
  refine ⟨y, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H z
  exact show x ∈ U from he ▸ True.intro

variable [Finite G]

private lemma step_coatom [Group.IsNilpotent G] {X : FRep k G} (hx : X.Simple) :
    X.dim = 1 ∨ ∃ H : Subgroup G, H ≠ ⊤ ∧
      ∃ (_ : H.Normal) (_ : IsCyclic (G ⧸ H)) (x : K k H), x.ind H.subtype = X.Kcl := by
  rcases step (⊥ : Subgroup G) hx with hb | ⟨J, _, hn, _, S, e⟩
  · exact .inl hb.dim_of_comm
  right
  obtain ⟨H, hH, h⟩ := (eq_top_or_exists_le_coatom J).resolve_left hn
  have : H.Normal := NormalizerCondition.normal_of_coatom H
    Group.normalizerCondition_of_isNilpotent hH
  refine ⟨H, hH.1, this, coatom_cyclic hH, S.Kcl.ind (Subgroup.inclusion h), ?_⟩
  rw [K.ind_trans (Subgroup.inclusion_injective _) _ H.subtype_injective]
  exact (K.ind_subtype_Kcl ..).trans e.Kcl

end Brauer

namespace K

/-- Reduced (virtual dimension zero) part. -/
@[expose] noncomputable def red : K k G →+ K k G where
  toFun x := x - x.dim • 1
  map_zero' := by simp
  map_add' := by intros; rw [map_add, add_smul]; abel

theorem red_apply (x : K k G) : x.red = x - x.dim • 1 := rfl

@[simp] theorem dim_red (x : K k G) : x.red.dim = 0 := by simp [red_apply]

@[simp] theorem red_line (χ : G →* k) :
    (line χ).Kcl.red = (line χ).Kcl - 1 := by simp [red_apply]

end K

namespace Brauer

variable [Finite G] [IsAlgClosed k]

private lemma cyclic_reduce (T : AddSubgroup (K k G))
    (h : ∀ χ : G →* k, (line χ).Kcl - 1 ∈ T)
    (H : Subgroup G) [H.Normal] [IsCyclic (G ⧸ H)] :
    ((1 : K k H).ind H.subtype).red ∈ T := by
  let q := QuotientGroup.mk' H
  have all (x : K k (G ⧸ H)) : (x.comp q).red ∈ T := by
    induction x using K.induction with
    | sub _ _ ha hb => rw [map_sub, map_sub]; exact T.sub_mem ha hb
    | of i =>
      rw [← i.Kcl_out, (iso_line i.simple_out.dim_of_comm).Kcl, K.comp_Kcl]
      rw [show (line i.out.det).comp q = line (i.out.det.comp q) from rfl, K.red_line]
      exact h _
  specialize all ((1 : K k (⊥ : Subgroup (G ⧸ H))).ind (⊥ : Subgroup (G ⧸ H)).subtype)
  rw [K.comp_ind_subtype (QuotientGroup.mk'_surjective H), map_one] at all
  have he : (⊥ : Subgroup (G ⧸ H)).comap q = H := QuotientGroup.ker_mk' _
  exact Eq.mp (congrArg (fun J : Subgroup G => ((1 : K k J).ind J.subtype).red ∈ T) he) all

omit [IsAlgClosed k] in
private lemma red_ind (H : Subgroup G) (x : K k H) :
    (x.ind H.subtype).red = x.red.ind H.subtype +
      x.dim • ((1 : K k H).ind H.subtype).red := by
  simp only [K.red_apply, map_sub, map_zsmul, K.dim_ind_subtype, map_one, mul_one]
  rw [smul_sub, smul_smul, mul_comm x.dim]
  abel

theorem expandNilDim (T : AddSubgroup (K k G))
    (hT : ∀ J : Subgroup G, Group.IsNilpotent J → ∀ χ : J →* k,
      ((line χ).Kcl - 1).ind J.subtype ∈ T)
    (H : Subgroup G) (hH : Group.IsNilpotent H)
    (x : K k H) (h : x.dim = 0) :
    x.ind H.subtype ∈ T := by
  induction H using WellFoundedLT.induction with
  | ind H ih =>
    rw [← show x.red = x by simp [K.red_apply, h]]
    clear h
    induction x using K.induction with
    | sub _ _ ha hb => rw [map_sub, map_sub]; exact T.sub_mem ha hb
    | of i =>
      rw [← i.Kcl_out]
      rcases step_coatom i.simple_out with hl | ⟨J, hnJ, _, _, y, hy⟩
      · rw [(iso_line hl).Kcl, K.red_line]
        exact hT H hH _
      rw [← hy, red_ind, map_add, map_zsmul, K.ind_subtype_trans]
      apply T.add_mem
      · have hlt := map_subtype_lt J hnJ
        exact ih _ hlt (nilpotent_mono hlt.le hH) _ (by simp)
      · exact T.zsmul_mem
          (cyclic_reduce (T.comap (K.ind H.subtype)) (hT H hH) J) _

end Brauer
end OAI.NumberTheory.Langlands.FRep
