module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Machine
import OAI.NumberTheory.Langlands.CRT
import OAI.NumberTheory.Langlands.AR.Maps
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Prime index laws for first engines
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open Mixed
open scoped Ac

namespace Mixed.Ix

variable {i j : Ix}

theorem carve (hi : 0 ≤ i) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ i.degree) :
    ∃ k : Ix, 0 ≤ k ∧ k ≤ i ∧ k.degree = w := by
  rcases hw.eq_or_lt with rfl|hw
  · exact ⟨0,le_rfl,hi,map_zero _⟩
  have hp := hw.trans_le hw'
  refine ⟨(w / i.degree) • i,
    fun p => ?_,fun p => ?_, ?_⟩
  · simpa using mul_nonneg (div_nonneg hw.le hp.le) (hi p)
  · simpa using mul_le_of_le_one_left (hi p) ((div_le_one hp).mpr hw')
  · change ((w / i.degree) • i).sum (fun _ x => x) = w
    rw [Finsupp.sum_smul_index (by simp), Finsupp.sum, ← Finset.mul_sum,
      ← Finsupp.degree_apply, div_mul_cancel₀ _ hp.ne']

private theorem split_index (hi : 0 ≤ i) (hj : 0 ≤ j)
    {r : Ix} (hr : 0 ≤ r) (hle : r ≤ i ⊔ j) :
    ∃ k l : Ix, 0 ≤ k ∧ 0 ≤ l ∧ k ≤ i ∧ l ≤ j ∧
      Disjoint k.support l.support ∧ k + l = r := by
  refine ⟨r.filter (fun p => r p ≤ i p), r.filter (fun p => ¬r p ≤ i p),
    fun p => ite_nonneg (hr p) le_rfl,fun p => ite_nonneg (hr p) le_rfl,
    fun p => ?_, fun p => ?_, Finset.disjoint_left.mpr (fun {p} => ?_), ?_⟩
  · rw [Finsupp.filter_apply]; split
    · assumption
    · exact hi p
  · rw [Finsupp.filter_apply]; split
    · exact (le_max_iff.mp (hle p)).resolve_left (by assumption)
    · exact hj p
  · by_cases h : r p ≤ i p <;> simp [h]
  · ext p; rw [Finsupp.add_apply, Finsupp.filter_apply, Finsupp.filter_apply]
    split_ifs <;> simp

end Mixed.Ix

namespace First.Machine
open OrdFrame

variable {o : OrdFrame} {T : PlaceTower}
  (M : Machine o T) {F : GField} {m : o.Axes} {U V W : o.Width} {i j : Ix}

lemma tape_len : len M.G (M.gen (tape F m U)) = m.r F * U.w :=
  (Sb.rk_top ..).symm.trans (M.mass ..)

lemma epic_rad (h : Hop U.w V.w i) :
    (M.gen.map (rad F m U V i)).Epic := by
  obtain ⟨g,hg⟩ := rad_split F m h
  apply Mor.Epic.of_seq (f := M.gen.map g)
  rw [← M.gen.map_seq, hg, M.gen.map_aid]
  exact (IsoA.refl _).hom_epic

lemma rad_ker (h : Hop U.w V.w i) :
    (M.gen.map (rad F m U V i)).ker = M.index F m U i := by
  let W := o.width (U.w-i.degree)
  let e : IsoA (tape F m V) (tape F m W) :=
    swap F m V W (by rw [← h.sub_degree]; exact (width_w (sub_nonneg.mpr h.degree_le)).symm)
  rw [← (M.gen.map_isIso e.hom_isIso).monic.ker_seq, ← M.gen.map_seq]
  change (_root_.OAI.NumberTheory.Langlands.Mor.ker (M.gen.map (_ ≫ₐ arrow _ _ _))) = _
  rw [← rad_zero, rad_comp, add_zero]
  · rfl
  · exact h.nn
  · exact le_rfl
  · rw [map_zero, add_zero]
    rw [← h.sub_degree]
    exact (width_w (sub_nonneg.mpr h.degree_le)).le

lemma index_rank {i : Ix} (hi : 0 ≤ i) :
    rk (M.index F m U i) = m.r F * min U.w i.degree := by
  let V := o.width (U.w-i.degree)
  let f := M.gen.map (rad F m U V i)
  have h := (len M.G).ker_add_rk f
  change rk (M.index F m U i) + _ = _ at h
  rw [tape_len] at h
  rcases le_total U.w i.degree with hw|hw
  · have hz : len M.G (M.gen (tape F m V)) = 0 := by
      rw [tape_len]
      change _ * max (_-_) 0 = _
      rw [max_eq_right (sub_nonpos.mpr hw), mul_zero]
    have hr : (len M.G).rk f = 0 := by
      apply le_antisymm _ (Length.rk_nonneg ..)
      rw [← hz]
      exact Length.rk_le_tgt ..
    rw [hr, add_zero] at h
    rwa [min_eq_left hw]
  · have hv : V.w = U.w - i.degree := width_w (sub_nonneg.mpr hw)
    have he : f.Epic := M.epic_rad ⟨hi,V.nonneg,hv.symm⟩
    rw [Length.rk_epic _ he, tape_len, hv, mul_sub] at h
    rw [min_eq_right hw]
    linarith

lemma index_top (hi : 0 ≤ i) (h : U.w ≤ i.degree) :
    M.index F m U i = ⊤ :=
  eq_of_le_of_rk_ge le_top (by rw [M.index_rank hi, M.mass, min_eq_left h])

lemma d_index :
    M.d _ (M.index F m U i) = 0 :=
  (M.flat 0).d_ker _

lemma pull_index (h : Hop U.w V.w i) (hj : 0 ≤ j) :
    (M.gen.map (rad F m U V i)).pull (M.index F m V j) = M.index F m U (i+j) := by
  rcases le_total V.w j.degree with hj'|hj'
  · have hh : U.w ≤ (i+j).degree := by
      rw [map_add, ← sub_le_iff_le_add', h.sub_degree]
      exact hj'
    rw [M.index_top hj hj', Mor.pull_top, M.index_top (add_nonneg h.nn hj) hh]
  let W := o.width (V.w-j.degree)
  have hop : Hop V.w W.w j := ⟨hj,W.nonneg,(width_w (sub_nonneg.mpr hj')).symm⟩
  rw [← M.rad_ker hop, ← Mor.ker_seq, ← M.gen.map_seq, rad_comp _ _ _ _ _ h.nn hj,
    M.rad_ker (h.trans hop)]
  rw [← hop.sub_degree, sub_add_cancel]

lemma push_index (h : Hop U.w V.w i) (hj : 0 ≤ j) :
    (M.gen.map (rad F m U V i)).push (M.index F m U (i+j)) = M.index F m V j := by
  rw [← M.pull_index h hj, (M.epic_rad h).push_pull]

lemma index_mono (hi : 0 ≤ i) (hle : i ≤ j) :
    M.index F m U i ≤ M.index F m U j := by
  rcases le_total U.w i.degree with hw|hw
  · rw [M.index_top (hi.trans hle) (hw.trans (Ix.degree_le hle))]
    exact le_top
  let V := o.width (U.w-i.degree)
  have h : Hop U.w V.w i := ⟨hi,V.nonneg,(width_w (sub_nonneg.mpr hw)).symm⟩
  rw [show j = i + (j - i) by abel,
    ← M.pull_index h (sub_nonneg.mpr hle), ← M.rad_ker h, ← Mor.pull_bot]
  exact Mor.pull_mono _ bot_le

lemma index_indep_top (hi : 0 ≤ i) (hj : 0 ≤ j) (hd : Disjoint i.support j.support)
    (hu : U.w = i.degree + j.degree) :
    M.index F m U i ⊓ M.index F m U j = ⊥ := by
  let V := widthOf o j hj
  let W := widthOf o i hi
  have hv : Hop U.w V.w i := ⟨hi,V.nonneg,by rw [hu, add_sub_cancel_left]; rfl⟩
  have hw : Hop U.w W.w j := ⟨hj,W.nonneg,by rw [hu, add_sub_cancel_right]; rfl⟩
  rw [← M.rad_ker hv, ← M.rad_ker hw, ← bip.ker_lift, ← M.gen.bipIso_lift,
    (IsoA.hom_isIso _).monic.ker_seq]
  exact (M.gen.map_isIso (rad_pair F m hi hj hd hu rfl rfl)).monic.ker

lemma index_indep (hi : 0 ≤ i) (hj : 0 ≤ j) (hd : Disjoint i.support j.support)
    (hfit : i.degree + j.degree ≤ U.w) :
    M.index F m U i ⊓ M.index F m U j = ⊥ := by
  obtain ⟨p,hp⟩ := i.support.exists_notMem
  let k := Finsupp.single p (U.w - (i.degree + j.degree))
  have hk : 0 ≤ k := Finsupp.single_nonneg.mpr (sub_nonneg.mpr hfit)
  have hd' : Disjoint i.support (j+k).support :=
    ((Finset.disjoint_union_right.mpr ⟨hd, Finset.disjoint_singleton_right.mpr hp⟩).mono_right
      (Finset.union_subset_union_right Finsupp.support_single_subset)).mono_right Finsupp.support_add
  have h : U.w = i.degree + (j+k).degree := by
    rw [map_add, ← add_assoc, Finsupp.degree_single]
    ring
  rw [← le_bot_iff, ← M.index_indep_top hi (add_nonneg hj hk) hd' h]
  exact inf_le_inf_left _ (M.index_mono hj (le_add_of_nonneg_right hk))

lemma index_sup (hi : 0 ≤ i) (hj : 0 ≤ j) :
    M.index F m U (i ⊔ j) = M.index F m U i ⊔ M.index F m U j := by
  have hij : 0 ≤ i ⊔ j := hi.trans le_sup_left
  obtain ⟨r,hr,hle,he⟩ := Ix.carve hij
    (le_min U.nonneg (Ix.degree_nonneg hij)) (min_le_right ..)
  obtain ⟨k,l,hk,hl,hki,hlj,hd,rfl⟩ := Ix.split_index hi hj hr hle
  rw [map_add] at he
  have hfit := he.le.trans (min_le_left ..)
  apply Eq.symm
  refine eq_of_le_of_rk_ge (sup_le (M.index_mono hi le_sup_left)
    (M.index_mono hj le_sup_right)) (le_trans ?_ (rk_mono
      (sup_le_sup (M.index_mono hk hki) (M.index_mono hl hlj))))
  rw [← add_le_add_iff_right (rk (M.index F m U k ⊓ M.index F m U l)),
    rk_sup_add_rk_inf, M.index_indep hk hl hd hfit, rk_bot, add_zero,
    M.index_rank hij, M.index_rank hk, M.index_rank hl,
    min_eq_right ((le_add_of_nonneg_right (Ix.degree_nonneg hl)).trans hfit),
    min_eq_right ((le_add_of_nonneg_left (Ix.degree_nonneg hk)).trans hfit),
    ← mul_add, he]

end First.Machine
end OAI.NumberTheory.Langlands.ArithmeticIntersections
