module

public import OAI.NumberTheory.Langlands.AG.SupMul.Coords.CoordEuler
public import OAI.NumberTheory.Langlands.AG.Integrate

import OAI.NumberTheory.Langlands.AG.SpaceOpen
import OAI.NumberTheory.Langlands.AG.Op.RightFactor

/-! # Calibrate a product of Euler numbers by excision and coordinate normalization -/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space
variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] {X Y Z T U : Space k}
  {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X}

namespace Op

open Langlands

def forgetSupport (f : Y ⟶ X) : Op f →ₗ[ℚ] A X :=
  postₗ f (Category.comp_id _)

lemma forgetSupport_post (hf : BProper f) (hg : BProper g) (e : g ≫ f = h) (α : Op h) :
    forgetSupport f (α.post g e) = forgetSupport h α := by
  subst h
  exact post_post α hg hf (.id _) _ _ _

lemma integral_forgetSupport (hf : BProper f) (hg : BProper g) (α : Op f) (β : Op g) :
    α.integral (forgetSupport g β) = forgetSupport _ (α.thenOp β) := by
  rw [integral_def]
  change forgetSupport _ (α.thenAs (β.post _ _) _) = _
  rw [thenAs_post _ _ hf.rep hg (.id _) _ _ rfl rfl, forgetSupport_post hf hg]


variable [Orientation k] [FlatBasic k]

lemma flat_excision (hf : BProper f) (hg : BProper g) (β : Op g)
    {j : T ⟶ Y} {i : U ⟶ T} {a : U ⟶ Z} (q : IsPullback a i g j)
    (hj : OpenImm j) (ho : ∀ z, ptMap g z ∈ Set.range (ptMap j))
    {d : ℕ} (hd : BFlat f d) :
    BProper (i ≫ j ≫ f) ∧
    (flatOp f).integral (forgetSupport g β) =
      forgetSupport _ ((flatOp (j ≫ f)).thenOp (β.base q)) := by
  have : IsIso a :=
    (hj.base q.flip).isIso (by
      intro z
      change z ∈ Set.range (ptMap a)
      rw [q.range_ptMap]
      exact ho z)
  have e : a ≫ g ≫ f = i ≫ j ≫ f := by rw [← Category.assoc,q.w,Category.assoc]
  refine ⟨e ▸ (BEquiv.iso a).proper.comp (hg.comp hf),?_⟩
  have h := hj.bsmooth.flat
  rw [integral_forgetSupport hf hg, ← flatOp_thenAs hd h rfl, thenOp, thenOp,
    assoc _ _ _ hf.rep h.rep (hg.rep.base q) _ _ rfl (Category.assoc _ _ _),
    interchange β _ hg.rep h.rep q q.w rfl, flatOp_base h,
    ← assoc _ _ _ hf.rep hg.rep (h.rep.base q.flip) rfl e,
    ← forgetSupport_post (hg.comp hf) (BEquiv.iso a).proper e,
    flatOp_iso a, thenEquiv_post (hg.comp hf).rep (BEquiv.iso a)]

end Op

namespace SupMul
open QC locus

variable {s t u v : Set Y.Pt} {ι : Type} [Orientation k]

omit [Orientation k] in
private lemma pair_heq (e : s = u) (e' : t = v) {α : Op (incl s)} {α' : Op (incl u)}
    {β : Op (incl t)} {β' : Op (incl v)}
    (hα : α ≍ α') (hβ : β ≍ β') :
    pair rfl α β ≍ pair rfl α' β' := by
  subst e e'
  cases hα; cases hβ; rfl

private lemma list_pow [EulerOnAPI k] {E : QC Y} (x : ι → E.Sec)
    (y : ι → (QC.unit Y).Sec) (φ : QC.unit Y ≅ E)
    (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    (h : ∀ i, x i = ((y i) ^ (n i)).map φ.hom)
    (l : List ι) :
    zeros x l = zeros y l ∧
    eulerList x l ≍ (((l.map n).prod : ℚ) • eulerList y l) := by
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil, Nat.cast_one, one_smul]
    exact ⟨rfl,HEq.refl (unit Y)⟩
  | cons i l ih =>
    have e : (x i).zeroSet = (y i).zeroSet := by rw [h, zero_iso, zero_pow _ (hn i)]
    refine ⟨by rw [zeros, zeros, e, ih.1],?_⟩
    rw [eulerList, eulerList, List.map_cons, List.prod_cons, Nat.cast_mul,
      mul_smul, ← map_smul, ← LinearMap.smul_apply, ← map_smul]
    refine pair_heq e ih.1 ?_ ih.2
    have h1 : (QC.unit Y).HasRank 1 := (Line.one Y).isLine
    have hc := (y i).isClosed_zeroSet h1.isBundle
    unfold single
    rw [e, h, eulerOn_iso _ h1 _ hc, euler_pow _ (hn i) hc subset_rfl]

variable [EulerOnAPI k] [EulerAPI k] [FlatAPI k] [CycleAPI k]

omit [EulerOnAPI k] in
private lemma coords_forget {α : Op (incl s)} (hf : BProper (incl s ≫ f))
    {y : ι → (QC.unit Y).Sec} {l : List ι} (hy : Coords f y l) (d : ℚ)
    (e : s = zeros y l) (h : α ≍ (d • eulerList y l)) :
    Op.forgetSupport _ ((flatOp f).thenOp α) = d • (1 : A X) := by
  subst s
  rw [eq_of_heq h, Op.thenOp, ← Op.thenAsₗ_apply, map_smul, map_smul,
    Op.thenAsₗ_apply]
  obtain ⟨w,ew,_,h⟩ := hy.normalize
  have hw : BProper w := .of_comp (ew.symm ▸ BProper.id X) hf.rep
  unfold Op.thenOp at h
  rw [h, Op.forgetSupport_post hf hw]
  congr 1
  exact Op.post_id _ (.id X)

lemma calibrate (hf : BProper f) {d : ℕ} (hd : BFlat f d)
    {j : T ⟶ Y} (hj : OpenImm j)
    {E : QC Y} (hE : E.HasRank 1) (x : ι → E.Sec) (l : List ι)
    (ho : zeros x l ⊆ Set.range (ptMap j))
    {y : ι → (QC.unit T).Sec} (hy : Coords (j ≫ f) y l)
    (φ : QC.unit T ≅ (QC.pull j).obj E)
    (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    (h : ∀ i, (x i).pull j = ((y i) ^ (n i)).map φ.hom) :
    (flatOp f).integral ((chern E 1)^l.length) = ((l.map n).prod : ℚ) • (1 : A X) := by
  obtain ⟨hp,hq⟩ := Op.flat_excision hf (proper (closed_zeros hE.isBundle x l))
    (eulerList x l) (pbEq j (zeros_pull x l j).symm) hj (fun t => ho (locus.mem t)) hd
  rw [← erase_eulerList hE x l]
  rw [eulerList_pull hE] at hq
  obtain ⟨e,h⟩ := list_pow (fun i => (x i).pull j) y φ n hn h l
  exact hq.trans (coords_forget hp hy _ e h)

omit [EulerOnAPI k] in
lemma c1_cover {L : Line X} {M : ι → Line X}
    (x : L.sheaf.Sec) (y : ∀ i, (M i).sheaf.Sec) (t : Finset ι)
    (h : ∀ z ∈ x.zeroSet, (∀ i ∈ t, z ∈ (y i).zeroSet) → False) :
    (∏ i ∈ t, c1 (M i)) * c1 L = 0 := by
  classical
  have aux (r : Finset ι) :
      ∃ (s : Set X.Pt) (α : Op (incl s)), IsClosed s ∧
        (∀ z ∈ s, z ∈ x.zeroSet ∧ ∀ i ∈ r, z ∈ (y i).zeroSet) ∧
        erase α = (∏ i ∈ r, c1 (M i)) * c1 L := by
    induction r using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, one_mul]
      exact ⟨_,single x,x.isClosed_zeroSet L.isLine.isBundle, by simp,erase_single L.isLine _⟩
    | @insert i r hi ih =>
      obtain ⟨s,α,hs,hm,e⟩ := ih
      have hc := (y i).isClosed_zeroSet (M i).isLine.isBundle
      refine ⟨_,pair rfl α (single (y i)), hs.inter hc, fun z hz => ?_,?_⟩
      · refine ⟨(hm _ hz.1).1,fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl|h'
        · exact hz.2
        · exact (hm _ hz.1).2 _ h'
      rw [erase_pair hs hc, e, erase_single (M i).isLine, Finset.prod_insert hi, mul_assoc]
      rfl
  obtain ⟨s,α,hs,hm,e⟩ := aux t
  have he := Set.eq_empty_of_forall_notMem (fun z hz => h z (hm z hz).1 (hm z hz).2)
  rw [←e, op_zero he α, map_zero]

end SupMul
end OAI.NumberTheory.Langlands.AG
