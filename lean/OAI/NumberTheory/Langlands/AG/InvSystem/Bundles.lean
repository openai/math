module

public import OAI.NumberTheory.Langlands.AG.InvSystem.Sections

/-!
# Descent of bundles along affine limits

Descend over small opens by local freeness; combine by lifting the
overlap isomorphism to some stage.
-/

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.InvSystem

open Space QC

local notation:91 f:92 " ◃ " M:91 => CategoryTheory.Functor.obj (pull f) M
local notation:91 f:92 " ◃ᵢ " e:91 => CategoryTheory.Functor.mapIso (pull f) e

variable {k : Type} [CommRing k] {X Y L : Space k}

@[expose] public section

abbrev leftInc (U V : Set X.Pt) : Cut (U ∩ V) ⟶ Cut U := Cut.inc Set.inter_subset_left

abbrev rightInc (U V : Set X.Pt) : Cut (U ∩ V) ⟶ Cut V := Cut.inc Set.inter_subset_right

abbrev inLeft (U V : Set X.Pt) : Cut U ⟶ Cut (U ∪ V) := Cut.inc Set.subset_union_left

abbrev inRight (U V : Set X.Pt) : Cut V ⟶ Cut (U ∪ V) := Cut.inc Set.subset_union_right

/-- Upstream QC locality tools. -/
class BundleTools (k : Type) [CommRing k] : Prop where
  rank_iso {X : Space k} {M N : QC X} (e : M ≅ N) {n : ℕ} (h : N.HasRank n) : M.HasRank n
  empty {X : Space k} (M : QC X) :
    ∃ N : QC (pt k), N.IsBundle ∧ Nonempty (toPt _ ◃ N ≅ Cut.ι (∅ : Set X.Pt) ◃ M)
  trivialize {X : Space k} [IsScheme X] {M : QC X} (h : M.IsBundle) (x : X.Pt) :
    ∃ W : Set X.Pt, IsOpen W ∧ x ∈ W ∧
      ∃ N : QC (pt k), N.IsBundle ∧ Nonempty (toPt _ ◃ N ≅ Cut.ι W ◃ M)
  glue_bundle {X : Space k} {U V : Set X.Pt} (hu : IsOpen U) (hv : IsOpen V)
    {M : QC (Cut U)} {N : QC (Cut V)} (hM : M.IsBundle) (hN : N.IsBundle)
    (e : leftInc U V ◃ M ≅ rightInc U V ◃ N) :
    ∃ P : QC (Cut (U ∪ V)), P.IsBundle ∧
      ∃ (a : inLeft U V ◃ P ≅ M) (b : inRight U V ◃ P ≅ N),
        leftInc U V ◃ᵢ a ≪≫ e = rightInc U V ◃ᵢ b
  glue_iso {X : Space k} {U V : Set X.Pt} (hu : IsOpen U) (hv : IsOpen V)
    {M N : QC (Cut (U ∪ V))}
    (a : inLeft U V ◃ M ≅ inLeft U V ◃ N)
    (b : inRight U V ◃ M ≅ inRight U V ◃ N)
    (h : leftInc U V ◃ᵢ a = rightInc U V ◃ᵢ b) :
    Nonempty (M ≅ N)

end

private def DescOn (M : QC L) (p : L ⟶ X) (U : Set X.Pt) : Prop :=
  ∃ N : QC (Cut U), N.IsBundle ∧ Nonempty (Cut.pre p U ◃ N ≅ Cut.ι _ ◃ M)

private lemma desc_alt {M : QC L} {p : L ⟶ X} {U : Set X.Pt} {N : QC (Cut U)}
    (hN : N.IsBundle) {V : Set L.Pt} (hv : V = ptMap p ⁻¹' U)
    (e : Nonempty (Cut.map p hv.subset ◃ N ≅ Cut.ι V ◃ M)) :
    DescOn M p U := by subst V; exact ⟨_, hN, e⟩

private lemma desc_pull {M : QC L} {p : L ⟶ X} {U : Set X.Pt} {q : L ⟶ Y} (f : Y ⟶ X)
    (h : q ≫ f = p) (hm : DescOn M p U) : DescOn M q (ptMap f ⁻¹' U) := by
  subst p
  obtain ⟨N, hN, e⟩ := hm
  exact desc_alt (hN.pull (Cut.pre f U)) (V := ptMap (q ≫ f) ⁻¹' U)
    (by rw [ptMap_comp']; rfl) e

private def patchIso {M : QC L} {p : L ⟶ X} {U V : Set X.Pt}
    {N : QC (Cut U)} {P : QC (Cut V)}
    (e : Cut.pre p U ◃ N ≅ Cut.ι _ ◃ M)
    (d : Cut.pre p V ◃ P ≅ Cut.ι _ ◃ M) :
    Cut.pre p (U ∩ V) ◃ leftInc U V ◃ N ≅ Cut.pre p (U ∩ V) ◃ rightInc U V ◃ P :=
  leftInc (ptMap p ⁻¹' U) (ptMap p ⁻¹' V) ◃ᵢ e ≪≫
    rightInc (ptMap p ⁻¹' U) (ptMap p ⁻¹' V) ◃ᵢ d.symm

private lemma square {A B C D : QC X} (a : A ≅ B) (b : A ≅ C) (e : B ≅ D) (d : C ≅ D)
    (w : B ≅ C) (hw : w = e ≪≫ d.symm) (h : a ≪≫ w = b) :
    a ≪≫ e = b ≪≫ d := by
  rw [← h, hw]; ext; simp

section Step

variable {M : QC L} {p : L ⟶ X} {q : L ⟶ Y} {f : Y ⟶ X}

private lemma pre_set (h : q ≫ f = p) (U : Set X.Pt) :
    ptMap p ⁻¹' U = ptMap q ⁻¹' (ptMap f ⁻¹' U) := by
  rw [← h, ptMap_comp']; rfl

private def second (h : q ≫ f = p) (U : Set X.Pt) :
    Cut (ptMap p ⁻¹' U) ⟶ Cut (ptMap f ⁻¹' U) :=
  Cut.map q (pre_set h U).subset

private lemma second_pre (h : q ≫ f = p) (U : Set X.Pt) :
    second h U ≫ Cut.pre f U = Cut.pre p U := by subst p; rfl

private lemma step [BundleTools k] (h : q ≫ f = p)
    {U V : Set X.Pt} (hu : IsOpen U) (hv : IsOpen V) {N : QC (Cut U)} {P : QC (Cut V)}
    (hN : N.IsBundle) (hP : P.IsBundle)
    (e : Cut.pre p U ◃ N ≅ Cut.ι _ ◃ M) (d : Cut.pre p V ◃ P ≅ Cut.ι _ ◃ M)
    (w : Cut.pre f (U ∩ V) ◃ leftInc U V ◃ N ≅ Cut.pre f (U ∩ V) ◃ rightInc U V ◃ P)
    (hw : resIso _ (second_pre h _) w = patchIso e d) :
    DescOn M q (ptMap f ⁻¹' (U ∪ V)) := by
  subst p
  let p := q ≫ f
  have h : q ≫ f = p := rfl
  obtain ⟨R, hR, a, b, hab⟩ := BundleTools.glue_bundle
    (hu.preimage (continuous_ptMap f)) (hv.preimage (continuous_ptMap f))
    (hN.pull (Cut.pre f U)) (hP.pull (Cut.pre f V)) w
  refine desc_alt hR (pre_set h (U ∪ V)) (BundleTools.glue_iso
    (hu.preimage (continuous_ptMap p)) (hv.preimage (continuous_ptMap p))
    (second h U ◃ᵢ a ≪≫ e) (second h V ◃ᵢ b ≪≫ d) ?_)
  let l := leftInc (ptMap p ⁻¹' U) (ptMap p ⁻¹' V)
  let r := rightInc (ptMap p ⁻¹' U) (ptMap p ⁻¹' V)
  let t := second h (U ∩ V)
  exact square (l ◃ᵢ second h U ◃ᵢ a) (r ◃ᵢ second h V ◃ᵢ b)
    (l ◃ᵢ e) (r ◃ᵢ d) (t ◃ᵢ w) hw (congrArg (fun g => t ◃ᵢ g) hab)

end Step

namespace IsAffineLimit

variable {ι : Type} [Preorder ι] {s : InvSystem k ι} {π : (i : ι) → L ⟶ s.obj i}
variable [SchemeTools k] [SectionTools k] [Nonempty ι] [IsDirectedOrder ι]
variable [BundleTools k] (h : s.IsAffineLimit π)
include h

public lemma lift_bundle {M : QC L} (hM : M.IsBundle) :
    ∃ (i : ι) (N : QC (s.obj i)), N.IsBundle ∧ Nonempty ((pull (π i)).obj N ≅ M) := by
  suffices H : ∃ i, DescOn M (π i) Set.univ by
    obtain ⟨i, N, hN, ⟨e⟩⟩ := H
    exact ⟨i, _, hN.pull (Cut.ofUniv _), ⟨Cut.ofUniv L ◃ᵢ e⟩⟩
  refine h.patch (fun i => DescOn M (π i)) ?_
    (fun a => desc_pull _ (h.comm a)) ?_ ?_
  · intro i
    obtain ⟨N, hN, he⟩ := BundleTools.empty M
    exact ⟨_, hN.pull (toPt _), he⟩
  · rintro i U V hu hv ⟨N, hN, ⟨e⟩⟩ ⟨P, hP, ⟨d⟩⟩
    have := (hu.inter hv (h.stage i)).cut (h.stage i)
    obtain ⟨j, w, hw⟩ := (h.restrict this).lift_iso_anchor (h.restrictAnchor (U ∩ V))
      (hN.pull (leftInc U V)) (hP.pull (rightInc U V)) (patchIso e d)
    exact ⟨j, j.property, step (h.comm _) hu.op hv.op hN hP e d w hw⟩
  · intro x
    have := h.qcqs
    obtain ⟨W, ho, hx, N, hN, ⟨e⟩⟩ := BundleTools.trivialize hM x
    obtain ⟨i, _, U, hu, ha, htu, sub⟩ := h.basis Classical.ofNonempty ho x hx
    exact ⟨i, U, .of_affine hu ha, htu, i, le_rfl,
      desc_pull _ (h.comm _) ⟨_, hN.pull (toPt _), ⟨Cut.inc sub ◃ᵢ e⟩⟩⟩

public lemma lift_bundle_rank {M : QC L} {n : ℕ} (hM : M.HasRank n) :
    ∃ (i : ι) (N : QC (s.obj i)), N.HasRank n ∧ Nonempty ((pull (π i)).obj N ≅ M) := by
  obtain ⟨i, N, hN, ⟨e⟩⟩ := h.lift_bundle hM.isBundle
  obtain ⟨j, a, hj⟩ := h.lift_hasRank hN (BundleTools.rank_iso e hM)
  exact ⟨j, _, hj, ⟨pullEq (h.comm a) N ≪≫ e⟩⟩

/-- Assembly of the affine limit theorem. -/
public theorem properties : h.Properties where
  affine := h.affine
  qcqs := h.qcqs
  qcSep := h.qcSep
  detectOpen := h.detectOpen
  openBasis := h.openBasis
  approx := h.approx
  approx_lfp := h.approx_lfp
  tail := h.tail
  baseChange := h.baseChange
  lift_sec := h.lift_sec
  eq_sec := h.eq_sec
  lift_hom := h.lift_hom
  eq_hom := h.eq_hom
  lift_surjective := h.lift_surjective
  lift_hasRank := h.lift_hasRank
  lift_isIso := h.lift_isIso
  lift_iso := h.lift_iso
  lift_bundle := h.lift_bundle
  lift_bundle_rank := h.lift_bundle_rank

end IsAffineLimit

end OAI.NumberTheory.Langlands.AG.InvSystem
