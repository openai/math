module

public import OAI.NumberTheory.Langlands.AG.EStamp.Part
public import OAI.NumberTheory.Langlands.AG.GD.Cart
import OAI.NumberTheory.Langlands.AG.EStamp.StampPins
import OAI.NumberTheory.Langlands.AG.StampDesc
import OAI.NumberTheory.Langlands.AG.EQCDescent
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf

/-!
# Splitting stamps

A part of a stamp is determined (up to `Same`) by its support, and we
can take the part on any relatively clopen stable subset of the support.
We use fpqc descent on the open cover constructed in `StampPins`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.EStamp

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}

namespace Pins

private lemma glue {p : Pins G} {s : Bool → EStamp G} (h : ∀ i, p.Safe (s i)) :
    ∃ r : EStamp G, ∀ i,
      (r.pull (G.onSetMap (p.u i))).Same ((s i).pull (G.onSetMap (p.u i))) := by
  obtain ⟨r,g⟩ := (meld h).exists_desc p.m (G.ff_restrict _) p.surj
  refine ⟨r,fun i => ?_⟩
  rw [← meld_jot h]
  exact g.pull (p.jot i)


private lemma same {p : Pins G} {r s : EStamp G} (hs : p.Safe s)
    (h : ∀ i, (r.pull (G.onSetMap (p.u i))).Same (s.pull (G.onSetMap (p.u i)))) :
    r.Same s := by
  let F := EQC.pull p.m
  have : F.IsEquivalence := (G.ff_restrict _).pull_isEquivalence p.surj
  obtain ⟨e,g⟩ := same_pinned hs h
  change F.obj r.L.sheaf ≅ F.obj s.L.sheaf at e
  refine ⟨F.preimageIso e, F.map_injective ?_⟩
  rw [F.map_comp]
  change F.map (F.preimage e.hom) ≫ F.map s.e = _
  rw [F.map_preimage]
  exact g

end Pins

/-- The trivial stamp. -/
def blankSlate (G : GD X) : EStamp G :=
  ⟨.one _,𝟙 _⟩

lemma same_blank_mul (s : EStamp G) : ((blankSlate G).mul s).Same s :=
  ⟨EQC.tensorLid _, EQC.hom_ext (QC.tensorLid_natural s.e.hom).symm⟩

lemma blankSlate_supp : (blankSlate G).supp = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro t
  induction t using Pt.inductionOn with
  | point A x p =>
    apply not_not.mpr
    have h : (blankSlate G).ideal.val x = ⊤ := top_unique (fun y _ => ⟨y,rfl⟩)
    exact ((blankSlate G).ideal.val_eq_top x).mp h p


lemma same_blankSlate {s : EStamp G} (h : s.supp = ∅) : s.Same (blankSlate G) := by
  have : IsIso s.e.hom := QC.isIso_of_app_bijective _ fun _ x =>
    s.bijective_off _ (fun _ => by simp [h])
  let i := asIso s.e.hom
  exact ⟨EQC.mkIso i s.e.app_act, rfl⟩

lemma same_drop {r s : EStamp G} (h : s.supp = ∅) : (r.mul s).Same r :=
  (same_mul_comm ..).trans
    (((same_blankSlate h).times (.refl r)).trans (same_blank_mul r))

lemma stable_region (s : EStamp G) : G.Stable s.supp := by
  intro a
  induction a using Pt.inductionOn with
  | point A y p =>
    rw [ptMap_point,ptMap_point]
    apply not_congr
    rw [s.ideal.mem_good, s.ideal.mem_good, s.invariant.val]


namespace Pins

private lemma pick {p : Pins G} {s : EStamp G} (hs : p.Safe s) (i : Bool) :
    ∃ r : EStamp G, (r.pull (G.onSetMap (p.u i))).Same (s.pull (G.onSetMap (p.u i))) ∧
      r.supp = s.supp ∩ p.u i := by
  let w j := if i = j then s else blankSlate G
  obtain ⟨r,h⟩ := glue (p := p) (s := w) (fun j => by
    dsimp [w]
    split
    · exact hs
    · simp [Safe, blankSlate_supp])
  refine ⟨r,by simpa [w] using h i,?_⟩
  ext x
  obtain ⟨j,hj⟩ := p.covers x
  have hx : x ∈ r.supp ↔ x ∈ (w j).supp := by
    rw [← range_ptMap_onSet (p.u j)] at hj
    obtain ⟨y,rfl⟩ := hj
    have e := (h j).supp
    rw [pull_supp,pull_supp] at e
    exact Set.ext_iff.mp e y
  rw [hx, Set.mem_inter_iff]
  by_cases hi : i = j
  · subst j; simp [w, hj]
  · simp only [w, hi, ↓reduceIte, blankSlate_supp, Set.notMem_empty, false_iff]
    rintro ⟨h1,h2⟩
    refine Set.disjoint_right.mp hs h1 ?_
    cases i <;> cases j <;> first | contradiction | exact ⟨hj,h2⟩ | exact ⟨h2,hj⟩


end Pins

private lemma off {s : EStamp G} {u : Set X.Pt} (h : s.supp = u) :
    (s.pull (G.onSetMap uᶜ)).supp = ∅ := by
  rw [pull_supp,h]
  refine Set.eq_empty_iff_forall_notMem.mpr fun x => ?_
  have hx : ptMap (X.onSet uᶜ).ι x ∈ uᶜ :=
    Set.ext_iff.mp (range_ptMap_onSet _) _ |>.mp ⟨x,rfl⟩
  exact hx

private def patches {u v : Set X.Pt} (cu : IsClosed u) (cv : IsClosed v)
    (su : G.Stable u) (sv : G.Stable v) (d : Disjoint u v) : Pins G where
  u
    | false => vᶜ
    | true => uᶜ
  open' := by rintro (_|_); exact cv.isOpen_compl; exact cu.isOpen_compl
  stable := by rintro (_|_); exact sv.compl; exact su.compl
  covers x := by
    by_cases h : x ∈ u
    · exact ⟨false, Set.disjoint_left.mp d h⟩
    · exact ⟨true, h⟩

lemma exists_part (s : EStamp G) {u : Set X.Pt} (sub : u ⊆ s.supp)
    (closed : IsClosed u) (compl : IsClosed (s.supp \ u)) (stable : G.Stable u) :
    ∃ f, s.Part f ∧ f.supp = u := by
  let v := s.supp \ u
  have d : Disjoint u v := Set.disjoint_left.mpr fun _ h g => g.2 h
  let p := patches closed compl stable (s.stable_region.diff stable) d

  have hs : p.Safe s := Set.disjoint_left.mpr fun _ h g => h.1 ⟨g,h.2⟩
  obtain ⟨f,a,hf⟩ := Pins.pick hs false
  obtain ⟨g,b,hg⟩ := Pins.pick hs true
  have fs : f.supp = u := hf.trans (show s.supp ∩ vᶜ = u by
    exact Set.Subset.antisymm (fun _ h => by_contra fun hn => h.2 ⟨h.1,hn⟩)
      (fun _ h => ⟨sub h,Set.disjoint_left.mp d h⟩))
  have gs : g.supp = v := hg
  refine ⟨f,⟨g,Pins.same hs ?_, by rw [fs,gs]; exact d⟩,fs⟩
  rintro (_|_)
  · rw [pull_mul]
    exact (same_drop (off gs)).trans a
  · rw [pull_mul]
    exact (same_mul_comm ..).trans ((same_drop (off fs)).trans b)


namespace Part

variable {s r a b : EStamp G}

lemma closed_complement (h : s.Part a) : IsClosed (s.supp \ a.supp) := by
  obtain ⟨c,_,_,e⟩ := h.complement
  exact e ▸ c.closed_supp

lemma same_full (h : s.Part a) (e : a.supp = s.supp) : a.Same s := by
  obtain ⟨c,_,m,u⟩ := h.complement
  rw [e,Set.sdiff_self] at u
  exact (same_drop u).symm.trans m

lemma unique (h : s.Part a) (g : s.Part b) (e : a.supp = b.supp) : a.Same b := by
  let u := a.supp
  let v := s.supp \ u
  let p := patches a.closed_supp h.closed_complement a.stable_region
    (s.stable_region.diff a.stable_region)
    (Set.disjoint_left.mpr fun _ h g => g.2 h)
  have hs : p.Safe b := by
    rw [Pins.Safe,← e]; exact Set.disjoint_left.mpr fun _ h => h.2
  apply Pins.same hs
  rintro (_|_)
  · obtain ⟨c,_,m,k⟩ := h.complement
    obtain ⟨d,_,n,l⟩ := g.complement
    rw [← e] at l
    let q := G.onSetMap vᶜ
    have mn := (m.pull q).trans (n.pull q).symm
    rw [pull_mul,pull_mul] at mn
    exact ((same_drop (off k)).symm.trans mn).trans (same_drop (off l))
  · exact (same_blankSlate (off rfl)).trans (same_blankSlate (off e.symm)).symm


lemma slice (h : s.Part a) (g : s.Part b) (sub : a.supp ⊆ b.supp) : b.Part a := by
  have hc : IsClosed (b.supp \ a.supp) := by
    rw [show b.supp \ a.supp = b.supp ∩ (s.supp \ a.supp) by
      exact Set.Subset.antisymm (fun _ i => ⟨i.1, g.subset i.1, i.2⟩)
        (fun _ i => ⟨i.1,i.2.2⟩)]
    exact b.closed_supp.inter h.closed_complement
  obtain ⟨f,i,e⟩ := b.exists_part sub a.closed_supp hc a.stable_region
  exact i.congr (.refl _) ((g.trans i).unique h e)

lemma join (h : s.Part a) (g : s.Part b) (d : Disjoint a.supp b.supp) :
    s.Part (a.mul b) := by
  obtain ⟨c,i,m,u⟩ := h.complement
  obtain ⟨z,j,r⟩ := g.slice i (by rw [u]; exact Set.subset_sdiff.mpr ⟨g.subset,d.symm⟩)
  refine ⟨z, (same_mul_assoc ..).trans (((Same.refl a).times j).trans m), ?_⟩
  rw [mul_supp]
  refine Disjoint.union_left ?_ r
  have : z.supp ⊆ c.supp := by rw [← j.supp,mul_supp]; exact Set.subset_union_right
  rw [u] at this
  exact (Set.subset_sdiff.mp this).2.symm

end Part
end OAI.NumberTheory.Langlands.AG.EStamp
