module

public import OAI.AlgebraicGeometry.ZilberPink.Transfer.Box
public import OAI.AlgebraicGeometry.ZilberPink.Transfer.Cut
public import OAI.AlgebraicGeometry.ZilberPink.Transfer.Weight

/-!
# Charging boxes to an irreducible subvariety
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink
open AG Set

open OAI.NumberTheory.Transcendence.Groups (FI)

namespace Family

namespace Layout

variable (F : Layout) {r : ℕ}

variable {Y : Set (F.Ambient r)} {Z : Set F.X} {V : Set (F.Ambient (r+1))}

/-- We can charge Z to V over Y, witnessing the charge by a box-component. -/
def Charge (Y : Set (F.Ambient r)) (V : Set (F.Ambient (r+1))) (Z : Set F.X) : Prop :=
  ZC Z ∧ ZI Z ∧ Comp (V ∩ F.prev ⁻¹' Y) (F.box Y Z)

/-- Specialize the charge to a general point of Y. -/
lemma specialize (h : F.Charge Y V Z) :
    ∃ o, ZO o ∧ (Y ∩ o).Nonempty ∧
      ∀ u ∈ Y ∩ o, F.Charge {u} V Z := by
  obtain ⟨zc,zi,c⟩ := h
  obtain ⟨a,oa,⟨v,hv,hva⟩,ha⟩ := c.exists_open
  refine ⟨(fun u => F.push u (F.top v)) ⁻¹' a,oa.preimage (by fun_prop),
    ⟨F.prev v,hv.1, by simpa using hva⟩,?_⟩
  rintro u ⟨hu,hua⟩
  have sub : ({u} : Set _) ⊆ Y := singleton_subset_iff.mpr hu
  have b : F.box {u} Z ⊆ F.box Y Z :=
    inter_subset_inter (preimage_mono sub) subset_rfl
  refine ⟨zc,zi,F.zi_box zi_singleton zi,
    subset_inter (b.trans (c.subset.trans inter_subset_left)) inter_subset_left,?_⟩
  intro w hw bw wv
  have dense := hw.subset_zcl_inter oa
    ⟨F.push u (F.top v),bw (F.push_mem rfl hv.2),hua⟩
  refine bw.antisymm (subset_inter (wv.trans inter_subset_right)
    (dense.trans (zcl_minimal ?_ (zc.preimage F.morph_top))))
  rintro x ⟨hx,hxa⟩
  exact (ha ⟨⟨(wv hx).1,sub (wv hx).2⟩,hxa⟩).2

variable [DegreeEstimates]

lemma bound_point (hi : ZI V) (hc : ZC V) (u : F.Ambient r) :
    WeightBound deg (F.Charge {u} V) (deg V) := by
  have cut : Cut (F.prev ⁻¹' {u}) 1 := (Cut.singleton u).pull F.prevV
  apply (WeightBound.finset (DegreeEstimates.section_le hi hc cut)).image (fun B => F.top '' B)
  rintro Z ⟨zc,-,c⟩
  have e := F.top_box (Z := Z) (singleton_nonempty u)
  refine ⟨_,mem_components.mpr c,e,?_⟩
  have k : deg (zcl (F.top '' F.box {u} Z)) ≤ deg (F.box {u} Z) :=
    DegreeEstimates.projection (F.atV 0) c.zi (c.zc (hc.inter cut.zc))
  rwa [e,zc.zcl_eq] at k

lemma bound_charge (hi : ZI V) (hc : ZC V) (hy : ZI Y) :
    WeightBound deg (F.Charge Y V) (deg V) := by
  intro s hs
  choose o ho hn h using fun Z : s => F.specialize (hs _ Z.property)
  have : ¬ Y ⊆ ⋃ i, (o i)ᶜ := by
    intro sub
    obtain ⟨i,hi⟩ := hy.subset_iUnion (fun i => (ho i).compl) sub
    obtain ⟨u,hu,hui⟩ := hn i
    exact hi hu hui
  obtain ⟨u,hu,k⟩ := not_subset.mp this
  have k' : ∀ i, u ∈ o i := by simpa using k
  exact F.bound_point hi hc u s (fun Z hZ => h ⟨Z,hZ⟩ u ⟨hu,k' _⟩)
