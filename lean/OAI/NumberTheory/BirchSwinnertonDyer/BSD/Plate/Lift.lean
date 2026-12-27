module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.TransportFiber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bouquet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Disjoint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy

/-!
Invariant lifting over a bouquet. Dimension bound.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open Sing Function Set TopologicalSpace
public noncomputable section

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  {p : X → B} {s t : Set B} {b : B}
  {M : Type} [AddCommGroup M]

namespace Sing

abbrev bInc {u v : Set X} (h : u ⊆ v) (M : Type) [AddCommGroup M] :=
  bPull (continuous_inclusion h) M

lemma bInc_bInc {u v w : Set X} (h : u ⊆ v) (k : v ⊆ w) (x : Betti w M) :
    bInc h M (bInc k M x) = bInc (h.trans k) M x :=
  bPull_bPull ..

lemma bInc_bRes {u v : Set X} (h : u ⊆ v) (x : Betti X M) :
    bInc h M (bRes v M x) = bRes u M x :=
  bPull_bPull ..


lemma bInc_bijective_disjoint {ι : Type} [Finite ι] {u : ι → Set X} {v : Set X}
    (hu : ∀ i, IsOpen (u i)) (hd : Pairwise (Disjoint on u))
    (hc : ⋃ i, u i = v) (k : ∀ i, u i ⊆ v) (M : Type) [AddCommGroup M] :
    Bijective (fun x i ↦ bInc (k i) M x) := by
  have h : PathPartition (fun i ↦ inclusion (k i)) := by
    apply PathPartition.of_open
    · intro i
      exact ⟨.inclusion _, by
        rw [range_inclusion]; exact (hu i).preimage continuous_subtype_val⟩
    · intro i j e
      rw [range_inclusion,range_inclusion]
      exact (hd e).preimage _
    · simp_rw [range_inclusion]
      ext x
      simpa using mem_iUnion.mp (show x.val ∈ ⋃ i, u i from hc.symm ▸ x.property)
  exact h.b_bijective_finite

end Sing

omit [TopologicalSpace X] [TopologicalSpace B] in
lemma preimage_single_subset (p : X → B) (h : b ∈ s) :
    p ⁻¹' {b} ⊆ p ⁻¹' s :=
  preimage_mono (singleton_subset_iff.mpr h)

namespace IsBundle

variable (hp : IsBundle p)

lemma flat_bInc (x : Betti (p ⁻¹' s) M) :
    ((hp.hSys M).comap (continuous_subtype_val (p := (· ∈ s)))).Flat
      (fun b ↦ bInc (preimage_single_subset p b.property) M x) := by
  let f (u : TopPB.Obj p (Subtype.val : s → B)) : p ⁻¹' s :=
    ⟨u.1.1, show p _ ∈ s from u.2.symm ▸ u.1.2.property⟩
  have hf : Continuous f := by unfold f; fun_prop
  have h := hp.flat_into continuous_subtype_val (bPull hf M x)
  simp_rw [bPull_bPull] at h
  exact h

variable [MetrizableSpace B]
include hp

lemma bijective_bInc_single [ContractibleSpace s] (hb : b ∈ s) (M : Type) [AddCommGroup M] :
    Bijective (bInc (preimage_single_subset p hb) M) := by
  have h := TopPB.restrictPreimage hp.continuous s
  let e := h.fiber ⟨_,hb⟩
  apply ((bPull_homeo e M).of_comp_iff' _).mp
  have w := (hp.pull h).fiber_bijective ⟨_,hb⟩ M
  convert w using 1
  ext x
  exact bPull_bPull ..


lemma bijective_bInc [ContractibleSpace s] [ContractibleSpace t]
    (k : t ⊆ s) (M : Type) [AddCommGroup M] :
    Bijective (bInc (preimage_mono (f := p) k) M) := by
  obtain ⟨b,hb⟩ : t := Classical.ofNonempty
  apply ((hp.bijective_bInc_single hb M).of_comp_iff' _).mp
  convert hp.bijective_bInc_single (k hb) M using 1
  funext x
  exact bInc_bInc ..

lemma beaded_ext (hs : IsBeaded s) (x y : Betti (p ⁻¹' s) M)
    (h : ∀ (b : B) (hb : b ∈ s), bInc (preimage_single_subset p hb) M x =
      bInc (preimage_single_subset p hb) M y) :
    x = y := by
  obtain ⟨ι,_,u,hu,hd,rfl⟩ := hs
  apply (bInc_bijective_disjoint (fun i ↦ (hu i).1.preimage hp.continuous)
    (fun _ _ ne ↦ (hd ne).preimage _) (preimage_iUnion ..).symm
    (fun i ↦ preimage_mono (subset_iUnion u i)) M).injective
  funext i
  have := (hu i).2
  obtain ⟨b,hb⟩ : u i := Classical.ofNonempty
  apply (hp.bijective_bInc_single hb M).injective
  rw [bInc_bInc,bInc_bInc]
  exact h b (mem_iUnion_of_mem i hb)


lemma beaded_lift (hs : IsBeaded s) {v} (hv : (hp.hSys M).Flat v) :
    ∃ x, ∀ (b : B) (hb : b ∈ s), bInc (preimage_single_subset p hb) M x = v b := by
  obtain ⟨ι,_,u,hu,hd,rfl⟩ := hs
  have claim (i : ι) : ∃ x,
      ∀ (b : B) (hb : b ∈ u i), bInc (preimage_single_subset p hb) M x = v b := by
    have := (hu i).2
    obtain ⟨b,hb⟩ : u i := Classical.ofNonempty
    obtain ⟨x,hx⟩ := (hp.bijective_bInc_single hb M).surjective (v b)
    have e := (hp.flat_bInc (s := u i) x).ext (x := ⟨b,hb⟩)
      (hv.comap (continuous_subtype_val (p := (· ∈ u i)))) (by exact hx)
    exact ⟨x, fun a ha ↦ congrFun e ⟨a,ha⟩⟩
  choose y hy using claim
  obtain ⟨x,hx⟩ := (bInc_bijective_disjoint (fun i ↦ (hu i).1.preimage hp.continuous)
    (fun _ _ ne ↦ (hd ne).preimage _) (preimage_iUnion ..).symm
    (fun i ↦ preimage_mono (subset_iUnion u i)) M).surjective y
  refine ⟨x, fun b hb ↦ ?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hb
  rw [← hy i b hi, ← hx]
  exact (bInc_bInc ..).symm


lemma exists_bRes (h : IsBouquet B) {v} (hv : (hp.hSys M).Flat v) :
    ∃ a, ∀ b, bRes (p ⁻¹' {b}) M a = v b := by
  obtain ⟨s,t,hs,ht,hi,h⟩ := h
  obtain ⟨x,hx⟩ := hp.beaded_lift hs hv
  obtain ⟨y,hy⟩ := hp.beaded_lift ht hv
  have m := (MV.opens (hs.isOpen.preimage hp.continuous)
    (ht.isOpen.preimage hp.continuous) (by rw [← preimage_union,h,preimage_univ])).co M
  have e : bInc (inter_subset_left (t := p ⁻¹' t)) M x =
      bInc inter_subset_right M y := by
    apply hp.beaded_ext hi
    intro b hb
    erw [bInc_bInc,bInc_bInc]
    exact (hx b hb.1).trans (hy b hb.2).symm
  obtain ⟨a,rfl,rfl⟩ := m.glue e
  refine ⟨a, fun b ↦ ?_⟩
  rcases (show b ∈ s ∪ t by rw [h]; trivial) with bs | bt
  · exact (bInc_bRes ..).symm.trans (hx b bs)
  · exact (bInc_bRes ..).symm.trans (hy b bt)

lemma exists_bRes_fixed (h : IsBouquet B) {x : Betti (p ⁻¹' {b}) M}
    (hx : (hp.hSys M).Fixed x) :
    ∃ a, bRes (p ⁻¹' {b}) M a = x := by
  obtain ⟨v,hv,rfl⟩ := hx.exists_flat_of_flat ((hp.hSys_isLinear M ℤ).flat_zero)
  obtain ⟨a,ha⟩ := hp.exists_bRes h hv
  exact ⟨a,ha b⟩


lemma beaded_le (hs : IsBeaded s) {n} (h : ∀ b ∈ s, (Betti (p ⁻¹' {b}) M).LE n) :
    (Betti (p ⁻¹' s) M).LE n := by
  intro j hj x hx
  apply hp.beaded_ext hs
  intro b hb
  rw [map_zero]
  exact h b hb hj ((bInc _ M).deg₀ hx)

lemma bouquet_le (hb : IsBouquet B) {n} (h : ∀ b, (Betti (p ⁻¹' {b}) M).LE n) :
    (Betti X M).LE (n+1) := by
  obtain ⟨s,t,hs,ht,hi,h'⟩ := hb
  have m := (MV.opens (hs.isOpen.preimage hp.continuous)
    (ht.isOpen.preimage hp.continuous) (by rw [← preimage_union,h',preimage_univ])).co M
  apply DG.LE.of_exact m.les.left
  · rw [add_sub_cancel_right]
    exact hp.beaded_le hi fun b _ ↦ h b
  · exact ((hp.beaded_le hs fun b _ ↦ h b).prod
      (hp.beaded_le ht fun b _ ↦ h b)).mono (by omega)

end IsBundle


lemma IsBouquet.betti_le [MetrizableSpace B] (h : IsBouquet B)
    (M : Type) [AddCommGroup M] : (Betti B M).LE 1 := by
  apply IsProduct.id.isBundle.bouquet_le (n := 0) h
  intro b
  change (Betti ({b} : Set B) M).LE 0
  exact (Betti_single_contractible _ _).le

lemma PlaneLike.betti_le (h : PlaneLike B) (M : Type) [AddCommGroup M] :
    (Betti B M).LE 1 :=
  have := h.metrizableSpace
  h.isBouquet.betti_le M

lemma PlaneLike.cover_betti_le (h : PlaneLike B) (hp : IsFiniteCover p)
    (M : Type) [AddCommGroup M] : (Betti X M).LE 1 :=
  have := h.metrizableSpace
  have := h.secondCountableTopology
  have := hp.metrizableSpace
  (h.isBouquet.of_cover hp).betti_le M

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
