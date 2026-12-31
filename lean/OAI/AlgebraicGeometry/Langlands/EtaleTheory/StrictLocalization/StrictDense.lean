module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocalization
import OAI.NumberTheory.Langlands.AG.QcqsMap
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Spectral

/-! # Strict localization meets a dense qc open -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocalization

open NumberTheory.Langlands

open _root_.CategoryTheory AG Space

open scoped InvSystem

variable [AffineLimitLaw]

private lemma detect_meet {ι : Type} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {s : InvSystem ℤ ι} {X : Spc} {π : ∀ i, X ⟶ s.obj i}
    (h : s.IsAffineLimit π) {i : ι} (V : Set (s.obj i).Pt)
    (ho : IsOpen V) (hc : IsCompact V)
    (hmeet : ∀ (j : ι) (a : i ≤ j), ∃ y, ptMap (s.map a) y ∈ V) :
    ∃ x, ptMap (π i) x ∈ V := by
  have := h.stage i
  let f := ((s.obj i).onSet V).ι
  have hr : Set.range (ptMap f) = V := range_ptMap_onSet V
  have hl := h.law.baseChange f (qcqs_onSet ho hc)
  by_contra! hx
  obtain ⟨j, _, hj⟩ := hl.law.detectOpen ⟨i, le_rfl⟩ ∅ isOpen_empty (fun z => by
    exfalso
    apply hx (ptMap (pb.fst ..) z)
    rw [← ptMap_comp, pb.condition, ptMap_comp]
    exact hr.le ⟨_, rfl⟩)
  obtain ⟨y, hy⟩ := hmeet j.val j.property
  rw [← hr] at hy
  obtain ⟨z, hz⟩ := hy
  obtain ⟨t, _⟩ := (pb.isPullback ..).exists_pt y z hz.symm
  exact hj t

public lemma meet_dense {K : Type} [Field K] {X : Spc} [QcqsScheme X]
    {p : spec K ⟶ X} (L : StrictLocalization p)
    {V : Set X.Pt} (ho : IsOpen V) (hc : IsCompact V) (hd : Dense V) :
    ∃ x, ptMap L.u x ∈ V := by
  obtain ⟨i⟩ := L.nonempty
  have := L.lim.stage i
  rw [← L.cone i]
  simp only [ptMap_comp]
  refine detect_meet L.lim (ptMap (L.b i) ⁻¹' V) (ho.preimage (continuous_ptMap _))
    ((qcqsMap (L.b i)).qc.pt_preimage _ ho hc) (fun j a => ?_)
  have hs := (L.et j).smooth
  have hj := (hs.flat.isOpenMap hs.locallyFinitePresentation).isOpen_range
  let x := (ptSpec (.of ℤ K)).symm ⊥
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ :=
    hd.inter_open_nonempty _ hj ⟨_, ptMap (sp L.q ≫ L.π j) x, rfl⟩
  exact ⟨y, by rwa [Set.mem_preimage, ← ptMap_comp, L.comm]⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocalization
