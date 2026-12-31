module

public import OAI.NumberTheory.Langlands.AG.ChartBuild.Atlas
public import OAI.NumberTheory.Langlands.AG.Partition

/-! # Refining and combining finite covers -/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.ChartBuild

open Langlands

open Space

variable {k : Type} [Field k] {X Y : Space k} [AmpleAPI]

lemma affine_qp (hx : IsAffine X) (hf : LocallyFiniteType (toPt X)) :
    QP X :=
  QuasiProjMap.qp ⟨⟨hf, (hx.affine .pt _).quasiCompact⟩, _,
    (hx.ample (.one _)).relAmple QcSepScheme.separated⟩

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]

lemma refineP (hx : PerfectQP X) (x : X.Pt) :
    ∃ (A : CommAlgCat.{0} k) (i : (Spec A).perfection p ⟶ X),
      QP (Spec A) ∧ OpenImm i ∧ x ∈ Set.range (ptMap i) := by
  obtain ⟨U, hu, ⟨e⟩⟩ := hx.exists_model p
  obtain ⟨c, hc⟩ := Chart.cover (ptMap (perfection.proj p U) (ptMap e.hom x))
  refine ⟨c.A, c.ι.perfection p ≫ e.inv, qp_immersion c.openImm.immersion,
    (c.openImm.perfection p).comp (.of_isIso _), ?_⟩
  have h : ptMap e.hom x ∈ Set.range (ptMap (c.ι.perfection p)) := by
    rw [(c.openImm.cartesian p).range_ptMap, c.range_ptMap]
    exact hc
  obtain ⟨t, ht⟩ := h
  exact ⟨t, by simp [ht]⟩

lemma of_finite [hs : FpqcSheaf X] (hd : Immersion (diagonal (toPt X)))
    {I : Type} [Finite I] {B : I → CommAlgCat.{0} k}
    (hB : ∀ i, QP (Spec (B i))) (f : ∀ i, (Spec (B i)).perfection p ⟶ X)
    (hf : ∀ i, Etale (f i)) (hc : ∀ x, ∃ i, x ∈ Set.range (ptMap (f i))) :
    Charted X := by
  let V := Spec (OpenPartition.piAlg B)
  let a (i : I) : Spec (B i) ⟶ V := Spec.map (OpenPartition.eval B i)
  have ha : OpenPartition a := OpenPartition.specPi B
  have hv : QP V := by
    refine affine_qp (.spec _) (Locally.of_local (representable _) (fun x => ?_))
    obtain ⟨i, hi⟩ := ha.cover x
    exact ⟨_, _, ha.openImm i, hi, (QP.finiteType (Spec (B i))).locallyFiniteType⟩
  have hb := ha.base (fun i => ((ha.openImm i).cartesian p).flip)
  obtain ⟨g, hg⟩ := hb.exists_desc f
  refine ⟨hs, hd, _, g, ⟨hv.perfection p, ?_⟩, ?_⟩
  · have hr : Representable g :=
      Diag.cancel Representable (representable (g ≫ toPt X)) hd.representable
    refine Locally.of_local hr fun x => ?_
    obtain ⟨i, hi⟩ := hb.cover x
    exact ⟨_, _, hb.openImm i, hi, by rw [hg i]; exact hf i⟩
  · intro x
    obtain ⟨i, t, rfl⟩ := hc x
    rw [← hg i]
    exact ⟨_, (ptMap_comp ..).symm⟩

include p in
lemma of_charts (hs : FpqcSheaf X) (hd : Immersion (diagonal (toPt X)))
    (hc : CompactSpace X.Pt)
    (h : ∀ x : X.Pt, ∃ (U : Space k) (f : U ⟶ X), PQPChart f ∧ x ∈ Set.range (ptMap f)) :
    Charted X := by
  have h' (x : X.Pt) : ∃ (A : CommAlgCat.{0} k) (i : (Spec A).perfection p ⟶ X),
      QP (Spec A) ∧ Etale i ∧ x ∈ Set.range (ptMap i) := by
    obtain ⟨_, f, hf, t, rfl⟩ := h x
    obtain ⟨A, i, hA, hi, s, rfl⟩ := refineP p hf.domain t
    exact ⟨A, _, hA, hi.etale.comp hf.etale, s, ptMap_comp ..⟩
  choose A i hA hi cover using h'
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _
    (fun x => ((hi x).smooth.flat.isOpenMap (hi x).smooth.locallyFinitePresentation).isOpen_range)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, cover x⟩)
  let e := (Fintype.equivFin t).symm
  refine of_finite p hd (fun j => hA (e j)) (fun j => i (e j)) (fun j => hi (e j)) ?_
  intro x
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact ⟨e.symm ⟨y, hy⟩, by rw [e.apply_symm_apply]; exact hxy⟩

end OAI.NumberTheory.Langlands.AG.ChartBuild
