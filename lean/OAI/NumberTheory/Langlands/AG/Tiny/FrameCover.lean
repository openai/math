module

public import OAI.NumberTheory.Langlands.AG.Tiny.IdealLift
import OAI.NumberTheory.Langlands.AG.Partition
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.QC.Spans
import OAI.NumberTheory.Langlands.AG.QC.AmpleLocus
import OAI.NumberTheory.Langlands.AG.Trivial
import OAI.NumberTheory.Langlands.AG.FpqcDesc

/-! # Single affine cover with frames -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space QC

open Filter

variable {k : Type} [Field k] {X Y Z W : Space k}
  {I J : QIdeal X} {z : Z ⟶ X} {ι : Type}

namespace Tiny


set_option backward.isDefEq.respectTransparency.types false in
private lemma glue {κ : Type} {Y : κ → Space k} {a : ∀ j, Y j ⟶ X}
    (h : OpenPartition a) (L : Line X) (s : ∀ j, ((L.pull (a j)).sheaf).Sec)
    (hs : ∀ j p, p ∈ (s j).nonvanishing) :
    Nonempty (unit X ≅ L.sheaf) := by
  obtain ⟨t, ht⟩ := h.joint.fpqc.exists_sec (M := L.sheaf) s (by
    intro i j A x y e
    rcases subsingleton_or_nontrivial A with h'|h'
    · exact (Module.subsingleton A (L.sheaf.obj _)).allEq _ _
    obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum A))
    obtain rfl : i = j := h.uniq (x := point x p) (y := point y p)
      (by rw [ptMap_point, ptMap_point, e])
    have := (h.openImm i).mono
    obtain rfl := app_injective _ e
    simp)
  have : IsIso t.hom := by
    refine t.isIso_hom_of_univ (Set.eq_univ_of_forall fun x => ?_)
    obtain ⟨j, y, rfl⟩ := h.cover x
    change y ∈ ptMap (a j) ⁻¹' t.nonvanishing
    rw [← t.nonvanishing_pull L.isLine.isBundle, ht]
    exact hs j y
  exact ⟨asIso t.hom⟩

variable {A : CommAlgCat.{0} k}

private lemma piece [Finite ι] {f : X ⟶ Spec A} (h : ClosedImm f) (L : ι → Line X)
    (x : (Spec A).Pt) :
    ∃ B, ∃ g : Spec B ⟶ Spec A, OpenImm g ∧ x ∈ Set.range (ptMap g) ∧
      ∀ i, ∃ s : (L i).sheaf.Sec, ptMap f ⁻¹' Set.range (ptMap g) ⊆ s.nonvanishing := by
  have through (i) : ∃ s : (L i).sheaf.Sec, x ∉ ptMap f '' s.nonvanishingᶜ := by
    by_cases e : x ∈ Set.range (ptMap f)
    · obtain ⟨y, rfl⟩ := e
      obtain ⟨s, hs⟩ := (L i).generated_iff.mp
        (generated_affine (h.affine.isAffine (.spec A)) _) y
      exact ⟨s, by rintro ⟨z, hz, r⟩; exact hz (h.pt.injective r ▸ hs)⟩
    · exact ⟨0, fun w => e (Set.image_subset_range _ _ w)⟩
  choose s hs using through
  have o : IsOpen (⋂ i, (ptMap f '' (s i).nonvanishingᶜ)ᶜ) :=
    isOpen_iInter_of_finite fun i => (h.pt.isClosedMap _
      ((s i).isOpen_nonvanishing (L i).isLine.isBundle).isClosed_compl).isOpen_compl
  obtain ⟨B, t, g, e, r⟩ := IsScheme.exists_chart_subset o (Set.mem_iInter.mpr hs)
  refine ⟨B, ofPoint t, g, ?_, fun i => ⟨s i, ?_⟩⟩
  · rwa [range_ptMap_ofPoint]
  · rw [range_ptMap_ofPoint]
    intro y hy
    exact of_not_not fun n => Set.mem_iInter.mp (r hy) i ⟨_, n, rfl⟩

private lemma template [Finite ι] {f : X ⟶ Spec A} (h : ClosedImm f) (L : ι → Line X) :
    ∃ B, ∃ g : Spec B ⟶ Spec A, Etale g ∧ FpqcSurj g ∧
      ∀ {W : Space k} (a : W ⟶ X) (b : W ⟶ Spec B), a ≫ f = b ≫ g →
        ∀ i, Nonempty (unit W ≅ ((L i).pull a).sheaf) := by
  classical
  choose B u o t r using piece h L
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x => Set.range (ptMap (u x))) (fun x => (o x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨_, t x⟩)
  let e := (Fintype.equivFin s).symm
  let c := fun j => (e j).val
  let D := fun j => B (c j)
  let w := fun j => Spec.map (OpenPartition.eval D j)
  have p := OpenPartition.specPi D
  obtain ⟨g, hg⟩ := p.exists_desc (fun j => u (c j))
  have et : Etale g := by
    refine Locally.of_local (representable g) ?_
    intro x
    obtain ⟨j, hj⟩ := p.cover x
    exact ⟨_, _, p.openImm j, hj, by rw [hg]; exact (o _).etale⟩
  refine ⟨_, g, et, fpqc et ?_, ?_⟩
  · intro x
    obtain ⟨z, hz, hx⟩ := Set.mem_iUnion₂.mp (hs (a := x) trivial)
    obtain ⟨j, hj⟩ := e.surjective ⟨z, hz⟩
    rw [← show c j = z from congrArg Subtype.val hj, ← hg] at hx
    obtain ⟨_, rfl⟩ := hx
    exact ⟨_, (ptMap_comp ..).symm⟩
  · intro W a b sq i
    choose v hv using fun j => r (c j) i
    refine glue (p.base (fun j => pb.isPullback (w j) b)) _
      (fun j => (v j).pull (pb.snd (w j) b ≫ a)) ?_
    intro j y
    change y ∈ ((v j).pull (pb.snd (w j) b ≫ a)).nonvanishing
    rw [(v j).nonvanishing_pull (L i).isLine.isBundle]
    refine hv j ⟨ptMap (pb.fst (w j) b) y, ?_⟩
    rw [← ptMap_comp, ← ptMap_comp, Category.assoc, sq, ← Category.assoc,
      ← pb.condition, Category.assoc, ← hg]

structure Panel (z : Z ⟶ X) (L : ι → Line Z) (s : ∀ i, (L i).sheaf.Sec) where
  U : Space k
  a : U ⟶ X
  chart : PQPChart a
  cover : FpqcSurj a
  frame (i) : unit (pb z a) ≅ ((L i).pull (pb.fst z a)).sheaf
  t (i : ι) : (unit U).Sec
  eq (i) : ((t i).pull (pb.snd z a)).map (frame i).hom = (s i).pull (pb.fst z a)

lemma panel [ChartedAPI k] [ChartedExtra k] [Finite ι] (hx : Charted X)
    (hz : ClosedImm z) (L : ι → Line Z) (s : ∀ i, (L i).sheaf.Sec) :
    Nonempty (Panel z L s) := by
  obtain ⟨C, b, hb, hc⟩ := affine hx
  obtain ⟨B, g, hg, hd, r⟩ := template (hz.pb_snd b) (fun i => (L i).pull (pb.fst z b))
  let a := g ≫ b
  let u := pb.fst z a
  let v := pb.snd z a
  have sq : u ≫ z = (v ≫ g) ≫ b := by rw [Category.assoc]; exact pb.condition z a
  let F (i) : unit (pb z a) ≅ ((L i).pull u).sheaf :=
    (r (pb.lift _ _ sq) v rfl i).some
  choose t ht using fun i => extend (hz.pb_snd a) (((s i).pull u).map (F i).inv)
  exact ⟨⟨_, a, ⟨hb.domain.etale_affine hg (.spec B), hg.comp hb.etale⟩,
    hd.comp hc, F, t, fun i => by erw [ht, ← Sec.map_comp, Iso.inv_hom_id]; rfl⟩⟩

end Tiny
end OAI.NumberTheory.Langlands.AG
