module

public import OAI.NumberTheory.Langlands.AG.InvSystem.ApproxPoint
public import OAI.NumberTheory.Langlands.AG.InvSystem.Topology
import Mathlib.Algebra.Category.Ring.FinitePresentation
import OAI.NumberTheory.Langlands.AG.InvSystem.ApproxOpen
import OAI.NumberTheory.Langlands.AG.Cut.CutGlue

/-! # Approximation over affine limits -/

/-! ## Anchoring approximation at an external base -/

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.InvSystem

open Langlands

open Space

variable {k : Type} [CommRing k] {ι : Type} [Preorder ι]

variable {L : Space k} {s : InvSystem k ι} {π : (i : ι) → L ⟶ s.obj i}
variable {B X Y : Space k}

@[expose] public section

/-- A compatible family of morphisms to an external space. -/
structure Anchor (s : InvSystem k ι) (π : (i : ι) → L ⟶ s.obj i) (B : Space k) where
  base : L ⟶ B
  atStage : (i : ι) → s.obj i ⟶ B
  comm {i j : ι} (a : i ≤ j) : s.map a ≫ atStage i = atStage j
  base_comm (i : ι) : π i ≫ atStage i = base

/-- Anchoring a tail at the first stage. -/
def IsLimit.tailAnchor (h : s.IsLimit π) (i : ι) :
    (s.tail i).Anchor (fun j => π j.val) (s.obj i) where
  base := π i
  atStage j := s.map j.property
  comm _ := s.map_trans ..
  base_comm _ := h.comm _

/-- Anchoring a restriction. -/
def IsLimit.restrictAnchor (h : s.IsLimit π) {i : ι} (U : Set (s.obj i).Pt) :
    (s.restrict U).Anchor (h.restrictProj U) (Cut U) where
  base := Cut.pre (π i) U
  atStage j := Cut.pre (s.map j.property) U
  comm a := restrict_pre U a
  base_comm j := h.restrictProj_pre U j

namespace Approx

variable [Nonempty ι] {f : X ⟶ Y}

lemma lift_anchor (h : s.Approx π f) (p : s.Anchor π B)
    (x : L ⟶ X) (y : B ⟶ Y) (e : x ≫ f = p.base ≫ y) :
    ∃ (i : ι) (g : s.obj i ⟶ X), π i ≫ g = x ∧ g ≫ f = p.atStage i ≫ y := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨j, a, g, hg, hf⟩ := h.lift x (p.atStage i ≫ y)
    (by rw [e, ← Category.assoc, p.base_comm])
  exact ⟨j, g, hg, by rw [hf, ← Category.assoc, p.comm]⟩

lemma uniq_anchor (h : s.Approx π f) (p : s.Anchor π B)
    (x x' : B ⟶ X) (e : x ≫ f = x' ≫ f) (ep : p.base ≫ x = p.base ≫ x') :
    ∃ i, p.atStage i ≫ x = p.atStage i ≫ x' := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨j, a, hj⟩ := h.uniq (p.atStage i ≫ x) (p.atStage i ≫ x')
    (by rw [Category.assoc, Category.assoc, e])
    (by simp only [← Category.assoc, p.base_comm, ep])
  exact ⟨j, by simpa only [← Category.assoc, p.comm] using hj⟩

end Approx

/-! ## Relative approximation on initial-stage points -/

open Limits

/-- Pointwise approximation at the initial stage. -/
structure InitialApprox (f : X ⟶ Y) {A : ι ⥤ CommAlgCat.{0} k} (c : Cocone A)
    (i : ι) (hi : ∀ j, i ≤ j) : Prop where
  lift (x : X c.pt) (y : Y (A.obj i)) (e : f.app x = Y.map (c.ι.app i) y) :
    ∃ (j : ι) (x' : X (A.obj j)), X.map (c.ι.app j) x' = x ∧
      f.app x' = Y.map (A.map (homOfLE (hi j))) y
  uniq (x x' : X (A.obj i)) (e : f.app x = f.app x')
      (h : X.map (c.ι.app i) x = X.map (c.ι.app i) x') :
    ∃ j, X.map (A.map (homOfLE (hi j))) x = X.map (A.map (homOfLE (hi j))) x'

lemma affineApprox_of_initial {f : X ⟶ Y}
    (h : ∀ {ι : Type} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
      {A : ι ⥤ CommAlgCat.{0} k} {c : Cocone A}, IsColimit c →
        ∀ i hi, InitialApprox f c i hi) : AffineApprox f := by
  intro ι _ _ _ s L π hπ ha
  constructor
  · intro i x y hx
    let u : Set.Ici i := ⟨i, le_rfl⟩
    obtain ⟨A, c, hc, e, d, he, hd⟩ := (hπ.tail i).exists_model (fun j => ha j)
    obtain ⟨j, z, hz, hz'⟩ := (h hc u (fun j => j.property)).lift (affineRead d x)
      (affineRead (e u) y)
      ((congrArg (affineRead d) hx).trans (affineRead_map (hd u) y))
    obtain ⟨g, rfl⟩ := (affineRead_bijective (e j)).2 z
    refine ⟨j, j.property, g, (affineRead_bijective d).1
      ((affineRead_map (hd j) g).trans hz), (affineRead_bijective (e j)).1 ?_⟩
    exact hz'.trans (affineRead_map (he (show u ≤ j from j.property)) y).symm
  · intro i x x' hx hx'
    let u : Set.Ici i := ⟨i, le_rfl⟩
    obtain ⟨A, c, hc, e, d, he, hd⟩ := (hπ.tail i).exists_model (fun j => ha j)
    obtain ⟨j, hj⟩ := (h hc u (fun j => j.property)).uniq (affineRead (e u) x)
      (affineRead (e u) x') (congrArg (affineRead (e u)) hx)
      ((affineRead_map (hd u) x).symm.trans ((congrArg (affineRead d) hx').trans
        (affineRead_map (hd u) x')))
    have a : u ≤ j := j.property
    refine ⟨j, j.property, (affineRead_bijective (e j)).1 ?_⟩
    exact (affineRead_map (he a) x).trans (hj.trans (affineRead_map (he a) x').symm)

end

/-!
## Approximation by patching

Given `X ⟶ Y` satisfying affine approximation locally on `X`, we prove
approximation on arbitrary affine limits of qcqs schemes. We first
prove uniqueness (also used over intersections), then existence.
-/

section
variable {f : X ⟶ Y}

/-- Locally on the source, affine approximation holds. -/
@[expose] public def LocApprox (f : X ⟶ Y) : Prop :=
  ∀ t : X.Pt, ∃ (W : Space k) (g : W ⟶ X), OpenImm g ∧
    t ∈ Set.range (ptMap g) ∧ AffineApprox (g ≫ f)

variable [Zariski X] [SchemeTools k] [Nonempty ι] [IsDirectedOrder ι]

private lemma unique (hf : LocApprox f) (h : s.IsAffineLimit π) (p : s.Anchor π B)
    (x x' : B ⟶ X) (e : x ≫ f = x' ≫ f) (ep : p.base ≫ x = p.base ≫ x') :
    ∃ i, p.atStage i ≫ x = p.atStage i ≫ x' := by
  refine (h.patch (fun i U =>
    Cut.ι U ≫ p.atStage i ≫ x = Cut.ι U ≫ p.atStage i ≫ x')
    (fun _ => Cut.empty_ext _ _) ?_ ?_ ?_).elim fun i hi =>
    ⟨i, congrArg (Cut.ofUniv _ ≫ ·) hi⟩
  · intro i j U a hh
    rw [← p.comm a]
    exact congrArg (Cut.pre (s.map a) U ≫ ·) hh
  · intro i U V hu hv hh hh'
    refine ⟨i, le_rfl, ?_⟩
    rw [s.map_refl, show ptMap (𝟙 (s.obj i)) = id by ext; simp, Set.preimage_id]
    exact Cut.union_ext hu.op hv.op hh hh'
  · intro t
    let i : ι := Classical.ofNonempty
    have := h.stage i
    let z := p.atStage i ≫ x
    let z' := p.atStage i ≫ x'
    have ez : π i ≫ z = π i ≫ z' := by simp only [z, z', ← Category.assoc, p.base_comm, ep]
    obtain ⟨W, g, hg, ht, ha⟩ := hf (ptMap z (ptMap (π i) t))
    let V := Set.range (ptMap g)
    have ht' : ptMap z' (ptMap (π i) t) ∈ V := by
      rw [← ptMap_comp, ← ez, ptMap_comp]
      exact ht
    obtain ⟨U, htu, sub, ho, hau⟩ := SchemeTools.affine_basis
      ((hg.isOpen.preimage (continuous_ptMap z)).inter
        (hg.isOpen.preimage (continuous_ptMap z'))) _ ⟨ht, ht'⟩
    refine ⟨i, U, .of_affine ho hau, htu, ?_⟩
    obtain ⟨w, ew⟩ := hg.exists_lift (Cut.ι U ≫ z) (by
      rintro _ ⟨u, rfl⟩
      rw [ptMap_comp]
      exact (sub (Cut.mem U u)).1)
    obtain ⟨w', ew'⟩ := hg.exists_lift (Cut.ι U ≫ z') (by
      rintro _ ⟨u, rfl⟩
      rw [ptMap_comp]
      exact (sub (Cut.mem U u)).2)
    have ef : w ≫ g ≫ f = w' ≫ g ≫ f := by
      rw [← Category.assoc, ew, ← Category.assoc w', ew']
      simp only [z, z', Category.assoc, e]
    have ewπ : Cut.pre (π i) U ≫ w = Cut.pre (π i) U ≫ w' := by
      have := hg.mono
      apply (cancel_mono g).mp
      simp only [Category.assoc, ew, ew']
      exact congrArg (Cut.ι _ ≫ ·) ez
    obtain ⟨j, hj⟩ := (ha (h.toIsLimit.restrict U)
      (h.affine_restrict hau)).uniq_anchor (h.restrictAnchor U) w w' ef ewπ
    replace hj := congrArg (· ≫ g) hj
    simp only [Category.assoc, ew, ew'] at hj
    refine ⟨j, j.property, ?_⟩
    rw [← p.comm j.property]
    exact hj

section Lift

private structure Valid (f : X ⟶ Y) (p : s.Anchor π Y) (x : L ⟶ X)
    {i} {U : Set (s.obj i).Pt} (z : Cut U ⟶ X) : Prop where
  over : z ≫ f = Cut.ι U ≫ p.atStage i
  match_base : Cut.pre (π i) U ≫ z = Cut.ι _ ≫ x

omit [Zariski X] [SchemeTools k] [Nonempty ι] [IsDirectedOrder ι] in
private lemma Valid.pull {p : s.Anchor π Y} {x : L ⟶ X} {i j} {U} {z}
    (hz : Valid (i := i) (U := U) f p x z) (h : s.IsLimit π) (a : i ≤ j) :
    Valid f p x (Cut.pre (s.map a) U ≫ z) where
  over := by rw [Category.assoc, hz.over, ← Category.assoc, Cut.pre_ι,
    Category.assoc, p.comm]
  match_base := by rw [← Category.assoc, h.pre_pre, Category.assoc, hz.match_base]; rfl

omit [Zariski X] [SchemeTools k] [Nonempty ι] [IsDirectedOrder ι] in
private lemma Valid.inc {p : s.Anchor π Y} {x : L ⟶ X} {i} {U V : Set (s.obj i).Pt} {z}
    (hz : Valid (U := U) f p x z) (sub : V ⊆ U) :
    Valid f p x (Cut.inc sub ≫ z) where
  over := by rw [Category.assoc, hz.over]; rfl
  match_base := congrArg (Cut.inc (Set.preimage_mono sub) ≫ ·) hz.match_base

variable [Zariski Y]

omit [SchemeTools k] [Nonempty ι] [IsDirectedOrder ι] in
private lemma valid_glue {p : s.Anchor π Y} {x : L ⟶ X} {i} {U V : Set (s.obj i).Pt}
    (hu : IsOpen U) (hv : IsOpen V) {z z'}
    (hz : Valid (U := U) f p x z) (hz' : Valid (U := V) f p x z')
    (e : Cut.inc Set.inter_subset_left ≫ z = Cut.inc Set.inter_subset_right ≫ z') :
    ∃ g : Cut (U ∪ V) ⟶ X, Valid f p x g := by
  obtain ⟨g, gu, gv⟩ := Cut.exists_union hu hv z z' e
  refine ⟨g, ⟨Cut.union_ext hu hv ?_ ?_,
    Cut.union_ext (hu.preimage (continuous_ptMap (π i)))
      (hv.preimage (continuous_ptMap (π i))) ?_ ?_⟩⟩
  · rw [← Category.assoc, gu, hz.over]
    rfl
  · rw [← Category.assoc, gv, hz'.over]
    rfl
  · exact (congrArg (Cut.pre (π i) U ≫ ·) gu).trans hz.match_base
  · exact (congrArg (Cut.pre (π i) V ≫ ·) gv).trans hz'.match_base

private lemma exists_anchor (hf : LocApprox f) (h : s.IsAffineLimit π) (p : s.Anchor π Y)
    (x : L ⟶ X) (e : x ≫ f = p.base) :
    ∃ (i : ι) (g : s.obj i ⟶ X), π i ≫ g = x ∧ g ≫ f = p.atStage i := by
  suffices H : ∃ (i : ι) (g : Cut (Set.univ : Set (s.obj i).Pt) ⟶ X), Valid f p x g by
    obtain ⟨i, g, hg⟩ := H
    exact ⟨i, Cut.ofUniv _ ≫ g, congrArg (Cut.ofUniv _ ≫ ·) hg.match_base,
      congrArg (Cut.ofUniv _ ≫ ·) hg.over⟩
  refine h.patch (fun i U => ∃ g, Valid (U := U) f p x g) ?_ ?_ ?_ ?_
  · intro i
    obtain ⟨g⟩ : Nonempty (Cut (∅ : Set (s.obj i).Pt) ⟶ X) := Cut.exists_empty
    exact ⟨g, ⟨Cut.empty_ext _ _, Cut.empty_ext _ _⟩⟩
  · rintro i j U a ⟨g, hg⟩
    exact ⟨_, hg.pull h.toIsLimit a⟩
  · rintro i U V hu hv ⟨z, hz⟩ ⟨z', hz'⟩
    have hh := h.restrict ((hu.inter hv (h.stage i)).cut (h.stage i))
    have hz₁ := hz.inc (Set.inter_subset_left (t := V))
    have hz₂ := hz'.inc (Set.inter_subset_right (s := U))
    obtain ⟨j, hj⟩ := unique hf hh (h.restrictAnchor (U ∩ V)) _ _
      (hz₁.over.trans hz₂.over.symm) (hz₁.match_base.trans hz₂.match_base.symm)
    exact ⟨j, j.property, valid_glue (hu.op.preimage (continuous_ptMap _))
      (hv.op.preimage (continuous_ptMap _))
      (hz.pull h.toIsLimit _) (hz'.pull h.toIsLimit _) hj⟩
  · intro t
    obtain ⟨W, g, hg, ht, ha⟩ := hf (ptMap x t)
    obtain ⟨i, _, U, ho, hau, htu, sub⟩ := h.basis Classical.ofNonempty
      (hg.isOpen.preimage (continuous_ptMap x)) t ht
    let V := ptMap (π i) ⁻¹' U
    obtain ⟨w, ew⟩ := hg.exists_lift (Cut.ι V ≫ x) (by
      rintro _ ⟨z, rfl⟩
      rw [ptMap_comp]
      exact sub (Cut.mem V z))
    have ef : w ≫ g ≫ f = Cut.pre (π i) U ≫ Cut.ι U ≫ p.atStage i := by
      rw [← Category.assoc, ew, Category.assoc, e, ← p.base_comm i]
      rfl
    obtain ⟨j, z, ez, ez'⟩ := (ha (h.toIsLimit.restrict U)
      (h.affine_restrict hau)).lift_anchor (h.restrictAnchor U) w (Cut.ι U ≫ p.atStage i) ef
    refine ⟨i, U, .of_affine ho hau, htu, j, j.property, z ≫ g, ⟨?_, ?_⟩⟩
    · rw [Category.assoc, ez', ← p.comm j.property]
      rfl
    · have hz : h.restrictProj U j ≫ z ≫ g = Cut.ι V ≫ x := by
        rw [← Category.assoc, ez, ew]
      exact congrArg (Cut.inc (h.restrictProj_eq U j).symm.subset ≫ ·) hz

end Lift

omit [Nonempty ι]
public lemma LocApprox.approx [Zariski Y] (hf : LocApprox f) (h : s.IsAffineLimit π) :
    s.Approx π f where
  lift {i} x y e := by
    let p : (s.tail i).Anchor (fun j => π j.val) Y :=
      { base := π i ≫ y
        atStage := fun j => s.map j.property ≫ y
        comm := fun {j _} a => congrArg (· ≫ y) (s.map_trans j.property a)
        base_comm := fun j => congrArg (· ≫ y) (h.comm j.property) }
    obtain ⟨j, z, ez, ez'⟩ := exists_anchor hf (h.tail i) p x e
    exact ⟨j, j.property, z, ez, ez'⟩
  uniq {i} x x' e ep := by
    obtain ⟨j, hj⟩ := unique hf (h.tail i) (h.tailAnchor i) x x' e ep
    exact ⟨j, j.property, hj⟩

public lemma IsAffineLimit.approx [Zariski Y] (h : s.IsAffineLimit π) (hf : AffineApprox f) :
    s.Approx π f :=
  LocApprox.approx (fun t => ⟨X, 𝟙 _, OpenImm.of_isIso _, ⟨t, ptMap_id t⟩, hf⟩) h

end

/-! ## Approximation for finitely presented algebra morphisms -/

section
open Limits
variable {R S T : CommAlgCat.{0} k} {A : ι ⥤ CommAlgCat.{0} k}

private abbrev F (k : Type) [CommRing k] := forget₂ (CommAlgCat.{0} k) CommRingCat

private lemma of_ring (f : R ⟶ S) (a : R ⟶ T) (g : (F k).obj S ⟶ (F k).obj T)
    (h : (F k).map f ≫ g = (F k).map a) : ∃ b : S ⟶ T, (F k).map b = g := by
  have e (t : k) : g.hom (algebraMap k S t) = algebraMap k T t := by
    rw [← f.hom.commutes, ← a.hom.commutes]
    exact congrArg (· (algebraMap k R t)) h
  exact ⟨ConcreteCategory.ofHom (C := CommAlgCat k)
    { g.hom with commutes' := e }, rfl⟩

private def family {i : ι} (hi : ∀ j, i ≤ j) (y : R ⟶ A.obj i) :
    (Functor.const ι).obj ((F k).obj R) ⟶ A ⋙ F k where
  app j := (F k).map (y ≫ A.map (homOfLE (hi j)))
  naturality j _ a :=
    congrArg (fun f => (F k).map (y ≫ f)) (A.map_comp (homOfLE (hi j)) a)

public lemma affineApprox_spec_map (f : R ⟶ S) (hf : f.hom.toRingHom.FinitePresentation) :
    AffineApprox (Spec.map f) := by
  apply affineApprox_of_initial
  intro ι _ _ _ A c hc i hi
  let d := (F k).mapCocone c
  let hd : IsColimit d :=
    isColimitOfPreserves (Under.forget _) (isColimitOfPreserves
      (commAlgCatEquivUnder (CommRingCat.of k)).functor hc)
  constructor
  · intro x y e
    have compat (j) : f ≫ x = (y ≫ A.map (homOfLE (hi j))) ≫ c.ι.app j := by
      exact e.trans (congrArg (y ≫ ·) (c.w (homOfLE (hi j))).symm)
    obtain ⟨j, g, hg, hx⟩ := RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit
      _ _ (family hi y) ((F k).map f) d hd hf ((F k).map x)
      (fun j => congrArg (F k).map (compat j))
    obtain ⟨b, rfl⟩ := of_ring f (y ≫ A.map (homOfLE (hi j))) g hg
    exact ⟨j, b, (F k).map_injective hx.symm, (F k).map_injective hg⟩
  · intro x x' e h
    let y : R ⟶ A.obj i := f ≫ x
    have ey : (F k).map y = (family hi y).app i :=
      congrArg (fun t => (F k).map (y ≫ t)) (A.map_id i).symm
    obtain ⟨j, a, b, hj⟩ := RingHom.EssFiniteType.exists_comp_map_eq_of_isColimit
      _ _ (family hi y) ((F k).map f) d hd
      (RingHom.FiniteType.of_finitePresentation hf).essFiniteType
      (i := i) (j := i) ((F k).map x) ey ((F k).map x')
      ((congrArg (F k).map (show f ≫ x' = y from e.symm)).trans ey)
      (congrArg (F k).map (show x ≫ c.ι.app i = x' ≫ c.ι.app i from h))
    have ea : a = homOfLE (hi j) := Subsingleton.elim _ _
    have eb : b = homOfLE (hi j) := Subsingleton.elim _ _
    subst a b
    exact ⟨j, (F k).map_injective hj⟩

end

/-! ## Approximation for locally finitely presented morphisms -/

variable {f : X ⟶ Y}

public lemma approx_of_base
    (h : ∀ (i : ι) (y : s.obj i ⟶ Y), s.Approx π (pb.snd f y)) :
    s.Approx π f where
  lift {i} x y e := by
    obtain ⟨j, a, g, hg, hg'⟩ := (h i y).lift (pb.lift x (π i) e) (𝟙 _) rfl
    refine ⟨j, a, g ≫ pb.fst _ _, ?_, ?_⟩
    · rw [← Category.assoc, hg]
      rfl
    · rw [Category.assoc, pb.condition, ← Category.assoc, hg', Category.comp_id]
  uniq {i} x x' e hπ := by
    let y := x ≫ f
    let w : s.obj i ⟶ pb f y := pb.lift x (𝟙 _) rfl
    let w' : s.obj i ⟶ pb f y := pb.lift x' (𝟙 _) e.symm
    obtain ⟨j, a, hj⟩ := (h i y).uniq w w' rfl (pb.hom_ext hπ rfl)
    exact ⟨j, a, congrArg (· ≫ pb.fst _ _) hj⟩

private lemma loc [IsScheme Y] (hf : LocallyFinitePresentation f) : LocApprox f := by
  intro t
  obtain ⟨c, hc⟩ := Chart.cover (ptMap f t)
  let sq := pb.isPullback f c.ι
  have := hf.representable sq
  obtain ⟨t, rfl⟩ : t ∈ Set.range (ptMap (pb.fst f c.ι)) := by
    rw [sq.range_ptMap, c.range_ptMap]
    exact hc
  obtain ⟨d, hd⟩ := Chart.cover t
  rw [← d.range_ptMap] at hd
  refine ⟨_, d.ι ≫ _, d.openImm.comp (c.openImm.pb_fst f), ?_, ?_⟩
  · obtain ⟨u, rfl⟩ := hd
    exact ⟨u, ptMap_comp ..⟩
  · rw [Category.assoc, sq.w, ← Category.assoc, ofPoint_comp d.x]
    exact AffineApprox.comp (affineApprox_spec_map _ (hf.charts sq d.x d.isChart))
      (affineApprox_openImm c.openImm)

public lemma IsAffineLimit.approx_lfp [SchemeTools k] [IsDirectedOrder ι]
    (h : s.IsAffineLimit π) (hf : LocallyFinitePresentation f) :
    s.Approx π f := by
  apply approx_of_base
  intro i y
  have hp : LocallyFinitePresentation (pb.snd f y) :=
    ⟨Relative.pb_snd hf.representable _, Relative.pb_snd hf.charts _⟩
  have := h.stage i
  have := SchemeTools.scheme_source hp.representable inferInstance
  exact (loc hp).approx h

end OAI.NumberTheory.Langlands.AG.InvSystem
