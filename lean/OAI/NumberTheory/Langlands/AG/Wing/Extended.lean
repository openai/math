module

public import OAI.NumberTheory.Langlands.AG.Wing.Stem.Petals
public import OAI.NumberTheory.Langlands.AG.QC.Total
public import OAI.NumberTheory.Langlands.AG.SpaceOpen
import OAI.NumberTheory.Langlands.AG.QC.QCLocus

/-! # Adding one coordinate: the chart around the joint in the bubble -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Wing

open _root_.CategoryTheory Space QC

variable {k : Type} [CommRing k] {X Y Z : Space k} {ι : Type}

namespace Coords

def extend (c : Coords X ι) (s : c.L.sheaf.Sec) : Coords X (Option ι) where
  L := c.L
  v i := i.elim s c.v
  span _ x := top_unique <| c.span x ▸ Submodule.span_mono (by
    rintro _ ⟨i, rfl⟩
    exact ⟨some i, rfl⟩)

lemma Same.of_extend {c d : Coords X ι} {s t} (h : (c.extend s).Same (d.extend t)) :
    c.Same d :=
  h.imp fun _ he i => he (some i)

lemma Same.extend_inj {c : Coords X ι} {s t} (h : (c.extend s).Same (c.extend t)) :
    s = t := by
  obtain ⟨e, he⟩ := h
  change c.L.sheaf ≅ c.L.sheaf at e
  have := ((surjective_freeLift _).mpr c.span).epi
  have he' : Sec.map e.hom s = t := he none
  have : e.hom = 𝟙 _ := by
    apply (cancel_epi (freeLift c.v)).mp
    rw [freeLift_comp, Category.comp_id]
    exact congrArg _ (funext fun i => he (some i))
  rw [← he', this, Sec.map_id]

variable (X : Space k) (ι : Type)

abbrev H := (univ X ι).L.sheaf

def cone : (H X ι).total ⟶ ProjSpace X (Option ι) :=
  (((univ X ι).pull (H X ι).totalProj).extend (H X ι).taut).map
    ((H X ι).totalProj ≫ ProjSpace.π _ _)

lemma cone_same : ((univ _ _).pull (cone X ι)).Same
    (((univ X ι).pull (H X ι).totalProj).extend (H X ι).taut) :=
  univ_map ..

variable {X ι}

lemma cone_lift (a : Y ⟶ ProjSpace X ι) (s : ((univ X ι).pull a).L.sheaf.Sec) :
    ((univ _ _).pull (totalLift a s ≫ cone X ι)).Same (((univ X ι).pull a).extend s) :=
  ((cone_same X ι).pull (totalLift a s)).trans
    ⟨.refl _, by rintro (_|i) <;> rfl⟩

private lemma lift_inj {a b : Y ⟶ ProjSpace X ι} {s t}
    (h : totalLift a s ≫ cone X ι = totalLift b t ≫ cone X ι) :
    totalLift (M := H X ι) a s = totalLift b t := by
  have e := (cone_lift a s).symm.trans (h.symm ▸ cone_lift b t)
  have : a = b := ext (congrArg (· ≫ ProjSpace.π X (Option ι)) h) e.of_extend
  subst b
  rw [e.extend_inj]

instance : Mono (cone X ι) where
  right_cancellation f g h :=
    lift_inj (a := f ≫ (H X ι).totalProj) (b := g ≫ (H X ι).totalProj)
      (s := (H X ι).taut.pull f) (t := (H X ι).taut.pull g) h

private def Broad (c : Coords X (Option ι)) : Prop :=
  Surjective (freeLift fun i => c.v (some i))

private lemma Same.broad {c d : Coords X (Option ι)} (h : c.Same d) (hc : Broad c) :
    Broad d := by
  obtain ⟨e, he⟩ := h
  rw [Broad, ← show _ from funext fun i => he (some i), ← freeLift_comp]
  exact Surjective.comp hc (.of_isIso _)

private lemma liftCone (f : Y ⟶ ProjSpace X (Option ι))
    (h : Broad ((univ _ _).pull f)) : ∃ g, g ≫ cone X ι = f := by
  let c := (univ _ _).pull f
  let d : Coords Y ι := ⟨_, fun i => c.v (some i), (surjective_freeLift _).mp h⟩
  let b := f ≫ ProjSpace.π _ _
  let a := d.map b
  obtain ⟨e, he⟩ := d.univ_map b
  let t := (c.v none).map e.inv
  refine ⟨totalLift a t, ext rfl ((cone_lift a t).trans ⟨e, ?_⟩)⟩
  rintro (_|i)
  · exact Sec.map_inv_hom e.symm _
  · exact he i

lemma cone_open (X : Space k) (ι : Type) : OpenImm (cone X ι) := by
  let Y := ProjSpace X (Option ι)
  let c := univ X (Option ι)
  let U := surjLocus (freeLift fun i => c.v (some i))
  let j := (Y.onSet U).ι
  have hL := c.L.isLine.isBundle.isFinite
  have hj : OpenImm j := openImm_onSet (hL.isOpen_surjLocus _)
  have crit {Z : Space k} (f : Z ⟶ Y) :
      Broad (c.pull f) ↔ Set.range (ptMap f) ⊆ Set.range (ptMap j) := by
    rw [show Set.range (ptMap j) = U from range_ptMap_onSet _, Set.range_subset_iff,
      ← hL.surjective_pull_iff, pull_freeLift]
    rfl
  obtain ⟨g, hg⟩ := liftCone j ((crit _).mpr subset_rfl)
  have h := (cone_same X ι).symm.broad ((surjective_freeLift _).mpr
    ((univ X ι).pull (H X ι).totalProj).span)
  obtain ⟨a, ha⟩ := hj.exists_lift (cone X ι) ((crit _).mp h)
  have : IsIso a := by
    refine ⟨g, ?_, ?_⟩
    · rw [← cancel_mono (cone X ι), Category.assoc, hg, ha, Category.id_comp]
    · rw [← cancel_mono j, Category.assoc, ha, hg, Category.id_comp]
  rw [← ha]
  exact (OpenImm.of_isIso _).comp hj

end Coords

open Coords
lemma Stem.cone_joint (u : Stem X ι) :
    ∃ g, g ≫ cone u.C ι = u.dq := by
  exact liftCone _ (u.dq_univ.symm.broad ((surjective_freeLift _).mpr (univ _ _).span))

end OAI.NumberTheory.Langlands.AG.Wing
