module

public import OAI.NumberTheory.Langlands.AG.MorphismsBasic
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.ProjB.Cell
public import OAI.NumberTheory.Langlands.AG.Grass.API

import OAI.NumberTheory.Langlands.AG.Ample
import OAI.NumberTheory.Langlands.AG.AffineChart
import OAI.NumberTheory.Langlands.AG.AmpleAbsolute
import OAI.NumberTheory.Langlands.AG.Projective

/-!
# An affine cell (Jouanolou's trick)

Given an ample line, use sections cutting out affine opens as one set of
incidence coordinates; the complement of the incidence hypersurface is
an affine bundle. Here we prove affinity and give the cell data,
without needing any affine-bundle theory.
-/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open QC Space

variable {k : Type} [CommRing k] {X : Space k} {L : Line X} {ι : Type}

variable [AmpleAPI] [Grass.API] [TargetLocal (k := k) Affine]

open ProjSpace in
lemma affine_away_of_span [Finite ι] [IsScheme X] {s : ι → L.sheaf.Sec}
    (hg : Generates s) (ha : ∀ i, IsAffine (s i).away.space)
    {t} (ht : t ∈ Submodule.span k (Set.range s)) :
    IsAffine t.away.space := by
  have : ProjFacts k :=
    { representable := fun _ _ _ _ _ _ _ _ h => (proper_projSpace ..).finiteType.representable h
      separated := fun _ _ => (proper_projSpace ..).separated
      coord := fun hx _ _ i => (affine_coord _ i).isAffine hx }
  let f := ProjSpace.lift X.toPt L s hg
  have hf : Affine f := affine_lift IsAffine.pt _ hg ha
  let M := O1 (pt k) ι
  let e := liftIso X.toPt L s hg
  let p := (Sec.mapL e.hom).comp (Sec.pullL f M.sheaf)
  have hr : Submodule.span k (Set.range s) ≤ LinearMap.range p := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨coord _ i, liftIso_hom_coord ..⟩
  obtain ⟨u, hu⟩ := hr ht
  have he : (u.pull f).map e.hom = t := hu
  have ha : AffineLocus u.nonvanishing :=
    ⟨u.isOpen_nonvanishing M.isLine.isBundle, ((relAmple_O1 _ _).affine_away
      (proper_projSpace ..).universallyClosed u).isAffine .pt⟩
  suffices h : AffineLocus t.nonvanishing from h.affine
  rw [← he, Sec.nonvanishing_map_iso, Sec.nonvanishing_pull _ M.isLine.isBundle]
  exact ha.preimage hf

noncomputable section

variable {d : ℕ}

private def incidence (s : Fin d → L.sheaf.Sec) :
    ((free X (Fin (d+1))).tensor L.sheaf).Sec :=
  ∑ j, (freeGen X j.succ).tensor (s j)

omit [AmpleAPI] [Grass.API] [TargetLocal (k := k) Affine] in
private lemma incidence_nowhere {s : Fin d → L.sheaf.Sec} (h : Generates s) :
    (incidence s).nonvanishing = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro p
  obtain ⟨i, hi⟩ := h.exists_nonvanishing p
  let t : Fin (d+1) → (unit X).Sec := fun j => if j = i.succ then 1 else 0
  let a := tensorHom (freeLift t) (𝟙 L.sheaf)
  have he (j : Fin d) : Sec.mapL a ((freeGen X j.succ).tensor (s j)) =
      if j = i then (1 : (unit X).Sec).tensor (s i) else 0 := by
    change Sec.map (tensorHom _ _) _ = _
    rw [Sec.map_tensorHom, freeLift_gen, Sec.map_id]
    by_cases h : j = i <;> simp [t, h]
  have he' : (incidence s).map a = (1 : (unit X).Sec).tensor (s i) := by
    change Sec.mapL a (incidence s) = _
    simp [incidence, map_sum, he]
  apply Sec.nonvanishing_map_subset _ (a ≫ (tensorLid _).hom)
  have e : ((1 : (unit X).Sec).tensor (s i)).map (tensorLid _).hom = s i :=
    Sec.ext fun A x => (tensorLid_hom_tmul 1 ((s i).eval x)).trans (one_smul _ _)
  rwa [Sec.map_comp, he', e]

namespace ProjSpace

omit [AmpleAPI] [Grass.API] [TargetLocal (k := k) Affine] in
private lemma twisted_incidence (s : Fin d → L.sheaf.Sec) :
    ProjB.twisted L (incidence s) =
      ∑ j, (coord X j.succ).tensor ((s j).pull (π X (Fin (d+1)))) := by
  let E := free X (Fin (d+1))
  let p := π X (Fin (d+1))
  let a := tensorHom (Grass.q E 1) (𝟙 ((L.pull p).sheaf))
  let f := (Sec.mapL a).comp (Sec.pullL p (E.tensor L.sheaf))
  change f (∑ _, _) = ∑ _, _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Sec.map_tensorHom (Grass.q E 1) (𝟙 _) ((freeGen X j.succ).pull p) ((s j).pull p)

private lemma affine_incidence [IsScheme X]
    {s : Fin d → L.sheaf.Sec} (hg : Generates s) (ha : ∀ i, IsAffine (s i).away.space) :
    IsAffine (ProjB.twisted L (incidence s)).away.space := by
  have := (proper_projSpace X (Fin (d+1))).finiteType.representable.scheme
  let f := π X (Fin (d+1))
  let M := (O1 _ _).mul (L.pull f)
  let t : Fin (d+1) × Fin d → M.sheaf.Sec :=
    fun ij => (coord X ij.1).tensor ((s ij.2).pull f)
  have ht (i j) : (t (i,j)).nonvanishing =
      (coord X i).nonvanishing ∩ ptMap f ⁻¹' (s j).nonvanishing :=
    (Sec.nonvanishing_tensor _ _ ((L.isLine.isBundle.pull _))).trans
      (congrArg _ ((s _).nonvanishing_pull L.isLine.isBundle f))
  apply affine_away_of_span (s := t)
  · rw [Line.generates_iff]
    intro p
    obtain ⟨i, hi⟩ := cover_chart X p
    obtain ⟨j, hj⟩ := hg.exists_nonvanishing (ptMap f p)
    rw [range_ptMap_chart] at hi
    exact ⟨(i,j), (ht i j).ge ⟨hi, hj⟩⟩
  · rintro ⟨i,j⟩
    suffices h : AffineLocus (t (i,j)).nonvanishing from h.affine
    have hs : AffineLocus (s j).nonvanishing :=
      ⟨(s j).isOpen_nonvanishing L.isLine.isBundle, ha j⟩
    rw [ht]
    apply AffineLocus.inter ((coord X i).isOpen_nonvanishing (O1 _ _).isLine.isBundle)
    rw [← Set.preimage_comp, ← ptMap_comp']
    exact hs.preimage (affine_coord X i)
  · rw [twisted_incidence]
    exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨(j.succ, j), rfl⟩

end ProjSpace

end

public lemma Ample.jouanolou_cell (h : Ample L) :
    ∃ (W : Space k) (g : W ⟶ X) (n : ℕ),
      QuasiProjMap g ∧ IsAffine W ∧ ProjB.Cell g n := by
  have := h.isScheme
  obtain ⟨m, n, s, _, hg, ha⟩ := h.exists_cover
  let M := L.pow m
  let E := free X (Fin (n+1))
  let p := ProjSpace.π X (Fin (n+1))
  let N := (ProjSpace.O1 _ _).mul (M.pull p)
  let t : N.sheaf.Sec := ProjB.twisted M (incidence s)
  have he : E.HasRank (n+1) := free_fin_hasRank ..
  refine ⟨_, t.away.ι ≫ p, n, ?_, ProjSpace.affine_incidence hg ha,
    E, he, M, _, incidence_nowhere hg, _, Sec.awayOpenImm t, range_ptMap_onSet _, rfl⟩
  have hi := Sec.affineAway t
  have hp := (proper_projSpace X (Fin (n+1))).finiteType
  exact ⟨FiniteType.comp ⟨(Sec.awayOpenImm t).locally _, hi.quasiCompact⟩ hp, _,
    (ProjSpace.relAmple_O1 X _).pull hi.quasiAffine⟩

public lemma QP.jouanolou (X : Space k) [QP X] :
    ∃ (W : Space k) (g : W ⟶ X) (n : ℕ), QP W ∧ IsAffine W ∧ ProjB.Cell g n := by
  obtain ⟨_, h⟩ := QP.exists_ample X
  obtain ⟨_, _, _, hg, ha, hc⟩ := h.jouanolou_cell
  exact ⟨_, _, _, hg.qp_of_target, ha, hc⟩

end OAI.NumberTheory.Langlands.AG
