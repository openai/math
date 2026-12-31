module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Fall.Frame
public import OAI.NumberTheory.Langlands.AG.Grass.API
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Garden
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.CenterAPI
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Fall.PullIdeal
import OAI.NumberTheory.Langlands.AG.QCFlat
import OAI.NumberTheory.Langlands.AG.Rose
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.QIdeal.Defines.DefinedRange

/-! # Building the relative wall -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Fall

open CategoryTheory NumberTheory.Langlands.AG Space QC HTheory

variable {R : Type} [CommRing R] (X : Var R) {d : ℕ}

private lemma fg {k : Type} [CommRing k] {X Y : Space k} {i : X ⟶ Y} {I : QIdeal Y}
    (h : I.Defines i) (hi : LocallyFinitePresentation i) : I.FG := by
  intro A y
  obtain ⟨B, f, hs, hf⟩ := exists_quotient (I.val y)
  obtain ⟨x, sq⟩ := h.exists_sq y f hs hf
  let := f.hom.toRingHom.toAlgebra
  have : Algebra.FinitePresentation A B := locally_spec.mp (hi.base sq)
  rw [← hf]
  exact Algebra.FinitePresentation.ker_fG_of_surjective (Algebra.ofId A B) hs

private lemma sectionData :
    ∃ (M : QC (box X)) (c : M ⟶ unit (box X)), M.IsFinite ∧
      (imageIdeal c).IsSheaf c ∧ (imageIdeal c).Defines (diag X) := by
  have cl : ClosedImm (diag X) := X.proper.separated.diagonal
  have t := (proper_base X).finiteType.locallyFiniteType
  have fp : LocallyFinitePresentation (diag X) := LocallyFinitePresentation.of_comp
    (show LocallyFinitePresentation (diag X ≫ base X) from X.smooth.locallyFinitePresentation) t
  have := t.representable.scheme
  obtain ⟨M, c, h⟩ := cl.ideal.exists_sheaf_scheme
  refine ⟨M, c, h.isFinite (fg cl.defines fp), ?_⟩
  rw [h.image]
  exact ⟨h, cl.defines⟩

variable {X} {M : QC (box X)} {c : M ⟶ unit (box X)}

private lemma proper [Grass.API] (h : M.IsFinite) : Proper (Rose.π c) :=
  (Rose.ideal c).closedImm_zeros.finiteMap.proper.comp (Grass.API.proper_π h _)

private lemma off (hd : (imageIdeal c).Defines (diag X))
    {D : Space ℤ} (g : D ⟶ box X) (h : ∀ x, ptMap g x ∉ Set.range (ptMap (diag X))) :
    ∃ j, j ≫ Rose.π c = g ∧ Pic.pull j (Rose.stamp c).L.cls = 0 := by
  have surj : Surjective ((QC.pull g).map c) := by
    refine (imageIdeal_eq_top (f := (QC.pull g).map c)).mp
      ((QIdeal.pull_eq_top (I := imageIdeal c) g).mpr ?_)
    rw [hd.pt_range] at h
    exact Set.range_subset_iff.mpr h
  let r : Blowup.Route c g := ⟨⟨Line.one D, 𝟙 _⟩, _, surj, rfl⟩
  refine ⟨Rose.lift r, Rose.lift_π r, ?_⟩
  rw [Pic.pull_cls]
  exact Line.cls_eq (M := r.s.L) (Rose.liftIso r)

private lemma pullData
    (hc : (imageIdeal c).IsSheaf c) (hd : (imageIdeal c).Defines (diag X))
    {K : Type} [Field K] {f : R →+* K} {Y : Var K} (y : X.BaseOver f Y)
    {D : Over (spec K)} (i : D ⟶ Y.obj) (hi : OpenImm i.left) (S : Square D d) :
    let c' := (QC.pull (frame y i S)).map c
    (∀ ⦃A⦄ (z : S.Y.left A), IsChart z → Function.Injective (c'.app z)) ∧
      (imageIdeal c').Defines S.diag.left := by
  refine ⟨?_, hd.pull (frame_diag y i S hi).flip⟩
  obtain ⟨W, a, t, j, sq, hj, e⟩ := frame_factor y i S hi
  rw [← e]
  have := (proper_base X).finiteType.locallyFiniteType.representable.scheme
  intro A z hz
  have hj : Flat j := hj.locally _
  exact injective_pull (p := base X) hc hd X.smooth.flat sq _ <|
    hj.ofPoint hz.flat

/-- The Rose construction on the total diagonal ideal works. -/
lemma wall [Grass.API] (garden : DR.Garden)
    (centers : ∀ (K : Type) [Field K] [IsAlgClosed K], DiagonalCenter K)
    (X : Var R) (hd : 0 < d) : Nonempty (Wall X d) := by
  obtain ⟨M, c, fin, hc, hd'⟩ := sectionData X
  refine ⟨⟨_, Rose.π c, (Rose.stamp c).L.cls, proper fin, ?_, off hd'⟩⟩
  intro K _ _ f Y y D i hi S
  obtain ⟨I, hI, center⟩ := centers K (S.diagonal hd)
  obtain ⟨inj, defines⟩ := pullData hc hd' y i hi S
  rw [hI.unique defines] at center
  obtain ⟨ρ, _, _, t, ht, e, et⟩ := garden.blooms S.spX S.spY _ center defines inj
  obtain ⟨a, sq, ea⟩ := garden.pull c (frame y i S)
  refine ⟨ρ, inv t ≫ a, ?_, ?_⟩
  · exact sq.of_iso (asIso t) (.refl _) (.refl _) (.refl _)
      (by simp) (by simpa using e.symm) (by simp) (by simp)
  · rw [Pic.pull_comp, ea, ← et, ← Pic.pull_comp, IsIso.inv_hom_id, Pic.pull_id]

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Fall
