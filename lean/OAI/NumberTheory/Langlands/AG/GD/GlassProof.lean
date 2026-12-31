module

public import OAI.NumberTheory.Langlands.AG.GD.GlassAPI.Glass
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.DimAPI
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
import OAI.NumberTheory.Langlands.AG.GD.SaturateIdeal
import OAI.NumberTheory.Langlands.AG.QIdeal.Defines.DefinedRange
import OAI.NumberTheory.Langlands.AG.Section
import OAI.NumberTheory.Langlands.AG.QIdeal.Ops
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Immersion

/-! # Cutting a closed set inside a branch by finite-type equations -/

namespace OAI.NumberTheory.Langlands.AG.GD

open _root_.CategoryTheory Space TopologicalSpace

private lemma fg_ker {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (hs : Function.Surjective f) (h : f.FinitePresentation) : (RingHom.ker f).FG := by
  let := f.toAlgebra
  have : Algebra.FinitePresentation R S := h
  exact Algebra.FinitePresentation.ker_fG_of_surjective (Algebra.ofId R S) hs

variable {k : Type} [Field k] {X W E : Space k}

/-- Finite equations on a finitely-presented closed subspace give
finite equations on the ambient. -/
private lemma fg_ambient {w : W ⟶ E} (hc : ClosedImm w) (hf : FinitePresentation w)
    (I : QIdeal W) (hi : I.FG) :
    ∃ J : QIdeal E, J.FG ∧ J.vanishing = ptMap w '' I.vanishing := by
  obtain ⟨J, hj⟩ := (I.closedImm_zeros.comp hc).exists_ideal
  refine ⟨J, ?_, ?_⟩
  · intro A x
    obtain ⟨B, f, h, ker⟩ := exists_quotient (hc.ideal.val x)
    obtain ⟨y, sq⟩ := hc.defines.exists_sq x f h ker

    have d := fg_ker _ h ((finitePresentation_spec _).mp (hf.base sq))
    obtain ⟨C, g, h', ker'⟩ := exists_quotient (I.val y)
    obtain ⟨z, sq'⟩ := I.defines_zeros.exists_sq y g h' ker'
    have e := hj.val_ker x (φ := f ≫ g) (sq'.paste_vert sq)
    rw [e]
    exact Ideal.fg_ker_comp f.hom.toRingHom g.hom.toRingHom d
      (show (RingHom.ker g.hom).FG by rw [ker']; exact hi y) h
  · rw [← hj.pt_range, ← I.defines_zeros.pt_range, ← Set.range_comp]
    congr 1
    exact funext (ptMap_comp _ _)

private lemma fg_ample [NoetherianSpace W.Pt] [AmpleAPI]
    {L : QC.Line W} (ha : Ample L) {s : Set W.Pt} (hs : IsClosed s) :
    ∃ I : QIdeal W, I.FG ∧ I.vanishing = s := by
  have ex (x : ↥(sᶜ)) : ∃ I : QIdeal W, I.FG ∧ x.val ∈ I.good ∧ I.good ⊆ sᶜ := by
    obtain ⟨n, t, _, hx, sub, -⟩ := ha.basis hs.isOpen_compl x.prop
    refine ⟨(L.pow n).secIdeal t, ((L.pow n).secStamp t).fg, ?_⟩
    rw [QC.Line.good_secIdeal]
    exact ⟨hx, sub⟩
  choose I hi mem sub using ex
  obtain ⟨F, cov⟩ := (NoetherianSpace.isCompact sᶜ).elim_finite_subcover
    (fun x => (I x).good) (fun x => (I x).isOpen_good)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, mem _⟩)

  refine ⟨⨆ x : F, I x, QIdeal.fg_iSup (fun _ => hi _), compl_injective ?_⟩
  change QIdeal.good _ = sᶜ
  rw [QIdeal.good_iSup]
  refine (Set.iUnion_subset (fun _ => sub _)).antisymm fun x hx => ?_
  obtain ⟨y, hy, h⟩ := Set.mem_iUnion₂.mp (cov hx)
  exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, h⟩

public theorem glassAPI_core [ChartDimAPI k] [AmpleAPI]
    [BranchGeometryAPI k] : GlassAPI k where
  ideal G chart arr triv _ _ _ env base _ sub cl stab := by
    obtain ⟨W, w, _, _, _, hc, hf, range, br, -⟩ := env.thickening base
    obtain ⟨L, ha⟩ := base.exists_ample
    have := chart.noetherian
    have := hc.pt.isEmbedding.isInducing.noetherianSpace
    obtain ⟨I, hi, vi⟩ := fg_ample (ha.pull_affine br.finiteMap.affine)
      (cl.preimage (continuous_ptMap w))
    obtain ⟨J, hj, vj⟩ := fg_ambient hc hf I hi
    rw [vi, Set.image_preimage_eq_of_subset (by rwa [range])] at vj
    subst_vars
    exact G.saturateIdeal chart arr triv J hj stab

end OAI.NumberTheory.Langlands.AG.GD
