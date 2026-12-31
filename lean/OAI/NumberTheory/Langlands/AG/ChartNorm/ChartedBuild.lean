module

public import OAI.NumberTheory.Langlands.AG.NormalChartedAPI
public import OAI.NumberTheory.Langlands.AG.NormalAPI
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
import OAI.NumberTheory.Langlands.AG.Perfect
import OAI.NumberTheory.Langlands.AG.Patching
import OAI.NumberTheory.Langlands.AG.MorphismsRed
import OAI.NumberTheory.Langlands.AG.RedCore
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.NumberTheory.Langlands.AG.Smooth

/-! # Normalization in the charted setting -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

namespace ChartNorm

open Langlands

variable {k : Type} [Field k] {X Y : Space k}

private lemma finite [AmpleAPI] {f : X ⟶ Y} (h : FiniteMap f) (hy : QP Y) : QP X := by
  obtain ⟨L, hL⟩ := (QP.quasiProjMap (X := Y)).exists_relAmple
  exact QuasiProjMap.qp
    ⟨h.proper.finiteType.comp (QP.finiteType Y), _, hL.pull h.affine.quasiAffine⟩

section Perfect
variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]

private lemma red [IsScheme X] : IsIso ((X.red Set.univ).ι.perfection p) := by
  have := (closedImm_red (X := X) isClosed_univ).representable.scheme
  refine PerfectEquiv.isIso ((PerfectEquiv.perfection_iff p _).mpr ?_)
  intro A _
  have := isReduced_of_pfrob_bij p A
  exact ⟨fun _ _ e => Subtype.ext e, fun x => ⟨⟨x, (mem_red_iff _).mpr (fun _ => trivial)⟩, rfl⟩⟩

private lemma build [AmpleAPI] [FiniteNormalizationAPI k] (hx : PerfectQP X) :
    ∃ (Y : Space k), QP Y ∧ NormalP Y ∧ ∃ f : Y.perfection p ⟶ X, IsNormalization f := by
  obtain ⟨M, hM, ⟨e⟩⟩ := hx.exists_model p
  let Z := M.red Set.univ
  have := finite (closedImm_red isClosed_univ).finiteMap hM
  have := red (X := M) p
  let j := e ≪≫ (asIso (Z.ι.perfection p)).symm
  have : PerfectField k := PerfectRing.toPerfectField k p
  obtain ⟨Y, f, hf, hn⟩ := ((QP.finiteType Z.space).comp
    (.of_isIso (ptIso k).hom)).normalization (reduced_red _)
  have sq : IsPullback (𝟙 _) (f.perfection p ≫ j.inv) (f.perfection p) j.hom :=
    .of_horiz_isIso ⟨by simp⟩
  exact ⟨Y, finite hf inferInstance, hn.normal, _, (hn.perfection p).base sq
    (OpenImm.of_isIso _).etale.smooth⟩

private lemma prod_scheme [IsScheme X] [IsPerfect p X]
    (hn : NormalP X) (hy : Smooth (toPt Y)) :
    NormalP (X ×ₛ Y.perfection p) := by
  have hm := hy.base (prod.isPullback X Y).flip
  have := hm.representable.scheme
  have h : NormalP ((X ×ₛ Y).perfection p) := (hn.smooth hm).perfection_scheme p
  have : IsPerfect p (pt k) := ⟨fun _ => Function.bijective_of_subsingleton _⟩
  have sq : IsPullback
      ((prod.fst (Y := Y)).perfection p ≫ perfection.proj p X)
      (prod.snd.perfection p) (toPt X) (toPt _) :=
    ((prod.isPullback X Y).perfection p).of_iso (Iso.refl _)
      (asIso (perfection.proj p X)) (Iso.refl _) (asIso (perfection.proj p (pt k)))
      rfl rfl rfl rfl
  exact .of_iso ((prod.isPullback ..).isoIsPullback _ _ sq) h

private lemma prod_chart [ChartedAPI k]
    (hn : NormalP X) (hx : Charted X) (hy : Smooth (toPt Y)) :
    NormalP (X ×ₛ Y.perfection p) := by
  obtain ⟨U, f, hf, hs⟩ := hx.atlas
  have := hf.domain.qcSepScheme
  have := hf.domain.charted.isPerfect p
  have sq : IsPullback prod.fst (prod.map f (𝟙 (Y.perfection p))) f prod.fst :=
    .of_bot (by exact prod.isPullback ..) rfl (prod.isPullback ..)
  refine (prod_scheme p (hn.etale hf.etale) hy).descend (hf.etale.base sq) ?_
  rw [← Set.range_eq_univ, sq.flip.range_ptMap, hs.range_eq, Set.preimage_univ]

end Perfect

variable [AmpleAPI] [ChartedAPI k]

private lemma pqpProper {a : Y ⟶ X} (hx : Charted X) (hy : Charted Y) (ha : IntegralMap a) :
    PQPProper a := by
  refine ⟨?_, ha.affine.separated, ha.universallyClosed⟩
  intro W Z _ b _ sq hz
  obtain ⟨L, hL⟩ := hz.exists_ample
  exact (hy.pullback hz.charted hx sq).perfectQP (hL.pull_affine (ha.base sq).affine)

variable (k)

theorem charted [FiniteNormalizationAPI k] : ChartedNormalizationAPI k where
  perfection p _ _ _ hn := hn.perfection_scheme p
  prod p _ _ _ := prod_chart p
  model p _ _ _ hx hn := by
    obtain ⟨Y, hq, hy, f, h⟩ := build p hx
    have := h.isIso hn
    exact ⟨Y, hq, hy, ⟨(asIso f).symm⟩⟩
  normalization {X} hx := by
    obtain ⟨U, f, hf, hs⟩ := hx.atlas
    obtain ⟨p, _, _, _, -⟩ := hf.domain
    obtain ⟨Y, hq, -, g, h⟩ := build p hf.domain
    have := hx.fpqcSheaf
    have joint : FpqcJoint (fun _ : Unit => f) :=
      .of_flat_lfp (fun _ => hf.etale.smooth.flat) (fun _ => hf.etale.smooth.locallyFinitePresentation)
        (fun q => ⟨(), hs q⟩)
    obtain ⟨Z, a, ha, b, sq⟩ := IsNormalization.patch joint (fun _ => hf.etale) (fun _ => h)
    have hi := ha.integral
    have hz : Charted Z := by
      refine ⟨hi.representable.relFpqc.dom,
        Diag.comp Immersion hi.affine.separated.diagonal.immersion hx.diagonal, _, b (),
        ⟨hq.perfection p, hf.etale.base (sq ()).flip⟩, ?_⟩
      rw [← Set.range_eq_univ, (sq ()).range_ptMap, hs.range_eq, Set.preimage_univ]
    exact ⟨Z, a, hz, pqpProper hx hz hi, ha⟩

end ChartNorm
end OAI.NumberTheory.Langlands.AG
