module

public import OAI.NumberTheory.Langlands.MotionIndex
public import OAI.NumberTheory.Langlands.ClosureHom.Res
public import OAI.NumberTheory.Langlands.HilbRep.HarmonicTransfer
public import OAI.NumberTheory.Langlands.Perfect

/-!
# Base change for flow spaces

For a closure map f and embedding ι we pass from ι to f.comp ι. This models
a finite extension in the fixed algebraic closure as in P2–P3. Use
`galois_ker`/`galois_surjective` with HilbRep.deck_*; and
`timeGal_ker`/`timeGal_surjective` with Harmonic.MDesc, MJoint.
Also `pair_transfer` for arbitrary subgroups (hence here).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Function TimeGroup HilbRep

variable {K : Type} [Group K] [TopologicalSpace K]

namespace FundamentalCurve.BaseChange

open Langlands

variable (K) [GalCompact K]
    {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    (ι : ClosureHom ℚ F) (f : ClosureHom F L)

private abbrev arc := MotionArc.incl K f (rfl : f.comp ι = f.comp ι)

theorem KF_le : KF K (f.comp ι) ≤ KF K ι := by
  intro k hk
  simpa [arc] using (arc K ι f).conjugate_mem ⟨k,hk⟩

private lemma incl_eq : openIncl (KF_le K ι f) = (arc K ι f).mapK :=
  DFunLike.ext _ _ (fun k => Subtype.ext (by simp [arc]; rfl))

theorem index : (relGroup (KF_le K ι f)).index = f.base.degree := by
  rw [relGroup, incl_eq]
  exact (arc K ι f).index_mapK

variable (hg : f.base.IsGalois)

def galois : KF K ι →* f.base.Gal :=
  (f.res f.finite hg).comp (KF.gal K ι).toMonoidHom

theorem galois_ker : (galois K ι f hg).ker = relGroup (KF_le K ι f) := by
  rw [galois, ← MonoidHom.comap_ker, f.ker_res, relGroup, incl_eq]
  exact (arc K ι f).range_mapK.symm

theorem galois_surjective : Surjective (galois K ι f hg) :=
  (f.surjective_res f.finite hg).comp (KF.gal_surjective K ι)

def timeGal : ZF K ι →* f.base.Gal :=
  (galois K ι f hg).comp (MonoidHom.snd _ _)

theorem timeGal_ker :
    (timeGal K ι f hg).ker = (subincl (KF_le K ι f)).toMonoidHom.range := by
  ext z
  change z.2 ∈ (galois K ι f hg).ker ↔ _
  rw [galois_ker]
  exact ⟨fun ⟨k,hk⟩ => ⟨(z.1,k), Prod.ext rfl hk⟩,
    fun ⟨w,hw⟩ => ⟨w.2, congrArg Prod.snd hw⟩⟩

theorem timeGal_surjective : Surjective (timeGal K ι f hg) := by
  intro x
  obtain ⟨k,rfl⟩ := galois_surjective K ι f hg x
  exact ⟨(1,k), rfl⟩

end FundamentalCurve.BaseChange

namespace Harmonic

open Analysis.Langlands

variable (H : Harmonic K) (d : Fin 3) {A B : OpenSubgroup K}
    (h : B ≤ A) (E : HilbRep (TimeGroup A)) [FiniteDimensional ℂ E]

def restrictFlow : H.flow d A E →ₗᵢ[ℂ] H.flow d B (E.fieldRes h) :=
  (H.coeff d A E).restrictField h

omit H d E in
private lemma idx : (relGroup h).index * A.index = B.index := by
  have he : relGroup h = B.toSubgroup.subgroupOf A.toSubgroup := by
    ext x
    exact ⟨by rintro ⟨y,rfl⟩; exact y.prop, fun hx => ⟨⟨x,hx⟩, rfl⟩⟩
  rw [he]
  exact Subgroup.relIndex_mul_index h

variable [IsTopologicalGroup K] [CompactSpace K]

def transferFlow : H.flow d B (E.fieldRes h) →L[ℂ] H.flow d A E :=
  (H.coeff d A E).transfer h

variable (F : HilbRep (TimeGroup A)) [FiniteDimensional ℂ F]
    (c : E ≃ₗᵢ⋆[ℂ] F)

/-- fc:flow:adjoint with index normalization. For classic duality take F=E.dual,
c=E.riesz; note the pairing on the cover is unchanged by restricting coefficients. -/
theorem pair_transfer (hc : ∀ z, Semiconj c (E.ρ z) (F.ρ z)) (hu : F.Unitary)
    (x : H.flow d A E) (y : H.flow d.rev B (F.fieldRes h)) :
    B.index * H.pair d (E.fieldRes h) (F.fieldRes h) c (H.restrictFlow d h E x).val y.val =
      A.index * H.pair d E F c x.val (H.transferFlow d.rev h F y).val := by
  let W := H.coeff d.rev A F
  let L : W →ₗ[ℂ] ℂ := (innerSL ℂ (H.coeffD d E F c x.val)).toLinearMap
  have hL k w : L (W.ρ (1,k) w) = L w := by
    have ht := H.pair_pull d E F c hc hu (1,k)⁻¹ x.val w
    rw [inv_inv, x.prop k] at ht
    change _ = timeExp _ (1⁻¹) * _ at ht
    rw [inv_one, map_one, one_mul] at ht
    exact ht
  change (B.index : ℂ) * L y.val = (A.index : ℂ) * L (W.transfer h y).val
  erw [W.transfer_integral h L hL, ← idx h, Nat.cast_mul,
    mul_comm ((relGroup h).index : ℂ), mul_assoc]

end Harmonic

end OAI.NumberTheory.Langlands
