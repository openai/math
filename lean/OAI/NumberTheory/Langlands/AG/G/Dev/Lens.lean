module

public import OAI.NumberTheory.Langlands.AG.G.Dev.Delta
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.StalkFlat
import OAI.NumberTheory.Langlands.AG.QCFlat
import OAI.NumberTheory.Langlands.PushExact
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.MorphismsRed
import OAI.NumberTheory.Langlands.AG.FTSepTools
import OAI.NumberTheory.Langlands.AG.Generic
import OAI.NumberTheory.Langlands.AG.QC.SmallSupport
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.NumberTheory.Langlands.AG.DimensionAtlas
import OAI.NumberTheory.Langlands.AG.MorphismsAtlas
import OAI.NumberTheory.Langlands.AG.FiniteType
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Geometric inputs for support devissage: stalks and lengths
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG.G.Dev

open Langlands

open Space

variable {k : Type} [Field k] {X : Space k} {i : ℤ} {x : X.Pt} {M N P : QC X}

variable [FTSep X]

private lemma right (x : X.Pt) :
    ∃ (U : ModuleCat.{0} (stalk x) ⥤ QC X), Nonempty (St x ⊣ U) ∧ U.Full ∧ U.Faithful := by
  let f := ofStalk x
  have hf : Affine f := (IsAffine.spec _).affine_to _
  have := hf.hasPush
  have ff := QC.fullyFaithfulPush hf
  let E := (QC.specEv (stalk x)).asEquivalence
  have eq : St x = QC.pull f ⋙ E.functor := by
    change _ = QC.ev ((ofPoint (stalkPoint x)).app (𝟙 _))
    simp [St]
  rw [eq]
  have := ff.full
  have := ff.faithful
  exact ⟨_, ⟨(QC.pullPushAdj f).comp E.toAdjunction⟩, inferInstance, inferInstance⟩

public theorem skyAPI (k : Type) [Field k] : SkyAPI k where
  sky x L := by
    obtain ⟨U,⟨e⟩,_,_⟩ := right x
    let j := asIso (e.counit.app L)
    refine ⟨⟨U.obj L, j, fun M => ?_⟩⟩
    exact (show (fun f => (St x).map f ≫ e.counit.app L) = ⇑(e.homEquiv M L).symm
      from funext fun f => (e.homEquiv_counit _ _ f).symm).symm ▸ (e.homEquiv M L).symm.bijective
  left x := QC.ev_leftExact_flat (flat_ofStalk x)

omit [FTSep X] in
lemma length_zero (hm : M.IsFinite) (x : X.Pt) :
    M.stalkLength x = 0 ↔ x ∉ M.smallSupport := by
  rw [QC.stalkLength, Module.length_eq_zero_iff, hm.subsingleton_iff]
  refine ⟨fun h => by simpa using h (IsLocalRing.closedPoint _), ?_⟩
  intro hx p hp
  exact hx (closure_minimal (Set.singleton_subset_iff.mpr hp)
    hm.isClosed_smallSupport (pt_le_iff.mp (point_stalkPoint_le x p)))

lemma ns (X : Space k) [FTSep X] : NoetherianScheme X :=
  { compact := by infer_instance
    isNoetherianRing := fun x h => by
      have := (FTSep.finiteType X).locallyFiniteType.finiteType_chart h
      exact Algebra.FiniteType.isNoetherianRing k _ }

lemma atlas (X : Space k) [FTSep X] : HasDimAtlas X := by
  have := ns X
  refine ⟨X, 𝟙 X,
    (FTSep.finiteType X).locallyFiniteType.locallyFiniteExpansion,
    inferInstance, ?_, ?_, ?_⟩
  · exact OpenImm.etale (CompStable.id (P := OpenImm) _)
  · exact fun x => ⟨x,ptMap_id _⟩
  · rw [show ptMap (𝟙 X) = id from funext fun _ => ptMap_id _]
    simp

lemma stalk_noeth (x : X.Pt) : IsNoetherianRing (stalk x) := by
  have := ns X
  obtain ⟨A,s,h,p,rfl⟩ := IsScheme.exists_chart x
  have := h.isNoetherianRing
  exact isNoetherianRing_of_ringEquiv (Localization.AtPrime p.asIdeal)
    (CommAlgCat.algEquivOfIso (h.stalkIso p)).symm.toRingEquiv

section
open IsLocalRing

variable (R T : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  [AddCommGroup T] [Module R T] [Module.Finite R T]

attribute [local instance] Module.quotientAnnihilator

private lemma length_local
    (h : ∀ p : Ideal R, p.IsPrime → Module.annihilator R T ≤ p → p = maximalIdeal R) :
    Module.length R T ≠ ⊤ := by
  cases subsingleton_or_nontrivial T
  · simp [Module.length_eq_zero]
  have hm : maximalIdeal R ∈ (Module.annihilator R T).minimalPrimes :=
    ⟨⟨inferInstance, le_maximalIdeal (Module.annihilator_eq_top_iff.not.mpr
      (not_subsingleton_iff_nontrivial.mpr inferInstance))⟩,
      fun p hp _ => (h p hp.1 hp.2).ge⟩
  have := quotient_artinian_of_mem_minimalPrimes_of_isLocalRing _ hm
  have := Module.Finite.of_restrictScalars_finite R (R ⧸ Module.annihilator R T) T
  rw [Module.length_eq_of_surjective (R := R ⧸ Module.annihilator R T)
    (S := R) Ideal.Quotient.mk_surjective]
  exact Module.length_ne_top

end

public lemma dim_finite (X : Space k) [FTSep X] : dim X ≠ ⊤ := (atlas X).dim_lt_top.ne
public lemma t0 (X : Space k) [FTSep X] : T0Space X.Pt := (atlas X).t0

lemma length_finite (hm : M.IsFinite) (h : ∀ y ∈ M.smallSupport, ¬ y < x) :
    M.stalkLength x ≠ ⊤ := by
  have := stalk_noeth x
  have := hm (stalkPoint x)
  apply length_local
  intro p hp hle
  let z : PrimeSpectrum (stalk x) := ⟨p,hp⟩
  have hz : z ∈ point (stalkPoint x) ⁻¹' M.smallSupport := by
    rw [hm.smallSupport, Module.support_eq_zeroLocus]
    exact hle
  have := t0 X
  have e : point (stalkPoint x) z = x :=
    (point_stalkPoint_le x z).eq_or_lt.resolve_right (h _ hz)
  have inj : Function.Injective (point (stalkPoint x)) := by
    intro a b he
    apply (ptSpec _).symm.injective
    apply (ofStalk_embedding x).injective
    simpa [ptMap_ofStalk] using he
  exact congrArg PrimeSpectrum.asIdeal (inj (e.trans (point_stalkPoint_closed x).symm))

lemma length_ses {a : M ⟶ N} {b : N ⟶ P} (hs : SEPair a b) (x : X.Pt) :
    N.stalkLength x = M.stalkLength x + P.stalkLength x := by
  have := skyAPI k
  have := SkyAPI.left x
  have h := hs.map (St x)
  exact Module.length_eq_add_of_exact ((St x).map a).hom ((St x).map b).hom
    ((ModuleCat.mono_iff_injective _).mp h.mono_f)
    ((ModuleCat.epi_iff_surjective _).mp h.epi_g)
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp h.shortExact.exact)

lemma finite_coeff (hm : High i M) : (Function.support (M.coeff i)).Finite := by
  have := t0 X
  obtain ⟨S,hs,e⟩ := (atlas X).finite_dense hm.finite.isClosed_smallSupport
  apply hs.subset
  intro x hx
  change M.coeff i x ≠ 0 at hx
  unfold QC.coeff at hx
  split at hx <;> [rename_i d; contradiction]
  have hz : x ∈ closure S := by
    rw [← e]
    by_contra h
    simp [QC.qLength, (length_zero hm.finite x).mpr h] at hx
  rw [← Set.biUnion_of_singleton S, hs.closure_biUnion] at hz
  obtain ⟨y,hy,le⟩ := Set.mem_iUnion₂.mp hz
  by_cases u : y = x
  · exact u ▸ hy
  have lt := iDim_lt (dim_finite X) ((pt_le_iff.mpr le).lt_of_ne u)
  have : iDim y ≤ i := hm.support (e.ge (subset_closure hy))
  omega

lemma length_ne_top (hm : High i M) (h : iDim x = i) : M.stalkLength x ≠ ⊤ :=
  length_finite hm.finite fun _ hy lt =>
    (iDim_lt (dim_finite X) lt).not_ge (h.symm ▸ hm.support hy)

lemma cycle_cl (hm : High i M) : cycle X i (cl _ M) = M.cycle i := by
  refine K0.lift_cl ⟨?_,?_⟩ hm
  · intro A B ha hb e
    ext x
    have eq : A.stalkLength x = B.stalkLength x :=
      ((St x).mapIso e).toLinearEquiv.length_eq
    rw [QC.cycle_apply_of_finite (finite_coeff ha),
      QC.cycle_apply_of_finite (finite_coeff hb)]
    simp [QC.coeff,QC.qLength,eq]
  · intro S hs ha hb hc
    ext x
    rw [Finsupp.add_apply,
      QC.cycle_apply_of_finite (finite_coeff ha), QC.cycle_apply_of_finite (finite_coeff hb),
      QC.cycle_apply_of_finite (finite_coeff hc)]
    unfold QC.coeff QC.qLength
    split
    · rename_i h
      rw [length_ses (.of hs),
        ENat.toNat_add (length_ne_top ha h) (length_ne_top hc h), Nat.cast_add]
    · rw [add_zero]

omit [FTSep X] in
public lemma support_closed {Y : Space k} {f : X ⟶ Y} (hf : ClosedImm f) :
    ((QC.push f).obj M).smallSupport = ptMap f '' M.smallSupport := by
  have := hf.affine.hasPush
  have : Mono f := hf.mono
  have := QC.isIso_pushCounit hf.affine M
  have eq := QC.smallSupport_iso (asIso (QC.pushCounit f M))
  rw [QC.smallSupport_pull] at eq
  rw [← eq, Set.image_preimage_eq_inter_range]
  symm
  apply Set.inter_eq_self_of_subset_left
  intro y
  induction y using Pt.inductionField with
  | point K z =>
    intro hz
    obtain ⟨B,φ,i,sq⟩ := hf.affine.exists_sq (ofPoint z)
    have := (QC.smallSupport_field _ _).mp hz
    have := (QC.bijective_pushMapAt sq hf.affine M).1.nontrivial
    have : Nontrivial B := Module.nontrivial B (M.obj (i.app (𝟙 B)))
    obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum B))
    refine ⟨ptMap i ((ptSpec _).symm p), ?_⟩
    rw [sq.pt_comm, ptMap_ofPoint]
    exact congrArg _ (Subsingleton.elim _ _)

public lemma red_closed (x : X.Pt) : ClosedImm (redPt x).ι :=
  closedImm_red isClosed_closure

omit [FTSep X] in
public lemma red_range (x : X.Pt) :
    Set.range (ptMap (redPt x).ι) = closure {x} :=
  range_red _

public lemma red_gen (x : X.Pt) :
    ∃ z, ptMap (redPt x).ι z = x ∧ ∀ w, z ≤ w := by
  obtain ⟨z,e⟩ := (red_range x).ge (subset_closure (Set.mem_singleton x))
  refine ⟨z,e,fun w => (red_closed x).pt.isInducing.specializes_iff.mp ?_⟩
  rw [e]
  exact pt_le_iff.mpr ((red_range x).le ⟨w,rfl⟩)

lemma residue_square (x : X.Pt) :
    ∃ a, IsPullback a (Spec.map (special x)) (redPt x).ι (ofStalk x) := by
  have hr := red_closed x
  have := hr.ftSep
  have := t0 X
  have := t0 (redPt x).space
  obtain ⟨z,e,hz⟩ := red_gen x
  let t : (redPt x).space (residue x) := ⟨residuePoint x, (mem_red_iff _).mpr (fun p => by
    rw [point_residuePoint]; exact subset_closure (Set.mem_singleton x))⟩
  have w : ofPoint t ≫ (redPt x).ι = Spec.map (special x) ≫ ofStalk x := by
    rw [← ofResidue_fac, ofPoint_comp]
    rfl
  refine ⟨_, isPullback_of_app w ?_ ?_⟩
  · intro A f g h _
    exact residue_ext (x := x) (congrArg (redPt x).ι.app h)
  intro A s y he
  have lo (p) : point s p ≤ z := by
    apply hr.pt.isInducing.specializes_iff.mp
    rw [e, ptMap_point, he, ← ptMap_point]
    exact ptMap_ofStalk_le ..
  obtain ⟨f,hf⟩ := (reduced_red _).residue_lift_of_isMin
    (show IsMin z from fun _ _ => hz _) s lo
  let g : residue x ⟶ A := residueMap _ _ _ e ≫ f
  have hg : (ofPoint t).app g = s := by
    apply app_injective (redPt x).ι
    change X.map (_ ≫ f) (residuePoint x) = _
    rw [X.map_comp, map_residueMap, ← hf]
    exact ((redPt x).ι.naturality _ _).symm
  refine ⟨g,hg,app_injective (ofStalk x) ?_⟩
  change (Spec.map (special x) ≫ ofStalk x).app g = _
  rw [← w, ← he]
  exact congrArg (redPt x).ι.app hg

lemma point_coh (x : X.Pt) : (pointSheaf x).CohOn (closure {x}) := by
  have hr := red_closed x
  have := hr.affine.hasPush
  refine ⟨QC.IsFinite.push ?_ hr.finiteMap, ?_⟩
  · intro A y; exact inferInstanceAs (Module.Finite A A)
  · rw [pointSheaf, support_closed hr, ← red_range]
    exact Set.image_subset_range ..

private lemma len_res {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) :
    Module.length A ((ModuleCat.restrictScalars f).obj (ModuleCat.of B B)) =
      Module.length B B := by
  let := f.toAlgebra
  exact Module.length_eq_of_surjective (S := A) (R := B) (M := B) hf

lemma point_length (x : X.Pt) : (pointSheaf x).stalkLength x = 1 := by
  have hr := red_closed x
  have := hr.affine.hasPush
  obtain ⟨a,sq⟩ := residue_square x
  change IsPullback _ _ _ (ofPoint (stalkPoint x)) at sq
  have := QC.isIso_pushEvMap hr.affine sq
  exact ((asIso (QC.pushEvMap sq)).app (QC.unit _)).toLinearEquiv.length_eq.trans
    ((len_res (special x).hom.toRingHom (special_surjective x)).trans
      (Module.length_eq_one (residue x) _))

public theorem lengthAPI (k : Type) [Field k] : GLengthAPI k where
  length_zero := length_zero
  length_ses := length_ses
  length_finite h := fun {_} => length_finite h
  point_coh := point_coh
  point_length := point_length
  finite_coeff := finite_coeff
  cycle_cl := cycle_cl
  dim_finite := dim_finite
  t0 := t0

end OAI.NumberTheory.Langlands.AG.G.Dev
