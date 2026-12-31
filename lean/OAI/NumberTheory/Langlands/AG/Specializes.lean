module

public import OAI.NumberTheory.Langlands.AG.DimAPI
public import OAI.NumberTheory.Langlands.AG.ValEnv
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OAI.NumberTheory.Langlands.AG.NoetherianDefs
import OAI.NumberTheory.Langlands.AG.ValEnv.Center
import OAI.NumberTheory.Langlands.AG.ValEnv.Extend
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.AG.StalkBasic
import Mathlib.RingTheory.Valuation.Integral

/-!
# Real-valued specialization

Specializations in charted spaces can be realized by real-valued fields.
-/

public section

namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory IsLocalRing Space TopologicalSpace

lemma closure_bridge {X : Type*} [TopologicalSpace X] [NoetherianSpace X] [QuasiSober X]
    {s : Set X} {x : X} (h : x ∈ closure s) :
    ∃ y ∈ closure s, y ⤳ x ∧ ∃ z ∈ s, y ⤳ z := by
  let I := irreducibleComponents s
  let S (i : I) : Set X := Subtype.val '' i.val
  have : Finite I := NoetherianSpace.finite_irreducibleComponents
  have hu : s ⊆ ⋃ i : I, S i := by
    intro y hy
    obtain ⟨i, hi, hm⟩ := sUnion_irreducibleComponents.symm.subset
      (Set.mem_univ (⟨y, hy⟩ : s))
    exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, _, hm, rfl⟩
  have h := closure_mono hu h
  rw [closure_iUnion_of_finite] at h
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
  have hs : S i ⊆ s := by rintro _ ⟨a, -, rfl⟩; exact a.property
  have hir : IsIrreducible (S i) := i.property.1.image _ continuous_subtype_val.continuousOn
  obtain ⟨z, hz⟩ := hir.nonempty
  have gen := hir.closure.isGenericPoint_genericPoint isClosed_closure
  exact ⟨_, closure_mono hs gen.mem,
    specializes_iff_mem_closure.mpr (gen.def.symm.subset hi), z, hs hz,
    specializes_iff_mem_closure.mpr (gen.def.symm.subset (subset_closure hz))⟩

lemma generalizing_bridge {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NoetherianSpace X] [QuasiSober X] [T0Space Y] {f : X → Y}
    (hc : Continuous f) (ho : IsOpenMap f) : GeneralizingMap f := by
  intro x y h
  obtain ⟨u, hu, hux, z, hz, huz⟩ := closure_bridge (ho.preimage_closure_subset_closure_preimage
    (show x ∈ f ⁻¹' closure {y} from specializes_iff_mem_closure.mp h))
  change f z = y at hz
  exact ⟨u, hux, ((hz ▸ huz.map hc : f u ⤳ y).antisymm
    (specializes_iff_mem_closure.mpr (hc.closure_preimage_subset _ hu))).eq⟩

section
variable {k : Type} [CommRing k] {X : Space k} [LocNoetherianScheme X]

private lemma stalk_noetherian (y : X.Pt) : IsNoetherianRing (stalk y) := by
  obtain ⟨R, u, hu, p, rfl⟩ := IsScheme.exists_chart y
  have : IsNoetherianRing (atAlg p) := IsLocalization.isNoetherianRing
    p.asIdeal.primeCompl (Localization.AtPrime _) hu.isNoetherianRing
  exact isNoetherianRing_of_ringEquiv _
    (CommAlgCat.algEquivOfIso (hu.stalkIso p).symm).toRingEquiv

set_option backward.isDefEq.respectTransparency.types false in
lemma specializes_real {x y : X.Pt} (h : x ⤳ y) :
    ∃ (A : ValEnv k) (u : X A.R), IsAlgClosed A.K ∧
      point u ⊥ = x ∧ point u (closedPoint _) = y := by
  obtain ⟨p, rfl⟩ := (range_stalkPoint y).symm.subset (show x ∈ Set.Iic y from h)
  let S := CommAlgCat.of k ((stalk y) ⧸ p.asIdeal)
  let l : stalk y ⟶ S := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k _)
  have surj : Function.Surjective l.hom.toRingHom := (Ideal.Quotient.mk_surjective (I := p.asIdeal))
  have hl := surj.isLocalHom
  have := IsLocalRing.of_surjective' _ surj
  have := stalk_noetherian y
  obtain ⟨A, f, hi, hf⟩ := ValEnv.center_noetherian S
  obtain ⟨B, ⟨e⟩, hB⟩ := A.extend_algClosed
  let j := l ≫ f ≫ e.r
  have hj : IsLocalHom j.hom.toRingHom :=
    ⟨fun _ h => hl.1 _ (hf.1 _ (e.isLocal_r.1 _ h))⟩
  refine ⟨B, X.map j (stalkPoint y), hB, ?_, (localHom_stalk_iff y j).mp hj⟩
  have : primeMap j ⊥ = p := PrimeSpectrum.ext (Ideal.ext fun x =>
    ((map_eq_zero_iff _ e.inj_r).trans (map_eq_zero_iff _ hi)).trans
      (Ideal.Quotient.eq_zero_iff_mem (I := p.asIdeal)))
  rw [point_map, this]

end

variable {k : Type} [Field k] {X Y : Space k}

lemma ValEnv.closed_perfect (A : ValEnv k) [IsAlgClosed A.K]
    (p : ℕ) [hp : Fact p.Prime] [CharP k p] : PerfectRing A.R p := by
  have : CharP A.R p := charP_of_injective_algebraMap (algebraMap k A.R).injective p
  refine ⟨frobenius_inj A.R p, fun x => ?_⟩
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap A.R A.K x) hp.out.pos
  have : IsIntegrallyClosed A.R := IsIntegrallyClosed.of_equiv
    (ValuationRing.equivInteger A.R A.K).symm
  have hi : IsIntegral A.R y := .of_pow hp.out.pos (hy.symm ▸ isIntegral_algebraMap)
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  exact ⟨z, A.inj ((map_pow (algebraMap A.R A.K) _ _).trans hy)⟩

lemma PerfectQP.specializes (hx : PerfectQP X) {x y : X.Pt} (h : x ⤳ y) :
    ∃ (A : ValEnv k) (u : X A.R), point u ⊥ = x ∧ point u (closedPoint _) = y := by
  obtain ⟨p, _, _, _, Y, _, ⟨e⟩⟩ := hx
  have : LocNoetherianScheme (Space.pt k) := (OpenImm.of_isIso (ptIso k).hom).locNoetherian
  have := (QP.finiteType Y).locallyFiniteType.locNoetherian
  let f := e.hom ≫ perfection.proj p Y
  have hf : PerfectEquiv p f :=
    (PerfectEquiv.of_isIso p e.hom).comp (.proj p _)
  obtain ⟨A, u, _, hu, hv⟩ := specializes_real (h.map (continuous_ptMap f))
  have := A.closed_perfect p
  obtain ⟨v, rfl⟩ := (hf A.R).2 u
  have hi := hf.isHomeomorph.injective
  exact ⟨A, v, hi ((ptMap_point ..).trans hu), hi ((ptMap_point ..).trans hv)⟩

variable [ChartDimAPI k]

lemma Charted.generalizing (hx : Charted X) (hy : Charted Y) {f : X ⟶ Y}
    (ho : IsOpenMap (ptMap f)) : GeneralizingMap (ptMap f) := by
  have := hx.noetherian
  have := hx.quasiSober
  have := hy.t0
  exact generalizing_bridge (continuous_ptMap f) ho

lemma Charted.specializes (hx : Charted X) {x y : X.Pt} (h : x ⤳ y) :
    ∃ (A : ValEnv k) (u : X A.R), point u ⊥ = x ∧ point u (closedPoint _) = y := by
  obtain ⟨U, f, hf, surj⟩ := hx.atlas
  have sm := hf.etale.smooth
  obtain ⟨b, rfl⟩ := surj y
  obtain ⟨a, ha, rfl⟩ :=
    hf.charted.generalizing hx (sm.flat.isOpenMap sm.locallyFinitePresentation) h
  obtain ⟨A, u, rfl, rfl⟩ := hf.domain.specializes ha
  exact ⟨A, f.app u, (ptMap_point ..).symm, (ptMap_point ..).symm⟩

end OAI.NumberTheory.Langlands.AG
