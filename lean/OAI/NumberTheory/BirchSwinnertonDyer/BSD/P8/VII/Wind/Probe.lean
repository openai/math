module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Wind.Thin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Center
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SquareZero
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.RingTheory.Valuation.Discrete.RankOne
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Module.Completion


noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Wind

open BSDSpec.P8.VII Polynomial

@[expose] public section

open IsLocalRing

section

open UniformSpace IsDedekindDomain HeightOneSpectrum
open scoped WithZero

variable {S : Type} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]

open Valued.toNormedField

private lemma fraction :
    ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K)
      (i : S →+* LocalInt K), Function.Bijective i := by
  let K := FractionRing S
  let v := IsDiscreteValuationRing.maximalIdeal S
  let : Valued K ℤᵐ⁰ := adicValued v
  let : (Valued.v : Valuation K ℤᵐ⁰).RankOne :=
    Valuation.IsRankOneDiscrete.rankOne (v.valuation K) (e := 2) (by norm_num)
  let := Valued.toNontriviallyNormedField K ℤᵐ⁰
  have : IsUltrametricDist K := by infer_instance
  refine ⟨K, inferInstance, this, (algebraMap S K).codRestrict (localSubring K) (fun x =>
    norm_le_one_iff.mpr (v.valuation_le_one x)), ?_, ?_⟩
  · intro x y h
    exact IsFractionRing.injective S K (congrArg Subtype.val h)
  · intro x
    obtain ⟨a, ha⟩ := IsDiscreteValuationRing.exists_lift_of_le_one (A := S)
      (norm_le_one_iff.mp (show ‖(x : K)‖ ≤ 1 from x.property))
    exact ⟨a, Subtype.ext ha⟩

/-- Complete the fraction field of a DVR; uniformizer and residue field
are preserved. -/
private lemma complete {p : ℕ} (h : Exact p S) :
    ∃ (F : Type) (_ : NontriviallyNormedField F) (_ : IsUltrametricDist F)
      (_ : CompleteSpace F) (j : S →+* LocalInt F), Exact p (LocalInt F) ∧
        IsLocalHom j ∧ Function.Surjective ((residue _).comp j) := by
  obtain ⟨K, _, _, i, hi⟩ := fraction (S := S)
  let F := Completion K
  let : NontriviallyNormedField F := {
    (inferInstance : NormedField F) with
    non_trivial := by
      obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm K
      exact ⟨(x : Completion K), (Completion.norm_coe x).symm ▸ hx⟩ }
  have : IsUltrametricDist F := by
    change IsUltrametricDist (Completion K)
    constructor
    intro x y z
    refine Completion.induction_on₃ x y z (isClosed_le (by fun_prop) (by fun_prop)) ?_
    intro x y z
    simpa using IsUltrametricDist.dist_triangle_max x y z
  let m : LocalInt K →+* LocalInt F := LocalInt.map Completion.coeRingHom Completion.norm_coe
  have hm : Function.Injective m := fun _ _ h =>
    Subtype.ext (Completion.coeRingHom.injective (congrArg Subtype.val h))
  have := IsLocalHom.of_surjective i hi.surjective
  let j := m.comp i
  have : IsLocalHom j := by unfold j m; infer_instance
  have pn : (p : LocalInt F) ≠ 0 := by
    rw [← map_natCast j, ← map_zero j]
    exact (hm.comp hi.injective).ne h.1
  have pm : (p : LocalInt F) ∈ maximalIdeal (LocalInt F) := by
    rw [← map_natCast j]
    change ¬ IsUnit (j _)
    rw [isUnit_map_iff]
    change _ ∈ maximalIdeal S
    rw [h.2]
    exact Ideal.mem_span_singleton_self _
  have pu := LocalInt.mem_maximalIdeal_iff.mp pm
  have approx (x : LocalInt F) : ∃ a : S, ‖x - j a‖ < ‖(p : LocalInt F)‖ := by
    obtain ⟨y, hy⟩ := Completion.denseRange_coe.exists_dist_lt (x : F) (norm_pos_iff.mpr pn)
    have unit : ‖y‖ ≤ 1 := by
      rw [← Completion.norm_coe, ← dist_zero_left]
      exact (IsUltrametricDist.dist_triangle_max _ (x : F) _).trans
        (max_le (by rw [dist_zero_left]; exact x.property) ((hy.trans pu).le))
    obtain ⟨a, ha⟩ := hi.surjective ⟨y, unit⟩
    use a
    rw [show j a = m _ from congrArg m ha]
    rw [dist_eq_norm] at hy
    exact hy
  refine ⟨F, inferInstance, inferInstance, inferInstance, j,
    ⟨pn, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr pm)⟩, this, ?_⟩
  · intro x hx
    obtain ⟨a, ha⟩ := approx x
    have hm : j a ∈ maximalIdeal _ := by
      have hh := LocalInt.mem_maximalIdeal_iff.mpr (ha.trans pu)
      simpa using (maximalIdeal (LocalInt F)).sub_mem hx hh
    have : a ∈ maximalIdeal S := fun u => hm (u.map j)
    rw [h.2, Ideal.mem_span_singleton] at this
    have hd := map_dvd j this
    rw [map_natCast] at hd
    rw [Ideal.mem_span_singleton, ← sub_add_cancel x (j a)]
    exact dvd_add (LocalInt.dvd_iff.mpr ha.le) hd
  · intro z
    obtain ⟨x, rfl⟩ := residue_surjective z
    obtain ⟨a, ha⟩ := approx x
    exact ⟨a, (LocalInt.residue_eq.mpr (ha.trans pu)).symm⟩

end

open BSD.Common AlgebraicGeometry CategoryTheory

section

variable {R : Type} [CommRing R]

/-- All deformations at this residue field point come from deformations of
its field (property we'll use at generic points of the special fiber). -/
def Top (p : ℕ) (X : Sch R) {k : Type} [Field k] {a : R →+* k} (η : X.pt a) : Prop :=
  ∀ {T : Type} [CommRing T] [IsLocalRing T], (p : T) = 0 →
  ∀ {b : R →+* T} (y : X.pt b) (π : T →+* k) [IsLocalHom π] (h : π.comp b = a),
    X.map π h y = η →
      ∃ (d : k →+* T) (w : d.comp a = b), π.comp d = .id k ∧ X.map d w η = y

variable {X : Sch R} (c : X.AffChart) (m : Ideal c.S) [m.IsPrime]

local notation "S" => Localization.AtPrime m
local notation "i" => algebraMap c.S (Localization.AtPrime m)

/-- A deformation factors through the special fiber stalk, a field. -/
private lemma high {p : ℕ} (hp : Exact p S)
    {k : Type} [Field k] (q : S →+* k) (hs : Function.Surjective q)
    {a : R →+* k} (ha : (q.comp i).comp c.a = a) :
    Top p X (X.map _ ha c.pt) := by
  intro T _ _ ht b y π _ h hy
  obtain ⟨g, w, rfl⟩ := c.exists_lift ((c.contains_map_local_iff y π h).mp
    (by rw [hy]; exact c.contains_map_pt _ _))
  rw [X.map_map] at hy
  have e := c.map_inj hy
  have u (r : m.primeCompl) : IsUnit (g r) := by
    rw [← isUnit_map_iff π, ← RingHom.comp_apply, e]
    exact (IsLocalization.map_units S r).map q
  let l : S →+* T := IsLocalization.lift u
  have le : l.comp i = g := RingHom.ext (IsLocalization.lift_eq _)
  have qe : π.comp l = q := IsLocalization.ringHom_ext m.primeCompl (by
    rw [RingHom.comp_assoc, le, e])
  have ker : RingHom.ker q ≤ RingHom.ker l := by
    intro x hx
    have : x ∈ maximalIdeal S := fun hu => (hu.map q).ne_zero hx
    rw [hp.2] at this
    refine ((Ideal.span_singleton_le_iff_mem (RingHom.ker l)).mpr ?_) this
    rw [RingHom.mem_ker, map_natCast, ht]
  let d := q.liftOfSurjective hs ⟨l, ker⟩
  have dq : d.comp q = l := q.liftOfSurjective_comp hs _
  have e : d.comp (q.comp i) = g := by rw [← RingHom.comp_assoc, dq, le]
  have da : d.comp a = b := by rw [← ha, ← RingHom.comp_assoc, e, w]
  exact ⟨d, da, (RingHom.cancel_right hs).mp
    (by rw [RingHom.comp_assoc, dq, qe, RingHom.id_comp]), X.map_map_eq e c.pt⟩

end

section

open Neron

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

private lemma local_of_exact {S : Type} [CommRing S] [IsLocalRing S]
    {p : ℕ} (hR : Exact p R) (hS : Exact p S) (j : R →+* S) :
    IsLocalHom j := by
  constructor
  intro x hx
  by_contra hf
  have hm : x ∈ maximalIdeal R := hf
  rw [hR.2, Ideal.mem_span_singleton] at hm
  have hm' : j x ∈ maximalIdeal S := by
    rw [hS.2, Ideal.mem_span_singleton, ← map_natCast j]
    exact map_dvd j hm
  exact hm' hx

/-- Reduction of a point with values in a local extension. -/
def face (X : Sch R) {S : Type} [CommRing S] [IsLocalRing S] {j : R →+* S}
    [IsLocalHom j] (x : X.pt j) :
    X.pt ((ResidueField.map j).comp (residue R)) :=
  X.map (residue S) (RingHom.ext fun _ => (ResidueField.map_residue j _).symm) x

/-- A generic point of the special fiber, in any requested nonempty open,
via a test section over a complete DVR preserving the uniformizer. -/
lemma probe {p : ℕ} (h : Exact p R) (X : Sch R) [Smooth X.scheme.hom]
    (U : (X.bc (residue R)).scheme.left.Opens)
    (hU : (U : Set (X.bc (residue R)).scheme.left).Nonempty) :
    ∃ (F : Type) (_ : NontriviallyNormedField F) (_ : IsUltrametricDist F)
      (_ : CompleteSpace F)
      (j : R →+* LocalInt F) (_ : IsLocalHom j) (x : X.pt j),
        Exact p (LocalInt F) ∧ Top p X (face X x) ∧
          (X.bc (residue R)).support (f := ResidueField.map j) (face X x) ∈ U := by
  have hcl : IsClosedImmersion (X.bcProj (residue R)) := by
    refine MorphismProperty.of_isPullback (X.isPullback_bc _).flip ?_
    exact IsClosedImmersion.spec_of_surjective _ residue_surjective
  obtain ⟨V, hV, e⟩ := (X.bcProj (residue R)).isClosedEmbedding.isInducing.isOpen_iff.mp U.isOpen
  obtain ⟨z, hz⟩ := hU
  obtain ⟨K, _, a, y, rfl⟩ := Sch.exists_support_field z
  rw [← e, Set.mem_preimage, Sch.support_bc] at hz
  obtain ⟨c, hc, hc'⟩ := Sch.exists_affChart_le (V := ⟨V, hV⟩) hz
  let := c.a.toAlgebra
  have : Algebra.Smooth R c.S := c.smooth
  obtain ⟨f, w, -⟩ := c.exists_lift ((c.contains_iff _).mpr hc)
  have hπ : residue R (uniformizer R) = 0 :=
    (residue_eq_zero_iff _).mpr (irreducible_uniformizer R).not_isUnit
  have not_top : Ideal.span {varpi R c.S} ≠ ⊤ := by
    intro ht
    have unit := (Ideal.span_singleton_eq_top.mp ht).map f
    change IsUnit ((f.comp c.a) (uniformizer R)) at unit
    rw [w, RingHom.comp_apply, hπ, map_zero] at unit
    exact unit.ne_zero rfl
  obtain ⟨⟨m, hm⟩⟩ := Ideal.nonempty_minimalPrimes not_top
  change IsCenter R m at hm
  have := hm.prime
  let S := Localization.AtPrime m
  have : IsDomain S := domain_at R m
  have : IsDiscreteValuationRing S := hm.dvr_at
  have assoc : Associated (varpi R S) (p : S) := by
    rw [← map_natCast (algebraMap R S)]
    apply Associated.map
    rw [← Ideal.span_singleton_eq_span_singleton, ← h.2,
      (irreducible_uniformizer R).maximalIdeal_eq]
  have hS : Exact p S := ⟨assoc.ne_zero_iff.mp hm.prime_at.ne_zero,
    hm.maximal_at.trans (Ideal.span_singleton_eq_span_singleton.mpr assoc)⟩
  obtain ⟨F, _, _, _, j, hF, _, hs⟩ := complete hS
  let g := j.comp (algebraMap c.S S)
  have := local_of_exact h hF (g.comp c.a)
  refine ⟨F, inferInstance, inferInstance, inferInstance, _, this,
    X.map g rfl c.pt, hF, ?_, ?_⟩
  · rw [face, X.map_map]
    exact high c m hS _ hs _
  · change _ ∈ (U : Set (X.bc (residue R)).scheme.left)
    rw [← e, Set.mem_preimage, Sch.support_bc, face, X.map_map]
    exact hc' ((c.contains_iff _).mp (c.contains_map_pt _ _))

end

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Wind
