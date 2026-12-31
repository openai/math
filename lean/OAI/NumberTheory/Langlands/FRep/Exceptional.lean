module

public import OAI.NumberTheory.Langlands.AwayWeightsPurity
public import OAI.NumberTheory.Langlands.PNT.PNTDensity
import Mathlib.Topology.Algebra.ClopenNhdofOne
import OAI.NumberTheory.Langlands.CoefficientComparison
import OAI.NumberTheory.Langlands.FRep.Char
import OAI.NumberTheory.Langlands.FRep.ContinuousOpen
import OAI.NumberTheory.Langlands.FRep.FRepRestriction
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.TateBasic

/-!
# The finite-image and self-duality assertions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open Langlands

set_option autoImplicit false

open _root_.Filter Set

section

variable {k G : Type} [Field k] [CharZero k]
    [TopologicalSpace k] [T1Space k]
    [Group G] [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [IsTopologicalGroup G] {X : FRep k G}

theorem finite_image_of_char (hc : Continuous X.char) (hs : X.Semisimple)
    (hf : (range X.char).Finite) : (range X.ρ).Finite := by
  have ho := ((hf.sdiff (t := {X.char 1})).isClosed.preimage hc).isOpen_compl
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho
    (fun h => h.2 rfl)
  let H : Subgroup G := N.toSubgroup
  let T := trivial k H X
  have he : (X.comp H.subtype).Iso T := by
    refine ((hs.res_normal H).iso_iff_char_eq (show T.Semisimple from semisimple_trivial k H X)).mpr ?_
    ext g
    have h : X.char g = X.char 1 := by
      by_contra h
      exact @hN g.val g.property ⟨mem_range_self _,h⟩
    rw [char_comp, show H.subtype g = g from rfl, h, show T.char g = T.char 1 from rfl,
      char_one_group, char_one_group]
    rfl
  have hk : X.OpenKer := by
    refine openKer_iff_eventually.mpr ?_
    filter_upwards [N.isOpen.mem_nhds (N.one_mem)] with g hg
    obtain ⟨e⟩ := he
    ext x
    apply e.injective
    change e.toIntertwiningMap ((X.comp H.subtype).ρ ⟨g,hg⟩ x) = _
    rw [e.toIntertwiningMap.isIntertwining]
    rfl
  simpa using hk.finite_image isCompact_univ

end

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
    {E : IntermediateField ℚ (AlgClosure ℚ)}

theorem IntegralBound.finite_image_zero [PNT.FrobeniusDensity] (h : X.IntegralBound ι E 0)
    (hx : X.TraceOK) : (range X.ρ).Finite := by
  refine finite_image_of_char hx.isContinuous.continuous_char hx.semisimple ?_
  obtain ⟨hE, -, C, -, h⟩ := h
  let : NumberField E := ⟨⟩
  let f := ι.comp E.val.toRingHom
  have hf := (NumberField.Embeddings.finite_of_norm_le E ℂ C).image f
  refine hf.subset (range_subset_iff.mpr fun g => ?_)
  apply closure_minimal ?_ (hf.isClosed.preimage hx.isContinuous.continuous_char)
    (PNT.FrobeniusDensity.dense_arithmetic h g)
  rintro _ ⟨v,⟨t,ht,e,i,b⟩,s,rfl⟩
  rw [Real.rpow_zero, mul_one] at b
  rw [mem_preimage, X.char_conj]
  refine ⟨⟨t,ht⟩, ⟨?_, ?_⟩, e.symm⟩
  · exact (isIntegral_algHom_iff (E.val.restrictScalars ℤ) E.val.injective (x := (⟨t,ht⟩ : E))).mp i
  · intro σ
    exact ((allNormLe_map_iff σ).mpr ((allNormLe_map_iff E.val (x := (⟨t,ht⟩ : E))).mp b)).norm_le

open scoped ComplexConjugate

theorem conj_frob_trace (σ : QpBar p →+* ℂ) {v : FinPlace F} {r : ℝ}
    (hr : 0 < r) (h : ∀ x ∈ X.aFrobRoots v, HasAllNorm x r) :
    conj (σ (X.aFrobTrace v)) = (r:ℂ)^2 * σ (X.dual.aFrobTrace v) := by
  rw [aFrobTrace, aFrobTrace, ← X.sum_roots, ← X.dual.sum_roots, roots_dual]
  unfold aFrobRoots at h
  generalize X.roots v.aFrob = s at *
  induction s using Multiset.induction with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.sum_cons, map_add, map_add,
      ih (fun x hx => h x (by simp [hx])),
      Multiset.map_cons, Multiset.sum_cons, map_add, mul_add, add_left_inj,
      map_inv₀, ← div_eq_mul_inv]
    have e := ((h x (by simp)).map σ).norm
    rw [eq_div_iff (norm_pos_iff.mp (e.symm ▸ hr)), mul_comm, Complex.mul_conj', e]

class WeightCyclo : Prop where
  frob {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime] (w : ℤ)
    {v : FinPlace F} : v.p.val ≠ p → cycloPow F p w v.aFrob = v.q ^ w
  inertia {p : ℕ} [Fact p.Prime] {X : FRep (QpBar p) (AbsGal ℚ)} :
    X.BigGoodPrime p → ∃ g, X.ρ g = 1 ∧ ∃ n : ℕ, 1 < n ∧ ∀ w, cycloPow ℚ p w g = n ^ w

theorem GoodWeight.real [WeightCyclo] [PNT.FrobeniusDensity] {w : ℤ}
    (h : X.GoodWeight w) (hx : X.TraceOK) (t : X.TraceField ι E)
    (he : NumberField.IsTotallyReal E) : X.Iso (X.dual.tate w) := by
  have ag : ∀ᶠ v in degreeOne F, X.aFrobTrace v = (X.dual.tate w).aFrobTrace v := by
    unfold GoodWeight at h
    obtain ⟨σ⟩ := exists_padic_complex_equiv p
    filter_upwards [t,h.degreeOne,eventually_degreeOne,
      (FinPlace.tendsto_q_cofinite.eventually (eventually_gt_atTop p)).degreeOne] with v hv hw hq hp
    obtain ⟨x,hx,e⟩ := hv
    let φ := (σ.toRingHom.comp ι).comp E.val.toRingHom
    have fix : conj (σ.toRingHom (X.aFrobTrace v)) = σ.toRingHom (X.aFrobTrace v) := by
      rw [e]
      exact DFunLike.congr_fun (NumberField.IsTotallyReal.complexEmbedding_isReal φ) ⟨x,hx⟩
    have pos : 0 < (v.q : ℝ) := by exact_mod_cast v.q_pos
    apply σ.toRingHom.injective
    have rr : ((v.q:ℝ) ^ ((w:ℝ) / 2)) ^ 2 = (v.q:ℝ) ^ w := by
      rw [sq, ← Real.rpow_add pos, add_halves, Real.rpow_intCast]
    rw [← fix, conj_frob_trace σ.toRingHom (by positivity) hw,
      ← Complex.ofReal_pow, rr, Complex.ofReal_zpow, Complex.ofReal_natCast,
      aFrobTrace, aFrobTrace, tate, char_twist, WeightCyclo.frob _ (by omega),
      map_mul, map_zpow₀, map_natCast]
  have hs : (X.dual.tate w).Semisimple := hx.semisimple.dual.twist _
  refine (hx.semisimple.iso_iff_char_eq hs).mpr
    (Continuous.ext_on (PNT.FrobeniusDensity.dense_arithmetic ag)
      hx.isContinuous.continuous_char (hx.isContinuous.dual.tate w).continuous_char ?_)
  rintro _ ⟨v,hv,g,rfl⟩
  rw [char_conj, char_conj]
  exact hv

end OAI.NumberTheory.Langlands.FRep
