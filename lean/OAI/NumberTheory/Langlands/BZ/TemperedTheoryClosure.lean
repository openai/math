module

public import OAI.NumberTheory.Langlands.BZ.TemperedTheory
import OAI.NumberTheory.Langlands.BZ.ConeSum
import OAI.NumberTheory.Langlands.BZ.ShellTail
import OAI.NumberTheory.Langlands.BZ.StringClosure
import OAI.NumberTheory.Langlands.BZ.SlopeTests
import OAI.NumberTheory.Langlands.BZ.SquareUnitary
import OAI.NumberTheory.Langlands.BZ.Cuts
import OAI.NumberTheory.Langlands.BZ.ExponentBasic
import OAI.NumberTheory.Langlands.BZ.ProductDual
import OAI.NumberTheory.Langlands.BZ.Central
import OAI.NumberTheory.Langlands.SmRep.UnitaryBasic
import OAI.NumberTheory.Langlands.BZ.OccursBasic

/-!
# Closure for TemperedTheory

Translate the L^p estimates to conditions on proper cuts. At p=2
these are strict positivity of left-hand excess; requiring all p>2
amounts to nonnegativity. Semistability describes both through
classification (`SlopeTests`); conclude by unitarity of induction.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open Langlands

open _root_.MeasureTheory Irr Filter _root_.Topology

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {n : ℕ} {π : SmRep (MGL n K)}

private def size (x : Irr K) := ‖(x.central (uniformizer K) : ℂ)‖

private def test (p : ℝ) (x y : Irr K) : Prop :=
  (cost K x.rank y.rank * size x) ^ p < cost K x.rank y.rank ^ 2

private def Proper (z : Irr K) (P : Irr K → Irr K → Prop) : Prop :=
  ∀ x y, (x,y) ∈ z.cuts → 0 < x.rank → 0 < y.rank → P x y

private lemma size_pos (x : Irr K) : 0 < size x := norm_pos_iff.mpr (Units.ne_zero _)

private lemma test_two (x y : Irr K) : test 2 x y ↔ 0 < x.excess 0 := by
  have hc := cost_pos K x.rank y.rank
  rw [test,Real.rpow_two, sq_lt_sq₀ (mul_nonneg hc.le (size_pos x).le) hc.le,
    mul_lt_iff_lt_one_right hc,size,norm_central_unif,excess,sub_zero,
    ← Real.rpow_zero (resCard K : ℝ),
    Real.rpow_lt_rpow_left_iff (by exact_mod_cast one_lt_resCard K), neg_lt_zero]

private lemma test_plus {x y : Irr K} (r : 0 < x.rank) (s : 0 < y.rank) :
    (∀ p > 2, test p x y) ↔ 0 ≤ x.excess 0 := by
  have hc := cost_pos K x.rank y.rank
  have hd := mul_pos hc (size_pos x)
  have e : cost K x.rank y.rank * size x ≤ cost K x.rank y.rank ↔ 0 ≤ x.excess 0 := by
    rw [mul_le_iff_le_one_right hc,size,norm_central_unif,excess,sub_zero,
      ← Real.rpow_zero (resCard K : ℝ),
      Real.rpow_le_rpow_left_iff (by exact_mod_cast one_lt_resCard K), neg_nonpos]
  rw [← e]
  constructor
  · intro h
    apply (sq_le_sq₀ hd.le hc.le).mp
    rw [← Real.rpow_two]
    have ht : Continuous (fun p : ℝ => (cost K x.rank y.rank * size x) ^ p) :=
      continuous_const.rpow continuous_id' (fun _ => Or.inl hd.ne')
    apply le_of_tendsto (ht.continuousAt.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 2)))
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact le_of_lt (h p hp)
  · intro h p hp
    rw [test, ← Real.rpow_two]
    exact lt_of_le_of_lt (Real.rpow_le_rpow hd.le h (by linarith))
      (Real.rpow_lt_rpow_of_exponent_gt hc (cost_lt K r s) hp)

omit [IsUltrametricDist K] in
private lemma center_iff (i : π.Irred) :
    (BZ.central π).IsUnitary ↔ (ofRep π).excess 0 = 0 := by
  rw [← central_ofRep i, central_unitary_iff]
  rcases (ofRep π).rank.eq_zero_or_pos with h|h
  · rw [eq_one_of_rank_zero h, slope_one, excess_one]
  · exact (excess_zero h).symm

section

variable [LengthTheory K] [PairTheory K]

private lemma compact (i : π.Irred) : CompactCoefficients π ↔ Cuspidal π := by
  refine ⟨fun k => ?_, Cuspidal.compact⟩
  rw [← (isIso_ofRep i).bz_cuspidal_iff]
  by_contra h
  obtain ⟨x,y,m,r,s⟩ := not_cuspidal_iff.mp h
  exact k.no_eigen (rank_cuts m) r s (hasCentral_of_irred i) (Units.ne_zero _)
    (spectral_eigen (rank_cuts m) i _ m rfl)

private lemma criterion [MeasurableSpace K] [BorelSpace K] (i : π.Irred)
    (μ : Measure (MGL n K)) [μ.IsHaarMeasure]
    (u : (BZ.central π).IsUnitary) {p : ℝ} (hp : 1 ≤ p) :
    HasLpCoefficients π μ p ↔ Proper (ofRep π) (test p) := by
  constructor
  · intro h x y m r s
    exact h.eigen_lt (rank_cuts m) r s (hasCentral_of_irred i) u
      (spectral_eigen (rank_cuts m) i _ m rfl)
  intro t
  refine RayBounds.hasLp ?_ hp (hasCentral_of_irred i) u μ
  intro a b h r s
  let z := uniformizer K
  let g := scalarLeft a b z
  let c := (deltaHalf g : ℂ)
  obtain ⟨P,hP,e,w⟩ := spectral_test h i z c (fun z' => ‖z'‖ ^ p < cost K a b ^ 2) (by
    rintro x y m rfl rfl
    rw [norm_mul]
    exact t x y m r s)
  refine ⟨P,hP.ne_zero,fun v => ?_,w⟩
  rw [ray_apply,jacquetProj_aeval_raw]
  change Polynomial.aeval (c • (jacquet _ _ h π).ρ (MGL.scalar _ z, 1)) P _ = 0
  rw [e]; rfl

end

private lemma to_semi [PairTheory K] (z : Irr K) (e : z.excess 0 = 0)
    (h : Proper z (fun x _ => 0 ≤ x.excess 0)) : z.Semi 0 := by
  refine ⟨?_,e⟩
  rintro ⟨x,y⟩ m
  change 0 ≤ x.excess 0
  rcases x.rank.eq_zero_or_pos with r|r
  · rw [eq_one_of_rank_zero r,excess_one]
  rcases y.rank.eq_zero_or_pos with s|s
  · rw [(left_of_mem_cuts m s).1,e]
  exact h x y m r s

section

variable [StringTheory K] [MeasurableSpace K] [BorelSpace K]

private lemma tempered (i : π.Irred) (μ : Measure (MGL n K)) [μ.IsHaarMeasure] :
    (ofRep π).Tempered ↔
    (BZ.central π).IsUnitary ∧ ∀ p > 2, HasLpCoefficients π μ p := by
  rw [Tempered, ← semi_iff]
  constructor
  · intro h
    have u := (center_iff i).mpr h.2
    refine ⟨u,fun p hp => (criterion i μ u (by linarith)).mpr ?_⟩
    intro x y m r s
    exact (test_plus r s).mpr (h.1 _ m) p hp
  · rintro ⟨u,h⟩
    refine to_semi _ ((center_iff i).mp u) (fun x y m r s => ?_)
    exact (test_plus r s).mp fun p hp => (criterion i μ u (by linarith)).mp (h p hp) x y m r s

private lemma square (hn : 0 < n) (i : π.Irred) (μ : Measure (MGL n K)) [μ.IsHaarMeasure] :
    ((BZ.central π).IsUnitary ∧ HasLpCoefficients π μ 2) ↔
      ∃ s : Seg K, s.exp = 0 ∧ ofRep π = s.st := by
  rw [← square_test (ofRep π) hn]
  constructor
  · rintro ⟨u,h⟩
    have k : Proper (ofRep π) (fun x _ => 0 < x.excess 0) :=
      fun x y m r s => (test_two x y).mp ((criterion i μ u (by norm_num)).mp h x y m r s)
    exact ⟨to_semi _ ((center_iff i).mp u) (fun x y m r s => (k x y m r s).le), k⟩
  · rintro ⟨h,k⟩
    have u := (center_iff i).mpr h.2
    exact ⟨u,(criterion i μ u (by norm_num)).mpr (fun x y m r s =>
      (test_two _ _).mpr (k x y m r s))⟩

end

private lemma unitary [StringTheory K] (i : π.Irred) (ht : (ofRep π).Tempered) :
    π.Unitarizable := by
  borelize K
  have block (s : Seg K) (e : s.exp = 0) : s.st.rep.Unitarizable := by
    obtain ⟨u,h⟩ := (square s.pos s.st.irred Measure.haar).mpr ⟨s,e,ofRep_rep _⟩
    exact h.unitarizable _ s.st.irred u
  obtain ⟨l,z,h⟩ := ((semi_iff _ 0).mpr ht).exists_packet
  obtain ⟨j,e⟩ := constituents_eq_singleton.mp h
  have hu := (isIso_ofRep j).unitarizable_iff.mpr (unitarizable_induce _ (by
    intro x hx
    obtain ⟨s,m,rfl⟩ := List.mem_map.mp hx
    exact block s (z s m)))
  change (ofRep _).rep.Unitarizable at hu
  rw [e] at hu
  exact (isIso_ofRep i).unitarizable_iff.mp hu

public theorem temperedTheory : AllTemperedTheory := by
  intro K _
  let := stringTheory K
  exact {
    compact_iff := compact
    tempered_unitary := unitary
    tempered_iff := tempered
    square_iff := fun hn _ i => square hn i }

end OAI.NumberTheory.Langlands.BZ
