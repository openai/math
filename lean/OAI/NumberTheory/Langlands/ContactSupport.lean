module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeOverlap
public import Mathlib.MeasureTheory.Measure.Support
import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.Profile.InteractionLemmas

/-!
# Detecting contact support from tangent overlaps

Given splitting, tangent overlaps detect the stabilizer. By windowing,
if they are positive, the interaction is positive at some element of
contact support and conversely. This identifies the support.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Filter Function Topology Set TimeGroup
open scoped ENNReal Pointwise

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {μ : Measure (TimeGroup G)}

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
lemma Profile.fee_pos {A : Profile G} (hA : Continuous A) :
    0 < A.fee μ ↔ ∃ z ∈ μ.support, 0 < A z := by
  constructor
  · intro h
    by_contra! hn
    have : A.fee μ = 0 := by
      refine (lintegral_eq_zero_iff A.measurable.ennreal_ofReal).mpr ?_
      filter_upwards [Measure.support_mem_ae] with z hz
      exact ENNReal.ofReal_eq_zero.mpr (hn _ hz)
    exact h.ne' this
  · rintro ⟨z,hz,ha⟩
    by_contra! hn
    have he := (lintegral_eq_zero_iff A.measurable.ennreal_ofReal).mp (le_zero_iff.mp hn)
    have h0 : μ {x | 0 < A x} = 0 := by simpa [EventuallyEq,ae_iff] using he
    exact ((Measure.mem_support_iff_forall z).mp hz _ ((hA.tendsto z) (Ioi_mem_nhds ha))).ne' h0

namespace ArithmeticIntersections.Arith.Place.Eval

open FundamentalCurve.Contact

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {T : Tape P L}
  [RankQuotients.{0}] [EvalRank] [ChamberGrade]
  {v : Place R} {e : v.Eval} {s : Specialization v} [s.Good]
  {l : T.Label G}
  {A B : Profile G} {d w : ℝ}

lemma d_pos_iff (h : OverlapLaw μ T.mult (e.tapeOverlap s l)) (hm : 0 < T.mult)
    (hd : Disjoint (support A) (support B)) (hw : A.mass + B.mass ≤ w)
    (hh : Tendsto (fun u => e.tapeOverlap s l w u A B / u) (𝓝[>] 0) (𝓝 d)) :
    0 < d ↔ ∃ z ∈ μ.support, 0 < A.interaction B z := by
  have hp := ENNReal.ofReal_pos.mpr hm
  change 0 < d ↔ ∃ z ∈ μ.support, 0 < (A.crossing B) z
  have hx (x : ℝ≥0∞) : 0 < ENNReal.ofReal T.mult * x ↔ 0 < x := by
    simp [pos_iff_ne_zero,hp.ne']
  rw [← Profile.fee_pos (A.continuous_crossing B),
    ← hx,
    ← h.length hd hw, lt_iSup_iff]
  simp_rw [lt_iSup_iff, ENNReal.ofReal_pos]
  constructor
  · intro hd
    obtain ⟨u,h1,h2⟩ := ((hh.eventually (lt_mem_nhds hd)).and self_mem_nhdsWithin).exists
    exact ⟨u,le_of_lt h2,(div_pos_iff_of_pos_right h2).mp h1⟩
  · rintro ⟨t,ht,h⟩
    by_contra! hn
    exact h.not_ge ((e.overlap_le_of_deriv _ _ _ _ _ hh ht).trans
      (mul_nonpos_of_nonneg_of_nonpos ht hn))

end ArithmeticIntersections.Arith.Place.Eval

namespace FundamentalCurve.Contact

variable [T2Space G]

private lemma probe (z : TimeGroup G) {U} (hU : U ∈ 𝓝 z) :
    ∃ A : Profile G, 0 < A.mass ∧
      (tsupport A)⁻¹ * tsupport (A.right z) ⊆ U ∧
      0 < A.interaction (A.right z) z := by
  have h : Continuous (fun p : TimeGroup G × TimeGroup G => p.1⁻¹ * (p.2 * z)) := by fun_prop
  have ht := h.tendsto (1,1)
  simp only [inv_one,one_mul] at ht
  obtain ⟨V,hV,W,hW,hs⟩ := mem_nhds_prod_iff.mp (ht hU)
  obtain ⟨K,⟨h1,hK⟩,hK'⟩ := (compact_basis_nhds _).mem_iff.mp (inter_mem hV hW)
  have hp : 0 < kappa G K := (isOpen_interior.measure_pos _ ⟨_,mem_interior_iff_mem_nhds.mpr h1⟩).trans_le
    (measure_mono interior_subset)
  let A := Profile.strip hK.measurableSet hK.closure 1
  have ha : tsupport A ⊆ K :=
    closure_minimal (support_indicator_subset ..) hK.isClosed
  refine ⟨A,?_,?_,?_⟩
  · simp [A,Profile.mass_strip]
    exact ENNReal.toReal_pos hp.ne' hK.measure_lt_top.ne
  · have hb : tsupport (A.right z) ⊆ (· * z⁻¹) ⁻¹' K :=
      closure_minimal (fun _ hx => ha (subset_tsupport _ hx))
        (hK.isClosed.preimage (by fun_prop))
    rintro _ ⟨a,hx,b,hy,rfl⟩
    have : a⁻¹⁻¹ * (b*z⁻¹*z) ∈ U :=
      @hs (a⁻¹,b*z⁻¹) ⟨(hK' (ha hx)).1,(hK' (hb hy)).2⟩
    simpa
  · rw [Profile.interaction, integral_pos_iff_support_of_nonneg _
      (A.integrable_interaction_row _ _)]
    · refine hp.trans_le (measure_mono (fun x hx => ?_))
      simp [A,hx,(scale_pos _).ne']
    · exact fun _ => mul_nonneg (mul_nonneg (A.nonneg _) (scale_pos _).le)
        ((A.right z).nonneg _)

omit [T2Space G] [CompactSpace G] [IsTopologicalGroup G] [BorelSpace G] [SecondCountableTopology G] in
private lemma apart {A B : Profile G} (h : 1 ∉ (tsupport A)⁻¹ * tsupport B) :
    Disjoint (tsupport A) (tsupport B) :=
  disjoint_left.mpr fun z hz hz' => h ⟨z⁻¹,by simpa,z,hz',inv_mul_cancel _⟩

theorem support_of_split (D : Set (TimeGroup G)) (hD : IsClosed D)
    {d : ℝ → Profile G → Profile G → ℝ}
    (h : ∀ {A B : Profile G} {w}, Disjoint (tsupport A) (tsupport B) → A.mass + B.mass < w →
      (0 < d w A B ↔ ∃ z ∈ μ.support, 0 < A.interaction B z))
    (hsep : ∀ {A B : Profile G} {w}, Disjoint (tsupport A) (tsupport B) → A.mass + B.mass < w →
      Disjoint ((tsupport A)⁻¹ * tsupport B) D → d w A B = 0)
    (heq : ∀ {A : Profile G} {w z}, A.mass ≤ w → z ∈ D → 0 < A.mass → 0 < d w A (A.right z))
    {z : TimeGroup G} (hz : z ≠ 1) :
    z ∈ μ.support ↔ z ∈ D := by
  have hn : {1}ᶜ ∈ 𝓝 z := isOpen_compl_singleton.mem_nhds hz
  constructor
  · intro hz
    by_contra hz'
    obtain ⟨A,-,ha,hzI⟩ := probe z (inter_mem hn (hD.isOpen_compl.mem_nhds hz'))
    have hd : Disjoint (tsupport A) (tsupport (A.right z)) :=
      apart (fun h => (ha h).1 rfl)
    obtain ⟨w,hw⟩ := exists_gt (A.mass + (A.right z).mass)
    exact ((h hd hw).mpr ⟨z,hz,hzI⟩).ne' (hsep hd hw (disjoint_left.mpr (fun _ hx => (ha hx).2)))
  · intro hz
    by_contra hz'
    obtain ⟨A,hp,ha,-⟩ := probe z (inter_mem hn
      (Measure.isClosed_support.isOpen_compl.mem_nhds hz'))
    have hd : Disjoint (tsupport A) (tsupport (A.right z)) :=
      apart (fun h => (ha h).1 rfl)
    obtain ⟨w,hw⟩ := exists_gt (A.mass + (A.right z).mass)
    obtain ⟨y,hy,hpos⟩ := (h hd hw).mp
      (heq ((le_add_of_nonneg_right (A.right z).mass_nonneg).trans hw.le) hz hp)
    exact (ha (A.tsupport_interaction _ (subset_tsupport _ hpos.ne'))).2 hy

end FundamentalCurve.Contact
end OAI.NumberTheory.Langlands
