module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Open
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Transversal
public import OAI.NumberTheory.Langlands.BlochKato.Surface.FootAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Affine
public import OAI.Analysis.Langlands.Age.Laws

/-!
# Test a general relative cut

On fixed rectangle and leg, test the order of the relative profile:
strictly above diagonal means the section is zero modulo rectangle.
Pass to continuous null majorants; the cost of the comparison evaluated
modulo the vertical depth tends to zero in integral.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Section Fam _root_.MeasureTheory Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
variable {p : Nat.Primes} {J : Gap F} {c : Corners F}
  {sym : F.Aut → Prop} {j : (p : Nat.Primes) → PhasePair G p → Gap F}

open scoped ENNReal

namespace Survey

open Analysis.Langlands

variable (h : Survey c sym J j)
variable [F.Sound] [AxisAPI] [RRAPI]
local notation "leg" => phaseLeg (p := p) (B.phi p)
local notation "μ" => legMeasure G p
variable {M : F.Model} {x y : F.Generic}

include h

lemma rel_price (hm : M.FiniteChi) (hc : F.Cell x y)
    (hp : p ∈ B.good) {f} (hf : 0 ≤ f)
    (hl : (twist (-B.rel f) M).FiniteChi) {b} (hb : 0 ≤ b) :
    ∫⁻ z, j p z (M.sect x y)
      (F.cut (B.pole true p b) (M.sect x y) ⊔ (twist (-B.rel f) M).sect x y) ∂μ ≤
      ENNReal.ofReal ((rk y - rk x) * (logPrime p * b) * Age.H f) := by
  refine ((h.scan hp).cost_stamp (stamp_reduction_scalar hm hl hc
    (B.inf_pole p true (B.rel.nonneg hf) (B.strip_rel ..) hb))).trans_eq ?_
  congr 1
  simp [polar,wp]
  ring

variable [SecondCountableTopology G] [T2Space G]

private lemma strict (hs : B.score.Sound) (adm : F.AdmFacts)
    (hm : M.Admissible) (hc : F.Cell x y)
    (hp : p ∈ B.good) {f} (hf : 0 ≤ f)
    {a b} (ha : 0 < a) (hb : 0 < b) (n : ℤ) :
    ∀ᵐ z ∂μ, a + b / Age.u (leg n z) < (f : Age G) (leg n z) →
      j p z ((twist (-B.rel f) M).sect x y) (F.rect p a b (M.sect x y)) = 0 := by
  let s := {z | a + b / Age.u (leg n z) < f (leg n z)}
  have ms : MeasurableSet s := measurableSet_lt
    (measurable_const.add (measurable_const.div
      (Age.continuous_u.comp (continuous_phaseLeg ..)).measurable))
    (f.measurable.comp (continuous_phaseLeg ..).measurable)
  let R := F.rect p a b (M.sect x y)
  let N := twist (-B.rel f) M
  let cost := s.indicator (fun z => j p z (N.sect x y) R)
  suffices ∫⁻ z, cost z ∂μ = 0 by
    have e : AEMeasurable cost μ := ((h.scan hp).meas ..).indicator ms
    filter_upwards [(lintegral_eq_zero_iff' e).mp this] with z hz hz'
    exact (Set.indicator_of_mem (show z ∈ s from hz') _).symm.trans hz
  let k := (rk y - rk x) * (logPrime p * b)
  have lim : Tendsto (fun ε => ENNReal.ofReal (k * ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      ((tendsto_id'.mpr nhdsWithin_le_nhds : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0)).const_mul k)
  refine le_zero_iff.mp (ge_of_tendsto lim ?_)
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨g,hg,hng,hH,hcg⟩ := hs.majorant_H f ε he
  have hk : 0 ≤ k := mul_nonneg (sub_nonneg.mpr (rk_mono hc.le))
    (mul_nonneg (logPrime_pos p).le hb.le)
  have hl : Age.H (g-f) ≤ ε := by rw [map_sub]; linarith only [hH]
  have hn : N.Admissible := adm.twist hm _
  refine le_trans ?_ ((h.rel_price hn.finite hc hp (sub_nonneg.mpr hg)
    (adm.twist hn _).finite hb.le).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hl hk)))
  let d : B.score.null := ⟨g,B.score.mem_null.mpr hng⟩
  have hd : 0 ≤ d := hf.trans hg
  apply lintegral_mono_ae
  filter_upwards [h.open_test hd hcg hp ha hb n] with z hz
  unfold cost
  by_cases hs' : z ∈ s
  · rw [Set.indicator_of_mem hs']
    refine (j p z).anti_right_zero ((j p z).sup_zero.mpr ⟨(j p z).zero ?_, ?_⟩)
    · unfold R
      rw [F.rect_pole]
      have hnm : N ≤ M := twist_le_iff.mpr (by rw [neg_neg]; exact twist_ge (B.rel.nonneg hf) _)
      exact ((F.cut _).monotone (Model.sect_mono hnm le_rfl le_rfl)).trans le_sup_right
    · specialize hz ((show _ < _ from hs').trans_le (Age.le_iff.mp hg _)) (M.sect x y)
      rw [F.ax.cut_sect, B.coe_relP] at hz
      have eq : -B.rel (g-f) + -B.rel f = -B.rel g := by rw [map_sub]; abel
      unfold N
      rw [← twist_add, eq]
      exact hz
  · rw [Set.indicator_of_notMem hs']; exact zero_le

omit h [AxisAPI] [RRAPI] in
private lemma strict_arith {a b s u f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 < s) (hu : 0 < u) (hlt : a + s*b < min 1 (s*u) * f) :
    ∃ A B : ℚ, a < A ∧ b < B ∧ (A : ℝ) + B/u < f := by
  have e : a + b/u < f := by
    apply lt_of_mul_lt_mul_left ?_ (show 0 ≤ min 1 (s*u) from by positivity)
    refine lt_of_le_of_lt ?_ hlt
    rw [mul_add]
    refine add_le_add (mul_le_of_le_one_left ha (min_le_left ..)) ?_
    calc
      _ ≤ (s*u) * (b/u) :=
        mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)
      _ = _ := by rw [mul_assoc, mul_div_cancel₀ _ hu.ne']
  obtain ⟨A,hA,k⟩ := exists_rat_btwn (lt_sub_iff_add_lt.mpr e)
  obtain ⟨B,hB,l⟩ := exists_rat_btwn ((div_lt_iff₀ hu).mp (lt_sub_iff_add_lt'.mpr
    (lt_sub_iff_add_lt.mp k)))
  exact ⟨A,B,hA,hB,lt_sub_iff_add_lt'.mp ((div_lt_iff₀ hu).mpr l)⟩

lemma leg_test (hs : B.score.Sound) (adm : F.AdmFacts)
    (hm : M.Admissible) (hc : F.Cell x y)
    (hp : p ∈ B.good) {f : Age G} (hf : 0 ≤ f) :
    ∀ᵐ z ∂μ, ∀ {s}, 0 < s → ∀ n,
      j p z ((twist (-B.rel f) M).sect x y)
        (F.triangle p s (Surface.rayFactor s (leg n z) * f (leg n z)) (M.sect x y)) = 0 := by
  let Q := {a : ℚ // (0 : ℝ) < a}
  filter_upwards [ae_all_iff.mpr fun a : Q => ae_all_iff.mpr fun b : Q =>
    ae_all_iff.mpr fun n => h.strict hs adm hm hc hp hf a.prop b.prop n] with z hz s hs n
  have le : twist (-B.rel f) M ≤ M :=
    twist_le_iff.mpr (by rw [neg_neg]; exact twist_ge (B.rel.nonneg hf) _)
  refine (h.film hm.finite hc hp z).of_rect hs (Model.sect_mono le le_rfl le_rfl)
    (fun ha hb ht => ?_)
  obtain ⟨a,b,a',b',e⟩ := strict_arith ha hb hs (Age.u_pos _) ht
  exact (j p z).zero_trans (hz ⟨a,ha.trans_lt a'⟩ ⟨b,hb.trans_lt b'⟩ n e)
    ((j p z).zero (F.rect_anti p a'.le b'.le _))

end Survey
end OAI.NumberTheory.Langlands.BlochKato.Transverse
