module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeOverlap
import OAI.NumberTheory.Langlands.Profile.Mass
import Mathlib.Tactic.Positivity

/-!
# Local contact: product inequality

Paper 2 §20.3. Using arbitrary compact-strip profiles and exact erosion with
pointwise pressures.
-/

open MeasureTheory Set Function Filter Topology
open scoped ENNReal Pointwise

namespace OAI.NumberTheory.Langlands

noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]

namespace FundamentalCurve.Contact

open TimeGroup

private def block {V : Set (TimeGroup G)} (h : IsCompact V) (a : ℝ) : Profile G :=
  Profile.strip h.measurableSet h.closure a.toNNReal

section
omit [CompactSpace G]
private theorem block_value {V : Set (TimeGroup G)} (h : IsCompact V) {a : ℝ} (ha : 0 ≤ a)
    {x} (hx : x ∈ V) : block h a x = a := by
  rw [block, Profile.coe_strip, indicator_of_mem hx, Real.coe_toNNReal _ ha]

private theorem block_support {V : Set (TimeGroup G)} (h : IsCompact V) (a : ℝ) :
    support (block h a) ⊆ V := by
  rw [block, Profile.coe_strip]
  exact support_indicator_subset

private theorem fee_block (μ : Measure (TimeGroup G)) {V : Set (TimeGroup G)}
    (h : IsCompact V) (a : ℝ) : (block h a).fee μ = ENNReal.ofReal a * μ V :=
  Profile.fee_strip ..

private theorem block_mono {V : Set (TimeGroup G)} (h : IsCompact V) :
    Monotone (block h) := by
  intro a b hab x
  rw [block, block, Profile.coe_strip, Profile.coe_strip]
  by_cases hx : x ∈ V
  · rw [indicator_of_mem hx, indicator_of_mem hx]
    exact Real.toNNReal_le_toNNReal hab
  rw [indicator_of_notMem hx, indicator_of_notMem hx]

private theorem block_erodes {V W : Set (TimeGroup G)} (h : IsCompact V) (k : IsCompact W)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hw : ∀ x ∈ V, b ≤ (c-a) * scale x) :
    Erodes (block h a) (block k b) (block (h.mul k) c) := by
  intro x y hx hy
  have hx' := block_support h _ hx.ne'
  have hy' := block_support k _ hy.ne'
  rw [block_value h ha hx', block_value k hb hy', block_value _ hc (mul_mem_mul hx' hy'),
    add_comm, ← le_sub_iff_add_le, div_le_iff₀ (scale_pos _)]
  exact hw x hx'
end

open ArithmeticIntersections Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {T : Tape P L}
  {v : Place R} {e : v.Eval} {s : Specialization v} [s.Good] {l : T.Label G}
  {μ : Measure (TimeGroup G)} [RankQuotients.{0}] [ChamberGrade] [EvalRank]
  {I J : Set (TimeGroup G)} {r : ℝ}
  (hr : l.RankedPackets) (h : OverlapLaw μ T.mult (e.tapeOverlap s l))
  (hI : IsCompact I) (hJ : IsCompact J) (hR : ∀ x ∈ I, r ≤ scale x)

private def cost (a δ : ℝ) : ℝ := (1+δ) * (δ + (δ+(1+δ)*((1+δ)*a)))

include hr h hI hJ hR in
private theorem triangle_thick (hr' : 0 < r) {a : ℝ} (ha : 0 ≤ a)
    (haI : 1 ≤ ENNReal.ofReal a * μ I) (haJ : 1 ≤ ENNReal.ofReal (a*r) * μ J)
    {δ : ℝ} (hδ : 0 < δ) {V} (hV : IsCompact V)
    (hVn : V ∈ 𝓝 1) (hVs : ∀ x ∈ V, 1 ≤ (1+δ)*scale x ∧ scale x ≤ 1+δ)
    (hn : 1 ∉ V⁻¹ * (V * I * J)) :
    1 ≤ ENNReal.ofReal (cost a δ) * μ (V⁻¹ * (V * I * J)) := by
  let f (t : ℝ) := δ+(1+δ)*(t*a)
  have hf (t : ℝ) (ht : 0 ≤ t) : 0 ≤ f t := by dsimp [f]; positivity
  let A := block hV δ
  let B (u : ℝ) := block (hV.mul hI) (f (1-u))
  let C := block ((hV.mul hI).mul hJ) (f (1+δ))
  have hm : Antitone B := by
    intro u z huz
    apply block_mono
    unfold f
    gcongr
  let w := A.mass + C.mass + (B 0).mass
  have hw : A.mass + C.mass ≤ w := le_add_of_nonneg_right (B 0).mass_nonneg
  have hA := (le_add_of_nonneg_right C.mass_nonneg).trans hw
  have hC := (le_add_of_nonneg_left A.mass_nonneg).trans hw
  have hB (u) (hu : u ∈ Icc 0 1) : (B u).mass ≤ w :=
    (Profile.mass_le_mass (hm hu.1)).trans
      (le_add_of_nonneg_left (add_nonneg A.mass_nonneg C.mass_nonneg))
  have use (x : ℝ) (hx : 0 ≤ x) {S : Set (TimeGroup G)} (hS : IsCompact S)
      {r : ℝ} (h : 1 ≤ ENNReal.ofReal r * μ S) :
      ENNReal.ofReal x ≤ (block hS (x*r)).fee μ := by
    rw [fee_block, ENNReal.ofReal_mul hx, mul_assoc]
    exact le_mul_of_one_le_right' h
  have hfull : e.tapeOverlap s l w 1 A C = 1 * (T.mult * A.mass) := by
    apply e.tape_staircase s hr zero_le_one hδ A B C hA hB (hm.antitoneOn _)
    · intro u hu
      have hu' := sub_nonneg.mpr hu.2
      refine h.erode ?_ hA (hB u hu) hu' (use _ hu' hI haI)
      refine block_erodes _ _ hδ.le (by positivity) (hf _ hu') fun x hx => ?_
      calc (1-u)*a
        _ ≤ ((1-u)*a)*((1+δ)*scale x) :=
            le_mul_of_one_le_right (by positivity) (hVs x hx).1
        _ = _ := by dsimp [f]; ring
    · intro u hu
      have hu' := add_nonneg hu.1 hδ.le
      refine h.erode ?_ (hB u hu) hC (le_min zero_le_one hu')
        ((ENNReal.ofReal_le_ofReal (min_le_right ..)).trans (use _ hu' hJ haJ))
      refine block_erodes _ _ (hf _ (sub_nonneg.mpr hu.2)) (by positivity) (hf _ (by positivity)) ?_
      rintro _ ⟨x,hx,y,hy,rfl⟩
      calc (u+δ)*(a*r)
        _ ≤ (u+δ)*(a*(((1+δ)*scale x)*scale y)) := by
            gcongr
            exact (hR y hy).trans (le_mul_of_one_le_left (scale_pos _).le (hVs x hx).1)
        _ = _ := by rw [scale_mul]; dsimp [f]; ring
  let W := V⁻¹ * (V * I * J)
  have hW : IsCompact W := hV.inv.mul ((hV.mul hI).mul hJ)
  rw [← fee_block _ hW, ← ENNReal.ofReal_one]
  refine Arith.Place.Eval.le_fee_of_full hr h ?_ ?_ hw ?_ zero_le_one hfull
  · refine disjoint_left.mpr fun x hx hy => hn ?_
    exact inv_mul_cancel x ▸ mul_mem_mul (inv_mem_inv.mpr (block_support _ _ hx))
      (block_support _ _ hy)
  · intro x y hx hy
    dsimp only [A,C] at *
    have hx' := block_support _ _ hx.ne'
    have hy' := block_support _ _ hy.ne'
    have hyW : y ∈ W := by
      simpa using mul_mem_mul (inv_mem_inv.mpr hx') hy'
    rw [block_value _ hδ.le hx', block_value _ (hf _ (by positivity)) hy',
      block_value _ (by unfold cost; positivity) hyW]
    exact mul_le_mul_of_nonneg_right (hVs x hx').2 (add_nonneg hδ.le (hf _ (by positivity)))
  · rw [← ENNReal.ofReal_pos, ← Profile.fee_kappa, fee_block]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ).ne' ((kappa G).measure_pos_of_mem_nhds hVn).ne'

include hr h hI hJ hR

public theorem triangle (hf : FiniteOffOne μ) (hn : 1 ∉ I * J) :
    min (μ I) (ENNReal.ofReal r * μ J) ≤ μ (I * J) := by
  by_contra! bad
  obtain ⟨d,hd0,hlo,hhi⟩ := ENNReal.lt_iff_exists_real_btwn.mp bad
  obtain ⟨hI', hJ'⟩ := lt_min_iff.mp hhi
  have hr' : 0 < r := by
    by_contra! h
    rw [ENNReal.ofReal_of_nonpos h, zero_mul] at hJ'
    exact not_lt_bot hJ'
  have hd := ENNReal.ofReal_pos.mp (bot_le.trans_lt hlo)
  have hi : ENNReal.ofReal d⁻¹ * ENNReal.ofReal d = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hd.ne', ENNReal.ofReal_one]
  let i : ({1}ᶜ : Set (TimeGroup G)) → TimeGroup G := Subtype.val
  have : LocallyCompactSpace ({1}ᶜ : Set (TimeGroup G)) :=
    isOpen_compl_singleton.locallyCompactSpace
  have : IsFiniteMeasureOnCompacts (μ.comap i) := hf.comap
  rw [← hf.map_comap, Measure.map_apply measurable_subtype_coe (hI.mul hJ).measurableSet] at hlo
  obtain ⟨U,hU,oU,hμ⟩ := Set.exists_isOpen_lt_of_lt (μ := μ.comap i) _ _ hlo
  have oi := (isOpen_compl_singleton (X := TimeGroup G) (x := 1)).isOpenEmbedding_subtypeVal
  rw [oi.measurableEmbedding.comap_apply] at hμ
  let S := i '' U
  have oS : IsOpen S := oi.isOpenMap _ oU
  have hnS : 1 ∉ S := by
    rintro ⟨x,hx,he⟩
    exact x.property he
  have hS : I * J ⊆ S := fun _ hx =>
    ⟨⟨_, subset_compl_singleton_iff.mpr hn hx⟩, hU hx, rfl⟩
  have hlt : ENNReal.ofReal (cost d⁻¹ 0) * μ S < 1 := by
    simp only [cost, add_zero, one_mul, zero_add]
    rw [← hi]
    exact (ENNReal.mul_lt_mul_iff_right (by positivity) ENNReal.ofReal_ne_top).mpr hμ
  have ct : ContinuousAt (fun δ => ENNReal.ofReal (cost d⁻¹ δ) * μ S) 0 :=
    (ENNReal.continuous_mul_const (ne_top_of_lt hμ)).continuousAt.comp
      (ENNReal.continuous_ofReal.continuousAt.comp (show ContinuousAt (cost d⁻¹) 0 by
      unfold cost; fun_prop))
  obtain ⟨δ,hδ,hδ'⟩ : ∃ δ > 0, ENNReal.ofReal (cost d⁻¹ δ) * μ S < 1 :=
    ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), δ > 0 from self_mem_nhdsWithin).and (mem_nhdsWithin_of_mem_nhds (ct (gt_mem_nhds hlt)))).exists
  obtain ⟨N,M,oN,_,hN,hM,hNM⟩ := generalized_tube_lemma
    (isCompact_singleton (x := 1)) (hI.mul hJ) (oS.preimage continuous_mul)
    (by rintro ⟨x,y⟩ ⟨rfl,hy⟩; exact show 1 * y ∈ S by rw [one_mul]; exact hS hy)
  obtain ⟨p,hp,q,hq,hpq⟩ := mem_nhds_prod_iff.mp
    ((continuous_fst.inv.mul continuous_snd).continuousAt
      (oN.mem_nhds (show (1:TimeGroup G)⁻¹ * 1 ∈ N from by simpa using hN rfl)))
  let D := {x : TimeGroup G | 1 ≤ (1+δ)*scale x ∧ scale x ≤ 1+δ}
  have hD : D ∈ 𝓝 1 := inter_mem
    ((continuous_const.mul continuous_scale).continuousAt (le_mem_nhds (by simpa)))
    (continuous_scale.continuousAt (ge_mem_nhds (by simpa)))
  obtain ⟨V,hVn,hVsub,hV⟩ :=
    LocallyCompactSpace.local_compact_nhds _ _ (inter_mem hD (inter_mem hp hq))
  have he : V⁻¹ * (V * I * J) ⊆ S := by
    rw [mul_assoc V, ← mul_assoc]
    rintro _ ⟨_, ⟨x,hx,y,hy,rfl⟩, z,hz,rfl⟩
    have hx' : x⁻¹ ∈ p := (hVsub hx).2.1
    have hy' := (hVsub hy).2.2
    have hxy : x⁻¹⁻¹*y ∈ N := hpq (mk_mem_prod hx' hy')
    rw [inv_inv] at hxy
    exact hNM (mk_mem_prod hxy (hM hz))
  refine hδ'.not_ge ((triangle_thick hr h hI hJ hR hr' (by positivity : 0 ≤ d⁻¹)
    ?_ ?_ hδ hV hVn (fun _ hx => (hVsub hx).1) (mt (@he 1) hnS)).trans
      (mul_le_mul_right (measure_mono he) _))
  · rw [← hi]
    gcongr
  · rw [← hi, ENNReal.ofReal_mul (by positivity), mul_assoc]
    gcongr

end FundamentalCurve.Contact
end
end OAI.NumberTheory.Langlands
