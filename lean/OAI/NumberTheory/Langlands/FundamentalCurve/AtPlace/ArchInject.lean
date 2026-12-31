module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Target
public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.ArchUpper
import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Cone

/-!
# No hidden kernel over a complex place
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open Langlands

open _root_.NumberField _root_.MeasureTheory Langlands.GlobalLanglandsGroup Set Function _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : InfinitePlace F} (P : Prolong K ι v)

open Langlands.TimeGroup Cone
open scoped ENNReal

/-- Select a thin cone timescale on which mass away from the identity
(at strictly positive times) is small. -/
private lemma thin (u : Set P.D) (hu : IsOpen u) (ho : 1 ∈ u)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1/100 ∧ symmWave P (tau P.D ⁻¹' Ioc 0 (3*r) \ u) < ε := by
  let t (n : ℕ) : ℝ := 1 / (n + 100)
  let s (n : ℕ) := tau P.D ⁻¹' Ioc 0 (t n) \ u
  have ha : Antitone s :=
    fun i j hij => sdiff_subset_sdiff (preimage_mono (Ioc_subset_Ioc_right (by
      unfold t
      gcongr))) Subset.rfl
  have hm (n) : MeasurableSet (s n) :=
    (measurableSet_Ioc.preimage (continuous_tau _).measurable).diff hu.measurableSet
  have hf : symmWave P (s 0) < ⊤ := by
    have c := ((proper_tau P.D).isCompact_preimage (isCompact_Icc (a := 0) (b := t 0))).diff hu
    exact (measure_mono (sdiff_subset_sdiff
      (preimage_mono Ioc_subset_Icc_self) Subset.rfl)).trans_lt
      ((finite_symmWave P).lt_top c (fun h => h.2 ho))

  have he : ⋂ n, s n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    rw [mem_iInter] at hx
    have p := (hx 0).1.1
    obtain ⟨n,hn⟩ := exists_nat_gt (1 / tau P.D x)
    refine ((hx n).1.2).not_gt ((div_lt_iff₀ (by positivity)).mpr ?_)
    rw [div_lt_iff₀ p] at hn
    nlinarith
  have h := ha.measure_iInter (fun n => (hm n).nullMeasurableSet) ⟨0,hf.ne⟩
  rw [he,measure_empty] at h
  obtain ⟨n,hn⟩ := iInf_lt_iff.mp (h ▸ hε)
  have p : 0 < t n := by unfold t; positivity
  have le : t n ≤ 1/100 := by unfold t; gcongr; simp
  exact ⟨t n / 3, by positivity, by linarith, by rw [mul_div_cancel₀ _ (by norm_num)]; exact hn⟩

variable [HasPicard K] [Picard K] [Singles K] [SingledKernel K]

private lemma beta_target :
    (beta P.D).map (target P) = mulHaar v.Comp := by
  have : ((beta P.D).map (target P)).IsMulLeftInvariant :=
    isMulLeftInvariant_map (target P).toMonoidHom.toMulHom
      (map_continuous (target P)).measurable (surjective_target P)
  apply eq_mulHaar
  rw [Measure.map_apply (map_continuous _).measurable
      (measurableSet_Icc.preimage (map_continuous _).toAdd.measurable)]
  have e := beta_center P.D
  change beta P.D (tau P.D ⁻¹' Icc (-(span P.D)/2) (span P.D/2)) = _ at e
  rw [span_one, ENNReal.ofReal_one] at e
  rw [← preimage_comp,show _ ∘ _ = tau P.D by funext x; simp [time_target]; rfl,e]

/-- Over a box, the volume in an identity neighborhood disjoint from
its kernel translate consumes at most half. -/
private lemma half_beta (k : P.D) (hk : target P k = 1)
    (u : Set P.D) (hu : MeasurableSet u) (hd : Disjoint ((k * ·) ⁻¹' u) u)
    (s) (hs : MeasurableSet s) :
    2 * beta P.D (target P ⁻¹' s ∩ u) ≤ mulHaar v.Comp s := by
  let a := target P ⁻¹' s ∩ u
  let b := (k * ·) ⁻¹' a
  have ma : MeasurableSet a := (hs.preimage (map_continuous _).measurable).inter hu
  have sub : b ∪ a ⊆ target P ⁻¹' s := by
    refine union_subset ?_ inter_subset_left
    intro x hx
    have : target P (k*x) ∈ s := hx.1
    rwa [map_mul,hk,one_mul] at this
  have d : Disjoint b a :=
    hd.mono (preimage_mono inter_subset_right) inter_subset_right
  rw [← beta_target P,Measure.map_apply (map_continuous _).measurable hs]
  refine le_trans ?_ (measure_mono sub)
  rw [measure_union d ma,show beta P.D b = _ from measure_preimage_mul _ k a,two_mul]

private lemma clash {a b c : ℝ≥0∞} (fa : a < ∞) (lo : 3 * a ≤ b + c)
    (hi : 2 * b ≤ 5 * a) (tiny : 2 * c < a) : False :=
  lt_irrefl (2 * (3 * a)) <| calc
    _ ≤ 2 * (b + c) := by gcongr
    _ ≤ 5 * a + 2 * c := by rw [mul_add]; gcongr
    _ < 5 * a + a := (ENNReal.add_lt_add_iff_left (show 5 * a ≠ ∞ by finiteness)).mpr tiny
    _ = _ := by ring

theorem injective_target [StabProjection K] [LocalLaws K] (cv : absDegree v.Comp = 2) :
    Injective (target P) := by
  apply (injective_iff_map_eq_one _).mpr
  intro k hk
  by_contra ne
  obtain ⟨u₁,u₂,o₁,o₂,h₁,h₂,dis⟩ := t2_separation (Ne.symm ne)
  let u := u₁ ∩ (k * ·) ⁻¹' u₂
  have hu : IsOpen u := o₁.inter (o₂.preimage (by fun_prop))
  have ho : 1 ∈ u := ⟨h₁, by simpa⟩
  have hd : Disjoint ((k * ·) ⁻¹' u) u := disjoint_left.mpr fun x h h' =>
    disjoint_left.mp dis h.1 h'.2
  obtain ⟨r,pr,hr,tiny⟩ := thin P u hu ho (ENNReal.ofReal (1/400000)) (by positivity)
  obtain ⟨s,cs,hs,lower,enough⟩ := box _ cv pr hr
  have hn : 1 ∉ s := by
    intro h
    have := (hs _ h).1.1
    simp at this
    exact this.not_gt (by positivity)
  let S := target P ⁻¹' s
  have ms : MeasurableSet S := cs.measurableSet.preimage (map_continuous _).measurable
  have ts (x) (hx : x ∈ S) :
      tau P.D x ∈ Ioc 0 (3*r) ∧ ceiling (tau P.D x) ≤ 5 * price r := by
    have h := hs _ hx
    rw [time_target] at h
    exact ⟨⟨lt_of_lt_of_le (by positivity) h.1.1,h.1.2⟩,h.2⟩
  rw [mul_assoc,← SingledKernel.off_one P _ cs.measurableSet hn,
      ← measure_inter_add_sdiff _ hu.measurableSet] at lower
  apply clash (ENNReal.mul_lt_top (price_lt_top r) cs.measure_lt_top) lower
  · have h := ceiling_complex P cv _ (ms.inter hu.measurableSet) (5 * price r)
      (fun x hx => ⟨(ts x hx.1).1.1,(ts x hx.1).2⟩)
    refine (mul_le_mul_right h 2).trans ?_
    rw [mul_left_comm,mul_assoc]
    gcongr
    exact half_beta P _ hk u hu.measurableSet hd s cs.measurableSet
  · refine lt_of_lt_of_le ?_ enough
    have sub : S \ u ⊆ tau P.D ⁻¹' Ioc 0 (3*r) \ u :=
      fun x hx => ⟨(ts x hx.1).1,hx.2⟩
    rw [show (1:ℝ)/200000 = 2*(1/400000) by norm_num,
      ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
    gcongr
    · simp
    exact (measure_mono sub).trans_lt tiny

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace
