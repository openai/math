module

public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.Delta
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Place
public import OAI.NumberTheory.HeckeWeil.AR.AngleAPI
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Bill
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.RankConeAPI

/-!
# Sectors and convergence of reduced pair data
-/

public section
noncomputable section
open Filter OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.BSD.RADCOM.C04.Lift
open scoped BigOperators Topology

namespace OAI.NumberTheory.BSD.RADCOM.AV

variable {p : Nat.Primes} {F K : NF} (s : Sector F (some p))

theorem mem_fiber (h : F ≤ K) (σ : Emb K (some p)) :
    (⟨p, σ⟩ : FinPlace K) ∈ s.fiber K ↔ σ.av.down h = s := by
  classical
  rw [fiber, dite_eq_left h]
  exact (Finset.mem_map' ..).trans (Finset.mem_filter.trans
    (and_iff_right (Finset.mem_univ _)))

theorem fiber_subset (K : NF) : s.fiber K ⊆ Tape.over K p := by
  classical
  rw [fiber]
  split
  · exact Finset.map_subset_map.mpr (Finset.filter_subset ..)
  · exact Finset.empty_subset _

theorem card_fiber (h : F ≤ K) :
    ((s.fiber K).card : ℝ) / Module.finrank ℚ K = s.weight := by
  classical
  have e := Bill.sum_weight_down h (fun t => if t = s then 1 else 0)
  rw [sum_weight_mul (fun t => if t.down h = s then 1 else 0),
    Finset.expect_eq_sum_div_card, Finset.card_univ,
    show Fintype.card (Emb K (some p)) = _ from NumberField.Embeddings.card _ _,
    ← Finset.sum_filter] at e
  rw [fiber, dite_eq_left h, Finset.card_map]
  simpa using e

theorem weight_fiber (h : F ≤ K) : ∑ v ∈ s.fiber K, Tape.weight K v = s.weight := by
  simpa [Tape.weight, div_eq_mul_inv] using s.card_fiber h

theorem fiber_nonempty (h : F ≤ K) : (s.fiber K).Nonempty := by
  by_contra! hn
  have := s.weight_fiber h
  rw [hn, Finset.sum_empty] at this
  exact s.weight_pos.ne this

theorem weight_mul_expect_fiber (h : F ≤ K) (f : FinPlace K → ℝ) :
    s.weight * (𝔼 v ∈ s.fiber K, f v) = ∑ v ∈ s.fiber K, Tape.weight K v * f v := by
  have hc : ((s.fiber K).card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Finset.card_pos.mpr (s.fiber_nonempty h))).ne'
  unfold Tape.weight
  rw [← s.card_fiber h, Finset.expect_eq_sum_div_card, ← Finset.mul_sum]
  field_simp

end OAI.NumberTheory.BSD.RADCOM.AV

universe u

namespace OAI.NumberTheory.HeckeWeil.AR.Arith

variable {K : NF} {ν : FinPlace K → ℝ}
variable (A : Arith.{u} ν) {p : Nat.Primes} {F : NF} (s : Sector F (some p))
variable [AngleAPI.{u,0}] {t : ℝ}

theorem delta_nonneg (t : ℝ) (x y) : 0 ≤ A.delta p F s t x y :=
  Finset.expect_nonneg fun v _ => (len_zero (X := A.Y v)).ge.trans
    (len_mono (le_inf ((A.isSpec v).nonneg ..) ((A.isSpec v).nonneg ..)))

theorem delta_of_le (hK : F ≤ K) (ht : 0 ≤ t) {x y} (h : x ≤ y) :
    A.delta p F s t x y = t * len x := by
  unfold delta
  simp_rw [inf_eq_left.mpr ((A.isSpec _).mono h _), (A.isSpec _).len _ ht]
  exact Finset.expect_const (s.fiber_nonempty hK) _

omit [AngleAPI.{u,0}] in
theorem delta_comm (t : ℝ) (x y) :
    A.delta p F s t x y = A.delta p F s t y x :=
  Finset.expect_congr rfl fun _ _ => congrArg len (inf_comm ..)

theorem delta_mono (t : ℝ) {x y x' y'} (hx : x ≤ x') (hy : y ≤ y') :
    A.delta p F s t x y ≤ A.delta p F s t x' y' :=
  Finset.expect_le_expect fun v _ =>
    len_mono (inf_le_inf ((A.isSpec v).mono hx _) ((A.isSpec v).mono hy _))

theorem delta_le (hK : F ≤ K) (ht : 0 ≤ t) (x y) :
    A.delta p F s t x y ≤ t * len x := by
  rw [← A.delta_of_le s hK ht (le_top (a := x))]
  exact A.delta_mono s t le_rfl le_top

theorem abs_delta_sub_le (hK : F ≤ K) (ht : 0 ≤ t) (x y x' y') :
    |A.delta p F s t x y - A.delta p F s t x' y'| ≤ t * (dist x x' + dist y y') := by
  rw [mul_add, delta, delta, ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le ..).trans (Finset.expect_le (s.fiber_nonempty hK) fun v _ => ?_)
  exact (abs_sub_le_d1 ..).trans ((d1_inf_le ..).trans
    (add_le_add ((A.isSpec v).d1_le _ _ ht) ((A.isSpec v).d1_le _ _ ht)))

end OAI.NumberTheory.HeckeWeil.AR.Arith

namespace OAI.NumberTheory.BSD.RADCOM.RankCone

variable {ι : Type*} {U : Ultrafilter ι} {r : ι → ℝ}
variable {M : Type*} [RankLat M]
variable {p : Nat.Primes} {F : NF} {t : ℝ}

section General
variable {L : ι → Type*} [∀ i, RankLat (L i)]

/-- Convergence of reduced pair data on an ultralimit cone, from basic bounds. -/
theorem tendsto_delta (c : RankCone U L M r) (δ : ∀ i, SectorData (L i))
    (s : Sector F (some p)) (t : ℝ)
    (hbound : ∀ᶠ i in U, ∀ x y, δ i p F s t x y ∈ Set.Icc 0 (t * len x))
    (hlip : ∀ᶠ i in U, ∀ x y x' y',
      |δ i p F s t x y - δ i p F s t x' y'| ≤ t * (dist x x' + dist y y'))
    (x y) :
    Tendsto (fun i => r i * δ i p F s t (x i) (y i)) U
      (𝓝 (c.delta δ p F s t (c.lim x) (c.lim y))) := by
  let x' := Function.invFun c.lim (c.lim x)
  let y' := Function.invFun c.lim (c.lim y)
  have hx : c.lim x' = c.lim x := Function.apply_invFun_apply ..
  have hy : c.lim y' = c.lim y := Function.apply_invFun_apply ..
  let f := fun i => r i * δ i p F s t (x' i) (y' i)
  have hf : Tendsto f U (𝓝 (limUnder U f)) := by
    obtain ⟨a, ha⟩ := exists_gt (t * len (c.lim x'))
    have he : ∀ᶠ i in U, f i ∈ Set.Icc 0 a := by
      filter_upwards [c.nonneg, hbound,
        ((c.tendsto_len x').const_mul t).eventually_lt_const ha] with i hr hb h
      rw [mul_left_comm] at h
      exact ⟨mul_nonneg hr (hb _ _).1, (mul_le_mul_of_nonneg_left (hb _ _).2 hr).trans h.le⟩
    obtain ⟨b, -, hb⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map f) (s := Set.Icc 0 a) he
    have hb' : Tendsto f U (𝓝 b) := hb
    rwa [hb'.limUnder_eq]
  refine hf.congr_dist ?_
  have hzero : Tendsto (fun i => t * (r i * dist (x' i) (x i) + r i * dist (y' i) (y i)))
      U (𝓝 0) := by
    simpa using (((c.eq_iff_dist ..).mp hx).add ((c.eq_iff_dist ..).mp hy)).const_mul t
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hzero
  filter_upwards [c.nonneg, hlip] with i hr hi
  unfold f
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hr, ← mul_add, mul_left_comm t]
  exact mul_le_mul_of_nonneg_left (hi ..) hr

end General

variable {K : ι → NF} {ν : ∀ i, FinPlace (K i) → ℝ} {A : ∀ i, Arith.{u} (ν i)}
variable [AngleAPI.{u,0}]

theorem tendsto_delta_arith (c : RankCone U (fun i => (A i).L) M r)
    (s : Sector F (some p)) (hK : ∀ᶠ i in U, F ≤ K i) (ht : 0 ≤ t) (x y) :
    Tendsto (fun i => r i * (A i).delta p F s t (x i) (y i)) U
      (𝓝 (c.delta (fun i => (A i).delta) p F s t (c.lim x) (c.lim y))) :=
  c.tendsto_delta _ s t
    (hK.mono fun i hi x y => ⟨(A i).delta_nonneg s t x y, (A i).delta_le s hi ht x y⟩)
    (hK.mono fun i hi => (A i).abs_delta_sub_le s hi ht) x y

theorem tendsto_delta_arith' (c : RankCone U (fun i => (A i).L) M)
    (s : Sector F (some p)) (hK : ∀ᶠ i in U, F ≤ K i) (ht : 0 ≤ t) (x y) :
    Tendsto (fun i => (A i).delta p F s t (x i) (y i)) U
      (𝓝 (c.delta (fun i => (A i).delta) p F s t (c.lim x) (c.lim y))) := by
  simpa only [one_mul] using c.tendsto_delta_arith s hK ht x y

end OAI.NumberTheory.BSD.RADCOM.RankCone
