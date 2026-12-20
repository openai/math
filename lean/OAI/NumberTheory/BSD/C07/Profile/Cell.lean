module
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.Disjointed
import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section
set_option autoImplicit false
noncomputable section

open Bornology Metric MeasureTheory Set

namespace OAI.NumberTheory.BSD

/-- A bounded measurable cell in a metric space. -/
structure BCell (X : Type*) [MetricSpace X] [MeasurableSpace X] where
  set : Set X
  meas : MeasurableSet set
  bdd : IsBounded set

namespace BCell

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

instance : SetLike (BCell X) X where
  coe := set
  coe_injective := by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl; rfl

lemma measurableSet (U : BCell X) : MeasurableSet (U : Set X) := U.meas
lemma isBounded (U : BCell X) : IsBounded (U : Set X) := U.bdd

@[ext] lemma ext {U V : BCell X} (h : ∀ x, x ∈ U ↔ x ∈ V) : U = V := SetLike.ext h

@[simp] lemma coe_mk (s : Set X) (hm hb) : (mk s hm hb : Set X) = s := rfl
@[simp] lemma mem_mk (s : Set X) (hm hb) (x) : x ∈ mk s hm hb ↔ x ∈ s := .rfl

instance : PartialOrder (BCell X) := .ofSetLike _ _

instance : Bot (BCell X) := ⟨⟨∅, .empty, isBounded_empty⟩⟩

instance : Max (BCell X) :=
  ⟨fun U V => ⟨_, U.meas.union V.meas, U.bdd.union V.bdd⟩⟩
instance : Min (BCell X) :=
  ⟨fun U V => ⟨_, U.meas.inter V.meas, U.bdd.subset inter_subset_left⟩⟩
instance : SDiff (BCell X) :=
  ⟨fun U V => ⟨_, U.meas.diff V.meas, U.bdd.subset sdiff_subset⟩⟩

instance : GeneralizedBooleanAlgebra (BCell X) :=
  SetLike.coe_injective.generalizedBooleanAlgebra _
    .rfl .rfl (fun _ _ => rfl) (fun _ _ => rfl) rfl (fun _ _ => rfl)

@[simp] lemma coe_bot : ((⊥ : BCell X) : Set X) = ∅ := rfl
@[simp] lemma coe_sup (U V : BCell X) : (↑(U ⊔ V) : Set X) = ↑U ∪ ↑V := rfl
@[simp] lemma coe_inf (U V : BCell X) : (↑(U ⊓ V) : Set X) = ↑U ∩ ↑V := rfl
@[simp] lemma coe_sdiff (U V : BCell X) : (↑(U \ V) : Set X) = ↑U \ ↑V := rfl
@[simp] lemma notMem_bot (x : X) : x ∉ (⊥ : BCell X) := notMem_empty _
@[simp] lemma mem_sup (U V : BCell X) (x) : x ∈ U ⊔ V ↔ x ∈ U ∨ x ∈ V := .rfl
@[simp] lemma mem_inf (U V : BCell X) (x) : x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := .rfl
@[simp] lemma mem_sdiff (U V : BCell X) (x) : x ∈ U \ V ↔ x ∈ U ∧ x ∉ V := .rfl

@[simp] lemma coe_finset_sup {ι : Type*} (s : Finset ι) (f : ι → BCell X) :
    (↑(s.sup f) : Set X) = ⋃ i ∈ s, ↑(f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp [ih]

@[simp] lemma mem_finset_sup {ι : Type*} (s : Finset ι) (f : ι → BCell X) (x) :
    x ∈ s.sup f ↔ ∃ i ∈ s, x ∈ f i := by
  rw [← SetLike.mem_coe, coe_finset_sup]
  simp

@[simp] lemma disjoint_coe (U V : BCell X) :
    Disjoint (U : Set X) (V : Set X) ↔ Disjoint U V := by
  rw [disjoint_iff, disjoint_iff]
  change ((↑(U ⊓ V) : Set X) = ↑(⊥ : BCell X)) ↔ _
  exact SetLike.coe_injective.eq_iff

lemma ne_bot_iff (U : BCell X) : U ≠ ⊥ ↔ (U : Set X).Nonempty := by
  rw [nonempty_iff_ne_empty]
  exact SetLike.coe_injective.ne_iff.symm

/-- Diameter in real units. -/
def diam (U : BCell X) : ℝ := Metric.diam (U : Set X)
lemma dist_le_diam {U : BCell X} {x y : X} (hx : x ∈ U) (hy : y ∈ U) : dist x y ≤ U.diam :=
  Metric.dist_le_diam_of_mem U.bdd hx hy
lemma diam_mono {U V : BCell X} (h : U ≤ V) : U.diam ≤ V.diam :=
  Metric.diam_mono h V.bdd

section Partition

/-- Finite partition into nonempty cells. -/
structure IsPartition (U : BCell X) (S : Finset (BCell X)) : Prop where
  disjoint : (S : Set (BCell X)).Pairwise Disjoint
  nonempty : ∀ V ∈ S, (V : Set X).Nonempty
  cover : S.sup id = U

lemma IsPartition.mem_iff {U : BCell X} {S} (h : U.IsPartition S) {x} :
    x ∈ U ↔ ∃ V ∈ S, x ∈ V := by rw [← h.cover]; exact mem_finset_sup ..

lemma IsPartition.le {U : BCell X} {S} (h : U.IsPartition S) {V} (hV : V ∈ S) : V ≤ U := by
  rw [← h.cover]
  exact Finset.le_sup (f := id) hV

lemma IsPartition.eq_of_mem {U : BCell X} {S} (h : U.IsPartition S)
    {V W} (hV : V ∈ S) (hW : W ∈ S) {x} (hxV : x ∈ V) (hxW : x ∈ W) : V = W := by
  by_contra hne
  exact Set.disjoint_left.mp ((disjoint_coe V W).2 (h.disjoint hV hW hne)) hxV hxW

lemma exists_partition_refining {ι : Type*} [Fintype ι] [LinearOrder ι]
    [LocallyFiniteOrderBot ι] (f : ι → BCell X) :
    ∃ S, (Finset.univ.sup f).IsPartition S ∧ ∀ U ∈ S, ∃ i, U ≤ f i := by
  classical
  refine ⟨(Finset.univ.image (disjointed f)).erase ⊥, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro V hV W hW hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hV).2
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hW).2
    exact disjoint_disjointed f <| ne_of_apply_ne (disjointed f) hne
  · exact fun V hV => V.ne_bot_iff.mp (Finset.mem_erase.mp hV).1
  · rw [Finset.sup_erase_bot, Finset.sup_image, Function.id_comp, Fintype.sup_disjointed]
  · intro V hV
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hV).2
    exact ⟨i, disjointed_le f i⟩

lemma exists_partition_osc_small {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [ProperSpace Y] [OpensMeasurableSpace Y]
    (U : BCell X) {f : X → Y} (hf : Measurable f)
    (hb : IsBounded (f '' (U : Set X))) {ε : ℝ} (he : 0 < ε) :
    ∃ S, U.IsPartition S ∧ ∀ V ∈ S, ∀ x ∈ V, ∀ y ∈ V, dist (f x) (f y) < ε := by
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.mp
    hb.isCompact_closure.totallyBounded (ε / 2) (half_pos he)
  let := ht.fintype
  let e := (Fintype.equivFin t).symm
  let g := fun i => mk ((U : Set X) ∩ f ⁻¹' ball (e i).1 (ε / 2))
    (U.meas.inter (hf isOpen_ball.measurableSet))
    (U.bdd.subset inter_subset_left)
  have hsup : Finset.univ.sup g = U := by
    refine le_antisymm (Finset.sup_le fun i _ => inter_subset_left) ?_
    intro x hx
    obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (hcov (subset_closure ⟨x, hx, rfl⟩))
    obtain ⟨i, hi⟩ := e.surjective ⟨y, hyt⟩
    have hy : y = (e i).1 := congrArg Subtype.val hi.symm
    rw [hy] at hxy
    exact (mem_finset_sup ..).2 ⟨i, Finset.mem_univ _, hx, hxy⟩
  obtain ⟨S, hS, hr⟩ := exists_partition_refining g
  rw [hsup] at hS
  refine ⟨S, hS, ?_⟩
  intro V hV x hx y hy
  obtain ⟨i, hi⟩ := hr V hV
  exact lt_of_le_of_lt (dist_triangle_right (f x) (f y) (e i).1) <|
    (add_lt_add (Metric.mem_ball.mp (hi hx).2) (Metric.mem_ball.mp (hi hy).2)).trans_eq
      (add_halves _)

lemma exists_partition_small [ProperSpace X] [BorelSpace X]
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [ProperSpace Y] [BorelSpace Y]
    (U : BCell X) {f : X → Y} (hf : Measurable f)
    (hb : IsBounded (f '' (U : Set X))) {ε : ℝ} (he : 0 < ε) :
    ∃ S, U.IsPartition S ∧ (∀ V ∈ S, V.diam ≤ ε) ∧
      ∀ V ∈ S, ∀ x ∈ V, ∀ y ∈ V, dist (f x) (f y) < ε := by
  obtain ⟨S, hS, ho⟩ := U.exists_partition_osc_small (measurable_id.prodMk hf)
    ((U.bdd.prod hb).subset (by rintro _ ⟨x, hx, rfl⟩; exact ⟨hx, x, hx, rfl⟩)) he
  simp only [Prod.dist_eq, id_eq, max_lt_iff] at ho
  exact ⟨S, hS, fun V hV => diam_le_of_forall_dist_le he.le
    fun x hx y hy => (ho V hV x hx y hy).1.le,
    fun V hV x hx y hy => (ho V hV x hx y hy).2⟩

end Partition

section Measure

variable [ProperSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]

lemma finite (U : BCell X) : μ U ≠ ⊤ := U.bdd.measure_lt_top.ne

lemma measure_mono {U V : BCell X} (h : U ≤ V) : μ.real U ≤ μ.real V :=
  measureReal_mono h (V.finite μ)

lemma measure_finset_sup {ι : Type*} {s : Finset ι} {f : ι → BCell X}
    (h : (s : Set ι).PairwiseDisjoint f) :
    μ.real ↑(s.sup f) = ∑ i ∈ s, μ.real (f i) := by
  rw [coe_finset_sup]
  exact measureReal_biUnion_finset
    (fun _ hx _ hy hne => (disjoint_coe _ _).2 (h hx hy hne))
    (fun i _ => (f i).meas) (fun i _ => (f i).finite μ)

lemma IsPartition.sum_measure {U : BCell X} {S} (h : U.IsPartition S) :
    ∑ V ∈ S, μ.real V = μ.real U := by
  rw [← h.cover]
  exact (measure_finset_sup μ h.disjoint).symm

lemma exists_compact_subcell [OpensMeasurableSpace X] [μ.InnerRegularCompactLTTop]
    (U : BCell X) {ε : ℝ} (he : 0 < ε) :
    ∃ V ≤ U, IsCompact (V : Set X) ∧ μ.real U < μ.real V + ε := by
  obtain ⟨s, hs, hc, h⟩ := U.meas.exists_isCompact_sdiff_lt (U.finite μ)
    (ENNReal.ofReal_pos.mpr he).ne'
  refine ⟨⟨s, hc.measurableSet, hc.isBounded⟩, hs, hc, ?_⟩
  change μ.real U.set < μ.real s + ε
  rw [← sub_lt_iff_lt_add', ← measureReal_sdiff hs hc.measurableSet (U.finite μ)]
  exact ((ENNReal.toReal_lt_toReal (ne_top_of_lt h) ENNReal.ofReal_ne_top).2 h).trans_eq
    (ENNReal.toReal_ofReal he.le)

end Measure

end BCell

section Minorant

open Filter Topology

variable {X : Type*} [MetricSpace X]

theorem exists_minorants {f : X → ℝ} (hf : LowerSemicontinuous f) (hf0 : ∀ x, 0 ≤ f x) :
    ∃ g : ℕ → X → ℝ, Monotone g ∧ (∀ n, Continuous (g n)) ∧
      (∀ n x, 0 ≤ g n x) ∧ (∀ n, g n ≤ f) ∧ (∀ x, Tendsto (g · x) atTop (𝓝 (f x))) ∧
      ∀ n, ∃ δ > 0, ∀ x y, 0 < g n x → dist x y ≤ δ → g n x + δ ≤ f y := by
  let e := fun (n : ℕ) x => ⨅ y, f y + n * dist x y
  have cap n x y : e n x ≤ f y + n * dist x y := by
    refine ciInf_le ?_ y
    refine ⟨0, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact add_nonneg (hf0 u) (by positivity)
  have le n x : e n x ≤ f x := by simpa using cap n x x

  have sub n x y : e n x - e n y ≤ n * dist x y := by
    let : Nonempty X := ⟨x⟩
    refine sub_le_comm.mp (le_ciInf fun u => ?_)
    linarith only [cap n x u,
      mul_le_mul_of_nonneg_left (dist_triangle x y u) (Nat.cast_nonneg (α := ℝ) n)]
  have cont n : Continuous (e n) := by
    apply LipschitzWith.continuous (K := ↑n)
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.dist_eq, NNReal.coe_natCast, abs_sub_le_iff]
    exact ⟨sub n x y, dist_comm y x ▸ sub n y x⟩
  have lim x : Tendsto (e · x) atTop (𝓝 (f x)) := by
    refine tendsto_order.2 ⟨?_, fun b hb => Eventually.of_forall fun n =>
      lt_of_le_of_lt (le n x) hb⟩
    intro b hb
    obtain ⟨c, hbc, hc⟩ := exists_between hb
    obtain ⟨δ, hd, hh⟩ := Metric.mem_nhds_iff.mp (hf x c hc)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (c / δ))] with n hn
    let : Nonempty X := ⟨x⟩
    refine hbc.trans_le (le_ciInf fun y => ?_)
    obtain hy | hy := lt_or_ge (dist x y) δ
    · have : c < f y := hh (mem_ball'.mpr hy)
      exact this.le.trans (le_add_of_nonneg_right (by positivity))
    · exact ((div_le_iff₀ hd).mp hn).trans
        (le_add_of_nonneg_of_le (hf0 y) (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg n)))

  refine ⟨fun n x => max (e n x - 1 / (n + 1 : ℝ)) 0,
    ?_, fun n => ((cont n).sub continuous_const).max continuous_const, fun _ _ => le_max_right _ _,
    fun n x => max_le ((sub_le_self _ (by positivity)).trans (le n x)) (hf0 x), ?_, ?_⟩
  · intro m n h x
    refine max_le_max (sub_le_sub ?_ (one_div_le_one_div_of_le (by positivity) ?_)) le_rfl
    · let : Nonempty X := ⟨x⟩
      exact le_ciInf fun y => (cap m x y).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) dist_nonneg))
    · exact add_le_add (Nat.cast_le.mpr h) le_rfl
  · intro x
    simpa [hf0] using ((lim x).sub tendsto_one_div_add_atTop_nhds_zero_nat).max
      (tendsto_const_nhds (x := (0:ℝ)))
  · intro n
    let δ := 1 / (n+1:ℝ) / (n+1)
    refine ⟨δ, by unfold δ; positivity, ?_⟩
    intro x y hp hxy
    dsimp only
    rw [max_eq_left (((lt_max_iff.mp hp).resolve_right (lt_irrefl _)).le)]
    have hδ : δ * (n + 1 : ℝ) = _ := div_mul_cancel₀ _ (by positivity)
    linarith only [cap n x y, mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg (α := ℝ) n), hδ]

end Minorant
end OAI.NumberTheory.BSD
