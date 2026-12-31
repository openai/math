module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reading.ReadingBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Capacity
import OAI.ArithmeticGeometry.Langlands.BracketInclusion

/-!
# Depths of linear readings

Depths from a capacity on the module of coefficient vectors indexed by symbols.

* `Capacity.depth`: supremal depth affordable at zero cost.
* `Capacity.ball_cost`, `Capacity.deficit`: the capacity cost of a ball lies between
  the depth deficit and the weighted depth deficit. For the lower bound we use
  the fact that a bracket kills any quotient of sufficiently short length.
* `Capacity.baseline`: if we have a baseline depth on coordinates, we can compare
  **after baseline removal** (e.g. to do a shear). We give a general quantitative
  statement comparing costs to reduced length.

This works for arbitrary capacities; applied to the spectral code it will give, e.g.,
the deficit lower bound needed in proving the incremental colength bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open ArithmeticGeometry.Langlands

open scoped ENNReal Topology
open Filter

variable {p : ℕ} [Fact p.Prime]
local notation "A" => AinfC p
variable {X : Type} [Finite X]
variable {ι κ : Type}

/-- Common kernel. -/
def Reading.balls (r : ι → Reading p X) (d : ι → ℝ) : Submodule A (X → A) :=
  ⨅ i, (r i).ball (d i)

section Inf

variable {T : Type*} [AddCommGroup T] [Module (AinfC p) T]

theorem boxOut_iInf_le [Finite ι] (U V : ι → Submodule A T) :
    boxOut p (⨅ i, U i) (⨅ i, V i) ≤ ∑ᶠ i, boxOut p (U i) (V i) := by
  let _ := Fintype.ofFinite ι
  suffices ∀ s : Finset ι,
      boxOut p (s.inf U) (s.inf V) ≤ ∑ i ∈ s, boxOut p (U i) (V i) by
    simpa [Finset.inf_eq_iInf, finsum_eq_sum_of_fintype] using this Finset.univ
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.inf_insert, Finset.inf_insert, Finset.sum_insert hi]
    refine (boxOut_triangle _ (V i ⊓ s.inf U) _).trans
      (add_le_add (boxOut_inf_inf_le ..) (le_trans ?_ ih))
    rw [inf_comm, inf_comm (V i)]
    exact boxOut_inf_inf_le ..

end Inf

section Continuity

/-- Joint continuity of an ENNReal-valued function with modulus. -/
theorem continuous_of_modulus {T : Type*} [TopologicalSpace T] {f : T → ℝ≥0∞}
    (ω : T → T → ℝ≥0∞) (hc : Continuous (Function.uncurry ω))
    (h0 : ∀ x, ω x x = 0) (h : ∀ x y, f y ≤ f x + ω x y) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have h1 : Tendsto (fun y => ω x y) (𝓝 x) (𝓝 0) := by
    rw [← h0 x]; exact hc.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
  have h2 : Tendsto (fun y => ω y x) (𝓝 x) (𝓝 0) := by
    rw [← h0 x]; exact hc.continuousAt.tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
  have hl : Tendsto (fun y => f x - ω y x) (𝓝 x) (𝓝 (f x)) := by
    simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := f x)) h2 (Or.inr (by simp))
  have hu : Tendsto (fun y => f x + ω x y) (𝓝 x) (𝓝 (f x)) := by
    simpa using h1.const_add (f x)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
    (fun y => tsub_le_iff_right.mpr (h y x)) (h x)

def Reading.modulus (r : Reading p X) (d e : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal r.weight * (ENNReal.ofReal e - ENNReal.ofReal d)

omit [Finite X] in
@[simp] lemma Reading.modulus_self (r : Reading p X) (d) : r.modulus d d = 0 := by
  simp [modulus]

omit [Finite X] in
lemma Reading.continuous_modulus (r : Reading p X) {T : Type*} [TopologicalSpace T]
    {f g : T → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => r.modulus (f x) (g x)) := by
  unfold modulus
  apply Continuous.ennreal_mul continuous_const
  · apply continuous_iff_continuousAt.mpr
    exact fun x => ENNReal.Tendsto.sub (ENNReal.tendsto_ofReal (hg.tendsto x))
      (ENNReal.tendsto_ofReal (hf.tendsto x)) (Or.inr ENNReal.ofReal_ne_top)
  · exact fun _ => Or.inr (ENNReal.sub_ne_top ENNReal.ofReal_ne_top)
  · exact fun _ => Or.inr ENNReal.ofReal_ne_top

namespace Capacity
open Reading
variable (C : Capacity p (X → AinfC p))

theorem continuous_ball {r : Reading p X} (h : r.Valid) :
    Continuous (fun d => C (r.ball d)) :=
  continuous_of_modulus r.modulus (r.continuous_modulus continuous_fst continuous_snd)
    (by simp) fun x y => (C.triangle ..).trans (add_le_add le_rfl (h.bound x y))

theorem continuous_balls [Finite ι] {r : ι → Reading p X} (h : ∀ i, (r i).Valid) :
    Continuous (fun d => C (balls r d)) := by
  refine continuous_of_modulus (fun x y => ∑ᶠ i, (r i).modulus (x i) (y i))
    ?_ (by simp) (fun x y => (C.triangle ..).trans (add_le_add le_rfl ?_))
  · let _ := Fintype.ofFinite ι
    simp only [finsum_eq_sum_of_fintype]
    exact continuous_finsetSum _ fun _ _ => Reading.continuous_modulus _
      ((continuous_apply _).comp continuous_fst) ((continuous_apply _).comp continuous_snd)
  · let _ := Fintype.ofFinite ι
    refine (boxOut_iInf_le ..).trans ?_
    simp only [finsum_eq_sum_of_fintype]
    exact Finset.sum_le_sum fun i _ => (h i).bound ..

end Capacity
end Continuity

namespace Capacity
open Reading
variable (C : Capacity p (X → AinfC p)) {r : Reading p X} {d : ℝ}

/-- Depth already supplied according to the given capacity. -/
@[no_expose]
def depth (r : Reading p X) : ℝ≥0∞ :=
  ⨆ d, ⨆ (_ : C (r.ball d) = 0), ENNReal.ofReal d

theorem le_depth (hr : r.Valid) : ENNReal.ofReal d ≤ C.depth r ↔ C (r.ball d) = 0 := by
  unfold depth
  refine ⟨fun h => ?_, fun h => le_iSup₂_of_le d h le_rfl⟩
  have hs : IsClosed {x | C (r.ball x) = 0} :=
    isClosed_eq (C.continuous_ball hr) continuous_const
  refine closure_minimal (s := Set.Iio d) (fun x hx => ?_) hs
    (show d ∈ _ by simp)
  change x < d at hx
  rcases le_or_gt x 0 with hx0|hx0
  · simp [hr.ball_top hx0]
  have hx' : ENNReal.ofReal x < ENNReal.ofReal d := by
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx0.le).mpr hx
  obtain ⟨y, hy⟩ := lt_iSup_iff.mp (hx'.trans_le h)
  obtain ⟨e, hy⟩ := lt_iSup_iff.mp hy
  exact nonpos_iff_eq_zero.mp ((C.anti (hr.anti ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx0.le).mp hy).le)).trans_eq e)

theorem ball_cost (hr : r.Valid) (d : ℝ) :
    C (r.ball d) ≤ ENNReal.ofReal r.weight * (ENNReal.ofReal d - C.depth r) := by
  rcases le_or_gt (ENNReal.ofReal d) (C.depth r) with h|h
  · rw [(C.le_depth hr).mp h]; exact zero_le
  have e := ENNReal.ofReal_toReal (h.trans_le le_top).ne
  rw [← e]
  exact (C.le_boxOut ((C.le_depth hr).mp e.le) _).trans (hr.bound _ _)

theorem deficit (hr : r.Valid) (d : ℝ) :
    ENNReal.ofReal d - C.depth r ≤ C (r.ball d) := by
  refine C.approx fun U hU => ?_
  by_contra! hc
  obtain ⟨h', h''⟩ := ENNReal.add_ne_top.mp
    ((lt_tsub_iff_right.mp hc).trans_le le_top).ne
  obtain ⟨a, ha, ha'⟩ := exists_depth_btwn p
    (show (boxOut p U (r.ball d)).toReal < d - (C.depth r).toReal from
      lt_sub_iff_add_lt.mpr (by
        rw [← ENNReal.toReal_add h' h'']
        exact (ENNReal.lt_ofReal_iff_toReal_lt (ENNReal.add_ne_top.mpr ⟨h',h''⟩)).mp
          (lt_tsub_iff_right.mp hc)))
  have ha0 := (depth_nonneg p).mp (ENNReal.toReal_nonneg.trans ha.le)
  have le : U ≤ r.ball (d - a * Real.log p) := by
    obtain ⟨k,hk⟩ := hr.torsion d
    intro z hz
    exact (hr.bracket ha0).mp (boxBracket_smul_mem k hz (hk z)
      ((ENNReal.lt_ofReal_iff_toReal_lt h').mpr ha))
  exact ((ENNReal.lt_ofReal_iff_toReal_lt h'').mpr (lt_sub_comm.mp ha')).not_ge
    ((C.le_depth hr).mpr (nonpos_iff_eq_zero.mp ((C.anti le).trans_eq hU)))

open Classical in
/-- A common baseline depth on all digit coordinates. -/
def Baseline (g : ℝ) : Prop :=
  ∀ k x, ENNReal.ofReal g ≤ C.depth (digit k (Pi.single x 1))

theorem Baseline.mono {g g' : ℝ} {C : Capacity p (X → A)}
    (h : C.Baseline g) (hle : g' ≤ g) : C.Baseline g' :=
  fun k x => (ENNReal.ofReal_le_ofReal hle).trans (h k x)

theorem baseline_zero : C.Baseline 0 := fun _ _ => by simp

private lemma factor (U : Submodule A (X → A)) (hU : Torsion p U)
    (a : ℚ) (h : C.Baseline (a * Real.log p)) :
    ∃ K, C K = 0 ∧
      ∀ z ∈ K, ∃ w : X → A, z - boxBracket p a • w ∈ U := by
  classical
  obtain ⟨k,hk⟩ := hU
  refine ⟨⨅ x, (digit k (Pi.single x 1)).ball (a * Real.log p),
    (C.iInf_eq_zero _).mpr (fun x => (C.le_depth (valid_digit ..)).mp (h k x)),
    fun z hz => ?_⟩
  have hzw (x : X) : ∃ v w : A, v * p^k + w * boxBracket p a = z x := by
    rw [Submodule.mem_iInf] at hz
    have hx := (mem_digit_rat a).mp (hz x)
    have : combine p (Pi.single x 1) z = z x := by
      let _ := Fintype.ofFinite X
      simp [combine_apply, finsum_eq_sum_of_fintype, Pi.single_apply]
    rw [this] at hx
    exact mem_boxPair.mp hx
  choose v w hw using hzw
  have eq : z - boxBracket p a • w = ((p : A)^k) • v := by
    ext x; simp [← hw, mul_comm]
  exact ⟨w, eq ▸ hk v⟩

private lemma compare {U V : Submodule A (X → A)} (hU : Torsion p U)
    (hV : Torsion p V) (hu : C U = 0)
    (a : ℚ) (h : C.Baseline (a * Real.log p))
    (f : (X → A) →ₗ[A] (X → A)) (hf : ∀ w, f w = boxBracket p a • w) :
    C V ≤ boxOut p (U.comap f) (V.comap f) := by
  obtain ⟨K, hk, hz⟩ := C.factor _ (hU.inf hV) a h
  rw [← boxOut_map]
  refine (C.le_boxOut (X := U ⊓ K) (by simp [hu, hk]) _).trans
    (boxOut_mono_left ?_)
  rintro z ⟨hzu,hzk⟩
  obtain ⟨w, hw⟩ := hz z hzk
  rw [← hf] at hw
  have : f w ∈ U := by simpa using U.sub_mem hzu hw.1
  exact Submodule.mem_sup.mpr ⟨_, ⟨w, this, rfl⟩, _, hw.2, add_sub_cancel ..⟩

private lemma shift_balls {r : ι → Reading p X} (hr : ∀ i, (r i).Valid) (u : ι → ℝ)
    (a : ℚ) (ha : 0 ≤ a) :
    (balls r (fun i => u i + a * Real.log p)).comap
      (boxBracket p a • LinearMap.id) = balls r u := by
  ext
  simp [balls, (hr _).bracket ha]

/-- Quantitative baseline removal. Two families of readings: old information free at
depths with baseline; new information to buy at depths with the same baseline. Then
the cost is bounded by length at *unshifted* depths.
-/
theorem baseline [Finite ι] [Finite κ] {g : ℝ} (hg : 0 ≤ g) (h : C.Baseline g)
    {r : ι → Reading p X} {s : κ → Reading p X}
    (hr : ∀ i, (r i).Valid) (hs : ∀ j, (s j).Valid)
    (u : ι → ℝ) (v : κ → ℝ)
    (hu : ∀ i, ENNReal.ofReal (u i + g) ≤ C.depth (r i)) :
    C (balls s (fun j => v j + g)) ≤ boxOut p (balls r u) (balls s v) := by
  have step (a : ℚ) (ha : 0 ≤ a) (ha' : a * Real.log p ≤ g) :
      C (balls s (fun j => v j + a * Real.log p)) ≤ boxOut p (balls r u) (balls s v) := by
    rw [← shift_balls hr u a ha, ← shift_balls hs v a ha]
    refine C.compare (torsion_iInf fun i => (hr i).torsion _)
      (torsion_iInf fun j => (hs j).torsion _) ?_ _ (h.mono ha') _ (fun _ => rfl)
    exact (C.iInf_eq_zero _).mpr fun i =>
      (C.le_depth (hr i)).mp ((ENNReal.ofReal_le_ofReal
        (add_le_add le_rfl ha')).trans (hu i))
  rcases hg.eq_or_lt with rfl | hg
  · simpa using step 0 le_rfl (by simp)
  obtain ⟨a, l, ha⟩ := exists_depth_approach p g
  have hl : Tendsto (fun n j => v j + a n * Real.log p)
      atTop (𝓝 (fun j => v j + g)) := tendsto_pi_nhds.mpr fun j => l.const_add (v j)
  refine le_of_tendsto ((C.continuous_balls hs).continuousAt.tendsto.comp hl) ?_
  filter_upwards [l.eventually (lt_mem_nhds hg)] with n hn
  exact step _ ((depth_nonneg p).mp hn.le) (ha n).le

theorem baseline_imp [Finite ι] {g : ℝ} (hg : 0 ≤ g) (h : C.Baseline g)
    {r : ι → Reading p X} {s : Reading p X}
    (hr : ∀ i, (r i).Valid) (hs : s.Valid)
    (u : ι → ℝ) (v : ℝ)
    (hu : ∀ i, ENNReal.ofReal (u i + g) ≤ C.depth (r i))
    (imp : boxOut p (balls r u) (s.ball v) = 0) :
    ENNReal.ofReal (v + g) ≤ C.depth s := by
  have hb := C.baseline hg h hr (s := fun _ : Unit => s) (fun _ => hs) u (fun _ => v) hu
  unfold balls at imp
  simpa only [balls, iInf_const, imp, nonpos_iff_eq_zero, ← C.le_depth hs] using hb

theorem Baseline.le_depth {C : Capacity p (X → A)} {g : ℝ}
    (h : C.Baseline g) (hr : r.Valid) :
    ENNReal.ofReal g ≤ C.depth r := by
  rcases le_total g 0 with hg|hg
  · simp [ENNReal.ofReal_of_nonpos hg]
  rw [← zero_add g]
  exact C.baseline_imp hg h (r := Empty.elim) (fun i => i.elim) hr
    Empty.elim 0 (fun i => i.elim) (by rw [hr.ball_top le_rfl, boxOut_top_right])

theorem depth_model [Finite ι] {s : ι → Reading p X} {e : ι → ℝ}
    (hr : r.Valid) (hs : ∀ i, (s i).Valid) (h : r.ball d = balls s e) :
    ENNReal.ofReal d ≤ C.depth r ↔ ∀ i, ENNReal.ofReal (e i) ≤ C.depth (s i) := by
  simp only [C.le_depth hr, C.le_depth (hs _), h, balls, iInf_eq_zero]

omit [Finite X] in
theorem depth_map {Y : Type} (f : (X → A) →ₗ[A] (Y → A)) (s : Reading p Y) :
    (C.map f).depth s = C.depth (s.comap f) := by rfl

end Capacity
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
