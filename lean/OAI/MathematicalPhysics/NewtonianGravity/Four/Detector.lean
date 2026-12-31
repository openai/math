module

public import OAI.MathematicalPhysics.NewtonianGravity.Four.Readings
public import OAI.MathematicalPhysics.NewtonianGravity.Four.Windows
public import OAI.MathematicalPhysics.NewtonianGravity.One.Specs
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import OAI.MathematicalPhysics.NewtonianGravity.Four.Randomness
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Four.Detector

open Filter MeasureTheory Asymptotics
open scoped Topology

@[expose] public section

structure IncreasesTo {α : Type} [Preorder α] (a : α → ℝ) (s : ℝ) : Prop where
  mono : Monotone a
  tendsto : Tendsto a atTop (𝓝 s)

lemma IncreasesTo.le {α : Type} [Preorder α] [IsDirectedOrder α] {a : α → ℝ} {s : ℝ}
    (ha : IncreasesTo a s) (x : α) : a x ≤ s :=
  ha.mono.ge_of_tendsto ha.tendsto x

/-- Increases to the point `s`, computably. -/
structure Approximates {α : Type} [Rep α] [Preorder α] (o : Oracle) (s : ℝ) (a : α → ℝ) :
    Prop extends IncreasesTo a s where
  comp : Comp o a

/-- `m k` is a radius good to precision `2⁻¹ ^ k`. Zero radius allowed. -/
def Modulus (s : ℝ) (a : ℝ → ℝ) (m : ℕ → ℕ) : Prop :=
  ∀ k, s - a (m k) ≤ 2⁻¹ ^ k

/-- A common positive modulus can be computed. -/
def Common (p : Oracle) (s : ℝ) (a b : ℝ → ℝ) (c : ℝ × ℝ → ℝ) : Prop :=
  ∃ m : ℕ → ℕ, Comp p m ∧ (∀ k, 0 < m k) ∧ Modulus s a m ∧ Modulus s b m ∧
    Modulus s (fun r ↦ c (r, r)) m

/-- Nondecreasing radii becoming arbitrarily large, computable in the oracle. -/
structure Radii (o : Oracle) (r : ℕ → ℝ) : Prop where
  comp : Comp o r
  mono : Monotone r
  tends : Tendsto r atTop atTop

/-- Error exceeding any nonincreasing computable decay to zero. -/
structure Slow (o : Oracle) (e : ℕ → ℝ) : Prop where
  pos : ∀ n, 0 < e n
  dominates (ε : ℕ → ℝ) (h : Comp o ε) (hp : ∀ n, 0 < ε n) (ha : Antitone ε)
    (h0 : Tendsto ε atTop (𝓝 0)) : Tendsto (fun n ↦ e n / ε n) atTop atTop
  mul : Tendsto (fun n : ℕ ↦ (n : ℝ) * e n) atTop atTop
  eventually : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / n < e n

structure Errors (o : Oracle) (eA eB eC : ℕ → ℝ) : Prop where
  ab : eA ~[atTop] eB
  bc : eB ~[atTop] eC
  slow_a : Slow o eA
  slow_b : Slow o eB
  slow_c : Slow o eC
  both : Tendsto (fun n ↦ (eA n + eB n - eC n) / eC n) atTop (𝓝 1)

/-- Conclusions when `N ≥ 6` and the density hypothesis holds. -/
structure Large (o : Oracle) (s : ℝ) (a b : ℝ → ℝ) (c : ℝ × ℝ → ℝ) : Prop where
  omega : IsOmega o s
  mem : s ∈ Set.Ioo 0 1
  random : MLRandom o volume (1 - s)
  cost (m : ℕ → ℕ)
    (h : Modulus s a m ∨ Modulus s b m ∨ Modulus s (fun r ↦ c (r, r)) m) :
    Comp (ojoin o m) (jump o) ∧ ¬ Comp o m
  common : Common (jump o) s a b c
  errors (r u : ℕ → ℝ) (hr : Radii o r) (hu : Radii o u) :
    Errors o (fun n ↦ s - a (r n)) (fun n ↦ s - b (u n)) (fun n ↦ s - c (r n, u n))

/-- The detector conclusion for the three tests `a, b, c`. -/
structure Law (N : ℕ) (D : Prop) (o : Oracle) (s : ℝ)
    (a b : ℝ → ℝ) (c : ℝ × ℝ → ℝ) : Prop where
  position : Approximates o s a
  velocity : Approximates o s b
  joint : Approximates o s c
  small : N ≤ 5 → s = 1 ∧ Common o s a b c
  large : 6 ≤ N → D → Large o s a b c

end

/-! ## Abstract derivation -/

namespace Approximates

variable {α β : Type} [Rep α] [Preorder α] [Rep β] [Preorder β] {o p : Oracle} {s : ℝ}

public lemma along {a : α → ℝ} (ha : Approximates o s a) (g : β → α)
    (hg : Comp o g) (hm : Monotone g) (ht : Tendsto g atTop atTop) :
    Approximates o s (fun n ↦ a (g n)) :=
  ⟨⟨ha.mono.comp hm, ha.tendsto.comp ht⟩, ha.comp.comp hg⟩

lemma diag {c : ℝ × ℝ → ℝ} (hc : Approximates o s c) :
    Approximates o s (fun r ↦ c (r, r)) :=
  hc.along (fun r ↦ (r, r)) (by effective) (fun _ _ h ↦ ⟨h, h⟩)
    (by rw [← prod_atTop_atTop_eq]; exact tendsto_id.prodMk tendsto_id)

/-- Given the exact limit, search in parallel for an integer radius with a strict
certificate. -/
lemma modulus {a : ℝ → ℝ} (ha : Approximates o s a) (hp : Comp p o) (hs : Comp p s) :
    ∃ m, Comp p m ∧ (∀ k, 0 < m k) ∧ Modulus s a m := by
  have hac := ha.comp.mono hp
  have h : Comp p (fun k n : ℕ ↦ 0 < n ∧ s - a n < 2⁻¹ ^ k) := by
    effective
    exact fun _ ↦ two_ne_zero
  have ht : Tendsto (fun n : ℕ ↦ s - a n) atTop (𝓝 0) := by
    rw [← sub_self s]
    exact tendsto_const_nhds.sub (ha.tendsto.comp tendsto_natCast_atTop_atTop)
  obtain ⟨m, hm, hgood⟩ := h.search fun k ↦
    ((eventually_gt_atTop 0).and (ht.eventually (gt_mem_nhds (by positivity)))).exists
  exact ⟨m, hm, fun k ↦ (hgood k).1, fun k ↦ (hgood k).2.le⟩

lemma common {a b : ℝ → ℝ} {c : ℝ × ℝ → ℝ} (hc : Approximates o s c)
    (h : ∀ r, c (r, r) ≤ a r ∧ c (r, r) ≤ b r)
    (hp : Comp p o) (hs : Comp p s) :
    Common p s a b c := by
  obtain ⟨m, hm, hm0, hm'⟩ := hc.diag.modulus hp hs
  exact ⟨m, hm, hm0, fun k ↦ (sub_le_sub_left (h _).1 _).trans (hm' k),
    fun k ↦ (sub_le_sub_left (h _).2 _).trans (hm' k), hm'⟩

/-- Conversely, evaluating just one such test at radii given by a modulus
provides approximations to the limit with certified error. -/
lemma of_modulus {a : ℝ → ℝ} (ha : Approximates o s a) (hp : Comp p o)
    {m} (hm : Modulus s a m) (hm' : Comp p m) :
    Comp p s := by
  suffices h : Comp p (fun _ : ℕ ↦ s) from h.app (x := 0) (by effective)
  have hac := ha.comp.mono hp
  apply Comp.of_error (s := fun _ k ↦ a (m k)) (e := fun _ k ↦ 2⁻¹ ^ k)
  · effective
  · effective
    exact fun _ ↦ two_ne_zero
  · intro _ k
    rw [abs_of_nonneg (sub_nonneg.mpr (ha.le _))]
    exact hm k
  · intro _ ε hε
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (one_lt_two (α := ℝ)))
    exact (ht.eventually (gt_mem_nhds hε)).exists

lemma cost {a : ℝ → ℝ} (ha : Approximates o s a) (hΩ : IsOmega o s)
    {m} (hm : Modulus s a m) :
    Comp (ojoin o m) (jump o) ∧ ¬ Comp o m :=
  ⟨hΩ.jump_comp Comp.ojoin_left (ha.of_modulus Comp.ojoin_left hm Comp.ojoin_right),
    fun h ↦ hΩ.not_comp (ha.of_modulus Comp.orcl hm h)⟩

variable {a b : ℕ → ℝ}

public lemma strict (ha : Approximates o s a) (hs : MLRandom o volume s) (n : ℕ) :
    0 < s - a n := by
  refine sub_pos.mpr ((ha.le n).lt_of_ne fun h ↦ hs.not_comp ?_)
  rw [← h]
  exact ha.comp.app (by effective)

public lemma ratio (ha : Approximates o s a) (hb : Approximates o s b)
    (hs : MLRandom o volume s) :
    (fun n ↦ s - a n) ~[atTop] (fun n ↦ s - b n) :=
  hs.ratio a b ha.comp hb.comp ha.mono hb.mono ha.tendsto hb.tendsto

/-- Also compare with `a - ε`. It is another increasing approximation,
so the difference of the errors, `ε`, divided by the original error tends to zero. -/
lemma dominates (ha : Approximates o s a) (hs : MLRandom o volume s)
    (ε : ℕ → ℝ) (h : Comp o ε) (hp : ∀ n, 0 < ε n) (hm : Antitone ε)
    (h0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n ↦ (s - a n) / ε n) atTop atTop := by
  have hb : Approximates o s (fun n ↦ a n - ε n) := by
    have hac := ha.comp
    refine ⟨⟨fun _ _ i ↦ sub_le_sub (ha.mono i) (hm i), ?_⟩, by effective⟩
    simpa only [sub_zero] using ha.tendsto.sub h0
  have ht : Tendsto (fun n ↦ ε n / (s - a n)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,
      .of_forall fun n ↦ div_pos (hp n) (ha.strict hs n)⟩
    simpa only [Pi.sub_apply, sub_sub_sub_cancel_left, sub_sub_cancel]
      using (hb.ratio ha hs).isLittleO.tendsto_div_nhds_zero
  exact ht.inv_tendsto_nhdsGT_zero.congr (fun _ ↦ inv_div _ _)

lemma mul (ha : Approximates o s a) (hs : MLRandom o volume s) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (s - a n)) atTop atTop := by
  have h : Tendsto (fun n : ℕ ↦ (s - a n) / (1 / ((n : ℝ) + 1))) atTop atTop := by
    refine ha.dominates hs _ ?_ (fun _ ↦ by positivity) (fun _ _ h ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    · effective
      intro _
      positivity
    · exact one_div_le_one_div_of_le (by positivity)
        (add_le_add_left (Nat.cast_le.mpr h) _)
  refine (h.atTop_add (tendsto_const_nhds (x := s) |>.sub ha.tendsto).neg).congr fun n ↦ ?_
  rw [one_div, div_inv_eq_mul, mul_comm _ (_ + _), add_mul, one_mul, add_neg_cancel_right]

public lemma slow (ha : Approximates o s a) (hs : MLRandom o volume s) :
    Slow o (fun n ↦ s - a n) := by
  have hm := ha.mul hs
  refine ⟨ha.strict hs, ha.dominates hs, hm, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hm.eventually (eventually_gt_atTop 1)] with n hn h
  exact (div_lt_iff₀' (show (0 : ℝ) < n from Nat.cast_pos.mpr hn)).mpr h

lemma errors {c : ℕ → ℝ} (ha : Approximates o s a) (hb : Approximates o s b)
    (hc : Approximates o s c) (hs : MLRandom o volume s) :
    Errors o (fun n ↦ s - a n) (fun n ↦ s - b n) (fun n ↦ s - c n) := by
  have hab := ha.ratio hb hs
  have hbc := hb.ratio hc hs
  refine ⟨hab, hbc, ha.slow hs, hb.slow hs, hc.slow hs, ?_⟩
  simp only [add_sub_assoc]
  have h := (hab.trans hbc).add_isLittleO hbc.isLittleO
  exact (isEquivalent_iff_tendsto_one (.of_forall fun n ↦ (hc.strict hs n).ne')).mp h

end Approximates

lemma law {o : Oracle} {N : ℕ} {D : Prop} {s : ℝ} {a b : ℝ → ℝ} {c : ℝ × ℝ → ℝ}
    (ha : Approximates o s a) (hb : Approximates o s b) (hc : Approximates o s c)
    (h : ∀ r, c (r, r) ≤ a r ∧ c (r, r) ≤ b r)
    (h₁ : N ≤ 5 → s = 1) (h₂ : 6 ≤ N → D → IsOmega o s) :
    Law N D o s a b c := by
  refine ⟨ha, hb, hc, fun hn ↦ ?_, fun hn hd ↦ ?_⟩
  · exact ⟨h₁ hn, hc.common h Comp.orcl (by rw [h₁ hn]; effective)⟩
  have hΩ := h₂ hn hd
  have hs := hΩ.random
  refine ⟨hΩ, hΩ.mem_Ioo, ?_, ?_, hc.common h Comp.orcl.toJump hΩ.comp_jump, ?_⟩
  · rw [sub_eq_neg_add, ← neg_one_mul s]
    exact hs.affine (by effective) (by effective) (neg_ne_zero.mpr one_ne_zero)
  · rintro m (hm | hm | hm)
    · exact ha.cost hΩ hm
    · exact hb.cost hΩ hm
    · exact hc.diag.cost hΩ hm
  · intro r u hr hu
    refine (ha.along r hr.comp hr.mono hr.tends).errors (hb.along u hu.comp hu.mono hu.tends)
      (hc.along (fun n ↦ (r n, u n)) ?_ (fun _ _ h ↦ ⟨hr.mono h, hu.mono h⟩) ?_) hs
    · have := hr.comp
      have := hu.comp
      effective
    · rw [← prod_atTop_atTop_eq]
      exact hr.tends.prodMk hu.tends

/-! ## Exhaustion and counting the missed survivors -/

section

open Set

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (s : Set X)

lemma exhaust {α : Type} [Preorder α] [(atTop : Filter α).IsCountablyGenerated]
    (a : α → Set X) (ha : Monotone a) (hs : ∀ i, a i ⊆ s)
    (he : ∀ x ∈ s, ∃ i, x ∈ a i) :
    IncreasesTo (fun i ↦ μ.real (a i)) (μ.real s) := by
  refine ⟨fun _ _ h ↦ measureReal_mono (ha h), ?_⟩
  have eq : (⋃ i, a i) = s :=
    (iUnion_subset hs).antisymm (fun x hx ↦ mem_iUnion.mpr (he x hx))
  rw [← eq]
  exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop ha)

lemma missed (a b : Set X) (ha : a ⊆ s) (hb : b ⊆ s) (ma : MeasurableSet a)
    (mb : MeasurableSet b) :
    μ.real (s \ (a ∩ b)) = μ.real s - μ.real (a ∩ b) ∧
    μ.real (s \ (a ∪ b)) = (μ.real s - μ.real a) + (μ.real s - μ.real b) -
      (μ.real s - μ.real (a ∩ b)) := by
  refine ⟨measureReal_sdiff (inter_subset_left.trans ha) (ma.inter mb), ?_⟩
  rw [measureReal_sdiff (union_subset ha hb) (ma.union mb),
    eq_sub_of_add_eq (measureReal_union_add_inter mb)]
  abel

end

/-! ## The Newtonian experiment -/

open Set

variable {N d : ℕ} (m : Mass (Fin N)) (l : Level d) (μ : Measure (Phase (Fin N) d)) (t : ℝ)

@[expose] public section

def survival : ℝ := μ.real ((m.vf d).source t)

abbrev DetectorLaw (o : Oracle) : Prop :=
  Law N (PosDensity μ (m.vol l) (m.locus l)) o (survival m μ t)
    (detectPos m μ t) (detectVel m μ t) (Function.uncurry (detectBoth m μ t))

structure Conclusion : Prop where
  exhausting_pos : IncreasesTo (detectPos m μ t) (survival m μ t)
  exhausting_vel : IncreasesTo (detectVel m μ t) (survival m μ t)
  exhausting_both : IncreasesTo (Function.uncurry (detectBoth m μ t)) (survival m μ t)
  closed_pos (r : ℝ) : detectPos m μ t r =
    μ.real {z | z ∈ (m.vf d).source t ∧ ((m.vf d).flow t z).1 ∈ closedCube r}
  closed_vel (u : ℝ) : detectVel m μ t u =
    μ.real {z | z ∈ (m.vf d).source t ∧ ((m.vf d).flow t z).2 ∈ closedCube u}
  closed_both (r u : ℝ) : detectBoth m μ t r u =
    μ.real {z | z ∈ (m.vf d).source t ∧ ((m.vf d).flow t z).1 ∈ closedCube r ∧
      ((m.vf d).flow t z).2 ∈ closedCube u}
  rebased {o : Oracle} (h : Comp o (volumeOracle m l)) (h' : Comp (volumeOracle m l) o)
    (ht : t ≠ 0) (hμ : Comp o μ) (hc : Comp o t) :
    DetectorLaw m l μ t o
  rectangles (hl : l = .lab) {o : Oracle} (h : Comp o (volumeOracle m l)) (hμ : Comp o μ) :
    Comp o (detectRectPos m μ) ∧ Comp o (detectRectVel m μ) ∧ Comp o (detectRectBoth m μ)

def AllDetectorLaw : Prop :=
  ∀ {N d : ℕ} {m : Mass (Fin N)} {l : Level d} {μ : Measure (Phase (Fin N) d)}
    [IsProbabilityMeasure μ], Setup m d → m.Admissible l → μ ≪ m.vol l →
    ∀ t : ℝ, Conclusion m l μ t

variable {m l μ t} in
/-- See `Law` and its components for the precise computational assertions.
`DetectorLaw` simply specializes it to the indicated detector probabilities etc. -/
theorem Conclusion.law (h : Conclusion m l μ t)
    (ht : t ≠ 0) (hμ : Comp (volumeOracle m l) μ) (hc : Comp (volumeOracle m l) t) :
    DetectorLaw m l μ t (volumeOracle m l) :=
  h.rebased Comp.orcl Comp.orcl ht hμ hc

end

variable {m μ t} in
public theorem AllDetectorLaw.lab (h : AllDetectorLaw) (he : Experiment m μ)
    (ht : t ≠ 0) (hc : Comp (massOracle m) t) :
    Conclusion m .lab μ t ∧ DetectorLaw m .lab μ t (massOracle m) := by
  have := he.prob
  have h' := h he.toSetup (by trivial) he.density.ac t
  exact ⟨h', h'.law ht he.comp hc⟩

variable [IsProbabilityMeasure μ]

lemma exhausting_one (p : Phase (Fin N) d → Config (Fin N) d) :
    IncreasesTo (fun r ↦ μ.real {z | z ∈ (m.vf d).source t ∧ p ((m.vf d).flow t z) ∈ cube r})
      (survival m μ t) :=
  exhaust μ ((m.vf d).source t) _
    (fun _ _ h _ hz ↦ ⟨hz.1, cube_mono h hz.2⟩) (fun _ _ hz ↦ hz.1)
    (fun _ hz ↦ ⟨_, hz, mem_cube_of_norm_lt _ (lt_add_one _)⟩)

lemma exhausting_both :
    IncreasesTo (Function.uncurry (detectBoth m μ t)) (survival m μ t) := by
  unfold Function.uncurry detectBoth
  exact exhaust μ ((m.vf d).source t) _
    (fun _ _ h _ hz ↦ ⟨hz.1, cube_mono h.1 hz.2.1, cube_mono h.2 hz.2.2⟩)
    (fun _ _ hz ↦ hz.1)
    (fun z hz ↦ ⟨(‖((m.vf d).flow t z).1‖ + 1, ‖((m.vf d).flow t z).2‖ + 1), hz,
      mem_cube_of_norm_lt _ (lt_add_one _), mem_cube_of_norm_lt _ (lt_add_one _)⟩)

lemma both_le (r u : ℝ) :
    detectBoth m μ t r u ≤ detectPos m μ t r ∧ detectBoth m μ t r u ≤ detectVel m μ t u := by
  unfold detectBoth detectPos detectVel
  exact ⟨measureReal_mono (fun _ hz ↦ ⟨hz.1, hz.2.1⟩),
    measureReal_mono (fun _ hz ↦ ⟨hz.1, hz.2.2⟩)⟩

/-- Among survivors, the probabilities of missing at least one window, and of
missing both. These are the denominator and numerator in `Errors.both`. -/
public theorem missed_survivors (r u : ℝ) :
    let a := {z | z ∈ (m.vf d).source t ∧ ((m.vf d).flow t z).1 ∈ cube r}
    let b := {z | z ∈ (m.vf d).source t ∧ ((m.vf d).flow t z).2 ∈ cube u}
    μ.real ((m.vf d).source t \ (a ∩ b)) = survival m μ t - detectBoth m μ t r u ∧
    μ.real ((m.vf d).source t \ (a ∪ b)) =
      (survival m μ t - detectPos m μ t r) + (survival m μ t - detectVel m μ t u) -
      (survival m μ t - detectBoth m μ t r u) := by
  intro a b
  have hs := ((m.vf d).isOpen_source t).measurableSet
  have hf := (m.vf d).measurable_flow_const t
  have hab : detectBoth m μ t r u = μ.real (a ∩ b) := by
    unfold detectBoth
    refine congrArg μ.real (Set.ext fun z ↦ ?_)
    exact ⟨fun ⟨h, ha, hb⟩ ↦ ⟨⟨h, ha⟩, h, hb⟩, fun ⟨ha, hb⟩ ↦ ⟨ha.1, ha.2, hb.2⟩⟩
  rw [hab]
  exact missed μ ((m.vf d).source t) a b (fun _ hz ↦ hz.1) (fun _ hz ↦ hz.1)
    (hs.inter (hf.fst (isOpen_cube r).measurableSet))
    (hs.inter (hf.snd (isOpen_cube u).measurableSet))

variable {m l μ t} (hex : One.Exclusions)
  (hs : AllSurvivalOmega) (h : Setup m d) (hl : m.Admissible l) (hac : μ ≪ m.vol l)
include hex h hl hac

lemma complete (hn : N ≤ 5) : survival m μ t = 1 := by
  have ha := (hex h.count h.dim h.pos h.total hl).ae_complete hn
  unfold survival
  refine (measureReal_congr ?_).trans (probReal_univ (μ := μ))
  filter_upwards [ha.filter_mono hac.ae_le] with z hz
  exact propext ⟨fun _ ↦ trivial, fun _ ↦ completeEnds_subset_source t (mem_completeEnds.mpr hz)⟩

include hs

lemma detector_law {o : Oracle} (ho : Comp o (volumeOracle m l)) (hp : Comp (volumeOracle m l) o)
    (ht : t ≠ 0) (hμ : Comp o μ) (hc : Comp o t) :
    DetectorLaw m l μ t o := by
  obtain ⟨ca, cb, cc⟩ := Detection.comp_cube h hl hac ((Comp.volumeOracle_masses m l).mono ho) hμ
  refine law ⟨exhausting_one m μ t Prod.fst, ca.app hc⟩ ⟨exhausting_one m μ t Prod.snd, cb.app hc⟩
    ⟨exhausting_both m μ t, (cc.app hc).uncurry⟩ (fun r ↦ both_le m μ t r r)
    (complete hex h hl hac) (fun hn hd ↦ ?_)
  have he : LevelExperiment m l μ := ⟨h, inferInstance, hd, hμ.mono hp⟩
  exact (hs he hn ht (hc.mono hp)).congr_oracle ho hp

lemma conclusion : Conclusion m l μ t := by
  have sub (r : ℝ) : (cube r : Set (Config (Fin N) d)) ⊆ closedCube r :=
    openRect_subset_closedRect _ _
  have aeWindow (r : ℝ) := (Faces.ae_cube h l t r).filter_mono hac.ae_le
  refine ⟨exhausting_one m μ t Prod.fst, exhausting_one m μ t Prod.snd, exhausting_both m μ t,
    ?_, ?_, ?_, detector_law hex hs h hl hac, ?_⟩
  · intro r
    apply measureReal_congr
    filter_upwards [aeWindow r] with z hz
    exact propext ⟨fun ⟨hs, hx⟩ ↦ ⟨hs, sub _ hx⟩, fun ⟨hs, hx⟩ ↦ ⟨hs, (hz hs).1 hx⟩⟩
  · intro u
    apply measureReal_congr
    filter_upwards [aeWindow u] with z hz
    exact propext ⟨fun ⟨hs, hx⟩ ↦ ⟨hs, sub _ hx⟩, fun ⟨hs, hx⟩ ↦ ⟨hs, (hz hs).2 hx⟩⟩
  · intro r u
    apply measureReal_congr
    filter_upwards [aeWindow r, aeWindow u] with z hr hu
    exact propext ⟨fun ⟨hs, hx, hv⟩ ↦ ⟨hs, sub _ hx, sub _ hv⟩,
      fun ⟨hs, hx, hv⟩ ↦ ⟨hs, (hr hs).1 hx, (hu hs).2 hv⟩⟩
  · rintro rfl o ho hμ
    exact Detection.comp_rect h hac ((Comp.volumeOracle_masses m .lab).mono ho) hμ

omit h hl hac

public theorem allDetectorLaw : AllDetectorLaw :=
  fun h hl hac _ ↦ conclusion hex hs h hl hac

end OAI.MathematicalPhysics.NewtonianGravity.Four.Detector
