module

import OAI.MathematicalPhysics.NewtonianGravity.LevelInvariance
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Small
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Radial
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dynamics
import OAI.MathematicalPhysics.NewtonianGravity.Cluster
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import OAI.MathematicalPhysics.NewtonianGravity.Volume
import OAI.MathematicalPhysics.NewtonianGravity.Angular.PolarDensity
import OAI.MathematicalPhysics.NewtonianGravity.Disintegration

public import OAI.MathematicalPhysics.NewtonianGravity.Mass.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.Level

/-!
# Collision nullity

As in Paper I §2.4, we prove this on each centered joint level in dimensions 2 and 3,
for three or more bodies. Other levels then follow by transfer (see `Volumes`).

We also prove here nullity in ambient volume in higher dimensions. After the occupation
bound, that case needs only the simple volume estimate on boxes.
-/

noncomputable section

/-!
## Targets near a collision

Paper I §2.4. Use windows of remaining time comparable to `h³`; a positive fraction is
spent in a target box, with internal modes of position scale `h²` and velocity scale
`h⁻¹`, exterior modes bounded, and large potential.

This file proves the collision nullity principle, separating:

* `Occupation`: trajectory estimate implying a lower bound on target occupancy;
* `SmallTargets`: volume estimate O(`h^4`) on the target itself.

As in the paper, it is the comparison (via invariance) between integrated time in
small targets and their volume that gives nullity. Here `h` tends to zero through the
positive reals.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Mass.Impact

open Set Filter Topology MeasureTheory

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {d : ℕ}

/-- Position scale. -/
def width (s : Finset κ) (h : ℝ) (k : κ) := if k ∈ s then h ^ 2 else 1

/-- Velocity scale. -/
def speed (s : Finset κ) (h : ℝ) (k : κ) := if k ∈ s then h⁻¹ else 1

def box (s : Finset κ) (B h : ℝ) : Set (Modes κ d) :=
  {y | ∀ k, ‖(y k).1‖ < B * width s h k ∧ ‖(y k).2‖ < B * speed s h k}

def target (m : Mass ι) (j : Jacobi ι κ) (s : Finset κ) (B h : ℝ) : Set (Phase ι d) :=
  {z | z ∈ ordinary ∧ (B * h ^ 2)⁻¹ < m.U z.1 ∧
    ‖m.com z‖ < B ∧ j.read m z ∈ box s B h}

def SmallTargets (κ : Type) [Fintype κ] [DecidableEq κ] (m : Mass ι) (l : Level d) : Prop :=
  ∀ (j : Jacobi ι κ) (s : Finset κ), s.Nonempty → ∀ B : ℝ, 1 ≤ B →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ),
      m.vol l (target m j s B h) ≤ ENNReal.ofReal (C * h ^ 4)

def stay (m : Mass ι) (a : Side) (S : Set (Phase ι d)) (B : ℝ) (z : Phase ι d) :=
  volume {t ∈ Icc 0 B | a.time t ∈ (m.vf d).times z ∧ (m.vf d).flow (a.time t) z ∈ S}

def Occupation (κ : Type) [Fintype κ] [DecidableEq κ] (m : Mass ι) (d : ℕ) : Prop :=
  ∀ (a : Side) (z : Phase ι d), m.Collision a z →
    ∃ (j : Jacobi ι κ) (s : Finset κ), s.Nonempty ∧ ∃ N : ℕ, 1 ≤ N ∧
      ∀ᶠ h in 𝓝[>] (0 : ℝ),
        ENNReal.ofReal (h ^ 3) ≤ stay m a (target m j s N h) N z

lemma isOpen_box (s : Finset κ) (B h : ℝ) : IsOpen (box (d := d) s B h) := by
  rw [box, ofPred_forall]
  refine isOpen_iInter_of_finite fun k => ?_
  have hc : Continuous (fun y : Modes κ d => y k) := continuous_apply k
  exact (isOpen_lt hc.fst.norm continuous_const).inter (isOpen_lt hc.snd.norm continuous_const)

variable {m : Mass ι} {l : Level d} {S : Set (Phase ι d)}

lemma isOpen_target (m : Mass ι) (j : Jacobi ι κ) (s : Finset κ) (B h : ℝ) :
    IsOpen (target (d := d) m j s B h) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨ho, hu, hc, hb⟩
  have hU : ContinuousAt (fun x : Phase ι d => m.U x.1) z :=
    ((m.contDiffAt_U (n := 1) ho).continuousAt).comp continuousAt_fst
  filter_upwards [isOpen_ordinary.mem_nhds ho, hU (Ioi_mem_nhds hu),
    (m.com.continuous.norm.tendsto z) (Iio_mem_nhds hc),
    ((j.read m).continuous.tendsto z) ((isOpen_box s B h).mem_nhds hb)]
    with x h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

omit [DecidableEq ι] in
lemma stay_bound (hm : m.Pos) (l : Level d) (a : Side) (hs : IsOpen S)
    (B : ℝ) (ε : ENNReal) :
    ε * m.vol l {z | ε ≤ stay m a S B z} ≤ m.vol l S * ENNReal.ofReal B := by
  let X := m.vf d
  let R : Set (Phase ι d × ℝ) := {p | p.2 ∈ Icc 0 B ∧ (a.time p.2, p.1) ∈
    X.domain ∩ Function.uncurry X.flow ⁻¹' S}
  have hR : MeasurableSet R :=
    (measurableSet_Icc.preimage measurable_snd).inter
      (((X.continuousOn_flow.isOpen_inter_preimage X.isOpen_domain hs).preimage
        ((a.continuous_time.comp continuous_snd).prodMk continuous_fst)).measurableSet)
  refine le_trans (mul_meas_ge_le_lintegral
    (measurable_measure_prodMk_left (ν := volume) hR) ε) ?_
  rw [← Measure.prod_apply hR, Measure.prod_apply_symm hR]
  calc
    _ ≤ ∫⁻ t, (Icc 0 B).indicator (fun _ => m.vol l S) t := by
      apply lintegral_mono
      intro t
      dsimp only
      by_cases ht : t ∈ Icc 0 B
      · rw [indicator_of_mem ht]
        refine (measure_mono (t := X.source (a.time t) ∩ X.flow (a.time t) ⁻¹' S)
          (fun z hz => hz.2)).trans ?_
        rw [(hm.carries_flow l (a.time t)).measure_preimage S]
        exact measure_mono inter_subset_right
      · have he : (fun z => (z, t)) ⁻¹' R = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun z hz => ht hz.1
        rw [he, measure_empty]
        exact zero_le
    _ = _ := by
      rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, sub_zero]

lemma ae_not_eventually {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (P : ℝ → α → Prop) (C : ℝ)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), μ {x | P r x} ≤ ENNReal.ofReal (C * r)) :
    ∀ᵐ x ∂μ, ¬ ∀ᶠ r in 𝓝[>] (0 : ℝ), P r x := by
  obtain ⟨r, hr⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  have ht : Tendsto (fun n => ENNReal.ofReal (C * r n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((hr.mono_right nhdsWithin_le_nhds).const_mul C)
  have hh : ∀ᵐ x ∂μ, ∀ N, ¬∀ n ≥ N, P (r n) x := by
    rw [ae_all_iff]
    intro N
    rw [ae_iff]
    simp only [not_not]
    refine nonpos_iff_eq_zero.mp (ge_of_tendsto ht ?_)
    filter_upwards [eventually_ge_atTop N, hr.eventually h] with n hn hv
    exact le_trans (measure_mono (fun _ hx => hx n hn)) hv
  filter_upwards [hh] with x hx he
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hr.eventually he)
  exact hx N hN

omit [DecidableEq κ] in
lemma countable_jacobi : Countable (Jacobi ι κ) := by
  have : Countable (Mode ι) :=
    Function.Injective.countable
      (f := fun a : Mode ι => (a.left, a.right))
      fun _ _ h => Mode.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2
  exact Function.Injective.countable (f := Jacobi.mode)
    (fun _ _ h => Jacobi.ext h)

lemma null_of_smallTargets (hm : m.Pos) (hocc : Occupation κ m d)
    (ht : SmallTargets κ m l) (a : Side) :
    m.vol l {z | m.Collision a z} = 0 := by
  have : Countable (Jacobi ι κ) := countable_jacobi
  have hh : ∀ᵐ z ∂m.vol l,
      ∀ (j : Jacobi ι κ) (s : Finset κ), s.Nonempty → ∀ N : ℕ, 1 ≤ N →
      ¬ ∀ᶠ h in 𝓝[>] (0 : ℝ),
        ENNReal.ofReal (h ^ 3) ≤ stay m a (target m j s N h) N z := by
    simp only [ae_all_iff]
    intro j s hs N hN
    obtain ⟨C, hC, hc⟩ := ht j s hs N (by exact_mod_cast hN)
    refine ae_not_eventually _ (C * N) ?_
    filter_upwards [self_mem_nhdsWithin, hc] with h hp hv
    have hp3 : 0 < h ^ 3 := pow_pos hp _
    apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hp3).ne'
      ENNReal.ofReal_ne_top).mp
    refine (stay_bound hm l a (isOpen_target ..) _ _).trans ?_
    refine (mul_le_mul_left hv _).trans ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg hC (pow_nonneg (le_of_lt hp) _)),
      ← ENNReal.ofReal_mul hp3.le]
    exact ENNReal.ofReal_le_ofReal (by est)
  rw [← compl_compl {z | m.Collision a z}, ← mem_ae_iff]
  filter_upwards [hh] with z hz he
  obtain ⟨j, s, hs, N, hN, hw⟩ := hocc a z he
  exact hz j s hs N hN hw

end OAI.MathematicalPhysics.NewtonianGravity.Mass.Impact

/-!
## Collision occupation estimate

As in Paper I §2.4, use Jacobi coordinates adapted to the collision clusters and estimate
how much time is spent in small targets. Instead of radial weights we use time windows of
length comparable to `h³` at a comparable distance to collision.

From the rate in §2.1, displacement from the limiting configuration is O(`h²`) on such
a window. The inertia of this displacement is O(`h⁴`); its second derivative bounds
kinetic energy from above. By convexity, on an inner subwindow the first derivative
is O(`h`), so the time integral of kinetic energy is O(`h`). Thus for at least half the
inner window, velocities are O(`1/h`). Internal modes then fit in the small boxes, while
exterior velocities stay bounded by cancellation in separated subsystems.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Mass.Impact

open Set Filter Topology MeasureTheory

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {d : ℕ} {m : Mass ι} {q : Config ι d}

/-! ### Adapted Jacobi frame -/

def Internal (q : Config ι d) (w : Mode ι) :=
  ∃ x, ∀ i ∈ w.support, q i = x

def Sep (q : Config ι d) (a : Finset ι) :=
  ∀ i ∈ a, ∀ j ∉ a, q i ≠ q j

omit [Fintype ι] in
lemma left_support (w : Mode ι) : w.left ⊆ w.support :=
  Finset.subset_union_left

omit [Fintype ι] in
lemma right_support (w : Mode ι) : w.right ⊆ w.support :=
  Finset.subset_union_right

omit [Fintype ι] in
lemma below_support {w v : Mode ι} (h : w.Below v) : w.support ⊆ v.support :=
  h.elim (fun h => h.trans (left_support v)) (fun h => h.trans (right_support v))

def Shared (q : Config ι d) (x : V d) :=
  ∃ i j, q i = x ∧ q j = x ∧ i ≠ j

lemma exists_mode {x} (hx : Shared q x) :
    ∃ w : Mode ι, ∀ i, i ∈ w.support ↔ q i = x := by
  classical
  obtain ⟨i, j, hi, hj, hij⟩ := hx
  refine ⟨⟨{i}, {k | q k = x ∧ k ≠ i}, Finset.singleton_nonempty i,
    ⟨j, by simp [hj, hij.symm]⟩, by simp⟩, fun k => ?_⟩
  rcases eq_or_ne k i with rfl | h
  · simp [Mode.support, hi]
  · simp [Mode.support, h]

def Rooted (q : Config ι d) (j : Jacobi ι κ) :=
  ∀ x, Shared q x → ∃ k, ∀ i, i ∈ (j.mode k).support ↔ q i = x

lemma exists_rooted (hc : Fintype.card κ + 1 = Fintype.card ι)
    (hq : q ∉ regularConfig) :
    ∃ j : Jacobi ι κ, Rooted q j := by
  classical
  let R := Finset.univ.image q
  let S := R.filter (Shared q)
  have hcR : R.card < Fintype.card ι := by
    rw [← Finset.card_univ]
    refine lt_of_le_of_ne Finset.card_image_le fun he => hq ?_
    simpa [regularConfig] using Finset.card_image_iff.mp he
  obtain ⟨f⟩ : Nonempty (S ↪ κ) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe]
    exact (Finset.card_filter_le ..).trans (by omega)
  choose w hw using fun x : S => exists_mode (Finset.mem_filter.mp x.property).2
  have hp : Pairwise (fun x y => (w x).Compat (w y)) := fun x y h =>
    .inr (.inr (Finset.disjoint_left.mpr fun i hx hy =>
      h (Subtype.ext (((hw x i).mp hx).symm.trans ((hw y i).mp hy)))))
  obtain ⟨j, hj⟩ := Jacobi.exists_extension hc f f.injective w hp
  refine ⟨j, fun x hx => ?_⟩
  have hs : x ∈ S := by
    refine Finset.mem_filter.mpr ⟨?_, hx⟩
    obtain ⟨i, _, hi, _⟩ := hx
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
  refine ⟨f ⟨x, hs⟩, ?_⟩
  rw [hj]
  exact hw ⟨x, hs⟩

lemma rooted_sep {j : Jacobi ι κ} (hj : Rooted q j)
    {k} (hk : ¬Internal q (j.mode k)) :
    Sep q (j.mode k).left ∧ Sep q (j.mode k).right := by
  suffices h : ∀ i ∈ (j.mode k).support, ∀ l, i ≠ l → q i = q l →
      (i ∈ (j.mode k).left ∧ l ∈ (j.mode k).left) ∨
      (i ∈ (j.mode k).right ∧ l ∈ (j.mode k).right) by
    have hd := Finset.disjoint_left.mp (j.mode k).disjoint
    constructor
    · intro i hi l hl he
      exact (h i (left_support _ hi) l (by rintro rfl; exact hl hi) he).elim
        (fun hp => hl hp.2) (fun hp => hd hi hp.1)
    · intro i hi l hl he
      exact (h i (right_support _ hi) l (by rintro rfl; exact hl hi) he).elim
        (fun hp => hd hp.1 hi) (fun hp => hl hp.2)
  intro i hi l hil he
  obtain ⟨t, ht⟩ := hj (q l) ⟨i, l, he, rfl, hil⟩
  have hi' := (ht i).mpr he
  have hl' := (ht l).mpr rfl
  have hn : ¬(j.mode k).support ⊆ (j.mode t).support :=
    fun hs => hk ⟨q l, fun r hr => (ht r).mp (hs hr)⟩
  have hne : t ≠ k := by rintro rfl; exact hn (by rfl)
  rcases j.pairwise hne with hb | hb | hd
  · exact hb.imp (fun h => ⟨h hi', h hl'⟩) (fun h => ⟨h hi', h hl'⟩)
  · exact (hn (below_support hb)).elim
  · exact (Finset.disjoint_left.mp hd hi' hi).elim

lemma exists_adapted (hm : m.Pos)
    (hc : Fintype.card κ + 1 = Fintype.card ι) (hq : q ∉ regularConfig) :
    ∃ (j : Jacobi ι κ) (s : Finset κ), s.Nonempty ∧
      (∀ k ∈ s, (j.mode k).read m q = 0) ∧
      ∀ k ∉ s, Sep q (j.mode k).left ∧ Sep q (j.mode k).right := by
  classical
  obtain ⟨j, hj⟩ := exists_rooted hc hq
  refine ⟨j, Finset.univ.filter (fun k => Internal q (j.mode k)), ?_, ?_, ?_⟩
  · change ¬Function.Injective q at hq
    unfold Function.Injective at hq
    push Not at hq
    obtain ⟨i, l, he, hil⟩ := hq
    obtain ⟨k, hk⟩ := hj (q l) ⟨i, l, he, rfl, hil⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q l, fun r => (hk r).mp⟩⟩
  · intro k hk
    obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hk).2
    have h {s : Finset ι} (hne : s.Nonempty) (hs : s ⊆ (j.mode k).support) : m.center s q = v :=
      (m.center_congr (fun i hi => hv i (hs hi))).trans (hm.center_const hne _)
    rw [Mode.read, Mode.disp, smul_apply, sub_apply,
      h (j.mode k).left_nonempty (left_support _), h (j.mode k).right_nonempty (right_support _),
      sub_self, smul_zero]
  · intro k hk
    exact rooted_sep hj (by simpa using hk)

/-! ### Time window -/

def window (T h : ℝ) := Icc (T - 8 * h ^ 3) (T - h ^ 3)

/-- A convexity argument: if 0 ≤ f ≤ C h⁴ and f'' ≥ 0, then on a substantial part
of the window f'' is at most C/h² (up to an absolute constant). -/
lemma window_estimate {T h C : ℝ} (hh : 0 < h) (hC : 0 < C)
    {f g w : ℝ → ℝ} (hf : ∀ t ∈ window T h, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ window T h, HasDerivAt g (w t) t)
    (hw : ∀ t ∈ window T h, 0 ≤ w t)
    (hbound : ∀ t ∈ window T h, 0 ≤ f t ∧ f t ≤ C * h ^ 4) :
    ENNReal.ofReal (h ^ 3) ≤ volume {t ∈ window T h | w t ≤ C / h ^ 2} := by
  let l := T - 8 * h ^ 3
  let r := T - h ^ 3
  let a := l + h ^ 3
  let b := r - h ^ 3
  have hab : a ≤ b := by est +zeta [hh]
  have hla : l ≤ a := le_add_of_nonneg_right (pow_nonneg hh.le _)
  have hbr : b ≤ r := sub_le_self _ (pow_nonneg hh.le _)
  have ha : a ∈ window T h := ⟨hla, hab.trans hbr⟩
  have hb : b ∈ window T h := ⟨hla.trans hab, hbr⟩
  have hl : l ∈ window T h := left_mem_Icc.mpr (hla.trans ha.2)
  have hr : r ∈ window T h := right_mem_Icc.mpr hl.2
  have hs : Icc a b ⊆ window T h := Icc_subset_Icc hla hbr
  have hconv := convex_of_derivs (convex_Icc ..) hf hg hw
  have hga : - (C * h) ≤ g a := by
    have hj := convex_tangent hconv ha hl (hf a ha)
    rw [show l - a = -(h ^ 3) by est +zeta] at hj
    est [hh, hj, (hbound l hl).2, (hbound a ha).1]
  have hgb : g b ≤ C * h := by
    have hj := convex_tangent hconv hb hr (hf b hb)
    rw [show r - b = h ^ 3 by est +zeta] at hj
    est [hh, hj, (hbound r hr).2, (hbound b hb).1]
  have hu : uIcc a b ⊆ window T h := by rwa [uIcc_of_le hab]
  have hdu (x) (hx : x ∈ uIcc a b) := hg x (hu hx)
  have hi := intervalIntegral.intervalIntegrable_deriv_of_nonneg
    (fun x hx => (hdu x hx).continuousAt.continuousWithinAt)
    (fun x hx => hdu x (Ioo_subset_Icc_self hx)) (fun x hx => hw x (hu (Ioo_subset_Icc_self hx)))
  let ν := volume.restrict (Ioc a b)
  have hint : (∫ x, w x ∂ν) = g b - g a :=
    (intervalIntegral.integral_of_le hab).symm.trans
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hdu hi)
  let R := C / h ^ 2
  have hbad : ν.real {x | R ≤ w x} ≤ 2 * h ^ 3 := by
    have hnn : 0 ≤ᵐ[ν] w := (ae_restrict_mem measurableSet_Ioc).mono
      (fun x hx => hw x (hs (Ioc_subset_Icc_self hx)))
    apply le_of_mul_le_mul_left _ (show 0 < R from div_pos hC (pow_pos hh _))
    refine (mul_meas_ge_le_integral_of_nonneg hnn hi.1 R).trans ?_
    rw [hint]
    dsimp only [R]
    est [hga, hgb, hh]
  have hgood : h ^ 3 ≤ ν.real {x | w x ≤ R} := by
    have he : {x | R ≤ w x} ∪ {x | w x ≤ R} = univ :=
      eq_univ_iff_forall.mpr fun x => le_total R (w x)
    have hm := measureReal_union_le (μ := ν) {x | R ≤ w x} {x | w x ≤ R}
    have hu : ν.real univ = 5 * h ^ 3 := by
      rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
      est +zeta
    rw [he, hu] at hm
    est [hh, hm, hbad]
  refine ((ENNReal.ofReal_le_ofReal hgood).trans ENNReal.ofReal_toReal_le).trans ?_
  rw [Measure.restrict_apply' measurableSet_Ioc]
  exact measure_mono fun x hx => ⟨hs (Ioc_subset_Icc_self hx.2), hx.1⟩

lemma in_window {T : ℝ} {P : ℝ → Prop}
    (hP : ∀ᶠ t in 𝓝[<] T, P t) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ t ∈ window T h, P t := by
  obtain ⟨a, ha, hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hP
  have hc : ContinuousAt (fun h => T - 8 * h ^ 3) 0 := by fun_prop
  filter_upwards [self_mem_nhdsWithin, hc.continuousWithinAt
    (Ioi_mem_nhds (by simpa using ha))] with h hh hlo t ht
  change 0 < h at hh
  exact hs ⟨(mem_Ioi.mp hlo).trans_le ht.1, ht.2.trans_lt (by est [hh])⟩

lemma window_pow {T h t : ℝ} (hh : 0 < h) (ht : t ∈ window T h) :
    ‖(T - t) ^ (2 / 3 : ℝ)‖ ≤ 4 * h ^ 2 := by
  have ht0 : 0 ≤ T - t := by est [hh, ht.2]
  have ht1 : T - t ≤ (2 * h) ^ 3 := by est [ht.1]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ht0 _)]
  refine (Real.rpow_le_rpow ht0 ht1 (by norm_num)).trans ?_
  rw [← Real.rpow_natCast_mul (by est [hh])]
  norm_num
  est

/-! ### Along a collision trajectory -/

variable {a : Side} {z : Phase ι d} {A : ℝ}

structure Path (m : Mass ι) (a : Side) (z : Phase ι d) (q : Config ι d) (A : ℝ) :
    Prop where
  hm : m.Pos
  hcoll : m.Collision a z
  hq : q ∉ regularConfig
  lim : Tendsto (fun t => ((m.vf d).flow (a.time t) z).1) ((m.vf d).endFilter a z) (𝓝 q)
  pos : 0 < A
  rate : ∀ᶠ h in 𝓝[>] (0 : ℝ),
    ∀ t ∈ window ((m.vf d).life a z).toReal h,
      ‖((m.vf d).flow (a.time t) z).1 - q‖ ≤ A * h ^ 2

local notation "T" => ENNReal.toReal (VF.life (m.vf d) a z)
local notation "L" => VF.endFilter (m.vf d) a z
local notation "X " t:max => VF.flow (m.vf d) (Side.time a t) z

section

omit [DecidableEq ι]

lemma exists_path [Nontrivial ι] (hm : m.Pos) (hc : m.Collision a z) :
    ∃ q A, Path m a z q A := by
  obtain ⟨q, hq, h⟩ := hm.collision_rate hc
  have hl : L = 𝓝[<] T := endFilter_of_ne_top hc.2.1
  have hpow : ContinuousAt (fun t => (T - t) ^ (2 / 3 : ℝ)) T :=
    (continuousAt_const.sub continuousAt_id).rpow_const (.inr (by norm_num))
  have hlim : Tendsto (fun t => (X t).1) L (𝓝 q) := by
    suffices ht : Tendsto (fun t => (X t).1 - q) L (𝓝 0) by simpa using ht.add_const q
    apply h.trans_tendsto
    have h0 : (T - T) ^ (2 / 3 : ℝ) = 0 := by rw [sub_self, Real.zero_rpow (by norm_num)]
    rw [hl, ← h0]
    exact hpow.continuousWithinAt
  obtain ⟨C, hC, hw⟩ := h.exists_pos
  refine ⟨q, 4 * C, hm, hc, hq, hlim, by est [hC], ?_⟩
  rw [hl] at hw
  filter_upwards [self_mem_nhdsWithin, in_window hw.bound] with r hr hwr t ht
  exact (hwr t ht).trans ((mul_le_mul_of_nonneg_left (window_pow hr ht) hC.le).trans (by est))

lemma continuous_pairing_accel (m : Mass ι) (q : Config ι d) :
    ContinuousAt (fun r => m.pairing q (m.accel r)) q := by
  simp only [pairing, form_accel]
  apply ContinuousAt.fun_smul continuousAt_const
  unfold ContinuousAt
  dsimp only
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  apply ContinuousAt.fun_smul continuousAt_const
  by_cases h : q i = q j
  · simp only [h, sub_self, map_zero, zero_apply]
    exact continuousAt_const
  refine ContinuousAt.comp (g := fun v => (innerSL ℝ (q i - q j)) v)
    (innerSL ℝ _).continuous.continuousAt ?_
  exact (contDiffAt_grav (n := 1) (sub_ne_zero.mpr (Ne.symm h))).continuousAt.comp
    (f := fun r : Config ι d => r j - r i) (by fun_prop)

local notation "G " t:max =>
  Side.time a 1 • (2 * Mass.pairing m ((X t).1 - q) (X t).2)
local notation "w " t:max =>
  2 * (Mass.K m (X t).2 + Mass.H m z - Mass.pairing m q (Mass.accel m (X t).1))

lemma inertia_derivs {t} (ht : a.time t ∈ (m.vf d).times z) :
    HasDerivAt (fun u => m.inertia ((X u).1 - q)) (G t) t ∧
      HasDerivAt (fun u => G u) (w t) t := by
  refine ⟨deriv_on_side (m.hasDerivAt_inertia_path ((m.hasDerivAt_flow_fst ht).sub_const q)), ?_⟩
  simp only [map_sub, sub_apply]
  exact deriv_on_side_again (((m.hasDerivAt_pairing ht).sub
    ((m.pairing q).hasFDerivAt.comp_hasDerivAt _ (m.hasDerivAt_flow_snd ht))).const_mul _)

namespace Path

variable (p : Path m a z q A)
include p

lemma life : L = 𝓝[<] T :=
  endFilter_of_ne_top p.hcoll.2.1

lemma win {P : ℝ → Prop} (hP : ∀ᶠ t in L, P t) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ t ∈ window T h, P t :=
  in_window (p.life ▸ hP)

lemma times : ∀ᶠ t in L, 0 < t ∧ a.time t ∈ (m.vf d).times z :=
  (m.vf d).eventually_time_mem_times a p.hcoll.1

lemma potential :
    ∀ᶠ B in atTop, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ t ∈ window T h,
      (B * h ^ 2)⁻¹ < m.U (X t).1 := by
  have hq : ¬Function.Injective q := p.hq
  unfold Function.Injective at hq
  push Not at hq
  obtain ⟨i, j, he, hij⟩ := hq
  have hm := mul_pos (p.hm i) (p.hm j)
  filter_upwards [eventually_gt_atTop (2 * A / (m i * m j)), eventually_gt_atTop 0]
    with B hB hB0
  filter_upwards [self_mem_nhdsWithin, p.rate, p.win p.times] with h hh hr hw t ht
  change 0 < h at hh
  have ho : X t ∈ ordinary := (m.vf d).flow_mem (hw t ht).2
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr (fun he => hij (ho he)))
  apply lt_of_lt_of_le _ (p.hm.le_U _ i j)
  rw [← one_div, div_lt_div_iff₀ (mul_pos hB0 (pow_pos hh _)) hpos, one_mul]
  have hdiff : ‖(X t).1 i - (X t).1 j‖ ≤ 2 * A * h ^ 2 := by
    have hv (k) : ‖(X t).1 k - q k‖ ≤ A * h ^ 2 :=
      (norm_le_pi_norm ((X t).1 - q) k).trans (hr t ht)
    have hi := hv i
    rw [he] at hi
    rw [← sub_sub_sub_cancel_right _ _ (q j)]
    est [hi, hv j]
  est [hdiff, (div_lt_iff₀ hm).mp hB, hh]

lemma w_bound :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ t ∈ window T h, m.K (X t).2 ≤ w t := by
  obtain ⟨B, hU, hB⟩ := (p.potential.and (eventually_gt_atTop 0)).exists
  let C := m.pairing q (m.accel q) + 1
  have hc : ∀ᶠ t in L, m.pairing q (m.accel (X t).1) ≤ C :=
    ((continuous_pairing_accel m q).tendsto.comp p.lim)
      (Iic_mem_nhds (lt_add_one _))
  let M := 2 * C - 3 * m.H z
  have hs : ∀ᶠ h in 𝓝[>] (0 : ℝ), M < (B * h ^ 2)⁻¹ := by
    have hv : ContinuousAt (fun h => M * (B * h ^ 2)) 0 := by fun_prop
    filter_upwards [self_mem_nhdsWithin,
      hv.continuousWithinAt (Iio_mem_nhds (show M * (B * 0 ^ 2) < 1 by simp))] with h hh hw
    rw [← one_div]
    exact (lt_div_iff₀ (mul_pos hB (pow_pos hh _))).mpr hw
  filter_upwards [hU, p.win hc, hs] with h hu hc hs t ht
  have hE := m.H_flow (a.time t) z
  rw [H] at hE
  have hl : 2 * C - 3 * m.H z < m.U (X t).1 := hs.trans (hu t ht)
  est [hl, hc t ht, hE]

lemma low_velocity [Nontrivial ι] :
    ∃ D : ℝ, ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (h ^ 3) ≤ volume {t ∈ window T h | ‖(X t).2‖ ≤ D * h⁻¹} := by
  let C := m.total * A ^ 2
  have hC := mul_pos p.hm.total_pos (pow_pos p.pos 2)
  let b := (Real.sqrt m.minMass)⁻¹
  refine ⟨b * Real.sqrt (2 * C), ?_⟩
  filter_upwards [self_mem_nhdsWithin, p.win p.times, p.rate, p.w_bound] with h hh ht hr hw
  change 0 < h at hh
  have hd (t) (hu : t ∈ window T h) :=
    inertia_derivs (q := q) (ht t hu).2
  have he : ENNReal.ofReal (h ^ 3) ≤ volume {t ∈ window T h | w t ≤ C / h ^ 2} := by
    apply window_estimate hh hC (fun t hu => (hd t hu).1) (fun t hu => (hd t hu).2)
      (fun t hu => (p.hm.K_nonneg _).trans (hw t hu))
    intro t hu
    refine ⟨p.hm.inertia_nonneg _, (p.hm.inertia_le _).trans ?_⟩
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hr t hu) _) p.hm.total_pos.le).trans (by est)
  refine he.trans (measure_mono ?_)
  rintro t ⟨hu, ht⟩
  refine ⟨hu, (p.hm.norm_le_radius _).trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  rw [← sq_le_sq₀ (m.radius_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (inv_pos.mpr hh).le),
    p.hm.radius_sq, ← two_mul_K]
  est [(hw t hu).trans ht]

lemma exterior_velocity {s : Finset ι} (hs : Sep q s) :
    ∃ C : ℝ, ∀ᶠ t in L, ‖m.center s (X t).2‖ ≤ C := by
  have hv : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i ∈ s, ∀ j ∉ s, r < ‖q i - q j‖ := by
    simp only [eventually_all]
    intro i hi j hj
    exact mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr (hs i hi j hj))))
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hv⟩ := (hpos.and hv).exists
  have hw : ∀ᶠ t in L, ∀ i ∈ s, ∀ j ∉ s, r ≤ ‖(X t).1 i - (X t).1 j‖ := by
    simp only [eventually_all]
    intro i hi j hj
    have hc : Continuous (fun y : Config ι d => ‖y i - y j‖) := by fun_prop
    exact ((hc.tendsto q).comp p.lim) (Ici_mem_nhds (hv i hi j hj))
  obtain ⟨u, -, hu⟩ := tail_segment (p.times.and hw)
  refine ⟨m.total / r ^ 2 * (T - u) + ‖m.center s (X u).2‖, ?_⟩
  have ht : ∀ᶠ t in L, t < T := by rw [p.life]; exact self_mem_nhdsWithin
  filter_upwards [hu, ht] with t hh ht
  have hd (x) (hx : x ∈ Icc u t) : HasDerivAt (fun x => m.center s (X x).2)
      (a.time 1 • m.center s (m.accel (X x).1)) x :=
    deriv_on_side ((m.center s).hasFDerivAt.comp_hasDerivAt _
      (m.hasDerivAt_flow_snd (hh.2 x hx).1.2))
  have ha : ‖a.time 1‖ = 1 := by cases a <;> simp
  have hb := change_bound (C := m.total / r ^ 2) hh.1 hd (fun x hx => by
    rw [norm_smul, ha, one_mul]
    exact p.hm.norm_center_accel_le hr (hh.2 x hx).2)
  have hn : 0 ≤ m.total / r ^ 2 := div_nonneg (p.hm.weight_nonneg _) (sq_nonneg _)
  est [hb, mul_le_mul_of_nonneg_left (sub_le_sub_left ht.le u) hn]

lemma com_bound :
    ∀ᶠ B in atTop, ∀ᶠ t in L, ‖m.com (X t)‖ < B := by
  let f (t) := ‖((m.com z).1 + a.time t • (m.com z).2, (m.com z).2)‖
  have hc : Continuous f := by unfold f; fun_prop
  have hl : Tendsto f L (𝓝 (f T)) := by rw [p.life]; exact hc.continuousWithinAt
  filter_upwards [eventually_gt_atTop (f T)] with B hB
  filter_upwards [hl (Iio_mem_nhds hB), p.times] with t h ht
  rw [m.com_flow ht.2]
  exact h

lemma external {v : Mode ι} (hl : Sep q v.left) (hr : Sep q v.right) :
    ∀ᶠ B in atTop, ∀ᶠ t in L, ‖v.read m (X t).1‖ < B ∧ ‖v.read m (X t).2‖ < B := by
  obtain ⟨b, hb⟩ := p.exterior_velocity hl
  obtain ⟨c, hc⟩ := p.exterior_velocity hr
  filter_upwards [eventually_gt_atTop ‖v.read m q‖,
    eventually_gt_atTop (Real.sqrt (v.red m) * (c + b))] with B h1 h2
  filter_upwards [((v.read m).continuous.norm.tendsto q).comp p.lim (Iio_mem_nhds h1),
    hb, hc] with t ht hb hc
  refine ⟨ht, lt_of_le_of_lt ?_ h2⟩
  rw [Mode.read, Mode.disp, smul_apply, sub_apply]
  est [hb, hc]

lemma internal {v : Mode ι} (hv : v.read m q = 0) (D : ℝ) :
    ∀ᶠ B in atTop, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ t ∈ window T h, ‖(X t).2‖ ≤ D * h⁻¹ →
      ‖v.read m (X t).1‖ < B * h ^ 2 ∧ ‖v.read m (X t).2‖ < B * h⁻¹ := by
  let R := v.read (d := d) m
  filter_upwards [eventually_gt_atTop (‖R‖ * A), eventually_gt_atTop (‖R‖ * D)]
    with B h1 h2
  filter_upwards [self_mem_nhdsWithin, p.rate] with h hh hr t ht hlo
  constructor
  · have he : R (X t).1 = R ((X t).1 - q) := by
      rw [map_sub, show R q = 0 from hv, sub_zero]
    change ‖R (X t).1‖ < _
    rw [he]
    refine (R.le_opNorm_of_le (hr t ht)).trans_lt ?_
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right h1 (pow_pos hh _)
  · refine (R.le_opNorm_of_le hlo).trans_lt ?_
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right h2 (inv_pos.mpr hh)

end Path
end

variable [DecidableEq κ]

section

variable (p : Path m a z q A)

include p in
lemma box_bound (j : Jacobi ι κ) (s : Finset κ)
    (hi : ∀ k ∈ s, (j.mode k).read m q = 0)
    (he : ∀ k ∉ s, Sep q (j.mode k).left ∧ Sep q (j.mode k).right) (D : ℝ) :
    ∀ᶠ B in atTop, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ t ∈ window T h, ‖(X t).2‖ ≤ D * h⁻¹ →
      j.read m (X t) ∈ box s B h := by
  have h : ∀ᶠ B in atTop, ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∀ k, ∀ t ∈ window T h, ‖(X t).2‖ ≤ D * h⁻¹ →
        ‖(j.mode k).read m (X t).1‖ < B * width s h k ∧
          ‖(j.mode k).read m (X t).2‖ < B * speed s h k := by
    simp only [eventually_all]
    intro k
    by_cases hk : k ∈ s
    · simp only [width, speed, ite_eq_left hk]
      exact p.internal (hi k hk) D
    · simp only [width, speed, ite_eq_right hk, mul_one]
      filter_upwards [p.external (he k hk).1 (he k hk).2] with B hB
      filter_upwards [p.win hB] with h hh t ht _
      exact hh t ht
  exact h.mono fun _ hb => hb.mono fun _ hh t ht hlow k => hh k t ht hlow

end

lemma occupation [Nontrivial ι] (hm : m.Pos)
    (hc : Fintype.card κ + 1 = Fintype.card ι) : Occupation κ m d := by
  intro a z hcoll
  obtain ⟨q, A, p⟩ := exists_path hm hcoll
  obtain ⟨j, s, hs, hi, he⟩ := exists_adapted hm hc p.hq
  obtain ⟨D, hd⟩ := p.low_velocity
  obtain ⟨N, hN, hT, hu, hc, hb⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    (tendsto_natCast_atTop_atTop.eventually
      ((eventually_ge_atTop ((m.vf d).life a z).toReal).and
        (p.potential.and (p.com_bound.and (box_bound p j s hi he D)))))).exists
  refine ⟨j, s, hs, N, hN, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hu, p.win hc, hb, hd, p.win p.times]
    with h hh hu hc hb hd ht
  refine hd.trans (measure_mono ?_)
  rintro t ⟨hw, hlo⟩
  obtain ⟨hpos, htm⟩ := ht t hw
  exact ⟨⟨hpos.le, (hw.2.trans (sub_le_self _ (pow_nonneg (mem_Ioi.mp hh).le _))).trans hT⟩,
    htm, (m.vf d).flow_mem htm, hu t hw, hc t hw, hb t hw hlo⟩

end OAI.MathematicalPhysics.NewtonianGravity.Mass.Impact

/-!
## Collision volume estimate

Paper I §2.4. Bound target volume in mode coordinates. For centered joint levels,
estimate thin slabs around the prescribed energy and angular momentum.

Smear the energy by the volume-preserving phase stretch `(q,v) ↦ (a q,v/a)` (`1 ≤ a ≤ 2`),
keeping angular momentum fixed and costing just a constant enlargement of the boxes.
Slicing the parameter interval saves a factor `h²` in the energy density when potential is
large (as required by our targets); no charts or Jacobian lower bounds are needed here.
The angular density estimate on boxes gives another `h²` using two modes.

Also proved is a bare ambient-volume estimate for higher dimensions.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Mass.Impact

open Set Filter MeasureTheory
open scoped Topology FastNormed FastBox FastVolume

variable {d : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] {m : Mass ι}

/-! ### Box estimates -/

section

variable [DecidableEq κ] {B h : ℝ}

def R (s : Finset κ) (B h : ℝ) (k : κ) := B * width s h k
def S (s : Finset κ) (B h : ℝ) (k : κ) := B * speed s h k

lemma sizes (s : Finset κ) (hB : 0 < B) (hp : 0 < h) (hh : h ≤ 1) (k : κ) :
    0 < R s B h k ∧ 0 < S s B h k ∧ R s B h k * S s B h k ≤ B ^ 2 ∧
      (k ∈ s → R s B h k * S s B h k = B ^ 2 * h) := by
  rw [R, S, width, speed]
  split
  · refine ⟨?_, ?_, ?_, fun _ => ?_⟩ <;> est [hB, hp, hh]
  · refine ⟨?_, ?_, ?_, by intro; contradiction⟩ <;> est [hB]

lemma pair_ball (d : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ {x y : ℝ}, 0 < x → 0 < y →
    volume (Metric.ball (0 : V d) x ×ˢ Metric.ball (0 : V d) y) =
      ENNReal.ofReal (D * (x * y) ^ d) := by
  let T := volume (Metric.ball (0 : V d) 1)
  refine ⟨T.toReal ^ 2, sq_nonneg _, fun {x y} hx hy => ?_⟩
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.addHaar_ball_of_pos _ _ hx,
    Measure.addHaar_ball_of_pos _ _ hy, finrank_euclideanSpace, Fintype.card_fin]
  have ht : T ≠ ⊤ := measure_ball_lt_top.ne
  rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal ht, ENNReal.ofReal_mul (pow_nonneg hx.le _), pow_two]
  rw [mul_mul_mul_comm, mul_comm]

lemma prod_bound (s t : Finset κ) (hB : 0 < B) (d : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {h}, 0 < h → h ≤ 1 →
      (∏ k ∈ t, D * (R s B h k * S s B h k) ^ d) ≤ L := by
  have ha := mul_nonneg hD (pow_nonneg (sq_nonneg B) d)
  refine ⟨∏ _ ∈ t, D * (B ^ 2) ^ d, Finset.prod_nonneg fun _ _ => ha,
    fun {h} hp hh => ?_⟩
  have hsz := sizes s hB hp hh
  have h0 (k) := mul_nonneg (hsz k).1.le (hsz k).2.1.le
  exact Finset.prod_le_prod₀ (fun k _ => mul_nonneg hD (pow_nonneg (h0 k) _))
    (fun k _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (h0 k) (hsz k).2.2.1 d) hD)

variable [Fintype κ] {s : Finset κ}

lemma box_volume (hd : 4 ≤ d) (hs : s.Nonempty) (hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h}, 0 < h → h ≤ 1 →
      volume (box (d := d) s B h) ≤ ENNReal.ofReal (C * h ^ 4) := by
  obtain ⟨i, hi⟩ := hs
  obtain ⟨D, hD, hball⟩ := pair_ball d
  obtain ⟨L, hL, hl⟩ := prod_bound s (Finset.univ.erase i) hB d hD
  refine ⟨D * (B ^ 2) ^ d * L, by positivity, fun {h} hp hh => ?_⟩
  have he : box s B h = univ.pi (fun k =>
      Metric.ball (0 : V d) (R s B h k) ×ˢ Metric.ball (0 : V d) (S s B h k)) := by
    ext
    simp [box, Metric.mem_ball, R, S]
  have hsz := sizes s hB hp hh
  have h0 (k) : 0 ≤ D * (R s B h k * S s B h k) ^ d :=
    mul_nonneg hD (pow_nonneg (mul_nonneg (hsz k).1.le (hsz k).2.1.le) _)
  rw [he, volume_pi_pi, Finset.prod_congr rfl (fun k _ => hball (hsz k).1 (hsz k).2.1),
    ← ENNReal.ofReal_prod_of_nonneg (fun k _ => h0 k)]
  apply ENNReal.ofReal_le_ofReal
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  refine (mul_le_mul_of_nonneg_left (hl hp hh) (h0 i)).trans ?_
  rw [(hsz i).2.2.2 hi, mul_pow, ← mul_assoc, mul_right_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le hh hd) (by positivity)

lemma box_angular [Nontrivial κ] (hd : d = 2 ∨ d = 3) (hs : s.Nonempty) (hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h}, 0 < h → h ≤ 1 → ∀ {A : Set (Biv d)}, MeasurableSet A →
      volume (box s B h ∩ Modes.J ⁻¹' A) ≤ ENNReal.ofReal (C * h ^ 2) * volume A := by
  obtain ⟨i, hi⟩ := hs
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨D, hD, hvol⟩ := Angular.multimode_bound hd κ
  obtain ⟨L, hL, hl⟩ := prod_bound s (Finset.univ \ {i, j}) hB d zero_le_one
  simp only [one_mul] at hl
  refine ⟨D * (B ^ 2) ^ 2 * B ^ 2 * L, by positivity, fun {h} hp hh {A} hA => ?_⟩
  have hsz := sizes s hB hp hh
  refine le_trans (measure_mono ?_) ((hvol _ _ (fun k => (hsz k).1)
    (fun k => (hsz k).2.1) i j hj.symm A hA).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _))
  · rintro y ⟨hy, hyA⟩
    exact ⟨fun k => ⟨(hy k).1.le, (hy k).2.le⟩, hyA⟩
  · rw [(hsz i).2.2.2 hi, mul_pow]
    est [hD, hL, hl hp hh, (hsz j).1, (hsz j).2.1, (hsz j).2.2.1]

end

lemma small_lab [Fintype κ] [DecidableEq κ] (hd : 4 ≤ d) (hm : m.Pos) :
    SmallTargets κ m (.lab : Level d) := by
  intro j s hs B hB
  let A := Metric.ball (0 : V d × V d) B
  have hA : volume A ≠ ⊤ := measure_ball_lt_top.ne
  obtain ⟨C, hC, hc⟩ := box_volume hd hs (zero_lt_one.trans_le hB)
  refine ⟨(volume A).toReal * C, by positivity, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with h hh
  rw [j.vol_eq_map_decode hm, fiberVol_zeroDim, Measure.map_apply (j.decode m).continuous.measurable
    (isOpen_target ..).measurableSet]
  refine (Measure.restrict_le_self _).trans ?_
  have he : j.decode m ⁻¹' target m j s B h ⊆ A ×ˢ box s B h := by
    rintro x ⟨-, -, h1, h2⟩
    rw [← j.encode_decode hm x]
    exact ⟨mem_ball_zero_iff.mpr h1, h2⟩
  refine (measure_mono he).trans ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, mul_assoc,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hA]
  exact mul_le_mul_right (hc hh.1 hh.2) _

/-! ### The phase stretch -/

variable {a : ℝ}

def stretch (a : ℝ) (y : Modes κ d) : Modes κ d :=
  fun k => (a • (y k).1, a⁻¹ • (y k).2)

lemma box_of_stretch [DecidableEq κ] (ha : a ∈ Icc 1 2)
    {y : Modes κ d} {s : Finset κ} {B h : ℝ} (hy : stretch a y ∈ box s B h) :
    y ∈ box s (2 * B) h := by
  intro k
  obtain ⟨hp, hv⟩ := hy k
  dsimp only [stretch] at hp hv
  constructor
  · est [hp, ha.1]
  · est [hv, ha.1, ha.2]

lemma preserves_pair (ha : a ≠ 0) : MeasurePreserving
    (Prod.map (fun x : V d => a • x) (fun x : V d => a⁻¹ • x)) := by
  have h (c : ℝ) : Measurable (fun x : V d => c • x) :=
    measurable_id'.const_smul c
  refine ⟨(h _).prodMap (h _), ?_⟩
  rw [Measure.volume_eq_prod, ← Measure.map_prod_map _ _ (h _) (h _),
    Measure.map_addHaar_smul _ ha, Measure.map_addHaar_smul _ (inv_ne_zero ha),
    Measure.prod_smul_right, Measure.prod_smul_left, smul_smul,
    ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, inv_pow, inv_inv,
    mul_inv_cancel₀ (pow_ne_zero _ ha), abs_one, ENNReal.ofReal_one, one_smul]

variable [Fintype κ]

lemma preserves (ha : a ≠ 0) : MeasurePreserving (stretch (κ := κ) (d := d) a) :=
  volume_preserving_pi (fun _ => preserves_pair ha)

lemma measurable_stretch :
    Measurable (Function.uncurry (stretch (κ := κ) (d := d))) := by
  apply Measurable.of_eval
  intro k
  have h : Measurable (fun p : ℝ × Modes κ d => p.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  exact (measurable_fst.smul h.fst).prodMk (measurable_fst.inv.smul h.snd)

lemma stretch_J (ha : a ≠ 0) (y : Modes κ d) :
    Modes.J (stretch a y) = Modes.J y := by
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [stretch, map_smul, map_smul, smul_apply, inv_smul_smul₀ ha]

lemma write_stretch (j : Jacobi ι κ) (m : Mass ι) (a : ℝ) (y : Modes κ d) :
    j.write m (stretch a y) = (a • (j.write m y).1, a⁻¹ • (j.write m y).2) := by
  rw [j.write_apply, j.write_apply]
  apply Prod.ext
  · rw [Prod.fst_sum]
    dsimp only
    rw [Prod.fst_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => ((j.mode k).write m).map_smul a _
  · rw [Prod.snd_sum]
    dsimp only
    rw [Prod.snd_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => ((j.mode k).write m).map_smul a⁻¹ _

lemma smear {T W : Set (Modes κ d)} (hT : MeasurableSet T)
    (hloc : ∀ y a, a ∈ Icc 1 2 → stretch a y ∈ T → y ∈ W)
    {L : ℝ} (hlen : ∀ y a b, a ∈ Icc 1 2 → b ∈ Icc 1 2 →
      stretch a y ∈ T → stretch b y ∈ T → |a - b| ≤ L) :
    volume T ≤ ENNReal.ofReal L * volume W := by
  let G := Prod.fst ⁻¹' Icc 1 2 ∩ Function.uncurry stretch ⁻¹' T
  have hG : MeasurableSet G :=
    (measurableSet_Icc.preimage measurable_fst).inter (hT.preimage measurable_stretch)
  have hl : volume T ≤ (volume.prod volume) G := by
    rw [Measure.prod_apply hG]
    calc
      _ = ∫⁻ a : ℝ, (Icc 1 2).indicator (fun _ => volume T) a := by
        rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
        norm_num
      _ ≤ _ := by
        refine lintegral_mono (indicator_le (fun a ha => ?_))
        have ha0 := (zero_lt_one.trans_le ha.1).ne'
        exact ((preserves ha0).measure_preimage hT.nullMeasurableSet).ge.trans
          (measure_mono (fun _ hy => ⟨ha, hy⟩))
  refine hl.trans ?_
  rw [Measure.prod_apply_symm hG, ← setLIntegral_const]
  refine le_trans (lintegral_mono ?_) (lintegral_indicator_le _ _)
  intro y
  refine (Real.volume_le_diam _).trans (Metric.ediam_le ?_)
  rintro a ⟨ha, hy⟩ b ⟨hb, hy'⟩
  rw [indicator_of_mem (hloc y a ha hy), edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (hlen y a b ha hb hy hy')

/-! ### Energy slab estimate -/

variable {E r : ℝ}

lemma parameter_length {a b u k δ : ℝ} (ha : a ∈ Icc 1 2) (hb : b ∈ Icc 1 2)
    (hp : 0 < δ) (hδ : 8 * δ * |E| ≤ 1) (hu : 1 ≤ δ * u)
    (h₁ : |k - a * u - a ^ 2 * E| ≤ 4 * r) (h₂ : |k - b * u - b ^ 2 * E| ≤ 4 * r) :
    |a - b| ≤ 16 * δ * r := by
  have hlo : 1 ≤ 2 * δ * |u + (a + b) * E| := by
    est [hp, hδ, hu, ha.1, ha.2, hb.1, hb.2]
  have hi : |a - b| * |u + (a + b) * E| ≤ 8 * r := by
    rw [← abs_mul]
    est [h₁, h₂]
  est [hp, hlo, hi]

omit [DecidableEq ι] in
lemma energy_condition {δ : ℝ} {z z' : Phase ι d} (ha : a ∈ Icc 1 2) (hp : 0 < δ)
    (he : z' = (a • z.1, a⁻¹ • z.2)) (hu : δ⁻¹ < m.U z'.1) (hh : m.H z' ∈ Metric.ball E r) :
    1 ≤ δ * m.U z.1 ∧ |m.K z.2 - a * m.U z.1 - a ^ 2 * E| ≤ 4 * r := by
  subst z'
  rw [U_smul] at hu
  rw [Metric.mem_ball, Real.dist_eq, H, K_smul, U_smul] at hh
  constructor
  · est [hp, hu, ha.1]
  · have eq : m.K z.2 - a * m.U z.1 - a ^ 2 * E =
        a ^ 2 * (a⁻¹ ^ 2 * m.K z.2 - |a|⁻¹ * m.U z.1 - E) := by est [ha.1]
    rw [eq, abs_mul]
    est [ha.1, ha.2, hh]

variable [DecidableEq κ]

lemma slab (hm : m.Pos) (j : Jacobi ι κ) (s : Finset κ) {B h : ℝ} (hp : 0 < B * h ^ 2)
    (hδ : 8 * (B * h ^ 2) * |E| ≤ 1) (J₀ : Biv d) (r : ℝ) :
    volume (j.write m ⁻¹' target m j s B h ∩
      (m.HJ ∘ j.write m) ⁻¹' (Metric.ball E r ×ˢ Metric.ball J₀ r)) ≤
      ENNReal.ofReal (16 * (B * h ^ 2) * r) *
        volume (box s (2 * B) h ∩ Modes.J ⁻¹' Metric.ball J₀ r) := by
  apply smear
  · have ho := (isOpen_target (d := d) m j s B h).preimage (j.write m).continuous
    have hc : ContinuousOn (m.HJ (d := d) ∘ j.write m) (j.write m ⁻¹' target m j s B h) :=
      fun _ hx => ((m.contDiffAt_HJ (n := 1) hx.1).continuousAt.comp
        (j.write m).continuous.continuousAt).continuousWithinAt
    exact (hc.isOpen_inter_preimage ho (Metric.isOpen_ball.prod Metric.isOpen_ball)).measurableSet
  · rintro y a ha ⟨⟨-, -, -, hy⟩, -, hj⟩
    rw [j.read_write hm] at hy
    refine ⟨box_of_stretch ha hy, ?_⟩
    rw [mem_preimage, ← stretch_J (zero_lt_one.trans_le ha.1).ne' y, ← j.J_write hm]
    exact hj
  · intro y a b ha hb h₁ h₂
    obtain ⟨hu, he⟩ := energy_condition ha hp (write_stretch j m a y) h₁.1.2.1 h₁.2.1
    exact parameter_length ha hb hp hδ hu he
      (energy_condition hb hp (write_stretch j m b y) h₂.1.2.1 h₂.2.1).2

lemma small_joint (hm : m.Pos) (hn : 3 ≤ Fintype.card ι) (hd : d = 2 ∨ d = 3)
    (E : ℝ) (J₀ : Biv d) : SmallTargets κ m (.joint E J₀) := by
  intro j s hs B hB₁
  have : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.mp (by have := j.card; omega)
  have hB := zero_lt_one.trans_le hB₁
  obtain ⟨C, hC, hc⟩ := box_angular hd hs (mul_pos (by norm_num : (0:ℝ) < 2) hB)
  have hδ : ∀ᶠ h in 𝓝[>] (0 : ℝ), 8 * (B * h ^ 2) * |E| ≤ 1 := by
    have hc : Continuous (fun h => 8 * (B * h ^ 2) * |E|) := by fun_prop
    exact hc.continuousWithinAt (ge_mem_nhds (by simp))
  refine ⟨8 * B * C, by positivity, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ), hδ] with h hh hδ
  have ho := isOpen_target (d := d) m j s B h
  rw [j.vol_joint hm, Measure.map_apply (j.write m).continuous.measurable ho.measurableSet]
  refine (Measure.restrict_le_self _).trans
    (fiberVol_le_of_slab (ho.preimage (j.write m).continuous) ?_)
  refine (Eventually.of_forall (fun r => ?_)).frequently
  rw [← ball_prod_same]
  refine (slab hm j s (mul_pos hB (pow_pos hh.1 _)) hδ J₀ r).trans
    ((mul_le_mul_right (hc hh.1 hh.2 measurableSet_ball) _).trans ?_)
  have he : (16 * (B * h ^ 2) * r) * (C * h ^ 2) = (8 * B * C * h ^ 4) * (2 * r) := by est
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_ball,
    ← mul_assoc, ← ENNReal.ofReal_mul' (by positivity), he, ENNReal.ofReal_mul (by positivity),
    mul_assoc]

end OAI.MathematicalPhysics.NewtonianGravity.Mass.Impact

/-! ## Conclusion -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Mass.Pos

variable {ι : Type} [Fintype ι] {d : ℕ} {m : Mass ι} {l : Level d}

lemma null_small [DecidableEq ι] (hm : m.Pos) (hn : 2 ≤ Fintype.card ι)
    (ht : Impact.SmallTargets (Fin (Fintype.card ι - 1)) m l) (s : Side) :
    m.vol l {z | m.Collision s z} = 0 := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact Impact.null_of_smallTargets hm (Impact.occupation hm (by rw [Fintype.card_fin]; omega)) ht s

public lemma null_collision_joint (hm : m.Pos) (hn : 3 ≤ Fintype.card ι)
    (hd : d = 2 ∨ d = 3) (s : Side) (E : ℝ) (J : Biv d) :
    m.vol (.joint E J) {z | m.Collision s z} = 0 := by
  classical
  exact null_small hm (by omega) (Impact.small_joint hm hn hd E J) s

public lemma null_collision_lab_high (hm : m.Pos) (hn : 2 ≤ Fintype.card ι)
    (hd : 4 ≤ d) (s : Side) : m.vol (.lab : Level d) {z | m.Collision s z} = 0 := by
  classical
  exact null_small hm hn (Impact.small_lab hd hm) s

end OAI.MathematicalPhysics.NewtonianGravity.Mass.Pos
