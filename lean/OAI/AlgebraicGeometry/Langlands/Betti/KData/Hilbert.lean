module

public import OAI.AlgebraicGeometry.Langlands.Betti.KData.Kahler
public import OAI.AlgebraicGeometry.Langlands.Betti.Blade.Pair
public import OAI.AlgebraicGeometry.Langlands.Betti.Form.Tame
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section

/-!
Fiber norms and square integrability.
-/

namespace OAI.AlgebraicGeometry.Langlands.Betti

namespace KData
open Form Filter Topology _root_.MeasureTheory
open scoped ComplexConjugate

variable {X : Type} [TopologicalSpace X] [PlotSpace X] {n : ℕ} [PureDim X n]
  (s : KData X n)

variable {a b : Form X} {e : Patch X n} {z : V n}

/-- Form integrating to the inner product. -/
def pairForm (a b : Form X) := rev (cc a) * s.J b

lemma read_pairForm (hz : Normal s.Ω e z) (a b) :
    (s.pairForm a b).read e z = inner ℂ (a.ev e z) (b.ev e z) := by
  rw [pairForm, Form.read, ev_mul, ev_rev, ev_cc, s.ev_J hz, Blade.top_pair]

variable [Nice X]

lemma ratio_pairForm (hz : Normal s.Ω e z) (a b) :
    ratio n (s.pairForm a b) (e z) = inner ℂ (a.ev e z) (b.ev e z) / weight e z := by
  rw [ratio_patch _ hz.mem, s.read_pairForm hz]

/-- Energy density. -/
def ρ (a : Form X) (x) := ‖ratio n (s.pairForm a a) x‖

lemma ρ_normal (hz : Normal s.Ω e z) (a) :
    s.ρ a (e z) = ‖a.ev e z‖^2 / weight e z := by
  rw [ρ, s.ratio_pairForm hz, norm_div, inner_self_eq_norm_sq_to_K]
  simp [abs_of_pos (weight_pos hz.mem)]

lemma ratio_self (a x) : ratio n (s.pairForm a a) x = (s.ρ a x : ℂ) := by
  obtain ⟨e,z,hz,rfl⟩ := s.normal x
  rw [s.ratio_pairForm hz, inner_self_eq_norm_sq_to_K, s.ρ_normal hz]
  simp

lemma ρ_nonneg (a x) : 0 ≤ s.ρ a x := norm_nonneg _

lemma ρ_cont (a) : Continuous (s.ρ a) := (ratio_cont n _).norm

lemma ρ_pos (x) : 0 < s.ρ 1 x := by
  obtain ⟨e,z,hz,rfl⟩ := s.normal x
  rw [s.ρ_normal hz, ev_one, Blade.norm_one]
  exact div_pos (by norm_num) (weight_pos hz.mem)

/-- Pointwise norm. -/
def size (a : Form X) (x : X) := Real.sqrt (s.ρ a x / s.ρ 1 x)

lemma size_nonneg (a x) : 0 ≤ s.size a x := Real.sqrt_nonneg _

lemma size_normal (hz : Normal s.Ω e z) (a) : s.size a (e z) = ‖a.ev e z‖ := by
  rw [size, s.ρ_normal hz, s.ρ_normal hz, ev_one, Blade.norm_one,
    div_div_div_cancel_right₀ (weight_pos hz.mem).ne']
  simp

lemma size_cont (a) : Continuous (s.size a) :=
  ((s.ρ_cont a).div (s.ρ_cont 1) (fun x => (s.ρ_pos x).ne')).sqrt

lemma bound_iff {B} : Bound n s.Ω a B ↔ ∀ x, s.size a x ≤ B := by
  constructor
  · intro h x
    obtain ⟨e,z,hz,rfl⟩ := s.normal x
    rw [s.size_normal hz]
    exact h _ _ hz
  · intro h _ _ hz
    rw [← s.size_normal hz]
    apply h

lemma size_one (x) : s.size 1 x = 1 := by
  rw [size, div_self (s.ρ_pos x).ne', Real.sqrt_one]

lemma test_bounded (ha : a.Compactly) : Bounded n s.Ω a := by
  have hc : HasCompactSupport (s.size a) := by
    refine HasCompactSupport.of_support_subset_isCompact ha ?_
    intro x hx
    obtain ⟨e,z,hz,rfl⟩ := s.normal x
    by_contra hn
    exact hx (by rw [s.size_normal hz, ev_zero_off hz.plot hn, norm_zero])
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous (s.size_cont a)
  exact ⟨max B 0, le_max_right .., s.bound_iff.mpr fun x =>
    (le_abs_self _).trans ((hB x).trans (le_max_left ..))⟩

lemma ρ_eq (a x) : s.ρ a x = s.size a x ^ 2 * s.ρ 1 x := by
  rw [size, Real.sq_sqrt (div_nonneg (s.ρ_nonneg ..) (s.ρ_nonneg ..)),
    div_mul_cancel₀ _ (s.ρ_pos x).ne']

lemma ρ_le {B} {x} (h : s.size b x ≤ B * s.size a x) :
    s.ρ b x ≤ B^2 * s.ρ a x := by
  rw [s.ρ_eq b, s.ρ_eq a, ← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (s.size_nonneg ..) h _) (s.ρ_nonneg ..)

lemma ratio_le (a b x) : ‖ratio n (s.pairForm a b) x‖ ≤ s.ρ a x + s.ρ b x := by
  obtain ⟨e,z,hz,rfl⟩ := s.normal x
  rw [s.ratio_pairForm hz, s.ρ_normal hz, s.ρ_normal hz, ← add_div, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (weight_pos hz.mem)]
  apply div_le_div_of_nonneg_right _ (weight_pos hz.mem).le
  apply (norm_inner_le_norm ..).trans
  nlinarith [sq_nonneg (‖a.ev e z‖ - ‖b.ev e z‖)]

variable [MeasurableSpace X] [BorelSpace X]

/-- The form is square integrable. -/
def Sq (a : Form X) : Prop := LOne n (s.pairForm a a)

lemma test (ha : a.Compactly) : s.Sq a :=
  ((ha.cc.paint _).mul_right _).lOne n

lemma sq_all [CompactSpace X] (a) : s.Sq a :=
  s.test (compactly_all _)

lemma sq_zero : s.Sq 0 := s.test compactly_zero

namespace Sq
variable {s}

lemma int (ha : s.Sq a) : LOne n (s.pairForm a a) := ha

lemma int_ρ (ha : s.Sq a) : Integrable (s.ρ a) (measure X n) :=
  ha.int.int.norm

lemma mixed (ha : s.Sq a) (hb : s.Sq b) : LOne n (s.pairForm a b) :=
  (ha.int_ρ.add hb.int_ρ).mono' (ratio_cont n _).aestronglyMeasurable
    (Eventually.of_forall (s.ratio_le a b))

lemma mono (ha : s.Sq a) (B : ℝ) (h : ∀ x, s.size b x ≤ B * s.size a x) : s.Sq b :=
  ha.int.mono _ (fun x => s.ρ_le (h x))

lemma add (ha : s.Sq a) (hb : s.Sq b) : s.Sq (a+b) := by
  rw [Sq, pairForm, map_add, map_add, map_add, add_mul, mul_add, mul_add]
  exact (ha.int.add (ha.mixed hb)).add ((hb.mixed ha).add hb.int)

lemma smul (c : ℂ) (ha : s.Sq a) : s.Sq (c • a) := by
  rw [Sq, pairForm, cc_smul, map_smul, map_smul, smul_mul_assoc, mul_smul_comm]
  exact (ha.int.smul _).smul _

end Sq

def sq : Submodule ℂ (Form X) where
  carrier := {a | s.Sq a}
  zero_mem' := s.sq_zero
  add_mem' := Sq.add
  smul_mem' c _ := Sq.smul c

lemma mem_sq : a ∈ s.sq ↔ s.Sq a := Iff.rfl

lemma Sq.neg {s : KData X n} (ha : s.Sq a) : s.Sq (-a) := s.sq.neg_mem ha
lemma Sq.sub {s : KData X n} (ha : s.Sq a) (hb : s.Sq b) : s.Sq (a-b) := s.sq.sub_mem ha hb

lemma sq_one (ht : Tame n s.Ω) : s.Sq 1 := by
  apply ht.finite.mono 1
  intro x
  rw [← ρ, one_mul]
  obtain ⟨e,z,hz,rfl⟩ := s.normal x
  rw [s.ρ_normal hz, ev_one, Blade.norm_one, one_pow, ratio_patch _ hz.mem,
    Form.read, ev_pow, hz.eq, Blade.top_euclid_pow,
    norm_div, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (weight_pos hz.mem)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.factorial_pos n) (weight_pos hz.mem).le

lemma sq_bounded (ht : Tame n s.Ω) (ha : Bounded n s.Ω a) : s.Sq a := by
  obtain ⟨B,-,hb⟩ := ha
  refine (s.sq_one ht).mono B fun x => ?_
  rw [s.size_one, mul_one]
  exact s.bound_iff.mp hb x

lemma total_conj (a b) :
    conj (total n (s.pairForm a b)) = total n (s.pairForm b a) := by
  rw [total, total, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  obtain ⟨e,z,hz,rfl⟩ := s.normal x
  dsimp only
  rw [s.ratio_pairForm hz, s.ratio_pairForm hz, map_div₀, inner_conj_symm, Complex.conj_ofReal]

lemma total_self (a) :
    total n (s.pairForm a a) = (↑(∫ x, s.ρ a x ∂measure X n) : ℂ) := by
  simp only [total, s.ratio_self, integral_complex_ofReal]

end KData
end OAI.AlgebraicGeometry.Langlands.Betti

/-!
Hilbert completion of square-integrable forms.
-/

namespace OAI.AlgebraicGeometry.Langlands.Betti

namespace KData
open Form Filter Topology _root_.MeasureTheory
open scoped ComplexConjugate

variable {X : Type} [TopologicalSpace X] [PlotSpace X] {n : ℕ} [PureDim X n]
  [Nice X] [MeasurableSpace X] [BorelSpace X] (s : KData X n)

structure HModel where
  Space : Type
  [group : NormedAddCommGroup Space]
  [hilbert : InnerProductSpace ℂ Space]
  [complete : CompleteSpace Space]
  inc : Form X →ₗ[ℂ] Space
  dense : DenseRange (inc.comp s.sq.subtype)
  inner_inc {a b} : s.Sq a → s.Sq b → inner ℂ (inc a) (inc b) = total n (s.pairForm a b)

open UniformSpace in
lemma model_exists : Nonempty (s.HModel) := by
  let core : PreInnerProductSpace.Core ℂ (↥s.sq) := {
    inner a b := total n (s.pairForm a b)
    conj_inner_symm a b := s.total_conj _ _
    re_inner_nonneg a := by
      rw [s.total_self]
      exact integral_nonneg (s.ρ_nonneg _)
    add_left a b c := by
      rw [Submodule.coe_add, pairForm, map_add, map_add, add_mul]
      exact total_add (Sq.mixed a.property c.property) (Sq.mixed b.property c.property)
    smul_left a b c := by
      rw [Submodule.coe_smul_of_tower, pairForm, cc_smul, map_smul, smul_mul_assoc, total_smul]
      rfl }
  let : SeminormedAddCommGroup (↥s.sq) :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
  let := InnerProductSpace.ofCore core
  let i : (↥s.sq) →ₗ[ℂ] Completion (↥s.sq) := Completion.toComplL.toLinearMap
  obtain ⟨j,hj⟩ := i.exists_extend
  refine ⟨{ Space := _
            inc := j
            dense := by rw [hj]; exact Completion.denseRange_coe
            inner_inc := ?_ }⟩
  intro a b ha hb
  change inner ℂ (j.comp s.sq.subtype ⟨a,ha⟩) (j.comp s.sq.subtype ⟨b,hb⟩) = _
  rw [hj]
  exact Completion.inner_coe (𝕜 := ℂ) (E := ↥s.sq) ⟨a,ha⟩ ⟨b,hb⟩

def model := s.model_exists.some

/-- L² space. -/
def H := s.model.Space

instance : NormedAddCommGroup s.H := s.model.group
instance : InnerProductSpace ℂ s.H := s.model.hilbert
instance : CompleteSpace s.H := s.model.complete

/-- Map into L² space; extension off the square-integrable subspace is arbitrary. -/
def inc : Form X →ₗ[ℂ] s.H := s.model.inc

lemma dense : DenseRange (s.inc.comp s.sq.subtype) := s.model.dense

lemma inner_inc {a b} (ha : s.Sq a) (hb : s.Sq b) :
    inner ℂ (s.inc a) (s.inc b) = total n (s.pairForm a b) :=
  s.model.inner_inc ha hb

@[elab_as_elim]
lemma induction {P : s.H → Prop} (u : s.H)
    (closed : IsClosed {x | P x}) (forms : ∀ a, s.Sq a → P (s.inc a)) : P u :=
  s.dense.induction_on u closed (fun a => forms _ a.property)

variable {a b : Form X}

lemma norm_sq (ha : s.Sq a) :
    ‖s.inc a‖ ^ 2 = ∫ x, s.ρ a x ∂measure X n := by
  have h := s.inner_inc ha ha
  rw [inner_self_eq_norm_sq_to_K, s.total_self] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact h

lemma norm_le (ha : s.Sq a) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x, s.size b x ≤ B * s.size a x) :
    ‖s.inc b‖ ≤ B * ‖s.inc a‖ := by
  have hb := ha.mono B h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, s.norm_sq ha, s.norm_sq hb, ← integral_const_mul]
  exact integral_mono hb.int_ρ (ha.int_ρ.const_mul _) (fun x => s.ρ_le (h x))

lemma tendsto_zero {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → Form X} (ha : s.Sq a) (B : ℝ)
    (h : ∀ᶠ i in l, ∀ x, s.size (f i) x ≤ B * s.size a x)
    (ht : ∀ x, Tendsto (fun i => s.size (f i) x) l (𝓝 0)) :
    Tendsto (fun i => s.inc (f i)) l (𝓝 0) := by
  have he : Tendsto (fun i => ∫ x, s.ρ (f i) x ∂measure X n) l (𝓝 0) := by
    rw [← show (∫ _, (0 : ℝ) ∂Form.measure X n) = 0 by simp]
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun i => (s.ρ_cont _).aestronglyMeasurable)
      ?_ (ha.int_ρ.const_mul (B^2)) ?_
    · refine h.mono fun i hi => Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (s.ρ_nonneg ..)]
      exact s.ρ_le (hi x)
    · refine Eventually.of_forall fun x => ?_
      simp_rw [fun i => s.ρ_eq (f i) x]
      simpa using ((ht x).pow 2).mul_const (s.ρ 1 x)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  rw [← Real.sqrt_zero]
  refine he.sqrt.congr' ?_
  filter_upwards [h] with i hi
  rw [← s.norm_sq (ha.mono B hi), Real.sqrt_sq (norm_nonneg _)]

variable {σ : ℂ →+* ℂ} {Y : Type} [TopologicalSpace Y] [PlotSpace Y] [PureDim Y n]
  [Nice Y] [MeasurableSpace Y] [BorelSpace Y] (t : KData Y n)

/-- Lift a bounded operator to the completion. -/
@[no_expose] def lift (L : Form X →ₛₗ[σ] Form Y) : s.H →SL[σ] t.H :=
  ((t.inc.comp L).comp s.sq.subtype).extendOfNorm (s.inc.comp s.sq.subtype)

lemma lift_inc {L : Form X →ₛₗ[σ] Form Y}
    (h : ∃ B : ℝ, ∀ a, s.Sq a → ‖t.inc (L a)‖ ≤ B * ‖s.inc a‖) (ha : s.Sq a) :
    s.lift t L (s.inc a) = t.inc (L a) := by
  unfold lift
  obtain ⟨B,hB⟩ := h
  exact LinearMap.extendOfNorm_eq (f := (t.inc.comp L).comp s.sq.subtype)
    s.dense ⟨B,fun b => hB _ b.property⟩ ⟨a,ha⟩

/-- Fiberwise bounded operator. -/
def Fiber (L : Form X → Form X) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ a x, s.size (L a) x ≤ B * s.size a x

omit [MeasurableSpace X] [BorelSpace X] in
lemma fiber_of_normal {L : Form X → Form X} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ (e : Patch X n) z, Normal s.Ω e z → ∀ a, ‖(L a).ev e z‖ ≤ B * ‖a.ev e z‖) :
    s.Fiber L := by
  refine ⟨B,hB,fun a x => ?_⟩
  obtain ⟨e,z,hz,rfl⟩ := s.normal x
  rw [s.size_normal hz, s.size_normal hz]
  exact h _ _ hz a

namespace Fiber
variable {s} {L : Form X → Form X}

lemma sq (h : s.Fiber L) (ha : s.Sq a) : s.Sq (L a) := by
  obtain ⟨B,_,h⟩ := h
  exact ha.mono B (h a)

omit [MeasurableSpace X] [BorelSpace X] in
lemma zero (h : s.Fiber L) {x} (ha : Agree a 0 x) : Agree (L a) 0 x := by
  obtain ⟨e,z,hz,rfl⟩ := s.normal x
  rw [agree_patch' hz.mem, ev_zero] at ha ⊢
  obtain ⟨B,_,h⟩ := h
  simpa [s.size_normal hz, ha] using h a (e z)

omit [MeasurableSpace X] [BorelSpace X] in
lemma supp (h : s.Fiber L) (a) : (L a).supp ⊆ a.supp :=
  supp_subset a.closed_supp fun _ hx => h.zero (off_supp hx)

omit [MeasurableSpace X] [BorelSpace X] in
lemma compact (h : s.Fiber L) (ha : a.Compactly) : (L a).Compactly :=
  .of_subset ha (h.supp a)

lemma inc {L : Form X →ₛₗ[σ] Form X} (h : s.Fiber L) (ha : s.Sq a) :
    s.lift s L (s.inc a) = s.inc (L a) := by
  obtain ⟨B,hB,h⟩ := h
  exact s.lift_inc s ⟨B,fun b hb => s.norm_le hb hB (h b)⟩ ha

end Fiber
end KData
end OAI.AlgebraicGeometry.Langlands.Betti
