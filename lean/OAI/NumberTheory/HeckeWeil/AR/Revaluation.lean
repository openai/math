module

public import OAI.NumberTheory.HeckeWeil.AR.Reval
public import OAI.NumberTheory.HeckeWeil.AR.ExtendedProof
public import Mathlib.Topology.MetricSpace.Completion

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

universe u

/-- Map preserving pooled data. -/
structure PoolHom {X Y : Type*} [ShiftLat X] [ShiftLat Y] (f : X → Y) : Prop where
  zero : f 0 = 0
  inf (x y) : f (x ⊓ y) = f x ⊓ f y
  sup (x y) : f (x ⊔ y) = f x ⊔ f y
  len (x) : AR.len (f x) = AR.len x
  shift (x s) : f (AR.shift x s) = AR.shift (f x) s

namespace PoolHom
variable {X Y : Type*} [ShiftLat X] [ShiftLat Y] {f : X → Y} (h : PoolHom f)
include h

lemma anchor (s : ℝ) : f (AR.anchor s) = AR.anchor s := by
  simp only [AR.anchor, h.shift, h.zero]

lemma clip (x : X) (a b : ℝ) : f (AR.clip x a b) = AR.clip (f x) a b := by
  simp only [AR.clip, h.sup, h.inf, h.anchor]

lemma mono : Monotone f := fun _ _ hxy => inf_eq_left.mp (by rw [← h.inf, inf_eq_left.mpr hxy])

lemma capped {x : X} (hx : Capped x) : Capped (f x) := by
  obtain ⟨a, b, g, k⟩ := hx
  refine ⟨a, b, ?_, ?_⟩ <;> rw [← h.anchor]
  · exact h.mono g
  · exact h.mono k

end PoolHom

namespace Revaluation

/-! ## d₁ completion -/

class IsD1 (X : Type*) [ValLat X] [PseudoMetricSpace X] : Prop where
  dist_d1 (x y : X) : dist x y = d1 x y

export IsD1 (dist_d1)

section
open UniformSpace Completion
variable {X : Type*} [ShiftLat X] [PseudoMetricSpace X] [IsD1 X]

lemma uc₂ {f : X → X → X}
    (h : ∀ x y z w, d1 (f x y) (f z w) ≤ d1 x z + d1 y w) : UniformContinuous₂ f := by
  apply LipschitzWith.uniformContinuous (K := 2)
  apply LipschitzWith.of_dist_le_mul
  rintro ⟨x, y⟩ ⟨z, w⟩
  simp only [Function.uncurry_apply_pair, Prod.dist_eq, dist_d1, NNReal.coe_ofNat]
  linarith [le_max_left (d1 x z) (d1 y w), le_max_right (d1 x z) (d1 y w), h x y z w]

local instance : Min (Completion X) := ⟨Completion.map₂ (· ⊓ ·)⟩
local instance : Max (Completion X) := ⟨Completion.map₂ (· ⊔ ·)⟩
local instance : Len (Completion X) := ⟨Completion.extension len⟩
local instance : Shift (Completion X) where
  shift x s := Completion.map (fun a => shift a s) x
  rate := rate X

local instance : ContinuousInf (Completion X) := ⟨continuous_map₂ continuous_fst continuous_snd⟩
local instance : ContinuousSup (Completion X) := ⟨continuous_map₂ continuous_fst continuous_snd⟩
local instance : ContinuousLen (Completion X) := ⟨continuous_extension⟩

lemma inf_coe (x y : X) : (x : Completion X) ⊓ y = ↑(x ⊓ y) :=
  map₂_coe_coe _ _ _ (uc₂ d1_inf_le)

lemma sup_coe (x y : X) : (x : Completion X) ⊔ y = ↑(x ⊔ y) :=
  map₂_coe_coe _ _ _ (uc₂ d1_sup_le)

lemma len_coe (x : X) : len (x : Completion X) = len x :=
  extension_coe (LipschitzWith.uniformContinuous (K := 1) (.of_dist_le_mul fun y z =>
    by rw [dist_d1 y z, NNReal.coe_one, one_mul, Real.dist_eq]; exact abs_sub_le_d1 y z)) x

lemma shift_coe (x : X) (s : ℝ) : shift (x : Completion X) s = ↑(shift x s) :=
  map_coe (f := fun y => shift y s) (Isometry.uniformContinuous (.of_dist_eq fun y z =>
    by rw [dist_d1, d1_shift, dist_d1])) x

omit [IsD1 X] in
@[local fun_prop] lemma cont_shift {T : Type*} [TopologicalSpace T] {f : T → Completion X}
    (hf : Continuous f) (s : ℝ) : Continuous (fun x => shift (f x) s) :=
  Completion.continuous_map.comp hf

local instance : Lattice (Completion X) := by
  apply Lattice.mk'
  · refine fun x y => induction_on₂ x y ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · intros; rw [sup_coe, sup_coe, sup_comm]
  · refine fun x y z => induction_on₃ x y z ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · intros; rw [sup_coe, sup_coe, sup_coe, sup_coe, sup_assoc]
  · refine fun x y => induction_on₂ x y ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · intros; rw [inf_coe, inf_coe, inf_comm]
  · refine fun x y z => induction_on₃ x y z ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · intros; rw [inf_coe, inf_coe, inf_coe, inf_coe, inf_assoc]
  · refine fun x y => induction_on₂ x y ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · intros; rw [inf_coe, sup_coe, sup_inf_self]
  · refine fun x y => induction_on₂ x y ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · intros; rw [sup_coe, inf_coe, inf_sup_self]

local instance : ShiftLat (Completion X) where
  len_mono := by
    have k (x y : Completion X) : len (x ⊓ y) ≤ len y := by
      refine induction_on₂ x y ?_ ?_
      · apply isClosed_le <;> fun_prop
      · intro a b; rw [inf_coe, len_coe, len_coe]; exact len_mono inf_le_right
    intro x y h
    simpa only [inf_eq_left.mpr h] using k x y
  len_val x y := by
    refine induction_on₂ x y ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · simp only [inf_coe, sup_coe, len_coe, len_val, implies_true]
  rate_nonneg := rate_nonneg (X := X)
  shift_zero x := by
    refine induction_on x ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · intro a; rw [shift_coe, shift_zero]
  shift_shift x s t := by
    refine induction_on x ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · intro a; rw [shift_coe, shift_coe, shift_coe, shift_shift]
  len_zero := (len_coe (0 : X)).trans len_zero
  len_shift x s := by
    refine induction_on x ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · intro a; rw [shift_coe, len_coe, len_coe]; exact len_shift a s
  shift_mono s := by
    have k (x y : Completion X) : shift (x ⊓ y) s = shift x s ⊓ shift y s := by
      refine induction_on₂ x y ?_ ?_
      · apply isClosed_eq <;> fun_prop
      · intro a b; rw [inf_coe, shift_coe, shift_coe, shift_coe, inf_coe, shift_inf]
    intro x y h
    exact inf_eq_left.mp ((k x y).symm.trans (by rw [inf_eq_left.mpr h]))
  monotone_shift x s t h := by
    rw [← inf_eq_left]
    refine induction_on x ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · intro a; rw [shift_coe, shift_coe, inf_coe, inf_eq_left.mpr (monotone_shift a h)]

local instance : IsD1 (Completion X) where
  dist_d1 x y := by
    refine induction_on₂ x y ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · intro a b
      rw [Completion.dist_eq, dist_d1, d1_eq_sub, d1_eq_sub, sup_coe, inf_coe, len_coe, len_coe]

lemma coe_hom : PoolHom ((↑) : X → Completion X) :=
  ⟨rfl, fun _ _ => (inf_coe ..).symm, fun _ _ => (sup_coe ..).symm, len_coe,
    fun _ _ => (shift_coe ..).symm⟩

/-- Step 1. The separated completion for d₁ is again a shift lattice with metric d₁. -/
lemma d1_exists (A : Type u) [ShiftLat A] :
    ∃ (Y : Type u) (_ : ShiftLat Y) (_ : MetricSpace Y) (_ : IsD1 Y)
      (_ : CompleteSpace Y) (f : A → Y), PoolHom f ∧ DenseRange f := by
  let : PseudoMetricSpace A :=
    { dist := d1
      dist_self := d1_self
      dist_comm := d1_comm
      dist_triangle := d1_triangle }
  let : IsD1 A := ⟨fun _ _ => rfl⟩
  exact ⟨Completion A, inferInstance, inferInstance, inferInstance, inferInstance,
    (↑), coe_hom, denseRange_coe⟩
end

/-! ## Passing to BT via extended distance theory -/

attribute [local instance] extendedAPI

open ELat
variable {X : Type u} [ShiftLat X]
variable {Y : Type u} [ShiftLat Y] [MetricSpace Y] [IsD1 Y]

local instance : ELat Y where
  eGap x y := ENNReal.ofReal (gap x y)
  move := shift
  mass := rate Y
  mass_nonneg := rate_nonneg
  eGap_zero {x y} := by
    rw [ENNReal.ofReal_eq_zero]
    refine ⟨fun h => inf_eq_left.mp (dist_le_zero.mp ?_), fun h => (gap_of_le h).le⟩
    rw [dist_d1, d1_of_le inf_le_left]
    exact h
  eGap_chain h g := by
    rw [← ENNReal.ofReal_add (gap_nonneg ..) (gap_nonneg ..), gap_of_ge (h.trans g),
      gap_of_ge g, gap_of_ge h]
    congr 1
    ring
  eGap_inf _ _ := by rw [gap_inf]
  eGap_sup _ _ := by rw [gap_sup]
  move_zero := shift_zero
  move_move := shift_shift
  monotone_move := monotone_shift
  eGap_move _ _ _ := by rw [AR.gap_shift]
  eGap_move_self _ _ h := by rw [gap_of_ge (le_shift _ h), len_shift, add_sub_cancel_left]

lemma ed1 (x y : Y) : eD1 x y = edist x y := by
  rw [edist_dist, dist_d1, d1, ENNReal.ofReal_add (gap_nonneg ..) (gap_nonneg ..)]
  rfl

lemma finite {y : Y} (hy : Capped y) : eD y 0 < ⊤ := by
  have hf (a : ℝ) : eD (anchor a : Y) 0 < ⊤ :=
    (eD_move_self (0 : Y) a).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨a, b, h, k⟩ := hy
  have g : eD (anchor b : Y) (anchor a) < ⊤ :=
    (eD_triangle _ 0 _).trans_lt (ENNReal.add_lt_top.mpr
      ⟨hf b, (eD_comm ..).trans_lt (hf a)⟩)
  have f := (eD_inf_right_le _ _ y).trans_lt g
  rw [inf_eq_right.mpr k, inf_eq_left.mpr h] at f
  exact (eD_triangle ..).trans_lt (ENNReal.add_lt_top.mpr ⟨f, hf a⟩)

variable [CompleteSpace Y]

local instance : Full Y := by
  apply full_of_full1
  intro u hu
  simp only [ed1] at hu ⊢
  have hc : CauchySeq u := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    simpa [Function.comp_def, ← dist_edist] using
      (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp hu
  obtain ⟨y, h⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨y, by simpa using h.edist (tendsto_const_nhds (x := y))⟩

lemma gap_val (x y : Part (0 : Y)) : gap x.val y.val = gap x y :=
  (ENNReal.ofReal_eq_ofReal_iff (gap_nonneg ..) (gap_nonneg ..)).mp (Part.eGap_val x y)

lemma dist_val (x y : Part (0 : Y)) : dist x.val y.val = d1 x y := by
  rw [dist_d1, d1, gap_val, gap_val, d1]

lemma len_of_val (x : Part (0 : Y)) : len x.val = len x := by
  have h := gap_sub_rev x.val (0 : Part (0 : Y)).val
  rw [gap_val, gap_val, gap_sub_rev, Part.val_zero, len_zero, len_zero, sub_zero, sub_zero] at h
  exact h.symm

/-- First-order density suffices. -/
lemma dense_of_d1 {B : Type*} [BT B] {f : X → B}
    (h : PoolHom f)
    (hd : ∀ y ε, 0 < ε → ∃ x, d1 (f x) y < ε) : DenseRange f := by
  intro y
  apply isClosed_closure.mem_of_tendsto (bt_tight y).tendsto_clip
  filter_upwards [eventually_gt_atTop 0] with t ht
  apply Metric.mem_closure_iff.mpr
  intro ε he
  have hp : 0 < t - -t := by linarith
  obtain ⟨x, hx⟩ := hd y (ε ^ 2 / (t - -t)) (by positivity)
  refine ⟨_, mem_range_self (clip x (-t) t), ?_⟩
  rw [h.clip, dist_comm]
  apply lt_of_pow_lt_pow_left₀ 2 he.le
  have hc := (sub_pos.mp hp).le
  refine (dist_sq_cap (inCap_clip _ hc) (inCap_clip _ hc)).trans_lt ?_
  exact (lt_div_iff₀' hp).mp ((d1_clip_le ..).trans_lt hx)

/-- Step 2. Component of zero for `eD` gives the desired BT space. -/
lemma of_d1 (cap : ∀ x : X, Capped x) {f : X → Y} (hf : PoolHom f) (hd : DenseRange f) :
    ∃ (B : Type u) (_ : BT B) (g : X → B), PoolHom g ∧ DenseRange g := by
  let g (x : X) : Part (0 : Y) := ⟨f x, finite (hf.capped (cap x))⟩
  have h : PoolHom g :=
    { zero := ELat.Part.ext (hf.zero.trans Part.val_zero.symm)
      inf := fun x y => ELat.Part.ext ((hf.inf ..).trans (Part.val_inf (g x) (g y)).symm)
      sup := fun x y => ELat.Part.ext ((hf.sup ..).trans (Part.val_sup (g x) (g y)).symm)
      len := fun _ => (len_of_val _).symm.trans (hf.len _)
      shift := fun x s => ELat.Part.ext ((hf.shift ..).trans (Part.val_shift (g x) s).symm) }
  refine ⟨_, inferInstance, g, h, dense_of_d1 h fun y ε he => ?_⟩
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp (hd y.val) ε he
  exact ⟨x, by rwa [← dist_val, dist_comm]⟩

lemma exists_bt (cap : ∀ x : X, Capped x) :
    ∃ (B : Type u) (_ : BT B) (g : X → B), PoolHom g ∧ DenseRange g := by
  obtain ⟨_, _, _, _, _, _, hf, hd⟩ := d1_exists X
  exact of_d1 cap hf hd

/-- Same structure with new valuation. -/
abbrev newLat (v : Val X) (hv : v 0 = 0) (r : ℝ)
    (hs : ∀ x t, v (shift x t) = v x + r * t) : ShiftLat X where
  len := v
  len_mono := v.mono
  len_val := v.add
  zero := 0
  rate := r
  shift := shift
  rate_nonneg := by
    have h := v.mono (le_shift 0 zero_le_one)
    rw [hs] at h
    linarith
  shift_zero := shift_zero
  shift_shift := shift_shift
  len_zero := hv
  len_shift := hs
  shift_mono := shift_mono
  monotone_shift := monotone_shift

end Revaluation

lemma revalAPI : RevalAPI where
  exists_reval {X} _ cap v hv r hs := by
    obtain ⟨Y, bt, g, h, d⟩ := @Revaluation.exists_bt X (Revaluation.newLat v hv r hs) cap
    obtain ⟨z, i, s, l, t⟩ := h
    exact ⟨{ Y := Y, bt := bt, map := g, zero := z, shift := t, len := l,
             inf := i, sup := s, dense := d }⟩

end OAI.NumberTheory.HeckeWeil.AR
