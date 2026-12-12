module

public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Algebra.Pi
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.ZeroAndBoundedAtFilter
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Real germs modulo infinitesimal errors

Along an ultrafilter, real germs form an ordered field. The map `trim` chooses
representatives modulo functions tending to zero. It fixes constants, is
linear and monotone, and preserves maxima and absolute values.
-/

public section
noncomputable section

namespace OAI.Analysis

open Filter Topology

/-- Ordered field of real germs. -/
def RealGerm {ι : Type*} (U : Ultrafilter ι) := Germ (U : Filter ι) ℝ

variable {ι : Type*} (U : Ultrafilter ι)

@[implicit_reducible] def realGermField : Field (RealGerm U) := inferInstanceAs (Field (Germ _ _))
@[implicit_reducible] def realGermLinearOrder : LinearOrder (RealGerm U) := inferInstanceAs (LinearOrder (Germ _ _))
attribute [instance] realGermField realGermLinearOrder
instance : IsStrictOrderedRing (RealGerm U) := inferInstanceAs (IsStrictOrderedRing (Germ _ _))

def RealGerm.seq : (ι → ℝ) →+* RealGerm U := Germ.coeRingHom (R := ℝ) (U : Filter ι)

@[implicit_reducible] def realGermAlgebra : Algebra ℝ (RealGerm U) := ((RealGerm.seq U).comp (algebraMap ℝ (ι → ℝ))).toAlgebra

attribute [instance] realGermAlgebra
private theorem strictMono_const : StrictMono (algebraMap ℝ (RealGerm U)) :=
  fun _ _ h => Germ.const_lt (φ := U) h

instance : IsStrictOrderedModule ℝ (RealGerm U) where
  smul_lt_smul_of_pos_left _ h _ _ l := by
    simpa only [Algebra.smul_def] using
      mul_lt_mul_of_pos_left l (by simpa using strictMono_const U h)
  smul_lt_smul_of_pos_right _ h _ _ l := by
    simpa only [Algebra.smul_def] using mul_lt_mul_of_pos_right (strictMono_const U l) h

private def RealGerm.seqAlg : (ι → ℝ) →ₐ[ℝ] RealGerm U where
  __ := RealGerm.seq U
  commutes' _ := rfl

theorem RealGerm.seq_const (c : ℝ) : seq U (fun _ => c) = algebraMap ℝ _ c := (seqAlg U).commutes c

variable {U} {f g : ι → ℝ}

theorem RealGerm.seq_lt :
    seq U f < seq U g ↔ ∀ᶠ i in U, f i < g i := Germ.coe_lt (φ := U) (f := f) (g := g)
theorem RealGerm.seq_le :
    seq U f ≤ seq U g ↔ ∀ᶠ i in U, f i ≤ g i := Germ.coe_le (l := (U : Filter ι)) (f := f) (g := g)

variable (U) in
private theorem exists_trim :
    ∃ t : (ι → ℝ) →ₗ[ℝ] RealGerm U,
      (∀ c, t (fun _ => c) = algebraMap ℝ _ c) ∧
      (∀ f, Tendsto f U (𝓝 0) → t f = 0) ∧
      (∀ f ε, 0 < ε → |RealGerm.seq U f - t f| < algebraMap ℝ _ ε) := by
  let q : Submodule ℝ (ι → ℝ) := zeroAtFilterSubmodule ℝ U
  let c := Algebra.linearMap ℝ (ι → ℝ)
  have dis : Disjoint (LinearMap.range c) q := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨x, rfl⟩ (h : Tendsto _ _ _)
    have : x = 0 := tendsto_nhds_unique tendsto_const_nhds h
    simp [this]
  obtain ⟨p, cp, hpq⟩ := dis.exists_isCompl
  let s := p.projection q hpq
  refine ⟨(RealGerm.seqAlg U).toLinearMap.comp s, ?_, ?_, ?_⟩
  · intro x
    have h : s (c x) = c x := Submodule.projection_apply_left hpq ⟨_, cp ⟨x,rfl⟩⟩
    exact congrArg (RealGerm.seq U) h
  · intro f h
    have : s f = 0 := (Submodule.projection_apply_eq_zero_iff hpq).2 h
    simp [this]
  · intro f ε h
    change |RealGerm.seq U f - RealGerm.seq U (s f)| < _
    have hx : Tendsto (f - s f) U (𝓝 0) := Submodule.sub_projection_mem hpq f
    rw [← map_sub, abs_lt]
    exact ⟨(RealGerm.seq_lt (f := fun _ => -ε)).mpr (hx.eventually (lt_mem_nhds (neg_lt_zero.mpr h))),
      (RealGerm.seq_lt (g := fun _ => ε)).mpr (hx.eventually (gt_mem_nhds h))⟩

variable (U)

def trimLinear : (ι → ℝ) →ₗ[ℝ] RealGerm U := (exists_trim U).choose

/-- Trimming: linearly project a real sequence along infinitesimals, fixing constants.
A finer choice of projection should be immaterial. -/
@[expose] def trim (x : ι → ℝ) := trimLinear U x

@[simp] theorem trim_const (c : ℝ) :
    trim U (fun _ => c) = algebraMap ℝ _ c := by
  simpa [trim, trimLinear] using (exists_trim U).choose_spec.1 c

variable (f g)
theorem trim_add : trim U (fun i => f i + g i) = trim U f + trim U g :=
  map_add (trimLinear U) f g
theorem trim_neg : trim U (fun i => - f i) = - trim U f :=
  map_neg (trimLinear U) f
theorem trim_sub : trim U (fun i => f i - g i) = trim U f - trim U g :=
  map_sub (trimLinear U) f g
theorem trim_const_mul (c : ℝ) :
    trim U (fun i => c * f i) = algebraMap ℝ _ c * trim U f := by
  rw [← Algebra.smul_def]
  exact map_smul (trimLinear U) _ _
theorem trim_mul_const (c : ℝ) :
    trim U (fun i => f i * c) = trim U f * algebraMap ℝ _ c := by
  rw [mul_comm, ← trim_const_mul]
  simp only [mul_comm]

variable {U f g}

theorem trim_zero (h : Tendsto f U (𝓝 0)) : trim U f = 0 := by
  unfold trim trimLinear
  exact (exists_trim U).choose_spec.2.1 f h

theorem trim_close {ε : ℝ} (f) (h : 0 < ε) :
    |RealGerm.seq U f - trim U f| < algebraMap ℝ _ ε := by
  unfold trim trimLinear
  exact (exists_trim U).choose_spec.2.2 f ε h

theorem trim_pos_of_eventually {c : ℝ} (h : 0 < c) (hf : ∀ᶠ i in U, c ≤ f i) :
    0 < trim U f := by
  have h1 : algebraMap ℝ _ c ≤ RealGerm.seq U f := (RealGerm.seq_le (f := fun _ => c)).mpr hf
  linarith [(abs_lt.mp (trim_close (U := U) f h)).2]

theorem trim_pos_iff :
    0 < trim U f ↔ ∃ c > (0 : ℝ), ∀ᶠ i in U, c ≤ f i := by
  refine ⟨fun h => ?_, fun ⟨_, h, hf⟩ => trim_pos_of_eventually h hf⟩
  by_contra hn
  refine h.ne' (trim_zero ?_)
  rw [tendsto_order]
  constructor
  · intro b hb
    apply (RealGerm.seq_lt (f := fun _ => b)).mp
    have hh := (abs_lt.mp (trim_close (U := U) f (neg_pos.mpr hb))).1
    rw [map_neg, neg_neg] at hh
    change algebraMap ℝ _ b < RealGerm.seq U f
    linarith
  · intro b hb
    have : ¬ ∀ᶠ i in U, b ≤ f i := fun hf => hn ⟨b, hb, hf⟩
    simpa using Ultrafilter.eventually_not.mpr this

theorem trim_lt_iff :
    trim U f < trim U g ↔ ∃ c > (0 : ℝ), ∀ᶠ i in U, f i + c ≤ g i := by
  rw [← sub_pos, ← trim_sub, trim_pos_iff]
  simp [le_sub_iff_add_le']

theorem trim_le_iff :
    trim U f ≤ trim U g ↔ ∀ c > (0 : ℝ), ∀ᶠ i in U, f i < g i + c := by
  rw [← not_lt, trim_lt_iff]
  simp only [not_exists, not_and, ← Ultrafilter.eventually_not, not_le]

theorem trim_mono (h : ∀ᶠ i in U, f i ≤ g i) : trim U f ≤ trim U g :=
  trim_le_iff.mpr fun _ hc => h.mono fun _ hfg => hfg.trans_lt (lt_add_of_pos_right _ hc)

theorem trim_nonneg (h : ∀ᶠ i in U, 0 ≤ f i) : 0 ≤ trim U f := by
  simpa using trim_mono h

theorem trim_congr (h : ∀ᶠ i in U, f i = g i) : trim U f = trim U g :=
  le_antisymm (trim_mono (h.mono fun _ => le_of_eq)) (trim_mono (h.mono fun _ => ge_of_eq))

theorem trim_eq_zero_iff :
    trim U f = 0 ↔ Tendsto f U (𝓝 0) := by
  refine ⟨fun h => tendsto_order.mpr ⟨?_,?_⟩, trim_zero⟩
  · intro b hb
    have := trim_le_iff (f := fun _ => 0) (g := f) (U := U) |>.mp (by simp [h])
    simpa [← sub_eq_add_neg] using this _ (neg_pos.mpr hb)
  · simpa using trim_le_iff (g := fun _ => 0) (f := f) (U := U) |>.mp (by simp [h])

theorem trim_eq_iff :
    trim U f = trim U g ↔ Tendsto (fun i => f i - g i) U (𝓝 0) := by
  rw [← sub_eq_zero, ← trim_sub, trim_eq_zero_iff]

theorem trim_tendsto_iff {x : ℝ} :
    trim U f = algebraMap ℝ _ x ↔ Tendsto f U (𝓝 x) := by
  rw [← trim_const, trim_eq_iff, tendsto_sub_nhds_zero_iff]

theorem trim_gap (h : ∀ ε > (0 : ℝ), trim U f ≤ trim U g + algebraMap ℝ _ ε) :
    trim U f ≤ trim U g := by
  apply trim_le_iff.mpr
  intro c hc
  have hc' := h _ (half_pos hc)
  rw [← trim_const, ← trim_add] at hc'
  simpa [add_assoc] using trim_le_iff.mp hc' _ (half_pos hc)

/-- Decode a real in the image (arbitrary otherwise). -/
def RealGerm.toReal : RealGerm U → ℝ := Function.invFun (algebraMap ℝ _)

@[simp] theorem RealGerm.toReal_ofReal (x : ℝ) :
    RealGerm.toReal (U := U) (algebraMap ℝ _ x) = x :=
  Function.leftInverse_invFun (algebraMap_strictMono _).injective x

variable {a b : ℝ}

theorem trim_bounded
    (ha : algebraMap ℝ _ a ≤ trim U f) (hb : trim U f ≤ algebraMap ℝ _ b) :
    trim U f = algebraMap ℝ _ (trim U f).toReal := by
  rw [← trim_const] at ha hb
  have h : (U.map f : Filter ℝ) ≤ 𝓟 (Set.Icc (a - 1) (b + 1)) := by
    rw [le_principal_iff]
    exact ((trim_le_iff.mp ha _ one_pos).and (trim_le_iff.mp hb _ one_pos)).mono
      fun _ hh => ⟨sub_le_iff_le_add.mpr hh.1.le, hh.2.le⟩
  obtain ⟨x,-,hx⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map f) h
  rw [trim_tendsto_iff.mpr (show Tendsto f U (𝓝 x) from hx), RealGerm.toReal_ofReal]

theorem tendsto_trim_bounded
    (ha : algebraMap ℝ _ a ≤ trim U f) (hb : trim U f ≤ algebraMap ℝ _ b) :
    Tendsto f U (𝓝 (trim U f).toReal) :=
  trim_tendsto_iff.mp (trim_bounded ha hb)

section

variable (U f g)

theorem trim_max :
    trim U (fun i => max (f i) (g i)) = max (trim U f) (trim U g) := by
  rcases le_total (RealGerm.seq U f) (RealGerm.seq U g) with h|h
  · exact (trim_congr ((RealGerm.seq_le.mp h).mono fun _ => max_eq_right)).trans
      (max_eq_right (trim_mono (RealGerm.seq_le.mp h))).symm
  · exact (trim_congr ((RealGerm.seq_le.mp h).mono fun _ => max_eq_left)).trans
      (max_eq_left (trim_mono (RealGerm.seq_le.mp h))).symm

theorem trim_abs :
    trim U (fun i => |f i|) = |trim U f| := by
  change trim U (fun i => max (f i) (-f i)) = max _ _
  rw [trim_max, trim_neg]

theorem trim_div_const (c : ℝ) :
    trim U (fun i => f i / c) = trim U f / algebraMap ℝ _ c := by
  simp only [div_eq_mul_inv, trim_mul_const, map_inv₀]

end
