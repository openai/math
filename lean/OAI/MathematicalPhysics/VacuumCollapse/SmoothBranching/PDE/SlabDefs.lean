module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SobolevDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Sobolev balls on time slabs

`HSlab m` tracks continuity jointly and a uniform-in-time Sobolev bound on
the slices. The separate joint continuity condition renders passage to
limits straightforward; in particular we do *not* need to conclude
continuity into the top-order Sobolev norm in our compactness arguments.

`HMixed m k` controls in addition up to `k` time derivatives, losing one
spatial order per time derivative. We leave some headroom spatially:
`k + 6 ≤ m` in applications. The main spacetime ball `HFull m` is the case
`k = m - 6`; the other values are useful for bootstrap.

These balls are designed especially for use on **open** time slabs.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology

local notation "Y" => Fin 4 → ℝ
local notation "X" => Fin 3 → ℝ

variable {I J : Set ℝ} {y : Y} {E : Type*}

def slab (I : Set ℝ) : Set Y := {y | y 0 ∈ I}

lemma mem_slab : y ∈ slab I ↔ y 0 ∈ I := Iff.rfl

@[simp] lemma tx_mem_slab (t : ℝ) (x : X) : tx t x ∈ slab I ↔ t ∈ I := Iff.rfl

lemma slab_mono (h : I ⊆ J) : slab I ⊆ slab J := fun _ hy => h hy

lemma isOpen_slab (h : IsOpen I) : IsOpen (slab I) := h.preimage (continuous_apply _)

lemma isClosed_slab (h : IsClosed I) : IsClosed (slab I) := h.preimage (continuous_apply _)

def slice (u : Y → E) (t : ℝ) (x : X) : E := u (tx t x)

lemma slice_apply (u : Y → E) (t : ℝ) (x : X) : slice u t x = u (tx t x) := rfl

@[simp] lemma slice_sp (u : Y → E) (y : Y) : slice u (y 0) (sp y) = u y :=
  congrArg u (tx_sp y)

lemma eqOn_slab_iff {u v : Y → E} :
    EqOn u v (slab I) ↔ ∀ t ∈ I, slice u t = slice v t := by
  refine ⟨fun h t ht => funext fun x => h (x := tx t x) ht, ?_⟩
  intro h y hy
  simpa only [slice_sp] using congrFun (h (y 0) hy) (sp y)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Spatial partial derivative using only the slice (without assuming
differentiability in time). -/
def spd (i : Fin 3) (u : Y → E) (y : Y) : E :=
  pd i (slice u (y 0)) (sp y)

lemma slice_spd (i : Fin 3) (u : Y → E) (t : ℝ) :
    slice (spd i u) t = pd i (slice u t) := by
  funext x
  rw [slice_apply, spd, sp_tx, tx_zero]

/-- A spatial Sobolev ball, uniform on a time slab. -/
structure HSlab (m : ℕ) (I : Set ℝ) (u : Y → E) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  continuousOn : ContinuousOn u (slab I)
  ball (t : ℝ) (ht : t ∈ I) : HBall m (slice u t) r

/-- A mixed ball: the time derivatives through order `k`,
with `m - i` Sobolev control on order `i`. We require differentiability
in a neighborhood to make linearity unconditional on `I`. -/
structure HMixed (m k : ℕ) (I : Set ℝ) (u : Y → E) (r : ℝ) : Prop where
  jet (i : ℕ) (hi : i ≤ k) : HSlab (m - i) I (pds (List.replicate i 0) u) r
  diff (i : ℕ) (hi : i < k) :
    ∀ y ∈ slab I, ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ (pds (List.replicate i 0) u) z

/-- Main spacetime ball at level `m`. -/
abbrev HFull (m : ℕ) (I : Set ℝ) (u : Y → E) (r : ℝ) :=
  HMixed m (m - 6) I u r

variable {u v : Y → E} {m n k j : ℕ} {r R : ℝ}

namespace HSlab

lemma mono (h : HSlab m I u r) (hR : r ≤ R) : HSlab m I u R :=
  ⟨h.nonneg.trans hR, h.continuousOn, fun t ht => (h.ball t ht).mono hR⟩

lemma lower (h : HSlab m I u r) (hn : n ≤ m) : HSlab n I u r :=
  ⟨h.nonneg, h.continuousOn, fun t ht => (h.ball t ht).lower hn⟩

lemma restrict (h : HSlab m I u r) (hJ : J ⊆ I) : HSlab m J u r :=
  ⟨h.nonneg, h.continuousOn.mono (slab_mono hJ), fun t ht => h.ball t (hJ ht)⟩

lemma congr (h : HSlab m I u r) (he : EqOn v u (slab I)) : HSlab m I v r := by
  refine ⟨h.nonneg, h.continuousOn.congr he, fun t ht => ?_⟩
  rw [eqOn_slab_iff.mp he t ht]
  exact h.ball t ht

end HSlab

namespace HMixed

lemma hSlab (h : HMixed m k I u r) : HSlab m I u r :=
  h.jet 0 (Nat.zero_le k)

lemma nonneg (h : HMixed m k I u r) : 0 ≤ r := h.hSlab.nonneg

lemma continuousOn (h : HMixed m k I u r) : ContinuousOn u (slab I) :=
  h.hSlab.continuousOn

lemma ball (h : HMixed m k I u r) (t : ℝ) (ht : t ∈ I) : HBall m (slice u t) r :=
  h.hSlab.ball t ht

lemma differentiableAt (h : HMixed m k I u r) (hk : 1 ≤ k) (hy : y ∈ slab I) :
    DifferentiableAt ℝ u y :=
  (h.diff 0 hk y hy).self_of_nhds

lemma mono (h : HMixed m k I u r) (hR : r ≤ R) : HMixed m k I u R :=
  ⟨fun i hi => (h.jet i hi).mono hR, h.diff⟩

lemma lower (h : HMixed m k I u r) (hn : n ≤ m) (hj : j ≤ k) : HMixed n j I u r :=
  ⟨fun i hi => (h.jet i (hi.trans hj)).lower (Nat.sub_le_sub_right hn i),
   fun i hi => h.diff i (lt_of_lt_of_le hi hj)⟩

lemma restrict (h : HMixed m k I u r) (hJ : J ⊆ I) : HMixed m k J u r :=
  ⟨fun i hi => (h.jet i hi).restrict hJ,
   fun i hi y hy => h.diff i hi y (slab_mono hJ hy)⟩

end HMixed

lemma HFull.lower (h : HFull m I u r) (hn : n ≤ m) : HFull n I u r :=
  HMixed.lower h hn (Nat.sub_le_sub_right hn _)

lemma hMixed_zero : HMixed m 0 I u r ↔ HSlab m I u r := by
  refine ⟨HMixed.hSlab, fun h => ⟨?_, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩⟩
  rintro (_ | i) hi
  · exact h
  · exact False.elim (Nat.not_lt_zero i hi)

private lemma jet_succ (i : ℕ) (w : Y → E) :
    pds (List.replicate (i + 1) 0) w = pds (List.replicate i 0) (pd 0 w) := by
  rw [List.replicate_succ', pds_append]
  rfl

lemma hMixed_succ :
    HMixed m (k + 1) I u r ↔ HSlab m I u r ∧
      (∀ y ∈ slab I, ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ u z) ∧
      HMixed (m - 1) k I (pd 0 u) r := by
  constructor
  · intro h
    refine ⟨h.hSlab, h.diff 0 (Nat.succ_pos k), ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
    · rw [← jet_succ, Nat.sub_sub, Nat.add_comm 1]
      exact h.jet _ (Nat.succ_le_succ hi)
    · rw [← jet_succ]
      exact h.diff _ (Nat.succ_lt_succ hi)
  · rintro ⟨h, hd, h'⟩
    constructor
    · rintro (_ | i) hi
      · exact h
      · rw [jet_succ, Nat.add_comm i, ← Nat.sub_sub]
        exact h'.jet i (Nat.le_of_succ_le_succ hi)
    · rintro (_ | i) hi
      · exact hd
      · rw [jet_succ]
        exact h'.diff i (Nat.lt_of_succ_lt_succ hi)

lemma hMixed_succ_of_open (hI : IsOpen I) :
    HMixed m (k + 1) I u r ↔ HSlab m I u r ∧
      (∀ y ∈ slab I, DifferentiableAt ℝ u y) ∧
      HMixed (m - 1) k I (pd 0 u) r := by
  rw [hMixed_succ]
  refine and_congr_right' (and_congr_left' ?_)
  exact ⟨fun h y hy => (h y hy).self_of_nhds,
    fun h y hy => ((isOpen_slab hI).eventually_mem hy).mono h⟩

lemma HMixed.congr_nhds (h : HMixed m k I u r)
    (he : ∀ y ∈ slab I, v =ᶠ[𝓝 y] u) : HMixed m k I v r := by
  induction k generalizing u v m with
  | zero =>
      exact hMixed_zero.mpr (h.hSlab.congr (fun y hy => (he y hy).eq_of_nhds))
  | succ k ih =>
      obtain ⟨h0, hd, h'⟩ := hMixed_succ.mp h
      refine hMixed_succ.mpr ⟨h0.congr (fun y hy => (he y hy).eq_of_nhds), ?_, ih h' ?_⟩
      · intro y hy
        filter_upwards [hd y hy, (he y hy).eventuallyEq_nhds] with z hz hez
        exact DifferentiableAt.congr_of_eventuallyEq hz hez
      · intro y hy
        filter_upwards [(he y hy).eventuallyEq_nhds] with z hez
        change v =ᶠ[𝓝 z] u at hez
        rw [pd, pd, hez.fderiv_eq]

lemma HMixed.congr (h : HMixed m k I u r) (hI : IsOpen I) (he : EqOn v u (slab I)) :
    HMixed m k I v r :=
  h.congr_nhds fun _ hy => he.eventuallyEq_of_mem ((isOpen_slab hI).mem_nhds hy)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE
