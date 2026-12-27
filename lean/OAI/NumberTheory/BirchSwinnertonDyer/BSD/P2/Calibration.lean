module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Info
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Capacity

/-!
## Calibrated sensor fields

An interface between the length-lattice flags calculus and the label
groups in the entropy realization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open SharedCat Probe

variable {P : Probe} {B : P.Stone}
variable {I L : Type*} [CompleteLattice L] [MetricSpace L]
  [LengthLattice L] [CompleteSpace L]

structure Calibrated (v : I → Score L) (q : B.Privacy) (F : L → B.Privacy)
    (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  mono : Monotone F
  le (x) : q ≤ F x
  width {x} : IsSensor v x → (F x).Width q (r * size x)
  inf {x y} : IsSensor v x → IsSensor v y → F (x ⊓ y) = F x ⊓ F y

namespace Calibrated

variable {v : I → Score L} {q : B.Privacy} {F : L → B.Privacy} {r : ℝ}

theorem bot (h : Calibrated v q F r) : F ⊥ = q := by
  refine le_antisymm ?_ (h.le _)
  simpa using h.width (IsSensor.bot v)

theorem width_inf (h : Calibrated v q F r) {x y}
    (hx : IsSensor v x) (hy : IsSensor v y) :
    (F x ⊓ F y).Width q (r * size (x ⊓ y)) :=
  h.inf hx hy ▸ h.width (hx.inf hy)

theorem width_rel (h : Calibrated v q F r) {x y}
    (hx : IsSensor v x) (hy : IsSensor v y) :
    (F x).Width (F y) (r * dirDist x y) := by
  rw [dirDist, mul_sub]
  exact (h.width hx).sub_inf (h.width_inf hx hy) (h.le y)

theorem le_iff (h : Calibrated v q F r) (hr : r ≠ 0) {x y}
    (hx : IsSensor v x) (hy : IsSensor v y) :
    F x ≤ F y ↔ x ≤ y := by
  rw [← (h.width_rel hx hy).eq_zero_iff, mul_eq_zero_iff_left hr, dirDist_eq_zero]

open Filter Topology

theorem lim_le (h : Calibrated v q F r) {x} (hx : IsSensor v x)
    {a : B.Privacy}
    {ι : Type*} {y : ι → L} (hy : ∀ i, IsSensor v (y i)) {l : Filter ι} [l.NeBot]
    (ht : Tendsto y l (𝓝 x)) (ha : ∀ᶠ i in l, F (y i) ≤ a) :
    F x ≤ a := by
  rw [← Stone.Privacy.info_bool_eq_zero]
  apply nonpos_iff_eq_zero.mp
  have hl : Tendsto (fun i => ENNReal.ofReal (r * dirDist x (y i) * Real.log 2))
      l (𝓝 0) := by
    have hd := (continuous_dirDist.tendsto (x, x)).comp (tendsto_const_nhds.prodMk_nhds ht)
    simpa [dirDist] using
      (ENNReal.tendsto_ofReal ((hd.const_mul r).mul_const (Real.log 2)))
  apply ge_of_tendsto hl
  filter_upwards [ha] with i hi
  rw [← (h.width_rel hx (hy i)).bool]
  rw [Stone.Privacy.info_add_inf_bool hi]
  exact le_self_add

theorem le_lim (h : Calibrated v q F r) {x} (hx : IsSensor v x)
    {a : B.Privacy}
    {ι : Type*} {y : ι → L} (hy : ∀ i, IsSensor v (y i)) {l : Filter ι} [l.NeBot]
    (ht : Tendsto y l (𝓝 x)) (ha : ∀ᶠ i in l, a ≤ F (y i)) :
    a ≤ F x := by
  rw [← Stone.Privacy.info_bool_eq_zero]
  apply nonpos_iff_eq_zero.mp
  have hl : Tendsto (fun i => ENNReal.ofReal (r * dirDist (y i) x * Real.log 2))
      l (𝓝 0) := by
    have hd := (continuous_dirDist.tendsto (x, x)).comp (ht.prodMk_nhds tendsto_const_nhds)
    simpa [dirDist] using
      (ENNReal.tendsto_ofReal ((hd.const_mul r).mul_const (Real.log 2)))
  apply ge_of_tendsto hl
  filter_upwards [ha] with i hi
  rw [← (h.width_rel (hy i) hx).bool]
  exact Stone.Privacy.info_mono _ hi _

theorem iInf (h : Calibrated v q F r) {ι : Type*} {x : ι → L} (hx : ∀ i, IsSensor v (x i)) :
    F (⨅ i, x i) = F ⊤ ⊓ ⨅ i, F (x i) := by
  apply le_antisymm
  · exact le_inf (h.mono le_top) (le_iInf fun i => h.mono (iInf_le _ _))
  apply h.le_lim (.iInf hx) (y := fun s => Finset.inf s x)
    (fun _ => IsSensor.finset_inf fun i _ => hx i) (tendsto_finset_inf x)
  refine .of_forall fun s => ?_
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.inf_empty]; exact inf_le_left
  | @insert i s _ ih =>
    rw [Finset.inf_insert, h.inf (hx i) (.finset_inf fun j _ => hx j)]
    exact le_inf (inf_le_of_right_le (iInf_le _ i)) ih

theorem iInf_of_nonempty (h : Calibrated v q F r) {ι : Type*} [Nonempty ι]
    {x : ι → L} (hx : ∀ i, IsSensor v (x i)) :
    F (⨅ i, x i) = ⨅ i, F (x i) := by
  inhabit ι
  rw [h.iInf hx]
  exact inf_eq_right.mpr ((iInf_le _ default).trans (h.mono le_top))

/-- Restrict a calibration, e.g. to a tensor factor via cylinder maps. -/
theorem precomp (h : Calibrated v q F r) {J K : Type*} [CompleteLattice K]
    [MetricSpace K] [LengthLattice K] [CompleteSpace K]
    {w : J → Score K} (f : K → L)
    (hi : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (hs : ∀ {x}, IsSensor w x → IsSensor v (f x))
    {c : ℝ} (hc : 0 ≤ c)
    (hsize : ∀ x, size (f x) = c * size x) :
    Calibrated w q (fun x => F (f x)) (r * c) where
  nonneg := mul_nonneg h.nonneg hc
  mono := h.mono.comp (Monotone.of_map_inf hi)
  le x := h.le _
  width hx := by simpa only [mul_assoc, hsize] using h.width (hs hx)
  inf hx hy := by rw [hi, h.inf (hs hx) (hs hy)]

end Calibrated
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
