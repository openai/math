module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Bindery
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Offset
import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Dawn

/-!
# Through the looking glass

At standard reading twists, dotted outputs are Stone.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura

open Scale REC CX

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] {I : Batch}

section

variable {p : Panel K} {E : Point} {X : Hull E I K}
local notation "W" => Bed.w (p.bed I)

/-- Stone at rectangular twists of ordinary widths, warm except
possibly at one axis. -/
private theorem stone_rect (bp : p.OK) (hx : p.Use X.F) (sx : Sticker p.P p.b X)
    {d : HD I K} (rect : d.2 = 0)
    (r : ℕ → ℝ) (hr : ∀ i, W d i = HB.const I (r i))
    (x : ℕ) (warm : ∀ i, x ≠ i → 0 ≤ r i) :
    E.Stone (X.dot ∅ d 1) := by
  have high i (hi : x ≠ i) : 0 ≤ W d i := by rw [hr]; exact HB.nonneg_const (warm i hi)
  rcases le_total 0 (r x) with pos|neg
  · have trivial : Subsingleton ((X.F.slot ∅ d).H 1) := by
      refine hx.loom.rect_upper rfl rect ?_ 1 (by decide)
      intro i
      rcases eq_or_ne x i with rfl|ne
      · rw [hr]
        exact HB.nonneg_const pos
      exact high i ne
    exact Point.Stone.subsingleton
  have cold : 0 ≤ -W d x := by
    rw [hr, ← map_neg]
    exact HB.nonneg_const (by linarith)
  have low i : W d i ≪ₙ 1 := by rw [hr]; exact HB.const_nano_one _
  have cool : -W d x ≪ₙ 1 := by rw [hr, ← map_neg]; exact HB.const_nano_one _
  have dawn : Dawn p d x :=
    ⟨rect, high, cold, fun i ↦ (low i).trans one_enough, cool.trans one_enough⟩
  exact (dawn.tie bp hx hx sx sx low cool).left

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private theorem charge_cost (p : Panel K) (v : Poles K) (i : ℕ) :
    Bed.w (p.bed I) (charge I v) i = HB.const I (REC.width p.b v i) := by
  rw [REC.width, map_add, Bed.w]
  let g : ℕ →₀ HP I K := (charge I v).1
  change _ + Bed.shift (p.bed I) (rect g) i = _
  rw [Bed.shift_rect_apply]
  exact congrArg (_ + ·) (HP.width_const _)

private theorem stone_reading (bp : p.OK) (hx : p.Use X.F) (sx : Sticker p.P p.b X)
    {v : Poles K} (hw : Warm p.b v)
    (S : Finset (Place ℚ)) (x : ℕ) (d e : ℝ) :
    E.Stone (X.dot ∅ (offset I v (Arc.float S x d e)) 1) := by
  classical
  let cost : ℝ := -((S.erase Arc.archPin).card * d) - (S ∩ {Arc.archPin}).card * e
  refine stone_rect bp hx sx (by simp [charge_snd, Arc.float, Arc.stock])
    (fun i ↦ REC.width p.b v i + if x = i then cost else 0) ?_ x ?_
  · intro i
    by_cases h : x = i <;>
      simp [Bed.w_add, charge_cost, Arc.float, Arc.stock, h, cost]
  · intro i ne
    simpa only [ite_eq_right ne, add_zero] using (hw i).le

end

/-- In particular for glimpses (`e = 0`). -/
public theorem Bindery.quartz {A : Aura K} (h : A.Bindery) (I : Batch)
    {v : Poles K} (hw : Warm A.b v)
    (S : Finset (Place ℚ)) (x : ℕ) (d e : ℝ) :
    A.Z.Stone ((h.sky I).dot ∅ (offset I v (Arc.float S x d e)) 1) :=
  let n := h.nation 2 I
  stone_reading (p := A.quay) A.D.pos n.xUse n.xWin hw S x d e

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura
