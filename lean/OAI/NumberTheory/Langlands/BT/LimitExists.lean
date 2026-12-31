module

public import OAI.NumberTheory.Langlands.BT.Limit
import OAI.NumberTheory.Langlands.BT.LimitIntegral
import OAI.Combinatorics.Langlands.RankFn
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith

/-!
# Existence of BT limits

Take the rank metric quotient of the bounded representatives. No tightness
condition! Passing call integrals on compact intervals to the limit gives
integrability on the half line.
-/

noncomputable section

open Filter Topology MeasureTheory
namespace OAI.NumberTheory.Langlands.BT

open Combinatorics.Langlands

universe v w
variable {ι : Type v} {u : Ultrafilter ι}
    {X : ι → Type w} [∀ i, Zero (X i)] [∀ i, MetricSpace (X i)]
    {x y z : ∀ i, X i}
    [∀ i, Lattice (X i)] [∀ i, Ranked (X i)] [∀ i, BT (X i)] [∀ i, BTMetric (X i)]

public theorem Bounded.shift (hx : Bounded u x) {m : ℝ}
    (hm : Tendsto (fun i => mass (X i)) u (𝓝 m)) (t : ℝ) :
    Bounded u (fun i => shift (x i) t) :=
  hx.of_tendsto_dist (d := √m * |t|) ((hm.sqrt.mul_const |t|).congr'
    (Eventually.of_forall fun _ => ((BTMetric.dist_shift_self _ _).symm.trans (dist_comm ..))))

private theorem bounded_sup_inf (hx : Bounded u x) (hy : Bounded u y) :
    Bounded u (fun i => x i ⊔ y i) ∧ Bounded u (fun i => x i ⊓ y i) := by
  obtain ⟨D, hD⟩ := hx.exists_tendsto_dist hy
  obtain ⟨d, hd⟩ := exists_gt D
  obtain ⟨C, hC⟩ := hy
  constructor <;> refine ⟨d + C, ?_⟩
  all_goals
    filter_upwards [hD.eventually (ge_mem_nhds hd), hC] with i hi hi'
    refine (dist_triangle _ (y i) _).trans (add_le_add (le_trans ?_ hi) hi')
  · simpa using BTMetric.dist_sup_right_le (x i) (y i) (y i)
  · simpa using BTMetric.dist_inf_right_le (x i) (y i) (y i)

public theorem Bounded.sup (hx : Bounded u x) (hy : Bounded u y) :
    Bounded u (fun i => x i ⊔ y i) := (bounded_sup_inf hx hy).1

public theorem Bounded.inf (hx : Bounded u x) (hy : Bounded u y) :
    Bounded u (fun i => x i ⊓ y i) := (bounded_sup_inf hx hy).2

variable {m r : ℝ}

private theorem rank_lim (hx : Bounded u x)
    (hm : Tendsto (fun i => mass (X i)) u (𝓝 m))
    (hr : Tendsto (fun i => rk (0 : X i)) u (𝓝 r)) :
    ∃ d, Tendsto (fun i => rk (x i)) u (𝓝 d) := by
  obtain ⟨D, hD⟩ := hx.exists_tendsto_dist bounded_zero
  obtain ⟨lo, hlo⟩ := exists_lt (r - √m * D)
  obtain ⟨hi, hhi⟩ := exists_gt (r + √m * D)
  have hb : ∀ᶠ i in u, rk (x i) ∈ Set.Icc lo hi := by
    filter_upwards [(hr.sub (hm.sqrt.mul hD)).eventually (le_mem_nhds hlo),
      (hr.add (hm.sqrt.mul hD)).eventually (ge_mem_nhds hhi)] with i hi hi'
    obtain ⟨h₁, h₂⟩ := abs_le.mp (BTMetric.abs_rk_sub_le_dist (x i) 0)
    constructor <;> linarith
  obtain ⟨d, _, hd⟩ := (isCompact_Icc (a := lo) (b := hi)).ultrafilter_le_nhds
    (u.map fun i => rk (x i)) (le_principal_iff.mpr hb)
  exact ⟨d, hd⟩

public theorem integrable_of_tendsto_gap (hx : Bounded u x) (hy : Bounded u y)
    (hm : Tendsto (fun i => mass (X i)) u (𝓝 m))
    {f : ℝ → ℝ}
    (hf : ∀ t, Tendsto (fun i => gap (x i) (shift (y i) t)) u (𝓝 (f t))) :
    IntegrableOn f (Set.Ici 0) := by
  obtain ⟨D, hD⟩ := hx.exists_tendsto_dist hy
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  have hc := continuous_of_tendsto_gap hm hf
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (D ^ 2 / 2) _
    (fun _ => (hc.intervalIntegrable ..).1) (tendsto_id (α := ℝ)) ?_
  have hn (t) : 0 ≤ f t := ge_of_tendsto' (hf t) (fun _ => gap_nonneg ..)
  refine Eventually.of_forall fun t => ?_
  simp only [Real.norm_eq_abs, abs_of_nonneg (hn _)]
  apply le_of_tendsto_of_tendsto' (tendsto_integral_gap hm hf 0 t)
    ((hD.pow 2).div_const 2)
  intro i
  simp only [dist_eq_d₂]
  linarith [sqGap_sub_shift (x i) (y i) t, sqGap_nonneg (x i) (shift (y i) t),
    sqGap_le_d₂_sq (x i) (y i)]

variable (u X) in
private abbrev Raw := {x : ∀ i, X i // Bounded u x}

private local instance : Lattice (Raw u X) :=
  Subtype.lattice (fun _ _ => Bounded.sup) (fun _ _ => Bounded.inf)

private theorem build
    (hm : Tendsto (fun i => mass (X i)) u (𝓝 m))
    {Y : Type (max v w)} [Lattice Y] [Ranked Y]
    (j : Raw u X → Y) (hs : Function.Surjective j)
    (hsup : ∀ x y, j (x ⊔ y) = j x ⊔ j y)
    (hinf : ∀ x y, j (x ⊓ y) = j x ⊓ j y)
    (hr : ∀ x, Tendsto (fun i => rk (x.val i)) u (𝓝 (rk (j x)))) :
    ∃ Z : Space.{max v w}, Nonempty (Limit u X Z) := by
  let T (x : Raw u X) (t : ℝ) : Raw u X := ⟨_, x.property.shift hm t⟩
  have hgap (x y : Raw u X) : Tendsto (fun i => gap (x.val i) (y.val i)) u
      (𝓝 (gap (j x) (j y))) := by
    unfold gap
    rw [← hinf]
    exact (hr x).sub (hr _)
  have mono : Monotone j := fun x y h =>
    sup_eq_right.mp (by rw [← hsup, sup_eq_right.mpr h])
  have mt {x y : Raw u X} (h : j x ≤ j y) (t : ℝ) : j (T x t) ≤ j (T y t) := by
    rw [← gap_eq_zero, ← gap_eq_zero.mpr h]
    exact tendsto_nhds_unique (hgap ..)
      ((hgap x y).congr' (Eventually.of_forall fun _ => (gap_shift_shift ..).symm))
  choose rep hrep using fun p => hs p
  let S (p : Y) t := j (T (rep p) t)
  have sj (x : Raw u X) (t) : S (j x) t = j (T x t) :=
    le_antisymm (mt (hrep _).le _) (mt (hrep _).ge _)
  let : Zero Y := ⟨j ⟨_, bounded_zero⟩⟩
  let : BT Y := {
    mass := m
    mass_nonneg := ge_of_tendsto' hm (fun _ => mass_nonneg)
    shift := S
    shift_zero p := by
      obtain ⟨x, rfl⟩ := hs p
      rw [sj]
      exact congrArg j (Subtype.ext (funext fun _ => shift_zero _))
    shift_shift p s t := by
      obtain ⟨x, rfl⟩ := hs p
      rw [sj x s, sj, sj]
      exact congrArg j (Subtype.ext (funext fun _ => shift_shift ..))
    shift_mono {p q s t} h g := by
      obtain ⟨x, rfl⟩ := hs p
      obtain ⟨y, rfl⟩ := hs q
      rw [sj, sj]
      exact (mt h _).trans (mono (fun _ => shift_mono le_rfl g))
    rk_shift p t := by
      obtain ⟨x, rfl⟩ := hs p
      rw [sj]
      exact tendsto_nhds_unique (hr (T x t)) (((hr x).add (hm.mul_const t)).congr'
        (Eventually.of_forall fun _ => (rk_shift ..).symm))
    integrable_gap p q := by
      obtain ⟨x, rfl⟩ := hs p
      obtain ⟨y, rfl⟩ := hs q
      refine integrable_of_tendsto_gap y.property x.property hm (fun t => ?_)
      rw [sj]
      exact hgap y (T x t)
  }
  let := metricSpace Y
  refine ⟨{ Pt := Y }, ?_⟩
  change Nonempty (Limit u X Y)
  exact ⟨{
    Rep x p := ∃ h, j ⟨x, h⟩ = p
    rep_iff _ := ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩
    surj p := ⟨_, (rep p).property, hrep p⟩
    rep_zero := ⟨bounded_zero, rfl⟩
    rep_sup := by
      rintro x y _ _ ⟨hx, rfl⟩ ⟨hy, rfl⟩
      exact ⟨hx.sup hy, hsup ⟨x, hx⟩ ⟨y, hy⟩⟩
    rep_inf := by
      rintro x y _ _ ⟨hx, rfl⟩ ⟨hy, rfl⟩
      exact ⟨hx.inf hy, hinf ⟨x, hx⟩ ⟨y, hy⟩⟩
    rep_shift := by
      rintro x _ ⟨hx, rfl⟩ t
      exact ⟨hx.shift hm _, (sj ⟨x, hx⟩ t).symm⟩
    tendsto_mass := hm
    tendsto_rk := by rintro x _ ⟨hx, rfl⟩; exact hr ⟨x, hx⟩
  }⟩

/-- Existence of tight limit. -/
public theorem exists_limit
    (hm : Tendsto (fun i => mass (X i)) u (𝓝 m))
    (hr : Tendsto (fun i => rk (0 : X i)) u (𝓝 r)) :
    ∃ Z : Space.{max v w}, Nonempty (Limit u X Z) := by
  choose V hV using fun x : Raw u X => rank_lim x.property hm hr
  let W : RankFn (Raw u X) := {
    toFun := V
    monotone' := fun _ _ h => le_of_tendsto_of_tendsto' (hV _) (hV _)
      (fun i => rk_mono (h i))
    modular' := fun x y =>
      tendsto_nhds_unique ((hV _).add (hV _))
        (((hV x).add (hV y)).congr' (Eventually.of_forall fun i =>
          (rk_sup_add_rk_inf (x.val i) (y.val i)).symm))
  }
  exact build hm W.mk W.mk_surjective W.mk_sup W.mk_inf hV

end OAI.NumberTheory.Langlands.BT
