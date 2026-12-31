module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Pel.Core
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Pel.Build.Kernel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular

-- internal

/-!
# Elliptic division estimates (Beam.1)

Quantitative statements. On `Ready` views we show
preservation of cap, gain for the division and, crucially, improvement
for the defect. The latter improvement, rather than all-orders division,
makes it possible for the Picard map to absorb the defect into the
elliptic source.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Pel

set_option autoImplicit false

open scoped Accelerate

open Build -- internal

open scoped ComplexConjugate -- internal

variable [Epoch]

theorem core_star [Cur] (T : Pel) (Q : Mat 4) (u : X 4 → ℂ) :
    T.core Q (star u) = star (T.core Q u) := /-impl-/ by
  simp only [core_eq, slice_real, starRingEnd_apply, star_sum]

theorem op_star [Cur] (T : Pel) (Q : X 4 → Mat 4) (μ : X 4 → ℝ) (u : X 4 → ℂ) :
    T.op Q μ (star u) = star (T.op Q μ u) := /-impl-/ by
  funext x
  change μ x • T.core (Q x) (star (fun y => u (x+y))) =
    star (μ x • T.core (Q x) (fun y => u (x+y)))
  rw [core_star, star_smul, star_trivial (μ x)]

theorem pi_star [Cur] (T : Pel) (Q : X 4 → Mat 4) (μ : X 4 → ℝ)
    {ι : Type*} (u : X 4 → ι → ℂ) :
    T.pi Q μ (star u) = star (T.pi Q μ u) := /-impl-/ by
  funext x i
  exact congrFun (T.op_star Q μ (fun y => u y i)) x

variable [Ladder]

variable {Q : ℋ (X 4 → Mat 4)} {μ : ℋ (X 4 → ℝ)}
variable {x : ℋ (X 4)} {c f : ℝ} {d : View K (X 4)}
variable {ι : Type} [Fintype ι]

/-! ## On views -/

variable {r : ℝ}

namespace Ready
open scoped VDom

omit [Ladder] in
theorem bare (h : Ready r d Q μ) : Ready r d.bare Q μ := /-impl-/ by
  exact ⟨h.lo, h.hi, fun hx hy => ⟨(h.ball hx hy).1, .refl⟩, h.principal, h.mask⟩

omit [Ladder] in
theorem reg (h : Ready r d Q μ) : d.Reg r := /-impl-/ by
  intro x hx
  refine ⟨0, 1, by vdom, by vdom, by vdom, ?_⟩
  intro u hu a ha t ht _
  apply h.ball hx
  simp only [dist_zero_right] at hu
  vdom [hu, ht, ha]

section
open scoped Price

variable {u : ℋ (X 4 → ℂ)}

-- begin internal

private lemma mkSite (h : Ready r d Q μ) (hf : r ≤ f) (hu : d.Band 0 f c u)
    (hx : d.has x) {m : ℝ} (hm : e ≤ m) :
    Site m f c x (d.w x) Q μ u := by
  have near (y : ℋ (X 4)) (hy : K.Bd (-m+12*δ) (y-x)) :=
    h.ball hx (hy.mono (by price [h.hi, hm]))
  refine ⟨hm, by price [h.lo, hf], ?_, ?_⟩
  · intro y hy
    exact ⟨h.principal.bare_sym (by price) _ (near y hy).1,
      h.mask.bare_sym (by price) _ (near y hy).1⟩
  · intro y hy
    obtain ⟨hy', hw⟩ := near y hy
    exact (hu.sym (by price [h.lo, hf]) y hy').mono (by vdom [hw])

private lemma part_band (h : Ready r d Q μ) (b : Pel) {m : ℝ} (hm : e ≤ m)
    (hf : r ≤ f) (hu : d.Band 0 f c u) :
    d.Band 0 f (c + order b m + 40*δ) (part b m Q μ u) := by
  refine View.Band.of_sym fun x hx => ?_
  have s := mkSite h hf hu hx hm
  exact s.here.part_sym b s.cap fun y hy => s.data _ (by vdom [box_zero hy])

-- end internal

/-- Preserve cap, paying at most `0.001*z` in size (from shell and
truncation losses). -/
theorem op_band (h : Ready r d Q μ) (T : Pel) (hf : r ≤ f) (hu : d.Band 0 f c u) :
    d.Band 0 f (c + 0.001 * z) (T.op Q μ u) := /-impl-/ by
  simp only [op_eq]
  refine View.Band.sum _ fun n _ => ?_
  exact (part_band h _ (level_ge _) hf hu).mono le_rfl le_rfl
    (by price [order_le T (level_ge (n+1))])

theorem op_cap (h : Ready r d Q μ) (T : Pel) (hf : r ≤ f) (hu : d.Cap f u) :
    d.Cap f (T.op Q μ u) := /-impl-/ by
  obtain ⟨c, hc⟩ := hu
  exact (h.op_band T hf hc).cap

theorem op_null (h : Ready r d Q μ) (T : Pel) (hu : d.Null u) :
    d.Null (T.op Q μ u) := /-impl-/ by
  refine (View.null_iff_band 0 r).mpr fun c => ?_
  exact (h.op_band (c := c - 0.001*z) T le_rfl hu.band).mono le_rfl le_rfl (by price)

/-- `W` actually improves size substantially by dividing by a
large symbol. -/
theorem op_gain (h : Ready r d Q μ) (hf : r ≤ f) (hu : d.Band 0 f c u) :
    d.Band 0 f (c - 1.5 * e) (W.op Q μ u) := /-impl-/ by
  simp only [op_eq]
  refine View.Band.sum _ fun n _ => ?_
  exact (part_band h W (level_ge _) hf hu).mono le_rfl le_rfl
    (by simp only [order]; price [level_ge (n+1)])

-- begin internal

private lemma pieces (h : Ready r d Q μ) (hf : r ≤ f) (hu : d.Band 0 f c u)
    (hx : d.has x) (k : ℕ) :
    Ev (∀ n ∈ grid, CAt k (part W (level (n+1)) Q μ u) x) := by
  unfold Ev
  rw [Filter.eventually_all_finset]
  exact fun n _ => (part_band h W (level_ge (n+1)) hf hu).uc x hx k le_top

private lemma defect_eq (h : Ready r d Q μ) (hf : r ≤ f) (hu : d.Band 0 f c u)
    (hx : d.has x) :
    Ev ((top Q (W.op Q μ u) - S.op Q μ u) x =
      ∑ n ∈ grid, (top Q (part W (level (n+1)) Q μ u) x -
        part S (level (n+1)) Q μ u x)) := by
  evt [pieces h hf hu hx 2] with hp
  rw [op_eq, op_eq, Pi.sub_apply, Finset.sum_sub_distrib]
  congr 1
  have hpd (i j) :
      pd i (pd j (fun x => ∑ n ∈ grid, part W (level (n+1)) Q μ u x)) x =
        ∑ n ∈ grid, pd i (pd j (part W (level (n+1)) Q μ u)) x :=
    pds_sum [i, j] hp
  simp only [top, hpd, Finset.smul_sum]
  rw [Finset.sum_comm (s := grid)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

-- end internal

/-- Gain even after one derivative — not obvious from cap
preservation since `f` may be very high. Here and in `op_defect`:
once we have cap, reduce by interpolation to value estimates,
then sum estimates specific to each shell. -/
theorem op_pd (h : Ready r d Q μ) (hf : r ≤ f) (hu : d.Band 0 f c u) (i : Fin 4) :
    d.Band 0 f (c - 0.5 * e) (pd i (W.op Q μ u)) := /-impl-/ by
  refine (h.reg.mono hf).renew_bd ((h.op_cap W hf hu.cap).pd i) fun x hx => ?_
  have he : Ev (pd i (W.op Q μ u) x =
      ∑ n ∈ grid, pd i (part W (level (n+1)) Q μ u) x) := by
    evt [pieces h hf hu hx 1] with hp
    rw [op_eq]
    exact pds_sum [i] hp
  refine Gauge.Dom.congr ?_ (he.mono Eq.symm)
  exact Gauge.Dom.sum grid fun n _ => (mkSite h hf hu hx (level_ge (n+1))).pd_gain i

/-- Principal equation holds up to a defect improved by `0.5*e`. -/
theorem op_defect (h : Ready r d Q μ) (hf : r ≤ f) (hu : d.Band 0 f c u) :
    d.Band 0 f (c - 0.5 * e) (top Q (W.op Q μ u) - S.op Q μ u) := /-impl-/ by
  have hq : d.bare.Cap f Q := h.principal.cap.mono (by price [h.lo, hf])
  have hv := h.op_cap W hf hu.cap
  have ht : d.Cap f (top Q (W.op Q μ u)) :=
    View.Cap.sum _ fun i _ => View.Cap.sum _ fun j _ =>
      ((hv.pd j).pd i).smul_left ((hq.eval i).eval j)
  refine (h.reg.mono hf).renew_bd (ht.sub (h.op_cap S hf hu.cap)) fun x hx => ?_
  refine Gauge.Dom.congr ?_ ((defect_eq h hf hu hx).mono Eq.symm)
  exact Gauge.Dom.sum grid fun n _ => (mkSite h hf hu hx (level_ge (n+1))).defect

end

section

variable {u : ℋ (X 4 → ι → ℂ)}

theorem pi_band (h : Ready r d Q μ) (T : Pel) (hf : r ≤ f) (hu : d.Band 0 f c u) :
    d.Band 0 f (c + 0.001 * z) (T.pi Q μ u) := /-impl-/ by
  exact View.Band.pi fun i => h.op_band T hf (hu.eval i)

theorem pi_cap (h : Ready r d Q μ) (T : Pel) (hf : r ≤ f) (hu : d.Cap f u) :
    d.Cap f (T.pi Q μ u) := /-impl-/ by
  exact View.Cap.pi fun i => h.op_cap T hf (hu.eval i)

theorem pi_null (h : Ready r d Q μ) (T : Pel) (hu : d.Null u) :
    d.Null (T.pi Q μ u) := /-impl-/ by
  exact View.Null.pi fun i => h.op_null T (hu.eval i)

theorem pi_gain (h : Ready r d Q μ) (hf : r ≤ f) (hu : d.Band 0 f c u) :
    d.Band 0 f (c - 1.5 * e) (W.pi Q μ u) := /-impl-/ by
  exact View.Band.pi fun i => h.op_gain hf (hu.eval i)

-- begin internal

omit [Epoch] [Ladder] in
private lemma top_eval {g : X 4 → ι → ℂ} {x : X 4} (q : X 4 → Mat 4)
    (h : CAt (2:ℕ) g x) (k : ι) :
    top q g x k = top q (fun y => g y k) x := by
  have he (i j : Fin 4) :
      pd i (pd j (fun y => g y k)) x = pd i (pd j g) x k :=
    pds_apply [i, j] h k
  simp only [top, Finset.sum_apply, Pi.smul_apply, he]

-- end internal

theorem pi_pd (h : Ready r d Q μ) (hf : r ≤ f) (hu : d.Band 0 f c u) (i : Fin 4) :
    d.Band 0 f (c - 0.5 * e) (pd i (W.pi Q μ u)) := /-impl-/ by
  refine View.Band.pi fun j => (h.op_pd hf (hu.eval j) i).germ fun x hx => ?_
  evt [(h.pi_cap W hf hu.cap).uc x hx 1 le_top] with hv
  exact hv.ev_nat.mono fun _ h => pds_apply [i] h j

theorem pi_defect (h : Ready r d Q μ) (hf : r ≤ f) (hu : d.Band 0 f c u) :
    d.Band 0 f (c - 0.5 * e) (top Q (W.pi Q μ u) - S.pi Q μ u) := /-impl-/ by
  refine View.Band.pi fun j => (h.op_defect hf (hu.eval j)).germ fun x hx => ?_
  evt [(h.pi_cap W hf hu.cap).uc x hx 2 le_top] with hv
  filter_upwards [hv.ev_nat] with y hy
  rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, top_eval Q hy]
  rfl

end

end Ready

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Pel
