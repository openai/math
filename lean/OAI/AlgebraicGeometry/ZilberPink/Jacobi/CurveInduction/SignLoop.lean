module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction.SheetIndicator
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction.LiftedMarks
import Mathlib.Analysis.Convex.Contractible

/-!
# The sign loop

A tiny circle based at x (through, not centered at, x) in the q-coordinate.
Unit function approximates its standard winding on one sheet and 1 on
all others. Half-plane method adapted from FlagGeneration.CurveDetection.RootMonodromy.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems FlagGeneration.CurveDetection Coefficients Tangent Transport
open Filter _root_.Topology
open scoped unitInterval Matrix.Norms.Elementwise

variable {S : Hall} {b : CurveInduction S}

namespace EtaleChart

variable {h : b.Y.A} (c : b.EtaleChart h)

open Classical Set
open scoped Real

/-- Data required from the loop. -/
structure Spin where
  g : b.Y.A
  unit : IsUnit (c.port.loc.ψ (1 + b.Q h * g))
  p : C(I,b.Slot)
  loop : p 1 = p 0
  good (i) : p i ∈ c.B.open.good
  y : b.Y.Pt
  at_y : b.coord h y = p 0
  runs (m : C(I,b.star.U.H.Mark)) (pr : ∀ i, b.coord h (b.ran (m i)) = p i) :
    m 1 = m 0 ∧ ∀ r : C(I,ℂ),
      (∀ i, r i ^ 2 = (b.ran (m i)) (1 + b.Q h * g)) →
      r 1 = if b.ran (m 0) = y then -r 0 else r 0

private def half (i : I) : ℂ := Complex.exp (π * Complex.I * i)
private lemma half_norm (i) : ‖half i‖ = 1 := by simp [half, Complex.norm_exp]

private def wave (w : ℂ) (i : I) := 1 + w * (half i ^ 2 - 1)

private lemma near {P : Prop} [Decidable P] {w : ℂ}
    (h : ‖w - if P then 1 else 0‖ < 1/2) (i : I) :
    0 < (wave w i / (if P then half i else 1)^2).re := by
  let z := (if P then half i else 1)^2
  have nz : ‖z‖ = 1 := by unfold z; split <;> simp [half_norm]
  have n : ‖wave w i / z - 1‖ < 1 := by
    rw [div_sub_one (norm_ne_zero_iff.mp (by rw [nz]; simp)), norm_div,nz, div_one,
      show wave w i - z = (w - if P then 1 else 0) * (half i ^ 2 - 1)
        by unfold wave z; split <;> ring, norm_mul]
    have le := norm_sub_le (half i ^ 2) 1
    rw [norm_pow,half_norm,norm_one] at le
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left le (norm_nonneg _)) (by linarith)
  have le := Complex.abs_re_le_norm (wave w i / z - 1)
  have := (abs_lt.mp (lt_of_le_of_lt le n)).1
  rw [Complex.sub_re, Complex.one_re] at this
  exact sub_pos.mp (by linarith)

private lemma wave_ne {w : ℂ} (h : splitVals w) (i : I) : wave w i ≠ 0 := by
  intro e
  rcases h with h|h
  · simpa [e] using near (P := False) (w := w) (by simpa using h) i
  · simpa [e] using near (P := True) h i

-- Quote from Coil
private lemma half_closed {g : I → ℂ} (h : Continuous g) (e : g 1 ^ 2 = g 0 ^ 2)
    (pos : ∀ i, 0 < (g i ^ 2).re) : g 1 = g 0 := by
  have ne : 0 ∉ Set.range (fun i => (g i).re) := by
    rintro ⟨i,k⟩
    have := pos i
    dsimp only at k
    rw [sq,Complex.mul_re,k] at this
    nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with k|k
  · exact k
  exfalso
  apply ne
  have q : Continuous (fun i => (g i).re) := by fun_prop
  rcases le_total 0 (g 0).re with w|w
  · exact intermediate_value_univ 1 0 q ⟨by simpa [k] using w,w⟩
  · exact intermediate_value_univ 0 1 q ⟨w,by simpa [k] using w⟩

private lemma wave_root {P : Prop} [Decidable P] (w : C(I,ℂ)) (h : ∀ i, splitVals (w i))
    (h0 : ‖w 0 - if P then 1 else 0‖ < 1/2)
    (r : C(I,ℂ)) (eq : ∀ i, r i ^ 2 = wave (w i) i) :
    r 1 = if P then -r 0 else r 0 := by
  have n (i : I) : ‖w i - if P then 1 else 0‖ < 1/2 := by
    by_contra! bad
    obtain ⟨j,e⟩ := intermediate_value_univ 0 i
      (w.continuous.sub continuous_const).norm ⟨h0.le,bad⟩
    change ‖w j - _‖ = 1 / 2 at e
    have le := norm_le_norm_add_norm_sub (w j) 1
    rw [norm_one] at le
    split at e
    · rcases h j with t|t <;> linarith
    · rw [sub_zero] at e
      rcases h j with t|t <;> linarith
  let g i := r i / (if P then half i else 1)
  have cont : Continuous g := r.continuous.div
    (by unfold half; split <;> fun_prop)
    (fun i => by split <;> simp [half])
  have e := half_closed cont (by
    unfold g
    rw [div_pow,div_pow,eq,eq]; split <;> simp [wave, half])
    (fun i => by unfold g; rw [div_pow,eq]; exact near (n i) i)
  unfold g at e
  by_cases hp : P
  · simpa [hp,half,div_neg] using congrArg Neg.neg e
  · simpa [hp] using e

include c in
lemma obtain_spin (i : Complex.I ∈ S.E) : ∃ c' : b.EtaleChart h, Nonempty c'.Spin := by
  obtain ⟨x,a,y₀,r,xa,y0,apt,w⟩ := c.focus i
  let line : C(ℂ,b.Slot) := ⟨fun z => splice (x ∘ some) (x none + z),
    continuous_pi (by rintro (_|j); exact continuous_const.add continuous_id
                      exact continuous_const)⟩
  have l0 : line 0 = x := funext (by rintro (_|j); exact add_zero _; rfl)
  obtain ⟨ρ,pos,m⟩ := Metric.eventually_nhds_iff.mp
    ((line.continuous.tendsto 0).eventually (l0 ▸ w))
  let D := Metric.ball (0:ℂ) ρ
  have cv : Convex ℝ D := convex_ball ..
  have := cv.contractibleSpace ⟨0, Metric.mem_ball_self pos⟩
  have := cv.locallyPathConnectedSpace
  obtain ⟨n, hn⟩ := exists_nat_gt (2/ρ)
  have np : 0 < (n:ℝ) := lt_trans (by positivity) hn
  have nz : (n:ℂ) ≠ 0 := by exact_mod_cast np.ne'
  let amp (j : I) := (half j ^ 2 - 1) / (n:ℂ)
  have small (j) : amp j ∈ D := by
    unfold amp
    rw [Metric.mem_ball, dist_zero_right, norm_div, Complex.norm_natCast,
      div_lt_iff₀ np,mul_comm]
    refine lt_of_le_of_lt ?_ ((div_lt_iff₀ pos).mp hn)
    exact (norm_sub_le _ _).trans (by rw [norm_pow,half_norm,norm_one]; norm_num)
  let p : C(I,D) := ⟨fun j => ⟨_,small j⟩, Continuous.subtype_mk
    (by unfold amp half; fun_prop) _⟩
  let l : C(D,b.Slot) := ⟨line ∘ Subtype.val, line.continuous.comp continuous_subtype_val⟩
  have near (z : D) := m (y := z.val) z.property
  have p0 : amp 0 = 0 := by simp [amp,half]
  have start : l (p 0) = x := (congrArg line p0).trans l0
  have loop : p 1 = p 0 := Subtype.ext ((show amp 1 = 0 by simp [amp,half]).trans p0.symm)
  let g := r * ((b.Q h - algebraMap S.E b.Y.A a) * n)
  have formula (j) (y : b.Y.Pt) (e : b.coord h y = l (p j)) :
      y (1 + b.Q h * g) = wave (y (b.Q h * r)) j := by
    have v : y (b.Q h) = x none + amp j := congrFun e none
    unfold g wave
    rw [map_add,map_one,map_mul,map_mul,map_mul,map_sub,map_natCast,y.commutes,
      map_mul, v, xa, add_sub_cancel_left]
    rw [show amp j * (n:ℂ) = _ from div_mul_cancel₀ _ nz, ← mul_assoc]
  obtain ⟨c',u,good⟩ := c.trim g
  refine ⟨c', ⟨⟨g,u,l.comp p,congrArg l loop,?_,y₀,y0.trans start.symm,?_⟩⟩⟩
  · intro j
    have ok := near (p j)
    obtain ⟨og,nq⟩ := (c.B.good_open _).mp ok.1
    refine (c'.B.good_open _).mpr ⟨good _ og (fun y e => ?_),nq⟩
    rw [formula j y e]
    exact wave_ne (ok.2 y e) _
  · intro m pr
    refine ⟨c.lock p loop l (fun z => (near z).1) m pr, fun v hv => ?_⟩
    exact wave_root
      ⟨_, (Sol.continuous_apply (b.Q h * r)).comp (b.ran.continuous.comp m.continuous)⟩
      (fun j => (near (p j)).2 _ (pr j))
      (apt _ ((pr 0).trans start)) v (fun j => (hv j).trans (formula j _ (pr j)))

end EtaleChart

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction
