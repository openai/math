module

public import OAI.MathematicalPhysics.VacuumCollapse.BeamRFLayer
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearDiagonal

/-!
# Classical uniqueness via sharp Gårding

Zero data implies zero solution (sufficiently regular), for a
linear pseudodifferential evolution allowing transfers one order
down, given a smooth symmetrizer at principal order.

We use the symmetrizer to measure energy, adding a lower-order norm
to ensure coercivity. With fixed smooth coefficients it suffices
to get *some* finite constant for energy growth.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF

set_option autoImplicit false

noncomputable section
open SmoothBranching
open scoped Extensions.Matrix

open SmoothBranching.Micro SmoothBranching.Ultra SmoothBranching.Stat SmoothBranching.Stat.Rf Set
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {I J : Type} {Y : Mfd 3} [Pack Y] {r : Rad}

private def energy (Q : FOp 3 I J) (x : FSeq 3 I) : ℝ :=
  (wpair (vsob (-1)) x x).re + (pair (Q x) (Q x)).re

private def rate (Q Q' : FOp 3 I J) (x x' : FSeq 3 I) : ℝ :=
  2 * (wpair (vsob (-1)) x x').re +
  2 * (pair (Q x) (Q' x + Q x')).re

private lemma energy_control {Q : FOp 3 I J} {x : FSeq 3 I}
    (hx : Fits (vsob (-1)) x) (hq : Fits 1 (Q x)) :
    0 ≤ energy Q x ∧ Ball (vsob (-1)) x √(energy Q x) ∧ Ball 1 (Q x) √(energy Q x) := by
  rw [energy, hx.wpair_self, hq.pair_self, Complex.ofReal_re, Complex.ofReal_re]
  exact ⟨by positivity,
    hx.self.mono (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))),
    hq.self.mono (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))⟩

private lemma upper_three (a b : ℂ) (d : ℝ) :
    max 0 (2 * a.re + 2 * (b.re + d)) ≤ 2 * (‖a‖ + ‖b‖ + max 0 d) := by
  refine max_le (by positivity) ?_
  rw [← mul_add, ← add_assoc]
  gcongr
  · exact Complex.re_le_norm _
  · exact Complex.re_le_norm _
  · exact le_max_right _ _

private lemma bd0 {T : Hy (FOp 3 I J)} (h : OrdOp sharp 0 T) : OBd sharp 1 1 T 1 := by
  simpa using h.bd 0

private lemma rate_bound
    {Q Q' : Hy (FOp 3 I J)} {V : Hy (FOp 3 J I)} {A : Hy (FOp 3 I I)} {x : Hy (FSeq 3 I)}
    (hq : OrdOp sharp 0 Q) (hq' : OrdOp sharp 0 Q') (hv : OrdOp sharp 0 V)
    (he : OrdOp sharp (-1) (LinearMap.id - (V ∘ₗ Q)))
    (ha : OrdOp sharp 1 A)
    (hg : FormUpper sharp (vsob (1/2)) 1 (adj Q ∘ₗ (Q ∘ₗ A)))
    (hx : ∀ s, Ev (Fits (vsob s) x)) :
    max 0 (rate Q Q' x (A x)) ≲[sharp] energy Q x := by
  have hqm := (bd0 hq).maps
  have hx0 : Ev (Fits 1 x) := by simpa using hx 0
  have hax : Ev (Fits 1 (A x)) := by
    simp only [← vsob_zero]
    exact ((ha.bd 0).maps.and (hx _)).mono fun ⟨m, b⟩ => m.ap b
  have ec := (((hx (-1)).and hqm).and hx0).mono fun ⟨⟨n, m⟩, z⟩ =>
    energy_control n (m.ap z)
  let c : Hy ℝ := √(energy Q x)
  have lo : OBall sharp (vsob (-1)) x c := .of_ball (ec.mono fun e => e.2.1)
  have sm : OBall sharp 1 (Q x) c := .of_ball (ec.mono fun e => e.2.2)
  -- Coercivity by inversion to leading order
  have xc : OBall sharp 1 x c := by
    have ie := he.bd 0
    simp only [zero_add, vsob_zero] at ie
    exact ((ie.ap₁ lo).add ((bd0 hv).ap₁ sm)).congr (.of_forall (sub_add_cancel ..))
  -- Two lower-order contributions + principal form estimate
  have ai := ha.bd (-1)
  simp only [neg_add_cancel, vsob_zero] at ai
  have low := lo.wpair (ai.ap₁ xc)
  have der := sm.pair_one ((bd0 hq').ap₁ xc)
  have high := hg.ap (hx _) xc
  simp only [sq, LinearMap.comp_apply] at high
  refine .trans ?_ (.trans ((Budget.Bound.const 2).mul ((low.add der).add high)) ?_)
  · refine .of_le (.of_forall (le_max_left ..)) ?_
    filter_upwards [hqm, hx0, hax] with _ m fx fa
    rw [m.pair_adj fx (by simpa using m.ap fa), rate, pair_add_right, Complex.add_re]
    exact upper_three ..
  · exact .of_abs_le (ec.mono fun e => by rw [one_mul, Real.mul_self_sqrt e.1])

variable {T : ℝ}

private lemma energy_zero
    {Q Q' : ℝ → FOp 3 I J} {u v : ℝ → FSeq 3 I}
    (hq : MapsOn (Icc 0 T) 1 1 Q) (hq' : MapsOn (Icc 0 T) 1 1 Q')
    (dq : EntryDerivOn (Icc 0 T) Q Q')
    (hu : ∀ s, FitsOn (Icc 0 T) (vsob s) u)
    (hv : ∀ s, FitsOn (Icc 0 T) (vsob s) v)
    (du : PathDerivOn (Icc 0 T) u v) (hz : u 0 = 0)
    (hr : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 T) →
      max 0 (rate (Q t) (Q' t) (u t) (v t)) ≲[sharp] energy (Q t) (u t)) :
    ∀ t ∈ Icc 0 T, u t = 0 := by
  let E t := energy (Q t) (u t)
  let R t := rate (Q t) (Q' t) (u t) (v t)
  have cv : Convex ℝ _ := convex_Icc (0 : ℝ) T
  have hu0 : FitsOn (Icc 0 T) 1 u := by simpa using hu 0
  have hv0 : FitsOn (Icc 0 T) 1 v := by simpa using hv 0
  have eq := hq.ap hu0
  have d t (ht : t ∈ Icc 0 T) : HasDerivWithinAt E (R t) (Icc 0 T) t := by
    have h := (dq.apply cv hq hq' du hu0 hv0).energy cv
      ((hq'.ap hu0).add (hq.ap hv0)) ht (eq.fits ht)
    simp only [wpair_one] at h
    exact (du.energy cv (hv _) ht ((hu _).fits ht)).add h
  have ec t (ht : t ∈ Icc 0 T) := energy_control (Q := Q t) ((hu _).fits ht) (eq.fits ht)
  obtain ⟨C, cp, hc⟩ : ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, R t ≤ C * E t := by
    obtain ⟨C, _, p, b⟩ := sharp.uniform (· ∈ Icc 0 T) (fun t => max 0 (R t)) E hr
    refine ev_const.mp ((p.and b).mono fun ⟨p, h⟩ => ⟨C, p.le, fun t ht => ?_⟩)
    exact (le_max_right 0 _).trans ((le_abs_self _).trans ((h t ht).trans_eq
      (congrArg (C * ·) (abs_of_nonneg (ec t ht).1))))
  intro t ht
  have base : E 0 = 0 := by simp [E, energy, hz, wpair]
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have e : E t ≤ 0 := by
    simpa [base] using linear_gronwall (d := fun _ => 0) ht.1 cp
      (fun s hs => (d s (sub hs)).mono sub)
      continuousOn_const (by intros; exact le_rfl)
      (fun s hs => by simpa using hc s (sub hs))
  exact ((ec t ht).2.1.mono (le_of_eq (Real.sqrt_eq_zero_of_nonpos e))).eq_zero

private lemma mapsOn {w : Wt I} {z : Wt J} {S : Set ℝ} {P : ℝ → Op I J}
    (h : ∀ t : Hy ℝ, Ev (t ∈ S) → OBd sharp w z (P t) 1) :
    MapsOn S w z P :=
  let ⟨_, _, _, hp⟩ := (opGauge_evValid w z).uniform_const (· ∈ S) P 1 h
  ev_const.mp (hp.mono fun hp => ⟨_, hp⟩)

variable [Fintype I] [Fintype J] [FIO.API] [QTAPI]

variable {A : ℝ → FOp 3 I I} {a : ℝ → MSym 3 I I}

/-- Linear uniqueness given a factorized principal symmetrizer. -/
public theorem zero_solution_symmetrized [DecidableEq I]
    (ha : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 T) → FTop Y r sharp 1 (A t) (homCut (a t)))
    {q : ℝ → MSym 3 I J} {v : ℝ → MSym 3 J I}
    (hq : HomGood 0 q) (hv : HomGood 0 v)
    (hi : ∀ t ∈ Icc 0 T, ∀ z : PS 3, z.2 ≠ 0 → v t z * q t z = 1)
    (hn : ∀ t ∈ Icc 0 T, ∀ z : PS 3, z.2 ≠ 0 → ∀ x : Arr I,
      (star x ⬝ᵥ (((q t z)ᴴ * q t z * a t z) *ᵥ x)).re ≤ 0)
    {u : ℝ → FSeq 3 I} (hu : ∀ s, FitsOn (Icc 0 T) (vsob s) u)
    (du : PathDerivOn (Icc 0 T) u (fun t => A t (u t))) (hz : u 0 = 0) :
    ∀ t ∈ Icc 0 T, u t = 0 := by
  let Q t := qt 0 (homCut (q t))
  let V t := qt 0 (homCut (v t))
  let Q' t := qt 0 (homCut (dtime q t))
  have fq (t : Hy ℝ) : FTop Y r sharp 0 (Q t) (homCut (q t)) := .of_qt (hq.cut_sym t)
  have fq' (t : Hy ℝ) : FTop Y r sharp 0 (Q' t) (homCut (dtime q t)) :=
    .of_qt (hq.dtime.cut_sym t)
  apply energy_zero (Q := Q) (Q' := Q') (mapsOn fun t _ => bd0 (fq t).fio.ord)
    (mapsOn fun t _ => bd0 (fq' t).fio.ord)
    ((ev_const.mp (hq.qt_deriv 0)).mono (subset_univ _)) hu
    (fun s => (mapsOn fun t ht => (ha t ht).fio.ord.bd s).ap (hu _))
    du hz
  intro t ht
  have fv : FTop Y r sharp 0 (V t) (homCut (v t)) := .of_qt (hv.cut_sym t)
  apply rate_bound (fq t).fio.ord (fq' t).fio.ord fv.fio.ord _ (ha t ht).fio.ord _
    (fun s => ht.mono (hu s).fits)
  · have id : FTop Y r sharp 0 (LinearMap.id : Hy (FOp 3 I I)) 1 := .id
    have j : FTop Y r sharp 0 (V t ∘ₗ Q t) 1 := by
      apply ((fv.comp (fq t)).cong_order (zero_add 0)).congr_high id.sym
      intro z hz
      filter_upwards [ht, homCut_high (v t) hz, homCut_high (q t) hz, ne_zero_of_high hz]
        with _ gt v' q' gz
      rw [v', q']
      exact hi t gt z gz
    simpa only [zero_sub] using (id.cancel j).ord
  · have g := ((fq t).adj_atlas.comp ((fq t).comp (ha t ht))).cong_order
      (show 0 + (0 + 1) = (1:ℝ) by simp)
    rw [← vsob_zero, show (0:ℝ) = 0/2 by simp]
    apply g.garding (by norm_num)
    intro z hz x
    apply Budget.Bound.of_abs_le
    filter_upwards [ht, homCut_high (a t) hz, homCut_high (q t) hz, ne_zero_of_high hz]
      with _ gt a' q' gz
    rw [a', q', ← Matrix.mul_assoc, max_eq_left (hn t gt z gz x), abs_zero]
    exact abs_nonneg _

/-- Linear uniqueness given principal dissipativity. Use for instance
with `ha := fun t _ => h.front t` for `h : Layer Y 1 A a`. -/
public theorem zero_solution
    (ha : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 T) → FTop Y r sharp 1 (A t) (homCut (a t)))
    (hn : ∀ t ∈ Icc 0 T, ∀ z : PS 3, z.2 ≠ 0 → ∀ x : Arr I,
      (star x ⬝ᵥ (a t z *ᵥ x)).re ≤ 0)
    {u : ℝ → FSeq 3 I} (hu : ∀ s, FitsOn (Icc 0 T) (vsob s) u)
    (du : PathDerivOn (Icc 0 T) u (fun t => A t (u t))) (hz : u 0 = 0) :
    ∀ t ∈ Icc 0 T, u t = 0 := by
  classical
  have h : HomGood 0 (fun _ : ℝ => fun _ => (1 : Matrix I I ℂ)) := .const (.const _)
  exact zero_solution_symmetrized ha h h (fun _ _ _ _ => Matrix.one_mul _)
    (by simpa using hn) hu du hz

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF
