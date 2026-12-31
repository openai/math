module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Estimates
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Energy
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Codec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.SixthTilesTheorem
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Cone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Quiet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Coeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds

/-!
# Rules I and II: interior propagation and infinite-past gain

Main results: `improve_complex` and `sharp_complex`, and the real-field
transfers (`Improve.real`, `Sharp.real`). See `Estimates` for their meaning,
`API` for the public version.

* Barriers: the finite propagation geometry at a single short step.
  `Stage.zero` applies the outflow theorem on the intersection of two
  moving half-domains. We also check robustness of the barrier hypotheses
  under changing operator.
* Products: using the long-time retained estimates (see `Codec` and the
  tile theorem in `Sixth.Tiles.Theorem`).
* Recurrence: filling-and-repairing at each seam gives full data agreeing
  on the interior. `Run.Valid.improved` and `split`: on a logarithmic
  window, the final data can be bounded in terms of initial data, sources
  and **low** norm of fill data (also assuming high norms are moderate).
  For Rule II we are in the decay regime, with stronger source and operator
  hypotheses. Initial data are then the only terms that have to contribute
  to the high-frequency tail, up to negligible errors.
* Application to the two rules; and real/complex reductions.

Also includes the one-sided barrier results and product lemmas needed for
Rule III (see `Packet`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra

set_option autoImplicit false
open scoped Accelerate FastAdditive FastFinite

@[expose] public section
noncomputable section

open scoped Price

open Set Slab Slab.SM
variable {ι : Type} [Fintype ι] {k : Scale} {n : ℕ} {a b : ℝ}

/-! ## Barriers -/

section Barriers
open scoped Dominance
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section

/-- Parameters for ordinary pointwise applications; times constrained to a set. -/
structure Stage (G : Medium ι) (I : Set ℝ) : Prop where
  wave : IsWave G
  bound : ∃ C, ∀ y, y 0 ∈ I → ‖(G y).p‖ ≤ C

/-- Interior when marker < line. -/
structure Wall where
  w : St ℝ
  start : ℝ
  rate : ℝ

def Wall.line (A : Wall) (a t : ℝ) := A.start + A.rate * (t-a)

/-- Strict rise at the wall, on the interior side of the other wall. -/
def Wall.Safe (A : Wall) (G : Medium ι) (a b : ℝ) (B : Wall := A) : Prop :=
  ∀ y, y 0 ∈ Icc a b → A.w y = A.line a (y 0) → B.w y ≤ B.line a (y 0) →
    A.rate < rise G A.w y

variable {G : Medium ι} {I : Set ℝ} {A B : Wall} {u : St (ι → E)}

section
open Filter
open scoped Topology
private lemma rise_deriv (hw : IsWave G) (w : St ℝ) (x v : X 4)
    (hv : Timelike (G x).p.metric dtCov v) :
    rise G w x * v 0 ≤ fderiv ℝ w x v := by
  rw [rise, add_mul, fderiv_eq_sum, Fin.sum_univ_succ]
  rw [mul_comm]
  refine add_le_add le_rfl ?_
  change _ ≤ v.tail ⬝ᵥ (fun i => pd i.succ w x)
  rw [dotProduct_comm]
  exact ((hw x).root_le ⟨hv.1.le, hv.2.le⟩ _).1

private def fWall (A : Wall) (a : ℝ) (y : X 4) : ℝ :=
  A.w y - A.line a (y 0)

private lemma diff_wall (A : Wall) (a : ℝ) : Differentiable ℝ (fWall A a) :=
  fun y => (A.w.diffAt y).sub (by unfold Wall.line; fun_prop)

private lemma wall_pos (hw : IsWave G) {y v : X 4}
    (hr : A.rate < rise G A.w y)
    (hv : Timelike (G y).p.metric dtCov v) :
    0 < fderiv ℝ (fWall A a) y v := by
  let p : X 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have h := ((((p.hasFDerivAt (x := y)).sub_const a).const_mul A.rate).const_add A.start)
  have e := ((A.w.diffAt y).hasFDerivAt.sub h).fderiv
  change fderiv ℝ (fWall A a) y = _ at e
  rw [e]
  change 0 < fderiv ℝ A.w y v - A.rate * v 0
  have : 0 < v 0 := by simpa [dtCov] using hv.2
  price only [this, hr, rise_deriv hw A.w y v hv]

private def belt (A B : Wall) (a : ℝ) : Set (X 4) :=
  {y | fWall A a y < 0 ∧ fWall B a y < 0}

private lemma belt_open : IsOpen (belt A B a) :=
  (isOpen_lt (diff_wall A a).continuous continuous_const).inter
    (isOpen_lt (diff_wall B a).continuous continuous_const)

private lemma belt_slice (t : ℝ) :
    Torus.cell ((X.cons t) ⁻¹' belt A B a) = (X.cons t) ⁻¹' belt A B a := by
  have c : Continuous (@X.cons 3 t) :=
    X.continuous_cons.comp (continuous_const.prodMk continuous_id')
  rw [Torus.cell, (belt_open.preimage c).interior_eq]
  ext x
  have mv (k) :
      X.cons t (x + Torus.step k) ∈ belt A B a ↔ X.cons t x ∈ belt A B a := by
    have e : X.cons t (x + Torus.step k) = X.cons t x + stepT k := by
      simpa [stepT] using X.cons_add t 0 x (Torus.step k)
    have e' : (X.cons t x + stepT k) 0 = (X.cons t x) 0 := by simp [stepT]
    simp only [e, belt, mem_ofPred, fWall, SM.per, e']
  exact ⟨fun ⟨k, h⟩ => (mv k).mp h, fun h => ⟨0, (mv _).mpr h⟩⟩

private lemma tube_belt :
    Wave.tube (fun t => X.cons t ⁻¹' belt A B a) = belt A B a := by
  ext x; simp [Wave.tube, belt_slice]

private lemma out_belt (hw : IsWave G)
    (hA : A.Safe G a b B) (hB : B.Safe G a b A) :
    Wave.Outflow (fun y => (G y).p) (Icc a b)
      (fun t => X.cons t ⁻¹' belt A B a) := by
  apply Wave.Outflow.of_barrier <;> rw [tube_belt]
  · exact fun x _ hx => mem_nhdsWithin_of_mem_nhds (belt_open.mem_nhds hx)
  intro y hy hc hn
  have h : fWall A a y ≤ 0 ∧ fWall B a y ≤ 0 := by
    refine closure_minimal ?_ ((isClosed_le (diff_wall A a).continuous continuous_const).inter
      (isClosed_le (diff_wall B a).continuous continuous_const)) hc
    exact fun z hz => ⟨hz.2.1.le, hz.2.2.le⟩
  rcases h.1.eq_or_lt with e | ha
  · refine ⟨_, diff_wall A a y, ?_, fun _ => wall_pos hw (hA y hy
      (sub_eq_zero.mp e) (sub_nonpos.mp h.2))⟩
    rw [e]; exact eventually_mem_nhdsWithin.mono (fun _ hz => hz.2.1.le)
  have e : fWall B a y = 0 := h.2.eq_or_lt.resolve_right fun hb => hn ⟨ha, hb⟩
  refine ⟨_, diff_wall B a y, ?_, fun _ => wall_pos hw (hB y hy
    (sub_eq_zero.mp e) (sub_nonpos.mp h.1))⟩
  rw [e]; exact eventually_mem_nhdsWithin.mono (fun _ hz => hz.2.2.le)

theorem Stage.zero (h : Stage G I) (hab : a ≤ b) (hs : Icc a b ⊆ I)
    (hA : A.Safe G a b B) (hB : B.Safe G a b A)
    (he : ∀ y, y 0 ∈ Icc a b →
      A.w y < A.line a (y 0) → B.w y < B.line a (y 0) → op G u y = 0)
    (hz : ∀ x, A.w (X.cons a x) < A.start → B.w (X.cons a x) < B.start →
      atPt x (data a u) = 0) :
    ∀ x, A.w (X.cons b x) < A.line a b → B.w (X.cons b x) < B.line a b →
      atPt x (data b u) = 0 := by
  let p := fun y => (G y).p
  have hr (s) : Wave.Energy.Regular p s := by
    refine ⟨fun y _ => ?_, fun y _ => h.wave y⟩
    exact (G.compL (ContinuousLinearMap.fst ..)).cat
  intro x ha hb
  obtain ⟨C, hC⟩ := h.bound
  have H : Wave.jet u (pd 0 u) (X.cons b x) = 0 := by
    refine Wave.Energy.zero_outflow hab (out_belt h.wave hA hB) (hr _)
      ⟨C, fun y hy => hC y (hs hy)⟩ ?_ ?_ ?_
    · refine Wave.Energy.Quiet.of_linear (A := G) (hr _)
        G.smooth.continuous.snd.continuousOn (fun _ _ => u.cat) ?_
      rw [tube_belt]
      intro y hy
      refine sub_eq_zero.mp ?_
      rw [← op, ← applyOp_apply]
      refine closure_minimal ?_ (isClosed_eq (applyOp G u).smooth.continuous continuous_const) hy
      intro z hz
      exact (applyOp_apply ..).trans (he z hz.1 (sub_neg.mp hz.2.1) (sub_neg.mp hz.2.2))
    · rw [belt_slice]
      intro z hz'
      exact Prod.ext_iff.mp (hz z (by simpa [fWall, Wall.line] using hz'.1)
        (by simpa [fWall, Wall.line] using hz'.2))
    · rw [tube_belt]
      apply subset_closure
      simp [Wave.slab, belt, fWall, hab, ha, hb]
  exact Prod.ext (congrFun H none) (congrFun H (some 0))

theorem Stage.zero_one (h : Stage G I) (hab : a ≤ b) (hs : Icc a b ⊆ I)
    (hA : A.Safe G a b)
    (he : ∀ y, y 0 ∈ Icc a b → A.w y < A.line a (y 0) → op G u y = 0)
    (hz : ∀ x, A.w (X.cons a x) < A.start → atPt x (data a u) = 0) :
    ∀ x, A.w (X.cons b x) < A.line a b → atPt x (data b u) = 0 :=
  fun x hx => h.zero hab hs hA hA (fun _ h ha _ => he _ h ha)
    (fun _ h _ => hz _ h) x hx hx

end

/-! ### Barrier uses

One step means at least 1/K. In such a step we can increase the
threshold enough to cover K^(-2). Rapid motion costs a fraction
of the larger buffered margin.
-/

structure Wide (K : ℝ) : Prop where
  big : 1 < K
  buf : 0 < margin K
  small : margin K < 1
  two : K ^ (-2 : ℝ) < margin K / 4
  three : K ^ (-3 : ℝ) ≤ K ^ (-2 : ℝ)
  gain : 2 * K ^ (-2 : ℝ) < margin K / 4 * (1/K)
  drift : K ^ (0.1 : ℝ) * (10/K) < margin K / 8
  travel : margin K / 4 * (10/K) < margin K / 2

variable {K : ℝ} {w : St ℝ}

/-- Quick marker barrier (by retreating). -/
def Slow (K : ℝ) (G : Medium ι) (I : Set ℝ) (w : St ℝ) : Prop :=
  ∀ y, y 0 ∈ I → -(K ^ (0.1 : ℝ)) < rise G w y

/-- Genuine barrier. -/
def Exit (K : ℝ) (G : Medium ι) (I : Set ℝ) (w : St ℝ) : Prop :=
  ∀ y, y 0 ∈ I → |w y| ≤ margin K → margin K / 2 ≤ rise G w y

structure Step (K : ℝ) (I : Set ℝ) (a b : ℝ) : Prop where
  dur : b-a ∈ Icc 0 (10/K)
  sub : Icc a b ⊆ I

theorem Step.le (h : Step K I a b) : a ≤ b := sub_nonneg.mp h.dur.1

theorem Stage.retreat (h : Stage G I) (wide : Wide K) (s : Step K I a b)
    (hw : Slow K G I w) {m : ℝ}
    (he : ∀ y, y 0 ∈ Icc a b → w y < m → op G u y = 0)
    (hz : ∀ x, w (X.cons a x) < m → atPt x (data a u) = 0)
    (x) (hx : w (X.cons b x) ≤ m - margin K/8) :
    atPt x (data b u) = 0 := by
  refine h.zero_one (A := ⟨w, m, -(K^(0.1 : ℝ))⟩) s.le s.sub
    (fun y hy _ _ => hw y (s.sub hy)) ?_ hz x ?_
  · intro y hy h
    simp only [Wall.line] at h
    exact he y hy (by price only [wide.big, hy.1, h])
  simp only [Wall.line]
  price only [wide.big, hx, s.dur.2, wide.drift]

theorem Stage.stay (h : Stage G I) (wide : Wide K) (s : Step K I a b)
    (hw : Exit K G I w) {m : ℝ} (hm : |m| ≤ margin K)
    (he : ∀ y, y 0 ∈ Icc a b → w y < m → op G u y = 0)
    (hz : ∀ x, w (X.cons a x) < m → atPt x (data a u) = 0)
    (x) (hx : w (X.cons b x) < m) : atPt x (data b u) = 0 := by
  refine h.zero_one (A := ⟨w, m, 0⟩) s.le s.sub ?_ ?_ hz x ?_ <;>
    simp only [Wall.Safe, Wall.line, zero_mul, add_zero]
  · intro y hy e _
    exact (half_pos wide.buf).trans_le (hw y (s.sub hy) (e ▸ hm))
  · exact he
  · exact hx

theorem Stage.gain (h : Stage G I) (wide : Wide K) (s : Step K I a b)
    (hw : Exit K G I w) (ht : 1/K ≤ b-a)
    (he : ∀ y, y 0 ∈ Icc a b → op G u y = 0)
    (hz : ∀ x, w (X.cons a x) < 0 → atPt x (data a u) = 0)
    (x) (hx : w (X.cons b x) ≤ K ^ (-2 : ℝ) * 2) : atPt x (data b u) = 0 := by
  refine h.zero_one (A := ⟨w, 0, margin K/4⟩) s.le s.sub ?_
    (fun y hy _ => he y hy) hz x ?_
  · intro y hy e _
    simp only [Wall.line] at e
    have r := hw y (s.sub hy)
      (by price only [hy.1, hy.2, wide.buf, e, wide.travel, s.dur.2])
    change margin K / 4 < rise G w y
    price only [r, wide.buf]
  simp only [Wall.line]
  price only [hx, wide.gain, wide.buf, ht]

/-- Geometry for interior recurrence. -/
structure Arena (K : ℝ) (S : Setup ι) (G : Medium ι) (I : Set ℝ) : Prop where
  wide : Wide K
  stage : Stage G I
  outlet : ∀ y, y 0 ∈ I → |S.outlet y| ≤ margin K → -margin K ≤ S.inlet y →
    margin K / 2 ≤ rise G S.outlet y
  pos : Slow K G I S.inlet
  neg : Slow K G I (-S.inlet)

variable {S : Setup ι}

/-- Gain agreement by even a fraction of a step, using two barriers.
At low inlet supply the agreement directly (typically zeros). -/
theorem Arena.propagate (h : Arena K S G I) (s : Step K I a b)
    {d : ℝ} (hd : d ∈ Icc 0 (K ^ (-2 : ℝ)))
    (he : ∀ y, y 0 ∈ Icc a b → S.outlet y < d → op G u y = 0)
    (hz : ∀ x, S.outlet (X.cons a x) < d - margin K / 4 * (b-a) →
      atPt x (data a u) = 0)
    (low : ∀ x, S.outlet (X.cons b x) < d → S.inlet (X.cons b x) ≤ -margin K / 4 →
      atPt x (data b u) = 0) :
    ∀ x, S.outlet (X.cons b x) < d → atPt x (data b u) = 0 := by
  intro x hx
  rcases le_or_gt (S.inlet (X.cons b x)) (-margin K/4) with hi | hi
  · exact low x hx hi
  refine h.stage.zero (A := ⟨S.outlet, _, margin K/4⟩)
    (B := ⟨-S.inlet, margin K, -(K^(0.1 : ℝ))⟩)
    s.le s.sub ?_ (fun y hy _ _ => h.neg y (s.sub hy)) ?_
    (fun x ho _ => hz x ho) x ?_ ?_
  · intro y hy eo ei
    simp only [Wall.line, SM.neg_apply] at eo ei
    have r := h.outlet y (s.sub hy)
      (by price only [eo, hy.1, hy.2, h.wide.travel, s.dur.2, hd.1, hd.2, h.wide.two])
      (by price only [ei, hy.1, h.wide.big])
    change margin K/4 < rise G S.outlet y
    price only [r, h.wide.buf]
  · intro y hy ho _
    simp only [Wall.line] at ho
    exact he y hy (by price only [ho, hy.2, h.wide.buf])
  · simpa [Wall.line]
  · simp only [Wall.line, SM.neg_apply]
    price only [hi, h.wide.drift, h.wide.big, s.dur.2, h.wide.buf]
end

/-! ### Checking barrier hypotheses -/

theorem wide (k : Scale) : Ev (Wide k.val) := by
  have h : Ev (_ → _ → _ → _ → _ → _ → _ → _ → Wide k.val) := Ev.all Wide.mk
  repeat rw [Ev.imp_iff] at h
  apply h <;> try unfold margin
  all_goals dominance only

open Wave (WP root)

theorem diff_root {p q : ℋ WP} {ξ : ℋ (X 3)}
    {c : ℝ} (ha : 0 ≤ a) (hp : k.Bd a p) (hq : k.Bd a q)
    (hc : c ≤ a) (h : k.Bd c (p-q)) (hξ : k.Bd b ξ) (e : Bool) :
    k.Bd ((a+c)/2 + b) (root p e ξ - root q e ξ) := by
  have h1 : k.Bd (a+c+2*b) (p.quad ξ - q.quad ξ) := by
    dominance only [ha, hp, hq, h, hξ, Ev.all (diff_quad p q ξ)]
  have h2 : k.Bd ((a+c)/2+b)
      (Wave.sign e * (Real.sqrt (p.quad ξ) - Real.sqrt (q.quad ξ))) := by
    have hs (x y : ℝ) : (Real.sqrt x - Real.sqrt y)^2 ≤ |x-y| := by price only
    dominance only [h1, Ev.all (hs (p.quad ξ) (q.quad ξ))]
  have hd : k.Bd (c+b) ((p-q).d ⬝ᵥ ξ) := h.snd.dot hξ
  refine (h2.sub (hd.mono (by price only [hc]))).congr (Ev.all ?_)
  intro
  unfold root
  rw [show (p-q).d = p.d - q.d from rfl, sub_dotProduct]
  ring

theorem root_bd {p : ℋ WP} {ξ : ℋ (X 3)}
    (ha : 0 ≤ a) (hp : k.Bd a p) (hξ : k.Bd b ξ) (e : Bool) :
    k.Bd (a + b) (root p e ξ) := by
  have h := diff_root ha hp Scale.Bd.zero le_rfl
    (hp.congr (Ev.all (sub_zero p).symm)) hξ e
  refine (h.mono (by price only)).congr (Ev.all ?_)
  intro
  simp [root, Wave.WP.quad, Wave.WP.a, Wave.WP.c, Wave.WP.d]

def Soft (k : Scale) (w : ℋ (St ℝ)) : Prop :=
  ∀ (y : ℋ (X 4)) (i : Fin 4), k.Bd 0.01 (pd i w y)

variable {w : ℋ (St ℝ)} {G P : ℋ (Medium ι)} {I : ℋ (Set ℝ)}

theorem Soft.space (hw : Soft k w) (y : ℋ (X 4)) :
    k.Bd 0.01 (fun i : Fin 3 => pd i.succ w y) :=
  .pi fun i => hw y i.succ

theorem Soft.neg (h : Soft k w) : Soft k (-w) := by
  intro y i
  refine (h y i).neg.congr (Ev.all ?_)
  intro
  change -(SM.deriv i w y) = SM.deriv i (-w) y
  rw [map_neg]
  rfl

theorem Quiet.soft {δ : ℝ} (hw : Quiet k δ w) (hδ : δ ≤ 0.001) : Soft k w :=
  fun y i => (hw [i] y).mono (by rw [List.length_singleton]; price only [hδ])

theorem Calm.stage (h : Calm k I G) : Ev (Stage G I) := by
  have e : Ev (∀ y, y 0 ∈ I → ‖(G y).p‖ ≤ k.val ^ (1 : ℝ)) :=
    Ev.forall_imp.mpr fun _ hy => h.small hy _ (by price only)
  evt [e, h.wave] with e hw
  exact ⟨hw, _, e⟩

theorem Calm.slow (h : Calm k I G) (hw : Soft k w) :
    Ev (Slow k.val G I w) := by
  refine Ev.forall_imp.mpr fun y hy => ?_
  have hr : k.Bd 0.05 (rise G w y) := (Scale.Bd.mono (hw y 0) (by price only)).add
    ((root_bd (by price only) (h.small hy) (hw.space y) false).mono (by price only))
  have hs : Ev (|rise G w y| < k.val ^ (0.1 : ℝ)) := by dominance only [hr]
  exact hs.mono fun hh => (abs_lt.mp hh).1

theorem Admissible.rise_floor {k₀ : Scale} {d : ℕ}
    (adm : Admissible k n d 10 G I P)
    (hs : Ev (k₀.val ≤ k.val))
    (hg : Calm k₀ I G) (hp : Calm k₀ I P)
    (hw : Soft k₀ w) :
    Ev (∀ y, y 0 ∈ I → margin k₀.val ≤ rise G w y → margin k₀.val/2 ≤ rise P w y) := by
  refine Ev.forall_imp.mpr fun y hy => ?_
  have e : k₀.Bd (-1) ((P y).p - (G y).p) :=
    smaller_power (adm.low [] y (Nat.zero_le _) hy).fst hs (by price only) (by price only)
  have r := diff_root (by price only) (hp.small hy) (hg.small hy)
    (by price only) e (hw.space y) false
  have hr : k₀.Bd (-0.2) (rise P w y - rise G w y) :=
    (r.mono (by price only)).congr (Ev.all (add_sub_add_left_eq_sub ..).symm)
  have hh : Ev (|rise P w y - rise G w y| ≤ margin k₀.val/2) := by
    unfold margin
    dominance only [hr]
  evt [hh]
  intro hy'; price only [hy', hh]

theorem to_exit {k₀ : Scale} {d : ℕ}
    (adm : Admissible k n d 10 G I P)
    (hs : Ev (k₀.val ≤ k.val))
    (hg : Calm k₀ I G) (hp : Calm k₀ I P)
    (hw : Soft k₀ w) (hb : Ev (Barrier k₀.val G w)) :
    Ev (Exit k₀.val P I w) := by
  evt [hb, adm.rise_floor hs hg hp hw] with hb r
  exact fun y hy hm => r y hy (hb y hm)

theorem Mild.arena {S : ℋ (Setup ι)} {d : ℕ}
    (h : Mild k 0.000001 S)
    (adm : Admissible k n d 10 S.base I P)
    (hp : Calm k I P) (ho : Ev (OutflowAt k.val S I)) :
    Ev (Arena k.val S P I) := by
  have hi := h.inlet.soft (by price only)
  evt [wide k, hp.stage, hp.slow hi, hp.slow hi.neg, ho,
    adm.rise_floor (Ev.all le_rfl) h.calm hp (h.outlet.soft (by price only))]
      with wide stage pos neg ho rise
  exact ⟨wide, stage, (fun y hy hm hb => rise y hy (ho y hy hm hb)), pos, neg⟩

theorem Span.step {s t : ℋ ℝ} (h : Span k I s t) :
    Ev (Step k.val I s t) := by
  evt [h]
  exact ⟨⟨sub_nonneg.mpr h.1, h.2.1⟩, h.2.2⟩

end Barriers

/-! ## Products

Slices can be split into a polynomial band plus a tiny part using
a sharp cutoff at the interface frequency. Around this argument we
will not need estimates back on the tile side.
-/

section Products
variable {p q : ℋ (Datum ι)} {x y : ℝ}

section Cut

open Torus

theorem low_add_high (R : ℝ) (p : Datum ι) : low R p + high R p = p :=
  add_sub_cancel ..

private theorem coeff_lp (R : ℝ) (u : Sp (ι → ℂ)) (i : ι) (j : Z 3) :
    coeff (lp R u) i j = if wt j ≤ R then coeff u i j else 0 := by
  rw [coeff_apply, coeff_apply, lp_spec]

theorem HB.lp_add {u : ℋ (Sp (ι → ℂ))} (h : HB k n b u) (x : ℝ) (m : ℕ) :
    HB k (n+m) (b+x*m) (lp (k.val ^ x) u) := by
  obtain ⟨C, _, hC⟩ := coeff_bd (ι := ι) n
  obtain ⟨D, _, hD⟩ := H_le_coeff (ι := ι) (n+m)
  rw [add_comm b]
  refine smaller' (bd_const_mul D ((k.pow_mag _).bd.mul (bd_const_mul C h.raw)))
    (H_nonneg ..) ?_
  evt []
  refine hD _ _ (fun i => (hC u i).tor_shift (Real.rpow_nonneg k.pos.le _) (fun j => ?_))
  rw [coeff_lp]
  split
  · apply le_mul_of_one_le_left (norm_nonneg _)
    rename_i hj
    price +logs only [hj, one_le_wt j, k.pos]
  · rw [norm_zero]
    price only [one_le_wt j, k.pos]

theorem YB.low_add (h : YB k n b p) (x : ℝ) (m : ℕ) :
    YB k (n+m) (b+x*m) (low (k.val^x) p) :=
  yb (h.fst.lp_add x m) ((h.snd.lp_add x m).lower (by omega))

theorem YB.low (h : YB k n b p) (x : ℝ) :
    YB k n b (Ultra.low (k.val^x) p) := by
  simpa using h.low_add x 0

theorem YB.low_band (h : YB k n b p) (x : ℝ) :
    YBand k x b (Ultra.low (k.val^x) p) :=
  fun m _ => (h.low_add x m).lower (by omega)

theorem YB.high (h : YB k n b p) (x : ℝ) :
    YB k n b (Ultra.high (k.val^x) p) :=
  h.sub (h.low x)

end Cut

section Product

variable (c : Codec ι) (G : Medium ι) (τ : ℕ → ℝ)
    {i j : ℕ}

theorem Codec.diag (i : ℕ) :
    c.send G τ i i = c.R (τ i) := by
  cases i
  · rw [send]
  · rw [send, ite_eq_right (by omega)]

theorem Codec.last (h : i ≤ j) (p : Datum ι) :
    c.send G τ i (j+1) p =
      c.R (τ (j+1)) (U G (τ j) (τ (j+1)) (c.send G τ i j p)) := by
  rw [send, ite_eq_left h]; rfl

theorem Codec.first (h : i < j) (p : Datum ι) :
    c.send G τ i j p =
      c.send G τ (i+1) j (U G (τ i) (τ (i+1)) (c.R (τ i) p)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [c.last G τ (by omega)]
    rcases Nat.lt_or_eq_of_le (show i ≤ j by omega) with h | rfl
    · rw [ih h, c.last G τ h]
    · rw [diag, diag]

/-- Forced recurrence for true steps and seam retentions. -/
theorem Codec.forced (N : ℕ) (p r : ℕ → Datum ι)
    (h : ∀ i < N, p (i+1) = U G (τ i) (τ (i+1)) (c.R (τ i) (p i)) + r i) :
    c.R (τ N) (p N) = c.send G τ 0 N (p 0) +
      ∑ i ∈ Finset.range N, c.send G τ (i+1) N (r i) := by
  induction N with
  | zero => simp [diag]
  | succ N ih =>
    rw [h N (by omega), ih (fun i hi => h i (by omega)), Finset.sum_range_succ, diag]
    simp only [map_add, map_sum]
    rw [add_assoc, c.last G τ (Nat.zero_le _)]
    exact congrArg (_ + ·) (congrArg (· + _) (Finset.sum_congr rfl fun i hi =>
      (c.last G τ (Finset.mem_range.mp hi) _).symm))

theorem Codec.hom (N : ℕ) (p : ℕ → Datum ι)
    (h : ∀ i < N, p (i+1) = U G (τ i) (τ (i+1)) (c.R (τ i) (p i))) :
    c.R (τ N) (p N) = c.send G τ 0 N (p 0) := by
  rw [forced c G τ N p (fun _ => 0) (by simpa using h)]
  simp

end Product

section Grid

theorem grid_exists (K : ℝ) (hk : 0 < K) (s t : ℝ) (h : 1/K ≤ t-s) :
    ∃ (τ : ℕ → ℝ) (N : ℕ), τ 0 = s ∧ τ N = t ∧ Grid K τ 0 N := by
  let N := ⌊(t-s)*K⌋₊
  have hn : 0 < N := by dsimp only [N]; price only [hk, h]
  refine ⟨fun i => s + i * ((t-s) / N), N, by simp, ?_, ⟨Nat.zero_le _, ?_⟩⟩
  · dsimp only
    rw [mul_div_cancel₀ _ (by price only [hn] : (N : ℝ) ≠ 0)]
    abel
  · intro i _ _
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, add_sub_cancel_left]
    dsimp only [N] at hn ⊢
    price only [hk, hn]

variable {K : ℝ} {τ : ℕ → ℝ} {i j m n : ℕ}

theorem Grid.sub (g : Grid K τ i j) (him : i ≤ m) (hmn : m ≤ n) (hnj : n ≤ j) :
    Grid K τ m n :=
  ⟨hmn, fun _ hp hq => g.step _ (him.trans hp) (hq.trans_le hnj)⟩

theorem Grid.duration (g : Grid K τ i j) :
    (j-i : ℝ) * (1/K) ≤ τ j - τ i := by
  induction j, g.order using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    price only [ih (g.sub le_rfl h (by omega)), (g.step _ h (by omega)).1]

theorem Grid.mono (g : Grid K τ i j) (hk : 0 < K)
    (him : i ≤ m) (hmn : m ≤ n) (hnj : n ≤ j) :
    τ m ≤ τ n := by
  price only [hk, hmn, (g.sub him hmn hnj).duration]

end Grid

theorem seam_cases {j N : ℋ ℕ} (hj : Ev (j ≤ N)) :
    Ev (j = 0) ∨ ∃ i : ℋ ℕ, Ev (i < N) ∧ Ev (i+1 = j) := by
  by_cases hz : Ev (j = 0)
  · exact .inl hz
  refine .inr ⟨j-1, Ev.and_iff.mp ?_⟩
  evt [hj, Ev.not_iff.mpr hz]; omega

/-- A seam grid segment in a fixed log window. -/
structure Track (k : Scale) (T : ℋ (Set ℝ)) (W : ℝ)
    (τ : ℋ (ℕ → ℝ)) (i j : ℋ ℕ) : Prop where
  grid : Ev (Grid k.val τ i j)
  duration : Ev (τ j - τ i ≤ W * Real.log k.val)
  times : Ev (Icc (τ i) (τ j) ⊆ T)

variable {T : ℋ (Set ℝ)} {W : ℝ} {τ : ℋ (ℕ → ℝ)} {i j N : ℋ ℕ}

theorem track_exists (s t : ℋ ℝ)
    (hd : Ev (t-s ∈ Icc (1/k.val) (W * Real.log k.val)))
    (ht : Ev (Icc s t ⊆ T)) :
    ∃ (τ : ℋ (ℕ → ℝ)) (N : ℋ ℕ),
      Ev (τ 0 = s) ∧ Ev (τ N = t) ∧ Track k T W τ 0 N := by
  have h := hd.mono fun hd => grid_exists k.val k.pos s t hd.1
  simp only [Ev.exists_iff, Ev.and_iff] at h
  obtain ⟨τ, N, hs, he, hg⟩ := h
  refine ⟨τ, N, hs, he, ⟨hg, ?_, ?_⟩⟩
  · evt [hs, he, hd]
    rw [hs, he]
    exact hd.2
  · evt [hs, he, ht]; rwa [hs, he]

theorem Track.order (tr : Track k T W τ i j) : Ev (i ≤ j) :=
  tr.grid.mono fun g => g.order

theorem Track.forward (tr : Track k T W τ i j) : Ev (τ i ≤ τ j) :=
  tr.grid.mono fun g => g.mono k.pos le_rfl g.order le_rfl

theorem Track.sub (tr : Track k T W τ i j) {m n : ℋ ℕ}
    (him : Ev (i ≤ m)) (hmn : Ev (m ≤ n)) (hnj : Ev (n ≤ j)) :
    Track k T W τ m n := by
  have hl : Ev (τ i ≤ τ m) := by
    evt [tr.grid, him, hmn, hnj] with g h1 h2 h3
    exact g.mono k.pos le_rfl h1 (h2.trans h3)
  have hr : Ev (τ n ≤ τ j) := by
    evt [tr.grid, him, hmn, hnj] with g h1 h2 h3
    exact g.mono k.pos (h1.trans h2) h3 le_rfl
  constructor
  · evt [tr.grid, him, hmn, hnj] with g h1 h2 h3
    exact g.sub h1 h2 h3
  · evt [tr.duration, hl, hr] with hd hl hr
    exact (sub_le_sub hr hl).trans hd
  · evt [tr.times, hl, hr] with ht hl hr
    exact (Icc_subset_Icc hl hr).trans ht

theorem Track.prefix (tr : Track k T W τ 0 N) (hi : Ev (i ≤ N)) :
    Track k T W τ 0 i :=
  tr.sub (Ev.all le_rfl) (Ev.all (Nat.zero_le _)) hi

theorem Track.suffix (tr : Track k T W τ 0 N) (hi : Ev (i ≤ N)) :
    Track k T W τ i N :=
  tr.sub (Ev.all (Nat.zero_le _)) hi (Ev.all le_rfl)

theorem Track.span (tr : Track k T W τ i j) {m : ℋ ℕ}
    (hi : Ev (i ≤ m)) (hj : Ev (m < j)) : Span k T (τ m) (τ (m+1)) := by
  have tr' := tr.sub hi (Ev.all (Nat.le_succ _)) hj
  evt [tr'.forward, tr'.times, tr'.grid] with h1 h2 g
  exact ⟨h1, (g.step _ le_rfl (by omega)).2.trans (by price only [k.pos]), h2⟩

theorem Track.step (tr : Track k T W τ 0 N) (hi : Ev (i < N)) :
    Span k T (τ i) (τ (i+1)) :=
  tr.span (Ev.all (Nat.zero_le _)) hi

theorem window_le (k : Scale) (W : ℝ) : Ev (W * Real.log k.val ≤ k.val^2) :=
  (k.large W).mono fun hk => by
    price only [hk, Real.log_le_self k.pos.le, Real.log_nonneg k.one_lt.le, k.pos]

theorem grid_size (g : Ev (Grid k.val τ 0 N)) (h : Ev (τ N - τ 0 ≤ k.val^2)) :
    k.Bd 3 (N : ℋ ℝ) := by
  refine .of_le ?_
  evt [g, h]
  rw [Real.rpow_ofNat]
  price +logs only [g.duration, h, k.pos]

theorem Track.size (tr : Track k T W τ 0 N) : k.Bd 3 (N : ℋ ℝ) := by
  refine grid_size tr.grid ?_
  evt [tr.duration, window_le k W] with hd hw
  exact hd.trans hw

theorem Track.card (tr : Track k T W τ 0 N) :
    k.Bd 3 ((Finset.range N).card : ℋ ℝ) := by simpa using tr.size

theorem log_window (k : Scale) (hW : 0 < W) :
    Ev (1/k.val ≤ W * Real.log k.val) := by
  evt [k.large (Real.exp (1/W))] with h
  have hl := (Real.le_log_iff_exp_le k.pos).mpr h
  price only [hl, k.one_lt, hW]

variable {s : ℋ (Setup ι)} {C : ℝ} {l : Lane}
    {c : ℋ (Codec ι)} {P : ℋ (Medium ι)} {t : ℋ ℝ}

namespace GoodCodec

theorem localizes_negl (h : GoodCodec k s n C c)
    (hp : Ev (Beyond s t (k.val^(-3 : ℝ)) p)) (hm : YM k n p) :
    YN k n (c.R t p) := by
  obtain ⟨b, hb⟩ := hm
  intro a
  exact Scale.of_dom_bd (h.localizes t p hp (a-b))
    (((k.pow_mag _).bd.mul (YB.raw hb)).mono (by price only))

theorem discrepancy (h : GoodCodec k s n C c)
    (hp : Ev (Supported s t (k.val^(-3 : ℝ)) p))
    (hm : YM k n p) (hb : YB k 1 b p) :
    YB k n (C*(n+1 : ℝ) + b) (c.D t p) := by
  obtain ⟨m, hm⟩ := hm
  exact Scale.of_dom_bd (h.repair_bound t p hp (C*(n+1) + b - m))
    (((k.pow_mag _).bd.mul hb.raw).add
      (((k.pow_mag _).bd.mul (YB.raw hm)).mono (by price only)))

theorem discrepancy_tail (h : GoodCodec k s n C c)
    (hp : Ev (Supported s t (k.val^(-3 : ℝ)) p)) (hm : YM k n p) :
    YN k n (high (k.val^C) (c.D t p)) := by
  obtain ⟨b, hb⟩ := hm
  intro a
  exact Scale.of_dom_bd (h.repair_tail t p hp (a-b))
    (((k.pow_mag _).bd.mul (YB.raw hb)).mono (by price only))

end GoodCodec

namespace SendBound

variable (sb : SendBound k n l T P C W c) (tr : Track k T W τ i j)
include sb tr

theorem price_at (hprice : Ev (l.rate n * (τ j - τ i) ≤ Real.log k.val * a))
    (hb : YB k n b p) :
    YB k n (b + l.cost C n + a) (c.send P τ i j p) := by
  have hd : k.Bd a (Real.exp (l.rate n * (τ j - τ i))) := by
    refine .of_le ?_
    evt [hprice]
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.rpow_def_of_pos k.pos]
    exact Real.exp_le_exp.mpr hprice
  exact Scale.of_dom_bd (sb.bound τ i j tr.grid tr.duration tr.times p)
    ((((k.pow_mag _).bd.mul hd).mul hb.raw).mono (by price only))

theorem pay (hb : YB k n b p) :
    YB k n (b + l.cost C n + max 0 (l.rate n) * W) (c.send P τ i j p) := by
  refine sb.price_at tr ?_ hb
  evt [tr.duration, tr.forward] with hd hf
  price only [hd, hf]

theorem slow (hr : l.rate n < 0) (hb : YB k n b p) :
    YB k n (b + l.cost C n) (c.send P τ i j p) :=
  (sb.pay tr hb).mono (by price only [hr])

theorem full (hd : Ev (τ j - τ i = W * Real.log k.val)) (hb : YB k n b p) :
    YB k n (b + l.cost C n + l.rate n * W) (c.send P τ i j p) :=
  sb.price_at tr (hd.mono fun hd => by rw [hd]; price only) hb

theorem negl (hp : YN k n p) : YN k n (c.send P τ i j p) :=
  fun b => (sb.pay tr (hp (b - l.cost C n - max 0 (l.rate n) * W))).mono (by price only)

/-- Contributions supported already beyond the zone of retention cost nothing. -/
theorem beyond (good : GoodCodec k s n C c) (budget : Budget k k T P n) (hn : 1 ≤ n)
    (hp : Ev (Beyond s (τ i) (k.val^(-3 : ℝ)) p)) (hm : YM k n p) :
    YN k n (c.send P τ i j p) := by
  have hl := good.localizes_negl hp hm
  rcases Ev.or_iff.mp (tr.order.mono fun ho => ho.eq_or_lt) with h | h
  · refine hl.congr ?_
    evt [h]; rw [h, Codec.diag]
  · have hs := tr.span (Ev.all le_rfl) h
    have ht := tr.sub (Ev.all (Nat.le_succ _)) h (Ev.all le_rfl)
    have hu : YN k n (U P (τ i) (τ (i+1)) (c.R (τ i) p)) :=
      fun b => (budget.carry_step hn hs (hl (b-n))).mono (by price only)
    exact (sb.negl ht hu).congr (h.mono fun h => (Codec.first c P τ h p).symm)

end SendBound

/-- For Rule II. A seam contribution from discrepancy plus band forcing
can be propagated by the retained product with negligible high tail. -/
theorem SendTail.fresh
    (tail : SendTail k n T P C W c)
    (sb : SendBound k n l T P C W c)
    (good : GoodCodec k s n C c)
    (gentle : Gentle k k s.base)
    (ad : ∀ A, Admissible k n 5 A s.base T P)
    (hn : 1 ≤ n) (hx : 1 ≤ x) (hC : C ≤ x)
    (tr : Track k T W τ i j)
    (hst : Span k T t (τ i))
    (hp : Ev (Supported s t (k.val^(-3 : ℝ)) p)) (hm : YM k n p)
    {f g : ℋ (Fld ι)}
    (hf : ∀ r : ℋ ℝ, Ev (r ∈ T) → HBand k x b (slice r f))
    (hg : ∀ r : ℋ ℝ, Ev (r ∈ T) → HN k (n-1) (slice r g))
    (hy : x < y) :
    YN k n (high (k.val^y) (c.send P τ i j
      (data (τ i) (solve P t (c.D t p, f+g))))) := by
  have budget := (gentle.budget hn).perturb (ad 10)
  -- Low part evolved by the reference operator.
  let d : ℋ (Datum ι) := c.D t p
  let q : ℋ (Datum ι) := low (k.val^C) d
  let u : ℋ (Fld ι) := solve P t (d, f+g)
  let v : ℋ (Fld ι) := solve s.base t (q, f)
  obtain ⟨a, hd⟩ : ∃ a, YB k n a d := by
    obtain ⟨_, h⟩ := hm
    exact ⟨_, good.discrepancy hp ⟨_, h⟩ (YB.lower h hn)⟩
  have hb (r : ℋ ℝ) (hr : Span k T t r) :
      YBand k x (max a b + 1) (data r v) :=
    gentle.solve_band hr hx ((hd.low_band C).mono hC (le_max_left ..))
      (fun _ ht => (hf _ (hr.init ht).right).mono (le_max_right ..))
  have hi : YN k n (data t u - data t v) := by
    refine (good.discrepancy_tail hp hm).congr ?_
    evt [solve_data budget.wave t d (f+g), solve_data gentle.calm.wave t q f]
      with hu hv
    unfold u v
    rw [hu, hv]
    rfl
  have hdiff :=
    budget.compare_negl ad hn hst (solve_eq budget.wave t d (f+g))
      (solve_eq gentle.calm.wave t q f) hi
      (fun _ h => by
        simp only [add_sub_cancel_left]
        exact hg _ (hst.init h).right)
      (fun _ h => hb _ (hst.init h))
  -- Send the two parts separately.
  have hv : YN k n (high (k.val^y) (c.send P τ i j (data (τ i) v))) :=
    tail.tail τ i j tr.grid tr.duration tr.times _ x _ hC (hb _ hst) y hy
  intro a
  refine ((YB.high (sb.negl tr hdiff a) y).add (hv a)).congr (Ev.all ?_)
  intro
  rw [map_sub, map_sub, sub_add_cancel]

end Products

/-! ## Recurrence -/

/-- Spacetime configuration for the short-step argument. -/
structure Play (ι : Type) [Fintype ι] where
  S : Setup ι
  P : Medium ι
  T : Set ℝ
  u : Fld ι
  f : Fld ι
  fill : ℝ → Datum ι

namespace Play

variable (r : Play ι)

def launch (a b : ℝ) : Datum ι :=
  data b (solve r.P a (r.fill a, r.f))

def Match (K a : ℝ) (p : Datum ι) : Prop :=
  Agree r.S a 0 (data a r.u) p ∧
    Supported r.S a (K ^ (-3 : ℝ)) p

structure Law (K : ℝ) : Prop where
  arena : Arena K r.S r.P r.T
  solves : Solves r.S r.T r.P r.u r.f
  low : ∀ t ∈ r.T, ∀ x, r.S.inlet (X.cons t x) < margin K →
    atPt x (r.fill t) = 0 ∧ r.f (X.cons t x) = 0 ∧
      (r.S.outlet (X.cons t x) < 0 → atPt x (data t r.u) = 0)
  fresh : ∀ t ∈ r.T, Agree r.S t (-(K ^ (-2 : ℝ))) (data t r.u) (r.fill t)

namespace Law
variable {r} {K : ℝ}

theorem first (h : r.Law K) (ha : a ∈ r.T)
    (hi : Agree r.S a 0 (data a r.u) (r.fill a)) :
    r.Match K a (r.fill a) := by
  have w := h.arena.wide
  exact ⟨hi, fun x hx => (h.low a ha x
    (lt_trans (b := K ^ (-3 : ℝ)) hx (by price only [w.three, w.two, w.buf]))).1⟩

/-- Renew full-domain agreement using freshly filled data. -/
theorem next (h : r.Law K) (s : Step K r.T a b)
    (start : 1/K ≤ b-a ∨ Agree r.S a 0 (data a r.u) (r.fill a)) :
    r.Match K b (r.launch a b) := by
  let v := solve r.P a (r.fill a, r.f)
  obtain ⟨vd, ve⟩ : data a v = r.fill a ∧ op r.P v = r.f.val :=
    solve_spec h.arena.stage.wave ..
  have ha := s.sub (left_mem_Icc.mpr s.le)
  have hb := s.sub (right_mem_Icc.mpr s.le)
  have w := h.arena.wide
  have low : ∀ x, r.S.inlet (X.cons b x) ≤ margin K - margin K / 8 →
      atPt x (data b v) = 0 := by
    refine h.arena.stage.retreat w s h.arena.pos ?_ ?_
    · intro y hy hi
      rw [ve]
      have e := h.low (y 0) (s.sub hy) y.tail
      simp only [X.cons_tail] at e
      exact (e hi).2.1
    rw [vd]
    exact fun x hi => (h.low a ha x hi).1
  refine ⟨fun x hx => ?_, fun x hx =>
    low x (lt_trans (b := K ^ (-3 : ℝ)) hx (by price only [w.two, w.three, w.buf])).le⟩
  suffices atPt x (data b (r.u-v)) = 0 by
    rw [map_sub, map_sub] at this
    exact sub_eq_zero.mp this
  refine h.arena.propagate s (d := 0) ⟨le_rfl, by price only [w.big]⟩ ?_ ?_ ?_ x hx
  · intro y hy ho
    rw [op_sub, Pi.sub_apply, h.solves y (s.sub hy) ho, ve, sub_self]
  · intro x hx
    rw [map_sub, vd, map_sub]
    apply sub_eq_zero.mpr
    rcases start with ht | agr
    · exact h.fresh a ha x (by price only [hx, ht, w.gain, w.buf, w.big])
    · exact agr x (by price only [hx, s.le, w.buf])
  · intro x ho hi
    rw [map_sub, map_sub, low x (by price only [hi, w.buf]), sub_zero]
    exact (h.low b hb x (by price only [hi, w.buf])).2.2 ho

/-- Altering storage outside the domain produces a mismatch
lying beyond the next retention region. -/
theorem mismatch (h : r.Law K) (s : Step K r.T a b)
    (ht : 1/K ≤ b-a) {q : Datum ι} (hq : Agree r.S a 0 (data a r.u) q)
    (hs : Supported r.S a (K ^ (-6 : ℝ)) q) :
    Beyond r.S b (K ^ (-3 : ℝ)) (U r.P a b (r.fill a - q)) := by
  let v := carry r.P a (r.fill a - q)
  obtain ⟨vd, ve⟩ : data a v = r.fill a - q ∧ op r.P v = 0 :=
    carry_spec h.arena.stage.wave ..
  have ha := s.sub (left_mem_Icc.mpr s.le)
  have w := h.arena.wide
  change ∀ x, r.S.outlet (X.cons b x) < _ → atPt x (data b v) = 0
  refine h.arena.propagate s ⟨by price only [w.big], w.three⟩
    (fun y _ _ => congrFun ve y) ?_ ?_
  · intro x hx
    rw [vd, map_sub]
    apply sub_eq_zero.mpr
    have ho : _ := h.fresh a ha x
      (by price only [ht, hx, w.three, w.gain, w.buf])
    exact ho.symm.trans (hq x (by price only [ht, hx, w.three, w.gain, w.buf, w.big]))
  · intro x _ hi
    refine h.arena.stage.retreat w s h.arena.pos (m := 0)
      (fun y _ _ => congrFun ve y) ?_ x (by price only [hi, w.buf])
    intro y hy
    have hy' : r.S.inlet (X.cons a y) < K ^ (-6 : ℝ) := by price only [hy, w.big]
    rw [vd, map_sub, (h.low a ha y (hy.trans w.buf)).1, hs y hy', sub_zero]

end Law
end Play

/-- A logarithmic window with codec and grid. -/
structure Run (ι : Type) [Fintype ι] extends Play ι where
  c : Codec ι
  τ : ℕ → ℝ
  N : ℕ

namespace Run

/-!
At seam j we have three pairs that agree with u's data on the interior
(outlet < 0), with a small strip exception for the first:

* prescribed fill at seam j (agrees up to that strip);
* p j: propagate the last fill with source, renewing the whole strip
  thanks to outflow (`Play.Law.next`); j = 0 uses prescribed fill with full initial agreement;
* rep j: retain and repair p j (q j for retained part, d j for repair).

Aim: bound rep at final time. Propagation to p (j+1) starts with prescribed
fill. Write this as q j (main transfer), plus d j (propagate *this* with source,
giving `response`), plus the difference of fill and rep j. Let z j be the
transfer of this last "storage mismatch"; it will wash out upon retention.
See `recurrence`, `transport`, `z_negl`. Thus the long-time tile estimate
applies *directly* to initial data and to each response.

Why is the d input to each response affordable? Repair is cheap given low
norm of p by the codec estimate, and low norm of p uses just one propagation
from prescribed fill, not the recurrence! (See `p_est`, `d_est`.)
-/

section
variable (r : Run ι)

/-- At each seam we fill from the last seam's fresh data.
We also retain this pair and add its repair. -/
def p : ℕ → Datum ι
  | 0 => r.fill (r.τ 0)
  | j+1 => r.launch (r.τ j) (r.τ (j+1))

def q (j : ℕ) := r.c.R (r.τ j) (r.p j)
def d (j : ℕ) := r.c.D (r.τ j) (r.p j)
def rep (j : ℕ) := r.q j + r.d j

/-- Response to the discrepancy and source. -/
def response (j : ℕ) :=
  data (r.τ (j+1)) (solve r.P (r.τ j) (r.d j, r.f))

def z (j : ℕ) :=
  U r.P (r.τ j) (r.τ (j+1)) (r.fill (r.τ j) - r.rep j)

/-- Sent response term. -/
def term (j : ℕ) :=
  r.c.send r.P r.τ (j+1) r.N (r.response j) +
  r.c.send r.P r.τ (j+1) r.N (r.z j)

theorem recurrence (j : ℕ) : r.p (j+1) =
    U r.P (r.τ j) (r.τ (j+1)) (r.q j) + (r.response j + r.z j) := by
  let v := (data (r.τ (j+1))).comp (solve r.P (r.τ j))
  let F := r.fill (r.τ j)
  change v (F, r.f) = v (r.q j, 0) + (v (r.d j, r.f) + v (F - r.rep j, 0))
  rw [← add_assoc, ← map_add, ← map_add]
  change v _ = v (r.rep j + (F - r.rep j), 0 + r.f + 0)
  rw [add_sub_cancel, zero_add, add_zero]

theorem transport :
    r.q r.N = r.c.send r.P r.τ 0 r.N (r.p 0) +
      ∑ j ∈ Finset.range r.N, r.term j := by
  simpa only [q, term, map_add] using
    r.c.forced r.P r.τ r.N r.p (fun j => r.response j + r.z j)
      (fun j _ => r.recurrence j)

end

/-- Common hypotheses. No need for mildness except to obtain these. -/
structure Valid (r : ℋ (Run ι)) (k : Scale) (n : ℕ)
    (l : Lane) (C W b : ℝ) : Prop where
  level : 1 ≤ n
  law : Ev (r.Law k.val)
  track : Track k r.T W r.τ 0 r.N
  budget : Budget k k r.T r.P n
  good : GoodCodec k r.S n C r.c
  sb : SendBound k n l r.T r.P C W r.c
  agree : Ev (Agree r.S (r.τ 0) 0 (data (r.τ 0) r.u) (r.p 0))
  init : YB k n b (r.p 0)
  bounds (t : ℋ ℝ) : Ev (t ∈ r.T) →
    HB k (n-1) b (slice t r.f) ∧
    YB k 1 b (r.fill t) ∧ YM k n (r.fill t)

namespace Valid
variable {r : ℋ (Run ι)} {l : Lane} {C W : ℝ}
    (h : Valid r k n l C W b) {j : ℋ ℕ}
include h

theorem time (hj : Ev (j ≤ r.N)) : Ev (r.τ j ∈ r.T) := by
  let tr := h.track.prefix hj
  evt [tr.times, tr.forward] with ht ht'
  exact ht (right_mem_Icc.mpr ht')

theorem duration (hj : Ev (j < r.N)) :
    Ev (1/k.val ≤ r.τ (j+1) - r.τ j) := by
  evt [hj, h.track.grid] with hj g
  exact (g.step _ (Nat.zero_le _) hj).1

theorem filled (hj : Ev (j ≤ r.N)) :
    Ev (r.Match k.val (r.τ j) (r.p j)) := by
  rcases seam_cases hj with hz | ⟨i, hi, hij⟩
  · evt [hz, h.law, h.time hj, h.agree] with hz hl ht ha
    rw [hz] at ht ⊢
    exact hl.first ht ha
  evt [h.law, (h.track.step hi).step, h.duration hi, hij] with hl s d hij
  rw [← hij]
  exact hl.next s (.inl d)

theorem supported (hj : Ev (j ≤ r.N)) :
    Ev (Supported r.S (r.τ j) (k.val ^ (-3 : ℝ)) (r.p j)) :=
  (h.filled hj).mono fun h => h.2

theorem matches_rep (hj : Ev (j ≤ r.N)) :
    Ev (Agree r.S (r.τ j) 0 (data (r.τ j) r.u) (r.rep j) ∧
      Supported r.S (r.τ j) (k.val ^ (-6 : ℝ)) (r.rep j)) := by
  evt [h.filled hj, h.good.repair, h.good.support] with hm repair support
  obtain ⟨hs, hb⟩ := repair _ _ hm.2
  unfold rep q d
  constructor
  · intro x hx
    rw [hm.1 x hx]
    apply sub_eq_zero.mp
    rw [← map_sub, ← sub_sub]
    have hx' : r.S.outlet (X.cons (r.τ j) x) < k.val ^ (-5 : ℝ) := by
      price only [hx, k.pos]
    exact hb x hx'
  · intro x hx
    rw [map_add, support _ _ x hx, hs x hx, add_zero]

theorem z_beyond (hj : Ev (j < r.N)) :
    Ev (Beyond r.S (r.τ (j+1)) (k.val ^ (-3 : ℝ)) (r.z j)) := by
  evt [h.law, (h.track.step hj).step, h.duration hj,
    h.matches_rep (hj.mono Nat.le_of_lt)] with hl s dt hm
  exact hl.mismatch s dt hm.1 hm.2

theorem forcing (hj : Ev (j < r.N))
    (t : ℋ ℝ) (ht : Ev (t ∈ Icc (r.τ j) (r.τ (j+1)))) :
    HB k (n-1) b (slice t r.f) :=
  (h.bounds t (by evt [ht, (h.track.step hj).step] with ht s; exact s.sub ht)).1

theorem p_est (hj : Ev (j ≤ r.N)) :
    YB k 1 (b+1) (r.p j) ∧ YM k n (r.p j) := by
  rcases seam_cases hj with hz | ⟨i, hi, hij⟩
  · have hi := (show YB k n b (r.p j) from
      h.init.congr (hz.mono fun e => congrArg r.p e.symm))
    exact ⟨(hi.lower h.level).mono (by price only), hi.modt⟩
  have e : Ev (r.launch (r.τ i) (r.τ (i+1)) = r.p j) :=
    hij.mono fun h => congrArg r.p h
  have span := h.track.step hi
  obtain ⟨hl, c, hc⟩ := (h.bounds _ span.left).2
  constructor
  · have one : Budget k k r.T r.P 1 :=
      ⟨h.budget.toCalm, h.budget.slow, fun _ ht =>
        ((h.budget.toCalm.high ht).lower (by decide)).mono (by price only)⟩
    exact ((one.solve_step le_rfl span hl (fun t ht =>
      (h.forcing hi t ht).lower (Nat.zero_le _))).mono (by price only)).congr e
  · exact ((h.budget.solve_step h.level span (hc.mono (le_max_right b _))
      (fun t ht => (h.forcing hi t ht).mono (le_max_left ..))).congr e).modt

theorem d_est (hj : Ev (j ≤ r.N)) :
    YB k n (C*(n+1) + (b+1)) (r.d j) :=
  h.good.discrepancy (h.supported hj) (h.p_est hj).2 (h.p_est hj).1

theorem q_modt (hj : Ev (j ≤ r.N)) : YM k n (r.q j) := by
  obtain ⟨_, hp⟩ := (h.p_est hj).2
  have tr := h.track.sub (Ev.all (Nat.zero_le j)) (Ev.all le_rfl) hj
  -- Pay on a diagonal sub-track (single retention).
  simpa only [q, Codec.diag] using (h.sb.pay tr hp).modt

/-- All effects of the storage mismatch after the next retention
are negligible, by the support and the product estimates. -/
theorem z_negl (hj : Ev (j < r.N)) :
    YN k n (r.c.send r.P r.τ (j+1) r.N (r.z j)) := by
  refine h.sb.beyond (h.track.suffix hj) h.good h.budget h.level (h.z_beyond hj) ?_
  have hj' := hj.mono Nat.le_of_lt
  have hm := (h.bounds _ (h.time hj')).2.2
  obtain ⟨_, hb⟩ := hm.sub ((h.q_modt hj').add (h.d_est hj').modt)
  exact (h.budget.carry_step h.level (h.track.step hj) hb).modt

theorem term_est (hc : 0 ≤ C) (hj : Ev (j < r.N)) :
    YB k n (b + l.cost (2*C+1) n + max 0 (l.rate n) * W) (r.term j) := by
  have hr : YB k n (C*(n+1) + (b+1) + n) (r.response j) :=
    h.budget.solve_step h.level (h.track.step hj) (h.d_est (hj.mono Nat.le_of_lt))
      (fun t ht => (h.forcing hj t ht).mono (by price only [hc]))
  exact ((h.sb.pay (h.track.suffix hj) hr).mono
    (by unfold Lane.cost; price only)).add (h.z_negl hj _)

theorem q_est (hc : 0 ≤ C) :
    YB k n (b + l.cost (2*C+4) n + max 0 (l.rate n) * W) (r.q r.N) := by
  have hm := YB.sum h.track.card (p := r.term) fun _ hj =>
    h.term_est hc (hj.mono Finset.mem_range.mp)
  exact (((h.sb.pay h.track h.init).mono (by unfold Lane.cost; price only [hc])).add
    (hm.mono (by unfold Lane.cost; price only))).congr (Ev.all r.transport.symm)

theorem improved (hc : 0 ≤ C) (hw : 0 ≤ W) :
    Ev (Agree r.S (r.τ r.N) 0 (data (r.τ r.N) r.u) (r.rep r.N)) ∧
      YB k n (b + l.cost (2*C+4) n + max 0 (l.rate n) * W) (r.rep r.N) :=
  ⟨(h.matches_rep (Ev.all le_rfl)).mono And.left,
    (h.q_est hc).add ((h.d_est (Ev.all le_rfl)).mono
      (by unfold Lane.cost; price only [hc, hw, l.nonneg]))⟩

/-- A band split at final time. The cost of the error pair includes
the exponential over the full window (here the regime of decay). -/
theorem split (hc : 0 ≤ C) (hr : l.rate n < 0)
    (duration : Ev (r.τ r.N - r.τ 0 = W * Real.log k.val))
    (gentle : Gentle k k r.S.base)
    (ad : ∀ A, Admissible k n 5 A r.S.base r.T r.P)
    (tail : SendTail k n r.T r.P C W r.c)
    {x y : ℝ} (h1 : 1 ≤ x) (hx : C ≤ x) (hy : x < y)
    {f g : ℋ (Fld ι)} (eqn : Ev (r.f = f + g))
    (hf : ∀ t : ℋ ℝ, Ev (t ∈ r.T) → HBand k x a (slice t f))
    (hg : ∀ t : ℋ ℝ, Ev (t ∈ r.T) → HN k (n-1) (slice t g)) :
    ∃ p q : ℋ (Datum ι),
      Ev (Agree r.S (r.τ r.N) 0 (data (r.τ r.N) r.u) (p+q)) ∧
      YBand k y (b + l.cost (2*C+4) n) p ∧
      YB k n (b + l.cost C n + l.rate n * W) q := by
  have hs : YN k n (∑ j ∈ Finset.range r.N, high (k.val^y) (r.term j)) := by
    refine YN.sum h.track.card.modt fun j hj => ?_
    have hi : Ev (j < r.N) := hj.mono Finset.mem_range.mp
    have hle := hi.mono Nat.le_of_lt
    have hfresh := tail.fresh h.sb h.good gentle ad h.level h1 hx
      (h.track.suffix hi) (h.track.step hi) (h.supported hle) (h.p_est hle).2 hf hg hy
    intro d
    refine ((hfresh d).add (YB.high (h.z_negl hi d) y)).congr ?_
    evt [eqn]
    rw [term, response, map_add, eqn, Run.d]
  have eq : YB k n (b + l.cost C n + l.rate n * W)
      (high (k.val^y) (r.q r.N)) := by
    refine (((h.sb.full h.track duration h.init).high y).add (hs _)).congr ?_
    exact Ev.all (by intro; rw [r.transport, map_add, map_sum])
  have last : Ev (r.N ≤ r.N) := Ev.all le_rfl
  have ed := h.good.discrepancy_tail (h.supported last) (h.p_est last).2
  have bq := (h.q_est hc).low_band y
  have bd := (h.d_est last).low_band C
  refine ⟨low (k.val^y) (r.q r.N) + low (k.val^C) (r.d r.N),
    _, ?_, ?_, eq.add (ed _)⟩
  · evt [h.matches_rep last] with hm
    rw [add_add_add_comm, low_add_high, d, low_add_high]
    exact hm.1
  intro m hm
  exact YB.raw (((bq.bound hm).mono (by price only [hr])).add
    ((bd.bound hm).mono (by unfold Lane.cost; price only [hc, hx, hy, l.nonneg])))

end Valid
end Run

/-! ## From tiles to the two rules -/

section Application
open scoped Sat.Tactic

def smallSlope := min tileDelta (1e-12 : ℝ)
def payCost := 2 * tileCost + 4
def depth := tileSmooth + 10

theorem payCost_ge : 1 ≤ payCost := by unfold payCost; price only [tileCost_pos]

variable {S : ℋ (Setup ι)} {l : Lane}

theorem Mild.core (h : Mild k smallSlope S) : Mild k 0.000001 S :=
  h.mono ((min_le_right ..).trans (by price only))

/-- Rule I. For the very short window use just one fresh fill. -/
theorem improve_complex [DecidableEq ι] {W : ℝ} {flag : Bool}
    (mild : Mild k smallSlope S) (rays : Rays k S l flag)
    (hn : 2 ≤ n) (hw : 0 < W) :
    Improve ℂ k S n l payCost W := by
  obtain ⟨c, good, get, _⟩ := tiles hn (mild.mono (min_le_left ..)) rays
  intro a t dt ho u f p b solves hlo fresh agree hi hb
  let T : ℋ (Set ℝ) := Icc a t
  let pl : ℋ (Play ι) := ⟨S, S.base, T, u, f, p⟩
  have pos : 1 ≤ n := by omega
  have budget : Budget k k T S.base n := mild.core.budget pos
  have arena := mild.core.arena
    (Admissible.refl (n := n) (d := 5) budget.wave) budget.toCalm ho
  have law : Ev (pl.Law k.val) := by
    evt [arena, solves, hlo, fresh]; exact ⟨arena, solves, hlo, fresh⟩
  by_cases long : Ev (1/k.val ≤ t-a)
  · obtain ⟨τ, N, left, right, tr⟩ := track_exists (T := T) (k := k) (W := W) a t
      (by evt [long, dt]; exact ⟨long, dt.2⟩) (Ev.all (fun h => h))
    let r : ℋ (Run ι) := ⟨pl, c, τ, N⟩
    have valid : Run.Valid r k n l tileCost W b := by
      refine ⟨pos, law, tr, budget, good, get _ _ (Admissible.refl budget.wave) W hw, ?_, ?_, hb⟩
      · evt [left, agree]
        change Agree S (τ 0) 0 (data (τ 0) u) (p (τ 0))
        rw [left]; exact agree
      exact (show YB k n b (p a) from hi).congr (left.mono fun h => congrArg p h.symm)
    obtain ⟨agree, bound⟩ := valid.improved tileCost_pos.le hw.le
    refine ⟨r.rep r.N, ?_, bound⟩
    evt [right, agree]
    rw [← right]; exact agree
  have span : Span k T a t := by
    evt [dt, Ev.not_iff.mpr long] with dt h
    exact ⟨sub_nonneg.mp dt.1, by price only [h, k.pos], Subset.rfl⟩
  refine ⟨pl.launch a t, ?_, ?_⟩
  · evt [law, span.step, agree] with law s agree
    exact (law.next s (.inr agree)).1
  have launch : YB k n (b+n) (pl.launch a t) :=
    budget.solve_step pos span (p := p a) (f := f) hi (fun t ht => (hb t ht).1)
  exact launch.mono (by unfold Lane.cost; price only [payCost_ge, l.nonneg, hw])

/-- Close the band strength and make the remainder actually negligible. -/
theorem compact_band {x : ℝ} {t : ℋ ℝ} {d : ℋ (Datum ι)}
    (h : ∀ y > x, ∀ A, ∃ p q : ℋ (Datum ι),
      Ev (Agree S t 0 d (p+q)) ∧ YBand k y b p ∧ YB k n A q) :
    ∃ p q : ℋ (Datum ι),
      Ev (Agree S t 0 d (p+q)) ∧ YBand k x b p ∧ k.Negl (Y n q) := by
  let r (m : ℕ) : ℝ := x + 1 / (m+1 : ℝ)
  let P (m : ℕ) (z : ℋ (Datum ι × Datum ι)) :=
    Ev (Agree S t 0 d (z.1+z.2)) ∧ YBand k (r m) b z.1 ∧ k.Bd (-m) (Y n z.2)
  obtain ⟨z, hz⟩ := Sat.compact_nat (P := P) (fun _ => by unfold P YBand; sati) (by
    intro m
    obtain ⟨p, q, ha, hb, hq⟩ := h (r m) (by unfold r; price only) (-m)
    exact ⟨(p, q), fun i hi =>
      ⟨ha, hb.mono (by unfold r; price only [hi]) le_rfl, (hq.mono (by price only [hi]))⟩⟩)
  refine ⟨z.1, z.2, (hz 0).1, ?_, ?_⟩
  · intro j hj c hc
    obtain ⟨m, hm⟩ := exists_nat_gt ((j : ℝ)/(c-(b+x*j)))
    exact (hz m).2.1 j hj c (by unfold r; price only [hc, hm])
  intro a
  obtain ⟨m, hm⟩ := exists_nat_gt (-a)
  exact (hz m).2.2.mono (by price only [hm])

/-- Select window length to beat any fixed power loss at a negative rate. -/
theorem long_enough {r : ℝ} (hr : r < 0) (a b : ℝ) :
    ∃ W : ℝ, 0 < W ∧ a + r*W ≤ b :=
  ⟨max 1 ((b-a)/r), by price only, by price only [hr]⟩

/-- Rule II. -/
theorem sharp_complex [DecidableEq ι] {x : ℝ}
    (mild : Mild k smallSlope S) (out : Ev (Outflow k.val S))
    (rays : Rays k S l true)
    (hn : 2 ≤ n) (rate : l.rate n < 0)
    (hx : payCost ≤ x) :
    Sharp ℂ k S n depth l payCost x := by
  obtain ⟨c, good, get, tail⟩ := tiles hn (mild.mono (min_le_left ..)) rays
  intro t P adm u f g b solves hu hf hg
  let T : ℋ (Set ℝ) := Iic t
  have ad (A) : Admissible k n 5 A S.base T P :=
    (adm A).mono (by unfold depth; omega) le_rfl
  have ad' (A) : Admissible k n tileSmooth A S.base T P :=
    (adm A).mono (by unfold depth; omega) le_rfl
  have pos : 1 ≤ n := by omega
  have budget := (mild.core.budget pos).perturb (ad 10)
  have arena := mild.core.arena (ad 10) budget.toCalm
    (out.mono fun ho y _ h _ => ho.1 y h)
  let B := b + x*(n+1)
  refine compact_band fun y hy A => ?_
  obtain ⟨W, hw, hW⟩ := long_enough rate (B + l.cost tileCost n) A
  obtain ⟨τ, N, left, right, tr⟩ := track_exists (T := T) (k := k) (W := W)
    (t-W * Real.log k.val) t (by
      evt [log_window k hw] with h
      rw [sub_sub_cancel]
      exact ⟨h, le_rfl⟩) (Ev.all fun h => h.2)
  let pl : ℋ (Play ι) := ⟨S, P, T, u, f+g, fun t => data t u⟩
  have law : Ev (pl.Law k.val) := by
    evt [arena, out, solves]
    refine ⟨arena, solves, ?_, fun _ _ _ _ => rfl⟩
    intro t _ x hx
    exact (arena.wide.small.not_ge ((out.2 _).trans hx.le)).elim
  let r : ℋ (Run ι) := ⟨pl, c, τ, N⟩
  have h1 := payCost_ge.trans hx
  have hu' (s : ℋ ℝ) (hs : Ev (s ∈ T)) : YB k n B (data s u) :=
    (hu s hs).mono (by unfold B; price only [h1])
  have valid : Run.Valid r k n l tileCost W B := by
    refine ⟨pos, law, tr, budget, good, get T P (ad' _) W hw,
      Ev.all (fun _ _ => rfl), hu' (τ 0) ?_, ?_⟩
    · evt [right, tr.forward] with rt ht; exact ht.trans_eq rt
    intro s hs
    have hb : HB k (n-1) B (slice s f) :=
      (hf s hs _).mono (by unfold B; price only [h1])
    exact ⟨(hb.add (hg s hs B)).congr (Ev.all (map_add ..).symm),
      (hu' s hs).lower pos, (hu' s hs).modt⟩
  have dur : Ev (τ N - τ 0 = W * Real.log k.val) := by
    evt [right, left]
    rw [right, left, sub_sub_cancel]
  have tx : tileCost ≤ x := by unfold payCost at hx; price only [hx, tileCost_pos]
  obtain ⟨p, q, agree, band, error⟩ := valid.split tileCost_pos.le rate dur mild.core.gentle ad
    (tail rfl T P ad' W hw) h1 tx hy (f := f) (g := g) (a := b) (Ev.all rfl) hf hg
  refine ⟨p, q, ?_, band.mono le_rfl (by unfold B Lane.cost payCost; price only), error.mono hW⟩
  evt [right, agree]
  rw [← right]; exact agree

end Application

/-! ## Returning to real fields -/
variable {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def pairL (L : E →L[ℝ] F) : Data E →ₗ[ℝ] Data F :=
  (compL L).prodMap (compL L)

theorem data_map (L : E →L[ℝ] F) (t) (u : St E) :
    data t (compL L u) = pairL L (data t u) := by
  refine Prod.ext rfl ?_
  change slice t (SM.deriv 0 (compL L u)) = _
  rw [deriv_compL]
  rfl

theorem point_map (L : E →L[ℝ] F) (p : Data E) (x) :
    atPt x (pairL L p) = L.prodMap L (atPt x p) := rfl

theorem Agree.map {s : Setup ι} {t} {p q : Data E}
    (h : Agree s t a p q) (L : E →L[ℝ] F) :
    Agree s t a (pairL L p) (pairL L q) :=
  fun x hx => by rw [point_map, point_map, h x hx]

theorem Solves.map {s : Setup ι} {T} {G} {u f : St (ι → E)}
    (h : Solves s T G u f) (L : E →L[ℝ] F) :
    Solves s T G (compL (each L) u) (compL (each L) f) :=
  fun y hy ho => (each_op ..).symm.trans (congrArg _ (h y hy ho))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem YB.map {p : ℋ (Data E)} (h : YB k n b p) (L : E →L[ℝ] F) :
    YB k n b (pairL L p) :=
  yb (h.fst.compL L) (h.snd.compL L)

theorem data_bound_map {t : ℋ ℝ} {u : ℋ (St E)}
    (h : YB k n b (data t u)) (L : E →L[ℝ] F) :
    YB k n b (data t (compL L u)) :=
  (h.map L).congr (Ev.all (data_map ..).symm)

theorem FieldBd.map {u : ℋ (St E)} (h : FieldBd k n b u) (L : E →L[ℝ] F) :
    FieldBd k n b (compL L u) :=
  ⟨fun t => data_bound_map (u := u) (h.1 t) L, h.2.map L⟩

theorem SourceBd.map {u : ℋ (St E)} (h : SourceBd k n b u) (L : E →L[ℝ] F) :
    SourceBd k n b (compL L u) :=
  ⟨fun t => HB.compL (h.1 t) L, h.2.map L⟩

local notation "cx" => each (ι := ι) Complex.ofRealCLM
local notation "re" => each (ι := ι) Complex.reCLM

/-- A global real solution. -/
theorem real_solve {G : Medium ι} (h : IsWave G)
    (t : ℝ) (p : Data (ι → ℝ)) (f : St (ι → ℝ)) :
    ∃ w, data t w = p ∧ applyOp G w = f := by
  obtain ⟨hd, he⟩ := solve_spec h t (pairL cx p) (compL cx f)
  refine ⟨compL re (solve G t (pairL cx p, compL cx f)), ?_, ?_⟩
  · rw [data_map, hd]
    rfl
  · apply op_eq_iff.mp
    funext x; rw [← each_op, he]; rfl

variable {S : ℋ (Setup ι)} {l : Lane} {C W : ℝ}

private lemma pull {s : Setup ι} {t} {u : St (ι → ℝ)} {p : Datum ι}
    (h : Agree s t a (data t (compL cx u)) p) :
    Agree s t a (data t u) (pairL re p) := by
  rw [data_map] at h
  exact h.map re

private lemma push {s : Setup ι} {t} {u : St (ι → ℝ)} {p}
    (h : Agree s t a (data t u) p) :
    Agree s t a (data t (compL cx u)) (pairL cx p) := by
  rw [data_map]; exact h.map cx

theorem Improve.real (h : Improve ℂ k S n l C W) :
    Improve ℝ k S n l C W := by
  intro a t hd ho u f p b he hlo hp hi hb bounds
  obtain ⟨q, agree, bq⟩ := h a t hd ho (compL cx u) (compL cx f) (fun s => pairL cx (p s)) b
    (he.mono fun h => h.map _) (by
      evt [hlo]
      intro r hr x hx
      obtain ⟨e, g, z⟩ := hlo r hr x hx
      rw [point_map, e, compL_apply, g, data_map, point_map]
      exact ⟨rfl, rfl, fun h => by rw [z h]; rfl⟩)
    (hp.mono fun h s hs => push (h s hs)) (hi.mono fun h => push h)
    (YB.map hb cx) (by
      intro r hr
      obtain ⟨bf, bp, c, bm⟩ := bounds r hr
      exact ⟨HB.compL bf cx, YB.map bp cx, c, YB.map bm cx⟩)
  exact ⟨pairL re q, agree.mono fun h => pull h, YB.map bq re⟩

theorem Sharp.real {d : ℕ} {x : ℝ} (h : Sharp ℂ k S n d l C x) :
    Sharp ℝ k S n d l C x := by
  intro t G ad u f g b he hu hf hg
  obtain ⟨p, q, agree, hp, hq⟩ := h t G ad (compL cx u) (compL cx f) (compL cx g) b
    (by evt [he]; rw [← map_add]; exact he.map _)
    (fun r hr => data_bound_map (hu r hr) cx)
    (fun r hr m => HB.compL (hf r hr m) cx)
    (fun r hr a => HB.compL (hg r hr a) cx)
  refine ⟨pairL re p, pairL re q, ?_, fun m hm => YB.map (hp m hm) re,
    fun a => YB.map (hq a) re⟩
  evt [agree]
  rw [← map_add]
  exact pull agree

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma push_periodic {T : ℝ} {s : Setup ι} {u : St E}
    (h : Periodic T u ∧ Starts s u) (L : E →L[ℝ] F) :
    Periodic T (compL L u) ∧ Starts s (compL L u) :=
  ⟨fun y => congrArg L (h.1 y), fun y hy => by rw [compL_apply, h.2 y hy, map_zero]⟩

theorem Reduce.real {L A} (h : Reduce ℂ k S n C L A) :
    Reduce ℝ k S n C L A := by
  intro T ht G hG ad f pf bf
  obtain ⟨u, g, r, pu, pg, pr, he, hg, bu, bg, br⟩ := h T ht G hG ad (compL cx f)
    (pf.mono fun h => push_periodic h cx) (bf.map cx)
  refine ⟨compL re u, compL re g, compL re r,
    pu.mono (fun h => push_periodic h re),
    pg.mono (fun h => push_periodic h re),
    pr.mono (fun h => push_periodic h re), ?_, ?_,
    bu.map re, bg.map re, br.map re⟩
  · evt [he]
    intro y hy
    rw [← each_op, he y hy, map_add, map_add]
    rfl
  · evt [hg]
    intro y hy
    rw [compL_apply, hg y hy, map_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra
