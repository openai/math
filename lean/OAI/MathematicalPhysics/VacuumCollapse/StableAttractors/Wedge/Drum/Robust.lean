module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Stock
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Host -- retained for API users
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Displacement -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcTapeDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Barrier -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.SkewAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Chord -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthFocus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcXSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceChartJets -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSavings -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvLip -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI

-- internal

/-!
# Robustness of wedge guards

This file bridges the local shell/contact calculation and outflow.
We show that the guard hypotheses, once established e.g. on a
stationary geometry, are robust in the tests required for the various
iteration/perturbation arguments.

The difficulty is the degeneration at the axis; so one asks for
a particular kind of Taylor asymptotics there. We verify it with two segments (angular then
vertical), chosen to stay in the domain even on the wedge.
Then for the margin:

* The Taylor replica on a truly tiny patch near the axis is a SliceModel.
  Thus we have a strong saving relative to the dilator's contact
  Hamiltonian. For the actual matrix we absorb the allowed metric
  error as well. The dilation outflow gives the desired margin
  by design (lemma balance). This proves the graph guards outright
  near the axis, not by perturbation.
* "Tiny" here is relative to an arbitrary gauge. Away from that
  zone we transfer margins easily using null Hamiltonian continuity,
  when the perturbation is tiny compared to the gap. The two
  arguments need cover all cases, so it suffices to supply Taylor
  control in a region shrinking with the perturbation scale.

Finally (see `Guards.stability`) we specialize to stability statements for a fixed
good drum, including the cone criterion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum

set_option autoImplicit false
open scoped Accelerate

noncomputable section

open scoped Dominance Price

open Cyl Set Aug Filter Topology

-- begin internal

open Gauge

-- end internal

variable {c : Source.Config}

/-! ## Tests along segments -/

section
open scoped Entries
variable {D : ℋ Drum} {G : Gauge} {p : ℋ (X 4)} {m : ℋ (Mat 4)}

-- begin internal

section
variable {n : ℕ} {f : ℋ (X 3 → Mat 4)}

private def replica (n : ℕ) (f : X 3 → Mat 4) : X 3 → Mat 4 :=
  (tape n f focus).evalAt focus

private theorem rep_reg {g : X 3 → Mat 4} {k : ℕ∞} {a : X 3} :
    CAt k (replica n g) a :=
  Tape.cAt_evalAt _ _ _

private theorem rep_sym (h : G.Dom (tape n f focus) 1)
    {x : ℋ (X 3)} (d : G.Dom (x-focus) 1) {k : ℕ∞} :
    G.Sym k (replica n f) x 1 1 :=
  (h.sym_eval d).comp (f := fun z => z-focus)
    (Fits.id.sub (.const _))

end

private theorem in_cove (hd : Ev D.Sound)
    (hs : ¬ G.Dom (1 : ℋ ℝ) ‖D.rel p‖)
    (ht : G.Dom (1 : ℋ ℝ) D.tail) :
    Ev (p ∈ D.cove (20*D.tail)) := by
  have t : Ev (0 < D.tail) := hd.mono fun d => d.tail_pos
  have l : Ev (‖D.rel p‖ ≤ 20*D.tail) := by dominance
  evt [hd, l] with h a
  exact h.mem_cove (by price only [a, h.tail_small]) a

private def elbow (D : Drum) (p : X 4) := D.o + X.cons 0 (D.θ p)

private def Reach (D : Drum) (p y : X 4) :=
  ‖D.rel y‖ ≤ ‖D.rel p‖ ∧
  (p ∈ D.cove (20*D.tail) → y ∈ D.full ∧ (p ∈ D.wedge → y ∈ D.wedge))

private theorem path {D : Drum} {p : X 4}
    (h : D.Sound)
    (x : X 3) (hx : x ∈ segment ℝ focus (elbow D p) ∪ segment ℝ (elbow D p) (X.tail p)) :
    Reach D p (X.cons (p 0) x) := by
  have w : Weights D.b := h.weights
  have nn (hc : p ∈ D.cove (20*D.tail)) {θ : X 2} (l : rho D.b θ ≤ D.ρ p) :=
    h.hi_nonneg (l.trans (hc.1.trans (by price only [h.tail_small])))
  suffices ∃ v θ, X.cons (p 0) x = D.pt (p 0) v θ ∧ |v| ≤ |D.v p| ∧ ‖θ‖ ≤ ‖D.θ p‖ ∧
      rho D.b θ ≤ D.ρ p ∧ (p ∈ D.cove (20*D.tail) → p ∈ D.wedge → v ≤ D.hi θ) by
    obtain ⟨v, θ, e, vb, ab, r, l⟩ := this
    rw [e]
    refine ⟨?_, fun hc => ?_⟩
    · simpa only [norm_rel, v_pt, θ_pt] using max_le_max vb ab
    have q : D.pt (p 0) v θ ∈ D.cove (20*D.tail) :=
      ⟨by simpa using r.trans hc.1, by simpa using vb.trans hc.2⟩
    exact ⟨interior_subset (h.cove_full q),
      fun hw => (h.wedge_on_cove q).mpr (by simpa using l hc hw)⟩
  have mul {u : ℝ} (hu : u ∈ Icc 0 1) (z : ℝ) : |u*z| ≤ |z| := by
    rw [abs_mul, abs_of_nonneg hu.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hu.2
  rw [← h.center, segment_eq_image', segment_eq_image'] at hx
  rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  · have l : rho D.b (u • D.θ p) ≤ D.ρ p := w.rho_mono (fun i => mul hu _)
    refine ⟨0, _, ?_, by simp, ?_, l, fun hc _ => nn hc l⟩
    · unfold pt elbow; entries
    · simpa [norm_smul] using mul hu ‖D.θ p‖
  · refine ⟨u * D.v p, D.θ p, ?_, mul hu _, le_rfl, le_rfl, fun hc hw => ?_⟩
    · unfold pt elbow θ v rel; entries
    · exact (mul_le_mul_of_nonneg_left ((h.wedge_on_cove hc).mp hw) hu.1).trans
        (mul_le_of_le_one_left (nn hc le_rfl) hu.2)

-- Stock from samples on the path. Use the Taylor polynomial at focus;
-- Savings.move propagates high-order smallness of the remainder first
-- to the elbow and then to the endpoint.

private theorem path_stock {g : ℋ (X 3 → Mat 4)}
    (hd : Ev D.Sound) (hs : ¬ G.Dom (1 : ℋ ℝ) ‖D.rel p‖)
    (ha : Ev (skew c D.b g = 0))
    (hj : ∀ x : ℋ (X 3), Ev (Reach D p (X.cons (p 0) x)) → G.Sym (c.N+1 : ℕ) g x 1 1)
    (he : G.Dom (m - g (X.tail p)) (D.allowance c p)) :
    Stock G c D m p := by
  let x : ℋ (X 3) := elbow D p
  let r : ℋ ℝ := ‖D.rel p‖
  let path' := fun z : ℋ (X 3) => Ev (z ∈ segment ℝ focus x ∪ segment ℝ x (X.tail p))
  have reach : ∀ z : ℋ (X 3), path' z → G.Sym (c.N+1 : ℕ) g z 1 1 ∧ G.Dom (z-focus) r := by
    intro z s
    have t : Ev (Reach D p (X.cons (p 0) z)) := by
      evt [hd, s] with d r; exact path d z r
    refine ⟨hj z t, Dom.of_le ?_⟩
    evt [hd, t] with f a
    simpa [r, rel, f.center] using a.1
  have h := (reach focus (Ev.all (Or.inl (left_mem_segment ..)))).1
  have m₁ := (reach x (Ev.all (Or.inl (right_mem_segment ..)))).2
  have m₂ := (reach (X.tail p) (Ev.all (Or.inr (right_mem_segment ..)))).2
  let e : ℋ (X 3 → Mat 4) := fun z => g z - replica (c.N+1) g z
  have reg := h.uc (c.N+1) le_rfl
  have hold (z : ℋ (X 3)) (hz : path' z) : G.Sym (c.N+1 : ℕ) e z 1 1 :=
    (reach z hz).1.sub (rep_sym h.tape_dom ((reach z hz).2.trans
      (show G.Dom r 1 by unfold r; dominance only [hs])))
  have start : G.Savings (c.N+1 : ℕ) e focus 1 r := by
    apply Savings.tape_zero
    evt [reg] with i
    refine ⟨i.sub rep_reg, ?_⟩
    dsimp only [e]
    rw [tape_sub i rep_reg, replica, Tape.tape_evalAt (tape_symm i), sub_self]
  have mid := start.move m₁ fun z s => hold z (s.mono Or.inl)
  have cost : G.Dom (X.tail p-x) r := by simpa using m₂.sub m₁
  have last := mid.move cost fun z s => hold z (s.mono Or.inr)
  have t := (last (c.N+1) 0 (by simp)).val
  simp only [one_mul, e, r] at t
  refine ⟨g, by simpa using reg.and ha, h.tape_dom, (he.add (t.trans (.of_le ?_))).congr ?_⟩
  · evt [hd] with d
    unfold allowance
    have u : 0 ≤ D.ρ p := d.ρ_nonneg p
    rw [Real.norm_of_nonneg (by positivity)]
    exact (le_add_of_nonneg_right (by positivity)).trans (le_abs_self _)
  · evt [hd] with d
    rw [sub_add_sub_cancel, rel, d.center]
    rfl

-- end internal

/-- Stock via sampling only within the wedge. Here the test point is tiny, even
compared with tail thickness. Thus one may use axis segments for
comparison, first angular then vertical. We require jets only
at points as close or closer to the center. -/
public theorem wedge_stock {g : ℋ (X 3 → Mat 4)}
    (hd : Ev D.Sound)
    (hp : Ev (p ∈ D.wedge)) (hs : ¬ G.Dom (1 : ℋ ℝ) ‖D.rel p‖)
    (ht : G.Dom (1 : ℋ ℝ) D.tail)
    (ha : Ev (skew c D.b g = 0))
    (hj : ∀ x : ℋ (X 3), Ev (X.cons (p 0) x ∈ D.wedge) →
      Ev (dist x D.o ≤ ‖D.rel p‖) →
      G.Sym (c.N+1 : ℕ) g x 1 1)
    (he : G.Dom (m - g (X.tail p)) (D.allowance c p)) :
    Stock G c D m p := /-impl-/ by
  refine path_stock hd hs ha (fun x r => hj _ ?_ ?_) he
  · evt [hp, r, in_cove hd hs ht] with w r c
    exact (r.2 c).2 w
  · evt [r]; simpa [rel, dist_eq_norm] using r.1

/-- Around the centerline, no wedge membership or lower tail bound
needed if a smooth aligned extension fills the tube. -/
public theorem tube_stock {f : ℋ GField}
    (hd : Ev D.Sound) (hs : ¬ G.Dom (1 : ℋ ℝ) ‖D.rel p‖)
    (ha : Ev (skew c D.b (f ∘ X.cons (p 0)) = 0))
    (hj : ∀ z : ℋ (X 4), Ev (z ∈ tube 0.4) → G.Sym (c.N+1 : ℕ) f z 1 1) :
    Stock G c D (f p) p := /-impl-/ by
  refine path_stock hd hs ha (fun y r => (hj _ ?_).xslice) ?_
  · have sm : Ev (‖D.rel p‖ ≤ 0.04) := by
      dominance only [hs, show (0 : ℝ) < 0.04 by norm_num]
    evt [sm, r, hd] with s r d
    by_contra! h
    apply not_lt_of_ge (r.1.trans s)
    rw [rel, d.center]
    exact focus_far (le_trans (by norm_num : (0.33:ℝ) ≤ 0.4) (not_le.mp h).le)
  · simp only [Function.comp_apply, X.cons_tail, sub_self]
    exact Dom.zero

end

/-! ## Guard near axis -/

/-- Local margin for the graph guards. -/
@[expose] public def gapRate (b : Rates) := b.κ * barrierExp b / 2

public theorem Sound.gapRate_pos {D : Drum} (h : D.Sound) : 0 < gapRate D.b := /-impl-/ by
  have w : Weights D.b := h.weights
  exact div_pos (mul_pos h.κ_pos w.barrierExp_pos) (by norm_num)

section
variable {D : ℋ Drum} {G : Gauge} {p : ℋ (X 4)}
variable {m : ℋ (Mat 4)} {b : Rates}

/-- Lipschitz dependence of null Hamiltonian on the metric, including zero momentum. -/
public theorem ham_metric {n : ℋ (Mat 4)} {a : Mat 4}
    (hm : Cv m a) (hn : Cv n a) (ha : Temporal a) (q : ℋ (X 3)) :
    ordinary.Dom (Ray.ham m 0 q - Ray.ham n 0 q) (‖m-n‖ * ‖q‖) := /-impl-/ by
  obtain ⟨u, s⟩ : ∃ u : ℋ (X 3), Ev (‖u‖ = 1 ∧ q = ‖q‖ • u) := by
    suffices Ev (∃ u : X 3, ‖u‖ = 1 ∧ q = ‖q‖ • u) from Ev.exists_iff.mp this
    apply Ev.all
    intro
    by_cases h : q = 0
    · exact ⟨1, by simp [h]⟩
    · exact ⟨‖q‖⁻¹ • q, by simp [norm_smul, h]⟩
  obtain ⟨v, v1, hv⟩ := exists_cv_mem (isCompact_sphere (0 : X 3) 1)
    (x := u) (s.mono fun z => by simpa using z.1)
  have ne : v ≠ 0 := by rintro rfl; simp at v1
  have d : ordinary.Dom (Ray.ham m 0 u - Ray.ham n 0 u) ‖m-n‖ := by
    have r := Ray.ham_reg ha ((Ray.radicand_zero_pos ha).mpr ne)
    simpa [← dist_eq_norm, Prod.dist_eq] using!
      dom_post_cv (r.lower le_top) (hm.prodMk_nhds (cv_const.prodMk_nhds hv))
        (hn.prodMk_nhds (cv_const.prodMk_nhds hv))
  refine (d.mul (Dom.refl (a := (‖q‖ : ℋ ℝ)))).congr ?_
  evt [s] with e
  have scale (x : Mat 4) : Ray.ham x 0 q = ‖q‖ * Ray.ham x 0 u := by
    simpa only [← e.2, mul_zero] using Ray.ham_dil x 0 (norm_nonneg q) u
  rw [scale m, scale n, ← mul_sub, mul_comm]

-- begin internal

open Chord Source

-- A Taylor polynomial is itself a slice model on a tiny segment
-- (assuming only temporal *limit* at the test point).

private theorem replicaModel {f : ℋ Slice} {x : ℋ (X 3)}
    (reg : Ev (CAt (c.N+1 : ℕ) f focus)) (j : G.Dom (tape (c.N+1) f focus) 1)
    (ax : Ev (skew c b f = 0))
    (l : ¬ G.Dom (1 : ℋ ℝ) ‖x-focus‖) (t : AtTemp (replica (c.N+1) f x)) :
    SliceModel G c b x (replica (c.N+1) f) := by
  let F : ℋ Slice := replica (c.N+1) f
  obtain ⟨A, cv, ta⟩ := t
  change Cv (F x) A at cv
  have dx : G.Dom (x-focus) ‖x-focus‖ := Dom.self_norm
  have dz (z : ℋ (X 3)) (hz : Ev (z ∈ segment ℝ focus x)) :
      G.Dom (z-focus) ‖x-focus‖ := dx.mono_left (hz.mono norm_sub_le_of_mem_segment)
  have hold (z : ℋ (X 3)) (hz : Ev (z ∈ segment ℝ focus x)) :
      G.Sym ⊤ F z 1 1 := rep_sym j ((dz z hz).trans (by dominance only [l]))
  have val (y : ℋ (X 3)) (hy : Ev (y ∈ segment ℝ focus x)) : Cv (F y) A := by
    have d : G.Dom (y-x) ‖x-focus‖ := by simpa using (dz y hy).sub dx
    have e : G.Dom (F y-F x) (1 * ‖x-focus‖) := by
      refine drift_segment (fun z hz => ((hold z ?_).lower le_top).drift)
        (fun i => by simpa using d.clm (Axes.coord i))
      evt [hy, hz]
      exact (convex_segment (𝕜 := ℝ) focus x).segment_subset (right_mem_segment ..) hy hz
    have small : Cv (F y-F x) 0 := cv_zero_iff.mpr (by dominance only [e, l])
    simpa using small.add cv
  refine ⟨fun y hy => ⟨(hold y hy).lower le_top, A, val y hy, ta⟩, ?_⟩
  have pair : Cv (F focus, (0 : X 2)) (A, 0) :=
    (val focus (Ev.all (left_mem_segment ..))).prodMk_nhds cv_const
  have ct := pair.ev ((contact_reg ta 0).lower (le_top (a := ↑(c.N+1 : ℕ)))).ev_nat
  evt [ax, ct, reg] with e h i
  exact (skew_eq_tape' rep_reg (by simpa using i)
    (Tape.tape_evalAt (tape_symm i) focus) (by simpa [F] using h)).trans e

private def liftGap (D : Drum) (p : X 4) (w : ℝ) :=
  D.v p - barrier D.b w (D.θ p)

private def incline (D : Drum) (p : X 4) (w s : ℝ) :=
  w - (1 + barrierExp D.b) * D.ρ p ^ barrierExp D.b + s

private theorem tilt_eq {D : Drum} (h : D.Sound) (p : X 4) (w s : ℝ) (i : Fin 2) :
    D.tilt w s (D.θ p) i = -incline D p w s * pd i (rho D.b) (D.θ p) := by
  have wt : Weights D.b := h.weights
  have db := (wt.barrier_reg w).differentiable one_ne_zero (D.θ p)
  have dr := wt.rho_reg.differentiable one_ne_zero (D.θ p)
  rw [tilt, pd, fderiv_fun_add db (dr.const_mul s), fderiv_const_mul dr,
    wt.fderiv_barrier]
  simp [incline, pd, ρ]
  ring

private theorem balance {D : Drum} (h : D.Sound) (p : X 4) (w s : ℝ) :
    fiber (dilator D.b) (X.tail p, D.tilt w s (D.θ p)) + D.b.κ * s * D.ρ p =
    D.b.κ * (liftGap D p w + barrierExp D.b * D.ρ p ^ (1 + barrierExp D.b)) := by
  have wt : Weights D.b := h.weights
  have e := wt.euler_rho (D.θ p)
  rw [fderiv_eq_sum] at e
  have c (i) : D.b.b i = D.b.κ * αs D.b i := (mul_div_cancel₀ _ h.κ_pos.ne').symm
  simp only [fiber, dilator, dotProduct]
  rw [Fin.sum_univ_succ, ← h.center]
  simp only [Pi.mul_apply, X.cons_zero, X.cons_succ, tilt_eq h, c, one_mul]
  have l (i : Fin 2) : (p.tail - D.o) i.succ = D.θ p i := rfl
  simp only [l]
  simp only [Axes.coord_pi, Pi.mul_apply, smul_eq_mul] at e
  have a := congrArg ((-incline D p w s * D.b.κ) * ·) e
  have t : (∑ i, -incline D p w s * pd i (rho D.b) (D.θ p) *
        (D.b.κ * αs D.b i * D.θ p i)) =
      -incline D p w s * D.b.κ * rho D.b (D.θ p) := by
    rw [← a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [t, Real.rpow_add_of_nonneg (h.ρ_nonneg p) zero_le_one wt.barrierExp_pos.le, Real.rpow_one]
  unfold liftGap incline barrier ρ v rel
  ring

-- A single graph guard test and its context.

private def Guard (D : Drum) (δ : ℝ) (m : Mat 4) (p : X 4) (w s : ℝ) :=
  δ * (liftGap D p w + D.ρ p ^ (1 + barrierExp D.b)) ≤
    -Ray.ham m 0 (-X.cons 1 (D.tilt w s (D.θ p))) + D.b.κ * s * D.ρ p

private structure Span (c : Config) (b : Rates) (G : Gauge) (D : ℋ Drum) : Prop where
  drum : Ev D.Sound
  fixed : Ev (D.b = b)
  good : Source.Good c b
  width : G.Dom (D.upper-D.lower) 1

private structure Test (c : Config) (b : Rates) (G : Gauge) (D : ℋ Drum) (p : ℋ (X 4))
    (w s : ℋ ℝ) : Prop extends Span c b G D where
  patch : Ev (‖D.rel p‖ ≤ D.patch)
  val : Ev (w ∈ Icc D.lower D.upper)
  spread : Ev (|s| ≤ steep * (D.upper-D.lower))

private theorem Span.check (h : Span c b G D) {δ : ℋ ℝ}
    (test : ∀ w s : ℋ ℝ, Test c b G D p w s → Ev (0 ≤ liftGap D p w) → Ev (Guard D δ m p w s)) :
    Ev (D.GraphGuard δ m p) := by
  simp only [GraphGuard, Ev.forall_iff, Ev.imp_iff]
  exact fun l w v s a g => test w s ⟨h, l, v, a⟩ g

namespace Test
variable {w s : ℋ ℝ} (h : Test c b G D p w s)

-- The stage (X.tail p, P) sits in a phase box at scale d, with covector q.
-- Aim for positive multiple of due (Guard left side); R is the smaller
-- error allowed on replacing metric Hamiltonian by dilation.

local notation "d" => (|D.v p| + D.ρ p)
local notation "P" => D.tilt w s (D.θ p)
local notation "q" => -X.cons 1 P
local notation "R" => d ^ (1 + 0.3 * αs b 0)
local notation "due" => (liftGap D p w + D.ρ p ^ (1 + barrierExp b))

include h

private theorem base : Ev (0 ≤ D.ρ p) ∧ G.Dom (D.ρ p) 1 ∧ G.Dom (D.v p) 1 ∧
    0 < αs b 0 ∧ αs b 0 < 0.01 ∧ barrierExp b = αs b 0/10 := by
  refine ⟨h.drum.mono (fun z => z.ρ_nonneg _), Dom.of_le ?_, Dom.of_le ?_,
    (h.good.weights 0).1, (h.good.weights 0).2, rfl⟩
  · evt [h.drum, h.patch] with u l
    rw [Real.norm_of_nonneg (u.ρ_nonneg p), abs_one]
    exact (u.patch_ρ ((rel_θ D p).trans l)).le
  · evt [h.drum, h.patch] with u l
    simpa using (rel_v D p).trans (l.trans (u.patch_small.le.trans (by norm_num : (0.01 : ℝ) ≤ 1)))

private theorem band : Band c b G d := by
  refine ⟨h.good, ?_, by dominance only [h.base]⟩
  evt [h.base.1] with z
  exact add_nonneg (abs_nonneg _) z

private theorem spatial (j : Fin 3) : G.Dom (D.rel p j) (d ^ wt b j) := by
  induction j using Fin.cases with
  | zero =>
    change G.Dom (D.v p) _
    simp only [wt_zero]
    dominance only [h.base]
  | succ i =>
    rw [wt_succ]
    have t : G.Dom (D.θ p i) (D.ρ p ^ αs b i) := by
      apply Dom.of_le
      evt [h.fixed] with u
      simp only [ρ, u]
      exact (h.good.weights.coord_le _ _).trans (le_abs_self _)
    exact t.trans (by dominance only [h.base, h.band.more i])

private theorem controls : G.Dom w 1 ∧ G.Dom s 1 := by
  constructor
  · apply h.width.mono_left
    evt [h.drum, h.val] with u l
    price only [u.upper, u.lower, l.1, l.2]
  · exact (h.width.const_mul steep).mono_left (h.spread.mono fun z => z.trans (le_abs_self _))

private theorem raised : G.Dom (D.ρ p ^ barrierExp D.b) 1 := by
  have f : G.Dom (D.ρ p ^ barrierExp b) 1 := by dominance only [h.base]
  exact f.congr (h.fixed.mono fun z => by rw [z])

private theorem momentum (i : Fin 2) : G.Dom (P i) (d ^ (1 - αs b i)) := by
  have f : G.Dom (-incline D p w s) 1 := by
    have t : G.Dom (1+barrierExp D.b) 1 :=
      (Dom.const (1+barrierExp b)).congr (h.fixed.mono fun z => by rw [z])
    exact (h.controls.1.sub (by simpa using t.mul_real h.raised) |>.add h.controls.2).neg
  have t : G.Dom (pd i (rho D.b) (D.θ p)) (D.ρ p ^ (1 - αs b i)) := by
    obtain ⟨C, pos, l⟩ := h.good.weights.pd_rho_le
    refine Dom.of_const (C := C) ?_
    evt [h.fixed] with z
    simp only [ρ, z]
    exact (l _ _).trans (mul_le_mul_of_nonneg_left (le_abs_self _) pos.le)
  exact ((f.mul_real t).congr (h.drum.mono fun u => (tilt_eq u p w s i).symm)).trans
    (by dominance only [h.base, h.band.more i])

private theorem stageRange : phaseRange (scalar G) c b d (fun _ => (X.tail p, P)) := by
  refine Band.phase h.band (fun i => Sym.const ?_) (fun i => Sym.const (h.momentum i))
  exact (h.spatial i).congr (h.drum.mono fun u => by rw [rel, u.center]; rfl)

private theorem radius : G.Dom ‖D.rel p‖ (d ^ αs b 0) :=
  (h.stageRange.sym.fst.val.congr
    (h.drum.mono fun u => by rw [rel, u.center]; rfl)).norm

private theorem q_small : G.Dom q 1 := by
  have pay : G.Dom P 1 := h.stageRange.bounded.snd.val
  apply Dom.of_norm
  simp only [norm_neg, X.norm_cons, norm_one]
  dominance only [pay]

private theorem tiny_d (l : ¬ G.Dom (1 : ℋ ℝ) ‖D.rel p‖) : ¬ G.Dom (1 : ℋ ℝ) d := by
  have ri : Ev (D.ρ p ≤ ‖D.rel p‖) := by
    evt [h.patch, h.drum] with s u; exact u.ρ_le_rel (by price only [s, u.patch_small])
  simp only [norm_rel] at l ri
  dominance only [l, h.base, ri]

private theorem power : G.Dom (‖D.rel p‖ ^ (c.N+1)) R := by
  dominance! only [h.base, h.band.order, h.radius]

private theorem pay : G.Dom (D.allowance c p) R := by
  unfold allowance
  refine Dom.add h.power (Dom.refl.congr ?_)
  exact h.fixed.mono fun z => by rw [z]

variable (high : Ev (0 ≤ liftGap D p w))
include high

private theorem debt : G.Dom (d ^ (1+barrierExp b)) due := by
  have t : G.Dom (barrier D.b w (D.θ p)) (D.ρ p) := by
    simpa [barrier, ρ] using (h.controls.1.sub h.raised).mul_left (D.ρ p)
  have eq : Ev (D.v p = liftGap D p w + barrier D.b w (D.θ p)) := Ev.all (by simp [liftGap])
  dominance only [eq, t, h.base, high]

private theorem residual (l : ¬ G.Dom (1 : ℋ ℝ) ‖D.rel p‖) (t : AtTemp m) (j : Supply G c D m p) :
    G.Dom (-Ray.ham m 0 q - fiber (dilator b) (X.tail p, P)) R := by
  obtain ⟨f, ax, samp, err⟩ := j l (by
    evt [h.val, h.drum, high] with v u k
    exact (Weights.barrier_mono u.weights _ v.1).trans (sub_nonneg.mp k))
  let F : ℋ (X 3 → Mat 4) := replica (c.N+1) f
  let n : ℋ (Mat 4) := F (X.tail p)
  have err' : G.Dom (m - n) R := (err.trans h.pay).congr (by
    evt [h.drum] with u
    rw [rel, u.center]
    rfl)
  have diff : Cv (m-n) 0 := cv_zero_iff.mpr (by dominance only [h.base, h.tiny_d l, err'])
  have tx : ¬ G.Dom (1 : ℋ ℝ) ‖X.tail p-focus‖ := fun z =>
    l (z.congr_right (h.drum.mono fun u => by rw [rel, u.center]))
  obtain ⟨A, cm, tA⟩ := t
  have cn : Cv n A := by simpa using cm.sub diff
  have ax' : Ev (skew c b f = 0) := by
    evt [ax, h.fixed] with u z
    rw [← z]
    exact u.2
  have model := replicaModel (by simpa using (Ev.and_iff.mp ax).1) samp ax' tx ⟨A, cn, tA⟩
  have del : G.Dom (Ray.ham n 0 q - Ray.ham m 0 q) R := by
    exact ((ham_metric cm cn tA q).of_ordinary.trans
      (by dominance only [err', h.q_small])).neg.congr (Ev.all (neg_sub ..))
  have cover : G.Dom (d * d ^ shellGain b) R := by
    unfold shellGain
    dominance! only [h.base]
  refine (del.add ((model.value h.stageRange).trans cover)).congr (Ev.all ?_)
  intro
  change _ + (-Ray.ham n 0 q - _) = _
  ring

private theorem near (l : ¬ G.Dom (1 : ℋ ℝ) ‖D.rel p‖) (t : AtTemp m) (j : Supply G c D m p) :
    Ev (Guard D (gapRate b) m p w s) := by
  have pos := h.good.pos
  have exp : 0 < barrierExp b ∧ barrierExp b < 1 := by price only [h.base.2.2.2]
  have u : Ev (|-Ray.ham m 0 q - fiber (dilator b) (X.tail p, P)| ≤ gapRate b * due) := by
    have rate : 0 < gapRate b := div_pos (mul_pos pos exp.1) (by norm_num)
    dominance only [h.base, high, h.debt high, h.tiny_d l, h.residual high l t j, rate]
  evt [h.drum, high, h.fixed, u] with drum hh z hh'
  unfold Guard gapRate
  rw [z]
  have eq := balance drum p w s
  rw [z] at eq
  unfold gapRate at hh'
  price only [eq, pos, exp, hh, hh']

private theorem far {n : ℋ (Mat 4)} {A : Mat 4} {δ : ℋ ℝ}
    (cm : Cv m A) (cn : Cv n A) (t : Temporal A)
    (pos : Ev (0 < δ)) (err : ¬ G.Dom (δ * ‖D.rel p‖ ^ (c.N+1)) ‖m-n‖)
    (guard : Ev (D.GraphGuard δ n p)) :
    Ev (Guard D (δ/2) m p w s) := by
  have step : Ev (|Ray.ham m 0 q - Ray.ham n 0 q| ≤ δ/2 * due) := by
    have pay : G.Dom R (d ^ (1+barrierExp b)) := by dominance only [h.base]
    have owed := h.power.trans (pay.trans (h.debt high))
    dominance only [ham_metric cm cn t q, h.base.1, high, h.q_small, owed, pos, err]
  evt [step, guard, h.patch, h.val, h.spread, high, h.fixed] with u gg pch v sp lft z
  have k : Guard D δ n p w s := gg pch w v s sp lft
  rw [← z] at u
  unfold Guard at k ⊢
  price only [k, u]

end Test

-- end internal

/-- Graph guard when distance is tiny relative to gauge.
This estimate makes wedge outflow stable even though it always
degenerates at the axis. -/
public theorem graphGuard_local
    (hd : Ev D.Sound) (hb : Ev (D.b = b)) (hc : Source.Good c b)
    (hw : G.Dom (D.upper-D.lower) 1)
    (hs : ¬ G.Dom (1 : ℋ ℝ) ‖D.rel p‖)
    (ht : Ev (Temporal m)) (ho : ordinary.Dom (temporalSize m) 1)
    (hg : Supply G c D m p) :
    Ev (D.GraphGuard (gapRate b) m p) := /-impl-/ by
  have span : Span c b G D := ⟨hd, hb, hc, hw⟩
  exact span.check fun _ _ h hi => h.near hi hs (.of_size ht ho) hg

/-- Flatness counterpart: graph tilt tends to zero even in spacetime
with bounded motion rate (time term factors as rate × s × ρ). -/
public theorem flat_local
    (hd : Ev D.Sound) (hb : Ev (D.b = b)) (hc : Source.Good c b)
    (hw : G.Dom (D.upper-D.lower) 1)
    (hs : ¬ G.Dom (1 : ℋ ℝ) ‖D.rel p‖)
    (patch : Ev (‖D.rel p‖ ≤ D.patch))
    {w s k : ℋ ℝ} (val : Ev (w ∈ Icc D.lower D.upper))
    (spread : Ev (|s| ≤ steep * (D.upper-D.lower)))
    (vel : G.Dom k 1) :
    Cv (k*s*D.ρ p) 0 ∧ Cv (D.tilt w s (D.θ p)) 0 := /-impl-/ by
  have h : Test c b G D p w s := ⟨⟨hd, hb, hc, hw⟩, patch, val, spread⟩
  refine ⟨cv_zero_iff.mpr ?_, tendsto_pi_nhds.mpr fun i => cv_zero_iff.mpr ?_⟩
  · dominance only [h.base, h.tiny_d hs, h.controls, vel]
  · dominance only [h.base, h.tiny_d hs, h.momentum i, h.band.more i]

public theorem GraphGuard.weaken {D : Drum} {m : Mat 4} {p : X 4} {δ ε : ℝ}
    (h : D.Sound) (hg : D.GraphGuard δ m p) (he : ε ≤ δ) :
    D.GraphGuard ε m p := /-impl-/ by
  intro a w hw s hs g g0
  exact (mul_le_mul_of_nonneg_right he
    (add_nonneg g0 (Real.rpow_nonneg (h.ρ_nonneg p) _))).trans (hg a w hw s hs g0)

/-- Radial perturbation (no drum needed). -/
public theorem radial_move {n : ℋ (Mat 4)} {a : Mat 4} {δ : ℋ ℝ} {f : ℋ (X 4 → ℝ)}
    (cm : Cv m a) (cn : Cv n a) (ta : Temporal a)
    (hr : G.Dom (fderiv ℝ f p) 1) (hs : Ev (0 < δ))
    (he : ¬ G.Dom δ ‖m-n‖) :
    Ev (Temporal m → Temporal n →
      (∀ v : X 4, v 0 = 1 → Future n dtCov v → δ ≤ fderiv ℝ f p v) →
      ∀ v : X 4, v 0 = 1 → Future m dtCov v → δ/2 ≤ fderiv ℝ f p v) := /-impl-/ by
  let q : ℋ (X 3) := -X.tail (ER.grad4 f p)
  have t : G.Dom q 1 := by
    refine Dom.neg (Dom.pi fun i => ?_)
    have := hr.eval (Dom.const (StableAttractors.axis (X 4) i.succ))
    simp only [mul_one] at this
    exact this
  have step : Ev (|Ray.ham m 0 q - Ray.ham n 0 q| ≤ δ/2) := by
    dominance only [ham_metric cm cn ta q, t, he, hs]
  evt [step] with l
  intro tm tn
  rw [speed_iff tm, speed_iff tn]
  dsimp [q] at l
  intro h
  price only [h, l]

/-- Pointwise transfer from nearby matrix n to m. Need metric error
tiny both absolutely and relative to the guard margin δ; and the
`Supply` condition on m at points very close to the axis, on the
scale where distance^(N+1) is at most the relative error. The fixed
drum results discharge these assumptions. -/
public theorem guardsAt_perturb {n : ℋ (Mat 4)} {δ : ℋ ℝ}
    (hd : Ev D.Sound) (hb : Ev (D.b = b)) (hc : Source.Good c b)
    (hw : G.Dom (D.upper-D.lower) 1)
    (hr : G.Dom (fderiv ℝ D.r p) 1)
    (hs : Ev (0 < δ)) (herr : ¬ G.Dom δ ‖m-n‖)
    (hn : Ev (D.GuardsAt δ n p)) (ho : ordinary.Dom (temporalSize n) 1)
    (hm : Ev m.Symm) (he : ¬ G.Dom (1 : ℋ ℝ) ‖m-n‖)
    (hg : G.Dom (δ * ‖D.rel p‖ ^ (c.N+1)) ‖m-n‖ → Supply G c D m p) :
    Ev (D.GuardsAt (min (gapRate b) (δ/2)) m p) := /-impl-/ by
  have span : Span c b G D := ⟨hd, hb, hc, hw⟩
  obtain ⟨a, cn, t⟩ := AtTemp.of_size (hn.mono fun z => z.temporal) ho
  have d : Cv (m-n) 0 := cv_zero_iff.mpr fun z => he z.of_ordinary
  have cm : Cv m a := by simpa using d.add cn
  have tm := Ev.imp_iff.mp (cm.ev t.eventually) hm
  have graph : Ev (D.GraphGuard (min (gapRate b) (δ/2)) m p) := by
    by_cases l : G.Dom (δ * ‖D.rel p‖ ^ (c.N+1)) ‖m-n‖
    · have tiny : ¬ G.Dom (1 : ℋ ℝ) ‖D.rel p‖ := fun u =>
        herr ((show G.Dom δ _ by dominance only [u]).trans l)
      have f := span.check fun _ _ h hi => h.near hi tiny ⟨_, cm, t⟩ (hg l)
      evt [hd, f] with u v; exact v.weaken u (min_le_left ..)
    · have f := span.check fun _ _ h hi =>
        h.far hi cm cn t hs l (hn.mono fun z => z.graphs)
      evt [hd, f] with u v; exact v.weaken u (min_le_right ..)
  evt [tm, hn, graph, radial_move cm cn t hr hs herr] with u v g r
  exact ⟨u, fun h _ vi vf =>
    (min_le_right ..).trans (r u v.temporal (v.radial h) _ vi vf), g⟩

end

/-! ## Fixed drum -/

variable {D : Drum} {L : ℝ} {B : GField} {s : Set (X 4)}

-- begin internal

private theorem zone (h : D.Sound) (hL : 0 < L) (hr : Periodic D.r L)
    (hs : s = D.full ∨ s = D.wedge) :
    s ⊆ tube 1 ∧ PeriodCompact L s := by
  have dom : D.DrumSet s := by
    rcases hs with rfl | rfl
    · exact .full
    · exact .wedge
  have sub : s ⊆ tube 1 := fun _ hx => (dom.subset_full hx).1
  refine ⟨sub, (PeriodCompact.tube hL 1).subset sub (h.closed dom) fun x => ?_⟩
  rcases hs with rfl | rfl
  · simp [full, tube_mem, rad, hr x]
  · exact propext (wedge_echo _ _ hr)

-- end internal

/-- Guards on all aligned slice fields with jets close to B's. -/
public abbrev SliceSafe (D : Drum) (c : Source.Config) (B : GField)
    (s : Set (X 4)) (ε δ : ℝ) : Prop :=
  ∀ (t : ℝ) (g : X 3 → Mat 4),
    COn (c.N+1) g (X.cons t ⁻¹' s) →
    skew c D.b g = 0 →
    (∀ y, X.cons t y ∈ s →
      (g y).Symm ∧ dist (tape (c.N+1) g y)
        (tape (c.N+1) (B ∘ X.cons t) y) ≤ ε) →
    ∀ y, X.cons t y ∈ s → D.GuardsAt δ (g y) (X.cons t y)

public abbrev SliceStable (D : Drum) (c : Source.Config) (B : GField)
    (s : Set (X 4)) : Prop :=
  ∃ ε > 0, SliceSafe D c B s ε ε

/-- Stability with an error scale τ on a fixed guard background.
Slice tests pass if aligned, within τ in jets of M which has values
τ-close to B, and M has unit symbol bounds. Those bounds are needed
only near the axis where radius^(N+1) fits the error scale.
All estimates here use any common gauge; the resulting margin can
be taken standard (not just non-small in that gauge). -/
public theorem Guards.stability
    (h : D.Sound) (hc : Source.Good c D.b)
    (hL : 0 < L) (hD : Periodic D.r L)
    (hg : D.Guards B s)
    (hs : s = D.full ∨ s = D.wedge)
    (hB : ContinuousOn B s) (he : Periodic B L)
    {G : Gauge} {τ : ℋ ℝ} (ht : ¬ G.Dom (1 : ℋ ℝ) τ)
    {M : ℋ GField}
    (herr : ∀ p : ℋ (X 4), Ev (p ∈ s) → G.Dom (M p - B p) τ)
    (hm : ∀ p : ℋ (X 4), Ev (p ∈ s) → G.Dom (‖D.rel p‖ ^ (c.N+1)) τ →
      G.Sym (c.N+1 : ℕ) M p 1 1) :
    ∃ δ > 0, Ev (D.SliceSafe c M s τ δ) := /-impl-/ by
  obtain ⟨sub, komp⟩ := zone h hL hD hs
  obtain ⟨δ, pos, guard⟩ := hg
  refine ⟨min (gapRate D.b) (δ/2), lt_min h.gapRate_pos (by positivity), ?_⟩
  simp only [SliceSafe, Ev.forall_iff, Ev.imp_iff]
  intro t g reg ax close x hx
  have err (y : ℋ (X 3)) (hy : Ev (X.cons t y ∈ s)) :
      G.Dom (tape (c.N+1) g y - tape (c.N+1) (M ∘ X.cons t) y) τ :=
    .of_le ((close y hy).mono fun z => z.2.trans (le_abs_self _))
  have val : G.Dom (g x - M (X.cons t x)) τ := by
    apply (err x hx).mono_left
    evt []
    exact norm_le_pi_norm (tape (c.N+1) g x - tape (c.N+1) (M ∘ X.cons t) x) ⟨[], by simp⟩
  have gap : G.Dom (g x - B (X.cons t x)) τ := by simpa using val.add (herr _ hx)
  -- Perturb at this slice point.
  refine guardsAt_perturb (G := G) (Ev.all h) (Ev.all rfl) hc (Dom.const _) ?_
    (Ev.all pos) (by dominance only [ht, gap, pos]) (hx.mono (fun z => guard _ z)) ?_
    ((close x hx).mono (·.1)) (by dominance only [ht, gap]) ?_
  · exact (hD.sym_tube hL h.reg (hx.mono fun z => sub z)).drift.d1_one le_rfl
  · obtain ⟨_, ⟨y, hy, rfl⟩, cv⟩ :=
      exists_cv_mem (komp.image he hB) (hx.mono fun z => mem_image_of_mem B z)
    exact Cv.dom ((guard y hy).temporal.temporalSize_cont.tendsto.comp cv)
  -- Supply within perturbation scale: along the short path, slice jets
  -- are controlled because M's are.
  intro window tiny _
  refine path_stock (Ev.all h) tiny ax ?_ ?_
  · intro y hy
    simp only [X.cons_zero] at hy
    have mem : Ev (X.cons t y ∈ s) := by
      have cv := in_cove (Ev.all h) tiny (by dominance only [h.tail_pos])
      evt [hy, cv, hx] with i j k
      rcases hs with rfl | rfl
      · exact (i.2 j).1
      · exact (i.2 j).2 k
    refine Sym.of_tape_dom ?_ ?_
    · evt [mem, reg] with i j; simpa using j y i
    · have m := hm _ mem (by dominance only [hy.mono (·.1), window, gap, pos])
      simpa using ((err y mem).trans (by dominance only [ht])).add m.xslice.tape_dom
  · simp only [X.tail_cons, sub_self]
    exact Dom.zero

-- begin internal

private theorem either_stable (hs : s = D.full ∨ s = D.wedge)
    (h : D.Sound) (hc : Source.Good c D.b)
    (hL : 0 < L) (hD : Periodic D.r L)
    (hg : D.Guards B s)
    (hB : COn (c.N+1) B s) (he : Periodic B L) :
    D.SliceStable c B s := by
  obtain ⟨ε, cv, p⟩ := exists_pos_cv_zero
  have tiny : ¬ ordinary.Dom (1 : ℋ ℝ) ε := by dominance only [cv_zero_iff.mp cv]
  have k := (zone h hL hD hs).2
  obtain ⟨δ, pos, safe⟩ := hg.stability h hc hL hD hs hB.continuousOn he
    (M := B) tiny (fun _ _ => by simp only [sub_self]; exact Dom.zero)
    (fun _ hx _ => by simpa using k.sym (G := ordinary) he hB hx)
  apply Ev.const_iff.mp
  have e : Ev (ε ≤ δ) := by dominance only [tiny, pos]
  evt [safe, p, e] with g p e
  exact ⟨ε, p, fun t f r a c y m => (g t f r a c y m).weaken h e⟩

-- end internal

/-- Openness in aligned slice jets. -/
public theorem Guards.stable
    (h : D.Sound) (hc : Source.Good c D.b)
    (hL : 0 < L) (hD : Periodic D.r L)
    (hg : D.Guards B D.wedge)
    (hB : COn (c.N+1) B D.wedge) (he : Periodic B L) :
    D.SliceStable c B D.wedge := /-impl-/
  either_stable (.inr rfl) h hc hL hD hg hB he

public theorem Guards.stable_full
    (h : D.Sound) (hc : Source.Good c D.b)
    (hL : 0 < L) (hD : Periodic D.r L)
    (hg : D.Guards B D.full)
    (hB : COn (c.N+1) B D.full) (he : Periodic B L) :
    D.SliceStable c B D.full := /-impl-/
  either_stable (.inl rfl) h hc hL hD hg hB he

/-! ## Stability of cones in lab coordinates -/

open Source

public theorem chartCv {z : ℋ (ℝ → Pose c)} {z₀ : ℝ → Pose c}
    {x : ℋ (X 4)} {x₀ : X 4} {k : ℕ∞}
    (hz : CvJet k z (x 0) z₀ (x₀ 0)) (hx : Cv x x₀) (hv : (z₀ (x₀ 0)).Valid) :
    CvJet k (chart z) x (chart z₀) x₀ ∧ CvJet k (unchart z) x (unchart z₀) x₀ := /-impl-/
  chart_cv hz hx hv

-- begin internal
-- Displacements small in C¹ transfer the cone condition:
-- a difference quotient of g perturbs w by little.

private theorem transfer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ ε : ℝ} {s : Set E} {x v : E}
    (h : InwardAt s x v δ) (hv : ‖v‖ ≤ 1)
    (p : 0 < ε) (l : ε ≤ 1/4) (m : ε ≤ δ/8)
    {g : E → E} (reg : Differentiable ℝ g)
    (small : ∀ z, ‖g z‖ ≤ δ/8 ∧ ‖fderiv ℝ g z‖ ≤ δ/8) :
    InwardAt ((fun y => y + g y) ⁻¹' s) x v ε := by
  apply InwardAt.of_mem (show ε < 2*ε by price only [p])
  intro y hy d w a t ht
  have shift {z b e : E} (a : dist z b < 2*ε) (s : ‖e‖ ≤ δ/8 * 2) : dist (z + e) b ≤ δ := by
    apply (dist_triangle _ z _).trans
    rw [dist_eq_norm (z + _), add_sub_cancel_left]
    price only [a, s, p, m]
  have dy := shift d ((small y).1.trans (by price only [p, m]))
  have nw : ‖w‖ ≤ 2 := by price only [norm_sub_norm_le w v, dist_eq_norm w v, hv, a, l]
  let r := t⁻¹ • (g (y+t • w) - g y)
  have eq : t • r = g (y+t • w) - g y := smul_inv_smul₀ ht.1.ne' _
  have nr : ‖r‖ ≤ δ/8 * ‖w‖ := by
    rw [← mul_le_mul_iff_right₀ ht.1, ← Real.norm_of_nonneg ht.1.le, ← norm_smul,
      eq, mul_left_comm, ← norm_smul]
    simpa using (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => reg z) (fun z _ => (small z).2) (mem_univ y) (mem_univ (y+t • w))
  have du := shift a (nr.trans (mul_le_mul_of_nonneg_left nw (p.le.trans m)))
  have j := interior_subset (h _ (subset_closure (show y + g y ∈ s from hy)) dy _ du t
    ⟨ht.1, by price only [ht.2, p, m]⟩)
  rw [smul_add, eq, add_add_add_comm, add_sub_cancel] at j
  exact j

-- Chart-change displacement; adding it to the identity gives
-- chart z ∘ unchart y if y is valid.

private def disp (z y : ℝ → Pose c) :=
  (chart z - chart y) ∘ unchart y

-- Control even far from focus, by the symbolic displacement estimate.

private theorem disp_small {z : ℝ → Pose c} {y : ℋ (ℝ → Pose c)}
    {x : ℋ (X 4)} {u : ℝ} {r : ℝ} (hr : 0 < r) (hv : (z u).Valid)
    (a : CvJet 1 y (x 0) z u) (b : CvJet 1 z (x 0) z u) :
    Ev (DifferentiableAt ℝ (disp z y) x ∧ ‖disp z y x‖ ≤ r ∧
      ‖fderiv ℝ (disp z y) x‖ ≤ r) := by
  -- Small scale from the tape of the difference at this time.
  let ε : ℋ ℝ := ‖tape 1 (z - y) (x 0)‖
  have cv : CvJet 1 (z - y) (x 0) (fun _ => 0) u := by simpa using! b.sub a
  have tiny : Cv ε 0 := by simpa [ε, tape_zero] using cv.tape_lim.norm
  have d : ordinary.Sym 1 (z - y) (x 0) 1 ε :=
    sym_iff_tape_dom.mpr ⟨cv.uc 1 le_rfl, Dom.self_norm⟩
  have az := b.val.safe (G := ordinary) hv.eventually
  have ay := a.val.safe (G := ordinary) hv.eventually
  have g : ordinary.Sym 1 (chart z - chart y) (unchart y x) 1 ε :=
    ChartWay.fwd.unit_diff b.sym az a.sym ay d
  have m : ordinary.Sym 1 (disp z y) x 1 ε := g.comp (chart_drift a.sym ay).2.fits_one
  refine Ev.and (m.uc.diff le_rfl) (Ev.and ?_ ?_)
  · exact (m.val.norm.cv_zero tiny).ev (ge_mem_nhds hr)
  · exact ((m.drift.d1_one le_rfl).norm.cv_zero tiny).ev (ge_mem_nhds hr)

-- end internal

/-- Stability of lab cones for poses converging locally with first derivatives,
at fixed period. -/
public theorem InwardImage.stable_cv
    {z : ℝ → Source.Pose c} {y : ℋ (ℝ → Source.Pose c)}
    (hv : ∀ t, (z t).Valid) (hL : 0 < L) (he : Function.Periodic z L)
    (hi : ∃ δ > 0, D.InwardImage (Source.chart z) δ)
    (py : Ev (Function.Periodic y L))
    (hc : ∀ (t : ℋ ℝ) (u : ℝ), Cv t u → CvJet 1 y t z u) :
    ∃ δ > 0, Ev (D.InwardImage (Source.chart y) δ) := /-impl-/ by
  obtain ⟨δ, pδ, hi⟩ := hi
  let r := δ/8
  have pr : 0 < r := div_pos pδ (by norm_num)
  let ε := min (1/4) r
  have pe : 0 < ε := lt_min (by norm_num) pr
  -- Get chart changes close to identity uniformly in value
  -- and first derivative, using fixed period.
  have cv (t : ℋ ℝ) : ∃ u, CvJet 1 y t z u ∧ CvJet 1 z t z u := by
    obtain ⟨n, u, cu⟩ := exists_cv_mod t hL
    have j := hc _ _ cu
    exact ⟨u, j.roll_period (by evt [py]; simpa using py.zsmul n),
      (CvJet.fixed j.reg cu).roll_period (by evt []; simpa using he.zsmul n)⟩
  have val : Ev (∀ t, (y t).Valid) := Ev.forall_iff.mpr fun t =>
    (cv t).choose_spec.1.val.ev (hv _).eventually
  have small : Ev (∀ x, DifferentiableAt ℝ (disp z y) x ∧ ‖disp z y x‖ ≤ r ∧
      ‖fderiv ℝ (disp z y) x‖ ≤ r) := Ev.forall_iff.mpr fun x => by
    obtain ⟨_, a, b⟩ := cv (x 0)
    exact disp_small pr (hv _) a b
  refine ⟨ε, pe, ?_⟩
  evt [val, small]
  intro x
  obtain ⟨v, n, inv⟩ := hi x
  refine ⟨v, n, fun t s hs => ?_⟩
  have eq : chart y '' s = (fun q => q + disp z y q) ⁻¹' (chart z '' s) := by
    have left : Function.LeftInverse (unchart z) (chart z) := fun _ => unchart_chart (hv _)
    rw [show (fun q => q + disp z y q) = chart z ∘ unchart y from funext fun _ => by
      simp [disp, chart_unchart (val _)], preimage_comp, preimage_image_eq _ left.injective]
    exact congrFun (image_eq_preimage_of_inverse
      (fun _ => unchart_chart (val _)) (fun _ => chart_unchart (val _))) _
  rw [eq]
  exact transfer (inv t s hs) (by simpa [X.norm_cons]) pe (min_le_left ..) (min_le_right ..)
    (fun q => (small q).1) (fun q => (small q).2)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum
