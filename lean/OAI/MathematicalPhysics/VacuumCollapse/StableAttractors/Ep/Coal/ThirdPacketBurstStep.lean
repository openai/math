module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Coal.Hour
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Dock
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.CalcSafeQuad
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneAxisAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsTuned
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelRolling
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom

/-!
# Comparing the frozen lab equation at a small step

We need an uncut beam and its clipping-flash relation, to high
accuracy in the LF equation on the flight segment and to first
order in variations. `Fuel.known` does the nominal and variation
comparisons together, at a linear step: zeroth plus a small multiple
(possibly zero) of the first variation. Need LF matching at this step
only at the level of two-jets of the metric and the auxiliary data.
Use smooth dependence of the operator on those inputs (quadratic
Taylor error), and the quiet-beam estimate. In the latter transfer
from moving to fixed coordinates for taking a plot derivative.

`Coast`: nominal comparison of jets (regular-axis estimates and
high-order on-axis matching). `Moor` then gives the nominal dock;
see `Solo` for application at a nonzero step.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Coal

set_option autoImplicit false

public section
noncomputable section
open scoped Dominance EvRW Price Tactic.Generic

open Packet ER Function Filter Topology Gauge Fifth Line
open scoped Accelerate FastAdditive FastComplex

/-! ## Passing a step through a smooth function -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Linear step on the j axis. -/
@[expose] def step (j : Fin 2) (r : ℝ) (f : X 2 → E) : E :=
  f 0 + r • pd j f 0

/-- Setup for Taylor comparison with perturbation factor `ρ`.
`y` matches the linear step on plot `x` to quadratic accuracy. -/
structure Perturb (j : Fin 2) (r ρ A : ℋ ℝ) (x : ℋ (X 2 → E)) (y : ℋ E) : Prop where
  dif : Ev (DifferentiableAt ℝ x 0)
  val : K.g.Dom (x 0) A
  move : K.g.Dom (r • pd j x 0) (A * ρ)
  gap : K.g.Dom (y - step j r x) (A * ρ ^ 2)

variable {j : Fin 2} {r ρ A : ℋ ℝ} {x : ℋ (X 2 → E)} {y : ℋ E}

namespace Perturb
open scoped VDom

theorem sub (h : Perturb j r ρ A x y) (hr : K.g.Dom ρ 1) :
    K.g.Dom (y - x 0) (A * ρ) := by
  have := h.gap
  unfold step at this
  vdom! +npow [this, h.move, hr]

theorem smooth [FiniteDimensional ℝ E] (h : Perturb j r ρ 1 x y)
    {S : Set E} (hx : K.g.Safe S (x 0)) (hs : IsOpen S) {f : E → F}
    (hf : COn ⊤ f S) (hr : ¬ K.g.Dom (1 : ℋ ℝ) ρ) :
    Perturb j r ρ 1 (f ∘ x) (f y) := by
  have move : K.g.Dom (y - x 0) ρ := (h.sub (by dominance only [hr])).trans (by dominance only)
  have hy : K.g.Safe S y := hx.perturb hs (by vdom [move, hr])
  have df := hx.dom_of_continuousOn (f := fderiv ℝ f)
    (fun x h => ((hf x h).continuousAt_fderiv (by simp)).continuousWithinAt)
  have pd_eq : Ev (r • pd j (f ∘ x) 0 = fderiv ℝ f (x 0) (r • pd j x 0)) := by
    evt [h.dif, hx.mem] with d m
    rw [pd, fderiv_comp _ ((hf _ m).diff le_top) d, map_smul]
    rfl
  refine ⟨?_, hx.dom_of_continuousOn (fun _ m => (hf _ m).continuousAt.continuousWithinAt), ?_, ?_⟩
  · evt [h.dif, hx.mem] with d m
    exact ((hf _ m).diff le_top).comp _ d
  · vdom [df.eval h.move, pd_eq]
  · have err := (Sym.quad_post (k := 0) (x := (0 : ℋ ℝ)) (c := 1) (u := fun _ => y)
      (m := ⊤) (v := fun _ => x 0)
      (Sym.const move) (Sym.const hy.dom) (Sym.const hx.dom) hy hx hs hf).val
    refine (err.add ((df.eval h.gap).trans (by dominance only))).trans ?_ |>.congr ?_
    · dominance only
    · evt [pd_eq]
      simp only [step, pd_eq, map_sub, map_add, comp_apply]
      abel

theorem gap_bilinear {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (h : Perturb j r ρ A x y) {B : ℋ ℝ} {u : ℋ (X 2 → F)} {v : ℋ F}
    (k : Perturb j r ρ B u v) (M : E →L[ℝ] F →L[ℝ] U) (hr : K.g.Dom ρ 1) :
    K.g.Dom (M y v - step j r (fun q => M (x q) (u q))) (A * B * ρ ^ 2) := by
  have left := h.gap.bilinear k.val M
  have right := h.val.bilinear k.gap M
  have both := (h.sub hr).bilinear (k.sub hr) M
  refine Dom.congr (Dom.add (Dom.add (left.trans ?_) (right.trans ?_))
    (both.trans ?_)) ?_
  · dominance only
  · dominance only
  · dominance only
  · evt [h.dif, k.dif] with d e
    simp only [step, map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply,
      pd_bilinear M j d e, smul_add]
    abel

end Perturb
end

/-! ## Taking the step in jets -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {j : Fin 2} {r : ℝ}

/-- Step of a spacetime field. -/
@[expose] def stamp (j : Fin 2) (r : ℝ) (f : X 2 → X 4 → E) (x : X 4) :=
  step j r (fun q => f q x)

theorem step_clm {f : X 2 → E} (hf : DifferentiableAt ℝ f 0) (M : E →L[ℝ] F) :
    step j r (fun q => M (f q)) = M (step j r f) := by
  rw [step, step, pd_clm j M hf, map_add, map_smul]

private theorem step_congr {f g : X 2 → E} (h : f =ᶠ[𝓝 0] g) :
    step j r f = step j r g := by rw [step, step, h.eq_of_nhds, pd_congr j h]

theorem step_smul {f : X 2 → E} (hf : DifferentiableAt ℝ f 0) (a : ℝ) :
    step j r (fun q => a • f q) = a • step j r f :=
  step_clm hf (a • ContinuousLinearMap.id ℝ E)

private theorem step_sub {c f : X 2 → E} (dc : DifferentiableAt ℝ c 0)
    (df : DifferentiableAt ℝ f 0) (w : ℝ) :
    step j r (fun q => c q - w • f q) = step j r c - w • step j r f := by
  have dw : DifferentiableAt ℝ (fun q => w • f q) 0 := df.const_smul w
  rw [← step_smul df, step, step, step, pd_sub j dc dw, smul_sub]
  abel

theorem step_const (x : E) : step j r (fun _ => x) = x := by simp [step]

variable {x : X 4} {f : X 2 → X 4 → E}

theorem diff_left (hf : DifferentiableAt ℝ (uncurry f) (0, x)) :
    DifferentiableAt ℝ (fun q => f q x) 0 :=
  hf.comp 0 (f := fun q : X 2 => (q, x)) (by fun_prop)

private theorem stamp_c {n : ℕ} (hf : CAt ((n + 1 : ℕ) : ℕ∞) (uncurry f) (0, x)) :
    CAt n (stamp j r f) x :=
  ((slice_right hf).lower (by simp)).add
    ((hf.sliceL (m := n) [j] le_rfl).const_smul r)

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : ℋ (X 4)}
  {f : ℋ (X 2 → X 4 → E)} (hf : UCAt ⊤ (uncurry f) (0, x))
include hf

private theorem uc_diff_left : Ev (DifferentiableAt ℝ (fun q => f q x) 0) :=
  (hf 1 le_top).mono fun h => diff_left h.diff1

theorem stamp_pds (j : Fin 2) (r : ℋ ℝ) (w : List (Fin 4)) :
    Ev (pds w (stamp j r f) x = stamp j r (fun q => pds w (f q)) x) := by
  evt [hf (w.length + 1) le_top] with h
  have d := h.sliceL (m := w.length) [j] le_rfl
  let M := r • ContinuousLinearMap.id ℝ E
  have e := pds_add w ((slice_right h).lower (by simp)) (d.clm M)
  rw [pds_clm M w d, pds_mixed h [j] w (by simp [add_comm])] at e
  exact e

end

section
variable {E I : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {j : Fin 2} {r A : ℋ ℝ} {x : ℋ (X 2 → I → E)} {y : ℋ (I → E)}

/-- To compare with a stamped jet, it suffices to compare within each block.
Applies because we already know differentiability of the whole jet. -/
private theorem block {U : Type} [Fintype U] (g : U → I)
    (d : Ev (DifferentiableAt ℝ x 0))
    (u : U) (h : K.g.Dom ((y ∘ g) - step j r (fun q => x q ∘ g)) A) :
    K.g.Dom ((y - step j r x) (g u)) A :=
  let M : (I → E) →L[ℝ] (U → E) := .pi (fun i => .proj (g i))
  (h.clm (.proj u)).congr (d.mono fun d =>
    congrArg (y (g u) - ·) (congrFun (step_clm d M) u))

private theorem block_eq {U : Type} [Fintype U] (g : U → I)
    (d : Ev (DifferentiableAt ℝ x 0))
    (u : U) (h : Ev ((y ∘ g) = step j r (fun q => x q ∘ g))) :
    K.g.Dom ((y - step j r x) (g u)) A :=
  block g d u (Dom.zero.congr (h.mono fun e => (sub_eq_zero.mpr e).symm))

private theorem steady_entry {i : I} (d : Ev (DifferentiableAt ℝ x 0))
    (h : Ev (∀ z, x (Pi.single j z) i = y i)) :
    K.g.Dom ((y - step j r x) i) A := by
  refine Dom.zero.congr ?_
  evt [d, h]
  let M : (I → E) →L[ℝ] E := .proj i
  have z : pd j x 0 i = 0 :=
    (M.hasFDerivAt.comp_hasDerivAt 0 (on_line d j)).unique
      ((hasDerivAt_const 0 (y i)).congr_of_eventuallyEq (Eventually.of_forall h))
  simpa [step, z] using congrArg (y i - ·) (h 0).symm

end

/-! ## Estimates at fixed Eulerian location -/

@[elab_without_expected_type]
theorem plot_pd {E U I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [Axes U I] {y : ℋ U}
    {f : ℋ (X 2 × U → E)} {c : ℋ (Fin 2 ⊕ I → ℝ)} {A : ℋ ℝ}
    (hf : K.g.Drift ⊤ f (0, y) c A) (j : Fin 2) :
    K.g.Dom (pd j (fun q => f (q, y)) 0) (A * c (.inl j)) :=
  (hf.pd (.inl j) (l := 0) le_top).val.congr ((hf.uc 1 le_top).mono fun d => pd_inl j d.diff1)

variable [Epoch] [Ladder] [Loom] {γ R : ℋ ℝ} {i : ℋ BID} {s : ℋ Coal}

variable {x : ℋ (X 4)}

/-- Flight comparison inputs at a point:
* metric jet near the step;
* `a` jet exact step; `f`, `lam` even match pointwise along the plot axis. -/
structure Matched (s : ℋ Coal) (j : Fin 2) (r : ℋ ℝ) (e : ℝ) (l : ℋ LF)
    (x : ℋ (X 4)) : Prop where
  gap (w : List (Fin 4)) (hw : w.length ≤ 2) :
    K.Bd (-2 * e) (pds w (metric l) x - stamp j r (fun q => pds w (s.stage q).g) x)
  aux (w : List (Fin 4)) :
    Ev (pds w (frozen l).a x = stamp j r (fun q => pds w (s.stage q).fr.a) x)
  constant : Ev (∀ z,
    (s.stage (Pi.single j z)).fr.f x = (frozen l).f x ∧
    (s.stage (Pi.single j z)).fr.lam x = (frozen l).lam x)

namespace Hour
variable {t : ℋ ℝ} {d : Hour γ R i s t}
variable {y : ℋ (X 3)} {j : Fin 2} {r : ℋ ℝ} {e : ℝ} {l : ℋ LF}

private def inputStep [Cur] (s : Coal) (j : Fin 2) (r : ℝ) (x : X 4) : Inp ℝ :=
  stamp j r (fun q => (s.stage q).input) x

private def target [Cur] (l : LF) := (frozen l).input (metric l)

/-- Matching criterion, using an exponent `e` to price the errors:
* `r` (step size) times roof (plot derivative cost) about K^(-e) or less;
* metric jet error at -2e.
-/
structure Steady (d : Hour γ R i s t) (j : Fin 2) (r : ℋ ℝ)
    (e : ℝ) (l : ℋ LF) (y : ℋ (X 3)) : Prop where
  here : d.Box y
  lo : b / 3 ≤ e
  hi : e ≤ 20 * theta
  small : K.Bd (-e + p) (r * roof γ i t)
  matched : Matched s j r e l (d.Y y)

namespace Steady
variable (h : Steady d j r e l y)
include h

private theorem safe : K.g.Safe {z | Temporal (unpack z.g)} ((s.stage 0).input (d.Y y)) := by
  evrw [← d.stage_y (x := y)]
  exact (d.about h.here).spot.safe.liftFromOrdinary

omit [Epoch] [Ladder] [Loom] h in
private theorem region : IsOpen {z : Inp ℝ | Temporal (unpack z.g)} := by
  have o : IsOpen {v : Ten ℝ | Temporal (unpack v)} :=
    isOpen_iff_mem_nhds.mpr fun _ => temporal_eventually
  exact o.preimage (show Continuous (fun z : Inp ℝ => z.g) from
    continuous_pi fun _ => continuous_apply _)

private theorem input_sym :
    K.g.Sym ⊤ (uncurry fun q => (s.stage q).input) (0, d.Y y) d.cap 1 := by
  evrw [← d.stage_y (x := y)]
  exact (d.about h.here).spot.input

private theorem close :
    K.Bd (-2 * e) (target l (d.Y y) - inputStep s j r (d.Y y)) := by
  have d := uc_diff_left h.input_sym.uc
  apply Scale.bd_iff_dom.mpr
  apply Dom.pi
  intro k
  cases k with
  | g u => apply block IdI.g d u; exact (h.matched.gap [] (by simp)).dom
  | p i u => apply block (IdI.p i) d u; exact (h.matched.gap [i] (by simp)).dom
  | q i j u => apply block (IdI.q i j) d u; exact (h.matched.gap [i, j] (by simp)).dom
  | data k =>
    cases k with
    | a u => apply block_eq (fun k => IdI.data (.a k)) d u; exact h.matched.aux []
    | da i u => apply block_eq (fun k => IdI.data (.da i k)) d u; exact h.matched.aux [i]
    | f k => apply steady_entry d; exact h.matched.constant.mono fun e z => congrFun (e z).1 k
    | lam => apply steady_entry d; exact h.matched.constant.mono fun e z => (e z).2

private theorem perturbs :
    Perturb j r (K.val ^ (-e + p)) 1
      (fun q => (s.stage q).input (d.Y y)) (target l (d.Y y)) := by
  have m : K.g.Dom (pd j (fun q => (s.stage q).input (d.Y y)) 0)
      (1 * roof γ i t) :=
    plot_pd h.input_sym.drift j
  exact ⟨uc_diff_left h.input_sym.uc, h.input_sym.val, by dominance only [m, h.small],
    by
      change K.g.Dom (target l (d.Y y) - inputStep s j r (d.Y y)) _
      dominance only [h.close]⟩

variable {f : ℋ (X 2 → CLight)} (hf : d.Pitch (uncurry f)
    ((birth i).d t ^ Source.m rates * K.val ^ (2 * z)))
include hf

private theorem paper : Perturb j r (K.val ^ (-e + p))
    ((birth i).d t ^ Source.m rates * K.val ^ (8 * p))
    (fun q => sheet (f q) (d.Y y)) (sheet (stamp j r f) (d.Y y)) := by
  have pp := hf.sheeted
  have base := (Roll.sym pp.tone d.shape h.here).val
  have m : K.g.Dom (pd j (fun q => sheet (f q) (d.Y y)) 0)
      ((birth i).d t ^ Source.m rates * K.val ^ (7 * p) * roof γ i t) :=
    (Roll.sym (pp.sampled [j]) d.shape h.here).val.trans
      (by simp only [fee, List.length_singleton]; dominance only)
  refine ⟨uc_diff_left (pp.uc h.here),
    base.trans (by unfold fee; dominance only), by dominance only [m, h.small], ?_⟩
  -- stamp commutes with taking jets, so actually zero
  have d := uc_diff_left (pp.uc h.here)
  have e := stamp_pds (hf.uc h.here) j r
  apply Dom.pi
  rintro (⟨k⟩ | ⟨g, k⟩ | ⟨g, l, k⟩ | ⟨k⟩)
  · apply block_eq IdI.g d k; exact e []
  · apply block_eq (IdI.p g) d k; exact e [g]
  · apply block_eq (IdI.q g l) d k; exact e [g, l]
  · exact steady_entry d (.all fun _ => rfl)

/-- Compare LF operator of the stamped field with stamp of stage operator. -/
private theorem cmp :
    K.g.Dom (lhs l (stamp j r f) (d.Y y) -
      stamp j r (fun q => (s.stage q).L (f q)) (d.Y y))
      ((birth i).d t ^ Source.m rates * K.val ^ (-2 * e + 12 * Ep.p)) := by
  have sm : COn ⊤ baton {z | Temporal (unpack z.g)} :=
    fun _ m => baton_sm (Inp.good_of_temporal m)
  have a := h.perturbs.smooth h.safe region sm (by dominance only [h.lo])
  have g := a.gap_bilinear (h.paper hf) (applyReal _ _) (by dominance only [h.lo])
  refine (g.trans ?_).congr ?_
  · dominance only [h.lo]
  · have u := hf.uc h.here
    evt [u 3 le_top, germ_L (S := s.stage) u] with c p
    symm
    apply congrArg₂ (· - ·)
    · exact accent_eq (stamp_c c)
    · exact step_congr ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually p)

omit hf

private theorem quiet :
    K.g.Dom (stamp j r (fun q => (s.stage q).L (s.flame i q)) (d.Y y))
      ((birth i).d t ^ Source.m rates * K.val ^ (-2 * e + 12 * Ep.p)) := by
  have u := d.fixed h.here (d.about h.here).quiet
  refine Dom.add (u.val.trans ?_)
    ((Dom.refl (a := r) |>.smul (plot_pd u.drift j)).trans ?_)
  all_goals simp only [X.cons_zero]
  · dominance! only [h.hi]
  · simp only [pay, fee, Sum.elim_inl]
    dominance! only [h.small, h.lo, h.hi]

private theorem law :
    K.g.Dom (lhs l (stamp j r (s.flame i)) (d.Y y))
      ((birth i).d t ^ Source.m rates * K.val ^ (-2 * e + 12 * Ep.p)) :=
  ((h.cmp d.flame_pitch).add h.quiet).congr (Ev.all (sub_add_cancel _ _))

private def covered [Cur] (s : Coal) (i : BID) (q : X 2) :=
  ramped (birth i) (s.flame i q)

private theorem ramp_through :
    Ev (lhs l (stamp j r (covered s i)) (d.Y y) =
      lhs l (fun x => (birth i).ramp (x 0) • stamp j r (s.flame i) x) (d.Y y)) := by
  evt [(d.flame_pitch.uc h.here) 1 le_top] with c
  apply accent_congr
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually c.ev_nat]
    with x cx using step_smul (diff_left cx.diff1) _

/-- Clip comparison, by `cmp` on ramped and unramped beams. -/
private theorem light (dry : Ev (s.extra = 0)) :
    K.g.Dom (clip (birth i) l (stamp j r (s.flame i)) (d.Y y) -
      stamp j r (s.flash i) (d.Y y))
      ((birth i).d t ^ Source.m rates * K.val ^ (-2 * e + 12 * Ep.p)) := by
  have cov : d.Pitch (uncurry (covered s i))
      ((birth i).d t ^ Source.m rates * K.val ^ (2 * z)) :=
    (d.flame_pitch.smul d.ramp_reg).mono (by dominance only)
  have m := (d.ramp_reg h.here).val.smul (h.cmp d.flame_pitch)
  refine ((h.cmp cov).sub (m.trans ?_)).congr ?_
  · dominance only
  · evt [h.ramp_through, dry, uc_diff_left (cov.wave.uc h.here),
      uc_diff_left (d.flame_pitch.wave.uc h.here)] with rc dry dc db
    have eg : (fun q => s.flash i q (d.Y y)) =
        fun q => (s.stage q).L (covered s i q) (d.Y y) -
          (birth i).ramp (d.Y y 0) • (s.stage q).L (s.flame i q) (d.Y y) := by
      funext q
      rw [Coal.flash, dry]
      exact flash_dry _ _ _ .rfl
    rw [rc, clip, smul_sub]
    unfold stamp
    rw [eg, step_sub dc db]
    abel

end Steady
end Hour

namespace Fuel
variable {t : ℋ ℝ} (h : Fuel γ R i s)
include h

theorem in_flight (ht : Ev (t ∈ seg (birth i))) : Ev (t ∈ (birth i).flight) := by
  evt [ht, (Loom.roster.timed h.born).time] with ht hh
  unfold seg Birth.slot at ht
  unfold Birth.flight
  price only [ht, hh.1]

theorem air (ht : Ev (t ∈ seg (birth i))) : Air (birth i) t :=
  (Loom.roster.timed h.born).flight (h.in_flight ht)

theorem hour (ht : Ev (t ∈ seg (birth i))) : Hour γ R i s t :=
  ⟨h, (h.in_flight ht).mono fun h => .inr h, by dominance only [(h.air ht).1],
    by dominance only [(h.air ht).2]⟩

/-- Matched jets give Known for the linear steps. -/
theorem known {j : Fin 2} {r : ℋ ℝ} {e c : ℝ} {l : ℋ LF} {u f : ℋ CLight}
    (dry : Ev (s.extra = 0)) (price : -2 * e + 12 * Ep.p ≤ c)
    (hu : Ev (u = stamp j r (s.flame i)))
    (hf : Ev (f = stamp j r (s.flash i) ∘ front i))
    (ok : ∀ t : ℋ ℝ, ∀ ht : Ev (t ∈ seg (birth i)), ∀ y : ℋ (X 3),
        (h.hour ht).Box y → (h.hour ht).Steady j r e l y) :
    Known (birth i) l u f c := by
  have cost (t : ℋ ℝ) (ht : Ev (t ∈ seg (birth i))) :
      K.g.Dom ((birth i).d t ^ Source.m rates * K.val ^ (-2 * e + 12 * Ep.p))
        ((birth i).d t ^ (Source.m rates - 1) * K.val ^ c) := by
    have pos : Ev (0 < (birth i).d t) := Ev.all ((birth i).d_pos _)
    dominance only [price, pos, (h.air ht).1]
  constructor
  · intro x hx
    have := ((ok _ hx.1 _ hx.2).law).trans (cost _ hx.1)
    evrw [hu]
    simpa [Hour.Y] using! this
  · intro x hx
    have := ((ok _ hx.1 _ hx.2).light dry).trans (cost _ hx.1)
    evrw [hu, hf]
    simpa [Hour.Y] using! this

end Fuel

/-! ## The nominal jets -/

open Cyl (focus)

/-- Agreement of LF and beam coefficients on the flight segment.
The auxiliary fields agree exactly; the metric agrees through two jets
to high accuracy. -/
structure Adjacent (x : ℋ (X 4)) : Prop where
  a : Ev (frozenStar.a =ᶠ[𝓝 x] hearth.fr.a)
  f : Ev (frozenStar.f x = hearth.fr.f x)
  lam : Ev (hearth.fr.lam x = 0)
  low : UCAt 2 g0 x
  gap (w : List (Fin 4)) (hw : w.length ≤ 2) :
    K.Bd (-60 * theta) (pds w g0 x - pds w hearth.g x)

/-- Nominal jet comparison. -/
class Coast : Prop where
  near {x : ℋ (X 4)} : Bay x → Adjacent (chart x)

namespace Bay
variable (hx : Bay x)
include hx

private theorem charted :
    K.g.Fits ⊤ chart x (fun _ => RI) (fun _ => RI) := by
  have dr : K.g.Drift ⊤ chart x (fun _ => RI) RI⁻¹ :=
    ((Loom.kiln.hot (hearth_light _)).shines (.all rfl) hx.space).1.drift.comp
      ((Fits.const 0).prodMk Fits.id)
  exact dr.fits fun _ => by dominance only

private theorem heat :
    K.g.Sym ⊤ hearth.g (chart x) (fun _ => RI) 1 :=
  (((Loom.kiln.hot (hearth_light _)).spot (.all rfl) hx.wick).g.sym [] (by simp)).comp
    ((Fits.const 0).prodMk Fits.id)

omit [Loom] in
private theorem low [AxisTube] :
    K.g.Sym (root / 7 : ℕ) g0 (chart x) (fun _ => RI) 1 :=
  (AxisTube.regular_aligned x (by dominance only [show K.Bd _ _ from hx])).low.of_ordinary.cost
    fun _ => by change K.g.Dom (1 : ℋ ℝ) RI; unfold RI; dominance only

omit hx [Loom] in
private theorem coast_price :
    K.g.Dom (K.val ^ z * RI ^ (J / 10))
      (K.val ^ (-60 * theta) * (K.val ^ z) ^ (J / 10)) := by
  unfold RI
  dominance only

private theorem gap [AxisTube] (w : List (Fin 4)) (hw : w.length ≤ 2) :
    K.Bd (-60 * theta) (pds w g0 (chart x) - pds w hearth.g (chart x)) := by
  let a : ℋ (X 4) := X.cons (x 0) focus
  let v : ℋ (X 4) := x - a
  let u : ℋ TenF := pds w (g0 - hearth.g) ∘ chart
  let c : ℋ (X 4) := fun _ => K.val ^ z
  let A : ℋ ℝ := K.val ^ (-60 * theta)
  let n := J / 10
  have hn : (n : ℕ∞) + w.length ≤ (root / 7 : ℕ) := by
    exact_mod_cast show n + w.length ≤ root / 7 by unfold n; price only [hw]
  have wk (t : ℋ ℝ) (ht : Ev (t ∈ Set.Icc 0 1)) : Bay (a + t • v) := by
    have hd : K.g.Dom t 1 := by
      have : Ev (‖t‖ ≤ 1) := by evt [ht]; price only [ht]
      dominance only [this]
    simp only [Bay, v, a, X.tail_add, X.tail_smul, X.tail_sub, X.tail_cons, add_sub_cancel_left]
    dominance only [hd, show K.Bd _ _ from hx]
  have ha : Bay a := axis_bay
  have hv : K.g.Box c v 1 := by
    intro j
    have hd : K.g.Dom (v j) (K.val ^ (-0.02 * α * p)) := by
      induction j using Fin.cases with
      | zero => simp only [v, a, Pi.sub_apply, X.cons_zero, sub_self]; exact .zero
      | succ j =>
        simp only [v, a, Pi.sub_apply, X.cons_succ]
        exact ((show K.Bd _ _ from hx).dom.clm (.proj j))
    change K.g.Dom (K.val ^ z * v j) _
    dominance only [hd]
  -- Caps for the two-jet along the segment. Use w-th Eulerian
  -- derivative then chart, with the ambient cost RI.
  have compose {y : ℋ (X 4)} (hy : Bay y) {B : ℋ ℝ}
      (hp : K.g.Sym (root / 7 : ℕ) (g0 - hearth.g) (chart y) (fun _ => RI) B) :
      K.g.Sym n u y (fun _ => RI) (B * K.val ^ z) := by
    refine ((hp.pds w hn).comp (hy.charted.lower le_top)).mono ?_
    simp only [List.map_const', List.prod_replicate]
    unfold RI
    dominance only [hw]
  -- Now Taylor: boost cost to K^z; at start we already have the
  -- needed accuracy; along path only the top order is needed.
  have start : K.g.Sym n u a c A := by
    have hp := (AxisTube.part (x 0)).cost (c' := fun _ => RI)
      (fun _ => by change K.g.Dom (1 : ℋ ℝ) RI; unfold RI; dominance only)
    refine ((compose ha hp).cost ?_).mono ?_
    · intro j; unfold c RI; dominance only
    · unfold A; dominance only
  have path (t : ℋ ℝ) (ht : Ev (t ∈ Set.Icc 0 1)) :
      K.g.TopBound n u (a + t • v) c A := by
    have m := wk t ht
    have hs := compose m (m.low.sub (m.heat.lower le_top))
    refine ⟨hs.topBound.reg, fun w hw => (hs.topBound.bound w hw).trans ?_⟩
    simpa only [c, List.map_const', List.prod_replicate, hw, one_mul] using coast_price
  apply Scale.bd_iff_dom.mpr
  apply (start.move hv path).val.congr
  have hk := le_trans le_add_self hn
  evt [hx.low.uc w.length hk, hx.heat.uc w.length le_top] with c d
  simpa only [u, v, comp_apply, add_sub_cancel] using! pds_sub w c d

end Bay

omit [Epoch] [Ladder] [Loom] in
theorem coast : Usually Coast := by
  generic e =>
    have : Ladder := demand% ladder
    have lm := demand% loom
    have : Loom := lm
    have wd := demand% wedges
    obtain ⟨C, hC⟩ := wd.geom
    have patch := demand% patchBase
    have ta := demand% tunedFIR
    have : AxisTube := demand% axisTube
    constructor
    intro x hx
    have no : Ev (chart x ∉ readPatch) := by
      rw [Ev.not_iff]
      intro m
      have k := (wd.off_actual _).mp (patch.off _ m)
      have inv : Ev (chartInv (chart x) = x) := hC.mono fun a => a.left x
      evrw [inv] at k
      exact hx.wick k
    refine ⟨?_, ?_, ?_, hx.low.uc.lower ?_, hx.gap⟩
    · evt [no, ta.station.off, ta.now] with no off now
      rw [now.frozen]
      filter_upwards [ta.station.patch.isOpen_compl.mem_nhds no] with y hy
      change hearth.fr.a y + (station.law .inner).ia gStar y = _
      rw [(off y hy).1, add_zero]
    · evt [no, ta.station.off, ta.station.cap, ta.now] with no off cap now
      rw [now.frozen]
      let s := station.law .inner
      change s.base.f _ + s.cap gStar _ - s.ic (s.C gStar) _ = _
      unfold s
      rw [cap, (off _ no).2, Pi.zero_apply, Pi.zero_apply, add_zero, sub_zero]
      rfl
    · exact ta.station.lam.mono fun h => congrFun h _
    · exact_mod_cast show 2 ≤ root / 7 by price only

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Coal
