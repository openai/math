module

public import OAI.MathematicalPhysics.NewtonianGravity.Tangency
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate.Wave
import OAI.MathematicalPhysics.NewtonianGravity.CAt.AutoCAt
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate

open Euler Hol Tangency Filter Set Triple Wave Blow
open scoped Topology ContDiff Matrix.Norms.Operator FastNormed FastBox

/-! ## Writing the binding levels as graphs -/

structure Levels (b G : Plane → ℝ) : Prop where
  smooth : CAt ∞ G 0
  zero : G 0 = 0
  deriv : fderiv ℝ G 0 (0, 1) = 1
  level : ∀ᶠ p in 𝓝 0, b (p.1, G p) = p.2
  below : ∀ᶠ q in 𝓝 0, q.2 < G (q.1, 0) ↔ b q < 0

lemma exists_levels {b : Plane → ℝ} (s : CAt ∞ b 0) (e : b 0 = 0)
    (d : fderiv ℝ b 0 (0, 1) = 1) :
    ∃ G, Levels b G := by
  have f : CAt ∞ (fun p : Plane × ℝ => b (p.1.1, p.2) - p.1.2) (0, 0) := by cd [s]; rfl
  have i : (fderiv ℝ (fun t : ℝ => b (0, t) - 0) 0).IsInvertible := by
    apply isInvertible_real
    apply ne_of_eq_of_ne _ one_ne_zero
    fd [s] <;> vector [d]
  obtain ⟨G, z, a, l, l'⟩ := f.exists_implicit (by decide) (sub_eq_zero.mpr e) i
  have level : ∀ᶠ p in 𝓝 0, b (p.1, G p) = p.2 := l.mono fun _ => sub_eq_zero.mp
  have t : Tendsto (fun q : Plane => (q.1, b q)) (𝓝 0) (𝓝 0) :=
    (cAt_fst.prodMk s).arrive (Prod.ext rfl e)
  have left : (fun q => G (q.1, b q)) =ᶠ[𝓝 0] Prod.snd :=
    ((t.prodMk_nhds continuousAt_snd).eventually l').mono fun _ h => h.mp (sub_self _)
  have D : fderiv ℝ G 0 (0, 1) = 1 := by
    have h := AutoDiff.diffEq ℝ left (0, 1)
    fd [a, s] at h
    · vector [d, h]
    · exact Prod.ext rfl e
  refine ⟨G, a, z, D, level, ?_⟩
  have hpos : 0 < divLast G (0, 0) := by rw [divLast_zero]; exact D.symm ▸ zero_lt_one
  filter_upwards [left, t.eventually (ContDiffAt.eventually_smul_divLast a.contDiffAt (by decide)),
    t.eventually ((a.divLast (m := ∞) (by decide)).continuousAt.eventually (lt_mem_nhds hpos))]
    with q eq sec pos
  rw [← sub_neg, ← eq, ← sec]
  exact ⟨fun h => neg_of_mul_neg_left h (le_of_lt pos), fun h => mul_neg_of_neg_of_pos h pos⟩

lemma exists_axes {r : ℝ} {b : Plane → ℝ} (s : CAt ∞ b (r, 0))
    (surj : ∃ v, fderiv ℝ b (r, 0) v = 1) :
    ∃ a : Axes, a.r = r ∧ (a.σ = 1 ∨ a.σ = -1) ∧ a.k ≠ 0 ∧
      fderiv ℝ (b ∘ a.pt) 0 (0, 1) = 1 := by
  obtain ⟨v, e⟩ := surj
  have h : fderiv ℝ b (r, 0) (0, 1) ≠ 0 ∨ fderiv ℝ b (r, 0) (1, 0) ≠ 0 := by
    by_contra! w
    exact one_ne_zero' ℝ (by vector [e, w.1, w.2])
  rcases h with h | h
  · refine ⟨⟨r, 1, _⟩, rfl, .inl rfl, inv_ne_zero h, ?_⟩
    unfold Function.comp Axes.pt
    simp only [ite_true]
    fd [s] <;> vector [h]
  · refine ⟨⟨r, -1, _⟩, rfl, .inr rfl, inv_ne_zero h, ?_⟩
    unfold Function.comp Axes.pt
    simp only [show (-1 : ℝ) ≠ 1 by norm_num, ite_false]
    fd [s] <;> vector [h]

namespace Tangency.Axes
variable (a : Axes)

lemma center : a.pt 0 = (a.r, 0) := by unfold pt; split <;> vector

lemma smooth (x) : CAt ∞ a.pt x := ContDiff.cAt (a.smooth_pt.of_le le_top)

lemma arrive : Tendsto a.pt (𝓝 0) (𝓝 (a.r, 0)) :=
  (a.smooth _).arrive a.center

def flip (q : Plane) : Plane := (a.σ * q.1, -a.σ * q.2)

lemma flip_cont : Tendsto a.flip (𝓝 0) (𝓝 0) :=
  CAt.arrive (n := ∞) (by unfold flip; cd) (by unfold flip; vector)

def chart (p : Plane) : Plane :=
  if a.σ = 1 then (p.1 - a.r, a.k⁻¹ * p.2) else (p.2, a.k⁻¹ * (p.1 - a.r))

lemma smooth_chart : ContDiff ℝ ω a.chart := by
  unfold chart
  by_cases h : a.σ = 1
  · simp only [h, ite_true]
    cd
  · simp only [h, ite_false]
    cd

lemma chart_pt (hk : a.k ≠ 0) (q) : a.chart (a.pt q) = q := by
  unfold chart pt
  split <;> vector [hk]

end Tangency.Axes

lemma setup_levels {m : Wedge} {D M : Wall} {h} {H : Harbor} {L K : Leg} {r : ℝ}
    (l : ParaLeg m D M h H L K (r, 0)) :
    ∃ a : Axes, a.r = r ∧ (a.σ = 1 ∨ a.σ = -1) ∧ a.k ≠ 0 ∧
      ∃ G, Levels (fun q => (L.even (a.pt q)).1) G := by
  let b := fun q => (L.even q).1
  have s : CAt ∞ b (r, 0) := l.leg.even.fst
  have e : b ∘ K.even =ᶠ[𝓝 (L.even (r, 0))] Prod.fst :=
    l.right_even.mono fun _ h => congrArg Prod.fst h
  have surj : ∃ v, fderiv ℝ b (r, 0) v = 1 := by
    have d := AutoDiff.diffEq ℝ e (1, 0)
    fd [s, l.back.even] at d
    · exact ⟨_, d⟩
    · exact l.back_even.1
  obtain ⟨a, rfl, sign, k, one⟩ := exists_axes s surj
  refine ⟨a, rfl, sign, k, exists_levels (s.pre (a.smooth _) a.center) ?_ one⟩
  change b (a.pt 0) = _
  rw [a.center]
  exact l.binding

/-- A smooth scalar inverse of a QA function is QA. -/
lemma qa_inverse [QALaws] {F g : Plane → ℝ} (q : QA 3 F (g (0, 0))) (h : CAt ∞ g (0, 0))
    (eq : ∀ᶠ p in 𝓝 (0, 0), F (p.1, g p) = p.2) :
    QA 3 g 0 := by
  have r : QA 3 (fun p : ℝ × Plane => F (p.1, p.2.2)) (0, g (0, 0)) :=
    QA.comp (f := fun p : ℝ × Plane => p.2.2) (x := (0, g (0, 0))) q (of_cd_qa (by decide) (by cd))
  have u : QA 3 (fun p : ℝ × Plane => p.2.1) (0, g (0, 0)) :=
    of_cd_qa (by decide) (by cd)
  refine QA.implicit (post_qa (g := fun x => x.1 - x.2) (QA.prodMk r u) (by cd))
    ?_ h.continuousAt.continuousWithinAt
    ((eq.filter_mono nhdsWithin_le_nhds).mono fun _ e => sub_eq_zero.mpr e)
  simp only [sub_zero]
  let t : ℝ → ℝ := fun y => F (0, y)
  have a : AnalyticAt ℝ t (g (0, 0)) := QA.analyticAt q
  have e : (fun x => t (g (0, x))) =ᶠ[𝓝 0] id :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually eq
  have d := AutoDiff.diffEq ℝ e 1
  fd [h, a] at d
  suffices fderiv ℝ t (g (0, 0)) 1 ≠ 0 from (isInvertible_real this).bijective
  exact fun z => one_ne_zero' ℝ (by vector [d, z])

/-! ## Set up at a symmetric parabolic double gate

For the future end component we have a leg and its inverse, with the binding
levels graphed in adapted axes. We fix too a relabeling from infinity.
-/

structure Scene where
  m : Wedge
  D : Wall
  M : Wall
  h : ℝ
  H : Harbor
  L : Leg
  K : Leg
  a : Axes
  G : Plane → ℝ
  r : Harbor.Relabel

  shoreSpec : ShoreSpec
  mid : MiddleSpec
  hm : m.Pos
  split : H.split = D.split
  leg : ParaLeg m D M h H L K (a.r, 0)
  pos : 0 < a.r
  iso : ∀ᶠ p in 𝓝 (a.r, 0), p ∈ doubles m D M h → p = (a.r, 0)
  sign : a.σ = 1 ∨ a.σ = -1
  k : a.k ≠ 0
  levels : Levels (fun q => (L.even (a.pt q)).1) G
  fromEnd : H.FromEnd m h .future r

namespace Scene
variable (s : Scene)

lemma reversal (q) : s.a.pt (s.a.flip q) = reverse (s.a.pt q) := by
  unfold Axes.pt Axes.flip reverse
  split
  · rename_i h; vector [h]
  · rename_i h; vector [s.sign.resolve_left h]

/-- Input to the relabel: root and JSect, dropping dummy coordinate. -/
def args (p : ℝ × JSect) : Harbor.EndLabel :=
  (p.1, p.2.1, p.2.2.1, p.2.2.2.2)

/-- Infinity to shore. Root t controls output binding `-t²`. -/
def lift (t : ℝ) (x : JSect) : JSect :=
  s.r.label (args (t, x))

/-- Infinity to middle launch. -/
def ψ (t : ℝ) : JSect → JSect :=
  keepSpin s.K.f ∘ s.lift t

/-! ## Quasianalyticity

We vary (root t, graph abscissa u). On that level, we get a middle launch P;
and we know P comes from phase β at infinity (ψ).

Why is the phase β QA? Because we can compute u quasianalytically from the
phase via ψ; use implicit function theory.
-/

/-- Middle launch on level `-p.1²`, at abscissa `p.2`. -/
def P (p : Plane) : Plane :=
  s.a.pt (p.2, s.G (p.2, -p.1 ^ 2))

/-- Infinity phase (relabel input). -/
def phase (p : Plane) : ℝ :=
  (s.L.even (s.P p)).2 - s.r.shift (p.1, 0, 0)

def ref (p : Plane) : Plane :=
  (0, s.phase p)

lemma P_zero : s.P 0 = (s.a.r, 0) := by
  rw [P, Prod.fst_zero, Prod.snd_zero, zero_pow (by decide), neg_zero,
    show s.G (0, 0) = 0 from s.levels.zero]
  exact s.a.center

lemma smooth_P : CAt ∞ s.P 0 := by
  unfold P
  cd [s.a.smooth, s.levels.smooth]
  vector

lemma arrive_P : Tendsto s.P (𝓝 0) (𝓝 (s.a.r, 0)) :=
  s.smooth_P.arrive s.P_zero

lemma smooth_center : CAt ∞ s.r.center 0 := s.fromEnd.center
lemma smooth_shift : CAt ∞ s.r.shift 0 := s.fromEnd.shift

lemma smooth_phase : CAt ∞ s.phase 0 := by
  unfold phase
  cd [s.leg.leg.even, s.smooth_P, s.smooth_shift]
  · exact s.P_zero
  · rfl

lemma ref_zero : s.ref 0 = s.L.even (s.a.r, 0) := by
  unfold ref phase
  have z := (s.fromEnd.zero.self_of_nhds rfl).2.1
  rw [P_zero, Prod.fst_zero, show s.r.shift (0, 0, 0) = 0 from z, sub_zero]
  exact Prod.ext s.leg.binding.symm rfl

lemma arrive_ref :
    Tendsto (fun p : Plane => (p.1, onCol (s.ref p))) (𝓝 0) (𝓝 (0, onCol (s.ref 0))) :=
  continuousAt_fst.prodMk_nhds (onCol.continuous.continuousAt.comp
    (continuousAt_const.prodMk s.smooth_phase.continuousAt)).tendsto

lemma level_P : ∀ᶠ p in 𝓝 0, (s.L.even (s.P p)).1 = -p.1 ^ 2 := by
  have t : Tendsto (fun p : Plane => (p.2, -p.1 ^ 2)) (𝓝 0) (𝓝 0) :=
    CAt.arrive (n := ∞) (by cd) (by vector)
  exact t.eventually s.levels.level

lemma lift_ref : ∀ᶠ p in 𝓝 0, s.lift p.1 (onCol (s.ref p)) = onCol (s.L.even (s.P p)) := by
  have t : Tendsto (fun p : Plane => (p.1, (0 : ℝ), (0 : Center 2))) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.prodMk_nhds tendsto_const_nhds
  filter_upwards [s.level_P, t.eventually s.fromEnd.refl] with p e h
  obtain ⟨h, -⟩ := h
  simp only [show -((0 : ℝ), (0 : Center 2)) = _ from neg_zero] at h
  have c : s.r.center (p.1, 0, 0) = 0 := by vector! [h]
  exact Prod.ext rfl (Prod.ext c (Prod.ext e.symm (sub_add_cancel ..)))

lemma ψ_ref : ∀ᶠ p in 𝓝 0, s.ψ p.1 (onCol (s.ref p)) = onCol (s.P p) := by
  filter_upwards [s.lift_ref, s.arrive_P.eventually s.leg.toToShore.eventually] with p e l
  rw [ψ, Function.comp_apply, e, l.back.keep, l.back_even.1]

section
variable [QALaws]

lemma ψ_qa : QA 3 (Function.uncurry s.ψ) (onCol (s.ref 0)) := by
  rw [ref_zero]
  have a : QA 3 (fun p : ℝ × JSect => (args p).2) (onCol (s.L.even (s.a.r, 0))) :=
    of_cd_qa (by decide) (by unfold args; cd)
  have q := QA.comp (f := fun p => (args p).2) (s.leg.qa _ s.fromEnd) a
  exact q

lemma phase_graph_qa :
    QA 3 s.phase 0 ∧ QA 3 (fun p : Plane => s.G (p.2, -p.1 ^ 2)) 0 := by
  let proj := fun x : JSect => s.a.chart x.2.2
  let F := fun p : Plane => proj (s.ψ p.1 (onCol (0, p.2)))
  have f : QA 3 F (s.phase (0, 0)) := by
    have a : QA 3 (fun p : Plane => onCol (0, p.2)) (s.phase (0, 0)) :=
      of_cd_qa (by decide) (by cd)
    have q := QA.comp (f := fun p : Plane => onCol (0, p.2)) s.ψ_qa a
    exact post_qa (g := proj) q (by unfold proj; cd [s.a.smooth_chart])
  have eq : ∀ᶠ p in 𝓝 0, F (p.1, s.phase p) = (p.2, s.G (p.2, -p.1 ^ 2)) := by
    filter_upwards [s.ψ_ref] with p e
    exact (congrArg proj e).trans (s.a.chart_pt s.k _)
  have g := qa_inverse (post_qa f contDiffAt_fst) s.smooth_phase
    (eq.mono fun _ e => congrArg Prod.fst e)
  exact ⟨g, QA.congr (post_qa (QA.comp f g) contDiffAt_snd)
    ((eq.filter_mono nhdsWithin_le_nhds).mono fun _ e => congrArg Prod.snd e)⟩

end

/-! ## Odd gauge of the shore relabel

Because of phase independence, this will gauge the hyperbolic transports by the
same affine transformation per outgoing vertex. We do not require QA of the gauge.
-/

def R (t : ℝ) := oddD (s.lift t) 0

lemma smooth_lift (q) : CAt ∞ (Function.uncurry s.lift) (0, onCol q) := by
  unfold Function.uncurry lift Harbor.Relabel.label Harbor.Relabel.args args
  cd [s.smooth_center, s.smooth_shift]
  rfl

lemma smooth_R : CAt ∞ s.R 0 :=
  ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (s.smooth_lift 0).ev).mono
    fun _ h => contDiff_oddD_param (a := fun _ => 0) h contDiffAt_const (by simp)

lemma lift_odd : ∀ᶠ t in 𝓝 0, ∀ p,
    DifferentiableAt ℝ (s.lift t) (onCol p) ∧ oddD (s.lift t) p = s.R t := by
  have a : Tendsto (fun t : ℝ => (t, (0 : ℝ), (0 : Center 2))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [a.eventually s.smooth_center.eventually, a.eventually s.smooth_shift.eventually]
    with t c d p
  constructor
  · unfold lift Harbor.Relabel.label Harbor.Relabel.args args
    cd [c, d]
    rfl
  · apply act_ext
    intro v
    rw [R, act_oddD, act_oddD]
    unfold lift Harbor.Relabel.label Harbor.Relabel.args args
    fd [c, d] <;> rfl

lemma R_zero : s.R 0 = 1 := by
  have t : Tendsto (fun x : JSect => ((0 : ℝ), x.1, x.2.1)) (𝓝 (onCol 0)) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds (continuousAt_fst.prodMk_nhds continuousAt_snd.fst)
  change odd (fun x => (s.lift 0 x).2) 0 = 1
  exact odd_eq_one (s.lift_odd.self_of_nhds 0).1.snd
    ((t.eventually s.fromEnd.zero).mono fun _ h => (h rfl).1)

/-! ## Odd transport from infinity

We now have a QA family of transports from infinity to the middle.
We must show:

1. Physically they are the intrinsic hyperbolic transports.
2. Under gauge change, they are the smooth transports of our legs.

Both are chain rules for the induced maps on the odd quotients.
-/

/-- Infinity to middle, in (root, abscissa) parameters. -/
def transport (p : Plane) := oddD (s.ψ p.1) (s.ref p)

lemma transport_qa [QALaws] : QA 3 s.transport 0 := by
  have a : QA 3 (fun p => onCol (s.ref p)) 0 :=
    post_qa (g := fun β => onCol (0, β)) s.phase_graph_qa.1 (by cd)
  have b := QA.comp (f := fun p => onCol (s.ref p)) (QA.fderiv s.ψ_qa) a
  have q := post_qa b oddBlock.contDiff.contDiffAt
  exact q

lemma transport_gauge :
    ∀ᶠ p in 𝓝 0,
      DifferentiableAt ℝ (s.ψ p.1) (onCol (s.ref p)) ∧
      Special (odd s.L.f (s.P p)) ∧
      (odd s.L.f (s.P p))⁻¹ = odd s.K.f (s.L.even (s.P p)) ∧
      odd s.L.f (s.P p) * s.transport p = s.R p.1 := by
  filter_upwards [s.arrive_P.eventually s.leg.toToShore.eventually,
    (continuousAt_fst.tendsto.comp s.arrive_P).eventually (lt_mem_nhds s.pos), s.lift_ref,
    continuousAt_fst.eventually s.lift_odd] with p l hp e a
  obtain ⟨df, gauge⟩ := a (s.ref p)
  have dk := diff_keepSpin l.back.diff
  have hl := l.leg.special (s.mid.slice s.hm _ _ _ hp) (s.H.slice l.safeCol _)
  refine ⟨(show DifferentiableAt ℝ _ _ from e.symm ▸ dk).comp _ df, hl,
    Matrix.inv_eq_left_inv l.odd_back, ?_⟩
  rw [transport, ψ, oddD_comp df e dk (l.back.collinear.mono fun _ h => Prod.ext rfl h), gauge]
  change _ * (odd s.K.f _ * _) = _
  rw [← Matrix.inv_eq_left_inv l.odd_back, hl.unit.mul_inv_cancel]

lemma special_origin : Special (s.transport 0) := by
  obtain ⟨-, h, -, e⟩ := s.transport_gauge.self_of_nhds
  rw [Prod.fst_zero, R_zero] at e
  rw [← Matrix.inv_eq_right_inv e]
  exact h.inv

/-- The wave center agrees with the ψ input center. -/
lemma report :
    ∀ᶠ y in 𝓝 (0, onCol (s.ref 0)), 0 ≤ y.1 →
      (shade s.m s.D s.M s.h (s.ψ y.1 y.2)).1 = y.2.2.1 := by
  have t := (s.smooth_lift _).arrive s.lift_ref.self_of_nhds
  rw [P_zero] at t
  have a : Tendsto args (𝓝 (0, onCol (s.ref 0))) (𝓝 (0, 0, 0, s.phase 0)) :=
    CAt.arrive (n := ∞) (by unfold args; cd) rfl
  have esc := s.fromEnd.escape (s.phase 0)
  rw [qaNhds, eventually_nhdsWithin_iff] at esc
  filter_upwards [t.eventually s.leg.back.hop, a.eventually esc] with y hop e hy
  obtain ⟨w, hw, -⟩ := e hy
  rw [s.split] at hw
  have h := (hop.symm s.hm (.inl rfl)).rotate_right (.inl rfl)
    (s.r.yaw (Harbor.Relabel.args (args y)))
  have r : Reads s.m s.D s.h (s.m.middle s.M s.h (s.ψ y.1 y.2))
      (s.ψ y.1 y.2).1 y.2.2.1 :=
    ⟨_, _, escape_back h hw⟩
  rw [shade_eq r]

def base := binaryAction s.D.split s.m s.h 0

lemma transport_wave :
    ∀ᶠ p in 𝓝 0, 0 < p.1 →
      action s.m s.D s.M s.h (s.P p) = -p.1 ^ 2 + s.base ∧
      Special (outgoing s.m s.D s.M s.h (s.P p)) ∧
      outgoing s.m s.D s.M s.h (s.P p) * s.transport p = 1 := by
  filter_upwards [s.arrive_P.eventually s.leg.classify, s.level_P, s.transport_gauge,
    s.ψ_ref, s.arrive_ref.eventually s.report.eventually_nhds] with p c lev d e rep hp
  obtain ⟨hyp, ac⟩ := c.2.2 (lev.trans_lt (neg_neg_of_pos (sq_pos_of_pos hp)))
  rw [lev] at ac
  have g := good_shade s.shoreSpec s.mid s.hm hyp
  refine ⟨ac, g.special, ?_⟩
  have f := g.smooth.differentiableAt (by decide)
  rw [outgoing, odd, transport,
    ← oddD_comp d.1 e (diff_keepSpin f)
      (g.col.mono fun _ h => Prod.ext rfl (congrArg Prod.fst h))]
  change odd (shade s.m s.D s.M s.h ∘ s.ψ p.1) (s.ref p) = 1
  rw [← e] at f
  exact odd_eq_one (f.comp _ d.1)
    (((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually rep).mono fun _ h => h hp.le)

/-! ## The frame, and its matching with the hyperbolic atlas -/

def gauge (y : ℝ) := s.R (√(-y))

def frame : Frame where
  toAxes := s.a
  G := s.G
  base := (s.base, s.base)
  data := Surface.data s.L s.K ∘ s.a.pt
  past := fun p => adj N (s.transport (p.1, s.a.σ * p.2))
  future := fun p => (s.transport p)⁻¹
  gPast := fun y => adj N ((s.gauge y)⁻¹)
  gFuture := s.gauge

structure Half (q : Plane) (u y : ℝ) : Prop where
  action : Gate.action s.m s.D s.M s.h q = y + s.base
  wave : outgoing s.m s.D s.M s.h q = (s.transport (√(-y), u))⁻¹
  inv : (outgoing s.m s.D s.M s.h q)⁻¹ = s.transport (√(-y), u)
  forward : odd s.L.f q = s.gauge y * (s.transport (√(-y), u))⁻¹
  backward : odd s.K.f (s.L.even q) = s.transport (√(-y), u) * (s.gauge y)⁻¹
  smooth : ContDiffAt ℝ ∞ s.gauge y
  special : Special (s.gauge y)

lemma half :
    ∀ᶠ p in 𝓝 0, p.2 < 0 → s.Half (s.a.pt (p.1, s.G p)) p.1 p.2 := by
  have t : Tendsto (fun p : Plane => √(-p.2)) (𝓝 0) (𝓝 0) := by
    simpa using (continuousAt_snd.neg.sqrt (x := (0 : Plane))).tendsto
  have c := t.prodMk_nhds continuousAt_fst
  filter_upwards [c.eventually s.transport_gauge, c.eventually s.transport_wave,
    t.eventually s.smooth_R.ev] with p g w d h
  have pos := neg_pos.mpr h
  have sq := Real.sq_sqrt pos.le
  have e : s.P (√(-p.2), p.1) = s.a.pt (p.1, s.G p) := by simp only [P, sq, neg_neg]
  rw [← e]
  obtain ⟨-, L, K, R⟩ := g
  obtain ⟨a, O, i⟩ := w (Real.sqrt_pos.mpr pos)
  have b := Matrix.inv_eq_right_inv i
  have W := b ▸ O.inv
  refine ⟨by simpa only [sq, neg_neg] using a, (Matrix.inv_eq_left_inv i).symm, b, ?_, ?_,
    d.comp (f := fun y => √(-y)) _ (contDiffAt_id.neg.sqrt pos.ne'), ?_⟩
  · rw [gauge, ← R, mul_assoc, W.unit.mul_inv, mul_one]
  · rw [gauge, ← R, Matrix.mul_inv_rev, W.unit.mul_inv_cancel, K]
  · rw [gauge, ← R]
    exact L.mul W

lemma both {P : Plane → ℝ → ℝ → Prop}
    (h : ∀ᶠ p in 𝓝 0, P (s.a.pt (p.1, s.G p)) p.1 p.2) :
    ∀ᶠ p in 𝓝 (0 : Plane × Plane), s.frame.Match p.1 p.2 →
      P (reverse (s.a.pt p.2)) (s.a.σ * p.2.1) p.1.1 ∧ P (s.a.pt p.2) p.2.1 p.1.2 := by
  have left : Tendsto (fun p : Plane × Plane => (s.a.σ * p.2.1, p.1.1)) (𝓝 0) (𝓝 0) :=
    CAt.arrive (n := ∞) (by cd) (by vector)
  have right : Tendsto (fun p : Plane × Plane => (p.2.1, p.1.2)) (𝓝 0) (𝓝 0) :=
    CAt.arrive (n := ∞) (by cd) rfl
  filter_upwards [left.eventually h, right.eventually h] with p l r m
  rw [← s.reversal]
  have e : s.a.flip p.2 = (s.a.σ * p.2.1, s.G (s.a.σ * p.2.1, p.1.1)) := Prod.ext rfl m.1
  have f : (p.2.1, s.G (p.2.1, p.1.2)) = p.2 := Prod.ext rfl m.2.symm
  exact ⟨by rw [e]; exact l, f ▸ r⟩

lemma relation :
    ∀ᶠ p in 𝓝 (0 : Plane × Plane), s.frame.Match p.1 p.2 → p.1.1 < 0 → p.1.2 < 0 →
      s.frame.Relation (atlas s.m s.D s.M) s.h p.1 p.2 := by
  filter_upwards [s.both (P := fun q u y => y < 0 → s.Half q u y) s.half] with p h m n n'
  have l := (h m).1 n
  have r := (h m).2 n'
  refine ⟨Prod.ext l.action r.action, ?_, ?_, reversal_special l.special.inv,
    r.special, (adj N).contDiff.contDiffAt.comp _ (l.special.unit.contDiff_inv l.smooth), r.smooth⟩
  · dsimp only [atlas, incoming, frame]
    rw [r.wave, ← reversal_inverse, l.inv]
    rfl
  · dsimp only [Frame.wave, frame, Function.comp_apply, Surface.data]
    rw [r.forward, l.backward, reversal_mul, ← mul_assoc, mul_assoc (s.gauge _)]

/-! ## Domain, isolation, passages -/

def good (q : Plane) : Prop :=
  Marked s.m s.D s.M s.h q ∧ Hyper s.m s.D s.M s.h q

lemma good_iff :
    ∀ᶠ q in 𝓝 0, s.frame.Good q ↔ s.good (reverse (s.a.pt q)) ∧ s.good (s.a.pt q) := by
  have h : ∀ᶠ q in 𝓝 0, q.2 < s.G (q.1, 0) ↔ s.good (s.a.pt q) := by
    filter_upwards [s.a.arrive.eventually s.leg.classify, s.levels.below] with q c e
    rw [e]
    obtain ⟨m, p, neg⟩ := c
    exact ⟨fun h => ⟨m.mpr h.le, (neg h).1⟩, fun h =>
      (m.mp h.1).lt_of_ne (fun k => (p.mpr k).2 h.2)⟩
  filter_upwards [h, s.a.flip_cont.eventually h] with q r l
  rw [← s.reversal]
  exact and_congr l r

lemma seam :
    ∀ᶠ u in 𝓝 0, HalfPara s.m s.D s.M s.h (s.P (0, u)) := by
  have t : Tendsto (fun u : ℝ => ((0 : ℝ), u)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [(s.arrive_P.comp t).eventually s.leg.classify, t.eventually s.level_P]
    with u c d
  exact c.2.1.mpr (d.trans (by vector))

lemma isolated : ¬ ∀ᶠ u in 𝓝 0, gap s.G s.a.σ 0 u = 0 := by
  intro h
  have t := s.arrive_P.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
  have b : Tendsto (fun u => s.a.σ * u) (𝓝 0) (𝓝 0) :=
    CAt.arrive (n := ∞) (by cd) (mul_zero _)
  have ev : ∀ᶠ u : ℝ in 𝓝 0, u = 0 := by
    filter_upwards [h, t.eventually s.iso, s.seam, b.eventually s.seam] with u e iso l r
    have f : reverse (s.P (0, u)) = s.P (0, s.a.σ * u) := by
      rw [P, P, ← reversal]
      apply congrArg
      simp only [Axes.flip, zero_pow (by decide : 2 ≠ 0), neg_zero]
      simp only [gap, Prod.snd_zero, Prod.fst_zero] at e
      rcases s.sign with h | h <;> vector [h, e]
    have z : s.P (0, u) = s.a.pt 0 := (iso ⟨l, f.symm ▸ r⟩).trans s.a.center.symm
    exact congrArg Prod.fst
      ((s.a.chart_pt s.k _).symm.trans ((congrArg _ z).trans (s.a.chart_pt s.k 0)))
  have n : ∀ᶠ u : ℝ in 𝓝[≠] 0, u ≠ 0 := eventually_mem_nhdsWithin
  obtain ⟨_, ne, eq⟩ := (n.and (ev.filter_mono nhdsWithin_le_nhds)).exists
  exact ne eq

lemma ready : Surface.Ready s.m s.M s.h s.H s.L s.K (s.a.r, 0) where
  left := s.leg.toToShore
  right := by rw [reverse_axis]; exact s.leg.toToShore
  pos := s.pos
  time := by rw [reverse_axis]; exact add_pos s.leg.pos s.leg.pos

lemma valid : ∀ᶠ p in 𝓝 (0 : Plane × Plane), ∀ L : Plane → Plane,
    L p.1 = p.2 → CAt ∞ L p.1 → (∀ᶠ x in 𝓝 p.1, s.frame.Match x (L x)) →
    (dock s.H s.m s.h).valid (s.frame.data ∘ L) p.1 := by
  have h := s.both (P := fun q _ y => (s.L.even q).1 = y) s.levels.level
  have r := s.a.arrive.eventually s.ready.eventually
  filter_upwards [h.eventually_nhds, continuousAt_snd.eventually r] with p e g L hit c m
  refine Surface.valid (M := s.M) (T := s.a.pt ∘ L) s.mid s.hm ?_ ((s.a.smooth _).comp _ c) ?_
  · rw [Function.comp_apply, hit]
    exact g
  · filter_upwards [m, (tendsto_id.prodMk_nhds (c.arrive hit)).eventually e] with x m' e'
    exact Prod.ext (e' m').1 (e' m').2

lemma complete [QALaws] :
    AtFrame (atlas s.m s.D s.M) s.h (dock s.H s.m s.h)
      (safe s.m s.D s.M s.h) s.frame where
  sign := s.sign
  factor := s.k
  graph := ⟨s.levels.zero, s.levels.smooth, s.levels.deriv, s.phase_graph_qa.2⟩
  isolated := s.isolated
  dom := s.good_iff.mono fun _ e h => ⟨(e.mp h).1.2, (e.mp h).2.2⟩
  axis := by
    filter_upwards [s.good_iff] with q e z
    rw [e]
    have p : s.a.pt q = ((s.a.pt q).1, 0) := Prod.ext rfl z
    rw [p, reverse_axis, and_self]
    rfl
  smooth := (Surface.smooth_data s.ready.left s.ready.right).pre (s.a.smooth _) s.a.center
  valid := s.valid
  past := by
    have b : QA 3 (fun p : Plane => s.a.σ * p.2) 0 := of_cd_qa (by decide) (by cd)
    have a : QA 3 s.transport (s.a.σ * 0) := (mul_zero s.a.σ).symm ▸ s.transport_qa
    have c := post_qa (QA.comp (f := fun p => s.a.σ * p.2) a b) (adj N).contDiff.contDiffAt
    exact c
  future := QA.analytic_comp (f := s.transport) s.transport_qa s.special_origin.unit.analytic
  relation := s.relation

end Scene

public theorem frame_exists [QALaws] (s : ShoreSpec) (mid : MiddleSpec)
    {m : Wedge} (hm : m.Pos) {D M : Wall} {h : ℝ} (hh : h < 0)
    {H : Harbor} (hs : H.split = D.split) (hp : H.ParaAt m h)
    (hc : IsCompact (doubles m D M h)) {r : ℝ} (g : (r, 0) ∈ doubles m D M h) :
    ∃ F, AtFrame (Wave.atlas m D M) h (dock H m h) (safe m D M h) F ∧ F.r = r := by
  obtain ⟨L, K, leg⟩ := s.para hm hh hs hp g.1
  obtain ⟨relab, e⟩ := hp.relabel .future
  obtain ⟨a, rfl, sign, k, G, levels⟩ := setup_levels leg
  let data : Scene := ⟨m, D, M, h, H, L, K, a, G, relab, s, mid, hm, hs, leg, g.1.1.1,
    s.isolated hm hh hc g, sign, k, levels, e⟩
  exact ⟨_, data.complete, rfl⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate
