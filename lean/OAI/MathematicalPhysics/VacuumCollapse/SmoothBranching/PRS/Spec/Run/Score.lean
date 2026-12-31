module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Run.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Run.Unison
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Turn.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Holo

/-!
# Stages of the scatterer

Following PRS I.C.3, I.C.5 (compare SB Rb), solve the two-power system
on (0, r] in the potential x. We start at a fixed edge r with the
turn operator as initial data. This is done also for local complex
extensions; each gives one stage for meromorphic continuation.

The choice of edge can be common for the whole analytic arc.
So stages agree at actual amplitudes by ODE uniqueness.
In particular the horizon outputs in the right half-plane are
unambiguous.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Run

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open Set Filter Function Wing Polaris Sphere
open scoped Topology ContDiff FastInstances FastInstances.Normed Tempo Presto Allegro

/-! ## Linear evolution on intervals -/

namespace Play

open Volterra

variable {U E X : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    {S : Set X} {I : Set ℝ} {r : ℝ}

private structure Hol {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (S : Set X) (I : Set ℝ) (f : X → ℝ → G) : Prop where
  cont : ContinuousOn (uncurry f) (S ×ˢ I)
  diff : ∀ t ∈ I, DifferentiableOn ℂ (fun x => f x t) S

private theorem Hol.curve {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : X → ℝ → G} (h : Hol S I f) {x} (hx : x ∈ S) :
    ContinuousOn (f x) I :=
  h.cont.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hx, ht⟩)

private theorem apply_der {f : ℝ → U →L[ℂ] E} {a : ℂ} {M : E →L[ℂ] E} (v : U)
    (h : HasDerivWithinAt f ((a • M).comp (f r)) I r) :
    HasDerivWithinAt (fun x => f x v) (a • M (f r v)) I r :=
  ((ContinuousLinearMap.apply ℂ E v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt r h

omit [NormedSpace ℝ E] in
private theorem apply_lim {f : ℝ → U →L[ℂ] E} {L : E →L[ℂ] X}
    {R : U →L[ℂ] X} {l : Filter ℝ} (v : U) (h : Tendsto (fun x => L.comp (f x)) l (𝓝 R)) :
    Tendsto (fun x => L (f x v)) l (𝓝 (R v)) :=
  by
    have a : Continuous (fun g : U →L[ℂ] X => g v) :=
      continuous_id.clm_apply continuous_const
    have m := (a.tendsto R).comp h
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply] using m

private theorem ivp_hol [CompleteSpace E] {A : X → ℝ → E →L[ℂ] E} {v : X → E}
    (hs : IsOpen S) (hi : I.OrdConnected) (hr : r ∈ I)
    (ha : Hol S I A) (hv : DifferentiableOn ℂ v S) :
    Hol S I (fun x => ivpOn r (A x) (v x) 0) := by
  let Y := fun x => ivpOn r (A x) (v x) 0
  suffices ∀ t ∈ I, DifferentiableOn ℂ (fun x => Y x t) S ∧
      ∀ x ∈ S, ContinuousWithinAt (uncurry Y) (S ×ˢ I) (x, t) from
    ⟨fun _ h => (this _ h.2).2 _ h.1, fun _ ht => (this _ ht).1⟩
  intro t ht
  obtain ⟨a, b, sub, near, tm, rm⟩ := compact_nhd hi hr ht
  let B x := ContinuousMap.mkD (fun u : Icc a b => A x u) 0
  have db : DifferentiableOn ℂ B S :=
    Holo.mkD hs
      (ha.cont.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd)).continuousOn
          fun z hz => ⟨hz.1, sub z.2.property⟩)
      (fun u => ha.diff _ (sub u.property))
  let Z x := ivp rm (B x) (v x) 0
  have dz : DifferentiableOn ℂ Z S :=
    (differentiable_ivp rm).comp_differentiableOn (db.prodMk (hv.prodMk (differentiableOn_const 0)))
  have ab := tm.1.trans tm.2
  have eq {x u} (hx : x ∈ S) (hu : u ∈ Icc a b) : Y x u = Z x (projIcc a b ab u) := by
    have c : ContinuousOn (A x) (Icc a b) :=
      ha.cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ h => ⟨hx, sub h⟩
    have d : Continuous (fun u : Icc a b => A x u) := c.domRestrict
    dsimp only [Y, Z, B]
    rw [ivpOn_eq_ivp rm c (show ContinuousOn 0 _ from continuousOn_const) (v x) hu,
      ContinuousMap.mkD_of_continuous d, atTime_eq _ ab]
    rfl
  constructor
  · exact ((ContinuousMap.evalCLM ℂ (M := E)
      (projIcc a b ab t)).differentiable.comp_differentiableOn dz).congr
      (fun _ hx => eq hx tm)
  intro x hx
  have cz : ContinuousAt Z x := dz.continuousOn.continuousAt (hs.mem_nhds hx)
  refine ContinuousWithinAt.congr_of_eventuallyEq_of_mem (((cz.comp (x := (x, t)) continuousAt_fst).eval
    ((continuous_projIcc (h := ab)).comp continuous_snd).continuousAt).continuousWithinAt)
      ?_ ⟨hx, ht⟩
  have k : Tendsto Prod.snd (𝓝[S ×ˢ I] (x, t)) (𝓝[I] t) :=
    continuous_snd.continuousWithinAt.tendsto_nhdsWithin (fun _ h => h.2)
  filter_upwards [self_mem_nhdsWithin, k near] with z hz hu
  exact eq hz.1 hu

variable [CompleteSpace E]

private def evol (r : ℝ) (A : ℝ → E →L[ℂ] E) (v : U →L[ℂ] E) :=
  ivpOn r (fun t => ContinuousLinearMap.compL ℂ U E E (A t)) v 0

private theorem evol_start (A : ℝ → E →L[ℂ] E) (v : U →L[ℂ] E) :
    evol r A v r = v :=
  ivpOn_start _

private theorem evol_der {A : ℝ → E →L[ℂ] E} (v : U →L[ℂ] E)
    (hi : I.OrdConnected) (hr : r ∈ I) (ha : ContinuousOn A I)
    {t} (ht : t ∈ I) :
    HasDerivWithinAt (evol r A v) ((A t).comp (evol r A v t)) I t := by
  have c := (ContinuousLinearMap.compL ℂ U E E).continuous.comp_continuousOn ha
  have d := ivpOn_deriv hi hr c (show ContinuousOn 0 _ from continuousOn_const) v ht
  rw [Pi.zero_apply, add_zero] at d
  exact d

private theorem evol_hol {A : X → ℝ → E →L[ℂ] E} {v : X → U →L[ℂ] E}
    (hs : IsOpen S) (hi : I.OrdConnected) (hr : r ∈ I)
    (ha : Hol S I A) (hv : DifferentiableOn ℂ v S) :
    Hol S I (fun x => evol r (A x) (v x)) := by
  let M := ContinuousLinearMap.compL ℂ U E E
  exact ivp_hol hs hi hr ⟨M.continuous.comp_continuousOn ha.cont,
    fun _ ht => M.differentiable.comp_differentiableOn (ha.diff _ ht)⟩ hv

end Play

variable {m : ℕ}

@[expose] public section

abbrev Key (m : ℕ) := Column m × BandData m

abbrev Output (m : ℕ) := Polar m × BandData m

def traces : PacketState m →L[ℂ] Output m := (wheel m).look

theorem traces_eq (v : PacketState m) : traces v = (v.1.1, v.2.1) := rfl

/-- Weighted evolution from an edge, and limiting outputs. -/
structure Reaches (p : Pair) (i : Bool) (lam : ℂ) (r : ℝ) (ini : PacketState m)
    (out : Output m) (Y : ℝ → PacketState m) : Prop where
  start : Y r = Lens.weight (Lens.small r) ini
  der : ∀ x ∈ Ioc 0 r, HasDerivWithinAt Y
    ((x : ℂ)⁻¹ • Lens.actual p i lam x (Y x)) (Ioc 0 r) x
  bound : ∃ M, ∀ x ∈ Ioc 0 r, ‖Y x‖ ≤ M
  tends : Tendsto (fun x => traces (Y x)) (𝓝[>] 0) (𝓝 out)

/-- Turn and collar realization of a scattering matrix. -/
structure Record (p : Pair) (i : Bool) (lam : ℂ) (r : ℝ)
    (seed : Seed m) (N : ℝ → Turn.Box m) (W : Scatter m) : Prop where
  valid : p.Valid
  hre : 0 ≤ lam.re
  hr : r ∈ Ioo 0 1
  carries : Turn.Carries p i lam N
  cont : ContinuousOn (fun x : ℝ => (x : ℂ)⁻¹ • Lens.actual (m := m) p i lam x) (Ioc 0 r)
  pass : ∀ v turn, ∃ Y, Reaches p i lam r (N r (seed lam v, turn)) (W (v, turn)) Y

namespace Record

variable {p : Pair} {i : Bool} {lam : ℂ} {r : ℝ} {seed : Seed m}
    {N : ℝ → Turn.Box m} {W : Scatter m} (h : Record p i lam r seed N W)
include h

theorem end_mem : r ∈ Ioc 0 r := ⟨h.hr.1, le_rfl⟩

variable {ini : PacketState m} {out : Output m} {Y Z : ℝ → PacketState m}

theorem eq_path (t : Reaches p i lam r ini out Y) (iniZ : Z r = Lens.weight (Lens.small r) ini)
    (dz : ∀ x ∈ Ioc 0 r, HasDerivWithinAt Z
      ((x : ℂ)⁻¹ • Lens.actual p i lam x (Z x)) (Ioc 0 r) x) :
    EqOn Y Z (Ioc 0 r) :=
  Volterra.unique_hom ordConnected_Ioc h.end_mem h.cont t.der dz (t.start.trans iniZ.symm)

theorem eq_out (t : Reaches p i lam r ini out Y) {out'} (u : Reaches p i lam r ini out' Z) :
    out = out' :=
  tendsto_nhds_unique (t.tends.congr'
    (mem_of_superset (Ioc_mem_nhdsGT h.hr.1) fun _ hx =>
      congrArg traces (h.eq_path t u.start u.der hx))) u.tends

private theorem unique {W' : Scatter m} (h' : Record p i lam r seed N W') : W = W' := by
  apply ContinuousLinearMap.ext
  rintro ⟨v, b⟩
  obtain ⟨_, t⟩ := h.pass v b
  obtain ⟨_, u⟩ := h'.pass v b
  exact h.eq_out t u

end Record

end

/-! ## Local charts -/

namespace Score

open Play Metric

private structure Song (m : ℕ) where
  G : ℝ → Pair
  i : Bool
  L : ℝ
  arc : Pair.Arc G i L
  seed : Seed m
  seeds : Seeds m seed
  N : Turn.Bundle m
  good : Turn.Good N

private structure Disk (s : Song m) (r : ℝ) where
  D : Set ℂ
  op : IsOpen D
  ρ : ℝ
  A : Set ℂ
  opA : IsOpen A
  σ : ℝ
  pos : 0 < σ
  ε : ℝ
  E : Pair.Arc.Ext
  good : E.Good A σ ε
  real : ∀ a : ℝ, (a : ℂ) ∈ A → E.Realizes s.i (s.G a) a
  sub : D ⊆ A
  dom : D ×ˢ ball 0 ρ ⊆ Lens.lane E A σ
  hr : r ∈ Ioo 0 1
  small : r ^ (0.005 : ℝ) < ρ
  short : r < ε
  H : ℂ × ℂ → Turn.Box m
  diffH : DifferentiableOn ℂ H (A ×ˢ univ)
  agrees : ∀ a ∈ Icc 0 s.L, (a : ℂ) ∈ A → ∀ lam, H (a, lam) = s.N (s.G a) s.i lam r

variable {r : ℝ} {s : Song m}

private theorem disks (s : Song m) :
    ∃ r, ∀ a ∈ Icc 0 s.L, ∃ d : Disk s r, (a : ℂ) ∈ d.D := by
  let P (p : ℝ × ℝ) := 0 < p.1 → ∃ d : Disk s p.1, (p.2 : ℂ) ∈ d.D
  suffices ∀ a ∈ Icc 0 s.L, ∀ᶠ p in 𝓝 (0, a), P p by
    obtain ⟨r, hr, h⟩ := Filter.nonempty_of_mem (inter_mem (self_mem_nhdsWithin (s := Ioi 0))
      (mem_nhdsWithin_of_mem_nhds (Cross.tube isCompact_Icc this)))
    exact ⟨r, fun a ha => h a ha hr⟩
  intro a ha
  obtain ⟨δ, pδ, σ, pσ, ε, pε, E, good, real⟩ := s.arc.extension a ha
  let A := ball (a : ℂ) δ
  obtain ⟨ρ, pρ, sub⟩ := Metric.mem_nhds_iff.mp ((Lens.open_lane good isOpen_ball).mem_nhds
    (Lens.origin good pσ (mem_ball_self (x := (a : ℂ)) pδ)))
  let D := A ∩ ball (a : ℂ) ρ
  have op : IsOpen D := isOpen_ball.inter isOpen_ball
  have haD : (a : ℂ) ∈ D := ⟨mem_ball_self pδ, mem_ball_self pρ⟩
  have k : ∀ᶠ r : ℝ in 𝓝 0, r ^ (0.005 : ℝ) < ρ :=
    (Real.continuousAt_rpow_const _ _ (.inr (by norm_num))).eventually
      (gt_mem_nhds (by dsimp only; rw [Real.zero_rpow (by norm_num)]; exact pρ))
  filter_upwards [continuousAt_fst.eventually k,
    continuousAt_fst.eventually (gt_mem_nhds zero_lt_one),
    continuousAt_fst.eventually (gt_mem_nhds pε),
    (Complex.continuous_ofReal.comp continuous_snd).continuousAt.eventually (op.mem_nhds haD)]
      with p kr r1 rε hb
  intro pr
  have rr : p.1 ∈ Ioo 0 1 := ⟨pr, r1⟩
  obtain ⟨H, dH, hH⟩ := s.good.hol _ rr _ _ _ _ isOpen_ball good
  refine ⟨⟨D, op, ρ, A, isOpen_ball, σ, pσ, ε, E, good, real, inter_subset_left, ?_,
    rr, kr, rε, H, dH, fun b hb h => hH b h _ (s.arc.valid b hb) _ (real b h)⟩, hb⟩
  intro z hz
  apply sub
  rw [mem_ball, Prod.dist_eq, max_lt_iff]
  exact ⟨hz.1.2, hz.2⟩

public theorem norm_powers {b : ℂ} (hb : 0.995 ≤ b.re) {x : ℝ} (hx : x ∈ Ioc 0 1) :
    ‖powers b x‖ ≤ x ^ (0.005 : ℝ) := by
  have k {z : ℂ} (h : 0.005 ≤ z.re) : ‖(x : ℂ) ^ z‖ ≤ x ^ (0.005 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx.1]
    exact Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 h
  apply max_le
  · exact k (by norm_num)
  · exact k (by norm_num; linarith only [hb])

namespace Disk

variable (d : Disk s r)

private abbrev set := d.D ×ˢ (univ : Set ℂ)

private def opL (p q : ℂ × ℂ) : Lens.Field m := Lens.ez d.E (p, q) - Lens.ez d.E (p, 0)

private def pair (p : ℂ × ℂ) (x : ℝ) := (p, powers (d.E.b p.1) x)

private def opAstep (p : ℂ × ℂ) (x : ℝ) : Lens.Field m :=
  (x : ℂ)⁻¹ • Lens.ez d.E (d.pair p x)

private def begin (p : ℂ × ℂ) : Key m →L[ℂ] PacketState m :=
  via (Lens.weight (Lens.small r)) (via (d.H p) (joinL (via (s.seed p.2) fstL) sndL))

private def yMap (p : ℂ × ℂ) := evol r (d.opAstep p) (d.begin p)

private def stage : Stage (wheel m) :=
  ⟨r, d.ρ, d.E.b, d.opL, d.yMap⟩

include d in
private theorem edge : r ∈ Ioc 0 r := ⟨d.hr.1, le_rfl⟩

variable {p : ℂ × ℂ} {x : ℝ}

private theorem lane (hp : p ∈ d.set) (hx : x ∈ Ioc 0 r) :
    (p.1, powers (d.E.b p.1) x) ∈ Lens.lane d.E d.A d.σ := by
  refine d.dom ⟨hp.1, mem_ball_zero_iff.mpr ?_⟩
  exact ((norm_powers (d.good.b_lo _ (d.sub hp.1)).le ⟨hx.1, hx.2.trans d.hr.2.le⟩).trans
    (Real.rpow_le_rpow hx.1.le hx.2 (by norm_num))).trans_lt d.small

private theorem cont_mul {U V W : Type} [TopologicalSpace U] [TopologicalSpace V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {f : U → V} {g : V → W} {u : U}
    {a : U → ℂ} (ha : ContinuousAt a u) (hf : ContinuousAt f u) (hg : ContinuousAt g (f u)) :
    ContinuousAt (fun z => a z • g (f z)) u :=
  ha.smul (hg.comp hf)

private theorem hol_step : Hol d.set (Ioc 0 r) d.opAstep where
  cont := by
    rintro ⟨p, x⟩ ⟨hp, hx⟩
    have c := Complex.continuous_ofReal.comp continuous_snd |>.continuousAt (x := (p, x))
    have b := (d.good.b _ (d.sub hp.1)).continuousAt.comp
      (x := (p, x)) continuousAt_fst.fst
    have slit := Complex.ofReal_mem_slitPlane.mpr hx.1
    have t : ContinuousAt (uncurry d.pair) (p, x) :=
      continuousAt_fst.prodMk ((c.cpow continuousAt_const slit).prodMk
        (c.cpow (b.sub continuousAt_const) slit))
    have u := (Lens.diff_ez (m := m) d.good d.opA (z := d.pair p x)
      (d.lane hp hx)).continuousAt
    unfold uncurry opAstep
    have v := cont_mul (f := fun z : (ℂ × ℂ) × ℝ => d.pair z.1 z.2)
      (a := fun z => (z.2 : ℂ)⁻¹)
      (c.inv₀ (Lens.cast_ne hx.1)) t u
    exact v.continuousWithinAt
  diff := by
    intro x hx p hp
    have b := (d.good.b _ (d.sub hp.1)).comp p differentiableAt_fst
    have slit := Complex.ofReal_mem_slitPlane.mpr hx.1
    have t : DifferentiableAt ℂ (fun p => d.pair p x) p :=
      differentiableAt_id.prodMk ((differentiableAt_const _).prodMk
        ((differentiableAt_const _).cpow (b.fun_sub (differentiableAt_const _)) slit))
    have u := Lens.diff_ez (m := m) d.good d.opA (z := d.pair p x) (d.lane hp hx)
    unfold opAstep
    have v := u.comp p t
    exact ((differentiableAt_const _).fun_smul v).differentiableWithinAt

private theorem step_cont (hp : p ∈ d.set) : ContinuousOn (d.opAstep p) (Ioc 0 r) :=
  d.hol_step.curve hp

private theorem hol_Y : Hol d.set (Ioc 0 r) d.yMap := by
  apply evol_hol (d.op.prod isOpen_univ) ordConnected_Ioc d.edge d.hol_step
  intro p hp
  have v := d.diffH.differentiableAt
    ((d.opA.prod isOpen_univ).mem_nhds (x := p) ⟨d.sub hp.1, hp.2⟩)
  have seed := (s.seeds.entire p.2).comp p differentiableAt_snd
  exact (Lens.link (differentiableAt_const _) (Lens.link v (Lens.joint
    (Lens.link seed (differentiableAt_const _)) (differentiableAt_const _)))).differentiableWithinAt

private theorem y_start (p : ℂ × ℂ) : d.yMap p r = d.begin p :=
  evol_start _ _

private theorem y_der (hp : p ∈ d.set) (hx : x ∈ Ioc 0 r) :
    HasDerivWithinAt (d.yMap p) ((d.opAstep p x).comp (d.yMap p x)) (Ioc 0 r) x :=
  evol_der (d.begin p) ordConnected_Ioc d.edge (d.step_cont hp) hx

private theorem coeff (hp : p ∈ d.set) (x : ℝ) :
    d.stage.coeff p x = Lens.ez d.E (d.pair p x) := by
  change Lens.diagonal (d.E.b p.1) p.2 + d.opL p (powers (d.E.b p.1) x) = _
  rw [opL, Lens.ez_diag d.good d.pos (d.sub hp.1), add_sub_cancel]
  rfl

private theorem ez_clear (p q : ℂ × ℂ) (v : BandData m) :
    (Lens.ez d.E (p, q) (0, 0, v)).2.1 = 0 := by
  rw [Lens.ez, Lens.transverse, Lens.mild_apply]
  simp only [Prod.fst_zero, Prod.snd_zero, smul_zero, map_zero, ← Prod.zero_eq_mk, add_zero]

private theorem stage_good {Z} (hz : IsOpen Z) : d.stage.Good d.D Z where
  openD := d.op
  openZ := hz
  x₀_pos := d.hr.1
  x₀_le := d.hr.2.le
  small := d.small
  re _ ha := (d.good.b_lo _ (d.sub ha)).le
  diffB _ ha := (d.good.b _ (d.sub ha)).differentiableWithinAt
  diffL z hz := by
    have u := Lens.diff_ez (m := m) d.good d.opA (z := z) (d.dom ⟨hz.1.1, hz.2⟩)
    have v := Lens.diff_ez (m := m) d.good d.opA (z := (z.1, 0))
      (Lens.origin d.good d.pos (d.sub hz.1.1))
    have k : DifferentiableAt ℂ (fun z => (z.1, (0 : ℂ × ℂ))) z :=
      differentiableAt_fst.prodMk (differentiableAt_const _)
    have t := u.fun_sub (v.comp z k)
    exact t.differentiableWithinAt
  zeroL _ _ := sub_self _
  trans p _ q _ v := by
    change (d.opL p q (0, 0, v)).2.1 = 0
    rw [opL, sub_apply, Prod.snd_sub, Prod.fst_sub, d.ez_clear, d.ez_clear, sub_self]
  contY := d.hol_Y.cont.mono (fun _ hz => ⟨⟨hz.1.1, trivial⟩, hz.2⟩)
  diffY x hx := (d.hol_Y.diff x hx).mono (fun _ hp => ⟨hp.1, trivial⟩)
  euler p hp x hx := by
    have p' : p ∈ d.set := ⟨hp.1, trivial⟩
    rw [d.coeff p']
    exact d.y_der p' hx

variable {a : ℝ} (ha : a ∈ Icc 0 s.L) (ha' : (a : ℂ) ∈ d.D) (lam : ℂ)

local notation "w" => ((a : ℂ), lam)
local notation "N₀" => s.N (s.G a) s.i lam

include ha'

private theorem agreesB : d.stage.B a = (s.G a).b s.i :=
  (d.real a (d.sub ha')).b

include ha

private theorem entry (v : Column m) (b : BandData m) :
    d.yMap w r (v, b) = Lens.weight (Lens.small r) (N₀ r (s.seed lam v, b)) := by
  rw [y_start, begin, d.agrees a ha (d.sub ha')]
  rfl

private theorem fred :
    Fred ((wheel m).block ((wheel m).look.comp (d.stage.Y w d.stage.x₀))) := by
  have eq : (wheel m).block ((wheel m).look.comp (d.stage.Y w d.stage.x₀)) =
      Turn.block (N₀ r) := by
    apply ContinuousLinearMap.ext
    intro b
    change (d.yMap w r (0, b)).2.1 = _
    rw [d.entry ha ha', map_zero, Lens.weight_apply]
    rfl
  rw [eq]
  exact (s.good.actual _ (s.arc.valid a ha) _ _).fred _ d.hr

private theorem op_real (hx : x ∈ Ioc 0 r) :
    d.opAstep w x = (x : ℂ)⁻¹ • Lens.actual (s.G a) s.i lam x := by
  have ar := d.sub ha'
  unfold opAstep pair
  rw [Lens.ez_real (s.arc.valid a ha) (d.real a ar)
    ⟨hx.1, hx.2.trans_lt d.hr.2⟩ (d.good.expand _ ar x ⟨hx.1, hx.2.trans_lt d.short⟩)]

private theorem evidence [EulerTheory] (hre : 0 ≤ lam.re) :
    ∃ W : Scatter m, Record (s.G a) s.i lam r s.seed N₀ W ∧
      Tendsto (fun x => traces.comp (d.yMap w x)) (𝓝[>] 0) (𝓝 W) := by
  have mem : w ∈ d.set := ⟨ha', trivial⟩
  have hp := s.arc.valid a ha
  have lo : 0.5 ≤ (d.stage.B a * (1+lam)).re := by
    rw [d.agreesB ha', Complex.re_ofReal_mul, Complex.add_re, Complex.one_re]
    exact le_trans (by norm_num) (one_le_mul_of_one_le_of_one_le
      (hp.one_le_b _) (le_add_of_nonneg_right hre))
  have scope : (∃ M, ∀ x ∈ Ioc 0 r, ‖d.yMap w x‖ ≤ M) ∧
      (∃ W : Key m →L[ℂ] Output m,
        Tendsto (fun x => traces.comp (d.yMap w x)) (𝓝[>] 0) (𝓝 W)) :=
    EulerTheory.trace (d.stage_good isOpen_univ) mem lo
  obtain ⟨⟨M, hM⟩, W, h⟩ := scope
  refine ⟨W, ⟨hp, hre, d.hr, s.good.actual _ hp _ _,
    (d.step_cont mem).congr (fun _ hx => (d.op_real ha ha' lam hx).symm), ?_⟩, h⟩
  intro v b
  refine ⟨fun x => d.yMap w x (v, b), d.entry ha ha' lam v b, ?_, ⟨M * ‖(v, b)‖, fun x hx =>
    (d.yMap w x).le_of_opNorm_le (hM x hx) _⟩, ?_⟩
  · intro x hx
    have c := d.y_der mem hx
    rw [d.op_real ha ha' lam hx] at c
    exact apply_der (v, b) c
  · exact apply_lim (v, b) h

end Disk

private theorem score [EulerTheory] (s : Song m) :
    ∃ (W : ℝ → ℂ → Scatter m) (r : ℝ),
      Schedule (m := wheel m) s.L (fun a => (s.G a).b s.i) W ∧
        ∀ a ∈ Icc 0 s.L, ∀ lam : ℂ, 0 ≤ lam.re →
          Record (s.G a) s.i lam r s.seed (s.N (s.G a) s.i lam) (W a lam) := by
  obtain ⟨r, h⟩ := disks s
  have existsRec (a) (ha : a ∈ Icc 0 s.L) (lam : ℂ) (hre : 0 ≤ lam.re) :
      ∃ W, Record (s.G a) s.i lam r s.seed (s.N (s.G a) s.i lam) W := by
    obtain ⟨d, k⟩ := h a ha
    obtain ⟨W, w, _⟩ := d.evidence ha k lam hre
    exact ⟨W, w⟩
  choose! W hW using existsRec
  refine ⟨W, r, ⟨s.arc.pos.le, fun a ha => (s.arc.valid a ha).one_le_b _, ?_⟩, hW⟩
  intro a₀ ha₀ R _
  obtain ⟨d, k⟩ := h a₀ ha₀
  refine ⟨_, _, k, d.stage_good isOpen_ball, fun _ _ ha' => d.agreesB ha',
    fun _ ha ha' lam _ => d.fred ha ha' lam, ?_⟩
  intro a ha ha' lam _ hre
  obtain ⟨V, v, t⟩ := d.evidence ha ha' lam hre
  rw [(hW a ha lam hre).unique v]
  exact t

end Score

/-- Scattering and its Polaris analytic schedule, with real realization
given by `Record`. -/
public theorem score [EulerTheory] [Turn.API] {G : ℝ → Pair} {i : Bool} {L : ℝ}
    (arc : Pair.Arc G i L) {seed : Seed m} (seeds : Seeds m seed) :
    ∃ (W : ℝ → ℂ → Scatter m) (r : ℝ),
      Schedule (m := wheel m) L (fun a => (G a).b i) W ∧
        ∀ a ∈ Icc 0 L, ∀ lam : ℂ, 0 ≤ lam.re →
          ∃ N, Record (G a) i lam r seed N (W a lam) := by
  obtain ⟨N, good⟩ := Turn.API.kernel m
  obtain ⟨W, r, u, h⟩ := Score.score ⟨G, i, L, arc, seed, seeds, N, good⟩
  exact ⟨W, r, u, fun a ha lam hre => ⟨_, h a ha lam hre⟩⟩

/-! ## Returning to classical profiles

The analytic stage worked on continuous packet data. We need to
recover higher energy regularity from the transverse trace,
even in the weak horizon regime (in order to realize potential
kernel elements).

Use clock t = x^.01. The transverse equation is a regular
single-energy equation whose coefficients factor smoothly through
some continuous paths and energy. The potentially bad metric factor
is absorbed into one such path, by the weight bound.
-/

namespace Clock

private theorem der_left {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {a b : ℝ} (lt : a < b)
    (cf : ContinuousOn f (Icc a b)) (cg : ContinuousOn g (Icc a b))
    (h : ∀ t ∈ Ioc a b, HasDerivWithinAt f (g t) (Icc a b) t)
    (t) (ht : t ∈ Icc a b) :
    HasDerivWithinAt f (g t) (Icc a b) t := by
  rcases ht.1.eq_or_lt with rfl|l
  swap; · exact h t ⟨l, ht.2⟩
  have hd : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t :=
    fun t ht => (h t (Ioo_subset_Ioc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  refine (hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    ((cf a ht).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsGT lt) ?_).mono Icc_subset_Ici_self
  exact ((cg a ht).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT lt)).congr'
    (mem_of_superset (Ioo_mem_nhdsGT lt) (fun t ht => (hd t ht).deriv.symm))

private abbrev energies := Ioo (1.5 : ℝ) 2

variable {n : ℕ}

private def Next (p : Pair) (n : ℕ) (a b : BandData m) :=
  ContDiff ℝ n a → ContDiff ℝ n b ∧ (¬p.Live → a = 0 → b = 0)
private abbrev Gain (m : ℕ) := ℂ × State m

private def line (lam : ℂ) (g : Gain m) (c : Chord) : Trek.Line m :=
  (g.1 • c.key lam, c.emit g.2)

variable {p : Pair} {i : Bool} {lam : ℂ} {d : ℝ}

/-- A transverse channel running in clock time, including continuous extension. -/
private structure Air (p : Pair) (i : Bool) (lam : ℂ) (d : ℝ)
    (y : ℝ → ℝ) (g : ℝ → Gain m) (U : ℝ → BandData m) : Prop where
  valid : p.Valid
  pos : 0 < d
  off : ∀ t ∈ Ioc 0 d, Deck p i (y t)
  cy : ContinuousOn y (Icc 0 d)
  start : y 0 = p.c i
  cg : ContinuousOn g (Icc 0 d)
  cu : ContinuousOn U (Icc 0 d)
  der : ∀ t ∈ Ioc 0 d, ∀ e ∈ energies,
    let l := line lam (g t) (treble (p.rad i) (y t) e)
    HasDerivWithinAt (fun t => U t e) (l.1 (U t e) + l.2) (Icc 0 d) t

private theorem quiet {y} (hs : Site p i y) {e} (he : e ∈ energies) (hv : ¬p.Live) :
    (treble (p.rad i) y e).emit (m := m) = 0 := by
  have pos : 0 < tr.z ((p.rad i).q y) e := tr_pos hs.base he.1
  apply Chord.emit_zero
  apply particle_f_zero hs.valid hs.lt
  refine le_antisymm (le_of_not_gt fun h => hv (((hs.valid.gas i y hs.lt _ pos).mp h).1))
    ((hs.valid.frozen i y hs.lt).f_nonneg _)
variable {y : ℝ → ℝ} {g : ℝ → Gain m} {U : ℝ → BandData m}

private theorem Air.site (h : Air p i lam d y g U) {t} (ht : t ∈ Icc 0 d) : Site p i (y t) := by
  rcases ht.1.eq_or_lt with e|l
  · rw [← e, h.start]; exact site_center h.valid _
  exact (h.off t ⟨l, ht.2⟩).toSite

private theorem Air.carry {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (h : Air p i lam d y g U) {a b} (left : 0 ≤ a) (right : b ≤ d) (lt : a < b)
    {K' : ℝ → H} {C : H × ℝ → Chord}
    (cp : ContinuousOn K' (Icc a b))
    (cd : ∀ t ∈ Icc a b, ∀ e ∈ energies,
      ContDiffAt ℝ n C (K' t, e) ∧ C (K' t, e) = treble (p.rad i) (y t) e) :
    Next p n (U a) (U b) := by
  let path t := (g t, K' t)
  let L (z : (Gain m × H) × ℝ) := line lam z.1.1 (C (z.1.2, z.2))
  have sub := Icc_subset_Icc left right
  have ok : ContinuousOn path (Icc a b) := (h.cg.mono sub).prodMk cp
  have cl t (ht : t ∈ Icc a b) e (he : e ∈ energies) :
      ContDiffAt ℝ n L (path t, e) := by
    have z := (cd t ht e he).1.comp (path t, e) (contDiffAt_fst.snd.prodMk contDiffAt_snd)
    exact (contDiffAt_fst.fst.fst.smul (cd_key z lam)).prodMk
      (Boot.act (feed_cd Chord.cd_emit z) contDiffAt_fst.fst.snd)
  have c e (he : e ∈ energies) : ContinuousOn (fun t => L (path t, e)) (Icc a b) :=
    fun t ht => (cl t ht e he).continuousAt.comp_continuousWithinAt (f := fun t => (path t, e))
      ((ok t ht).prodMk continuousWithinAt_const)
  have der e (he : e ∈ energies) :
      ∀ t ∈ Icc a b, HasDerivWithinAt (fun t => U t e)
        ((L (path t, e)).1 (U t e) + (L (path t, e)).2) (Icc a b) t := by
    have u : ContinuousOn (fun t => U t e) (Icc a b) :=
      ((Packet.eval e).continuous.comp_continuousOn (h.cu.mono sub)).congr
        (fun _ _ => (Packet.eval_apply ..).symm)
    refine der_left lt u (((c _ he).fst.clm_apply u).add (c _ he).snd) ?_
    intro t ht
    dsimp only [L, path]
    rw [(cd t (Ioc_subset_Icc_self ht) e he).2]
    exact (h.der t ⟨left.trans_lt ht.1, ht.2.trans right⟩ e he).mono sub
  have k : K ⊆ energies := fun _ => Lens.energy_mem
  intro init
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro e
    by_cases he : e ∈ energies
    · apply Unison.carry (a := a) (Y := fun t e => U t e) (path := path)
        (A := fun z => (L z).1) (g := fun z => (L z).2)
      · rwa [uIcc_of_le lt.le]
      · rw [uIcc_of_le lt.le]; exact fun t ht => (cl t ht e he).fst
      · rw [uIcc_of_le lt.le]; exact fun t ht => (cl t ht e he).snd
      · exact init.contDiffAt
      · rw [uIcc_of_le lt.le]; exact mem_of_superset (isOpen_Ioo.mem_nhds he) (fun _ h => der _ h)
    have no : e ∉ K := fun hk => he (k hk)
    exact contDiffAt_const.congr_of_eventuallyEq
      (mem_of_superset (isClosed_Icc.isOpen_compl.mem_nhds no) fun _ h =>
        Packet.vanish _ (fun l => h (Ioo_subset_Icc_self l)))
  · intro hv eqa
    apply Packet.ext_band
    intro e he
    rw [Packet.zero_apply]
    exact Volterra.unique ordConnected_Icc (left_mem_Icc.mpr lt.le)
      (c _ (k he)).fst (der _ (k he)) (z := fun _ => 0)
      (fun t ht => by
        have z : (L (path t, e)).2 = 0 := by
          dsimp only [L, path, line]
          rw [(cd t ht e (k he)).2, quiet (h.site (sub ht)) (k he) hv, zero_apply]
        rw [map_zero, z, add_zero]
        exact hasDerivWithinAt_const ..)
      (by rw [eqa, Packet.zero_apply]) (right_mem_Icc.mpr lt.le)

private abbrev Air.Tape := ℝ × ℝ × ℝ × (ℝ × ℝ × ℝ)

private def Air.sound (F : (ℝ × ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ) (w : Tape × ℝ) : Chord :=
  let q := w.1.1
  let R := w.1.2.2.1
  let j := F (w.1.2.2.2, w.2)
  let z : ℂ := tr.z q w.2
  (((1, w.1.2.1), tr.pace q w.2, (R : ℂ)^2 * (gap q w.2 : ℂ)⁻¹),
    (z, z⁻¹, w.2), (j.1 : ℂ), (j.2.1 : ℂ), (j.2.2 : ℂ))

private theorem short {P : ℝ → Prop} (hd : 0 < d) (h : ∀ᶠ t in 𝓝[Icc 0 d] 0, P t) :
    ∃ a, 0 < a ∧ a < d ∧ ∀ t ∈ Icc 0 a, P t := by
  obtain ⟨s, hs, sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h
  obtain ⟨l, r, e, k⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  obtain ⟨a, pa, f⟩ := exists_between (lt_min hd e.2)
  obtain ⟨ad, ar⟩ := lt_min_iff.mp f
  exact ⟨a, pa, ad, fun t ht =>
    sub ⟨k ⟨e.1.trans_le ht.1, ht.2.trans_lt ar⟩, ht.1, ht.2.trans ad.le⟩⟩

private theorem Air.next (h : Air p i lam d y g U) (n : ℕ) : Next p n (U 0) (U d) := by
  let G := p.rad i
  obtain ⟨K', F, hk⟩ := h.valid.transverse i
  have zero := h.cy 0 (left_mem_Icc.mpr h.pos.le)
  rw [ContinuousWithinAt, h.start] at zero
  have ev := zero.eventually hk
  obtain ⟨a, pa, ad, e⟩ := short h.pos ev
  have tail : Next p n (U a) (U d) :=
    h.carry pa.le le_rfl ad (C := uncurry (treble G))
      (h.cy.mono (Icc_subset_Icc pa.le le_rfl))
      (fun t ht _ he => by
        have d' := h.off t ⟨pa.trans_le ht.1, ht.2⟩
        exact ⟨cd_treble (d'.rad _) d'.base he.1, rfl⟩)
  suffices Next p n (U 0) (U a) from fun init => by
    have l := this init
    have r := tail l.1
    exact ⟨r.1, fun hv z => r.2 hv (l.2 hv z)⟩
  let k (t : ℝ) : Tape := (G.q (y t), G.l (y t), G.R (y t), K' (y t))
  have sub := Icc_subset_Icc (le_refl 0) ad.le
  refine h.carry le_rfl ad.le pa (K' := k) (C := sound F) ?_ ?_
  · intro t ht
    have l := (h.site (sub ht)).lt
    have fr := h.valid.frozen i _ l
    exact (fr.dq.continuousAt.prodMk ((h.valid.dl i _ l).continuousAt.prodMk
      (fr.dR.continuousAt.prodMk (e t ht).1))).comp_continuousWithinAt
      ((h.cy.mono sub) t ht)
  intro t ht u hu
  obtain ⟨cd, eq⟩ := (e t ht).2 _ hu
  refine ⟨?_, by dsimp only [sound, k]; rw [eq]; rfl⟩
  have v := contDiffAt_fst (p := (k t, u)) (𝕜 := ℝ) (n := n)
  have q := v.fst
  have c : tr.Chart (G.q (y t)) u := ⟨(h.site (sub ht)).base, hu.1, by simp⟩
  have z := cplx (c.cd_z q contDiffAt_snd)
  have w := (cplx (cd_gap q contDiffAt_snd c.base c.wide)).inv
    (Complex.ofReal_ne_zero.mpr (gap_pos c.base c.wide).ne')
  have j := (cd.of_le (show (n : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).comp
    (k t, u) (v.snd.snd.snd.prodMk contDiffAt_snd)
  exact ((contDiffAt_const.prodMk (cplx v.snd.fst)).prodMk
    ((cplx (cd_pace tr q contDiffAt_snd c.base c.wide)).prodMk (((cplx v.snd.snd.fst).pow _).mul w))).prodMk
      ((z.prodMk ((z.inv (Complex.ofReal_ne_zero.mpr c.pos.ne')).prodMk (cplx contDiffAt_snd))).prodMk
        ((cplx j.fst).prodMk ((cplx j.snd.fst).prodMk (cplx j.snd.snd))))

variable {t r : ℝ}

private theorem nb (ht : 0 < t) : Ioc 0 d ∈ 𝓝[Icc 0 d] t := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)] with x hx h
  exact ⟨h, hx.2⟩

public theorem extend {E : Type*} [TopologicalSpace E] {f : ℝ → E}
    (c : ContinuousOn f (Ioc 0 d)) (h : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) :
    ContinuousOn f (Icc 0 d) := by
  intro t ht
  rcases ht.1.eq_or_lt with e|l
  · subst t
    have k : ContinuousWithinAt f (insert 0 (Ioi 0)) 0 := continuousWithinAt_insert_self.mpr h
    exact k.mono (fun _ ht => ht.1.eq_or_lt.imp Eq.symm id)
  exact (c t ⟨l, ht.2⟩).mono_of_mem_nhdsWithin (nb l)

private def clock (t : ℝ) := t^100

private theorem small_clock (ht : 0 ≤ t) : Lens.small (clock t) = t := by
  have k := Complex.ofReal_cpow (pow_nonneg ht 100) 0.01
  rw [← Real.rpow_natCast_mul ht] at k
  unfold Lens.small clock
  norm_num at k ⊢
  exact k.symm

private theorem exists_clock (pr : 0 < r) : ∃ d, 0 < d ∧ clock d = r := by
  refine ⟨r ^ (0.01 : ℝ), Real.rpow_pos_of_pos pr _, ?_⟩
  rw [clock, ← Real.rpow_mul_natCast pr.le]
  norm_num

private theorem clock_cont : Continuous clock := continuous_id.pow 100

private theorem clock_zero : clock 0 = 0 := zero_pow (by decide)

private theorem clock_maps : MapsTo clock (Ioc 0 d) (Ioc 0 (clock d)) :=
  fun _ ht => ⟨pow_pos ht.1 _, pow_le_pow_left₀ ht.1.le ht.2 _⟩

private theorem clock_lim : Tendsto clock (𝓝[>] 0) (𝓝[>] 0) := by
  have k : MapsTo clock (Ioi 0) (Ioi 0) := fun _ ht => mem_Ioi.mpr (pow_pos (mem_Ioi.mp ht) 100)
  simpa only [clock_zero] using (clock_cont.continuousWithinAt (x := 0)).tendsto_nhdsWithin k

variable {Y : ℝ → PacketState m} {ini : PacketState m} {out : Output m}

private def airY (p : Pair) (i : Bool) (t : ℝ) := p.yOf i (clock t)

private def airC (p : Pair) (i : Bool) (t : ℝ) : ℂ :=
  100 * ((p.rad i).k (airY p i t) : ℂ)⁻¹

private def softened (Y : ℝ → PacketState m) (t : ℝ) :=
  (t : ℂ)^49 • Y (clock t)

private def airG (p : Pair) (i : Bool) (Y : ℝ → PacketState m) (t : ℝ) : Gain m :=
  (airC p i t * (t : ℂ)^99, airC p i t • Lens.mild t (softened Y t))

private def airU (Y : ℝ → PacketState m) (out : Output m) (t : ℝ) :=
  if 0 < t then (Y (clock t)).2.1 else out.2

variable (hp : p.Valid) (hd : 0 < d) (dx : clock d < 1)
    (h : Reaches p i lam (clock d) ini out Y)

include h in
private theorem circle : ContinuousOn (fun t => Y (clock t)) (Ioc 0 d) :=
  (show ContinuousOn Y (Ioc 0 (clock d)) from
    fun x hx => (h.der x hx).continuousWithinAt).comp clock_cont.continuousOn clock_maps

include h in
private theorem contU : ContinuousOn (airU Y out) (Icc 0 d) := by
  refine extend ((circle h).snd.fst.congr (fun _ ht => ite_eq_left ht.1)) ?_
  rw [airU, ite_eq_right (lt_irrefl _)]
  exact (h.tends.snd_nhds.comp clock_lim).congr'
    (mem_of_superset self_mem_nhdsWithin (fun _ ht => (ite_eq_left (mem_Ioi.mp ht)).symm))

include h hd in
private theorem cont_soft : ContinuousOn (softened Y) (Icc 0 d) := by
  have c : Continuous (fun t : ℝ => (t : ℂ)^49) := Complex.continuous_ofReal.pow 49
  refine extend (c.continuousOn.smul (circle h)) ?_
  rw [softened, Complex.ofReal_zero, zero_pow (by decide), zero_smul,
    tendsto_zero_iff_norm_tendsto_zero]
  obtain ⟨M, hM⟩ := h.bound
  have l : Tendsto (fun t : ℝ => ‖(t : ℂ)^49‖ * M) (𝓝[>] 0) (𝓝 0) := by
    simpa using! ((c.norm.mul continuous_const (g := fun _ => M)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ l
  filter_upwards [Ioc_mem_nhdsGT hd] with t ht
  rw [softened, norm_smul]
  exact mul_le_mul_of_nonneg_left (hM _ (clock_maps ht)) (norm_nonneg _)
include h

private theorem derU (ht : t ∈ Ioc 0 d) :
    let T := music (m := m) (treble (p.rad i) (airY p i t))
    let g := airG p i Y t
    HasDerivWithinAt (airU Y out)
      (g.1 • T.wheel lam (airU Y out t) + T.spray g.2) (Icc 0 d) t := by
  have dY := (h.der _ (clock_maps ht)).scomp t (h := clock)
    (hasDerivAt_pow 100 t).hasDerivWithinAt clock_maps
  have du := ((Lens.clear (m := m)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t dY
  have a : airU Y out t = (Y (clock t)).2.1 := ite_eq_left ht.1
  refine (HasDerivWithinAt.mono_of_mem_nhdsWithin ?_ (nb ht.1))
  refine ((du.congr_of_mem (f₁ := airU Y out) (fun _ ht => ite_eq_left ht.1) ht).congr_deriv ?_)
  rw [a, Lens.actual]
  have k (v : PacketState m) (a : ℝ) (b : ℂ) :
      Lens.clear.restrictScalars ℝ (a • b • v) = a • b • v.2.1 := rfl
  rw [k, Lens.transverse, small_clock ht.1.le]
  have sc (z a : ℂ) (hne : z ≠ 0) (v w : BandData m) :
      (100*z^99) • (z^100)⁻¹ • a • (z^100 • v + z^50 • w) =
        (100*a*z^99) • v + (100*a) • z^49 • w := by
    simp only [smul_smul, smul_add]
    refine congrArg₂ (· + ·) (congrArg (· • v) ?_) (congrArg (· • w) ?_) <;> field_simp
  rw [← Complex.coe_smul, Complex.ofReal_mul, Complex.ofReal_pow,
    show ((clock t : ℝ) : ℂ) = (t : ℂ)^100 from Complex.ofReal_pow t _,
    show (((100 : ℕ) : ℝ) : ℂ) = 100 by norm_num, show 100 - 1 = 99 from rfl,
    sc _ _ (Lens.cast_ne ht.1)]
  simp only [airG, softened, map_smul]
  rfl

include hp hd dx

private theorem from_reaches : Air p i lam d (airY p i) (airG p i Y) (airU Y out) := by
  have nx {t} (ht : t ∈ Icc 0 d) : 0 ≤ clock t := pow_nonneg ht.1 _
  have off t (ht : t ∈ Ioc 0 d) : Deck p i (airY p i t) :=
    Lens.deck hp i ⟨(clock_maps ht).1, (clock_maps ht).2.trans_lt dx⟩
  have cy : ContinuousOn (airY p i) (Icc 0 d) :=
    fun _ ht => ((hp.deriv_yOf i (nx ht)).continuousAt.comp (f := clock)
      clock_cont.continuousAt).continuousWithinAt
  refine ⟨hp, hd, off, cy, by rw [airY, clock_zero, hp.yOf_zero], ?_, contU h, ?_⟩
  · have c : ContinuousOn (airC p i) (Icc 0 d) := by
      intro t ht
      have y : airY p i t ≤ p.c i := hp.yOf_le i (nx ht)
      have k := (hp.frozen i _ (y.trans_lt (hp.c_lt i))).dk.continuousAt
      have ne := Complex.ofReal_ne_zero.mpr (hp.k_neg i _ y).ne
      exact (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp k
        |>.inv₀ ne)).comp_continuousWithinAt (cy t ht)
    have k := Complex.continuous_ofReal
    exact (c.mul (k.pow _).continuousOn).prodMk
      (c.smul ((Lens.diff_mild.continuous.comp k).continuousOn.clm_apply (cont_soft hd h)))
  intro t ht e he
  have pitch := (off _ ht).pitch_tr
  have der := ((Packet.eval e).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t (derU h ht)
  have eq : ⇑((Packet.eval e).restrictScalars ℝ) = fun b : BandData m => b e :=
    funext fun _ => Packet.eval_apply ..
  rw [eq] at der
  dsimp only at der
  rw [Packet.add_apply, Packet.smul_apply, key_eq pitch.cont, pitch.spray _ he.1] at der
  exact der

omit h hd dx in
private theorem back (hr : r ∈ Ioo 0 1) (h : Reaches p i lam r ini out Y) (n : ℕ) :
    Next p n out.2 ini.2.1 := by
  obtain ⟨d, hd, rfl⟩ := exists_clock hr.1
  have v := (from_reaches hp hd hr.2 h).next n
  rw [airU, ite_eq_right (lt_irrefl _), airU, ite_eq_left hd, h.start, Lens.weight_apply] at v
  exact v

end Clock

/-! ## Profiles at real amplitudes -/

@[expose] public section

/-- Output behavior needed from a classical profile. -/
structure Listens (p : Pair) (i : Bool) (P : Profile m) (v : Output m) : Prop where
  bounded : ∃ M, ∀ᶠ x in 𝓝[>] 0, ‖Lens.view p i P x‖ ≤ M
  tends : Tendsto (fun x => traces (Lens.view p i P x)) (𝓝[>] 0) (𝓝 v)

theorem towards (p : Pair) (hp : p.Valid) (i : Bool) :
    Tendsto (p.yOf i) (𝓝[>] 0) (𝓝[<] (p.c i)) := by
  have a := (hp.deriv_yOf i (le_refl 0)).continuousAt.continuousWithinAt
    (s := Ioi 0)
  rw [← hp.yOf_zero i]
  apply a.tendsto_nhdsWithin
  rw [hp.yOf_zero]
  exact fun _ hx => hp.yOf_lt i hx

end

namespace Record

variable {p : Pair} {i : Bool} {lam : ℂ} {r : ℝ} {seed : Seed m}
    {N : ℝ → Turn.Box m} {W : Scatter m}
    (h : Record p i lam r seed N W)
    {v : Column m} {turn : BandData m} {n : ℕ} {P : Profile m}

include h

private theorem smooth_turn (cd : ContDiff ℝ n (W (v, turn)).2) : ContDiff ℝ n turn := by
  obtain ⟨_, t⟩ := h.pass v turn
  exact h.carries.regular r h.hr n _ _ (Clock.back h.valid h.hr t n cd).1

private theorem listen (inb : Inbound p i lam n seed v P) (hn : 1 ≤ n)
    (eq : Turn.snap p i P r = N r (seed lam v, turn)) :
    Listens p i P (W (v, turn)) := by
  obtain ⟨Y, t⟩ := h.pass v turn
  have red := fun y hy => (inb.2 y hy).mono hn
  have at_r : Lens.view p i P r = _ := congrArg (Lens.weight (Lens.small r)) eq
  have same : Y =ᶠ[𝓝[>] 0] Lens.view p i P := by
    filter_upwards [Ioc_mem_nhdsGT h.hr.1] with x hx
    exact h.eq_path t at_r (fun _ hx => (Lens.view_der h.valid red
      ⟨hx.1, hx.2.trans_lt h.hr.2⟩).hasDerivWithinAt) hx
  obtain ⟨M, k⟩ := t.bound
  refine ⟨⟨M, ?_⟩, t.tends.congr' (same.mono fun _ e => congrArg traces e)⟩
  filter_upwards [Ioc_mem_nhdsGT h.hr.1, same] with x hx e
  rw [← e]; exact k _ hx

private theorem realize (hn : 1 ≤ n) (cd : ContDiff ℝ n (W (v, turn)).2) :
    ∃ P, Inbound p i lam n seed v P ∧ Listens p i P (W (v, turn)) ∧
      ((∀ y ∈ Ioo (-4) (p.c i), P.IsAt y 0) → turn = 0) := by
  obtain ⟨P, s, z, d, k⟩ := h.carries.realizes n hn (seed lam v) turn (h.smooth_turn cd)
  exact ⟨P, ⟨s, z⟩, h.listen ⟨s, z⟩ hn (d r h.hr), fun f => (k f).2⟩

end Record

variable {p : Pair} {i : Bool} {lam : ℂ} {n : ℕ} {P : Profile m}

public theorem Listens.outputs {v : Output m} (h : Listens p i P v) :
    Tendsto (fun x => (P.state (p.yOf i x)).1) (𝓝[>] 0) (𝓝 v.1) ∧
    Tendsto (fun x => pack tr (p.rad i) P (p.yOf i x)) (𝓝[>] 0) (𝓝 v.2) := by
  have g := h.tends
  simp only [Lens.view, Lens.weight_apply, traces_eq] at g
  exact ⟨g.fst_nhds, g.snd_nhds⟩

private theorem Listens.unique {v : Output m} (h : Listens p i P v)
    (hp : p.Valid) (red : ∀ y ∈ Ioo (-4) (p.c i), ReducedAt (p.rad i) lam n 0 P y)
    {u : Polar m} {b : BandData m}
    (k : Tendsto (fun y => (P.state y).1) (𝓝[<] (p.c i)) (𝓝 u))
    (t : ∀ e ∈ K,
      Tendsto (fun y => P.gas y (Pair.zTr ((p.rad i).q y) e)) (𝓝[<] (p.c i)) (𝓝 (b e))) :
    v = (u, b) := by
  have c := towards p hp i
  refine Prod.ext (tendsto_nhds_unique h.outputs.1 (k.comp c)) (Packet.ext_band (fun e he => ?_))
  have g := ((Packet.eval e).continuous.tendsto v.2).comp h.outputs.2
  rw [Packet.eval_apply] at g
  refine tendsto_nhds_unique (g.congr' ?_) ((t e he).comp c)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  exact (Packet.eval_apply ..).trans (pack_chart
    (red _ (Lens.primary hp i ⟨hx.1, hx.2.trans (by norm_num)⟩)).reg
    (((Lens.deck hp i hx).both tr).chart he))

private theorem cd_zero : ContDiff ℝ n (0 : BandData m) :=
  (show ((0 : BandData m) : ℝ → Gas m) = (fun _ => 0) from
    funext (Packet.zero_apply)).symm ▸ contDiff_const

variable {r : ℝ} {seed : Seed m} {N : ℝ → Turn.Box m} {W : Scatter m}

public theorem Record.scatters (h : Record p i lam r seed N W) :
    Scatters p i lam seed W where
  captures v P inb u b k t := by
    obtain ⟨turn, g, a⟩ := h.carries.captures P _ inb.1 inb.2
    exact ⟨turn, (h.listen inb le_rfl (g r h.hr)).unique h.valid inb.2 k t,
      fun eq => a (by rw [eq, map_zero])⟩
  realizes n hn sm v turn u b eq cd := by
    obtain ⟨P, j, w, _⟩ := h.realize (show 1 ≤ n by omega) (v := v) (turn := turn)
      (by rw [eq]; exact cd)
    obtain ⟨M, g, t⟩ := Ride.left_trace ⟨p, i, lam, n, h.valid, h.hre, hn, sm⟩ j.2
    obtain ⟨e, d⟩ := Prod.mk.inj
      ((w.unique h.valid j.2 t.state.fst_nhds t.tr).symm.trans eq)
    exact ⟨P, M, j, d ▸ t, e⟩
  congr v v' b e := by
    obtain ⟨_, t⟩ := h.pass v b
    obtain ⟨_, u⟩ := h.pass v' b
    rw [e] at t
    exact h.eq_out t u
  vacuum hv := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    change ∀ b, (W (0, b)).2 = 0 → b = 0
    intro b eq
    obtain ⟨_, t⟩ := h.pass 0 b
    have k := Clock.back h.valid h.hr t 1
    rw [eq, map_zero] at k
    exact (h.carries.vacuum hv _ h.hr).1
      (((k cd_zero).2 hv rfl).trans (map_zero (Turn.block (N r))).symm)

/-! ## Reduction to a high-frequency uniqueness test -/

@[expose] public section

/-- A kernel-type profile, with full equations and view bounds. -/
structure Silent (p : Pair) (i : Bool) (lam : ℂ)
    (seed : Seed m) (v : Polar m) (P : Profile m) : Prop where
  valid : p.Valid
  re : 0 ≤ lam.re
  inb : Inbound p i lam 6 seed (v, 0) P
  full : ∀ y ∈ Ioo (-4) (p.c i), FullAt (p.rad i) lam 0 P y
  out : Listens p i P 0

def Clear (p : Pair) (i : Bool) (lam : ℂ) (seed : Seed m) : Prop :=
  ∀ v P, Silent p i lam seed v P → v = 0 ∧ ∀ y ∈ Ioo (-4) (p.c i), P.IsAt y 0

theorem Record.injective (h : Record p i lam r seed N W)
    (hc : FullCompact p i lam seed) (ok : Clear p i lam seed) :
    Injective ((W.comp (wheel m).square)) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨v, b⟩ eq
  change W ((v, 0), b) = 0 at eq
  obtain ⟨P, j, k, t⟩ := h.realize (show 1 ≤ 6 by decide)
    (v := (v, 0)) (turn := b) (by rw [eq]; exact cd_zero)
  rw [eq] at k
  obtain ⟨e, l⟩ := ok _ _ ⟨h.valid, h.hre, j, hc _ _ j, k⟩
  exact Prod.ext e (t l)

/-- No nontrivial silent profiles for high frequencies (bound uniform in amplitude). -/
def High : Prop :=
  ∀ G i L, Pair.Arc G i L →
    ∀ m seed, Seeds m seed →
      ∃ R, ∀ a ∈ Icc 0 L, ∀ lam, R < ‖lam‖ → Clear (G a) i lam seed

theorem wheel_of_high [EulerTheory] [Turn.API] (hi : High) : WheelAPI where
  scattering G i L arc m seed seeds hc := by
    obtain ⟨W, r, sch, k⟩ := score arc seeds
    obtain ⟨R, g⟩ := hi G i L arc m seed seeds
    refine ⟨W, sch, ?_, R, ?_⟩
    · intro a ha lam hre
      obtain ⟨_, h⟩ := k a ha lam hre
      exact h.scatters
    · intro a ha lam hre size
      obtain ⟨_, h⟩ := k a ha lam hre
      exact h.injective (hc a ha lam hre) (g a ha lam size)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Run
