module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.Defs
import OAI.MathematicalPhysics.NewtonianGravity.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import OAI.MathematicalPhysics.NewtonianGravity.Compactness
import OAI.MathematicalPhysics.NewtonianGravity.NC.Implicit
import OAI.MathematicalPhysics.NewtonianGravity.NC.At
import OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.Bridge
import OAI.MathematicalPhysics.NewtonianGravity.Anchor
import OAI.MathematicalPhysics.NewtonianGravity.Cycle

/-!
# Parabolic matching

We match both ends of a long excursion into finite wings. The implicit
unknowns are both narrow coordinates and the input ports (two clocks
and terminal center). The limiting sheet may use a different
parametrization, from phases and limiting center to input ports. We use
it just to verify derivative convergence and regularity for the residual;
we needn't predict it.
-/

/-!
## Implicit functions on fixed scales with analytic estimates

This part supplies an analytic estimate for local implicit solution, on
fixed scales near fixed centers (the setup e.g. in parabolic matching).
The residual tends to zero and the relevant vertical derivative converges
to an invertible map; no convergence in other directions is required.
The proof here, in finite dimensions, is a direct specialization of
the quantitative analytic inverse theorem in Common.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.AEst

open Filter Metric Asymptotics
open scoped Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed

variable {E F G ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : E} {y : F} {l : Filter ι}

theorem inverse [CompleteSpace E] {f : ι → E → F}
    (h : AEst l (fun _ => x) (fun _ => 1) f 1)
    (hy : Tendsto (fun i => f i x) l (𝓝 y)) {C : ℝ} (hc : 0 < C)
    (hi : ∀ᶠ i in l, (fderiv ℝ (f i) x).IsInvertible ∧ ‖(fderiv ℝ (f i) x).inverse‖ ≤ C) :
    ∃ g, AEst l (fun _ => y) 1 g 1 ∧
      Tendsto (fun z => g z.1 z.2) (l ×ˢ 𝓝 y) (𝓝 x) ∧
      (∀ᶠ z in l ×ˢ 𝓝 y, f z.1 (g z.1 z.2) = z.2) := by
  obtain ⟨r, hr, M, hm, hM⟩ := h.bound
  simp only [Pi.one_apply, mul_one, abs_one] at hM
  obtain ⟨δ, hd, h1, h2⟩ : ∃ δ > 0, 4 * C * δ ≤ r ∧ 64 * M * C ^ 2 * δ ≤ r ^ 2 := by
    refine ⟨min (r / (4 * C)) (r ^ 2 / (64 * M * C ^ 2)), by positivity, ?_, ?_⟩
    · exact (le_div_iff₀' (by positivity)).mp (min_le_left _ _)
    · exact (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  let c i := f i x
  let g i b := rootNear (fun a => f i a - b) x
  have S := (hM.and hi).mono fun i h => h.1.inverse hr hc h.2.1 h.2.2 hd h1 h2
  have e : AEst l c (fun _ => 1) g 1 := by
    refine of_bound h.pos hd (m := fun _ => 2 * C * δ + ‖x‖) ?_ ?_
    · exact (isBigO_const_const _ one_ne_zero l)
    refine S.mono fun i s => ?_
    rw [mul_one]
    exact (s.1.add (ABound.const x)).congr (fun _ _ => (sub_add_cancel ..).symm)
  have mv : (fun i => y - c i) =o[l] (fun _ => (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).mpr (sub_self y ▸ tendsto_const_nhds.sub hy)
  rw [← near_const, near_move mv]
  have hr' : 0 < 4 * C * δ := by positivity
  refine ⟨g, e.move mv, ?_, ?_⟩
  · have ht := ((isLittleO_one_iff ℝ).mp e.littleO).add_const x
    rw [zero_add] at ht
    refine ht.congr' ((tendsto_fst_near.eventually S).mono fun z s => ?_)
    have he : x = g z.1 (c z.1) :=
      (s.2 _ (mem_ball_self hd)).2 x (mem_ball_self hr') rfl
    rw [← he, sub_add_cancel]
  · filter_upwards [tendsto_fst_near.eventually S, near_ball hd] with z s hz
    rw [mul_one] at hz
    exact (s.2 _ hz).1

section Lift

open ContinuousLinearMap

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

theorem triangular {f : E × F → G} (hd : DifferentiableAt ℝ f (x, y)) {C M : ℝ}
    (hm : 0 < M) (hM : ‖fderiv ℝ f (x, y)‖ ≤ M) (hc : 0 < C)
    (hi : (fderiv ℝ (fun b => f (x, b)) y).IsInvertible)
    (hC : ‖(fderiv ℝ (fun b => f (x, b)) y).inverse‖ ≤ C) :
    let L := fderiv ℝ (fun z => (z.1, f z)) (x, y)
    L.IsInvertible ∧ ‖L.inverse‖ ≤ max 1 (C * (1 + M)) := by
  intro L
  apply inverse_bound_of_lower_bound _ (by positivity)
  · rintro ⟨a, b⟩
    let T := fderiv ℝ f (x, y)
    let D := fderiv ℝ (fun b => f (x, b)) y
    have d : D = T.comp (inr ..) :=
      (hd.hasFDerivAt.comp y ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id y))).fderiv
    have he : L = (ContinuousLinearMap.fst ..).prod T :=
      ((ContinuousLinearMap.fst ..).hasFDerivAt.prodMk hd.hasFDerivAt).fderiv
    rw [he]
    let n := ‖(a, T (a, b))‖
    have hn : 0 ≤ n := norm_nonneg _
    have ha : ‖a‖ ≤ n := le_max_left _ _
    have hd : D b = T (a, b) - T (a, 0) := by
      rw [d, ← map_sub]
      simp
    have hb : ‖D b‖ ≤ (1 + M) * n := by
      rw [hd, add_mul, one_mul]
      refine (norm_sub_le ..).trans (add_le_add (le_max_right _ _) ?_)
      exact (T.le_opNorm _).trans <|
        mul_le_mul hM (max_le ha (le_trans (norm_zero.le) hn)) (norm_nonneg _) hm.le
    refine max_le (ha.trans (le_mul_of_one_le_left hn (le_max_left _ _))) ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 1 _) hn)
    calc
      ‖b‖ = ‖D.inverse (D b)‖ := congrArg norm (hi.inverse_apply_self _).symm
      _ ≤ C * ((1 + M) * n) :=
        (D.inverse.le_opNorm _).trans (mul_le_mul hC hb (norm_nonneg _) hc.le)
      _ = _ := (mul_assoc ..).symm
  · obtain ⟨e, _⟩ := hi
    rw [Module.finrank_prod, Module.finrank_prod, e.toLinearEquiv.finrank_eq]

end Lift

theorem inv_control [CompleteSpace E] {D : E →L[ℝ] F}
    {B : ι → E →L[ℝ] F} (h : Tendsto B l (𝓝 D)) (hi : D.IsInvertible) :
    ∃ C > 0, ∀ᶠ i in l, (B i).IsInvertible ∧ ‖(B i).inverse‖ ≤ C := by
  obtain ⟨C, hc⟩ := exists_gt ‖D.inverse‖
  refine ⟨C, (norm_nonneg _).trans_lt hc, ?_⟩
  have c := (hi.contDiffAt_map_inverse (n := 0)).continuousAt.tendsto.comp h
  exact (h.eventually (ContinuousLinearEquiv.isOpen.mem_nhds hi)).and
    (c.norm.eventually (ge_mem_nhds hc))

section
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

/-- Implicit function with analytic estimates on fixed scales. -/
theorem implicit {f : ι → E × F → G} {D : F →L[ℝ] G}
    (h : AEst l (fun _ => (x, y)) 1 f 1)
    (hz : Tendsto (fun i => f i (x, y)) l (𝓝 0))
    (hd : Tendsto (fun i => fderiv ℝ (fun b => f i (x, b)) y) l (𝓝 D))
    (hi : D.IsInvertible) :
    ∃ g, AEst l (fun _ => x) 1 g 1 ∧
      Tendsto (fun t => g t.1 t.2) (l ×ˢ 𝓝 x) (𝓝 y) ∧
      (∀ᶠ t in l ×ˢ 𝓝 x, f t.1 (t.2, g t.1 t.2) = 0) := by
  let aug i z := (z.1, f i z)
  have a : AEst l (fun _ => (x, y)) (fun _ => 1) aug 1 :=
    (fixed analyticAt_id tendsto_const_nhds).fst.prodMk h
  have az : Tendsto (fun i => aug i (x, y)) l (𝓝 (x, 0)) :=
    tendsto_const_nhds.prodMk_nhds hz
  obtain ⟨C, hc, hC⟩ := inv_control hd hi
  obtain ⟨r, hr, M, hm, hM⟩ := h.bound
  simp only [Pi.one_apply, abs_one, mul_one] at hM
  have di := (hM.and hC).mono fun _ ⟨m, i⟩ =>
    triangular (m.analyticAt hr).differentiableAt (div_pos hm hr)
      (m.norm_fderiv_le hr) hc i.1 i.2
  obtain ⟨g, hg, ht, hr⟩ := a.inverse az (by positivity) di
  have e : AEst l (fun _ => x) 1 (fun _ a => (a, (0 : G))) 1 :=
    fixed (analyticAt_id.prod analyticAt_const) tendsto_const_nhds
  have t : Tendsto (fun z => (z.1, z.2, (0 : G))) (l ×ˢ 𝓝 x) (l ×ˢ 𝓝 (x, 0)) :=
    tendsto_fst.prodMk (tendsto_snd.prodMk_nhds tendsto_const_nhds)
  refine ⟨fun i a => (g i (a, 0)).2, (e.post hg).snd, (ht.comp t).snd_nhds, ?_⟩
  refine (t.eventually hr).mono fun z h => ?_
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  conv_lhs => arg 2; lhs; rw [← h1]
  exact h2

end

open ContinuousLinearMap

theorem restrict_bound {k : ℕ} {f : E × F → G} {M : ℝ}
    (h : CBound k f (x, y) M) :
    CBound k (fun b => f (x, b)) y M := by
  have a : CBound k f ((x, 0) + inr ℝ E F y) M := by simpa using h
  simpa using a.translate.comp_clm (norm_inr_le_one ..)

/-- Uniform bounds in the vertical variable on a fixed patch. -/
theorem vertical [CompleteSpace F] {f : ι → E × F → G} {D : F →L[ℝ] G}
    (h : AEst l (fun _ => (x, y)) (fun _ => 1) f 1)
    (hd : Tendsto (fun i => fderiv ℝ (fun b => f i (x, b)) y) l (𝓝 D))
    (hi : D.IsInvertible) :
    ∃ M, ∀ᶠ z in (l ×ˢ 𝓝 x) ×ˢ 𝓝 y,
      let q := fun b => f z.1.1 (z.1.2, b)
      (fderiv ℝ q z.2).IsInvertible ∧ ‖(fderiv ℝ q z.2).inverse‖ ≤ M ∧
        CBound 2 q z.2 M := by
  let d i (z : E × F) := fderiv ℝ (fun b => f i (z.1, b)) z.2
  have e := h.cEst 2
  have ed : CEst 1 l (fun _ => (x, y)) (fun _ => 1) d 1 := by
    have f' := (e.fderiv (j := 1) le_rfl).clm ((compL ℝ F (E × F) G).flip (inr ℝ E F))
    simp only [div_one] at f'
    refine f'.congr (h.analyticAt.mono fun z hz => ?_)
    exact (hz.differentiableAt.hasFDerivAt.comp
      (f := fun b => (z.2.1, b)) z.2.2 (hasFDerivAt_prodMk_right ..)).fderiv
  change Tendsto (fun i => d i (x, y)) l (𝓝 D) at hd
  have td := ((isLittleO_one_iff ℝ).mp (ed.littleO le_rfl)).add
    (hd.comp tendsto_fst_near)
  simp only [Function.comp_apply, sub_add_cancel, zero_add] at td
  obtain ⟨C, _, hC⟩ := inv_control td hi
  obtain ⟨M, _, hM⟩ := e.bound
  simp only [Pi.one_apply, abs_one, mul_one, cScaled_one] at hM
  have both := hC.and hM
  rw [near_const] at both
  have ρ : Tendsto (fun z => (z.1.1, z.1.2, z.2)) ((l ×ˢ 𝓝 x) ×ˢ 𝓝 y) (l ×ˢ 𝓝 (x, y)) :=
    tendsto_fst.fst.prodMk (tendsto_fst.snd.prodMk_nhds tendsto_snd)
  exact ⟨max C M, (ρ.eventually both).mono fun z ⟨⟨h, hC⟩, hM⟩ =>
    ⟨h, hC.trans (le_max_left ..), (restrict_bound hM).mono (le_max_right ..)⟩⟩

end OAI.MathematicalPhysics.NewtonianGravity.AEst

/-!
## Fixed-scale matching
-/

noncomputable section
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox OAI.MathematicalPhysics.NewtonianGravity.FastCoord
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic

open Two Final NC Filter Metric
open scoped Topology

section Local

variable {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- If precomposition by a (square) A gives a regular limit,
there's already a regular limit. -/
theorem cancel_limit [FiniteDimensional ℝ E] {A : E →L[ℝ] E}
    {B : ℕ → E →L[ℝ] F} {D : E →L[ℝ] F}
    (h : Tendsto (fun n => (B n).comp A) atTop (𝓝 D)) (hi : D.IsInvertible) :
    ∃ D', Tendsto B atTop (𝓝 D') ∧ D'.IsInvertible := by
  obtain ⟨n, hn⟩ := (h.eventually (ContinuousLinearEquiv.isOpen.mem_nhds hi)).exists
  change ContinuousLinearMap.IsInvertible _ at hn
  have aj : Function.Injective A.toLinearMap :=
    fun _ _ he => hn.injective (congrArg (B n) he)
  let e := LinearEquiv.ofBijective A.toLinearMap
    ⟨aj, LinearMap.injective_iff_surjective.mp aj⟩ |>.toContinuousLinearEquiv
  refine ⟨D.comp e.symm, ?_, hi.comp ⟨_, rfl⟩⟩
  let L := (ContinuousLinearMap.compL ℝ E E F).flip e.symm.toContinuousLinearMap
  refine ((L.continuous.tendsto D).comp h).congr fun n => ?_
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (B n) (e.apply_symm_apply v)

variable [Coord E] [Coord F] [Coord G]

/-- Analytic estimate and prediction on fixed scales. -/
structure Local (x : E) (f : ℕ → E → F) : Prop where
  est : AEst atTop (fun _ => x) 1 f 1
  predict : ∃ s ∈ 𝓝 x, Lab.Parallel (fun _ => s) f

namespace Local

variable {x : E} {f : ℕ → E → F}

theorem pull {z : G} {p : G → E} (h : Local (p z) f) (hp : NCAt p z) :
    Local z (fun n a => f n (p a)) := by
  let := Coord.finiteDimensional E
  refine ⟨(AEst.fixed hp.analyticAt tendsto_const_nhds).post h.est, ?_⟩
  obtain ⟨s, hs, hs'⟩ := h.predict
  obtain ⟨t, ht, ht'⟩ := hp.nc
  refine ⟨_, inter_mem ht (hp.continuousAt hs), ?_⟩
  intro _ _ _ hn hx hm
  exact hs' hn (ht' hx (hm.mono fun _ a => a.1)) (hm.mono fun _ a => a.2)

theorem sub {g : ℕ → E → F} (hf : Local x f) (hg : Local x g) :
    Local x (fun n a => f n a - g n a) := by
  obtain ⟨s, hs, hs'⟩ := hf.predict
  obtain ⟨t, ht, ht'⟩ := hg.predict
  refine ⟨hf.est.sub hg.est, _, inter_mem hs ht, ?_⟩
  intro _ _ _ hn hx hm
  exact (hs' hn hx (hm.mono fun _ a => a.1)).sub (ht' hn hx (hm.mono fun _ a => a.2))

theorem pair {g : ℕ → E → G} (hf : Local x f) (hg : Local x g) :
    Local x (fun n a => (f n a, g n a)) := by
  obtain ⟨s, hs, hs'⟩ := hf.predict
  obtain ⟨t, ht, ht'⟩ := hg.predict
  refine ⟨hf.est.prodMk hg.est, _, inter_mem hs ht, ?_⟩
  intro _ _ _ hn hx hm
  exact (hs' hn hx (hm.mono fun _ a => a.1)).pair (ht' hn hx (hm.mono fun _ a => a.2))

/-- Solve the matching equation even if regularity is initially
checked just on a sheet. -/
theorem solve {f : ℕ → E × F → G} {s : F} {p : F → F} {q : F → G}
    (h : Local (x, p s) f)
    (hp : ContDiffAt ℝ 2 p s)
    (hq : ∀ᶠ b in 𝓝 s, Tendsto (fun n => f n (x, p b)) atTop (𝓝 (q b)))
    (hz : q s = 0)
    (hi : (fderiv ℝ q s).IsInvertible) :
    ∃ g, Local x g ∧
      Tendsto (Function.uncurry g) (atTop ×ˢ 𝓝 x) (𝓝 (p s)) ∧
      ∀ᶠ t in atTop ×ˢ 𝓝 x, f t.1 (t.2, g t.1 t.2) = 0 := by
  let := Coord.finiteDimensional E
  let := Coord.finiteDimensional F
  let := Coord.finiteDimensional G
  -- derivative convergence
  let b n a := f n (x, a)
  have e : CEst 2 atTop (fun _ => p s) 1 b 1 :=
    ((CEst.fixed (contDiffAt_const.prodMk contDiffAt_id) tendsto_const_nhds).post
      (h.est.cEst 2) (by decide))
  have e' := (CEst.fixed (k := 2) hp tendsto_const_nhds).post e (by decide)
  have c := e'.of_pointwise (k := 1) hq
  have d := (c.fderiv (k' := 0) le_rfl).tendsto_center
  have dt : Tendsto (fun n => (fderiv ℝ (b n) (p s)).comp (fderiv ℝ p s))
      atTop (𝓝 (fderiv ℝ q s)) := by
    refine d.congr' (e.jet.contDiffAt.mono fun n hn => ?_)
    exact ((hn.differentiableAt (by decide)).hasFDerivAt.comp s
      (hp.differentiableAt (by decide)).hasFDerivAt).fderiv
  obtain ⟨D, hd, hD⟩ := cancel_limit dt hi
  -- implicit solution with estimates; predict it
  obtain ⟨g, eg, tg, sol⟩ := h.est.implicit (hz ▸ hq.self_of_nhds) hd hD
  refine ⟨g, ⟨eg, ?_⟩, tg, sol⟩
  obtain ⟨M, hM⟩ := h.est.vertical hd hD
  obtain ⟨u, hu, pf⟩ := h.predict
  obtain ⟨v, hv, pg⟩ := RunsROn.of_implicit_bound_uniform hu tg sol M hM
  refine ⟨v, hv, ?_⟩
  intro _ C _ hn hx hmem
  refine pg hn ?_ (Ext.refl C) hx hmem
  intro _ D a e x rx mem
  simp only [e.n]
  exact pf ((hn.comp e.tendsto).congr e.n) rx mem

end Local

end Local

variable {d : ℕ} {P : Plant d} {h N : ℕ} {i : ℕ → ℕ} {k : Knobs}

/-- Read a finite wing in phase-space coordinates, as a function of
unscaled wing positions (and parameters). -/
theorem finite_wing {f : ℕ → Loc d → Loc d} {g : Loc d → Loc d} {q : Loc d}
    (hw : Wing.Compared P h N q g f)
    (dep : Lab.DepthLaw P k i) (hr : 0 < P.radix) :
    let read n z := (f (i n) (Wing.units P (i n) z)).2
    Local q read ∧
      ∀ᶠ z in 𝓝 q, Tendsto (fun n => read n z) atTop (𝓝 (g (Wing.zeroY z)).2) := by
  constructor
  · obtain ⟨r, pos, a, pf⟩ := hw.fast
    refine ⟨(hw.seat.reindex dep.tendsto).snd, _, closedBall_mem_nhds q pos, ?_⟩
    intro _ C z hn rz m
    obtain ⟨hi, pi, -⟩ := dep.predict (C := C) (n := C.n) (by nc) (by nc)
    have ta := (dep.tendsto.comp hn).eventually (eventually_ge_atTop a)
    exact (pf hi pi rz (ta.and m)).snd
  · have tau : Tendsto P.τ atTop (𝓝 0) :=
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ one_lt_two hr.ne')).inv_tendsto_atTop
    have diff := hw.plaque.cConv_zero (by simpa using tau.pow 3)
    refine diff.eventually.mono fun z cz => ?_
    have tz := cz.tendsto_center.add_const (g (Wing.zeroY z))
    simp only [Function.comp_apply, Pi.sub_apply, sub_add_cancel, zero_add] at tz
    exact tz.snd_nhds.comp dep.tendsto

theorem matching (ha : AnchorTheorem) (hb : BridgeTheorem) : Spec := by
  intro d hd
  refine (hb hd).mono ?_
  intro k hb M P h N D _ hp hr hm _ _ rich hw i dep l u leg wide
  obtain ⟨a, X, r, S, A⟩ := ha hd M P hp hm rich l u leg wide
  obtain ⟨K, m, B⟩ := hb r A.route
  -- Unknowns and parameters.
  let p (w : Unknowns d) : Unknowns d := (w.1, S.input w.2)
  let w : Unknowns d := (X, S.param)
  have cp : ContDiffAt ℝ 2 p w :=
    contDiffAt_fst.prodMk (A.smooth.comp w contDiffAt_snd)
  let x : Loc d := (P.p, u)
  -- Select inputs from the variables.
  let seat b (z : Loc d × Unknowns d) := unscaled b z.1 z.2.1
  let port (z : Loc d × Unknowns d) : Input d := (z.1.1, z.2.2)
  have ns b : NCAt (seat b) (x, p w) := by
    cases b <;> simp [seat, unscaled, pick, Lab.pick] <;> nc
  have np : NCAt port (x, p w) := by unfold port; nc
  have cen : port (x, p w) = r.center := A.center
  -- Residual to be solved: match wings with excursion endpoints.
  let F b n (z : Loc d × Unknowns d) :=
    (tip P b (l b) (a b) (i n) z.1 z.2.1).2 - r.ep (!b) (K n) (port z)
  have W b := finite_wing (hw.continuation (A.patch b)).compared dep hr
  have loc b : Local (x, p w) (F b) := by
    have R : Local (port (x, p w)) (fun n => r.ep (!b) (K n)) := by
      rw [cen]
      exact ⟨B.est _, B.predict _⟩
    have L := Local.pull (p := seat b) (z := (x, p w)) (W b).1 (ns b)
    exact L.sub (R.pull np)
  have lim b : ∀ᶠ v in 𝓝 w, Tendsto (fun n => F b n (x, p v)) atTop
      (𝓝 (plaque P a b (pick b v.1) - S.ep b v.2)) := by
    have c := (ns b).continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds cp.continuousAt)
    have c' : Tendsto Prod.snd (𝓝 w) (𝓝 S.param) := continuousAt_snd
    filter_upwards [c.eventually (W b).2, c'.eventually A.converges] with v hv he
    exact hv.sub ((he b).comp B.grows)
  obtain ⟨g, sg, tg, sol⟩ := ((loc false).pair (loc true)).solve cp
    (((lim false).and (lim true)).mono fun _ h => h.1.prodMk_nhds h.2)
    A.solution A.regular.2
  let v n x := (g n x).1
  refine ⟨a, X, m, v, ?_, A.patch, tg.fst_nhds, sg.est.fst, ?_, ?_⟩
  · rw [A.send, A.recv]; exact B.middle
  · obtain ⟨u, hu, pg⟩ := sg.predict
    obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.mp hu
    refine ⟨r, hr, ?_⟩
    intro _ _ _ hn rz hz
    exact (pg hn rz (hz.mono fun _ hz => h hz)).fst
  · have t := tendsto_fst.prodMk (np.continuousAt.tendsto.comp (tendsto_snd.prodMk_nhds tg))
    rw [cen] at t
    filter_upwards [t.eventually B.through, sol] with j hj hs
    have he b : tip P b (l b) (a b) (i j.1) j.2 (v j.1 j.2) =
        r.endpt (!b) (K j.1) (port (j.2, g j.1 j.2)) := by
      refine Prod.ext rfl (sub_eq_zero.mp ?_)
      cases b
      · exact congrArg Prod.fst hs
      · exact congrArg Prod.snd hs
    dsimp only
    rw [he, he]
    exact hj

end OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic

/-!
## Isolated excursion of measurement size
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic

public theorem main : Two.EpochAPI → Two.Final.PassageSpec → ExcursionPrinciple → Spec :=
  fun e p legs => matching (anchor e p (cycle e) legs) (bridgeTheorem e p)

end OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic
