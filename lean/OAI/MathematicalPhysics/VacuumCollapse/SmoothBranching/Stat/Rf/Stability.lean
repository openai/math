module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatRfBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Vertices

/-!
# Stability of the system

Here we prove:

* continuity and reality `GalAPI`.
* crude stability in the category of arrays moderate entrywise
  modulo negligible arrays (the stability fields of `Raw`).
* a lemma `Coat.tick_F` that will also compare equations with
  slightly different inputs after Galerkin projection (Rf3).

The common step is just that F and its Taylor terms act H⁴→H⁻¹,
preserving infinitesimal closeness on bounded sets. This holds
for any choice of (sufficiently large) convex subring, so
continuity is a consequence: work relative to a proper budget
containing all the data and the inverse of the target tolerance,
then choose a neighborhood so small that pairs of inputs are
infinitesimally close.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open Micro Ultra Filter Topology
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {paint : Paint} [paint.Law]

section

variable {I J K : Type} {X : Indices} {b : Budget} {m r d : ℝ}
  {t t' : Hy ℝ} {u v w u' v' w' : Hy (FSeq 3 I)}

/-- Arrays within infinitesimal distance in H^d, themselves O(1) there. -/
structure Tick (b : Budget) (d : ℝ) (u u' : Hy (FSeq 3 I)) : Prop where
  bound : OBall b (vsob d) u 1
  little : RBall b.Little (vsob d) (u - u') 1

namespace Tick

theorem bound' (h : Tick b d u u') : OBall b (vsob d) u' 1 :=
  (h.bound.sub h.little.bound).congr (.of_forall (sub_sub_cancel _ _))

theorem add (hu : Tick b d u u') (hv : Tick b d v v') :
    Tick b d (u + v) (u' + v') :=
  ⟨hu.bound.add hv.bound, (hu.little.add hv.little).congr (.of_forall (by intro; abel))⟩

theorem smul (hu : Tick b d u u') (a : ℂ) : Tick b d (a • u) (a • u') := by
  have ha : ‖a‖ ≲[b] 1 := b.bound_one.mpr (b.const _)
  exact ⟨by simpa only [one_mul] using hu.bound.smul ha,
    by simpa only [one_mul, smul_sub] using hu.little.smul ha⟩

theorem down (hu : Tick b d u u') (hr : r ≤ d) : Tick b r u u' :=
  ⟨hu.bound.vsob_mono (.of_forall hr), hu.little.vsob_mono (.of_forall hr)⟩

end Tick

/-- Close times (possibly both far from zero), budget admitting sharp losses. -/
structure IntervalTick (b : Budget) (t t' : Hy ℝ) : Prop where
  sharp : sharp ≤ b
  little : t - t' ≺₀[b] 1

theorem ArraySmooth.tick {x : Hy (ℝ → FSeq 3 I)} (h : ArraySmooth 1 x)
    (ht : IntervalTick b t t') (d : ℝ) :
    Tick b d (x t) (x t') :=
  ⟨(h.ball t d).mono ht.sharp, ((h.lip d t t').mono ht.sharp).trans_rel ht.little⟩

theorem Tick.op [QTAPI] [Fintype I] [Fintype J] (hu : Tick b d u u')
    (ht : IntervalTick b t t') {A : Hy (ℝ → FOp 3 I J)}
    (hA : OpSmooth m 1 A paint) (hr : r + m ≤ d) :
    Tick b r (A t u) (A t' u') := by
  have h := hu.down hr
  have h₁ := ((hA.ink t).ord.bd r).mono ht.sharp
  have h₂ := ((hA.lip r t t').mono ht.sharp).trans_rel ht.little
  refine ⟨h₁.ap_one h.bound, ?_⟩
  have g := h₁.ap_right h.little
  simp only [one_mul] at g
  exact (g.add (h₂.ap_one h.bound')).congr
    (.of_forall (by intro; rw [map_sub, LinearMap.sub_apply, sub_add_sub_cancel]))

/-! ### Physical fields -/

variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] {f f' : Hy (V 3 → E)}

structure FieldTick (b : Budget) (f f' : Hy (V 3 → E)) : Prop where
  per : Ev (TPer f)
  cont : Ev (Continuous f)
  per' : Ev (TPer f')
  cont' : Ev (Continuous f')
  bound (x : Hy (V 3)) : ‖f x‖ ≲[b] 1
  little (x : Hy (V 3)) : ‖f x - f' x‖ ≺₀[b] 1

namespace FieldTick

theorem bound' (h : FieldTick b f f') (x : Hy (V 3)) : ‖f' x‖ ≲[b] 1 := by
  vgrow! [h.bound x, h.little x]

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

theorem map (h : FieldTick b f f') (L : E →L[ℝ] F) :
    FieldTick b (fun x => L (f x)) (fun x => L (f' x)) where
  per := h.per.mono fun h x k => congrArg _ (h x k)
  cont := h.cont.mono fun h => L.continuous.comp h
  per' := h.per'.mono fun h x k => congrArg _ (h x k)
  cont' := h.cont'.mono fun h => L.continuous.comp h
  bound x := by vgrow [h.bound x]
  little x := by simp only [← map_sub]; vgrow [h.little x]

theorem apply {L L' : Hy (V 3 → E →L[ℝ] F)} (hL : FieldTick b L L') (hf : FieldTick b f f') :
    FieldTick b (fun x => L x (f x)) (fun x => L' x (f' x)) where
  per := (hL.per.and hf.per).mono fun h x k => by beta_reduce; rw [h.1, h.2]
  per' := (hL.per'.and hf.per').mono fun h x k => by beta_reduce; rw [h.1, h.2]
  cont := (hL.cont.and hf.cont).mono fun h => h.1.clm_apply h.2
  cont' := (hL.cont'.and hf.cont').mono fun h => h.1.clm_apply h.2
  bound x := by vgrow [hL.bound x, hf.bound x]
  little x := by
    have e : Ev (‖L x (f x) - L' x (f' x)‖ ≤
        ‖L x‖ * ‖f x - f' x‖ + ‖L x - L' x‖ * ‖f' x‖) := .of_forall (by
      intro
      refine le_trans ?_ (add_le_add ((L x).le_opNorm _) ((L x - L' x).le_opNorm _))
      rw [map_sub, sub_apply]
      exact norm_sub_le_norm_sub_add_norm_sub ..)
    ugrow [e, hL.bound x, hf.bound' x, hL.little x, hf.little x]

theorem bilinear (hf : FieldTick b f f') {g g' : Hy (V 3 → F)} (hg : FieldTick b g g')
    (B : E →L[ℝ] F →L[ℝ] G) :
    FieldTick b (fun x => B (f x) (g x)) (fun x => B (f' x) (g' x)) :=
  (hf.map B).apply hg

end FieldTick

variable [Fintype I] [Fintype J] [Fintype K]

theorem Tick.synth (h : Tick b 2 u u') : FieldTick b (vsynth u) (vsynth u') := by
  have hd : (0 : ℕ) + ((3 : ℕ) : ℝ) / 2 < 2 := by norm_num
  refine ⟨.of_forall (tper_vsynth _), ?_, .of_forall (tper_vsynth _), ?_, ?_, ?_⟩
  · exact h.bound.fits.mono fun h => (h.contDiff_vsynth hd).continuous
  · exact h.bound'.fits.mono fun h => (h.contDiff_vsynth hd).continuous
  · intro x
    simpa only [jnorm_zero] using ((h.bound.tor_vsynth (by norm_num)).tor_jnorm hd x).2
  · intro x
    simpa only [jnorm_zero, map_sub, Pi.sub_apply] using
      ((h.little.tor_vsynth (by norm_num)).tor_jnorm hd x).2

theorem FieldTick.analyze {v v' : Hy (V 3 → I → ℂ)} (h : FieldTick b v v') :
    Tick b 0 (vanalyze v) (vanalyze v') := by
  rw [← Nat.cast_zero]
  refine ⟨?_, ?_⟩
  · exact (tor_gbound_of_jnorm h.per (by simpa using h.cont)
      (fun x => by simpa only [jnorm_zero] using h.bound x)).tor_vanalyze
  · simp only [← map_sub]
    exact (tor_gbound_of_jnorm ((h.per.and h.per').mono fun h => h.1.sub h.2)
      (by simpa using (h.cont.and h.cont').mono fun h => h.1.sub h.2)
      (fun x => by simpa only [jnorm_zero, Pi.sub_apply] using h.little x)).tor_vanalyze

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

private theorem little_map {a : Hy (E → F)} (ha : ∀ x : Hy E, AllJetAt sharp 1 a x)
    (hb : sharp ≤ b) {x y : Hy E} (h : ‖x - y‖ ≺₀[b] 1) :
    ‖a x - a y‖ ≺₀[b] 1 := by
  obtain ⟨c, hc, _, hc'⟩ := Testable.uniformOn_const (fun _ => True)
    (fun x => ‖fderiv ℝ a x‖) 1 (fun x _ => (ha x).fderiv.val.mono hb)
  have hd : Ev (∀ x, ContDiffAt ℝ 1 a x) :=
    ev_forall.mpr fun x => by simpa using (ha x 1).cd
  have hj : Ev (‖a x - a y‖ ≤ c * ‖x - y‖) := by
    filter_upwards [hd, hc'] with _ hd hc'
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => (hd x).differentiableAt one_ne_zero)
      (fun x _ => (le_abs_self _).trans (hc' x trivial))
      (Set.mem_univ _) (Set.mem_univ _)
  ugrow [hj, hc, h]

theorem MacroParam.tick {a : Hy (ℝ → V 3 → E → F)} (ha : MacroParam a)
    (ht : IntervalTick b t t') (h : FieldTick b f f') :
    FieldTick b (fun x => a t x (f x)) (fun x => a t' x (f' x)) where
  per := (ha.per.and h.per).mono fun h x k => by beta_reduce; rw [h.1 t, h.2]
  per' := (ha.per.and h.per').mono fun h x k => by beta_reduce; rw [h.1 t', h.2]
  cont := ((ha.smooth 0).and h.cont).mono fun h =>
    h.1.continuous.comp ((continuous_const.prodMk continuous_id).prodMk h.2)
  cont' := ((ha.smooth 0).and h.cont').mono fun h =>
    h.1.continuous.comp ((continuous_const.prodMk continuous_id).prodMk h.2)
  bound x := (ha.val ..).mono ht.sharp
  little x := little_map ha.jet ht.sharp (x := ((t, x), f x)) (y := ((t', x), f' x)) (by
    change ‖((t - t', x - x), f x - f' x)‖ ≺₀[b] 1
    have e : Ev (‖x - x‖ = 0) := .of_forall (by intro; simp)
    vgrow [ht.little, h.little x, e])

theorem Macro.tick {a : Hy (ℝ → V 3 → F)} (ha : Macro a) (ht : IntervalTick b t t') :
    FieldTick b (a t) (a t') :=
  ha.param.tick ht (f := fun _ => (0 : ℝ)) (f' := fun _ => 0)
    ⟨.of_forall (fun _ _ => rfl), .of_forall continuous_const,
     .of_forall (fun _ _ => rfl), .of_forall continuous_const,
     fun _ => by simp only [norm_zero]; ugrow [],
     fun _ => by simp only [sub_self, norm_zero]; ugrow []⟩

/-! ### The equation -/

theorem FieldTick.box {x x' : Hy (V 3 → Arr I)} {y y' : Hy (V 3 → Arr J)}
    (hx : FieldTick b x x') (hy : FieldTick b y y') :
    FieldTick b (fieldBox x y) (fieldBox x' y') := by
  have h := hx.bilinear hy outerB
  simp only [outerB_apply] at h
  exact h

variable [QTAPI]

theorem Tick.read (hu : Tick b 4 u u') (ht : IntervalTick b t t')
    {S : Hy (Slot I J)} (hs : SmoothSlot paint m S) (hr : 2 + m ≤ 4 := by norm_num) :
    FieldTick b (S.read t u) (S.read t' u') :=
  (hu.op ht (hs.smooth 1) hr).synth

theorem SmoothSlot.deliver {S : Hy (Slot J K)} (hs : SmoothSlot paint m S) (ht : IntervalTick b t t')
    {a a' : Hy (V 3 → Matrix J I ℂ)} (ha : FieldTick b a a')
    {v v' : Hy (V 3 → Arr I)} (hv : FieldTick b v v')
    (hr : -1 + m ≤ 0 := by norm_num) :
    Tick b (-1) (S.deliver t a v) (S.deliver t' a' v') := by
  simp only [Slot.deliver]
  have h := ha.bilinear hv mvB
  simp only [mvB_apply] at h
  exact h.analyze.op ht (hs.smooth 1) hr

variable {s : Hy (Sys I X)} (hs : Coat paint s) (ht : IntervalTick b t t')

namespace Coat

include hs ht

theorem tick_coeff (hu : Tick b 4 u u') {c : Hy (Coeff X J K)} (hc : CoeffGood c) :
    FieldTick b (s.coeff t u c) (s.coeff t' u' c) := by
  let R : Arr X.L →L[ℝ] X.Low := ContinuousLinearMap.pi fun i =>
    Complex.reCLM.comp (ContinuousLinearMap.proj i)
  have h : FieldTick b (s.b t u) (s.b t' u') := (hu.read ht hs.L).map R
  exact hc.tick ht h

theorem tick_F (hu : Tick b 4 u u') : Tick b (-1) (s.F t u) (s.F t' u') := by
  simp only [Sys.F_deliver]
  have h₀ := hu.read ht hs.U₀
  have ha := hs.V₁.deliver ht (hs.tick_coeff ht hu hs.c₀) h₀
  have hb := hs.V₀.deliver ht (hs.tick_coeff ht hu hs.c₁) (hu.read ht hs.U₁)
  have hc := hs.V₀.deliver ht (hs.tick_coeff ht hu hs.c₂) (h₀.box h₀)
  exact ((((hs.d.smooth 1).tick ht _).add ha).add hb).add hc

theorem tick_H (hu : Tick b 4 u u') : Tick b (-1) (s.H t u) (s.H t' u') :=
  hu.op ht (hs.smooth_H 1) (by norm_num)

theorem tick_rawQ (hu : Tick b 4 u u') (hv : Tick b 4 v v') :
    Tick b (-1) (s.rawQ t u v) (s.rawQ t' u' v') := by
  simp only [Sys.rawQ_deliver]
  have l := hu.read ht hs.L
  have v₀ := hv.read ht hs.U₀
  have ha := hs.V₁.deliver ht (hs.q₀.tick ht) (l.box v₀)
  have hb := hs.V₀.deliver ht (hs.q₁.tick ht) (l.box (hv.read ht hs.U₁))
  have hc := hs.V₀.deliver ht (hs.q₂.tick ht) ((hu.read ht hs.U₀).box v₀)
  exact (ha.add hb).add hc

theorem tick_rawT (hu : Tick b 4 u u') (hv : Tick b 4 v v') (hw : Tick b 4 w w') :
    Tick b (-1) (s.rawT t u v w) (s.rawT t' u' v' w') := by
  simp only [Sys.rawT_deliver]
  have l := hu.read ht hs.L
  have l' := hv.read ht hs.L
  have w₀ := hw.read ht hs.U₀
  have ha := hs.V₁.deliver ht (hs.t₀.tick ht) (l.box (l'.box w₀))
  have hb := hs.V₀.deliver ht (hs.t₁.tick ht) (l.box (l'.box (hw.read ht hs.U₁)))
  have hc := hs.V₀.deliver ht (hs.t₂.tick ht) (l.box ((hv.read ht hs.U₀).box w₀))
  exact (ha.add hb).add hc

theorem tick_Q (hu : Tick b 4 u u') (hv : Tick b 4 v v') :
    Tick b (-1) (s.Q t u v) (s.Q t' u' v') := by
  simp only [Sys.Q, sym₂_apply]
  exact ((hs.tick_rawQ ht hu hv).add (hs.tick_rawQ ht hv hu)).smul _

theorem tick_T (hu : Tick b 4 u u') (hv : Tick b 4 v v') (hw : Tick b 4 w w') :
    Tick b (-1) (s.T t u v w) (s.T t' u' v' w') := by
  simp only [Sys.T, sym₃_apply]
  have ha := (hs.tick_rawT ht hu hv hw).add (hs.tick_rawT ht hv hu hw)
  have hb := (hs.tick_rawT ht hw hu hv).add (hs.tick_rawT ht hu hw hv)
  have hc := (hs.tick_rawT ht hv hw hu).add (hs.tick_rawT ht hw hv hu)
  exact ((ha.add hb).add hc).smul _

end Coat

end

/-! ## Internal continuity -/

namespace Stability

variable {I : Type} {X : Indices}

abbrev Action (I : Type) :=
  ℝ → FSeq 3 I → FSeq 3 I → FSeq 3 I → FSeq 3 I

def Close (R δ : ℝ) (u u' : FSeq 3 I) : Prop :=
  Ball (vsob 4) u R ∧ Ball (vsob 4) (u - u') δ

/-- Uniform continuity on bounded sets, with time unrestricted. -/
def Calm (P : Action I) : Prop :=
  ∀ R ε : ℝ, 0 < ε → ∃ δ > 0,
    ∀ t u v w t' u' v' w',
      |t - t'| ≤ δ ∧ Close R δ u u' ∧ Close R δ v v' ∧ Close R δ w w' →
      Ball (vsob (-1)) (P t u v w - P t' u' v' w') ε

private theorem absorb (x y : Hy ℝ) : ∃ b, sharp ≤ b ∧ x ≲[b] 1 ∧ y ≲[b] 1 := by
  let b := Budget.poly 2 (max |x| |y|)
  refine ⟨b, ?_, b.bound_one.mpr ?_, b.bound_one.mpr ?_⟩
  · rintro z ⟨C, hC, hz⟩
    exact b.down (hz.mono fun h => h.trans (le_abs_self _)) (hC.poly_ok _)
  · exact ⟨1, .const _, .of_forall (by intro; simp)⟩
  · exact ⟨1, .const _, .of_forall (by intro; simp)⟩

theorem calm {P : Hy (Action I)}
    (hp : ∀ {b : Budget} {t t' : Hy ℝ} {u v w u' v' w' : Hy (FSeq 3 I)},
      IntervalTick b t t' → Tick b 4 u u' → Tick b 4 v v' → Tick b 4 w w' →
      Tick b (-1) (P t u v w) (P t' u' v' w')) :
    Ev (Calm P) := by
  refine ev_forall.mpr fun R => ev_forall.mpr fun ε => ev_imp.mpr fun he => ?_
  obtain ⟨b, hb, hr, hi⟩ := absorb R ε⁻¹
  obtain ⟨δ, hd, hd'⟩ := b.exists_eps
  refine ev_exists.mpr ⟨δ, hd'.and ?_⟩
  have close {u u' : Hy (FSeq 3 I)} (hu : Ev (Close R δ u u')) : Tick b 4 u u' :=
    ⟨⟨_, hu.mono And.left, hr⟩, ⟨_, hu.mono And.right, Or.inr hd⟩⟩
  simp only [ev_forall, ev_imp, ev_and]
  rintro t u v w t' u' v' w' ⟨ht, hu, hv, hw⟩
  have h : IntervalTick b t t' := ⟨hb, by ugrow [ht, hd]⟩
  obtain ⟨a, ha, ha'⟩ := (hp h (close hu) (close hv) (close hw)).little
  have hle : Ev (a ≤ ε) := by ugrow [ha', he, hi]
  exact (ha.and hle).mono fun g => g.1.mono g.2

section

variable {Y : Type} {l : Filter Y}

/-- Strong H⁴ convergence. -/
def Input (f : Y → FSeq 3 I) (l : Filter Y) (x : FSeq 3 I) : Prop :=
  Fits (vsob 4) x ∧ WTendsto (vsob 4) f l x

theorem Input.eventually {f : Y → FSeq 3 I} {x} (h : Input f l x) {R δ : ℝ}
    (hr : wnorm (vsob 4) x ≤ R) (hd : 0 < δ) :
    ∀ᶠ y in l, Close R δ x (f y) :=
  (h.2 δ hd).mono fun _ g => ⟨h.1.self.mono hr, by simpa using g.neg⟩

theorem Calm.tendsto {P : Action I} (hp : Calm P)
    {t : Y → ℝ} {s} (ht : Tendsto t l (𝓝 s))
    {u v w : Y → FSeq 3 I} {a b c}
    (hu : Input u l a) (hv : Input v l b) (hw : Input w l c) :
    Tendsto (fun y => P (t y) (u y) (v y) (w y)) l (𝓝 (P s a b c)) := by
  let n := wnorm (vsob (n := 3) (I := I) 4)
  refine WTendsto.tendsto (w := vsob (-1)) fun ε he => ?_
  obtain ⟨δ, hd, h⟩ := hp (max (max (n a) (n b)) (n c)) ε he
  filter_upwards [Metric.tendsto_nhds.mp ht δ hd,
    hu.eventually (R := max (max (n a) (n b)) (n c)) (by simp [n]) hd,
    hv.eventually (R := max (max (n a) (n b)) (n c)) (by simp [n]) hd,
    hw.eventually (le_max_right (max (n a) (n b)) _) hd] with y ht hu hv hw
  rw [dist_comm, Real.dist_eq] at ht
  simpa using (h _ _ _ _ _ _ _ _ ⟨ht.le, hu, hv, hw⟩).neg

private theorem continuous_low (p : ℝ) : Continuous (lpLow (n := 3) (I := I) p) :=
  continuous_pi fun i => (continuous_apply i).const_mul _

variable [Fintype I]

theorem input_low {p : ℝ} (hp : 1 ≤ p) {u : Y → FSeq 3 I} {a}
    (hu : Tendsto u l (𝓝 a)) :
    Input (fun y => lpLow p (u y)) l (lpLow p a) := by
  have h := finite_fball (I := I) (3 * p)
  refine ⟨((supported_lpLow hp a).finSupp h).fits _, ?_⟩
  have g : Tendsto (fun y => lpLow p (u y)) l (𝓝 (lpLow p a)) :=
    ((continuous_low p).tendsto a).comp hu
  simpa only [Set.Finite.coe_toFinset, (supported_lpLow hp _).proj] using
    WTendsto.proj_of_tendsto (vsob 4) h.toFinset g

/-- Continuity when precomposed with lpLow on each input and postcomposed. -/
theorem Calm.continuous [TopologicalSpace Y] {P : Action I} (hp : Calm P)
    {p : ℝ} (hle : 1 ≤ p) {t : Y → ℝ} (ht : Continuous t)
    {u v w : Y → FSeq 3 I} (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun y => lpLow p (P (t y) (lpLow p (u y)) (lpLow p (v y)) (lpLow p (w y)))) :=
  (continuous_low p).comp (continuous_iff_continuousAt.mpr fun y =>
    hp.tendsto (ht.tendsto y) (input_low hle (hu.tendsto y))
      (input_low hle (hv.tendsto y)) (input_low hle (hw.tendsto y)))

end

variable [QTAPI] [Fintype I]

theorem data {s : Hy (Sys I X)} (h : Coat paint s) : Ev (GalData s) := by
  have hF : Ev (Calm fun t x _ _ => s.F t x) := calm fun ht hu _ _ => h.tick_F ht hu
  have hH : Ev (Calm fun t x _ _ => s.H t x) := calm fun ht hu _ _ => h.tick_H ht hu
  have hQ : Ev (Calm fun t x y _ => s.Q t x y) := calm fun ht hu hv _ => h.tick_Q ht hu hv
  have hT : Ev (Calm fun t x y z => s.T t x y z) := calm fun ht hu hv hw => h.tick_T ht hu hv hw
  filter_upwards [hF, hH, hQ, hT, (h.d.smooth 1).continuous, h.d.real, h.flip_F, h.flip_H,
    h.flip_Q, h.flip_T] with _ F H Q T d d' F' H' Q' T'
  refine
    { F := ?_
      gal := ?_
      genBase := ?_
      src := ?_
      flip_F := F'
      flip_src := ?_
      flip_H := H'
      flip_Q := Q'
      flip_T := T' }
  · intro R z hz
    have hc : CompactWt (vsob (I := I) (n := 3) 20) (vsob 4) := compactWt_vsob (by norm_num)
    have hi : Input Prod.snd (𝓝[{z | Ball (vsob 20) z.2 R}] z) z.2 :=
      ⟨hc.maps.ap (Ball.fits hz),
       hc.tendsto continuous_snd.continuousWithinAt self_mem_nhdsWithin⟩
    exact F.tendsto continuous_fst.continuousWithinAt hi hi hi
  · intro K hK
    simp only [Sys.gal]
    exact F.continuous hK continuous_fst continuous_snd continuous_snd continuous_snd
  · intro N hN
    have hle : 1 ≤ N ^ 2 := one_le_pow₀ hN
    constructor
    · simp only [Sys.lin_apply]
      exact H.continuous hle continuous_fst continuous_snd continuous_snd continuous_snd
    · simp only [Sys.q_apply]
      exact Q.continuous hle continuous_fst continuous_snd.fst continuous_snd.snd
        continuous_snd.snd
    · simp only [Sys.c_apply]
      exact T.continuous hle continuous_fst continuous_snd.fst continuous_snd.snd.fst
        continuous_snd.snd.snd
    · intro t x
      rw [Sys.lin_apply, Sys.lin_apply, vflipConj_lpLow, H', vflipConj_lpLow]
    · intro t x y
      simp only [Sys.q_apply, vflipConj_lpLow, Q']
    · intro t x y z
      simp only [Sys.c_apply, vflipConj_lpLow, T']
  · intro N
    rw [show s.src N = lpLow (N ^ 2) ∘ s.d from funext fun _ => by rw [Sys.src]; rfl]
    exact (continuous_low _).comp d
  · intro N t
    rw [Sys.src, vflipConj_lpLow, d']

end Stability

theorem galProvider [QTAPI] : GalAPI := ⟨fun h => Stability.data h.coat⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Rf.galProvider

/-! ## Polynomial stability -/

open Freq (N)

variable [Freq] {I : Type} {X : Indices} {s : Hy (Sys I X)} {t t' : Hy ℝ}
  {u v w u' v' w' : Hy (FSeq 3 I)}

namespace Stability

variable {R : Hy ℝ → Hy ℝ → Prop} [GRel R poly]

theorem shell (u : Hy (FSeq 3 I)) : Shelled (lpLow (N ^ 2) u) :=
  .of_cap (Freq.huge.one_lt.mono fun h => capped_lpLow h.le _)

theorem post {d : ℝ} (h : RBall R (vsob d) u 1) (d' : ℝ) :
    RBall R (vsob d') (lpLow (N ^ 2) u) 1 :=
  (shell u).shift (h.mapBall (.of_forall fun _ g => (lpLow_bd ..).ap_same g)) _

theorem pre [Fintype I] (h : ∀ i : Hy (Port I), R ‖u i‖ 1) (d : ℝ) :
    RBall R (vsob d) (lpLow (N ^ 2) u) 1 := by
  refine (shell u).from_l2 ((shell u).from_entries fun i => GRel.pre ?_ (h i)) _
  refine Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_
  exact .of_forall fun {_} => by
    rw [lpLow_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (lpLowSym_nonneg ..)]
    exact mul_le_of_le_one_left (norm_nonneg _) (lpLowSym_le_one ..)

end Stability

/-- Moderate inputs/outputs modulo negligible variations. -/
def ModTick (u u' : Hy (FSeq 3 I)) : Prop :=
  ModArr u ∧ u ≋ u'

theorem Tick.out {d : ℝ} (h : Tick poly d u u') :
    ModTick (lpLow (N ^ 2) u) (lpLow (N ^ 2) u') := by
  have hu := Stability.post h.bound 0
  have hl := Stability.post h.little 0
  simp only [vsob_zero, map_sub] at hu hl
  refine ⟨fun i => ?_, Fuzz.sub_zero_iff.mp hl.to_fuzz⟩
  simpa only [Wt.one_apply, one_mul] using hu.coord i

variable [Fintype I]

theorem ModTick.tick (hu : ModTick u u') :
    Tick poly 4 (lpLow (N ^ 2) u) (lpLow (N ^ 2) u') := by
  refine ⟨Stability.pre hu.1 _, ?_⟩
  simp only [← map_sub]
  exact Stability.pre (fun i => Or.inr ((Fuzz.sub_zero_iff.mpr hu.2).norm i)) _

variable [Later]

theorem IntervalTick.of_tiny (ht : Tiny (t - t')) : IntervalTick poly t t' :=
  ⟨sharp_le.trans subpow_le_poly, Or.inr ht⟩

namespace Coat

variable [QTAPI] (hs : Coat paint s) (ht : Tiny (t - t'))
include hs ht

theorem stable_lin (hu : ModTick u u') :
    ModTick (s.lin N t u) (s.lin N t' u') := by
  simp only [Sys.lin_apply]
  exact (hs.tick_H (.of_tiny ht) hu.tick).out

theorem stable_q (hu : ModTick u u') (hv : ModTick v v') :
    ModTick (s.q N t u v) (s.q N t' u' v') := by
  simp only [Sys.q_apply]
  exact (hs.tick_Q (.of_tiny ht) hu.tick hv.tick).out

theorem stable_c (hu : ModTick u u') (hv : ModTick v v') (hw : ModTick w w') :
    ModTick (s.c N t u v w) (s.c N t' u' v' w') := by
  simp only [Sys.c_apply]
  exact (hs.tick_T (.of_tiny ht) hu.tick hv.tick hw.tick).out

end Coat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
