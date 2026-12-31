module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Rig.EngineCells
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.NSP
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Oscillatory integration setup

`Note`: a value written in oscillatory form, with phase.
`Paid` is the local higher-derivative hypothesis for a stationary test
(`Screen.stationary`).

We set up a single step in this format. In all applications a frequency scale
`K` has already been fixed (`Tuned`; e.g., via a tile), so we work in coordinates
of normalized frequency. Otherwise the variables vary by test. `clip` gives the
step integrand as function of all arguments (times, positions, normalized
frequency). We track its points of nonvanishing, verify the higher-derivative
hypothesis after composition, and get its precise phase differential.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Rig

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix DecArith FilterAll

open Ultra Param Filter Bichar MeasureTheory SpK
open scoped FastInstances FastInstances.Normed
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

open scoped Topology
open Micro

/-! ## Oscillatory notation -/

structure Note (F : Type) where
  ph : ℝ
  amp : F

namespace Note

variable {F G H : Type}

def val [SMul ℂ F] (n : Note F) : F := cis n.ph • n.amp

def combine (B : F → G → H) (n : Note F) (m : Note G) : Note H :=
  ⟨n.ph + m.ph,B n.amp m.amp⟩

theorem nz_iff [NormedAddCommGroup F] [NormedSpace ℂ F] (n : Note F) :
    n.val ≠ 0 ↔ n.amp ≠ 0 := by
  simp [val,cis_ne_zero]

end Note

section

variable [Scale] {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

structure Paid (p d : Hy ℝ) (n : Hy (E → Note F)) (x : Hy E) : Prop where
  phase : NSPHinge p (fun z => (n z).ph) x
  amp : Typed p d (fun z => (n z).amp) x

def Chimes (n : Hy (E → Note F)) (x : Hy E) : Prop := Ev ((n x).amp ≠ 0)

variable {p d d' : Hy ℝ} {n : Hy (E → Note F)} {x : Hy E}

theorem Paid.diff (h : Paid p d n x) :
    Ev (DifferentiableAt ℝ (fun z => (n z).ph) x) :=
  (h.phase.1 1 (.const _)).mono fun h => h.differentiableAt (by simp)

theorem Paid.combine [Sound] (B : F →L[ℝ] G →L[ℝ] H)
    (h : Paid p d n x) {m : Hy (E → Note G)} (g : Paid p d' m x) :
    Paid p (d+d') (fun z => (n z).combine (fun u v => B u v) (m z)) x :=
  ⟨h.phase.add g.phase,h.amp.bilinear B g.amp⟩

theorem Paid.cost (h : Paid p d n x) (he : Ev (d=d')) : Paid p d' n x :=
  ⟨h.phase,h.amp.congr_cost he⟩

theorem Paid.ct [NormedSpace ℂ F] (h : Paid p d n x) :
    Ev (ContinuousAt (fun z => (n z).val) x) :=
  filter_all _ => (continuous_cis.continuousAt.comp (¡h.diff).continuousAt).smul
    (¡(h.amp.jet (.const 0)).cd).continuousAt

end

section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]

/-- Arbitrarily nearby, for the internal topology. -/
def Nearby (P : Hy E → Prop) (x : Hy E) : Prop :=
  ∀ s : Hy (Set E), Ev (s ∈ 𝓝 x) → ∃ y : Hy E, Ev (y ∈ s) ∧ P y

namespace Nearby

variable {x : Hy E} {P Q : Hy E → Prop}

theorem self (h : P x) : Nearby P x :=
  fun _ hs => ⟨x,hs.mono mem_of_mem_nhds,h⟩

theorem mono (h : Nearby P x) (g : ∀ y : Hy E, P y → Q y) : Nearby Q x :=
  fun s hs =>
    let ⟨y,hy,f⟩ := h s hs
    ⟨y,hy,g y f⟩

theorem image (h : Nearby P x) {f : Hy (E → F)} (hf : Ev (ContinuousAt f x))
    {R : Hy F → Prop} (g : ∀ y : Hy E, P y → R (f y)) : Nearby R (f x) :=
  fun s hs =>
    let ⟨y,hy,p⟩ := h (f ⁻¹' s) (filter_all _ => (¡hf) ¡hs)
    ⟨_,hy,g y p⟩

theorem of_closure {s : Hy (Set E)} (h : Ev (x ∈ closure s)) :
    Nearby (fun y => Ev (y ∈ s)) x := by
  intro t ht
  have h : Ev (∃ y ∈ t, y ∈ s) :=
    filter_all _ => mem_closure_iff_nhds.mp ¡h _ ¡ht
  obtain ⟨y,hy⟩ := ev_exists.mp h
  exact ⟨y,ev_and.mp hy⟩

theorem closed (h : Nearby P x) {s : Hy (Set E)} (hc : Ev (IsClosed s))
    (g : ∀ y : Hy E, P y → Ev (y ∈ s)) : Ev (x ∈ s) := by
  by_contra hn
  obtain ⟨y,hy,hp⟩ := h sᶜ (filter_all _ => (¡hc).isOpen_compl.mem_nhds ¡(ev_not.mpr hn))
  exact ev_not.mp hy (g y hp)

theorem tsupp (h : Nearby P x) {G : Type} [Zero G] {f : Hy (E → G)}
    (g : ∀ y : Hy E, P y → Ev (f y ≠ 0)) : Ev (x ∈ tsupport f) :=
  h.closed (.of_forall (isClosed_tsupport _)) fun y hy =>
    (g y hy).mono fun g => subset_tsupport _ g

end Nearby
end

/-! ## Stationary test -/

section

variable [Scale] {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Screen (p d : Hy ℝ) (n : Hy (E → Note F)) : Prop where
  std : Std YY d
  size : ∃ z : Hy E, ∀ x : Hy E, Chimes n x → Modest (x-z)
  paid (x : Hy E) : Nearby (Chimes n) x → Paid p d n x

def Hush (p : Hy ℝ) (n : Hy (E → Note F)) (x : Hy E) : Prop :=
  Quote (-p) (fderiv ℝ (fun z => (n z).ph) x)

namespace Screen
variable {p d : Hy ℝ} {n : Hy (E → Note F)} (h : Screen p d n)
include h

theorem tsupp (x : Hy E) (hx : Ev (x ∈ tsupport (fun z => (n z).amp))) : Paid p d n x :=
  h.paid x (Nearby.of_closure hx)

variable [NormedSpace ℂ F]

theorem ct : Ev (Continuous (fun z => (n z).val)) := by
  simp only [continuous_iff_continuousAt]
  refine ev_forall.mpr fun x => ?_
  by_cases hx : Ev (x ∈ tsupport (fun z => (n z).amp))
  · exact (h.tsupp x hx).ct
  filter_upwards [ev_not.mpr hx] with _ hx
  refine continuousAt_const (y := (0 : F)) |>.congr ?_
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with z hz
  rw [Note.val,hz,Pi.zero_apply,smul_zero]

variable [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem integrable : Ev (Integrable (fun z => (n z).val)) := by
  obtain ⟨z,g⟩ := h.size
  obtain ⟨s,hc,hs,_⟩ := compact_cover_moderate
    (X := Function.support (fun x => (n x).val)) z fun x hx =>
      g x (hx.mono fun g => (Note.nz_iff _).mp g)
  exact filter_all _ => (¡h.ct).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact ¡hc ¡hs)

theorem stationary [IsScalarTower ℝ ℂ F] [Sound]
    (hi : Live (∫ x, (n x).val)) :
    ∃ x : Hy E, Chimes n x ∧ Hush p n x :=
  let ⟨z,g⟩ := h.size
  exists_stationary (a := fun x => (n x).amp) (φ := fun x => (n x).ph)
    ok h.std z g (fun x hx => ⟨(h.tsupp x hx).phase,(h.tsupp x hx).amp⟩) hi

end Screen

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem hush_apply [Sound] {p : Hy ℝ} {n : Hy (E → Note F)} {x : Hy E}
    (h : Hush p n x) (v : E) :
    Quote (-p) (fderiv ℝ (fun z => (n z).ph) x v) :=
  (Quote.apply h (.const v)).shift (.of_forall (add_zero _))

end

section

variable [Scale] {E F G : Type} [MeasureSpace E] [MeasureSpace F]
  [SFinite (volume : Measure E)] [SFinite (volume : Measure F)]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem Live.prod {f : Hy (E × F → G)}
    (h : Live (∫ x, ∫ y, f (x,y))) (hf : Ev (Integrable f)) :
    Live (∫ z, f z) :=
  h.congr (hf.mono fun g => (integral_prod f g).symm)

theorem Live.prod3 {H : Type} [MeasureSpace H] [SFinite (volume : Measure H)]
    {f : Hy ((E × F) × H → G)} (h : Live (∫ x, ∫ y, ∫ z, f ((x,y),z)))
    (hf : Ev (Integrable f)) : Live (∫ w, f w) :=
  (Live.prod (f := fun v => ∫ z, f (v,z)) h (hf.mono fun g => g.integral_prod_left)).prod hf

end

/-! ## The clip -/

/-- Frequency normalization, mask, impulse switch fixed; remaining arguments vary. -/
structure Camera where
  m : Band
  imp : Bool
  K : ℝ

namespace Camera

variable (c : Camera)

def take (s t : ℝ) : Take := ⟨s,t,c.imp,c.m⟩

def clip (F : Sym) (w : Args) (y : V 3) : Note Mtx where
  ph := F.phase w.1 w.2.1 w.2.2.1 y (c.K • w.2.2.2)
  amp := F.paint c.m c.imp w.1 w.2.1 w.2.2.1 y (c.K • w.2.2.2)

def jac : ℝ := |(c.K ^ Module.finrank ℝ (V 3))⁻¹|

def point (w : Args) : Phase := mixed c.K w

theorem passes {F : Sym} {w : Args} {y : V 3} (h : (c.clip F w y).amp ≠ 0) :
    (c.take w.1 w.2.1).gate F (c.point w) ∧ F.χ y ≠ 0 :=
  let ⟨ha,hm,hx,hy⟩ := F.of_paint _ _ _ _ _ _ _ h
  ⟨⟨ha,hm,hx⟩,hy⟩

end Camera

section
variable {E F G : Type} [MeasureSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

def Integrates (f : E → F) (a : F) : Prop := Integrable f ∧ ∫ x, f x = a

theorem Integrates.map [CompleteSpace F] [CompleteSpace G] {f : E → F} {a : F}
    (h : Integrates f a) (T : F →L[ℝ] G) : Integrates (fun x => T (f x)) (T a) :=
  ⟨T.integrable_comp h.1,(T.integral_comp_comm h.1).trans (congrArg _ h.2)⟩

end

theorem Camera.integrates (c : Camera) {F : Sym} {s t : ℝ}
    (hk : c.K ≠ 0) (h : F.Regular 0 c.m s t) (x y : V 3) :
    Integrates (fun u => (c.clip F (s,t,x,u) y).val) (c.jac • (c.take s t).tap F x y) :=
  ⟨(h.integrable_pic c.imp x y).comp_smul hk,
    (volume.integral_comp_smul (F.pic c.m c.imp s t x y) c.K).trans
      (congrArg _ (h.kernel_eq_pic c.imp x y).symm)⟩

section
variable [Scale] [Scene]

structure Tuned (e : Hy ℝ) (c : Hy Camera) : Prop where
  range : Studio.Range room c.K e
  mask : Mask 0.498 c.m
  lens {s t : Hy ℝ} {q : Hy Phase} : Passes (c.take s t) q → Lens c.K q.2

structure Aim (e : Hy ℝ) (c : Hy Camera) (w : Hy Args) (y : Hy (V 3)) : Prop where
  test : Test c.K e w
  space : Ev (‖y‖ ≤ 1)

structure Exposed (e : Hy ℝ) (c : Hy Camera) (w : Hy Args) (y : Hy (V 3)) : Prop
    extends Aim e c w y where
  passes : Passes (c.take w.1 w.2.1) (c.point w)
  aperture : Ev (film.χ y ≠ 0)

variable {e : Hy ℝ} {c : Hy Camera} {w : Hy Args} {y : Hy (V 3)}

theorem Aim.probe (h : Aim e c w y) : Probe e w.1 w.2.1 (c.point w) :=
  h.test.probe

namespace Tuned
open scoped Ultra.Grow

variable (h : Tuned e c)
include h

theorem fine : Fine e := ⟨h.range.std,h.range.epos⟩
theorem rate : Rate (-e) c.K := Rate.of_real (h.range.scale ok)
theorem jac_live : Live c.jac := by
  have hk := h.range.moderate ok
  simp only [Live,Camera.jac,Real.norm_eq_abs]
  have hr : Module.finrank ℝ (V 3) = 3 := by simp [V]
  simp only [hr]
  ugrow [hk]

theorem ready {s t : Hy ℝ} (hs : Slot s t) : Ready 0.498 (c.take s t) :=
  ⟨hs,h.mask⟩

theorem exposed (hs : Slot w.1 w.2.1) (hv : Ev ((c.clip film w y).amp ≠ 0)) :
    Exposed e c w y := by
  obtain ⟨hg,hy⟩ := ev_and.mp (hv.mono fun h => c.passes h)
  refine ⟨⟨⟨h.range,hs,?_,?_⟩,?_⟩,hg,hy⟩
  · exact filter_all _ =>
      ((¡motor.χ_supp) _ (¡hg).aperture).trans (by darith)
  · have g := (h.lens hg).same
    simp only [Camera.point,mixed,norm_smul,Real.norm_eq_abs] at g
    ugrow [g,h.range.pos]
  · exact filter_all _ => ((¡motor.χ_supp) _ ¡hy).trans (by darith)

end Tuned

omit [Scale] [Scene] in
theorem closed_slab (C : Studio) : IsClosed (slab C) := by
  simp only [slab,Studio.Slot,Set.ofPred_and]
  have f : Continuous (fun z : Args => z.1) := continuous_fst
  have g : Continuous (fun z : Args => z.2.1) := continuous_snd.fst
  exact ((isClosed_le continuous_const f).inter ((isClosed_le f g).inter
    ((isClosed_le g continuous_const).inter (isClosed_le (g.sub f) continuous_const)))).inter
      (isClosed_le continuous_snd.snd.fst.norm continuous_const)

theorem Aim.near (h : Nearby (fun z : Hy (Args × V 3) => Aim e c z.1 z.2) (w,y)) :
    Aim e c w y := by
  obtain ⟨z,hz,g⟩ := h (Metric.ball (w,y) (hh ^ (1 : ℝ)))
    ((ok.rpow_pos _).mono (Metric.ball_mem_nhds _))
  have hg : Gap 1 z (w,y) :=
    Rate.pow_h.weak.of_le (hz.mono fun g => (dist_eq_norm z (w,y) ▸ (Metric.mem_ball.mp g).le))
  exact ⟨g.test.near ⟨.const _,.of_forall one_pos⟩
    (h.closed (.of_forall ((closed_slab _).preimage continuous_fst)) (fun _ h => h.test.slab_mem))
    hg.fst,
    h.closed (.of_forall (isClosed_le continuous_snd.norm continuous_const)) (fun _ h => h.space)⟩

end

def Stained (s : ℝ) (p : Hy Phase) (m : Hy Band) : Prop :=
  ∀ ⦃r v : Hy ℝ⦄ ⦃q : Hy Phase⦄, Ev (m r v q.1 q.2 ≠ 0) → Covers s p q

namespace Stained

variable {s : ℝ} {p q : Hy Phase} {m : Hy Band}

theorem mul_right (h : Stained s p m) (n : Hy Band) : Stained s p (m*n) := by
  intro r v q hv
  exact h (hv.mono left_ne_zero_of_mul)

theorem pin (m : Hy Band) (s : ℝ) (i : Hy Label) :
    Stained s (mark i) (m * pane s i) := by
  intro r v q hv
  exact hv.mono right_ne_zero_of_mul

variable [Scale] [Scene]

theorem passes {T : Hy Take} (h : Stained s p T.m) (hg : Passes T q) :
    Covers s p q :=
  h (hg.mono (·.mask))

theorem tune (h : Stained s p m) (hs : 0 < s)
    {e : Hy ℝ} (hq : Pitch e q.2) (hc : Covers s p q)
    (hm : Mask 0.498 m) (imp : Hy Bool) : Tuned e ⟨m,imp,‖q.2‖⟩ :=
  ⟨hq.range,hm,fun hg => hc.lens hs hq (h.passes hg)⟩

end Stained

/-! ## Pulling a step to joint variables -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section
variable [Scale]

structure Sweep (e p : Hy ℝ) (w : Hy (E → Args)) (y : Hy (E → V 3)) (z : Hy E) : Prop where
  fee : Ev (0.501*e ≤ p)
  warg : Tracks 0 0 w z
  yarg : Tracks (p-0.5*e) 0 y z

namespace Tracks
variable [Sound] {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : Hy (E → F)} {g : Hy (F → G)} {z : Hy E} {p q a : Hy ℝ}

theorem mono (h : Tracks p a f z) (hle : Ev (p ≤ q)) : Tracks q a f z :=
  h.centered.mono_p hle

theorem diagonal (h : Tracks 0 0 f z) (hle : Ev (0 ≤ p)) : Tracks p p f z :=
  h.reprice hle (.of_forall (by intro; darith))

theorem comp (g' : Tracks q a g (f z)) (h : Tracks p q f z) :
    Tracks p a (fun x => g (f x)) z :=
  h.outer g'.centered

omit [Sound] in
theorem diff (h : Tracks p a f z) : Ev (DifferentiableAt ℝ f z) := by
  filter_upwards [diff_of_jet 0 (h.centered.jet (.const _))] with _ hg
  have he := hg.add_const (f z)
  simpa only [sub_add_cancel] using he

end Tracks

namespace Sweep

variable {e p : Hy ℝ} {w : Hy (E → Args)} {y : Hy (E → V 3)} {z : Hy E}

theorem basic [Sound] (he : Fine e) (hw : Tracks 0 0 w z) (hy : Tracks 0 0 y z)
    (hf : Ev (0.501*e ≤ p)) : Sweep e p w y z :=
  ⟨hf,hw,hy.mono (filter_all _ => by darith [¡he.pos,¡hf])⟩

variable [Scene] {c : Hy Camera} (h : Sweep e p w y z) (g : Tuned e c)
include h

theorem aimed {P : Hy E → Prop} (hn : Nearby P z)
    (ha : ∀ x : Hy E, P x → Aim e c (w x) (y x)) :
    Aim e c (w z) (y z) :=
  Aim.near (hn.image (f := fun x => (w x,y x))
    (filter_all _ => (¡h.warg.diff).continuousAt.prodMk (¡h.yarg.diff).continuousAt) ha)

variable (ha : Aim e c (w z) (y z))
include g ha

theorem hinge :
    NSPHinge p (fun x => (c.clip film (w x) (y x)).ph) z := by
  let K : Hy ℝ := c.K
  let r : Hy ℝ := p-0.5*e
  have hf := h.fee
  have he := g.range.epos
  have hr : Ev (0 ≤ r) := by unfold r; exact filter_all _ => by darith [¡hf,¡he]
  have hq : Ev (0 ≤ 0.001*e) := he.mono fun he => by darith [he]
  have hs : Typed r (-e) (fun x => onScale K film.S (w x)) z := by
    have t := (h.warg.diagonal hq).outer (motor.test ha.test.test).phase
    have t' := (t.mul (.const g.rate.weak.out)).congr_cost (.of_forall (zero_add _))
    refine (t'.mono_p (hf.mono fun hf => by unfold r; darith [hf])).congr ?_
    exact g.rate.nz.mono fun hg => Eventually.of_forall fun _ => (div_mul_cancel₀ _ hg).symm
  have hu : Typed r (-e) (fun x => K • (w x).2.2.2) z :=
    (((h.warg.snd.snd.snd.mono hr).typed (Quote.of_lim ha.test.test.norm.1)).const_smul_cost
      g.rate.weak.real).congr_cost (.of_forall (add_zero _))
  have hy := h.yarg.typed (.unit ha.space)
  exact NSPHinge.of_typed ok (hs.sub
    ((hy.bilinear dotProductB hu).congr_cost (.of_forall (zero_add _))))
    (he.mono fun he => by unfold r; darith [he]) (.of_forall (by intro; unfold r; darith))

open scoped Real

theorem paid : Paid p 0 (fun x => c.clip film (w x) (y x)) z := by
  refine ⟨h.hinge g ha,?_⟩
  have hf := h.fee
  have he := g.range.epos
  have hp : Ev (0 ≤ p) := filter_all _ => by darith [¡hf,¡he]
  have hu : Ev (p-0.5*e ≤ p) := he.mono fun he => by darith [he]
  have hm := (h.warg.diagonal hp).outer
    ((g.mask.typed ha.test.test).mono_p (filter_all _ => by darith [¡hf,¡he]))
  have ht := (h.warg.diagonal hp).outer
    (((motor.test ha.test.test).amp c.imp).mono_p (filter_all _ => by darith [¡hf,¡he]))
  have hx := (h.warg.snd.snd.fst.mono hp).outer (motor.χ_typed _)
  have hy := (h.yarg.mono hu).outer (motor.χ_typed _)
  have hn := (hx.mul hy).mul (Typed.const (Quote.const ((2*π)^3)⁻¹).out)
  simp only [Camera.clip,Sym.paint,div_eq_mul_inv]
  exact (hn.smul (hm.smul ht)).congr_cost (.of_forall (by intro; simp))

end Sweep
end

/-! ## Precise first variation -/

def action (g : Met) (F : Sym) (s t : ℝ) (q : Phase)
    (ds dt : ℝ) (dx dy : V 3) : ℝ :=
  dt * cov g t (exit F s t q) 0 + dx ⬝ᵥ (exit F s t q).2 -
    (ds * cov g s (entry F s t q) 0 + dy ⬝ᵥ q.2)

def recoil (F : Sym) (c : Camera) (w : Args) (y : V 3) : V 3 :=
  c.K • ((entry F w.1 w.2.1 (c.point w)).1 - y)

def flux (g : Met) (F : Sym) (c : Camera) (w : Args) (y : V 3)
    (dw : Args) (dy : V 3) : ℝ :=
  action g F w.1 w.2.1 (c.point w) dw.1 dw.2.1 dw.2.2.1 dy +
    (dw.2.2.2 ⬝ᵥ recoil F c w y)

theorem flux_raw (g : Met) (F : Sym) (c : Camera)
    (w : Args) (y : V 3) (dw : Args) (dy : V 3)
    (h : DifferentiableAt ℝ (raw F.S) (stretch c.K w))
    (hg : F.S.Generates g w.1 w.2.1 w.2.2.1 (c.K • w.2.2.2)) :
    fderiv ℝ (raw F.S) (stretch c.K w) (stretch c.K dw) -
      (y ⬝ᵥ (c.K • dw.2.2.2) + dy ⬝ᵥ (c.K • w.2.2.2)) =
      flux g F c w y dw dy := by
  change DifferentiableAt ℝ (raw F.S) (w.1,w.2.1,w.2.2.1,c.K • w.2.2.2) at h
  refine (congrArg (· - _) (raw_D h dw.1 dw.2.1 dw.2.2.1 (c.K • dw.2.2.2))).trans ?_
  rw [hg.start,hg.stop,dotProduct_comm y,smul_dotProduct,smul_dotProduct,flux,recoil,
    dotProduct_smul (v := dw.2.2.2),dotProduct_sub,mul_neg,smul_sub]
  simp only [action,entry,exit,Camera.point,mixed]
  abel

theorem flux_derivative (g : Met) (F : Sym) (c : Camera)
    {w : E → Args} {y : E → V 3} {z : E}
    (hw : DifferentiableAt ℝ w z) (hy : DifferentiableAt ℝ y z)
    (h : DifferentiableAt ℝ (raw F.S) (stretch c.K (w z)))
    (hg : F.S.Generates g (w z).1 (w z).2.1 (w z).2.2.1 (c.K • (w z).2.2.2))
    (v : E) :
    fderiv ℝ (fun x => (c.clip F (w x) (y x)).ph) z v =
      flux g F c (w z) (y z) (fderiv ℝ w z v) (fderiv ℝ y z v) := by
  have r := (stretch c.K).hasFDerivAt.comp z hw.hasFDerivAt
  have a := (h.hasFDerivAt.comp z r).sub
    (dotProductB.hasFDerivAt_of_bilinear hy.hasFDerivAt r.snd.snd.snd)
  exact (DFunLike.congr_fun a.fderiv v).trans (flux_raw g F c (w z) (y z)
    (fderiv ℝ w z v) (fderiv ℝ y z v) h hg)

theorem Sweep.flux_eq [Scale] [Scene] {e p : Hy ℝ}
    {w : Hy (E → Args)} {y : Hy (E → V 3)} {z : Hy E} {c : Hy Camera}
    (h : Sweep e p w y z) (ha : Aim e c (w z) (y z)) (v : Hy E) :
    Ev (fderiv ℝ (fun x => (c.clip film (w x) (y x)).ph) z v =
      flux air film c (w z) (y z) (fderiv ℝ w z v) (fderiv ℝ y z v)) :=
  filter_all _ => flux_derivative air film c ¡h.warg.diff ¡h.yarg.diff
    ¡ha.probe.phase_diff ¡ha.probe.generates v

section
variable [Scale] {a : Hy ℝ}

omit [NormedSpace ℝ E] in
theorem Quote.finite_sum {ι : Type} {f : Hy (ι → E)} (h : ∀ i, Quote a (f i)) (s : Finset ι) :
    Quote a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact .zero
  | insert i _ hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem Quote.dot_all [Sound] {ι : Type} [Fintype ι] {w : Hy (ι → ℝ)}
    (h : ∀ v : ι → ℝ, Quote a (v ⬝ᵥ w)) : Quote a w := by
  classical
  have g (i : ι) : Quote a (fun {_} => (Pi.single i (w i) : ι → ℝ)) := by
    have hi := h (Pi.single i 1)
    simp only [single_dotProduct,one_mul] at hi
    exact hi.map (ContinuousLinearMap.single ℝ (fun _ => ℝ) i)
  refine (Quote.finite_sum (f := fun i => Pi.single i (w i)) g Finset.univ).congr ?_
  exact .of_forall (Finset.univ_sum_single _)

theorem Tuned.recoil_gap [Scene] {e : Hy ℝ} {c : Hy Camera}
    {w : Hy Args} {y : Hy (V 3)} (h : Tuned e c) (g : Quote a (recoil film c w y)) :
    Gap (a+e) (entry film w.1 w.2.1 (c.point w)).1 y :=
  (((h.rate.inv.weak.smul g).shift (.of_forall (by intro; darith))).congr
    (h.rate.nz.mono fun h => inv_smul_smul₀ h _))

end

section
variable [Scale]

theorem Live.smul {x : Hy E} {c : Hy ℝ} (h : Live c) (g : Live x) : Live (c • x) := by
  simp only [Live,norm_smul]
  exact Budget.Bound.trans (.of_ev_eq (.of_forall (one_mul _).symm)) (h.out.mul g.out)

omit [NormedSpace ℝ E] in
theorem Modest.pair {F : Type} [NormedAddCommGroup F] {x : Hy E} {y : Hy F}
    (h : Modest x) (g : Modest y) : Modest (x,y) :=
  h.out.max g

omit [NormedSpace ℝ E] in
theorem Modest.sub {x y : Hy E} (h : Modest x) (g : Modest y) : Modest (x-y) := by
  simp only [sub_eq_add_neg]
  refine h.add ?_
  exact g.le (.of_forall (norm_neg _).le)

omit [NormedSpace ℝ E] in
theorem Modest.unit {x : Hy E} (h : Ev (‖x‖ ≤ 1)) : Modest x :=
  Budget.Bound.of_le (.of_forall (norm_nonneg _)) h

end

/-! ## Application: fixed endpoints -/

variable [Scale] [Scene]

/-- Liveness implies the existence of at least one gate (without yet
looking at its momentum). -/
theorem passes_of_tap {T : Hy Take} {x y : Hy (V 3)}
    (h : Ev (T.tap film x y ≠ 0)) : ∃ k : Hy (V 3), Passes T (x,k) := by
  refine ev_exists.mp (show Ev (∃ k, T.gate film (x,k)) from ?_)
  filter_upwards [h] with _ hn
  by_contra! g
  apply hn
  rw [Take.tap,Sym.kernel_pic]
  have hz : T.pic film x y = 0 := by
    funext k
    rw [Take.pic_head,show T.head film x k = 0 from
      by_contra fun he => g k (Take.gate_of_head he),smul_zero,smul_zero,smul_zero]
    rfl
  change intV (T.pic film x y) = _
  rw [hz,map_zero]

theorem Tuned.fixed {c : Hy Camera} {e s t : Hy ℝ}
    (h : Tuned e c) (hs : Slot s t) {x y : Hy (V 3)}
    (hv : Live ((c.take s t).tap film x y)) :
    ∃ k : Hy (V 3), Passes (c.take s t) (x,k) ∧ Pitch e k ∧
      Gap (0.499*e) (entry film s t (x,k)).1 y := by
  let w : Hy (V 3 → Args) := fun u => (s,t,x,u)
  let n : Hy (V 3 → Note Mtx) := fun u => c.clip film (w u) y
  have act {u : Hy (V 3)} (hu : Chimes n u) : Exposed e c (w u) y :=
    h.exposed hs hu
  have sw (u : Hy (V 3)) : Sweep e (0.501*e) w (fun _ => y) u :=
    .basic h.fine (.prodMk (.const _) (.prodMk (.const _) (.prodMk (.const _) .id)))
      (.const _) (.of_forall le_rfl)
  have hn : Screen (0.501*e) 0 n :=
    ⟨.const _,⟨0,fun _ hu =>
      (Modest.of_lim (act hu).test.test.norm.1).sub (.const 0)⟩,
     fun u g => (sw u).paid h ((sw u).aimed g (fun _ hu => (act hu).toAim))⟩
  have hi : Live (∫ u, (n u).val) := (h.jac_live.smul hv).congr
    (filter_all _ =>
      (c.integrates ¡h.rate.nz ¡((h.ready hs).regular (.const 0)) x y).2.symm)
  obtain ⟨u,hu,hd⟩ := hn.stationary hi
  refine ⟨_,(act hu).passes,(act hu).probe.pitch,?_⟩
  suffices hb : Quote (-(0.501*e)) (recoil film c (w u) y) from
    (h.recoil_gap hb).shift (.of_forall (by intro; darith))
  refine .dot_all (fun v => (hush_apply hd v).congr ?_)
  filter_upwards [(sw u).flux_eq (act hu).toAim v] with _ he
  refine he.trans ?_
  have hw := (hasFDerivAt_const (𝕜 := ℝ) s u).prodMk ((hasFDerivAt_const (𝕜 := ℝ) t u).prodMk
    ((hasFDerivAt_const (𝕜 := ℝ) x u).prodMk (hasFDerivAt_id (𝕜 := ℝ) u)))
  have hwd : fderiv ℝ w u v = (0,0,0,v) := DFunLike.congr_fun hw.fderiv v
  rw [hwd,fderiv_const_apply]
  simp [flux,action]

def Take.camera (T : Take) (K : ℝ) : Camera := ⟨T.m,T.imp,K⟩

theorem Ready.tune {T : Hy Take} (h : Ready 0.498 T) {s : ℝ} {p : Hy Phase}
    (hs : 0 < s) (hg : Stained s p T.m) {x y : Hy (V 3)} (hv : Ev (T.tap film x y ≠ 0)) :
    ∃ K e : Hy ℝ, Tuned e (T.camera K) := by
  obtain ⟨k,hk⟩ := passes_of_tap hv
  obtain ⟨e,he⟩ := h.probe hk
  exact ⟨_,_,hg.tune hs he.pitch (hg.passes hk) h.mask T.imp⟩

theorem Ready.fixed {T : Hy Take} (h : Ready 0.498 T) {x y : Hy (V 3)}
    (hv : Live (T.tap film x y)) :
    ∃ (k : Hy (V 3)) (e : Hy ℝ), Passes T (x,k) ∧ Pitch e k ∧
      Gap (0.499*e) (entry film T.s T.t (x,k)).1 y := by
  have hs : (0:ℝ) < 0.498 := by darith
  have he : Ev (T.tap film x y =
      ∑ i ∈ catalog 0.498, (T.pin 0.498 i).tap film x y) := by
    filter_upwards [tap_partition T hs] with _ he
    simp only [he,Finset.sum_apply]
  obtain ⟨i,_,hi⟩ := Live.sum (catalog_small _) (hv.congr he)
  obtain ⟨K,e,hc⟩ := (h.pin hs (.of_forall le_rfl) i).tune hs (.pin ..) hi.nz
  obtain ⟨k,hk,hq⟩ := hc.fixed h.slot hi
  exact ⟨k,e,(pass_pin hk).1,hq⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Rig
