module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Red.Lantern
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPlayTailAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.RenderBase
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskStory
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.WrIn
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Compare
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.SourceMarch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Red

/-!
# Phase criterion in the red halo

Angular geometry: apply the zoom-tail gradient estimate, centering
the roll chart at the point under test.

Amplitude: in each active lane above the depth threshold, invoke
the usual WKB evaluation identities; taper the carrier as well.
In the tapering zone the emitted jets are already very small.

For the long march in the ring test we isolate a group of packets:
all echoes meeting the region between the red barrier and its moving
dip before the slab ends. These echoes stay in the required patch;
use the clock estimate of `Lantern`.

Provides `RedAPI` and `Dual.LongAPI`. See Hm.
-/
set_option autoImplicit false

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions SmoothBranching.Ultra.Extensions
open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
  SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open _root_.Filter Topology SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray Branching.Stab.Laser.Exterior SmoothBranching.Stab.Laser.Exterior Exterior.Wrap
open Port.Control Port.Control.Base Branching.Wedge SmoothBranching.Wedge
open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open Branching.WJ SmoothBranching.WJ Glazier

/-! ## Recentered roll -/

namespace Roll

open Branching.Frame SmoothBranching.Frame SmoothBranching.Ultra.Frame SmoothBranching.Wedge.RollAngular

lemma roll_zero (r : Rates) (t) : r.roll t 0 = 0 := by simp [Rates.roll]

lemma roll_mul {r : Rates} (h : r.Weights) (t) (z) :
    r.roll t z = r.scale4 (r.d t 0) * r.roll 0 z := by
  unfold Rates.roll Rates.scale4
  rw [r.d_eq,h.scale_exp,sub_zero,show z 0 - t = (0-t)+z 0 by ring, r.dil_add,mul_assoc]
  ext i
  refine Fin.cases ?_ (fun _ => rfl) i
  simp

lemma roll_long {f : V 4 → ℝ} (h : DifferentiableAt ℝ f 0) (r : Rates) (t) :
    pd 1 (f ∘ r.roll t) 0 = r.d t 0 * pd 1 f 0 := by
  have col : pd 1 (r.roll t) 0 = r.d t 0 • Pi.single 1 1 := by
    ext i
    rw [r.pd_roll]
    by_cases e : i = 1
    · subst i; simp [Rates.d]; rfl
    · simp [e]
  rw [pd,fderiv_comp _ (by rwa [roll_zero])
    ((r.contDiff_roll t).differentiable one_ne_zero _),ContinuousLinearMap.comp_apply,
    ← pd,col,map_smul,roll_zero]
  rfl

lemma dfee {z : Hy (V 4)} {f : Hy (V 4 → V 4)} (h : Fee f z) :
    AllJetAt .base 1 (fderiv ℝ f) z :=
  h.fderiv.congr (filter_all _ => .of_forall fun _ => by rw [fderiv_sub_const])

lemma cfee {z : Hy (V 4)} {f : Hy (V 4 → V 4)} (h : Fee f z) :
    Ev (ContDiffAt ℝ 2 f z) :=
  (h 2).cd.mono fun a => by
    simpa using a.add (contDiffAt_const (c := f z))

lemma time_deriv {z : V 4} {f : V 4 → V 4} (h : ContDiffAt ℝ 2 f z)
    {t : ℝ} (e : ∀ y, f y 0 = t + y 0) :
    ∀ᶠ y in 𝓝 z, ∀ v, fderiv ℝ f y v 0 = v 0 := by
  let L : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  filter_upwards [h.eventually (by decide)] with y hy v
  have k := L.hasFDerivAt.comp y ((hy.differentiableAt (by decide)).hasFDerivAt)
  rw [show L ∘ f = fun y => t + L y from funext e] at k
  exact DFunLike.congr_fun (k.unique (L.hasFDerivAt.const_add t)) v

lemma recenter {a : ℕ} {r : Rates} (v : r.Valid a) (q : r.Weights)
    {d : Hy ℝ} (pos : Ev (0 < d)) (tiny : d ≺ 1)
    {χ : Hy (V 4 → V 4)} {φ : Hy (V 4 → ℝ)}
    (fee : Fee χ 0)
    {T : Hy ℝ} (time : Ev (∀ z, χ z 0 = T + z 0))
    (field : Ev (ContDiffAt ℝ 2 φ (χ 0)))
    (jet : JetAt .base 2 1 (fun z => φ (χ (r.scale4 d * z))) 0)
    (long : 1 ≲ d * pd 1 (φ ∘ χ) 0)
    (pre : ∀ x : Hy (V 4), ∃ u : Hy (V 4),
      Ev (fderiv ℝ χ 0 u = x) ∧ ‖u‖ ≲ ‖x‖) :
    Angular φ (χ 0) d := by
  let t : Hy ℝ := -(Real.log d / r.κ)
  have dt : Ev (r.d t 0 = d) :=
    pos.mono fun hd => by
      rw [r.d_eq]
      simp [t, div_mul_cancel₀ _ v.κ_pos.ne', Real.exp_log hd]
  have g : Good φ χ r t 0 := by
    refine ⟨filter_all _ => ⟨_,v⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change r.d t 0 ≲ 1
      ugrow [tiny,dt]
    · have f : JetAt .base 2 1 (r.roll 0) 0 :=
        .of_near (r.contDiff_roll 0).contDiffAt (.const _)
      refine (f.comp_left (by simpa only [roll_zero] using jet) (.const _)).congr ?_
      exact dt.mono fun e => .of_forall fun _ => by
        rw [phase,Function.comp_apply,Function.comp_apply,roll_mul q,e]
    · have col : Ev (pd 1 (phase φ χ r t) 0 = r.d t 0 * pd 1 (φ ∘ χ) 0) :=
        filter_all _ => roll_long (((¡field).comp 0 ¡(cfee fee)).differentiableAt
          (by decide)) _ _
      ugrow [col,long,dt]
    · exact filter_all _ => by
        constructor <;> rw [roll_zero]
        · exact ¡(cfee fee)
        · exact ¡field
        · exact time_deriv ¡(cfee fee) ¡time
    · simp only [roll_zero]; exact Budget.bound_base.mp (dfee fee).val
    · simp only [roll_zero]; exact Budget.bound_base.mp (dfee fee).fderiv.val
    · simpa only [roll_zero]
  have A := g.angular
  simp only [roll_zero] at A
  refine ⟨?_,A.transverse⟩
  have f : ‖k φ (χ 0)‖ ≐ (r.d t 0)⁻¹ := A.frequency
  ugrow [f,dt]

end Roll

lemma translated {a : ℕ} {r : Frame.Rates} (v : r.Valid a) (q : r.Weights)
    {d : Hy ℝ} (pos : Ev (0 < d)) (tiny : d ≺ 1)
    {z x : Hy (V 4)} {χ : Hy (V 4 → V 4)} {φ : Hy (V 4 → ℝ)}
    (fee : Fee χ z) (eq : Ev (χ z = x)) (time : Ev (∀ y, χ y 0 = y 0))
    (field : Ev (ContDiffAt ℝ 2 φ x))
    (jet : JetAt .base 2 1 (fun w => φ (χ (z + r.scale4 d * w))) 0)
    (long : 1 ≲ d * pd 1 (φ ∘ χ) z)
    {ψ : Hy (V 4 → V 4)} (back : Fee ψ x) (e : Ev (ψ x = z)) (inv : Ev (χ ∘ ψ =ᶠ[𝓝 x] id)) :
    RollAngular.Angular φ x d := by
  let g : Hy (V 4 → V 4) := fun y => χ (z+y)
  have ge : Ev (g 0 = x) := eq.mono fun h => by unfold g; rwa [add_zero]
  have k : RollAngular.Angular φ (g 0) d := by
    refine Roll.recenter v q pos tiny ?_ (T := z 0)
      (time.mono fun h y => h _) (filter_all _ => by rw [¡ge]; exact ¡field) jet ?_ ?_
    · refine ((fee.congr_point (filter_all _ => (add_zero _).symm)).comp_add_left z).congr ?_
      exact filter_all _ => .of_forall fun _ => by unfold g; beta_reduce; rw [add_zero]
    · have n : Ev (pd 1 (φ ∘ g) 0 = pd 1 (φ ∘ χ) z) :=
        filter_all _ => by
          show pd 1 (fun y => (φ ∘ χ) (z+y)) 0 = _
          rw [pd, fderiv_comp_add_left,add_zero]; rfl
      ugrow [long,n]
    · intro w
      have v0 := Budget.bound_base.mp (Roll.dfee back).val
      refine ⟨fderiv ℝ ψ x w, filter_all _ => by
        have n := (¡inv).fderiv_eq (𝕜 := ℝ)
        rw [fderiv_comp _ (by rw [¡e]; exact (¡(Roll.cfee fee)).differentiableAt (by decide))
          ((¡(Roll.cfee back)).differentiableAt (by decide)),¡e,fderiv_id] at n
        unfold g
        rw [fderiv_comp_add_left,add_zero]
        exact DFunLike.congr_fun n w, by vgrow [v0]⟩
  have kn := ge.mono fun e => congrArg (fun y => ‖RollAngular.k φ y‖) e
  refine ⟨by ugrow [k.frequency,kn],fun b c hb hc => ?_⟩
  have t := k.transverse b c
    (filter_all _ => by rw [¡ge]; exact ¡hb) (filter_all _ => by rw [¡ge]; exact ¡hc)
  have v := ge.mono fun e => congrArg
    (fun y => c ⬝ᵥ fderiv ℝ (RollAngular.k φ) y (tx 0 b)) e
  ugrow [t,v,kn]

variable [Keys] [Album.Base] [Base] [Layout] [Plan] [Mount] [Layout.Suit]
  [Aperture.Data] [Next.West] [Wrap.Data] [Fill.Rim]
variable {e : Cal.Env} {p : Hy (Cue e)}

local notation "B" => Exterior.board e
local notation "R" => Show.ref (show0 e)
local notation "F" => Board.fleet B
local notation "S" => Board.S B
local notation "j" => Layout.Suit.beam e
local notation "M" => Fill.rim e
local notation "c" => Aperture.view e p
variable {x y z : Hy (V 4)}

local notation "wx" => Z e p
local notation "uz" => (Board.unX B ∘ Z e p)
local notation "tag" => Board.tag B
local notation "D" => fun y => View.ρ tag (wx y)
local notation "WD" => Mold.D M c (-1) 0

local notation "r" => Wrap.rep e p

namespace Session

variable (s : Session p y)
include s

lemma angular (m : Ev (mask p y < 5)) : RollAngular.Angular (r).φ y (D y) := by
  refine translated s.mold.ok.aligned.valid s.toRig.weights s.pos s.tiny
    (s.toRig.active_fee s.red (s.band.mono (·.1))) (s.toRig.align (s.band.mono (·.1)))
    (.of_forall fun _ => rfl)
    (s.phase.cd.mono fun v => v.of_le (by decide))
    ?_ (s.stripe.long (s.ray m)) (s.toRig.uz_fee s.red) (.of_forall rfl)
    (s.toRig.uz_left (s.band.mono (·.1)))
  exact (s.stripe.phase 2).congr (filter_all _ => .of_forall fun _ => by
    change _ = (r).φ (X e p (uz y + (S).r.scale4 ((S).ρ (sp (uz y))) * _))
    rw [Rig.rho_un]; rfl)

lemma ink (m : Ev (mask p y < 5)) : Ink pulse (param e B p) (u e p) r (westCoeff p) y where
  toPaint := s.paint
  cdg := s.bg.cd
  cdφ := s.phase.cd
  phase := (s.phase_low m).of_le (filter_all _ => by decide)
  amp := s.amp
  del := s.del
  eik := s.eik m
  nz := by
    have f : ‖waveVec r y‖ ≐ (D y)⁻¹ := (s.angular m).frequency
    ugrow [f,s.tiny,s.pos,Glazier.rates pulse]
  curvature _ := (s.angular m).transverse

end Session

/-! ## Tapering -/

section
omit [Keys] [Album.Base] [Base] [Layout] [Plan] [Mount] [Layout.Suit]
  [Aperture.Data] [Next.West] [Wrap.Data] [Fill.Rim]

def tail (f : V 4 → ℝ) (x : V 4) := Real.smoothTransition (2 - 3 * f x)

/-- Taper deeper in the mask. -/
def tint (u : Glass SymIx) : Glass SymIx :=
  { u with
    «B» := fun v => tail u.r v • u.B v
    «D» := fun v => tail u.r v • u.D v }

lemma tail_cost {f : Hy (V 4 → ℝ)} (k : JetAt .base 2 (rate pulse) f x) :
    JetAt .base 2 (1 * rate pulse ^ 2) (tail f) x := by
  have l := Budget.bound_base.mpr (Glazier.rates pulse).1
  exact zoom_cost l
    ((JetAt.const (.trans (.const ‖(2 : ℝ)‖) l)).sub
      ((k.const_smul (.const 3)).mono (by ugrow [])))
    (Rig.j_trans _ 2)

lemma tint_beam (u : Glass SymIx) (x) : BeamCopy (tint u) x u x :=
  ⟨Copies.same.mpr .rfl, Copies.same.mpr .rfl, Copies.same.mpr .rfl⟩

lemma tint_copy (u : Glass SymIx) (x)
    (k : ContinuousAt u.r x) (l : u.r x < 0.2) : GlassCopy (tint u) x u x := by
  have t : ∀ᶠ y in 𝓝 x, tail u.r y = 1 :=
    (k.eventually (gt_mem_nhds l)).mono fun _ v =>
      Real.smoothTransition.one_of_one_le (by linarith)
  exact ⟨tint_beam .., Copies.same.mpr .rfl,
    Copies.same.mpr (t.mono fun _ v => by simp [tint,v]),
    Copies.same.mpr (t.mono fun _ v => by simp [tint,v])⟩

lemma tint_off {u : Hy (Glass SymIx)} {P : Hy (Coeff SymIx)}
    (k : Ev (ContinuousAt u.r x)) (l : Ev (1 < u.r x)) (p0 : ‖(P x).c‖ ≲ 1) :
    Power pulse P (tint u) x := by
  have t : Ev (∀ᶠ y in 𝓝 x, tail u.r y = 0) :=
    filter_all _ => ((¡k).eventually (lt_mem_nhds ¡l)).mono fun _ v =>
      Real.smoothTransition.zero_of_nonpos (by linarith)
  exact Paste.zero_power (t.mono fun h => h.mono fun _ v => by simp [tint,v])
    (t.mono fun h => h.mono fun _ v => by simp [tint,v]) p0

lemma faint_power {u : Hy (Glass SymIx)} {P : Hy (Coeff SymIx)}
    (sub : Substrate P x) (p0 : ‖(P x).c‖ ≲ 1)
    (l : Ev (u.r x ≤ 1)) (g : ‖grad u.φ x‖ ≲ rate pulse)
    (m : ‖u.μ x‖ ≲ rate pulse ^ 2)
    (b : JetAt .base 2 ((pulse.K^2)⁻¹) u.B x)
    (d : ‖u.D x‖ ≲ (pulse.K^2)⁻¹) (cd : Ev (ContinuousAt u.D x)) :
    Power pulse P u x := by
  have s : ‖P x‖ ≲ 1 := by
    change ‖((P x).a,(P x).b,(P x).c)‖ ≲ 1
    vgrow [sub.sound.bdd,sub.b,p0]
  have k : (pulse.K^2)⁻¹ ≲ Phase.small pulse := by
    ugrow [pulse.K_sub,Glazier.rates pulse]
  refine ⟨b.cd, cd, l.mono (fun h l => (not_lt.mpr h l).elim),
    (Budget.bound_base.mp b.val).trans k,d.trans k,?_,?_,?_⟩
  · refine (resid_bound (P x) (j2 u.B x)).trans ?_
    ugrow [s,k,j2_of_jet b]
  · have c0 := grad_of_jet (b.of_le (filter_all _ => by decide))
    unfold Glazier.rate at g
    unfold Phase.small
    have b0 : Ev (‖fun i => grad u.φ x i • u.D x‖ ≤ ‖grad u.φ x‖ * ‖u.D x‖) :=
      filter_all _ => (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
        (norm_smul_le ..).trans (mul_le_mul_of_nonneg_right (norm_le_pi_norm _ _) (norm_nonneg _))
    vgrow [b0,c0,g,d,pulse.K_pos,pulse.K_sub]
  · have a : ‖u.spike pulse.K x‖ ≲ 1 :=
      (strike_bound pulse.K (u.D x) (u.μ x)).trans (by ugrow [m,d,Glazier.rates pulse])
    vgrow [a,p0]

end

variable (p) in
def light : Hy (Glass SymIx) := tint (glass r pulse.K (mask p))

namespace Rig

variable (g : Rig p)
include g

lemma mask2 (h : redHalo e y) : JetAt .base 2 (rate pulse) (mask p) y :=
  (g.jmask h).of_le (filter_all _ => by decide)

lemma faint (h : redHalo e y) (off : Ev (0.2 ≤ mask p y)) (l : Ev (mask p y ≤ 1)) :
    Power pulse (westCoeff p) (light p) y := by
  have m := l.mono fun v => v.trans_lt (by norm_num : (1:ℝ) < 5)
  have t := tail_cost (g.mask2 h)
  have s := g.marked h m
  have i := s.ink m
  refine faint_power (g.west h).base (g.mild h off) l i.grad_bound
    (Budget.bound_base.mp (i.mu_jet (m := mask p)).val) ?_ ?_ ?_
  · have k := s.faded off
    have b := jet_of_j2 (B_cd k i.phase2 (mask p)) (carrier_top k i.phase2 (mask p))
    refine (t.smul b (.const _)).mono ?_
    unfold dust
    ugrow [Glazier.rates pulse,s.tiny]
  · have b := D_bound (s.faded off) (mask p)
    have k := Budget.bound_base.mp t.val
    change ‖Red.tail (mask p) y • (glass r pulse.K (mask p)).D y‖ ≲ _
    unfold dust at b
    vgrow [b,k,s.tiny,Glazier.rates pulse]
  · exact filter_all _ => (¡t.cd).continuousAt.smul ¡(D_cont i.amp i.phase2 (mask p))

lemma glow [Reduced.ReducedAPI] (h : redHalo e y) :
    Lit pulse (westCoeff p) (light p) y := by
  refine ⟨(g.west h).base,⟨(g.jmask h).cd, ?_,?_⟩,?_⟩
  · exact (j2_of_jet (g.mask2 h)).trans (by ugrow [Glazier.rates pulse])
  · intro l
    exact (((g.marked h l).ink l).beam (mask p)).copy
      (.of_forall rfl) (.of_forall (tint_beam ..))
  have k := (g.jmask h).cd.mono fun w => w.continuousAt
  by_cases d : Ev (mask p y < 0.2)
  · have m : Ev (mask p y < 5) := d.mono (·.trans (by norm_num))
    have i := (g.marked h m).ink m
    have v := i.power (mask p) (d.mono fun a b => (not_lt.mpr
      (a.le.trans (by norm_num)) b).elim)
    exact v.copy (.of_forall rfl) (filter_all _ => tint_copy _ _ ¡k ¡d)
  have o : Ev (0.2 ≤ mask p y) := (ev_not.mpr d).mono le_of_not_gt
  by_cases l : Ev (1 < mask p y)
  · exact tint_off k l (g.mild h o)
  exact g.faint h o ((ev_not.mpr l).mono le_of_not_gt)

end Rig

/-! ## Fixed patch -/

open _root_.Set
local notation "Cap" => Mold.cap M (-1)

section
omit [Keys] [Album.Base] [Base] [Layout] [Plan] [Mount] [Layout.Suit]
  [Aperture.Data] [Next.West] [Wrap.Data] [Fill.Rim]

lemma inflate (P : Hy (ℝ → Prop)) (h : ∀ u : Hy ℝ, u ≺ 1 → Ev (P u)) :
    ∃ δ : ℝ, 0 < δ ∧ Ev (∀ u, |u| ≤ δ → P u) := by
  obtain ⟨t,v,k⟩ := exists_set_of_near P fun u a => h u (near_zero_iff.mp a)
  obtain ⟨δ,pos,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp v
  exact ⟨δ,pos,k.mono fun f u a => f u (sub (by simpa using a))⟩

end

set_option genSizeOf false
set_option genInjectivity false

variable (p) in
structure Patch (f : V 4 → ℝ) : Prop where
  cd : ContDiff ℝ high f
  cap : Ev (∀ y, f y < 4 → y ∈ Cap)
  red (y : Hy (V 4)) : redHalo e y → Ev (f y ≤ 1)
  patch (y : Hy (V 4)) : Ev (f y < 4) →
    Ev (‖sp y‖ < 1 / 3) ∧ ‖j2 f y‖ ≲ 1 ∧ Lit pulse (westCoeff p) (light p) y

namespace Rig

open scoped _root_.ContDiff

def distance (e : Cal.Env) (y : V 4) := rad (gate e y) ^ 2

omit [Keys] [Album.Base] [Layout] [Plan] [Mount] [Layout.Suit]
  [Aperture.Data] [Next.West] [Wrap.Data] [Fill.Rim] in
lemma distance_iff : redHalo e y ↔ distance e y ≺ 1 := by
  rw [gate_iff,near_nhds_iff]
  simp only [dist_zero_right, distance]
  have a : Ev (‖gate e y‖ ≤ rad (gate e y)) := filter_all _ => norm_le_rad _
  have b : Ev (rad (gate e y) ≤ √3 * ‖gate e y‖) :=
    filter_all _ => by simpa using rad_le (gate e y)
  constructor <;> intro h <;> ugrow [a,b,h]

variable (g : Rig p)
include g

lemma opens : IsOpen Cap :=
  isOpen_lt g.mold.smooth.continuous continuous_const

lemma encloses : closure Cap ⊆ (R).chamber := by
  have s : closure Cap ⊆ {y | (M).f y ≤ -1} := closure_minimal
    (fun y h => (show (M).f y < -1 from h).le) (isClosed_le g.mold.smooth.continuous continuous_const)
  exact fun y hy => ⟨rad_nonneg _, (g.mold.inside y
    ((show (M).f y ≤ -1 from s hy).trans (by norm_num))).le⟩

lemma bounds {y} (h : y ∈ closure Cap) : ‖sp y‖ < 1 / 3 :=
  lt_of_le_of_lt ((norm_le_rad _).trans (g.encloses h).2)
    (g.mold.ok.small.trans (by norm_num))

lemma rim_distance : ∃ δ : ℝ, 0 < δ ∧ Ev (∀ y, |distance e y| ≤ δ → y ∈ Cap) := by
  obtain ⟨δ,pos,k⟩ := inflate (fun t => ∀ y, distance e y = t → y ∈ Cap)
    (fun _ small => ev_forall.mpr fun _ => ev_imp.mpr fun h =>
      g.cap (distance_iff.mpr (by ugrow [small,h])))
  exact ⟨δ,pos,k.mono fun v y h => v _ h y rfl⟩

lemma cap_jet {f : V 4 → ℝ} (cd : ContDiff ℝ ∞ f)
    (per : Function.Periodic f (tx (B).P 0)) (h : Ev (y ∈ Cap)) :
    ‖j2 f y‖ ≲ 1 := by
  obtain ⟨k,t,n⟩ := g.season (y 0)
  obtain ⟨q,-,m⟩ := (isCompact_closedBall (0 : V 3) (1 / 3)).exists_near
    (h.mono fun a => mem_closedBall_zero_iff.mpr (g.bounds (subset_closure a)).le)
  have v : Near (𝓝 (tx t q)) (y + k • tx (B).P 0) :=
    ((n.prodMk m).map (continuous_fst.tx continuous_snd).continuousAt).congr
      (filter_all _ => by
        refine (congrArg₂ tx rfl ?_).trans (tx_sp (y + k • tx (B).P 0))
        change sp y = sp y + k • sp (tx (B).P (0 : V 3))
        simp)
  exact j2_of_jet (periodic_jet (.of_near cd.contDiffAt v)
    (filter_all _ => per.zsmul k) 2)

lemma patch [Theory] [Reduced.ReducedAPI] : ∃ f, Patch p f := by
  obtain ⟨δ,u,led⟩ := Theory.thicken _ _ _ (distance e) fun _ d =>
    g.glow (distance_iff.mpr d)
  obtain ⟨ε,v,b⟩ := g.rim_distance
  let f (y : V 4) := 4 * distance e y / min δ ε
  have pos : 0 < min δ ε := lt_min u v
  have cd : ContDiff ℝ ∞ f :=
    (contDiff_const.mul (contDiff_sq_rad.comp g.cdGate)).div_const _
  have close (y : V 4) (h : f y < 4) : |distance e y| < min δ ε := by
    rw [abs_of_nonneg (by exact sq_nonneg _ : 0 ≤ distance e y)]
    linarith only [(div_lt_iff₀ pos).mp h]
  have cap : Ev (∀ y, f y < 4 → y ∈ Cap) :=
    b.mono fun w y h => w y ((lt_min_iff.mp (close y h)).2.le)
  refine ⟨f, cd.of_le (by decide), cap, fun y h => ?_, fun y h => ?_⟩
  · unfold f; ugrow [distance_iff.mp h]
  · have k : Ev (y ∈ Cap) := filter_all _ => (¡cap) y ¡h
    exact ⟨k.mono fun a => g.bounds (subset_closure a),
      g.cap_jet cd (fun _ => by unfold f distance; rw [g.gate_per]) k,
      led _ (h.mono fun a => (lt_min_iff.mp (close y a)).1)⟩

end Rig

/-! ## Plume left by a moving dip

Through the last march time, the region between barriers is taken
inside our patch. And if an echo intersects that region then the
whole echo (in the slab) is inside the patch too.
-/

variable (p) in
def band : Hy (ℝ → Set (V 4)) :=
  (M).moving c (-1) 0 ((M).lo - 2) .ring

variable (p) in
def plume : Hy (ℝ → Set (V 4)) := fun m => WD \ band p m

def pitch (e : Cal.Env) (m t : ℝ) := m * Real.exp ((show0 e).ref.r.κ * t)

variable {m b : Hy ℝ}

namespace Rig

variable (g : Rig p)
include g

lemma κ : 0 < (R).r.κ := g.mold.ok.aligned.valid.κ_pos

lemma pitch_mono {m a b : ℝ} (pos : 0 < m) (h : a ≤ b) :
    pitch e m a ≤ pitch e m b :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left h g.κ.le)) pos.le

lemma short {a : Hy ℝ} (pos : Ev (0 < m)) (q : pitch e m b ≺ 1) (h : Ev (a ≤ b)) :
    pitch e m a ≺ 1 := by
  have k : Ev (0 ≤ pitch e m a) := pos.mono fun u => mul_nonneg u.le (Real.exp_pos _).le
  have v : Ev (pitch e m a ≤ pitch e m b) := filter_all _ => g.pitch_mono ¡pos ¡h
  ugrow [q,k,v]

lemma plume_near (q : pitch e m (y 0) ≺ 1) (h : Ev (y ∈ plume p m)) :
    redHalo e y ∧ D y ≲ pitch e m (y 0) := by
  let d : Hy ℝ := (c).ρ y
  let v : Hy ℝ := (c).v y
  have nn : Ev (0 ≤ d) := g.rates.mono fun k => by
    unfold d View.ρ; rw [k]; exact g.weights.rho_nonneg _
  have small : Ev (pitch e m (y 0) ≤ (M).d₀) := by ugrow [q,g.mold.pos]
  have bars : Ev (‖(c).coord y‖ ≤ (M).rad ∧ d ≤ 8 * pitch e m (y 0) ∧
      d * ((M).lo - 2 - d ^ (M).δ) ≤ v ∧ v < d * ((M).hi + 0 - d ^ (M).δ)) :=
    filter_all _ => by
      obtain ⟨a,n⟩ := ¡h
      rw [Mold.mem_D] at a
      rw [Red.band,Mold.moving,Mold.region,mem_ofPred_eq,and_iff_right a.1,Classical.not_imp,not_lt,
        Mold.scale,¡(g.rates)] at n
      obtain ⟨u,l⟩ := n
      change (M).bar _ _ _ ((M).clip (pitch e m (y 0))) d ≤ v at l
      rw [Mold.clip_eq_small g.mold.pos ¡small] at l
      refine ⟨u,?_, le_trans (Mold.le_bar ?_ _ _ ¡nn) l,a.2 u⟩
      · by_contra! t
        rw [Mold.bar_large _ _ _ _ t.le] at l
        exact not_lt.mpr l (a.2 u)
      · linarith only [g.mold.lo,g.mold.hi]
  have d0 : d ≺ 1 := by ugrow [nn,bars,q]
  have dec : d ^ (M).δ ≲ 1 := .of_le
    (nn.mono fun p => Real.rpow_nonneg p _)
    (filter_all _ => Real.rpow_le_one ¡nn ¡(show Ev (d ≤ 1) by ugrow [d0])
      g.mold.core_valid.δ.1.le)
  have v0 : v ≺ 1 := by ugrow [nn,bars,d0,dec]
  refine ⟨g.halo_coord.mpr ?_,by ugrow [g.depth y,nn,bars]⟩
  obtain ⟨w,-,n⟩ := (isCompact_closedBall 0 _).exists_near
    (bars.mono fun a => mem_closedBall_zero_iff.mpr a.1)
  have l : w 0 = 0 := tendsto_nhds_unique
    (n.map (continuous_apply 0).continuousAt).tendsto (near_zero_iff.mpr v0).tendsto
  have r0 : (tag).r.rho (sp w) = 0 := tendsto_nhds_unique
    ((n.map (g.weights.continuous_rho.comp continuous_id.sp).continuousAt).congr
      (g.rates.mono fun k => show _ = d by unfold d View.ρ; rw [k]; rfl)).tendsto
      (near_zero_iff.mpr d0).tendsto
  have a : sp w = 0 := by
    by_contra z; exact (g.weights.rho_pos z).ne' r0
  have : w = 0 := by rw [← tx_sp w,l,a,tx_zero_zero]
  simpa [near_nhds_iff,this] using n

end Rig

variable (p) in
def group : Hy (ℝ → ℝ → Set (V 4)) := fun b m =>
  {y | y ∈ rail p ∧ ∃ x, x 0 ≤ b ∧ x ∈ rail p ∧ x ∈ plume p m ∧ intercept p x = intercept p y}

namespace Rig

variable (g : Rig p)
include g

lemma group_loc (l : Ev (y ∈ rail p)) :
    Ev (∀ᶠ v in 𝓝 y, v ∈ group p b m ↔ y ∈ group p b m) :=
  filter_all _ => (¡(g.rail_loc l)).mono fun v h => by
    simp only [group,mem_ofPred_eq,and_iff_right h.1,and_iff_right ¡l,h.2]

lemma group_near (pos : Ev (0 < m)) (q : pitch e m b ≺ 1)
    (t : Ev (y 0 ≤ b)) (w : Ev (y ∈ group p b m)) : redHalo e y := by
  obtain ⟨x,k⟩ := ev_exists.mp (w.mono (·.2))
  obtain ⟨a,d⟩ := g.plume_near (g.short pos q (k.mono (·.1))) (k.mono (·.2.2.1))
  have s := (g.tick (k.mono (·.2.1))).2 a
  refine (g.tick (w.mono (·.1))).1.mpr ?_
  have v : Ev (pitch e m (x 0) * clock p y = pitch e m (y 0) * clock p x) :=
    k.mono fun h => by
      unfold pitch Red.clock stamp
      rw [h.2.2.2, Real.exp_add, Real.exp_add]
      rw [show (tag).r = (R).r from rfl]; ac_rfl
  have z : Ev (0 < pitch e m (x 0)) := pos.mono fun u => mul_pos u (Real.exp_pos _)
  ugrow [z,v,s,d,g.short pos q t]

variable {f : V 4 → ℝ}

lemma select (k : Patch p f) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b m : Hy ℝ, Ev (0 < m) → Ev (pitch e m b ≤ δ) →
      Ev (∀ y, y 0 ≤ b → (y ∈ plume p m ∨ y ∈ group p b m) → f y ≤ 1) := by
  let test : Hy (ℝ → ℝ → Prop) := fun b m => ∀ y, y 0 ≤ b →
    (y ∈ plume p m ∨ y ∈ group p b m) → f y ≤ 1
  have w (u : Hy ℝ) (q : u ≺ 1) : Ev (∀ b m, 0 < m → pitch e m b = u → test b m) :=
    ev_forall.mpr fun b => ev_forall.mpr fun m => ev_imp.mpr fun pos =>
      ev_imp.mpr fun h => ev_forall.mpr fun y => ev_imp.mpr fun t => ev_imp.mpr fun d =>
        k.red y (by
          have a : pitch e m b ≺ 1 := by ugrow [h,q]
          rcases ev_or.mp d with l | l
          · exact (g.plume_near (g.short pos a t) l).1
          · exact g.group_near pos a t l)
  obtain ⟨δ,pos,v⟩ := inflate (fun u => ∀ b m, 0 < m → pitch e m b = u → test b m) w
  exact ⟨δ,pos,fun b m a q => filter_all _ =>
    (¡v) _ (by rw [abs_of_pos (show 0 < pitch e m b by exact mul_pos ¡a (Real.exp_pos _))]
               exact ¡q) b m ¡a rfl⟩

end Rig

/-! ## The march -/

variable (p) in
structure BasePair (T Q : Hy (Coeff SymIx)) : Prop where
  per : Ev (Periodic Q)
  mild (x : Hy (V 4)) : Substrate Q x ∧ ‖(Q x).c‖ ≲ 1
  same : Ev (EqOn T (westCoeff p) Cap)
  cap : Ev (EqOn T Q (Cap \ WD))
  step : Ev (∀ x ∈ closure Cap, PDE.PastStep (fun y => (Q y).a⁻¹) (closure Cap) x)

namespace Rig

variable (g : Rig p)
include g
variable {f : V 4 → ℝ} {T Q : Hy (Coeff SymIx)}

omit [Aperture.Data] [Next.West] [Fill.Rim] g in
lemma active_rail : Ev (∀ y, (light p).r y ≤ 1 → y ∈ rail p) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun h => on_mask (h.mono fun v =>
    lt_of_le_of_lt v (by norm_num))

lemma on_echo : Ev (∀ y, (light p).r y ≤ 1 →
    ∀ᶠ v in 𝓝 y, v ∈ group p b m ↔ y ∈ group p b m) :=
  ev_forall.mpr fun y => ev_imp.mpr fun h =>
    g.group_loc (ev_imp.mp (active_rail.all y) h)

/-- Isolate all echoes meeting the plume. -/
lemma march [Theory] [Reduced.ReducedAPI] (v : BasePair p T Q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b m : Hy ℝ,
      Ev (a < b) → b - a ≲ Real.log pulse.K →
      Ev (0 < m) → Ev (pitch e m b ≤ δ) →
      ∃ N : Hy (Coeff SymIx), Low pulse N a b ∧
        Ev (∀ x, x 0 ∈ Icc a b → x ∈ Cap → x ∉ Red.band p m → N x = T x) ∧
        Ev (∀ x, x 0 ∈ Icc a b → x ∈ closure Cap →
          PDE.PastStep (fun y => (N y).a⁻¹) (closure Cap) x) := by
  obtain ⟨f,k⟩ := g.patch
  obtain ⟨δ,u,s⟩ := g.select k
  refine ⟨δ,u,fun a b m lt len pos q => ?_⟩
  have w := s b m pos q
  have h : Isolate pulse (westCoeff p) Q (light p) a b f (group p b m) :=
    ⟨lt,len,v.per,v.mild,.of_forall k.cd,k.patch,filter_all _ => fun y t _ l =>
      ⟨(¡(g.on_echo (b := b) (m := m))) y l, fun hy => (¡w) y t.2 (.inr hy)⟩⟩
  obtain ⟨N,n,fits⟩ := Theory.long h
  refine ⟨N,n,?_,?_⟩
  · exact filter_all _ => fun x t c0 l => by
      have same := (¡(v.same)) c0
      rw [same]
      have bnd := g.bounds (subset_closure c0)
      apply ((¡fits) x t (bnd.trans (by norm_num))).1
      by_cases d : x ∈ WD
      · have z : x ∈ plume p m := ⟨d,l⟩
        refine .inl ⟨(¡w) x t.2 (.inl z), ?_⟩
        rcases le_or_gt ((light p).r x) 1 with k0 | k0
        · have rail := (¡(active_rail (p := p))) x k0
          exact .inl ⟨rail,x,t.2,rail,z,rfl⟩
        · exact .inr k0
      · exact .inr (same.symm.trans ((¡(v.cap)) ⟨c0,d⟩))
  · exact filter_all _ => fun x t c0 => by
      rcases lt_or_ge (f x) 4 with d | d
      · exact .of_mem_nhds (mem_of_superset (g.opens.mem_nhds ((¡(k.cap)) x d)) subset_closure)
      · have eq := ((¡fits) x t ((g.bounds c0).trans (by norm_num))).2 d
        exact ((¡(v.step)) x c0).congr (by rw [← eq])

end Rig

/-! ## Application to the campaign data -/

variable [Requested] [Cal.SiteCore] [Cal.SiteData] [Stage]
  [Optics.Threats] [Fill.Data] [Fill.Aux] [Cusp.Engine]
  [RenderBaseAPI] [StoryAPI] [Layout.Basic] [Layout.Haloes] [Layout.Wedges]
  [Layout.World] [Mount.API] [Wrap.API] [Plan.API] [Fill.API] [SilverAPI] [RedCert]

lemma rig (he : Requested.valid e) (hp : Ev (‖p‖ < 5.4)) : Rig p where
  high := by
    have v : e.θ.Valid := (RenderBaseAPI.rendered he).bare.story.legit.farm.turf
    upar at v.tower
  west := RedCert.check he hp
  mold := (Fill.grown he).built
  refine := (Fill.grown he).refines
  hi := (Plan.API.good he).hi
  eps := Layout.Basic.eps he
  porch := Mount.API.porch he
  tail := Layout.Wedges.tail he
  halo := Layout.Haloes.halo he
  wears := (Layout.World.valid he).safe.jacket.toWears
  silver := SilverAPI.silver he
  small := hp.mono fun k => k.trans (by norm_num)
  album := Wrap.API.metadata he

theorem red [Reduced.ReducedAPI] : RedAPI where
  glow he _ hp := ⟨_, fun _ => (rig he hp).glow⟩

theorem long [Reduced.ReducedAPI] [Theory] [Piano] [Optics.Booth]
    [Dual.Booking] [Dual.Roster] [Dual.CompareAPI] : Dual.LongAPI where
  march {e} {_} n := by
    obtain ⟨p,z,pin,h,rfl⟩ := Dual.book_iff.mp n
    have g := rig h.valid h.wider
    have a := h.compare
    have v := Fill.warm h.valid p h.six
    obtain ⟨_,_,l⟩ := v.quiet
    have w : BasePair p ((Dual.trial p).scene.lc (Dual.trial p).u).uncurry
        (Fill.hearth e p).lc.uncurry := by
      refine ⟨?_, ?_, ?_, ?_, v.cap_step⟩
      · exact l.mono fun b t => by
          simpa only [Ground.uncurry,sp_tx] using! b.tper t
      · intro x
        have k := (v.calm x).jet
        exact ⟨⟨k.cd.mono (fun cd => cd.of_le (by decide)),
          ⟨l.mono (fun b => b.good x),(v.calm x).limit⟩,
          grad_of_jet (k.fst.of_le (filter_all _ => by decide)),
          Budget.bound_base.mp k.snd.fst.val⟩,
          Budget.bound_base.mp k.snd.snd.val⟩
      · exact a.west.mono fun m _ hx => m.lc (g.encloses (subset_closure hx))
      · exact filter_all _ => fun _ hx =>
          ((¡(a.fill)).lc (subset_closure hx.1)).trans ((¡(v.agrees)) hx).symm
    exact g.march w

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  Stabilization.Branching.Stab.Laser.Phase.Red.red
  Stabilization.Branching.Stab.Laser.Phase.Red.long

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Red
