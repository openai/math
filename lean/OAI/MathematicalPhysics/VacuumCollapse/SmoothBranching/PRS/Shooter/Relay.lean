module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooter.Phase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting.Band
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Phase and physical trajectories

Dictionary on a post-turn interval or bridge. An invariant head and
two-branch radiation formulas. These use the endpoint integrals in
`Phase`; in particular we use a tail invariant with an exact power.

All physical states use the same energy-packet space `Packet` as in
the primary radial solver. We use only packets in a small occupied
energy range, so they also have disk test moments; the phase projection
is built out of those.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooter

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ContDiff FastInstances FastInstances.Normed Sphere.Shooting.Normed Spec.Tempo

open scoped DecArith RealArith

open Sphere Sphere.Shooting

open scoped ComplexConjugate

/-! ## Disk-measure tools -/

def shell : Set ℝ := Ioo 1.7 1.8

def strip : Set ℝ := Ioo 1.5 2

theorem shell_strip : shell ⊆ strip := Ioo_subset_Ioo (by darith) (by darith)

/-- Clip the energy argument smoothly to evaluate disk tests on all
of `band`. -/
def gate (e : ℝ) := Real.smoothTransition (4 - (20*e-35)^2)

def clip (e : ℝ) := 7/4 + gate e * (e-7/4)

theorem clip_shell {e} (h : e ∈ shell) : clip e = e := by
  have a : 17 / 10 < e := by darith [h.1]
  have b : e < 18/10 := by darith [h.2]
  rw [clip,gate,Real.smoothTransition.one_of_one_le (by rarith [a*b])]
  rarith

theorem clip_cd : ContDiff ℝ ∞ clip :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp (contDiff_const.sub
    (((contDiff_const.mul contDiff_id).sub contDiff_const).pow 2))).mul
      (contDiff_id.sub contDiff_const))

theorem clip_strip (e : ℝ) : clip e ∈ strip := by
  have g : 0 ≤ gate e := Real.smoothTransition.nonneg _
  have l : gate e ≤ 1 := Real.smoothTransition.le_one _
  rcases le_or_gt (4 - (20*e-35)^2) 0 with h|h
  · rw [clip,gate,Real.smoothTransition.zero_of_nonpos h]
    exact ⟨by darith, by darith⟩
  have a : 8/5 < e := by rarith [h,sq_nonneg (20*e-33)]
  have b : e < 19/10 := by rarith [h,sq_nonneg (20*e-37)]
  have c : 8/5 ≤ clip e := by unfold clip; rarith [g*a,l]
  have d : clip e ≤ 19/10 := by unfold clip; rarith [g*b,l]
  exact ⟨by darith [c],by darith [d]⟩

def dirac (e : ℝ) := atom (clip e)

theorem cd_atom {e} (he : e ∈ Plate.D) : ContDiffAt ℝ ∞ atom e :=
  ((Holo.smooth Plate.op (fun _ h => (diff_atom h).differentiableWithinAt)).contDiffAt
    (Plate.op.mem_nhds he)).restrict_scalars ℝ

theorem dirac_cd : ContDiff ℝ ∞ dirac := contDiff_iff_contDiffAt.mpr fun _ =>
  (cd_atom (plate_real (clip_strip _))).comp (f := fun t => (clip t : ℂ)) _
    (Complex.ofRealCLM.contDiff.comp clip_cd).contDiffAt

theorem dirac_norm (e : ℝ) : ‖dirac e‖ ≤ 1 :=
  (dirac e).opNorm_le_bound zero_le_one fun f => by rw [one_mul]; exact norm_atom_le _ f

theorem dirac_mirror (e : ℝ) (f : Disk) : dirac e (mirror f) = conj (dirac e f) := by
  rw [dirac,atom_mirror (Plate.sub (plate_real (clip_strip _))),Complex.conj_ofReal]

theorem dirac_shell {e} (he : e ∈ shell) : dirac e = atom e := by rw [dirac,clip_shell he]

abbrev Pack := C(band.S,ℂ)

def complexify : Packet →L[ℝ] Pack :=
  ContinuousLinearMap.compLeftContinuous ℝ _ Complex.ofRealCLM

open MeasureTheory

def smear (a : Pack) (e : ℝ) : Mass := a (band.proj e) • dirac (band.proj e)

theorem smear_int (a : Pack) : IntervalIntegrable (smear a) volume band.lo band.hi :=
  ((a.continuous.comp band.cp).smul
    (dirac_cd.continuous.comp (continuous_subtype_val.comp band.cp))).intervalIntegrable ..

def blend : Pack →L[ℂ] Mass :=
  LinearMap.mkContinuous
    (⟨⟨fun a => ∫ e in band.lo..band.hi, smear a e, fun a b => by
        rw [← intervalIntegral.integral_add (smear_int a) (smear_int b)]
        exact intervalIntegral.integral_congr fun _ _ => add_smul ..⟩, fun c a => by
      change _ = c • ∫ e in band.lo..band.hi, smear a e
      rw [← intervalIntegral.integral_smul]
      exact intervalIntegral.integral_congr fun _ _ => mul_smul ..⟩ : Pack →ₗ[ℂ] Mass)
    |band.hi-band.lo| fun a => by
      rw [mul_comm]
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun _ _ =>
        (norm_smul_le ..).trans (by
          rw [← mul_one ‖a‖]
          exact mul_le_mul (a.norm_coe_le_norm _) (dirac_norm _) (norm_nonneg _) (norm_nonneg _))

def pour : Packet →L[ℝ] Mass := (blend.restrictScalars ℝ).comp complexify

theorem pour_vec {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : Mass →L[ℝ] F) (a : Packet) :
    T (pour a) = ∫ e in band.lo..band.hi, T ((a (band.proj e) : ℂ) • dirac (band.proj e)) :=
  (T.intervalIntegral_comp_comm (smear_int (complexify a))).symm

theorem pour_eq (a : Packet) :
    pour a = ∫ e in band.lo..band.hi, (a (band.proj e) : ℂ) • dirac (band.proj e) := rfl

theorem pour_star (a : Packet) : starMass (pour a) = pour a := by
  rw [pour_vec,pour_eq]
  refine intervalIntegral.integral_congr fun e _ => ContinuousLinearMap.ext fun f => ?_
  rw [starMass_apply,smul_apply,smul_eq_mul,dirac_mirror,map_mul,
    Complex.conj_ofReal,starRingEnd_self_apply]
  rfl

theorem pour_weight (a b : Packet) (f : Disk)
    (h : ∀ e : band.S, (a e : ℂ) = b e * dirac e f) :
    pour a = weight f (pour b) := by
  rw [pour_eq]
  refine Eq.trans ?_ (pour_vec ((weight f).restrictScalars ℝ) b).symm
  refine intervalIntegral.integral_congr fun _ _ => ?_
  rw [h, mul_smul,ContinuousLinearMap.coe_restrictScalars',map_smul, dirac, weight_atom]

theorem pour_test (a b : Packet) (f : Disk)
    (h : ∀ e : band.S, a e * dirac e f = (b e : ℂ)) :
    pour a f = band.int b := by
  refine (pour_vec ((ContinuousLinearMap.apply ℂ ℂ f).restrictScalars ℝ) a).trans
    (Eq.trans ?_ (Complex.ofRealCLM.intervalIntegral_comp_comm (band.integrable b)))
  exact intervalIntegral.integral_congr fun _ _ => h _

theorem pour_one (a : Packet) : pour a 1 = band.int a :=
  pour_test _ _ _ fun _ => mul_one _

theorem concentrated (a : Packet) (ha : ∀ e, 0 ≤ a e) (n : Mass) (ε : ℝ)
    (h : ∀ e : band.S, a e ≠ 0 → ‖dirac e - n‖ ≤ ε) :
    ‖pour a - (band.int a : ℂ) • n‖ ≤ band.int a * ε := by
  let T : ℝ →L[ℝ] Mass := ContinuousLinearMap.toSpanSingleton ℝ n
  have i := band.integrable a
  have j : IntervalIntegrable (fun e => T (band.lift a e)) volume band.lo band.hi :=
    (T.continuous.comp (band.continuous_lift a)).intervalIntegrable ..
  rw [Complex.coe_smul]
  change ‖(∫ e in band.lo..band.hi, smear (complexify a) e) -
    T (∫ e in band.lo..band.hi, band.lift a e)‖ ≤ (∫ e in band.lo..band.hi, band.lift a e) * ε
  rw [← T.intervalIntegral_comp_comm i, ← intervalIntegral.integral_sub (smear_int _) j,
    ← intervalIntegral.integral_mul_const]
  apply intervalIntegral.norm_integral_le_of_norm_le band.lt.le _ (i.mul_const ε)
  refine Eventually.of_forall fun e _ => ?_
  generalize hx : band.proj e = x
  change ‖(a (band.proj e) : ℂ) • dirac (band.proj e) - a (band.proj e) • n‖ ≤ a (band.proj e) * ε
  rw [hx,Complex.coe_smul,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (ha _)]
  by_cases he : a x = 0
  · rw [he,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (h x he) (ha x)

/-- Mass obtained from an already radius-renormalized packet. -/
def mol (a : Packet) := pour (dens 0 a)

theorem mol_zero : mol 0 = 0 := by simp [mol]

theorem mol_smul (c : ℝ) (a : Packet) : mol (c • a) = (c:ℂ)^2 • mol a := by
  rw [mol,dens_smul,map_smul,mol,← Complex.ofReal_pow,Complex.coe_smul]

theorem mol_cd : ContDiff ℝ ∞ mol :=
  contDiff_iff_contDiffAt.mpr fun _ => pour.contDiff.contDiffAt.comp _
    (f := dens 0) (dens_cd contDiffAt_const contDiffAt_id)

/-! ## Packet action -/

def gain (r : ℝ) (f : Disk) (e : ℝ) := Real.exp (r + (dirac e f).re / 2)

def multGate (r : ℝ) (f : Disk) := band.pull (gain r f)

-- Multiply by a positive packet.

def act (r : ℝ) (f : Disk) (a : Packet) := a * multGate r f

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem cd_test {e : X → ℝ} {f : X → Disk} {x : X} {n : WithTop ℕ∞} (hn : n ≤ ∞)
    (ce : ContDiffAt ℝ n e x) (cf : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (fun y => dirac (e y) (f y)) x := by
  have c : ContDiffAt ℝ n (dirac ∘ e) x := (dirac_cd.of_le hn).comp_contDiffAt x ce
  have v := (ContinuousLinearMap.restrictScalarsL ℂ Disk ℂ ℝ ℝ).contDiff.comp_contDiffAt x c
  exact v.clm_apply cf

theorem gain_cd {e : X → ℝ} {r : X → ℝ} {f : X → Disk} {x : X} {n : WithTop ℕ∞} (hn : n ≤ ∞)
    (cr : ContDiffAt ℝ n r x) (cf : ContDiffAt ℝ n f x) (ce : ContDiffAt ℝ n e x) :
    ContDiffAt ℝ n (fun y => gain (r y) (f y) (e y)) x :=
  (cr.add ((Complex.reCLM.contDiff.comp_contDiffAt x (cd_test hn ce cf)).div_const 2)).exp

end

theorem multGate_eval (r : ℝ) (f : Disk) (e : band.S) : multGate r f e = gain r f e :=
  band.pull_eval (fun _ _ => (gain_cd le_rfl contDiffAt_const contDiffAt_const
    contDiffAt_id).continuousAt.continuousWithinAt) _

theorem multGate_pos (r : ℝ) (f : Disk) (e : band.S) : 0 < multGate r f e := by
  rw [multGate_eval]; exact Real.exp_pos _

theorem nat_le_inf (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

theorem multGate_cd : ContDiff ℝ ∞ (Function.uncurry multGate) :=
  contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_infty.mpr fun _ =>
    band.pull_cd (g := fun y : (ℝ × Disk) × ℝ => gain y.1.1 y.1.2 y.2)
      fun _ => gain_cd (nat_le_inf _) contDiffAt_fst.fst contDiffAt_fst.snd contDiffAt_snd

theorem act_eval (r : ℝ) (f : Disk) (a : Packet) (e : band.S) :
    act r f a e = a e * gain r f e := by
  rw [act,ContinuousMap.mul_apply,multGate_eval]

section

variable (r : ℝ) (f : Disk) (a : Packet)

theorem act_zero : act r f 0 = 0 := zero_mul _

theorem act_smul (c : ℝ) : act r f (c • a) = c • act r f a := smul_mul_assoc ..

theorem act_occ : occ (act r f a) = occ a := occ_mul _ fun _ => (multGate_pos ..).ne'

theorem act_nice (h : Nice a) : Nice (act r f a) := h.mul fun _ => (multGate_pos ..).le

theorem act_act (s : ℝ) (g : Disk) :
    act r f (act s g a) = act (s+r) (g+f) a := by
  refine ContinuousMap.ext fun _ => ?_
  rw [act_eval,act_eval,act_eval,gain,gain,gain,map_add,Complex.add_re,mul_assoc,← Real.exp_add]
  congr 2; rarith

theorem act_scalar : act r 0 a = Real.exp r • a := ContinuousMap.ext fun _ => by
  rw [act_eval,gain,map_zero,Complex.zero_re,zero_div,add_zero,mul_comm]
  rfl

theorem act_cancel : act (-r) (-f) (act r f a) = a := by
  rw [act_act,add_neg_cancel,add_neg_cancel,act_scalar,Real.exp_zero,one_smul]

theorem act_cancel' : act r f (act (-r) (-f) a) = a := by
  rw [act_act,neg_add_cancel,neg_add_cancel,act_scalar,Real.exp_zero,one_smul]

theorem ofReal_full {z : ℂ} (h : conj z = z) : (z.re : ℂ) = z := Complex.conj_eq_iff_re.mp h

theorem dirac_real (h : mirror f = f) (e : ℝ) : ((dirac e f).re : ℂ) = dirac e f :=
  ofReal_full (by rw [← dirac_mirror,h])

theorem act_mol (h : mirror f = f) :
    mol (act r f a) = weight f.exp (pour (dens r a)) := by
  refine pour_weight _ _ _ fun e => ?_
  have d : dirac e f.exp = Complex.exp (dirac e f) := atom_exp ..
  rw [d,← dirac_real f h,← Complex.ofReal_exp,← Complex.ofReal_mul]
  congr 1
  rw [dens_eval,dens_eval,act_eval,gain,Real.exp_zero,Real.exp_add]
  have h₂ (x : ℝ) : Real.exp (x/2) ^ 2 = Real.exp x := by
    rw [sq,← Real.exp_add,add_halves]
  rw [mul_pow,mul_pow,h₂]
  rarith

end

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {r : X → ℝ} {f : X → Disk} {a : X → Packet} {x : X}

theorem act_cd {n : WithTop ℕ∞} (hn : n ≤ ∞) (cr : ContDiffAt ℝ n r x)
    (cf : ContDiffAt ℝ n f x) (ca : ContDiffAt ℝ n a x) :
    ContDiffAt ℝ n (fun y => act (r y) (f y) (a y)) x :=
  ca.mul ((multGate_cd.of_le hn).comp_contDiffAt x (cr.prodMk cf))

theorem act_fiber {n : ℕ} (cr : ContDiffAt ℝ n r x)
    (cf : ContDiffAt ℝ n f x) (ca : Fiber n a x) :
    Fiber n (fun y => act (r y) (f y) (a y)) x :=
  ca.mul (Fiber.of_eval (g := fun z => gain (r z.1) (f z.1) z.2)
    (.of_forall fun _ _ => multGate_eval ..)
    (fun _ _ => gain_cd (nat_le_inf _) (cr.comp _ contDiffAt_fst)
      (cf.comp _ contDiffAt_fst) contDiffAt_snd))

end

theorem dre {f : ℝ → ℂ} {z : ℂ} {t : ℝ} (h : HasDerivAt f z t) :
    HasDerivAt (fun y => (f y).re) z.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ h

theorem gain_deriv {r : ℝ → ℝ} {f : ℝ → Disk} {r' : ℝ} {f' : Disk} {t : ℝ}
    (dr : HasDerivAt r r' t) (df : HasDerivAt f f' t) (e : ℝ) :
    HasDerivAt (fun y => gain (r y) (f y) e) (gain (r t) (f t) e * (r'+(dirac e f').re/2)) t :=
  (dr.add ((dre (dclm (dirac e) df)).div_const 2)).exp

/-! ## Static projection -/

def project (s : State) : Phase := ((s.o.q, pour s.τ),- (s.o.x : ℂ),pour s.ρ)

theorem project_cd : ContDiff ℝ ∞ project := by
  refine contDiff_iff_contDiffAt.mpr fun _ => ?_
  exact ((Complex.ofRealCLM.contDiff.comp_contDiffAt _ (State.cdQ contDiffAt_id)).prodMk
    (pour.contDiff.comp_contDiffAt _ State.τ_cd)).prodMk
      ((Complex.ofRealCLM.contDiff.comp_contDiffAt _ State.x_cd).neg.prodMk
        (pour.contDiff.comp_contDiffAt _ State.ρ_cd))

section

variable (s : State)

theorem projected_q : (project s).q = s.o.q := rfl
theorem projected_b : (project s).b = -(s.o.x : ℂ) := rfl
theorem projected_n : (project s).n = pour s.ρ := rfl
theorem projected_m : (project s).m = pour s.τ := rfl

theorem projected_N : (project s).N = (↑(s.A - s.B) : ℂ) := by
  rw [Phase.N,projected_n,projected_m,pour_one,pour_one,Complex.ofReal_sub]
  rfl

theorem projected_bar : Phase.bar (project s) = project s := Phase.ext
  (by rw [Phase.q_bar,projected_q,Complex.conj_ofReal])
  (by rw [Phase.b_bar,projected_b,map_neg,Complex.conj_ofReal])
  (by rw [Phase.n_bar,projected_n,pour_star])
  (by rw [Phase.m_bar,projected_m,pour_star])

end

structure Tight (s : State) : Prop where
  ok : s.Ok
  good : Kernel.Good s.o.q
  shell_a : occ s.a ⊆ shell
  shell_b : occ s.b ⊆ shell

open Sphere.Radial

theorem strip_sq {e q : ℝ} (he : e ∈ strip) (hq : Kernel.Good q) : 0 < e^2 + 2*q := by
  have hp : 3/2 < e := by darith [he.1]
  rarith [show -(4/10) < q from hq,hp,hp*hp]

theorem strip_root {e q : ℝ} (he : e ∈ strip) (hq : Kernel.Good q) :
    Kernel.root q e = disc q e :=
  Kernel.root_eq hq (Plate.sub (plate_real he))
    (by rw [← Complex.ofReal_pow,disc_sq (strip_sq he hq).le]; push_cast; rfl)
    (disc_pos (strip_sq he hq)).le

theorem strip_pos {e : ℝ} (he : e ∈ strip) : 0 < e := lt_trans (by darith) he.1

theorem strip_center : √3 ∈ strip := by
  constructor
  · exact (Real.lt_sqrt (by darith)).mpr (by darith)
  · exact (Real.sqrt_lt (by rarith) (by rarith)).mpr (by rarith)

def delay (q : ℝ) := stretch q (√3)

theorem delay_pos {q : ℝ} (hq : Kernel.Good q) : 0 < delay q :=
  div_pos (disc_pos (strip_sq strip_center hq)) (strip_pos strip_center)

theorem delay_eq {q : ℝ} (hq : Kernel.Good q) :
    atom center (Kernel.d q) = delay q := by
  rw [Kernel.eval_d hq center_mem,center,strip_root strip_center hq,
    delay,stretch,Complex.ofReal_div]

def tick (q : ℝ) := -delay q * q

namespace Tight

variable {s : State} (h : Tight s)
include h

theorem δ : (project s).δ = delay s.o.q := delay_eq h.good

theorem dy : (project s).dy = tick s.o.q := by
  rw [Phase.dy,h.δ,projected_q,tick,Complex.ofReal_mul,Complex.ofReal_neg]

theorem dr : (project s).dr = (↑(tick s.o.q * (-s.o.l)) : ℂ) := by
  rw [Phase.dr,h.δ,projected_b,s.o.x_eq,tick]
  push_cast
  ring

theorem a_out (e : band.S) (he : (e:ℝ) ∉ shell) : s.a e = 0 :=
  by_contra fun n => he (h.shell_a ((occ_eval ..).mpr n))

theorem b_out (e : band.S) (he : (e:ℝ) ∉ shell) : s.b e = 0 :=
  by_contra fun n => he (h.shell_b ((occ_eval ..).mpr n))

theorem total {f : ℝ → ℝ → ℝ} (hf : Coeff f) (w : Disk)
    (hw : ∀ e ∈ shell, atom e w = f s.o.q e) :
    (project s).H w = s.total f := by
  rw [Phase.H,projected_n,projected_m,← map_add]
  refine pour_test _ _ _ fun e => ?_
  rw [ContinuousMap.mul_apply,State.weight_eval h.ok.zone hf]
  by_cases he : (e:ℝ) ∈ shell
  · rw [dirac_shell he,hw _ he,Complex.ofReal_mul,mul_comm]
  rw [ContinuousMap.add_apply,s.ρ_eval,s.τ_eval,h.a_out e he,h.b_out e he]
  simp

theorem Hd : (project s).Hd = s.total stretch :=
  h.total stretch_coeff _ fun _ he => by
    have hz := shell_strip he
    rw [projected_q,Kernel.eval_d h.good (Plate.sub (plate_real hz)),
      strip_root hz h.good,stretch, Complex.ofReal_div]

theorem C : (project s).H (Kernel.cc (project s).q) = s.o.C := by
  rw [h.ok.C]
  exact h.total cc_coeff _ fun _ he => by
    have hz := shell_strip he
    rw [projected_q,Kernel.eval_cc h.good (Plate.sub (plate_real hz)),
      strip_root hz h.good,cc,Complex.ofReal_inv,Complex.ofReal_mul]

theorem D0 : (project s).H (Kernel.dd (project s).q) = s.D0 :=
  h.total dd_coeff _ fun _ he => by
    have hz := shell_strip he
    rw [projected_q,Kernel.eval_dd h.good (Plate.sub (plate_real hz)),
      strip_root hz h.good,dd,cc,plus]
    push_cast; rfl

theorem Hi : (project s).Hi = (↑(s.total stretch - 2*s.o.q*s.o.C) : ℂ) := by
  have ew := Kernel.d_sub_di (show Kernel.Good (project s).q from h.good)
  rw [Phase.Hi, ← sub_sub_self (Kernel.d (project s).q) (Kernel.di (project s).q), ew,
    map_sub,map_smul,h.C,← Phase.Hd, h.Hd,projected_q]
  push_cast; rfl

omit h in
theorem k_iff : (project s).k = s.o.k ↔ s.o.k = s.o.x + s.A - s.B := by
  rw [Phase.k,projected_N,projected_b,sub_neg_eq_add,
    ← Complex.ofReal_add,Complex.ofReal_inj]
  constructor <;> intro g <;> rarith [g]

theorem E_iff : (project s).E = 0 ↔
    s.o.q = (1-s.o.x^2)/2 + s.total stretch + s.o.x * (s.A - s.B) := by
  rw [Phase.E,h.Hd,projected_b,projected_N,projected_q,sub_eq_zero]
  rw [neg_sq,neg_mul,sub_neg_eq_add]
  norm_cast
  constructor <;> intro g <;> rarith [g]

theorem k (l : s.o.Lock) : (project s).k = s.o.k :=
  k_iff.mpr (h.ok.stride l)

theorem E (l : s.o.Lock) : (project s).E = 0 :=
  h.E_iff.mpr (h.ok.balance l)

theorem lock (hn : s.o.q ≠ 0) (hk : (project s).k = s.o.k) (he : (project s).E = 0) :
    s.o.Lock :=
  h.ok.lock hn (k_iff.mp hk) (h.E_iff.mp he)

theorem dq (l : s.o.Lock) :
    (project s).α * (project s).q = (↑(tick s.o.q * (-s.o.k)) : ℂ) := by
  rw [Phase.α,h.δ,h.k l,projected_q,tick]; norm_cast; rarith

theorem db (l : s.o.Lock) :
    (project s).db = (↑(tick s.o.q * (1-2*s.o.G-s.o.C)) : ℂ) := by
  rw [Phase.db,h.Hi,h.Hd,projected_b,projected_N,h.δ,tick]
  norm_cast
  rarith [h.ok.balance l * delay s.o.q,s.o.G_eq * delay s.o.q]

theorem dk (l : s.o.Lock) :
    (project s).δ * ((project s).Hi - (project s).b * (project s).N) - (project s).db =
    (↑(tick s.o.q * s.o.dk) : ℂ) := by
  rw [h.db l,h.Hi,projected_b,projected_N,h.δ,tick]
  norm_cast
  rw [Point.dk]
  rarith [h.ok.balance l * delay s.o.q,s.o.G_eq * delay s.o.q]

theorem dirac_di (e : band.S) (he : (e:ℝ) ∈ shell) :
    dirac e (Kernel.di (project s).q) = (↑(1-2*s.o.q*μ s.o.q e) : ℂ) := by
  have hz := shell_strip he
  rw [projected_q,dirac_shell he,Kernel.eval_di h.good (Plate.sub (plate_real hz)),
    strip_root hz h.good,μ_eval h.ok.zone,← stretch_mult h.ok.zone e.prop,
    stretch,inv_div,Complex.ofReal_div]

theorem σ (e : band.S) (he : (e:ℝ) ∈ shell) :
    dirac e (project s).σ = (↑(tick s.o.q * (2*(-s.o.l + μ s.o.q e))) : ℂ) := by
  rw [Phase.σ,map_smul,map_sub,h.dirac_di e he,map_smul,
    show dirac e 1 = 1 from rfl,smul_eq_mul,smul_eq_mul,mul_one,h.δ,projected_b,tick]
  norm_cast
  rarith [s.o.x_eq*delay s.o.q]

theorem τ (hn : s.o.q ≠ 0) (e : band.S) (he : (e:ℝ) ∈ shell) :
    dirac e (project s).τ = (↑(tick s.o.q * (2*(-s.o.l + (s.o.q⁻¹ - μ s.o.q e)))) : ℂ) := by
  rw [Phase.τ,map_smul,map_add,h.dirac_di e he,map_smul,
    show dirac e 1 = 1 from rfl,smul_eq_mul,smul_eq_mul,mul_one,h.δ,projected_b,tick]
  norm_cast
  rarith [s.o.x_eq*delay s.o.q,mul_inv_cancel₀ hn*delay s.o.q]

end Tight

/-! ## Trajectories -/

structure Clean (s : State) : Prop extends Tight s where
  lock : s.o.Lock
  stable : (project s).Stable

private structure PacketRate (r' : ℝ) (f : Disk) (a b : Packet)
    (u : band.S → ℝ) : Prop where
  supp : ∀ e : band.S, (e:ℝ) ∉ shell → a e = 0
  kernel : ∀ e : band.S, (e:ℝ) ∈ shell → dirac e f = (↑(2*(r'+u e)) : ℂ)
  rate : ∀ e : band.S, b e = a e * u e

namespace PacketRate

variable {r : ℝ → ℝ} {r' t : ℝ} {f : Disk} {a : ℝ → Packet} {b : Packet} {u : band.S → ℝ}

private theorem pour_deriv (h : PacketRate r' f (a t) b u)
    (dr : HasDerivAt r r' t) (da : HasDerivAt a b t) :
    HasDerivAt (fun y => pour (dens (r y) (a y))) (weight f (pour (dens (r t) (a t)))) t := by
  have d : DifferentiableAt ℝ (fun y => dens (r y) (a y)) t :=
    (dr.differentiableAt.exp.pow _).smul ((da.differentiableAt.pow _).const_mul _)
  refine (pour.hasFDerivAt.comp_hasDerivAt _ d.hasDerivAt).congr_deriv (pour_weight _ _ _ fun e => ?_)
  have g := band.eval_deriv d.hasDerivAt e
  simp only [dens_eval] at g
  have p := g.unique
    (((dr.exp.pow 2).const_mul _).mul ((band.eval_deriv da e).pow 2))
  dsimp at p
  rw [p,h.rate,dens_eval]
  by_cases he : (e:ℝ) ∈ shell
  · rw [h.kernel e he,← Complex.ofReal_mul]
    congr 1; rarith
  · simp [h.supp e he]

private theorem act_iff (h : PacketRate r' f (a t) b u)
    (dr : HasDerivAt r r' t) {g : ℝ → Disk} (dg : HasDerivAt g (-f) t)
    (da : DifferentiableAt ℝ a t) :
    HasDerivAt a b t ↔ HasDerivAt (fun y => act (r y) (g y) (a y)) 0 t := by
  let c y := act (r y) (g y) (a y)
  have dc : DifferentiableAt ℝ c t :=
    da.mul ((multGate_cd.differentiable (by simp)).differentiableAt.comp t
      (dr.differentiableAt.prodMk dg.differentiableAt))
  have eq (e : band.S) : deriv a t e = b e ↔ deriv c t e = 0 := by
    have v := band.eval_deriv dc.hasDerivAt e
    simp only [c,act_eval] at v
    have p := v.unique ((band.eval_deriv da.hasDerivAt e).mul (gain_deriv dr dg e))
    have n : gain (r t) (g t) e ≠ 0 := Real.exp_ne_zero _
    rw [← sub_eq_zero, ← mul_eq_zero_iff_left n, p,h.rate,map_neg]
    apply (congrArg (· = (0:ℝ)) ?_).to_iff
    by_cases he : (e:ℝ) ∈ shell
    · rw [h.kernel e he,Complex.neg_re,Complex.ofReal_re]; rarith
    · rw [h.supp e he]; rarith
  constructor
  · intro e
    exact dc.hasDerivAt.congr_deriv (ContinuousMap.ext fun x => (eq x).mp (by rw [e.deriv]))
  · intro e
    change HasDerivAt c 0 t at e
    exact da.hasDerivAt.congr_deriv (ContinuousMap.ext fun x => (eq x).mpr (by rw [e.deriv]; rfl))

end PacketRate

def speed (s : State) := (tick s.o.q)⁻¹

theorem mapR {U V : Type*} [NormedAddCommGroup U] [NormedAddCommGroup V]
    [NormedSpace ℝ U] [NormedSpace ℝ V] [NormedSpace ℂ U] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ U] [IsScalarTower ℝ ℂ V] (f : U →L[ℂ] V) (x : ℝ) (u : U) :
    f (x • u) = x • f u :=
  (f.restrictScalars ℝ).map_smul _ _

namespace Clean

variable {s : State} (h : Clean s) (hq : s.o.q ≠ 0)
include h hq

theorem tick_ne : tick s.o.q ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr (delay_pos h.good).ne') hq

theorem speed_cancel (b : ℝ) :
    speed s • (↑(tick s.o.q * b) : ℂ) = b := by
  rw [Complex.real_smul,← Complex.ofReal_mul,speed,inv_mul_cancel_left₀ (h.tick_ne hq)]

private theorem rate_a :
    PacketRate (-s.o.l) (speed s • (project s).σ) s.a s.da (μ s.o.q) :=
  ⟨h.a_out, fun e he => by
      rw [mapR,h.toTight.σ e he,h.speed_cancel hq],
    fun _ => mul_comm ..⟩

private theorem rate_b :
    PacketRate (-s.o.l) (speed s • (project s).τ) s.b s.db (fun e => s.o.q⁻¹ - μ s.o.q e) :=
  ⟨h.b_out, fun e he => by rw [mapR,h.toTight.τ hq e he,h.speed_cancel hq],
    fun e => by
      change s.o.q⁻¹ * s.b e - μ s.o.q e * s.b e = _
      rarith⟩

end Clean

/-- Phase trajectory, expressed in y-coordinate. -/
structure Tangent (g : ℝ → State) (y : ℝ) : Prop extends Clean (g y) where
  away : (g y).o.q ≠ 0
  deriv : HasDerivAt (project ∘ g) (speed (g y) • (project (g y)).v) y

variable {g : ℝ → State} {y : ℝ}

theorem Clean.tangent (h : Clean (g y)) (hq : (g y).o.q ≠ 0)
    (r : State.Run g y) : Tangent g y := by
  have dn := (h.rate_a hq).pour_deriv r.point.dr r.da
  have dm := (h.rate_b hq).pour_deriv r.point.dr (r.db hq)
  rw [mapR,smul_apply] at dn dm
  have dq : HasDerivAt (fun t => ((g t).o.q : ℂ)) (speed (g y) •
      ((project (g y)).α * (project (g y)).q)) y := by
    rw [h.toTight.dq h.lock,h.speed_cancel hq]
    exact r.point.dq.ofReal_comp
  have db : HasDerivAt (fun t => -((g t).o.x : ℂ))
      (speed (g y) • (project (g y)).db) y := by
    rw [h.toTight.db h.lock,h.speed_cancel hq,show 1-2*(g y).o.G-(g y).o.C =
      -(2*(g y).o.G+(g y).o.C-1) by rarith,Complex.ofReal_neg]
    exact (r.point.toRates.dx_lock h.lock).ofReal_comp.neg
  have t := (dq.prodMk dm).prodMk (db.prodMk dn)
  exact ⟨h,hq,t⟩

namespace Tangent

open Phase

variable (h : Tangent g y)
include h

theorem along {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] {F : Phase → V} {b : V}
    (d : DifferentiableAt ℂ F (project (g y)))
    (v : HasDerivAt (F ∘ dyn.flow (project (g y))) b 0) :
    HasDerivAt (F ∘ project ∘ g) (speed (g y) • b) y := by
  have f := (d.restrictScalars ℝ).hasFDerivAt
  have f0 := f
  rw [show project (g y) = dyn.flow (project (g y)) 0 from (Dyn.flow_zero ..).symm] at f0
  have t := v.unique (f0.comp_hasDerivAt _ (deriv_go (Dyn.zero h.stable.ok)))
  rw [Dyn.flow_zero] at t
  rw [t,← map_smul]
  exact f.comp_hasDerivAt _ h.deriv

private theorem zero : dyn.Has (project (g y)) 0 := Dyn.zero h.stable.ok

theorem qdot : HasDerivAt (fun t => (g t).o.q) (-(g y).o.k) y := by
  have t := h.along (diff_q _) (deriv_q h.zero)
  rw [Dyn.flow_zero,h.toTight.dq h.lock,h.speed_cancel h.away] at t
  exact dre t

theorem Ydot : HasDerivAt (fun t => (project (g t)).Y.re) (-1) y := by
  have t := h.along h.stable.diffY (h.stable.derivY h.zero)
  rw [Dyn.flow_zero,h.dy,smul_neg,Complex.real_smul,← Complex.ofReal_mul,
    speed,inv_mul_cancel₀ (h.tick_ne h.away)] at t
  exact dre t

theorem Rdot : HasDerivAt (fun t => (project (g t)).R.re) (g y).o.l y := by
  have t := h.along h.stable.diffR (h.stable.derivR h.zero)
  rw [Dyn.flow_zero,h.dr,smul_neg,h.speed_cancel h.away,Complex.ofReal_neg,neg_neg] at t
  exact dre t

private theorem kdot (ev : ∀ᶠ t in 𝓝 y, Clean (g t)) :
    HasDerivAt (fun t => (g t).o.k) (g y).o.dk y := by
  have t := h.along (diff_k _) ((deriv_N h.zero).sub (deriv_b h.zero))
  dsimp only at t
  rw [Dyn.flow_zero,h.dk h.lock,h.speed_cancel h.away] at t
  refine (dre t).congr_of_eventuallyEq ?_
  filter_upwards [ev] with t ht
  exact congrArg Complex.re (ht.k ht.lock).symm

private theorem ldot (d : DifferentiableAt ℝ (fun t => (g t).o.l) y) :
    HasDerivAt (fun t => (g t).o.l) (g y).o.dl y := by
  have t := h.along (diff_b _) (deriv_b h.zero)
  rw [Dyn.flow_zero,h.db h.lock,h.speed_cancel h.away] at t
  have e : HasDerivAt (fun t => -(g t).o.x) (1-2*(g y).o.G-(g y).o.C) y := dre t
  simp only [Point.x_eq] at e
  have u := e.unique ((((h.qdot.const_mul 2).mul d.hasDerivAt).const_add (-1)).neg)
  refine d.hasDerivAt.congr_deriv (mul_left_cancel₀ h.away ?_)
  rarith [u,h.lock.dp,(g y).o.dp_eq]

private theorem Mdot :
    HasDerivAt (fun t => (project (g t)).M) (-(speed (g y) • (project (g y)).σ)) y := by
  have t := h.along h.stable.diffM (h.stable.derivM h.zero)
  rw [Dyn.flow_zero,smul_neg] at t
  exact t

omit h in
private theorem Mrev {z : Phase} (hr : z.rev.Stable) :
    HasDerivAt ((M ∘ rev) ∘ dyn.flow z) (-z.τ) 0 := by
  have hz : dyn.Has z 0 := Dyn.zero (show dyn.D z from hr.ok)
  have t := (hr.derivM (rev_flow hz).1).scomp (h := fun x => -x) 0 (hasDerivAt_id' _).neg
  rw [neg_smul,one_smul,neg_zero,Dyn.flow_zero,neg_neg,σ_rev] at t
  refine t.congr_of_eventuallyEq (eventually_of_mem ((dyn.isOpen_life z).mem_nhds hz)
    fun _ ht => congrArg M (rev_flow ht).2.symm)

private theorem Mrdot (hr : (project (g y)).rev.Stable) :
    HasDerivAt (fun t => (project (g t)).rev.M) (-(speed (g y) • (project (g y)).τ)) y := by
  rw [← smul_neg]
  exact h.along (hr.diffM.comp _ (diff_rev _)) (Mrev hr)

/-- Obtain the physical dynamics on the bridge, where r and
both packets are given by transverse formulas. -/
theorem bridge (hr : (project (g y)).rev.Stable)
    (reg : State.High 2 g y) (r : ℝ) (a b : Packet)
    (ev : ∀ᶠ t in 𝓝 y, Clean (g t) ∧ (g t).o.r = r-(project (g t)).R.re ∧
      act (g t).o.r (project (g t)).M (g t).a = a ∧
      act (g t).o.r (project (g t)).rev.M (g t).b = b) :
    State.Run g y := by
  have dr : HasDerivAt (fun t => (g t).o.r) (-(g y).o.l) y :=
    (h.Rdot.const_sub r).congr_of_eventuallyEq (ev.mono fun _ u => u.2.1)
  refine reg.run le_rfl h.qdot (h.kdot (ev.mono fun _ u => u.1)) dr
    (h.ldot ((State.cdL reg.cd).differentiableAt (by simp))) ?_ (fun _ => ?_)
  · exact ((h.rate_a h.away).act_iff dr h.Mdot
      ((State.cdA reg.cd).differentiableAt (by simp))).mpr
        ((hasDerivAt_const _ a).congr_of_eventuallyEq (ev.mono fun _ u => u.2.2.1))
  · exact ((h.rate_b h.away).act_iff dr (h.Mrdot hr)
      ((State.cdB reg.cd).differentiableAt (by simp))).mpr
        ((hasDerivAt_const _ b).congr_of_eventuallyEq (ev.mono fun _ u => u.2.2.2))

end Tangent

/-! ## Invariants -/

abbrev Head := ℝ × ℝ × Packet

def Head.ν (a : Head) := mol a.2.2

def Head.κ (a : Head) := 1 - mass 0 a.2.2

def Head.p (a : Head) := a.κ⁻¹

theorem Head.vol (a : Head) : 1 - a.ν 1 = a.κ := by
  rw [Head.ν,mol,pour_one,Head.κ,Complex.ofReal_sub,Complex.ofReal_one]; rfl

def head (s : State) (y : ℝ) : Head :=
  (y+(project s).Y.re, s.o.r+(project s).R.re, act s.o.r (project s).M s.a)

/-- Constant along the solution on a fixed side of a horizon. -/
def tail (s : State) :=
  |s.o.q| ^ (-(project s).p.re) • act s.o.r (project s).L s.b

namespace Clean

variable {s : State} (h : Clean s)
include h

theorem real_p : ((project s).p.re : ℂ) = (project s).p :=
  ofReal_full (by rw [← h.stable.p_bar,projected_bar])

theorem real_M : mirror (project s).M = (project s).M := by
  rw [← h.stable.M_bar,projected_bar]

theorem real_L : mirror (project s).L = (project s).L := by
  rw [← h.stable.L_bar,projected_bar]

theorem head_ν (y : ℝ) : (head s y).ν = (project s).ν :=
  ((act_mol _ _ _ h.real_M).trans h.stable.ν_eq.symm)

theorem head_p (y : ℝ) : (↑(head s y).p : ℂ) = (project s).p := by
  rw [Head.p,Complex.ofReal_inv,← Head.vol,h.head_ν]; rfl

end Clean

/-- The common reconstruction formulas on both sides and at the
horizon, with tail coefficient chosen arbitrarily at the horizon. -/
structure Profile (s : State) (y : ℝ) (a : Head) (b : Packet) : Prop extends Clean s where
  head_eq : head s y = a
  tail_eq : s.o.q ≠ 0 → tail s = b
  pos : 0 < a.p

namespace Profile

variable {s : State} {a : Head} {b : Packet} (h : Profile s y a b)
include h

theorem y_eq : y = a.1 - (project s).Y.re :=
  eq_sub_iff_add_eq.mpr (congrArg Prod.fst h.head_eq)

theorem r_eq : s.o.r = a.2.1 - (project s).R.re :=
  eq_sub_iff_add_eq.mpr (congrArg (fun x => x.2.1) h.head_eq)

theorem ν : (project s).ν = a.ν := by rw [← h.head_ν y,h.head_eq]

theorem p : (project s).p = a.p := by rw [← h.head_p y,h.head_eq]

theorem act_a : act s.o.r (project s).M s.a = a.2.2 :=
  congrArg (fun x => x.2.2) h.head_eq

theorem a_eq : s.a = act (-s.o.r) (-(project s).M) a.2.2 := by rw [← h.act_a,act_cancel]

theorem act_b : act s.o.r (project s).L s.b = |s.o.q| ^ a.p • b := by
  by_cases hn : s.o.q = 0
  · rw [h.ok.zero hn,act_zero,hn,abs_zero,Real.zero_rpow h.pos.ne',zero_smul]
  rw [← h.tail_eq hn,tail,h.p,Complex.ofReal_re,smul_smul,
    ← Real.rpow_add (abs_pos.mpr hn),add_neg_cancel,Real.rpow_zero,one_smul]

theorem b_eq : s.b = |s.o.q| ^ a.p • act (-s.o.r) (-(project s).L) b := by
  rw [← act_smul,← h.act_b,act_cancel]

theorem tailMass : (project s).tailMass = (↑(|s.o.q| ^ (2*a.p)) : ℂ) • mol b := by
  refine (act_mol s.o.r _ s.b h.real_L).symm.trans ?_
  rw [h.act_b,mol_smul,mul_comm 2 a.p,
    Real.rpow_mul (abs_nonneg _),Real.rpow_two, Complex.ofReal_pow]

theorem chart : (project s).chart = (((s.o.q : ℂ), (↑(|s.o.q| ^ (2*a.p)) : ℂ) • mol b), 0, a.ν) := by
  rw [Phase.chart,h.tailMass,h.ν,h.E h.lock,projected_q]

end Profile

namespace Tangent

variable (h : Tangent g y)
include h

theorem head_deriv (r : State.Run g y) : HasDerivAt (fun t => head (g t) t) 0 y := by
  have a := ((h.rate_a h.away).act_iff r.point.dr h.Mdot r.da.differentiableAt).mp r.da
  have t := ((hasDerivAt_id' y).add h.Ydot).prodMk ((r.point.dr.add h.Rdot).prodMk a)
  have e := t.congr_deriv (show (_,_,_) = (0 : Head) from
    Prod.ext (add_neg_cancel _) (Prod.ext (neg_add_cancel _) rfl))
  exact e

private theorem pdot :
    HasDerivAt (fun t => (project (g t)).p) 0 y := by
  rw [← smul_zero (speed (g y)) (A := ℂ)]
  refine h.along h.stable.diffp ((hasDerivAt_const _ (project (g y)).p).congr_of_eventuallyEq ?_)
  exact eventually_of_mem ((Phase.dyn.isOpen_life _).mem_nhds h.zero)
    fun _ ht => h.stable.p_flow ht

private theorem logdot :
    HasDerivAt (fun t => (Real.log (g t).o.q : ℂ)) (speed (g y) • (project (g y)).α) y := by
  refine (h.qdot.log h.away).ofReal_comp.congr_deriv ?_
  rw [Complex.ofReal_div,div_eq_iff (Complex.ofReal_ne_zero.mpr h.away),smul_mul_assoc,
    ← projected_q,h.dq h.lock,h.speed_cancel h.away]

private def correction (s : State) : Disk :=
  (project s).L - (2*(project s).p * Real.log s.o.q) • 1

private theorem correction_deriv :
    HasDerivAt (correction ∘ g) (-(speed (g y) • (project (g y)).τ)) y := by
  have t := h.along h.stable.diffL (h.stable.derivL h.zero)
  rw [Dyn.flow_zero] at t
  refine (t.sub (((h.pdot.const_mul 2).mul h.logdot).smul_const (1:Disk))).congr_deriv ?_
  rw [mul_zero,zero_mul,zero_add, mul_smul_comm,smul_assoc,smul_neg,Phase.tail,
    smul_sub]
  abel

omit h in
private theorem tail_eq (s : State) (hn : s.o.q ≠ 0) :
    tail s = act s.o.r (correction s) s.b := by
  refine ContinuousMap.ext fun e => ?_
  rw [tail, ContinuousMap.smul_apply,smul_eq_mul,act_eval,act_eval,gain,gain,
    Real.rpow_def_of_pos (abs_pos.mpr hn),Real.log_abs,mul_left_comm,
    ← Real.exp_add,correction,map_sub,map_smul,
    show dirac e 1 = 1 from rfl,smul_eq_mul,mul_one]
  congr 2
  simp
  rarith

theorem tail_deriv (r : State.Run g y) : HasDerivAt (tail ∘ g) 0 y := by
  have b := r.db h.away
  have u := ((h.rate_b h.away).act_iff r.point.dr h.correction_deriv b.differentiableAt).mp b
  exact u.congr_of_eventuallyEq ((h.qdot.continuousAt.eventually_ne h.away).mono
    fun _ n => tail_eq _ n)

end Tangent

theorem segment {S : Set ℝ} (cv : Convex ℝ S)
    (h : ∀ t ∈ S, State.Run g t ∧ Clean (g t) ∧ (g t).o.q ≠ 0) {x} (hx : x ∈ S) (hy : y ∈ S) :
    head (g x) x = head (g y) y ∧ tail (g x) = tail (g y) := by
  have d t ht := (h t ht).2.1.tangent (h t ht).2.2 (h t ht).1
  exact
    ⟨constant (f := fun t => head (g t) t) cv hx hy
      (fun t ht => (d t ht).head_deriv (h t ht).1),
    constant (f := tail ∘ g) cv hx hy
      (fun t ht => (d t ht).tail_deriv (h t ht).1)⟩

/-! ## Smooth dependence -/

theorem hol_cd {U V : Type*} [NormedAddCommGroup U] [NormedAddCommGroup V]
    [NormedSpace ℂ U] [NormedSpace ℂ V] [CompleteSpace V]
    {f : U → V} {x : U} (d : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) :
    ContDiffAt ℂ ∞ f x := by
  obtain ⟨s,h,o,m⟩ := mem_nhds_iff.mp d
  exact (Holo.smooth o (fun _ hy => (show DifferentiableAt ℂ f _ from h hy).differentiableWithinAt)).contDiffAt
    (o.mem_nhds m)

theorem hol_real {U V : Type*} [NormedAddCommGroup U] [NormedAddCommGroup V]
    [NormedSpace ℂ U] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedSpace ℝ U] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ U] [IsScalarTower ℝ ℂ V]
    {f : U → V} {x : U} (d : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) :
    ContDiffAt ℝ ∞ f x :=
  (hol_cd d).restrict_scalars ℝ

namespace Phase.Stable

variable {z : Phase}

theorem cdp (h : z.Stable) : ContDiffAt ℝ ∞ p z :=
  hol_real (h.near.mono fun _ => Stable.diffp)

theorem cdν (h : z.Stable) : ContDiffAt ℝ ∞ ν z :=
  hol_real (h.near.mono fun _ => Stable.diffν)

theorem cdM (h : z.Stable) : ContDiffAt ℝ ∞ M z :=
  hol_real (h.near.mono fun _ => Stable.diffM)

theorem cdL (h : z.Stable) : ContDiffAt ℝ ∞ L z :=
  hol_real (h.near.mono fun _ => Stable.diffL)

theorem cdY (h : z.Stable) : ContDiffAt ℝ ∞ Y z :=
  hol_real (h.near.mono fun _ => Stable.diffY)

theorem cdR (h : z.Stable) : ContDiffAt ℝ ∞ R z :=
  hol_real (h.near.mono fun _ => Stable.diffR)

end Phase.Stable

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

theorem cd_re {f : X → ℂ} {m : WithTop ℕ∞} (c : ContDiffAt ℝ m f x) :
    ContDiffAt ℝ m (fun t => (f t).re) x := Complex.reCLM.contDiff.comp_contDiffAt x c

variable {f : X → State} {u : X → ℝ} {n : ℕ}

theorem head_cd (cf : ContDiffAt ℝ ∞ f x)
    (h : (project (f x)).Stable) (cu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun t => head (f t) (u t)) x := by
  have c := project_cd.comp_contDiffAt x cf
  have a := act_cd le_rfl (State.cdR cf) (h.cdM.comp x c) (State.cdA cf)
  have y := cu.add (cd_re (h.cdY.comp x c))
  have r := (State.cdR cf).add (cd_re (h.cdR.comp x c))
  exact y.prodMk (r.prodMk a)

theorem head_fiber (u : X → ℝ) (cf : ContDiffAt ℝ n f x)
    (h : (project (f x)).Stable) (ha : Fiber n (fun t => (f t).a) x) :
    Fiber n (fun t => (head (f t) (u t)).2.2) x :=
  act_fiber (State.cdR cf)
    (((h.cdM.comp _ project_cd.contDiffAt).of_le (nat_le_inf n)).comp x cf) ha

private theorem power_cd {s : State} (h : (project s).Stable) (q : s.o.q ≠ 0) :
    ContDiffAt ℝ ∞ (fun s => |s.o.q| ^ (-(project s).p.re)) s := by
  have c : ContDiffAt ℝ ∞ (fun t : State => |t.o.q|) s := by
    simp_rw [← Real.sqrt_sq_eq_abs]
    exact ((State.cdQ contDiffAt_id).pow 2).sqrt (pow_ne_zero _ q)
  exact c.rpow (cd_re (h.cdp.comp s project_cd.contDiffAt)).neg (abs_ne_zero.mpr q)

theorem tail_cd {s : State} (h : (project s).Stable) (q : s.o.q ≠ 0) :
    ContDiffAt ℝ ∞ tail s :=
  (power_cd h q).smul (act_cd le_rfl (State.cdR contDiffAt_id)
    (h.cdL.comp s project_cd.contDiffAt) (State.cdB contDiffAt_id))

theorem tail_fiber (cf : ContDiffAt ℝ n f x)
    (h : (project (f x)).Stable) (q : (f x).o.q ≠ 0)
    (hb : Fiber n (fun t => (f t).b) x) : Fiber n (tail ∘ f) x :=
  (act_fiber (State.cdR cf)
    (((h.cdL.comp _ project_cd.contDiffAt).of_le (nat_le_inf n)).comp x cf) hb).smul
      (((power_cd h q).of_le (nat_le_inf n)).comp x cf)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooter
