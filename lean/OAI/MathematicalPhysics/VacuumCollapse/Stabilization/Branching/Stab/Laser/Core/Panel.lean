module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabLaserCoreLink
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Core.Atoms
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.WC.SignWaveRegion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignUnitGrade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOSymbol
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Core

open scoped Names

open_stabilization_methods

/-!
# Slots realizing the tests

For an angular word, a derivative, and a color, take the corresponding
observation of a wave. It factors through a tower, so its pairing
with the change-of-medium source integrates to an infinitesimal.
On the Fourier side, describe the observation operator through
principal symbols with full derivative gain in remainders.
-/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

@[expose] public section

open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Core
open Set Filter MeasureTheory Branching.WJ SmoothBranching.WJ SmoothBranching.Gauge Branching.Micro SmoothBranching.Micro SmoothBranching.Ultra SmoothBranching.Stab.Laser.Core.Hodge SmoothBranching.Stab.Laser.Core.Atoms
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

variable {I : Type} [Fintype I] {T : ℝ} {P₀ : V 4 → LC I ℝ} {P : Hy (V 4 → LC I ℝ)}

local notation "D" => Icc 0 T
local notation "X" => V 3
local notation "Z" => PS 3
local notation "Field" => I → ℂ
local notation "Y" => Arr (WaveIdx 3 I)
local notation "MAT" => Matrix I I ℂ

namespace Panel
open SmoothBranching.Extensions

def cap : ContDiffBump (0 : X) := ⟨1/2,1,by norm_num,by norm_num⟩

/-- A smooth filling; only sampled at lattice frequencies. -/
def paint (w : Word) (ξ : X) : ℂ :=
  ((1 - cap ξ) * moment w ξ + cap ξ * moment w 1 : ℝ)

def ink (w : Word) (k : Λ 3) := paint w (freq k)

theorem paint_eq (w : Word) {ξ : X} (h : 1 ≤ ‖ξ‖) :
    paint w ξ = moment w ξ := by
  rw [paint,cap.zero_of_le_dist (by rw [dist_zero_right]; exact h)]; simp

theorem paint_cd (w : Word) (n : ℕ) : ContDiff ℝ n (paint w) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  rcases eq_or_ne ξ 0 with rfl|h
  · exact (contDiffAt_const (c := (moment w 1 : ℂ))).congr_of_eventuallyEq
      (cap.eventuallyEq_one.mono fun ξ e => by simp [paint,e])
  have d : ContDiffAt ℝ n (moment w) ξ :=
    ((moment_class w).cd (z := (0,ξ)) h).comp ξ (contDiffAt_const.prodMk contDiffAt_id)
  have c := cap.contDiff (n := n) |>.contDiffAt (x := ξ)
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
    (((contDiffAt_const.sub c).mul d).add (c.mul contDiffAt_const))

open scoped Classical in
def needle (k : Λ 3) := if k = 0 then dir (1 : X) else dir (freq k)

theorem separated {k : Λ 3} (h : k ≠ 0) : 1 ≤ ‖freq k‖ :=
  le_trans (by linarith [Real.two_le_pi]) (two_pi_le_norm_freq h)

theorem ink_eq (w : Word) (k : Λ 3) : ink w k = Angular.mono w (needle k) := by
  rw [ink,needle]
  split
  · subst k; simp [paint,moment,show cap 0 = 1 from cap.eventuallyEq_one.self_of_nhds]
  · exact paint_eq _ (separated ‹_›)

theorem needle_unit (k : Λ 3) : rad (needle k) = 1 := by
  rw [needle]
  split
  · exact rad_dir one_ne_zero
  · exact rad_dir (norm_pos_iff.mp (zero_lt_one.trans_le (separated ‹_›)))

theorem polar (k : Λ 3) (j : Fin 3) :
    freq k j = rad (freq k) * needle k j := by
  rw [needle]
  split
  · subst k; simp
  · exact congrFun (rad_smul_dir _).symm _

theorem single (k : Λ 3) : ink 0 k = 1 := by rw [ink_eq,Angular.mono_zero,Complex.ofReal_one]

theorem swatch (w : Word) (k : Λ 3) (i j : Fin 3) :
    ink ((i,j) ::ₘ w) k = needle k i * needle k j * ink w k := by
  rw [ink_eq,ink_eq,Angular.mono_cons]; push_cast; rfl

theorem trace (w : Word) (k : Λ 3) :
    ∑ i, ink ((i,i) ::ₘ w) k = ink w k := by
  have e := (rad_sq (needle k)).symm
  rw [needle_unit,one_pow] at e
  simp only [swatch,← Finset.sum_mul,← Complex.ofReal_mul,← Complex.ofReal_sum]
  unfold dotProduct at e
  rw [e,Complex.ofReal_one,one_mul]

theorem pigment (w : Word) : Multiplier.UnitBound (ink w) := by
  intro k
  have b (j) : ‖(needle k j : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real]
    exact (norm_le_pi_norm _ j).trans ((norm_le_rad _).trans_eq (needle_unit k))
  induction w using Multiset.induction with
  | empty => rw [single,norm_one]
  | cons t w h =>
    obtain ⟨i,j⟩ := t
    rw [swatch,norm_mul,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _) (b i)).trans (b j))).trans h

/-! ## Physical representation -/

def eye (t : ℝ) (k : Λ 3) (i : I) : (V 4 → Field) →ₗ[ℂ] ℂ :=
  mode t k ∘ₗ { toFun := fun u x => u x i, map_add' := by intros; rfl,
                 map_smul' := by intros; rfl }

section

variable {u v : V 4 → I → ℂ} {t : ℝ} {n : ℕ∞ω}

theorem view (h : TField n 0 T u) (d : TField n 0 T v)
    (e : ∀ t ∈ D, ∀ k i, eye t k i u = eye t k i v)
    (x : V 4) (hx : x ∈ slab T) : u x = v x := by
  have g : x 0 ∈ D := hx
  have eq := eq_of_vanalyze (h.per _ g) (h.slice_cd g).continuous (d.per _ g)
    (d.slice_cd g).continuous (funext fun _ => e _ g _ _)
  simpa only [slice,tx_sp] using congrFun eq (sp x)

theorem layer (h : TField n 0 T u) (i : I) : TField n 0 T (u · i) :=
  h.comp (ContinuousLinearMap.proj i)

theorem eye_pd (h : TField 1 0 T u) (g : t ∈ D) (k) (i : I) (j : Fin 4) :
    eye t k i (pd j u) = mode t k (pd j (u · i)) := by
  have e : slice (pd j (u · i)) t = slice (pd j u · i) t :=
    funext fun y => pd_apply ((h.cd _ (by simpa)).differentiableAt (by decide)) i
  exact congrArg (fun f => analyze f k) e.symm

theorem eye_sp (h : TField 1 0 T u) (g : t ∈ D) (k) (i : I) (j : Fin 3) :
    eye t k i (pd j.succ u) = Complex.I * freq k j * eye t k i u :=
  (eye_pd h g ..).trans ((layer h i).spatial g ..)

def paper (w : Word) (u : V 4 → Field) (x : V 4) (i : I) :=
  Multiplier.out (ink w) (u · i) x

def patch (a : Address) (u : V 4 → Field) := pd a.2 (paper a.1 u)

structure Ready (T : ℝ) (u : V 4 → Field) : Prop where
  pos : 0 < T
  high : TField 8 0 T u

namespace Ready

variable (r : Ready T u)
include r

theorem act (w) (i : I) :
    Multiplier.Action T (ink w) (u · i) (paper w u · i) :=
  Multiplier.action (pigment w) (layer r.high i) r.pos

theorem out (w) : TField 2 0 T (paper w u) :=
  .pi fun i => (r.act w i).output

theorem field (a) : TField 1 0 T (patch a u) :=
  (r.out a.1).partial' r.pos (by decide) _

theorem mode (g : t ∈ D) (k) (i : I) (a) :
    eye t k i (patch a u) = ink a.1 k * eye t k i (pd a.2 u) := by
  rw [patch,eye_pd ((r.out _).of_le (by decide)) g, eye_pd (r.high.of_le (by decide)) g]
  exact (r.act _ _).grad r.pos g k _

theorem curl (a) (x : V 4) (hx : x ∈ slab T) :
    Newton.Curl (fun i j => patch (push (i,j) a) u) x := by
  have d b j := (r.field b).partial' r.pos (m := 0) (by decide) j
  have e {t} (g : t ∈ D) k i j l (s : Fin 3) :
      eye t k i (pd s.succ (patch (push (j,l) a) u)) =
      Complex.I * (rad (freq k) * (needle k s : ℂ)) *
        (needle k j * needle k l * ink a.1 k * eye t k i (pd a.2 u)) := by
    rw [eye_sp (r.field _) g,r.mode g,polar,Hodge.push,Complex.ofReal_mul]
    simp only [swatch]
  exact ⟨fun _ _ => (r.field _).cd x hx,
    fun _ _ _ => view (d ..) (d ..) (fun _ g _ _ => by rw [e g,e g]; ring) x hx,
    fun _ _ _ => view (d ..) (d ..) (fun _ g _ _ => by rw [e g,e g]; ring) x hx⟩

theorem trace_eq (a) (x : V 4) (hx : x ∈ slab T) :
    Newton.trace (fun i j => patch (push (i,j) a) u) x = patch a u x := by
  have e : (∑ i, patch (push (i,i) a) u) x = patch a u x :=
    view (.sum fun i => r.field _) (r.field _) (fun _ g _ _ => by
      simp only [map_sum,r.mode g,Hodge.push,← Finset.sum_mul,trace]) x hx
  simpa only [Finset.sum_apply] using! e

theorem base (i : Fin 4) : ∀ x ∈ slab T, pd i u x = patch (0,i) u x :=
  view (r.high.partial' r.pos (by decide) _) (r.field _) fun _ g _ _ => by rw [r.mode g,single,one_mul]

end Ready

end

theorem tower {u : Hy (V 4 → Field)} (h : Ev (Ready T u))
    (s : ∀ i, Signal T (pd i u)) : Tower T (fun a => patch a u) := by
  refine ⟨fun a => ?_,fun w i j => h.mono fun r x hx => pd_comm ((r.out w).cd x hx) _ _,
    fun a => h.mono (Ready.curl · a),fun a => h.mono (Ready.trace_eq · a)⟩
  have c := h.mono (Ready.field · a)
  refine ⟨c,fun t g => ?_⟩
  have z := (s a.2).field
  have x := ((s a.2).bound t g).ltor (filter_all _ => (¡z).per _ ¡g)
    (filter_all _ => ((¡z).slice_cd ¡g).continuous)
  refine .torL (RBall.tor_vanalyze ?_ (filter_all _ => (¡c).per _ ¡g)
    (filter_all _ => ((¡c).slice_cd ¡g).continuous))
  obtain ⟨_,b,d⟩ := x.tor_vanalyze
  refine ⟨_,?_,d⟩
  filter_upwards [h,g,b] with _ r gt e
  refine Ball.of_le e fun ⟨k,i⟩ => ?_
  change ‖eye t k i (patch a u)‖ ≤ _
  rw [r.mode gt,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (pigment _ _)

/-! ## Panel operator -/

local notation "Op₃" => FOp 3 I I

def nib (v : Bool) : Fin 4 → Op₃ :=
  Fin.cons (if v then LinearMap.id else 0) (fun j => if v then 0 else vdiffOp j)

theorem nib_phase {u : Ground Field} (h : Ready T u.uncurry)
    {t : ℝ} (g : t ∈ D) (i : Fin 4) :
    ∑ v, nib v i (bpr v (phasePath u t)) = vanalyze (slice (pd i u.uncurry) t) := by
  have c : u.Class 1 D := fun t ht x =>
    (h.high.cd _ (by simpa)).of_le (by decide)
  have p : TPer (u t) := slice_uncurry u t ▸ h.high.per t g
  have e : slice (pd i u.uncurry) t = u.derivSlice i t :=
    funext fun y => c.grad g y i
  rw [e,Fintype.sum_bool,phasePath,analyzePhase_apply,bpr_true_joinWave,bpr_false_joinWave]
  cases i using Fin.cases with
  | zero => exact add_zero _
  | succ i =>
    simp only [nib,Fin.cons_succ,ite_true,Bool.false_eq_true,ite_false,LinearMap.zero_apply,zero_add]
    exact (vanalyze_pd p (c.space g) i).symm

variable [DecidableEq I]

def dots (w : Word) : Op₃ := mmulOp (fun k => ink w k • 1)

theorem dots_apply (w : Word) (y : FSeq 3 I) (k) (i) :
    dots w y (k,i) = ink w k * y (k,i) := by
  change vecAt k (dots w y) i = _
  rw [dots,vecAt_mmulOp,Matrix.smul_mulVec,Matrix.one_mulVec]; rfl

def row (a : Address) (b : X → MAT) (v : Bool) : Op₃ :=
  vmulOp b ∘ₗ dots a.1 ∘ₗ nib v a.2

def viewRow (R : Bool → Op₃) (y : Y) := ∑ v, R v (bpr v y)

theorem row_phase {u : Ground Field} (h : Ready T u.uncurry)
    {t : ℝ} (g : t ∈ D) {b : X → MAT} (c : Continuous b) (a) :
    viewRow (row a b) (phasePath u t) =
      vanalyze (fun x => b x *ᵥ slice (patch a u.uncurry) t x) := by
  have p := ((h.field a).slice_cd g).continuous
  simp only [viewRow,row,LinearMap.comp_apply, ← map_sum,nib_phase h g]
  rw [← vmulOp_vanalyze (matLp c 2) (memLp_tvol p 2)]
  refine congrArg _ (funext fun ⟨k,i⟩ => ?_)
  rw [dots_apply]
  exact (h.mode g k i a).symm

def coat (b : ℝ × X → MAT) (x : V 4) := b (x 0,sp x)

omit [Fintype I] [DecidableEq I] in
theorem coat_slice (b : ℝ × X → MAT) (t : ℝ) :
    slice (coat b) t = Function.curry b t :=
  funext fun x => by simp [slice,coat,Function.curry]

def printRow (u : Ground Field) (F : V 4 → Field) (a : Address)
    (b : ℝ × X → MAT) (t : ℝ) : ℝ :=
  (pair (vanalyze (slice F t))
    (viewRow (row a (Function.curry b t)) (phasePath u t))).re

variable {b : ℝ × V 3 → Matrix I I ℂ}
local notation "pane" => readForm ∘ coat b

omit [DecidableEq I] in
theorem coat_field (c : Color b) : TField 1 0 T (coat b) :=
  ⟨fun x _ => ((c.cd.of_le (by decide)).comp
    ((show ContDiff ℝ 1 (fun x : V 4 => x 0) by fun_prop).prodMk
      (spCLM _).contDiff)).contDiffAt, fun t _ => by
    rw [coat_slice]; exact c.per t⟩

omit [DecidableEq I] in
theorem pane_test (c : Color b) : Work.Test T pane :=
  readTest (coat_field c) (fun _ _ => c.sym _)

theorem print_identity {u : Ground Field} (h : Ready T u.uncurry)
    {F : V 4 → Field} (d : TField 1 0 T F) (a) (c : Color b) :
    ContinuousOn (printRow u F a b) D ∧
    (∫ t in D, printRow u F a b t) = ∫ x, pane x (F x) (patch a u.uncurry x) ∂(cyl 0 T) := by
  let f := Work.contract pane F (patch a u.uncurry)
  have hf : TField 1 0 T f := Work.contract_field (pane_test c) d (h.field a)
  have e : EqOn (printRow u F a b) (fun t => ∫ y, slice f t y ∂tvol) D := by
    intro t g
    rw [printRow,← coat_slice]
    have cb := ((coat_field c).slice_cd g).continuous
    rw [row_phase h g cb]
    exact parseval ((d.slice_cd g).continuous)
      ((matProd.continuous.comp cb).clm_apply (((h.field a).slice_cd g).continuous))

  refine ⟨ContinuousOn.congr (fun t g => ?_) e,
    (setIntegral_congr_fun measurableSet_Icc e).trans (cyl_integral hf.bulk_int).symm⟩
  exact (contDiffAt_setIntegral_compact isCompact_Icc (fun y _ =>
    (hf.cd _ (by simpa)).comp (t,y) (contDiff_fst.tx contDiff_snd).contDiffAt)
    (by decide)).continuousAt.continuousWithinAt

def Faded (T : ℝ) (p : Hy (ℝ → ℝ)) : Prop :=
  Ev (ContinuousOn p (Icc 0 T)) ∧ (∫ t in Icc 0 T, p t) ≺ 1

theorem faded [TorAPI] [BasicTorAPI] [PhaseAPI]
    {u : Hy (Ground Field)} (h : Packet T P₀ P u) (a) (c : Color b) :
    Faded T (printRow u (Core.residual P₀ u.uncurry) a b) := by
  have r : Ev (Ready T u.uncurry) := h.field.mono fun d => ⟨h.pos,d.of_le (by decide)⟩
  have w := h.test.work cellFTC (pane_test c) (tower r fun i => (h.test.pd_quiet i).toSignal)
    (fun i => r.mono (Ready.base · i)) a
  obtain ⟨d,e⟩ := ev_and.mp (filter_all _ => print_identity ¡r ¡h.residual_field a c)
  exact ⟨d,by ugrow [e,w]⟩

end Panel

/-! ## Exact multiplier symbols -/

local notation "High" => fun z : Hy Z => 1 ≺[Budget.base] brk (Prod.snd z)

namespace Panel

theorem color_sym {b : ℝ × X → MAT} (c : Color b) {t : Hy ℝ} (g : Ev (t ∈ D)) :
    Symb .base 1 0 0 (fun z : Z => b (t,z.1)) := by
  refine ⟨fun _ => .of_forall fun _ => c.per _,fun z _ j _ => ?_⟩
  have p : HPath D j 0 (fun s (z : Z) => b (s,z.1)) :=
    ⟨fun _ _ _ => ((c.cd.of_le (by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤))).comp
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).contDiffAt,
      fun _ _ _ _ _ => by rw [Real.rpow_zero,one_smul]; rfl, fun _ _ _ _ => c.per ..⟩
  have e := (p.unitGrade isCompact_Icc g).phase.jetAt (z.1,needle 0)
    (by simp only [needle_unit]; ugrow []) j le_rfl
  simpa only [Real.rpow_zero,symZoom,zoom,neg_zero] using e

theorem paint_high (w : Word) (z : Hy Z) (h : High z) :
    Ev (paint w z.2 = moment w z.2) := by
  have e : Ev (brk z.2 ≤ 1 + Fintype.card (Fin 3) * ‖z.2‖) := .of_forall (brk_le _)
  have l : Ev (1 ≤ ‖z.2‖) := by ugrow [e,h,brk_ev z.2]
  exact l.mono (paint_eq w)

theorem paint_sym (w : Word) : Symb .base 1 0 0 (fun z : Z => paint w z.2) := by
  have h : SymOn .base False (fun z : Hy Z => brk z.2 ≲[.base] 1) 1 0 0 ⊤
      (fun z => paint w z.2) := by
    apply ((SymOn.frequency le_rfl).change_order
      (fun z e => by simp only [Real.rpow_one,Real.rpow_zero]; exact e)).post
    intro z e j _
    obtain ⟨R,r⟩ := bound_one_iff.mp (by ugrow [e] : brk z.2 ≲ 1)
    simp only [Real.rpow_zero]
    apply JetAt.of_compact (isCompact_closedBall (0 : X) R)
      (fun _ _ => (paint_cd w _).contDiffAt)
    exact r.mono fun l => by rw [Metric.mem_closedBall,dist_zero_right]; exact
      ((norm_le_brk _).trans ((le_abs_self _).trans l))
  refine ⟨fun _ => .of_forall (fun _ _ _ => rfl),fun z _ j _ => ?_⟩
  by_cases e : brk z.2 ≲[.base] 1
  · exact h.jetAt z e j le_top
  exact (((moment_class w (k := j)).unitGrade.jet.map Complex.ofRealCLM).congr_high (c := fun z => paint w z.2)
    fun y g => (paint_high w y g).mono Eq.symm).jetAt z e j le_rfl

end Panel

/-! ## Principal calculus and panel symbol -/

local notation "Op₃" => FOp 3 I I
local notation "Sym₃" => MSym 3 I I

structure Stamp (s : ℝ) (a : Hy (Sym₃)) (A : Hy (Op₃)) : Prop where
  quant : Quant .base s 1 a A true
  jet : HighJet .base 1 0 s 2 a

namespace Stamp

variable {s l : ℝ} {a b : Hy (MSym 3 I I)} {A B : Hy (FOp 3 I I)}

theorem order (h : Stamp s a A) (e : s=l) : Stamp l a A := e ▸ h

theorem comp [QuantCompAPI] (h : Stamp s a A) (g : Stamp l b B) :
    Stamp (s+l) (fun z => a z * b z) (A ∘ₗ B) :=
  ⟨h.quant.comp₁ g.quant h.jet g.jet, h.jet.mat_mul g.jet⟩

theorem dual [QuantCompAPI] (h : Stamp s a A) :
    Stamp s (fun z => (a z)ᴴ) (adj A) :=
  ⟨h.quant.adj,h.jet.conjTranspose⟩

variable [QuantBaseAPI]

theorem zero : Stamp s (fun _ => (0:MAT)) 0 := ⟨.zero zero_le_one, .zero⟩

theorem add (h : Stamp s a A) (g : Stamp s b B) : Stamp s (a+b) (A+B) :=
  ⟨h.quant.add g.quant, h.jet.add g.jet⟩

theorem ink (h : Stamp s a A) (e : ∀ z : Hy Z, High z → Ev (a z = b z)) :
    Stamp s b A :=
  ⟨h.quant.congrHigh e,h.jet.congr_high e⟩

theorem diff (h : Stamp s a A) (g : Stamp s a B) : OrdOp .base (s-1) (A-B) :=
  ((h.quant.sub g.quant).congrHigh (a' := 0)
    (fun _ _ => .of_forall (sub_self _))).ordZero

end Stamp

namespace Panel

def mark (v : Bool) (ξ : X) : Fin 4 → ℂ :=
  Fin.cons (if v then 1 else 0) (fun j => if v then 0 else Complex.I * ξ j)

def pattern (a : Address) (b : X → MAT) (v : Bool) (z : Z) : MAT :=
  mark v z.2 a.2 • moment a.1 z.2 • b z.1

variable [QuantInputAPI]

theorem mul {b : ℝ × X → MAT} (c : Color b) {t : Hy ℝ} (g : Ev (t ∈ D)) :
    Stamp 0 (fun z => b (t,z.1)) (vmulOp (Function.curry b t)) :=
  let s := color_sym c g
  ⟨.spaceMul (f := Function.curry b t) (proxySym_classic s) zero_le_one,(s.raw _).high⟩

variable [DecidableEq I]

theorem exact_dots (w : Word) :
    Stamp 0 (fun z => paint w z.2 • (1 : MAT)) (dots w) :=
  let s : Symb .base 1 0 0 (fun z => paint w z.2 • (1 : MAT)) :=
    ((paint_sym w).smul (SymOn.const _)).cong_order (zero_add _)
  ⟨.freqMul (f := fun ξ => paint w ξ • (1 : MAT)) (proxySym_classic s) zero_le_one,(s.raw _).high⟩

variable [QuantBaseAPI]

theorem nib_stamp (v : Bool) (i : Fin 4) :
    Stamp (signLevel 1 v) (fun z => mark v z.2 i • (1 : MAT)) (nib v i) := by
  cases i using Fin.cases with
  | zero =>
    cases v <;> simp [signLevel,mark,nib]
    · exact .zero
    · exact ⟨.id zero_le_one,.const _⟩
  | succ i =>
    cases v <;> simp [signLevel,mark,nib]
    · refine ⟨.vdiff i zero_le_one, ?_⟩
      exact (((((SymOn.frequency le_rfl).apply i).map Complex.ofRealCLM).const_smul
        Complex.I).smul (SymOn.const _)).cong_order (add_zero _)
    · exact .zero

theorem stamp [QuantCompAPI] {b : ℝ × X → MAT} (c : Color b)
    {t : Hy ℝ} (g : Ev (t ∈ D)) (a) (v) :
    Stamp (signLevel 1 v) (pattern a (Function.curry b t) v) (row a (Function.curry b t) v) := by
  refine (((mul c g).comp ((exact_dots a.1).comp (nib_stamp v a.2))).order
    (by simp)).ink (fun z h => (paint_high a.1 z h).mono fun e => ?_)
  simp only [pattern,e,Matrix.mul_smul,Matrix.mul_one,Complex.coe_smul]
  rfl

end Panel

/-! ## Through the encoder -/

namespace Display

open SmoothBranching.He Panel

local notation "Frame" => SignFrame 3 I

def glass (J : Sym₃) := oriented id (fun _ => J)

def Glass (J : Hy (Sym₃)) := Stamp 0 (glass J) (meter J)

theorem glass_of_test [QuantBaseAPI] [RequantAPI] {H : ℝ → Sym₃}
    (h : He.Test T 20000 H) {t : Hy ℝ} (g : Ev (t ∈ D)) :
    Glass (H t) := by
  obtain ⟨_,s,_,p⟩ := h.path
  have a : UnitGrade .base 1000 0 (glass (H t)) :=
    UnitGrade.sdiag fun σ =>
      (((p.restrict s).of_le (by decide)).comp_dil (pol_ne σ)).unitGrade isCompact_Icc g
  have c : CleanSym .base 0 (glass (H t)) := ⟨a.exterior,a.jet⟩
  unfold Glass meter pen
  exact ⟨c.quant.weaken,c.jet.of_le (by decide)⟩

/-- Pull sign test back; take velocity row. -/
def thread (F : Frame) (J : Sym₃) (v : Bool) : Op₃ :=
  ∑ σ, ∑ τ, adj (bentry F.D σ true) ∘ₗ bentry (meter J) σ τ ∘ₗ bentry F.D τ v

variable [DecidableEq I]

def key (w : WC 3 I) (σ v : Bool) (z : Z) : MAT :=
  w.encSym 1 σ v z • 1

def glint (w : WC 3 I) (J : Sym₃) (v : Bool) (z : Z) :=
  ∑ σ, (key w σ true z)ᴴ * (J (turn σ z) * key w σ v z)

omit [DecidableEq I] in
theorem bits [QuantBaseAPI] {s : ℝ}
    {a : Hy (Bool → Sym₃)} {A : Hy (Bool → Op₃)}
    (h : ∀ σ, Stamp s (a σ) (A σ)) :
    Stamp s (fun z => ∑ σ, a σ z) (∑ σ, A σ) := by
  simp only [Fintype.sum_bool]
  exact (h true).add (h false)

theorem thread_stamp [QuantBaseAPI] [QuantCompAPI] [QuantMoreAPI] [SignSymbolAPI]
    {w : Hy (WC 3 I)} {F : Hy (Frame)} {J : Hy (Sym₃)}
    (h : GoodFrame .base 1 w F) (c : Glass J) (v : Bool) :
    Stamp (signLevel 1 v) (glint w J v) (thread F J v) := by
  have d (σ u) : Stamp (signLevel 1 u) (key w σ u) (bentry F.D σ u) :=
    ⟨h.qD σ u, ((((SignSymbolAPI.cleanEnc h.base 1 σ u).jet.of_le
      (by decide)).smul (.const _)).cong_order (add_zero _))⟩
  have e (σ τ) : Stamp 0 (sentry (glass J) σ τ) (bentry (meter J) σ τ) :=
    ⟨c.1.bentry σ τ,c.2.sentry σ τ⟩
  refine bits fun σ => ?_
  refine (bits (fun τ =>
    ((d σ true).dual.comp ((e σ τ).comp (d τ v))).order (by simp [signLevel]))).ink ?_
  refine fun z _ => .of_forall ?_
  intro k
  rw [Finset.sum_eq_single σ]
  · rw [glass,oriented,sentry_sdiag]; rfl
  · intro τ _ n
    rw [glass,oriented,sentry_sdiag_ne _ n.symm]; simp
  · simp

section

open scoped ComplexConjugate

omit [Fintype I] [DecidableEq I]

variable (w : WC 3 I) (z : Z)

def factor (p : ℝ) (v : Bool) : ℂ := if v then 1 else Complex.I * p

theorem dual_key (h : 0 < w.H z) (σ v : Bool) :
    conj (w.encSym 1 σ true z) * w.encSym 1 σ v z =
      (rad z.2 / (4 * (w.H z : ℂ))) * factor (w.p (!σ) z) v := by
  let d := freqRad (1-1/2) z * pol σ / (2 * Real.sqrt (w.H z))
  have e : (d : ℂ)^2 = rad z.2 / (4 * (w.H z : ℂ)) := by
    norm_cast
    rw [show d = _ from rfl, div_pow,mul_pow,pol_sq,mul_one,mul_pow,Real.sq_sqrt h.le,
      freqRad,show (1:ℝ)-1/2=1/2 by norm_num, ← Real.sqrt_eq_rpow,Real.sq_sqrt (rad_nonneg _)]
    norm_num
  rw [← e]
  cases v
  · change conj ((d:ℂ)* -Complex.I) * ((d:ℂ) * (w.p (!σ) z)) = _ * (Complex.I * _)
    rw [map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal]; ring
  · change conj ((d:ℂ)* -Complex.I) * ((d:ℂ) * -Complex.I) = _ * 1
    rw [map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal]
    linear_combination -(d:ℂ)^2 * Complex.I_sq

def co (p : ℝ) (ξ : X) : Fin 4 → ℝ := Fin.cons (-p) ξ

theorem interpol (v : Bool) (i : Fin 4) :
    ∑ σ, (pol σ : ℂ) * co (w.p σ z) z.2 i * factor (w.p (!σ) z) v =
      2 * w.H z * mark v z.2 i := by
  have gap : (w.p true z : ℂ) - w.p false z = 2 * w.H z := by
    norm_cast
    simpa [pol] using w.p_sub false z
  rw [← gap,Fintype.sum_bool]
  cases i using Fin.cases <;> cases v <;> simp [mark,factor,co,pol] <;> ring

variable (ws : ℝ → WC 3 I) (t : ℝ)

theorem turn_gain (σ : Bool) (i : Fin 4) :
    gain (ham ws) i t (turn σ z) =
      2 * (rad z.2)⁻¹ * pol σ * co ((ws t).p σ z) z.2 i := by
  cases i using Fin.cases with
  | zero =>
    rw [g_time,turn_rad]
    change -2 * (_ * (ws t).p false (dilPhase _ _)) = _ * -(ws t).p σ z
    rw [WC.p_pol']; ring
  | succ j =>
    rw [g_space,dir,turn_rad,co,Fin.cons_succ]
    change 2 * ((rad z.2)⁻¹ * (pol σ * z.2 j)) = _
    ring

theorem key_gain (n : z.2 ≠ 0) (h : 0 < (ws t).H z) (i : Fin 4) (v : Bool) :
    ∑ σ, conj ((ws t).encSym 1 σ true z) * (ws t).encSym 1 σ v z *
      gain (ham ws) i t (turn σ z) = mark v z.2 i := by
  have l : (rad z.2 : ℂ) ≠ 0 := by exact_mod_cast rad_eq_zero.not.mpr n
  have p : ((ws t).H z : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) p)
  rw [← interpol,Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [dual_key _ _ h,turn_gain]
  push_cast
  field_simp
  ring

theorem turn_moment (l : Word) (σ : Bool) :
    moment l (turn σ z).2 = moment l z.2 := by
  cases σ <;> simp [turn,dilPhase,pol,moment_neg]

end

def pane (ws : ℝ → WC 3 I) (a : Address) (b : ℝ × X → MAT) :=
  Function.curry (atom (ham ws) a.2 a.1 b)

theorem see (ws : ℝ → WC 3 I) (a : Address) (b : ℝ × X → MAT) (t : ℝ)
    (v : Bool) (z : Z) (n : z.2 ≠ 0) (h : 0 < (ws t).H z) :
    glint (ws t) (pane ws a b t) v z = pattern a (Function.curry b t) v z := by
  rw [pattern,← key_gain _ ws t n h,Finset.sum_smul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [key,key,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
    Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.one_mul]
  simp only [pane,Function.curry,atom,turn_moment]
  rw [mul_smul,mul_smul,Complex.coe_smul]
  rfl

theorem resolved [QuantBaseAPI] [QuantCompAPI] [QuantMoreAPI] [QuantInputAPI] [SignSymbolAPI]
    (ws : ℝ → WC 3 I) (a : Address) {b : ℝ × X → MAT} (c : Color b)
    {t : Hy ℝ} (g : Ev (t ∈ D)) {F : Hy (Frame)}
    (h : GoodFrame .base 1 (ws t) F) (d : Glass (pane ws a b t)) (v : Bool) :
    OrdOp .base (signLevel 1 v - 1)
      (thread F (pane ws a b t) v - Panel.row a (Function.curry b t) v) :=
  let ⟨_,_,p⟩ := h.base.hyp
  Stamp.diff ((thread_stamp h d v).ink (fun z l =>
    (p.and (freq_ne_high l)).mono fun ⟨q,n⟩ => see ws a b t v z n (q.H_pos n)))
    (Panel.stamp c g a v)

/-! ## Work comparison -/

section
omit [DecidableEq I]

local notation "Seq" => FSeq 3 I
theorem pair1 {K : Type} [Fintype K] {x y : FSeq 3 K}
    (h : Fits 1 x) (d : Fits 1 y) :
    pair x y = ∑ i, pair (pr i x) (pr i y) :=
  Fits.pair_sum_pr (w := 1) (by change Fits 1⁻¹ x; rwa [inv_one]) d

omit [Fintype I] in
theorem block {x : Y} (h : Fits 1 x) (σ) : Fits 1 (bpr σ x) :=
  ((show Fits (1 : Wt (Λ 3)).fiber x from h).self.bpr σ).fits

theorem blocks {x y : Y} (h : Fits 1 x) (d : Fits 1 y) :
    pair x y = ∑ σ, pair (bpr σ x) (bpr σ y) := by
  rw [pair1 h d,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun σ _ => (pair1 (block h σ) (block d σ)).symm

theorem view_thread (F : Frame) (J : Sym₃) (y : Y) :
    viewRow (thread F J) y =
      ∑ σ, adj (bentry F.D σ true) (bpr σ (meter J (F.D y))) := by
  simp only [viewRow,thread,LinearMap.sum_apply,LinearMap.comp_apply,
    bpr_eq_sum_bentry,map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem transfer {F : Frame} {J : Sym₃} {x : Seq} {y : Y}
    (d : ∀ σ, Maps 1 1 (bentry F.D σ true))
    (h : Fits 1 x) (m : Fits 1 (meter J (F.D y))) :
    work J (F.D (binj true x)) (F.D y) =
      (pair x (viewRow (thread F J) y)).re := by
  have f : Fits 1 (F.D (binj true x)) :=
    (Ball.of_bpr (w := 1) (fun σ => ((d σ).ap h).self)).fits
  rw [view_thread,pair_sum_right,work,blocks f m]
  exact congrArg Complex.re (Finset.sum_congr rfl fun σ _ =>
    ((d σ).pair_adj h (by rw [inv_one]; exact block m σ)).symm)

theorem step {K : Type} {A : Hy (FOp 3 K K)} {s r m : ℝ}
    (h : OrdOp .base m A) (e : s+m=r) :
    OBd .base (vsob r) (vsob s) A 1 := by
  subst r; obtain ⟨_,c,d⟩ := h s; exact ⟨_,d,c⟩

omit [Fintype I] in
theorem gain_one {y : Hy Y} {L R : Hy (Bool → Op₃)} (d : OBall .base (waveWt 1) y 1)
    (h : ∀ v, OrdOp .base (signLevel 1 v - 1) (L v - R v)) :
    OBall .base (vsob 1) (viewRow L y - viewRow R y) 1 := by
  simp only [viewRow, ← Finset.sum_sub_distrib, ← LinearMap.sub_apply]
  apply RBall.sum
  intro v _
  apply (step (h v) (r := signLevel 1 v) (by ring)).ap_one
  obtain ⟨_,g,e⟩ := d
  cases v
  · exact ⟨_,g.mono Ball.wave_bpr_false,e⟩
  · exact ⟨_,g.mono Ball.wave_bpr_true,e⟩

theorem whisper {K : Type} {x y : Hy (Arr K)} {w : Wt K}
    (h : OBall .base w y 1) (d : RBall Budget.base.Little w⁻¹ x 1) :
    (pair x y).re ≺ 1 := by ugrow [d.pair h,Ev.of_forall (Complex.abs_re_le_norm (pair x y))]

end

local notation "Seq" => FSeq 3 I
theorem compare [QuantBaseAPI] [SignFrameAPI]
    {F : Hy (Frame)} {J : Hy (Sym₃)} {w : Hy (WC 3 I)}
    {R : Hy (Bool → Op₃)} {x : Hy (Seq)} {f y : Hy Y}
    (h : GoodFrame .base 1 w F) (c : Glass J)
    (d : ∀ v, OrdOp .base (signLevel 1 v - 1) (thread F J v - R v))
    (neg : RBall Budget.base.Little (vsob (-1)) x 1) (fit : Ev (Fits 1 x))
    (bd : OBall .base (waveWt 1) y 1)
    (err : RBall Budget.base.Little (vsob 0) (f - F.D (binj true x)) 1) :
    work J f (F.D y) - (pair x (viewRow R y)).re ≺ 1 := by
  have b : OBall .base 1 (meter J (F.D y)) 1 := by
    rw [← vsob_zero]
    exact (step c.1.ord (zero_add _)).ap_one ((h.size.d_le 1 0).ap_one bd)
  rw [vsob_zero] at err
  have u := whisper b (by rw [inv_one]; exact err)
  rw [vsob_neg] at neg
  have v := whisper (gain_one bd d) neg
  have m (σ) : Ev (Maps 1 1 (bentry F.D σ true)) := by
    rw [← vsob_zero]
    exact (step (h.qD σ true).ord (by simp [signLevel])).maps

  have e : Ev _ := filter_all _ => transfer (J := J)
    (fun σ => by cases σ; exact ¡(m false); exact ¡(m true)) ¡fit ¡b.fits
  simp only [pair_sub_left,Complex.sub_re] at u
  simp only [pair_sub_right,Complex.sub_re] at v
  unfold work at *
  have k {a b c d : Hy ℝ} (u : a-b ≺ 1) (e : Ev (b=c)) (v : c-d ≺ 1) :
      a-d ≺ 1 := by
    have l : Ev (a-d = (a-b)+(c-d)) := e.mono fun f => by rw [f]; ring
    ugrow [l,u,v]
  exact k u e v

end Display

/-! ## Reception -/

open Panel Display

theorem faded_transfer (p : 0 < T) {f g : Hy (ℝ → ℝ)} (a : Faded T f)
    (c : Ev (ContinuousOn g D))
    (h : ∀ t : Hy ℝ, Ev (t ∈ D) → g t - f t ≺ 1) :
    (∫ t in (0:ℝ)..T, g t) ≺ 1 := by
  obtain ⟨C,d,_,e⟩ := Testable.uniformOn_const (R := Budget.base.Little) (· ∈ D)
    (fun t => g t - f t) 1 (fun t s => by ugrow [h t s])
  have b : Ev (|∫ t in D, g t - f t| ≤ C * volume.real D) :=
    e.mono fun s => norm_setIntegral_le_of_norm_le_const (f := fun t => g t - f t) measure_Icc_lt_top s
  have l : Ev ((∫ t in (0:ℝ)..T, g t) =
      (∫ t in D, g t - f t) + ∫ t in D, f t) := by
    filter_upwards [a.1,c] with _ v w
    rw [intervalIntegral.integral_of_le p.le, ← integral_Icc_eq_integral_Ioc,
      integral_sub (w.integrableOn_Icc) (v.integrableOn_Icc),sub_add_cancel]
  ugrow [d,b,l,a.2]

variable [DecidableEq I]

theorem Forecast.sky (a : Forecast T P₀ P) : Weather T (medium P₀) :=
  let ⟨_,s,r⟩ := a.he
  ⟨_,s,r,(r.path_p false).of_le (by decide),(r.of_le (by decide)).path_rate 1 false⟩

theorem reception [QuantAPI] [SignStaticAPI] [TorAPI] [BasicTorAPI] [PhaseAPI] [He.CostAPI] :
    Reception T P₀ P := by
  intro u F G f h w
  have tr := w.trial
  refine h.sky.sends h.time tr fun i l b c => ?_
  let a : Address := (l,i)
  have e : He.Test T 20000 (pane (medium P₀) a b) :=
    h.sky.test (color_mem _ i l c)
  refine faded_transfer h.pos (faded h a c) (filter_all _ =>
    He.CostAPI.work_cont e ¡tr.force ¡tr.fits ¡tr.cont (¡tr.deriv).continuousOn)
    fun t g => ?_
  have z := w.good t g
  have d := glass_of_test e g
  have m : Ev (Fits 1 (vanalyze (leak P₀ u t))) :=
    filter_all _ => fits_vanalyze (memLp_tvol ((¡h.residual_field).slice_cd ¡g).continuous _)
  exact Display.compare z d (resolved _ a c g z d) (h.neg g) m (h.bound g) (w.err _ g)

theorem robust [TorAPI] [BasicTorAPI] [PhaseAPI] [WaveWPAPI] [WaveGenAPI]
    [Gate.StressAPI] [EnergyComparison]
    [ParaAPI] [QuantAPI] [SignStaticAPI] [SignChoice] [SignAPI] [He.CostAPI] :
    RobustAPI where
  low p l a m :=
    let c := m.calm p l a
    ⟨c.priced,c.low⟩
  near time l a m he :=
    let c := m.calm (zero_lt_one.trans_le time) l a
    Forecast.near ⟨time,c,c.priced,he⟩ reception

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Core.robust

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Core
