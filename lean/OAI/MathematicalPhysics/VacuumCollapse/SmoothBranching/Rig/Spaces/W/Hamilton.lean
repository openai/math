module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces.W.Energy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraMove
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSmoothGlue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Wave estimates: propagation and occupancy

See also the manuscript's chapter Mf.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces.W

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith Ultra.Grow

open MeasureTheory _root_.Set Micro Cyl Gauge Ultra Zoom
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open _root_.Filter Topology
local notation "X" => V 4
local notation "I" => Fin 4
local notation "M" => Mat 4 4

open Metric
open scoped RealInnerProductSpace
local notation "μ(" K ")" => volume.restrict K

local notation "O" => AllJetAt subp

/-!
## Wave estimate: Hamilton motion

Short-time Hamilton vector field flow in spacetime phase space,
including jet estimates. Then an abstract transport argument,
leading to the reductions `Source.correlate` and `Source.localize`.
-/

section
open scoped Ultra.JGrow

abbrev B := X × X

/-- Real principal symbol. -/
def p (a : Coeff) (b : B) := bil (a b.1) b.2 b.2

abbrev ex (i : I) : B := (ei i, 0)
abbrev ev (i : I) : B := (0, ei i)

def H (a : Coeff) (b : B) : B :=
  (fun i => fderiv ℝ (p a) b (ev i), fun i => -fderiv ℝ (p a) b (ex i))

section

variable {a : Coeff}

lemma p_cd {n : ℕ∞ω} (ha : ContDiff ℝ n a) : ContDiff ℝ n (p a) :=
  (ha.comp contDiff_fst).bil contDiff_snd contDiff_snd

lemma H_cd (ha : ContDiff ℝ 2 a) : ContDiff ℝ 1 (H a) :=
  let h := (p_cd ha).fderiv_right (m := 1) le_rfl
  (contDiff_pi.mpr fun _ => h.clm_apply contDiff_const).prodMk
    (contDiff_pi.mpr fun _ => (h.clm_apply contDiff_const).neg)

lemma p_deriv {b : B} (ha : DifferentiableAt ℝ a b.1) (c : B) :
    fderiv ℝ (p a) b c =
      bil (fderiv ℝ a b.1 c.1) b.2 b.2 + bil (a b.1) c.2 b.2 + bil (a b.1) b.2 c.2 := by
  refine (fderiv_bil (ha.comp b differentiableAt_fst) differentiableAt_snd differentiableAt_snd c).trans ?_
  rw [fderiv_snd, fderiv_comp b ha differentiableAt_fst, fderiv_fst]
  rfl

lemma H_fst {b : B} (ha : DifferentiableAt ℝ a b.1) (hs : (a b.1).IsSymm) :
    (H a b).1 = (2:ℝ) • (a b.1 *ᵥ b.2) := by
  ext i
  change fderiv ℝ (p a) b (ev i) = 2 * _
  rw [p_deriv ha, bil_comm hs b.2]
  simp [bil, ei, two_mul]

lemma H_snd {b : B} (ha : DifferentiableAt ℝ a b.1) (i : I) :
    (H a b).2 i = -bil (pd i a b.1) b.2 b.2 := by
  simp [H,p_deriv ha,ex,pd,bil_zero_left,bil_zero_right,ei]

lemma coords_X (v : X) : ∑ i, v i • ei i = v := by
  ext
  simp [ei, Pi.single_apply]

lemma coords_B (v : B) : ∑ i, (v.1 i • ex i + v.2 i • ev i) = v :=
  Prod.ext (by simp [Prod.fst_sum, ex, ev, coords_X]) (by simp [Prod.snd_sum, ex, ev, coords_X])

lemma along {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : B → E) (a : Coeff) (b : B) :
    fderiv ℝ f b (H a b) =
      ∑ i, ((H a b).1 i • fderiv ℝ f b (ex i) + (H a b).2 i • fderiv ℝ f b (ev i)) := by
  conv => lhs; rw [← coords_B (H a b)]
  simp only [map_sum, map_add, map_smul]

lemma p_ann (a : Coeff) (b : B) : fderiv ℝ (p a) b (H a b) = 0 := by
  rw [along]
  simp [H, mul_comm]

lemma div_zero (ha : ContDiff ℝ 2 a) (b : B) (i : I) :
    fderiv ℝ (fun x => (H a x).1 i) b (ex i) +
      fderiv ℝ (fun x => (H a x).2 i) b (ev i) = 0 := by
  have h := p_cd ha
  have hd := (h.fderiv_right (m := 1) le_rfl).differentiable_one b
  simp [H, fderiv_clm_apply hd (differentiableAt_const _), ← sub_eq_add_neg, sub_eq_zero]
  exact h.contDiffAt.isSymmSndFDerivAt (by simp) _ _

end

abbrev evol (a : Coeff) := ode univ (H a ∘ Prod.snd)

def F (a : Coeff) (t : ℝ) (b : B) := (evol a).flow 0 b t

lemma F_zero (a : Coeff) (b : B) : F a 0 b = b :=
  (evol a).flow_self 0 b

structure Live (a : Coeff) (t : ℝ) (b : B) : Prop where
  cd : ContDiff ℝ 2 a
  life : t ∈ (evol a).life 0 b

section

variable {a : Coeff} {t s : ℝ} {b : B}

lemma evol_good (ha : ContDiff ℝ 2 a) : (evol a).Good :=
  ode_good_of_contDiff isOpen_univ ((H_cd ha).comp contDiff_snd)

namespace Live

lemma good (h : Live a t b) : (evol a).Good := evol_good h.cd

lemma zero (ha : ContDiff ℝ 2 a) (b : B) : Live a 0 b :=
  ⟨ha, (evol_good ha).lives_refl trivial⟩

lemma shorten (h : Live a t b) (hs : s ∈ uIcc 0 t) : Live a s b :=
  ⟨h.cd, h.good.uIcc_life h.life hs⟩

lemma deriv (h : Live a t b) : HasDerivAt (fun u => F a u b) (H a (F a t b)) t :=
  h.good.hasDerivAt h.life

lemma F_cd (h : Live a t b) : ContDiffAt ℝ 1 (fun z => F a z.1 z.2) (t,b) :=
  (h.good.contDiffAt_flowMap h.life le_rfl (by decide)
    (fun _ _ => ((H_cd h.cd).comp contDiff_snd).contDiffAt)).comp
      (f := fun z => ((0:ℝ), z.2,z.1)) (t,b) (by fun_prop)

lemma conserve (h : Live a t b) : p a (F a t b) = p a b := by
  have hd (u) (hu : u ∈ uIcc 0 t) : HasDerivAt (fun s => p a (F a s b)) 0 u := by
    rw [← p_ann a (F a u b)]
    exact ((p_cd h.cd).differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt _ (h.shorten hu).deriv
  simpa [F_zero, sub_eq_zero] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by exact intervalIntegrable_const)).symm

lemma shift {v} (h : Live a v b) (k : Live a (t+v) b) :
    F a t (F a v b) = F a (t+v) b := by
  have sol : (evol a).Sol (fun u => F a (u+v) b) (uIcc 0 t) := by
    intro u hu
    have hl : Live a (u+v) b :=
      ⟨h.cd, (h.good.isPreconnected_life 0 b).ordConnected.uIcc_subset h.life k.life
        (by simpa [mem_uIcc] using (show u + v ∈ uIcc (0+v) (t+v) by simpa only [mem_uIcc,
          add_le_add_iff_right] using hu))⟩
    refine ⟨trivial, ?_⟩
    simpa only [one_smul, Function.comp_def] using
      (hl.deriv.scomp (h := fun s => s+v) u ((hasDerivAt_id' u).add_const v)).hasDerivWithinAt
  simpa [F] using h.good.eq_of_sol isPreconnected_uIcc sol left_mem_uIcc right_mem_uIcc

end Live
end

/-! ## Short motions -/

variable [Zoom]

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u v : Hy (E → X)} {a : Hy (E → M)} {R S T : Hy ℝ} {z : Hy E}

lemma dot_o (hu : O R u z) (hv : O S v z) :
    O (R*S) (fun x => u x ⬝ᵥ v x) z :=
  AllJetAt.bilinear isBoundedBilinearMap_dotProduct.toContinuousLinearMap hu hv

lemma mv_o (ha : O R a z) (hv : O S v z) :
    O (R*S) (fun x => a x *ᵥ v x) z :=
  AllJetAt.bilinear isBoundedBilinearMap_matrix_mulVec.toContinuousLinearMap ha hv

lemma bil_o (ha : O R a z) (hu : O S u z) (hv : O T v z) :
    O (R*S*T) (fun x => bil (a x) (u x) (v x)) z :=
  (dot_o hu (mv_o ha hv)).mono (by ugrow [])

end

variable {a : Hy Coeff} {t : Hy ℝ} {b : Hy B}

lemma p_o (ha : Macro a) (hb : ‖b‖ ≲[subp] 1) : O 1 (p a) b :=
  let h := AllJetAt.id hb
  (bil_o (h.fst.comp_left (ha.jet b.1)) h.snd h.snd).mono (by ugrow [])

lemma H_o (ha : Macro a) (hb : ‖b‖ ≲[subp] 1) : O 1 (H a) b := by
  have h := (p_o ha hb).fderiv
  unfold H
  apply AllJetAt.prodMk <;> apply AllJetAt.pi <;> intro i <;> jgrow [h]

lemma leg_zero (ha : Macro a) (b : Hy B) :
    Move.Leg subp univ (H a ∘ Prod.snd) 0 b 0 := by
  refine Move.Leg.of_exp ((ha.cd 2).mono evol_good)
    ((ha.cd 2).mono fun h => (Live.zero h _).life) (by ugrow []) ?_ ?_
  · exact (ha.cd 2).mono fun h _ _ => ((H_cd h).comp contDiff_snd).contDiffAt
  · intro r _
    simp only [sub_self, abs_zero, mul_zero, Real.exp_zero]
    exact .refl _

structure Motion (a : Hy Coeff) (t : Hy ℝ) (b : Hy B) : Prop where
  live : Ev (Live a t b)
  o : O 1 (fun z => F a z.1 z.2) (t,b)
  shift : ‖F a t b - b‖ ≲[subp] t

lemma move (ha : Macro a) (ht : t ≺[subp] 1) (hb : ‖b‖ ≲[subp] 1) :
    Motion a t b := by
  have w : ‖((0:ℝ),b,t) - (0,b,0)‖ ≲[subp] t := by
    simp only [Prod.mk_sub_mk, sub_self, sub_zero]; vgrow []
  obtain ⟨hl, hs, h⟩ := (leg_zero ha b).perturb_all (by
    intro r hr y hy
    have hz : Ev (r = 0) := hr.mono (by simp)
    have e : Ev ((r, (evol a).flow 0 b r) = (0,b)) :=
      hz.mono fun h => by rw [h, Evolution.flow_self]
    have u : ‖y‖ ≲[subp] 1 := by vgrow! [hy,e,hb]
    exact ⟨.of_forall trivial, (AllJetAt.id u).snd.comp_left
      (H_o ha (AllJetAt.id u).snd.val)⟩) (show ‖((0:ℝ),b,t) - (0,b,0)‖ ≺[subp] 1 by ugrow [w,ht])
  simp only [Evolution.flow_self] at hs
  refine ⟨(hl.and (ha.cd 2)).mono (fun hh => ⟨hh.2,hh.1⟩), ?_, hs.trans w⟩
  have k : O 1 (fun z => ((0:ℝ),z.2,z.1)) (t,b) := by
    jgrow [show ‖(t,b)‖ ≲[subp] 1 by vgrow [ht,hb]]
  exact ((k.comp_left h).add (.const hb)).congr (.of_forall (.of_forall fun _ =>
    (sub_add_cancel _ _).symm))

section

variable {E G D : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {f : Hy (E → G)} {R : Hy ℝ}

lemma taylor_o {z : Hy D} {u v : Hy (D → E)}
    (hu : O 1 u z) (hv : O 1 v z) (hd : O R (fun y => u y - v y) z)
    (h : ∀ w : Hy E, Ev (w ∈ segment ℝ (u z) (v z)) → O 1 f w) :
    O (R^2)
      (fun y => f (u y) - f (v y) - fderiv ℝ f (v y) (u y - v y)) z := by
  have d : O R (fun y => (u y, v y) - (v y,v y)) z := by
    simp only [Prod.mk_sub_mk, sub_self]; exact hd.prodMk .zero
  have c := d.comp_sub (h := chord f) (B := 1) (hu.prodMk hv) (hv.prodMk hv) (by
    intro p hp
    apply AllJetAt.chord (x := p.1) (y := p.2)
    intro w hw
    refine h w ((hp.and hw).mono ?_)
    rintro _ ⟨hp,hw⟩
    have k := convex_segment (𝕜 := ℝ) (u z) (v z)
    have n := (k.prod k).segment_subset (x := (u z,v z))
      ⟨left_mem_segment .., right_mem_segment ..⟩
      ⟨right_mem_segment .., right_mem_segment ..⟩ hp
    exact k.segment_subset n.1 n.2 hw)
  refine ((c.clm_apply hd).mono (by ugrow [])).congr ?_
  have hc : Ev (∀ w ∈ segment ℝ (u z) (v z), ContDiffAt ℝ 1 f w) :=
    ev_forall.mpr fun w => ev_imp.mpr fun hw => (h w hw 1).cd
  filter_upwards [hc, ((hu.prodMk hv) 0).cd] with i hc c
  refine (c.continuousAt.eventually (eventually_chord_apply_sub hc)).mono ?_
  intro y e
  dsimp only at e ⊢
  rw [chord_diag, sub_apply, e]

variable {x y w : Hy E}

lemma seg_bd (hx : ‖x‖ ≲[subp] R) (hy : ‖y‖ ≲[subp] R)
    (hw : Ev (w ∈ segment ℝ x y)) : ‖w‖ ≲[subp] R := by
  have h : Ev (‖w‖ ≤ max ‖x‖ ‖y‖) := by
    filter_upwards [hw] with i h
    simpa using (convex_closedBall (0:E) (max ‖x‖ ‖y‖)).segment_subset
      (x := x) (y := y) (by simp) (by simp) h
  vgrow [show Ev (‖w‖ ≤ ‖x‖ + ‖y‖) from h.mono fun e => e.trans (max_le
    (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))),hx,hy]

lemma seg_lip (h : ∀ w : Hy E, Ev (w ∈ segment ℝ x y) → O R f w) :
    ‖f x - f y‖ ≲[subp] R * ‖x-y‖ := by
  have hc : Ev (∀ w ∈ segment ℝ x y, ContDiffAt ℝ 1 f w) :=
    ev_forall.mpr fun w => ev_imp.mpr fun hw => (h w hw 1).cd
  vgrow [(AllJetAt.chord h).val, hc.mono chord_apply_sub]

end

lemma F_o (ha : Macro a) (ht : t ≺[subp] 1) (hb : ‖b‖ ≲[subp] 1) :
    O 1 (F a t) b := by
  have h : O 1 (fun z => (t,z)) b := by jgrow [ht,hb]
  exact h.comp_left (move ha ht hb).o

lemma F_lip {c : Hy B} (ha : Macro a) (ht : t ≺[subp] 1)
    (hb : ‖b‖ ≲[subp] 1) (hc : ‖c‖ ≲[subp] 1) :
    ‖F a t b - F a t c‖ ≲[subp] ‖b-c‖ :=
  (seg_lip fun _ hw => F_o ha ht (seg_bd hb hc hw)).trans (by ugrow [])

omit [Zoom] in
lemma F_base {a : Coeff} (ha : ContDiff ℝ 2 a) (t : ℝ) (b : B) :
    fderiv ℝ (fun z => F a z.1 z.2) (0,b) ((t,b)-(0,b)) = t • H a b := by
  rw [show (t,b)-(0,b) = t • ((1:ℝ),(0:B)) by simp, map_smul]
  have h := Live.zero ha b
  rw [((h.F_cd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq _
    ((hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 b)) rfl).unique h.deriv, F_zero]

lemma F_taylor (ha : Macro a) (ht : t ≺[subp] 1) (hb : ‖b‖ ≲[subp] 1) :
    O (t^2) (fun z => F a t z - z - t • H a z) b := by
  have l : O 1 (fun z => (t,z)) b := by jgrow [ht,hb]
  have r : O 1 (fun z => ((0:ℝ),z)) b := by jgrow [hb]
  refine (taylor_o (f := fun z => F a z.1 z.2) l r ?_ ?_).congr ?_
  · simp only [Prod.mk_sub_mk, sub_self, sub_zero]
    exact .const (by vgrow [])
  · intro w hw
    have e : Ev (w.1 ∈ segment ℝ t 0) := hw.mono (by
      rintro _ ⟨x,y,hx,hy,h,e⟩; exact ⟨x,y,hx,hy,h,congrArg Prod.fst e⟩)
    have d : ‖w.1‖ ≲[subp] t := seg_bd (by ugrow []) (by ugrow []) e
    exact (move ha (by ugrow [d,ht]) (by vgrow [seg_bd l.val r.val hw])).o
  · exact (ha.cd 2).mono fun h => .of_forall fun z => by simp only [F_base h, F_zero]

lemma F_diff (ha : Macro a) (ht : t ≺[subp] 1) (hb : ‖b‖ ≲[subp] 1) :
    O t (fun z => F a t z - z) b := by
  have h : O t (fun z => (F a t z - z - t • H a z) + t • H a z) b := by
    jgrow [F_taylor ha ht hb, H_o ha hb, ht]
  simpa only [sub_add_cancel] using h

end

/-! ## Transport operator

We describe a short-time averaging argument in a compact phase box.
For a test function `G` supported away from the boundary we write `S`
for the actions by flow with phase correction, so `∂ₜ S t = A (S t)`
for our skew operator `A`. For a primitive `u t` of `S t` we have
`A (u t) = S t - G`, hence

* `∂ₜ ⟪V,u t⟫ = ⟪V,G⟫ - ⟪A V,u t⟫`
* `∂ₜ ⟪u t,u t⟫ = 2 ⟪G,u t⟫`

These identities will reduce our problem to estimating `u` directly
(for occupancy) or estimating the correlation `⟪G,S t⟫` (for dispersion).
-/

section

def cis (s : ℝ) := Complex.exp (s * Complex.I)

def op (a : Coeff) (k : ℝ) (u : B → ℂ) (b : B) : ℂ :=
  fderiv ℝ u b (H a b) - ↑(k * p a b) * Complex.I * u b

def pair (D : Set B) (u v : B → ℂ) : ℝ :=
  ∫ b in D, ⟪u b, v b⟫

lemma cis_zero : cis 0 = 1 := by simp [cis]

lemma cis_norm (s : ℝ) : ‖cis s‖ = 1 := by simp [cis]

lemma cis_add (s t : ℝ) : cis (s+t) = cis s * cis t := by
  simp [cis, add_mul, Complex.exp_add]

lemma cis_neg (s : ℝ) : cis (-s) = starRingEnd ℂ (cis s) := by
  simp [cis, ← Complex.exp_conj]

lemma cis_cd {n : ℕ∞ω} : ContDiff ℝ n cis := (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

lemma cis_deriv (s : ℝ) : HasDerivAt cis (cis s * Complex.I) s := by
  simpa using! ((hasDerivAt_id' s).ofReal_comp.mul_const Complex.I).cexp

lemma cis_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x} (hf : DifferentiableAt ℝ f x) (y : E) :
    fderiv ℝ (fun z => cis (f z)) x y = ↑(fderiv ℝ f x y) * (cis (f x) * Complex.I) := by
  exact DFunLike.congr_fun ((cis_deriv _).hasFDerivAt.comp x hf.hasFDerivAt).fderiv y

lemma pair_symm (D : Set B) (u v : B → ℂ) : pair D u v = pair D v u :=
  integral_congr_ae (.of_forall fun _ => real_inner_comm ..)

lemma pair_self (D : Set B) (u : B → ℂ) : pair D u u = ∫ b in D, ‖u b‖^2 :=
  integral_congr_ae (.of_forall fun _ => real_inner_self_eq_norm_sq _)

lemma op_rule {u v : B → ℂ} {b} (hu : DifferentiableAt ℝ u b)
    (hv : DifferentiableAt ℝ v b) (a : Coeff) (k : ℝ) :
    fderiv ℝ (fun x => ⟪u x, v x⟫) b (H a b)
      = ⟪op a k u b, v b⟫ + ⟪u b, op a k v b⟫ := by
  rw [fderiv_inner_apply _ hu hv]
  unfold op
  rw [inner_sub_left, inner_sub_right]
  have e (s : ℝ) : ⟪↑s * Complex.I * u b, v b⟫ + ⟪u b, ↑s * Complex.I * v b⟫ = 0 := by
    simp [Complex.inner]; rarith
  rarith [e (k * p a b)]

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def COne {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (D : Set E) (f : E → G) : Prop :=
  ∀ x ∈ D, ContDiffAt ℝ 1 f x

def Edge {G : Type} [Zero G] (D : Set E) (f : E → G) : Prop :=
  ∀ x ∈ frontier D, ∀ᶠ y in 𝓝 x, f y = 0

section

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {D : Set E} {f : E → G}

lemma COne.diff (h : COne D f) {x} (hx : x ∈ D) : DifferentiableAt ℝ f x :=
  (h x hx).differentiableAt one_ne_zero

lemma COne.c (h : COne D f) : ContinuousOn f D :=
  fun x hx => (h x hx).continuousAt.continuousWithinAt

lemma COne.d (h : COne D f) : ContinuousOn (fderiv ℝ f) D :=
  fun x hx => ((h x hx).fderiv_right (m := 0) le_rfl).continuousAt.continuousWithinAt

end

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  {μ : Measure E} [μ.IsAddHaarMeasure] {D : Set E} {f : E → 𝕜}

lemma edge_ibp (hD : IsCompact D) (hf : COne D f) (he : Edge D f) (v : E) :
    (∫ x in D, fderiv ℝ f x v ∂μ) = 0 := by
  let g := D.indicator f
  have e (x) (hx : x ∈ D) : g =ᶠ[𝓝 x] f := by
    by_cases hi : x ∈ interior D
    · filter_upwards [mem_interior_iff_mem_nhds.mp hi] with y hy using indicator_of_mem hy _
    · filter_upwards [he x ⟨subset_closure hx, hi⟩] with y hy
      by_cases hy' : y ∈ D <;> simp [g,hy',hy]
  have cd : ContDiff ℝ 1 g := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ D
    · exact (hf _ hx).congr_of_eventuallyEq (e x hx)
    · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq
        ((hD.isClosed.isOpen_compl.eventually_mem hx).mono fun y h => indicator_of_notMem h _)
  have s : tsupport g ⊆ D :=
    closure_minimal ((support_indicator_subset ..)) hD.isClosed
  have r := (tsupport_fderiv_apply_subset ℝ (f := g) v).trans s
  have i := cd.continuous.integrable_of_hasCompactSupport (μ := μ)
    (hD.of_isClosed_subset (isClosed_tsupport _) s)
  have j := ((cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    |>.integrable_of_hasCompactSupport (μ := μ) (hD.of_isClosed_subset (isClosed_tsupport _) r)
  rw [setIntegral_congr_fun hD.measurableSet
      (show EqOn _ (fun x => fderiv ℝ g x v) D from fun x h => by rw [← (e x h).fderiv_eq])]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ hx => not_not.mp fun hn => hx (r (subset_closure hn)))]
  simpa using! integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := μ) (f := fun _ => 1) (g := g) (v := v)
    (by simp) (by simpa using j) (by simpa using i)
    (fun _ _ => differentiableAt_const _) (fun _ _ => cd.differentiable one_ne_zero _)

end

section

variable {a : Coeff} {D : Set B} {u v : B → ℂ}

lemma COne.op_c (h : COne D u) (ha : ContDiff ℝ 2 a) (k : ℝ) :
    ContinuousOn (op a k u) D :=
  (h.d.clm_apply (H_cd ha).continuous.continuousOn).sub
    (((Complex.continuous_ofReal.comp (continuous_const.mul (p_cd ha).continuous)).mul
      continuous_const).continuousOn.mul h.c)

lemma ham_ibp (hD : IsCompact D) {f : B → ℝ}
    (ha : ContDiff ℝ 2 a) (hf : COne D f) (he : Edge D f) :
    (∫ b in D, fderiv ℝ f b (H a b)) = 0 := by
  let g (r : B → ℝ) (v b) := fderiv ℝ (fun x => f x * r x) b v
  have io {r} (hr : ContDiff ℝ 1 r) (v) :
      IntegrableOn (g r v) D ∧ ∫ b in D, g r v b = 0 := by
    have h : COne D (fun x => f x * r x) := fun x hx => (hf x hx).mul hr.contDiffAt
    let : (volume (α := B)).IsAddHaarMeasure :=
      by
        change (volume.prod volume (α := X) (β := X)).IsAddHaarMeasure
        constructor
    refine ⟨(h.d.clm_apply continuousOn_const).integrableOn_compact hD, edge_ibp hD h ?_ v⟩
    intro x hx
    filter_upwards [he x hx] with y hy using by rw [hy, zero_mul]
  let r (i : I) (x) := (H a x).1 i
  let s (i : I) (x) := (H a x).2 i
  have hr i : ContDiff ℝ 1 (r i) := contDiff_pi.mp (H_cd ha).fst i
  have hs i : ContDiff ℝ 1 (s i) := contDiff_pi.mp (H_cd ha).snd i
  have e : EqOn (fun b => fderiv ℝ f b (H a b))
      (fun b => ∑ i, (g (r i) (ex i) b + g (s i) (ev i) b)) D := by
    intro b hb
    dsimp only
    rw [along]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [g]
    rw [fderiv_fun_mul (hf.diff hb) ((hr i).differentiable_one _),
      fderiv_fun_mul (hf.diff hb) ((hs i).differentiable_one _)]
    simp [r,s]
    rarith [congrArg (f b * ·) (div_zero ha b i)]
  rw [setIntegral_congr_fun hD.measurableSet e, integral_finsetSum]
  swap
  · exact fun i _ => ((io (hr i) _).1.add (io (hs i) _).1)
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_add (io (hr i) _).1 (io (hs i) _).1,
    (io (hr i) _).2, (io (hs i) _).2, add_zero]

lemma op_skew (hD : IsCompact D) (ha : ContDiff ℝ 2 a) (k : ℝ)
    (hu : COne D u) (hv : COne D v) (he : Edge D v) :
    pair D u (op a k v) + pair D (op a k u) v = 0 := by
  have cd : COne D (fun b => ⟪u b, v b⟫) :=
    fun b h => (hu b h).inner _ (hv b h)
  unfold pair
  rw [add_comm, ← integral_add
    (((hu.op_c ha k).inner hv.c).integrableOn_compact hD)
    ((hu.c.inner (hv.op_c ha k)).integrableOn_compact hD)]
  refine Eq.trans ?_ (ham_ibp hD ha cd ?_)
  · exact setIntegral_congr_fun hD.measurableSet fun b x =>
      (op_rule (hu.diff x) (hv.diff x) a k).symm
  · intro b x
    filter_upwards [he b x] with y hy using by rw [hy, inner_zero_right]

end

lemma op_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    (a : Coeff) (k : ℝ) {D : Set E} (hD : IsCompact D)
    {f : E → B → ℂ} {b : B}
    (hf : ∀ x ∈ D, ContDiffAt ℝ 1 (fun z => f z.1 z.2) (x,b)) :
    ContinuousOn (fun x => op a k (f x) b) D ∧
    op a k (fun y => ∫ x in D, f x y ∂μ) b = ∫ x in D, op a k (f x) b ∂μ := by
  have d : ContinuousOn (fun x => fderiv ℝ (f x) b) D := fun x hx =>
    (ContDiffAt.fderiv (f := f) (m := 0) (g := fun _ => b) (hf x hx)
      contDiffAt_const le_rfl).continuousAt.continuousWithinAt
  have c : ContinuousOn (fun x => f x b) D := fun x hx =>
    ((hf x hx).continuousAt.comp (f := fun y => (y,b)) (by fun_prop)).continuousWithinAt
  have u := d.clm_apply (continuousOn_const (c := H a b))
  have v := (continuousOn_const (c := ↑(k * p a b) * Complex.I)).mul c
  refine ⟨u.sub v, ?_⟩
  unfold op
  rw [(hasFDerivAt_setIntegral_compact hD (f := fun y x => f x y)
    (fun x hx => (hf x hx).comp (f := fun z => (z.2,z.1)) (b,x) (by fun_prop))).fderiv,
    ContinuousLinearMap.integral_apply (d.integrableOn_compact hD), ← integral_const_mul]
  exact (integral_sub (u.integrableOn_compact hD) (v.integrableOn_compact hD)).symm

def adv (a : Coeff) (k : ℝ) (G : B → ℂ) (t : ℝ) (b : B) : ℂ :=
  cis (-k * t * p a b) * G (F a t b)

def acc (a : Coeff) (k : ℝ) (G : B → ℂ) (t : ℝ) (b : B) : ℂ :=
  ∫ s in (0:ℝ)..t, adv a k G s b

lemma adv_zero (a : Coeff) (k : ℝ) (G : B → ℂ) (b : B) :
    adv a k G 0 b = G b := by simp [adv,cis_zero,F_zero]

lemma acc_zero (a : Coeff) (k : ℝ) (G : B → ℂ) :
    acc a k G 0 = fun _ => 0 := by ext; simp [acc]

section

variable {a : Coeff} {t : ℝ} {b : B} {G : B → ℂ}

lemma Live.adv_cd (h : Live a t b) (k : ℝ) (hg : ContDiff ℝ 1 G) :
    ContDiffAt ℝ 1 (fun z => adv a k G z.1 z.2) (t,b) :=
  (cis_cd.contDiffAt.comp _ ((contDiffAt_const.mul contDiffAt_fst).mul
    ((((p_cd h.cd).of_le (by decide)).comp contDiff_snd).contDiffAt))).mul
    (hg.contDiffAt.comp _ h.F_cd)

lemma Live.adv_time (h : Live a t b) (k : ℝ) (hg : ContDiff ℝ 1 G) :
    HasDerivAt (fun s => adv a k G s b) (op a k (adv a k G t) b) t := by
  let v := adv a k G t
  have hd : DifferentiableAt ℝ v b :=
    ((h.adv_cd k hg).differentiableAt one_ne_zero).comp (f := fun x => (t,x)) b (by fun_prop)
  let z (s : ℝ) := s-t
  have hz : z t = 0 := sub_self _
  have dz : HasDerivAt z 1 t := (hasDerivAt_id' _).sub_const _
  have h0 : Live a (z t) b := hz ▸ zero h.cd b
  have d := h0.deriv.scomp (h := z) t dz
  rw [one_smul,hz,F_zero] at d
  have e := hd.hasFDerivAt.comp_hasDerivAt_of_eq _ d (by simp [hz,F_zero])
  have m := ((cis_deriv _).scomp t ((dz.const_mul (-k)).mul_const (p a b))).mul e
  simp only [hz,F_zero,mul_zero,zero_mul,cis_zero,one_mul,mul_one,Function.comp_apply] at m
  rw [neg_mul, neg_smul, neg_mul, add_comm, ← sub_eq_add_neg] at m
  refine m.congr_of_eventuallyEq ?_
  filter_upwards [h.good.isOpen_life 0 b |>.eventually_mem h.life,
    dz.continuousAt.eventually ((h.good.isOpen_life 0 b).eventually_mem h0.life)] with s hs hs0
  have e : t+z s = s := add_sub_cancel _ _
  have l : Live a (z s) b := ⟨h.cd,hs0⟩
  simp only [Pi.mul_apply,Function.comp_apply,v,adv]
  rw [l.conserve,l.shift ⟨h.cd,e.symm ▸ hs⟩,← mul_assoc,← cis_add,
    show -k*z s*p a b + -k*t*p a b = -k*(t+z s)*p a b by rarith, e]

lemma Live.op_acc (h : Live a t b) (k : ℝ) (hg : ContDiff ℝ 1 G) (ht : 0 ≤ t) :
    op a k (acc a k G t) b = adv a k G t b - G b := by
  have q := op_integral (μ := volume) a k (D := Icc 0 t) isCompact_Icc
    (f := adv a k G) fun s hs => (h.shorten (show s ∈ uIcc 0 t by rwa [uIcc_of_le ht])).adv_cd k hg
  unfold acc
  simp_rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
  rw [q.2, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => (h.shorten hs).adv_time k hg)
      (q.1.intervalIntegrable_of_Icc ht), adv_zero]

lemma Live.acc_time (h : Live a t b) (k : ℝ) (hg : ContDiff ℝ 1 G) :
    HasDerivAt (fun s => acc a k G s b) (adv a k G t b) t := by
  have c : ContinuousOn (fun s => adv a k G s b) (uIcc 0 t) :=
    fun s hs => ((h.shorten hs).adv_time k hg).continuousAt.continuousWithinAt
  refine intervalIntegral.integral_hasDerivAt_right c.intervalIntegrable
    (ContinuousAt.stronglyMeasurableAtFilter (h.good.isOpen_life 0 b) ?_ _ h.life)
    (h.adv_time k hg).continuousAt
  exact fun s hs => (Live.adv_time ⟨h.cd,hs⟩ k hg).continuousAt

lemma Live.acc_cd (h : Live a t b) (k : ℝ) (hg : ContDiff ℝ 1 G) :
    ContDiffAt ℝ 1 (fun z => acc a k G z.1 z.2) (t,b) := by
  have e (s : ℝ) (y) : acc a k G s y =
      s • ∫ r in Icc (0:ℝ) 1, adv a k G (s*r) y := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simpa [acc] using (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
      (fun u => adv a k G u y) s).symm
  simp_rw [e]
  refine contDiffAt_fst.smul
    (contDiffAt_setIntegral_compact isCompact_Icc ?_ (by decide))
  intro r hr
  have hm : t*r ∈ uIcc 0 t := by
    rcases hr with ⟨p,q⟩
    rw [mem_uIcc]; rcases le_total 0 t with l|l
    · left; exact ⟨mul_nonneg l p, mul_le_of_le_one_right l q⟩
    · right; exact ⟨by simpa using mul_le_mul_of_nonpos_left q l,
        mul_nonpos_of_nonpos_of_nonneg l p⟩
  exact ((h.shorten hm).adv_cd k hg).comp (f := fun z => (z.1.1*z.2,z.1.2)) ((t,b),r) (by fun_prop)

end

/-- Short forward time, within which a transported test remains away from
the phase boundary. -/
structure Run (D : Set B) (a : Coeff) (t : ℝ) (G : B → ℂ) : Prop where
  time : 0 ≤ t
  compact : IsCompact D
  cd : ContDiff ℝ 2 a
  test : ContDiff ℝ 1 G
  live (b) : b ∈ D → Live a t b
  guard (b) : b ∈ frontier D → ∀ᶠ y in 𝓝 b, ∀ s ∈ Icc 0 t, G (F a s y) = 0

namespace Run

variable {D : Set B} {a : Coeff} {t : ℝ} {V G : B → ℂ}

lemma shorten (h : Run D a t G) {s : ℝ} (hs : s ∈ Icc 0 t) : Run D a s G :=
  ⟨hs.1, h.compact, h.cd, h.test, fun b hb =>
    (h.live b hb).shorten (by rwa [uIcc_of_le h.time]),
    fun b hb => (h.guard b hb).mono fun _ hy v hv => hy v ⟨hv.1,hv.2.trans hs.2⟩⟩

lemma adv_c (h : Run D a t G) (k : ℝ) : COne D (adv a k G t) :=
  fun b hb => ((h.live b hb).adv_cd k h.test).comp (f := fun x => (t,x)) b (by fun_prop)

lemma acc_c (h : Run D a t G) (k : ℝ) : COne D (acc a k G t) :=
  fun b hb => ((h.live b hb).acc_cd k h.test).comp (f := fun x => (t,x)) b (by fun_prop)

lemma acc_edge (h : Run D a t G) (k : ℝ) : Edge D (acc a k G t) := by
  intro b hb
  filter_upwards [h.guard b hb] with y hy
  unfold acc
  rw [intervalIntegral.integral_of_le h.time]
  exact (setIntegral_congr_fun measurableSet_Ioc (g := fun _ => 0) fun s hs =>
    by simp [adv,hy s (Ioc_subset_Icc_self hs)]).trans (integral_zero ..)

lemma corr_d (h : Run D a t G) (hv : COne D V) (k : ℝ) :
    HasDerivAt (fun s => pair D V (acc a k G s)) (pair D V (adv a k G t)) t := by
  have r (b) (hb : b ∈ D) : deriv (fun s => ⟪V b, acc a k G s b⟫) t =
      ⟪V b, adv a k G t b⟫ := by
    simpa using ((hasDerivAt_const t (V b)).inner ℝ ((h.live b hb).acc_time k h.test)).deriv
  unfold pair
  rw [← setIntegral_congr_fun h.compact.measurableSet r]
  exact hasDerivAt_setIntegral_compact h.compact fun b hb =>
    ((hv b hb).comp (t,b) contDiffAt_snd).inner ℝ ((h.live b hb).acc_cd k h.test)

lemma identity (h : Run D a t G) (hv : COne D V) (k : ℝ) :
    pair D V G = pair D V (adv a k G t) + pair D (op a k V) (acc a k G t) := by
  have e : pair D V (op a k (acc a k G t)) =
      pair D V (adv a k G t) - pair D V G := by
    unfold pair
    rw [← integral_sub ((hv.c.inner (h.adv_c k).c).integrableOn_compact h.compact)
      ((hv.c.inner h.test.continuous.continuousOn).integrableOn_compact h.compact)]
    refine setIntegral_congr_fun h.compact.measurableSet ?_
    intro b hb
    simp only [(h.live b hb).op_acc k h.test h.time, inner_sub_right]
  rarith [e, op_skew h.compact h.cd k hv (h.acc_c k) (h.acc_edge k)]

lemma energy_d (h : Run D a t G) (k : ℝ) :
    HasDerivAt (fun s => pair D (acc a k G s) (acc a k G s)) (2 * pair D G (acc a k G t)) t := by
  have e := h.identity (h.acc_c k) k
  have p := op_skew h.compact h.cd k (h.acc_c k) (h.acc_c k) (h.acc_edge k)
  rw [pair_symm] at p
  rw [pair_symm, e, show pair D (op a k (acc a k G t)) (acc a k G t) = 0 by rarith [p], add_zero]
  have r (b) (hb : b ∈ D) : deriv (fun s => ⟪acc a k G s b, acc a k G s b⟫) t =
      2 * ⟪acc a k G t b, adv a k G t b⟫ := by
    have d := (h.live b hb).acc_time k h.test
    rw [(d.inner ℝ d).deriv, real_inner_comm, two_mul]
  unfold pair
  rw [← integral_const_mul, ← setIntegral_congr_fun h.compact.measurableSet r]
  exact hasDerivAt_setIntegral_compact h.compact fun b hb =>
    let c := (h.live b hb).acc_cd k h.test
    c.inner ℝ c

lemma corr_c (h : Run D a t G) (hv : COne D V) (k : ℝ) :
    ContinuousAt (fun s => pair D V (adv a k G s)) t :=
  (contDiffAt_setIntegral_compact h.compact
    (f := fun s b => ⟪V b, adv a k G s b⟫)
    (fun b hb => ((hv b hb).comp (t,b) contDiffAt_snd).inner ℝ
      ((h.live b hb).adv_cd k h.test)) (by decide)).continuousAt

lemma corr (h : Run D a t G) (hv : COne D V) (k : ℝ) :
    pair D V (acc a k G t) = ∫ s in Icc 0 t, pair D V (adv a k G s) := by
  have c : ContinuousOn (fun s => pair D V (adv a k G s)) (Icc 0 t) :=
    fun s hs => ((h.shorten hs).corr_c hv k).continuousWithinAt
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h.time,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => (h.shorten (show s ∈ Icc 0 t by rwa [← uIcc_of_le h.time])).corr_d hv k)
      (c.intervalIntegrable_of_Icc h.time), acc_zero]
  simp [pair]

lemma mvt {f g : ℝ → ℝ} (ht : 0 ≤ t) (h : ∀ s ∈ Icc 0 t, HasDerivAt f (g s) s)
    (hz : f 0 = 0) : ∃ s ∈ Icc 0 t, f t = t * g s := by
  rcases ht.eq_or_lt with rfl|ht
  · exact ⟨0, ⟨le_rfl,le_rfl⟩, by rw [zero_mul,hz]⟩
  obtain ⟨s,hs,e⟩ := exists_hasDerivAt_eq_slope f g ht
    (fun s x => (h s x).continuousAt.continuousWithinAt)
    (fun s x => h s (Ioo_subset_Icc_self x))
  rw [hz, sub_zero, sub_zero] at e
  exact ⟨s,Ioo_subset_Icc_self hs, by rw [e,mul_div_cancel₀ _ ht.ne']⟩

lemma energy (h : Run D a t G) (k : ℝ) :
    ∃ s ∈ Icc 0 t, pair D (acc a k G t) (acc a k G t) = t * (2 * pair D G (acc a k G s)) :=
  mvt h.time (fun s hs => (h.shorten hs).energy_d k) (by simp [acc_zero,pair])

lemma transfer (h : Run D a t G) (hv : COne D V) (k : ℝ) :
    ∃ s ∈ Icc 0 t,
      t * pair D V G = pair D V (acc a k G t) + t * pair D (op a k V) (acc a k G s) := by
  obtain ⟨s,hs,e⟩ := mvt h.time (fun s hs => (h.shorten hs).corr_d hv k)
    (by simp [acc_zero,pair])
  exact ⟨s,hs,by rw [(h.shorten hs).identity hv k, mul_add, e]⟩

end Run

/-! ## Reduction to test integrals -/

abbrev box (r : ℝ) := room 3 ×ˢ room (r+2)
abbrev core (r : ℝ) := room (5/2) ×ˢ room (r+1)

lemma box_compact (r) : IsCompact (box r) :=
  (isCompact_closedBall ..).prod (isCompact_closedBall ..)

lemma box_clear {r} {b c : B} (hb : b ∈ frontier (box r)) (hc : c ∈ core r)
    (h : dist c b < 1/2) : False := by
  rw [dist_comm, Prod.dist_eq, max_lt_iff] at h
  have h1 : b.1 ∈ ball 0 3 :=
    (dist_triangle ..).trans_lt ((add_lt_add_of_lt_of_le h.1 hc.1).trans_le (by norm_num))
  have h2 : b.2 ∈ ball 0 (r+2) :=
    (dist_triangle ..).trans_lt ((add_lt_add_of_lt_of_le h.2 hc.2).trans_le (by rarith))
  exact hb.2 ((isOpen_ball.prod isOpen_ball).subset_interior_iff.mpr
    (prod_mono ball_subset_closedBall ball_subset_closedBall) ⟨h1,h2⟩)

structure Test (r : ℝ) (G : Hy (B → ℂ)) : Prop where
  cd : Ev (ContDiff ℝ 1 G)
  sub : Ev (Function.support G ⊆ core r)

variable [Zoom]

structure Short (t : Hy ℝ) : Prop where
  nn : Ev (0 ≤ t)
  tiny : t ≺[subp] 1

variable {r : ℝ} {a : Hy Coeff} {t : Hy ℝ} {V G : Hy (B → ℂ)}

lemma Short.cut (h : Short t) {s : Hy ℝ} (e : Ev (s ∈ Icc 0 t)) : Short s :=
  ⟨e.mono And.left, by ugrow [h.tiny,e.mono And.left,e.mono And.right]⟩

lemma squeeze {x y : Hy ℝ} (h : ∀ δ : Hy ℝ, Short δ → δ*x ≲[subp] y) :
    x ≲[subp] y := by
  apply squeeze_l
  intro l p t
  ugrow [h l ⟨p.mono le_of_lt,t⟩,t]

lemma compact_bd {E : Type} [NormedAddCommGroup E] {D : Set E} (hD : IsCompact D)
    {x : Hy E} (hx : Ev (x ∈ D)) : ‖x‖ ≲[subp] 1 := by
  obtain ⟨C,h⟩ := hD.exists_bound_of_continuousOn continuousOn_id
  vgrow [show Ev (‖x‖ ≤ C) from hx.mono (fun e => h _ e)]

lemma move_all (ha : Macro a) (ht : Short t) {D : Set B} (hD : IsCompact D) :
    Ev (∀ b ∈ D, Live a t b) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun h => (move ha ht.tiny (compact_bd hD h)).live

lemma Test.run (h : Test r G) (ha : Macro a) (ht : Short t) :
    Ev (Run (box r) a t G) := by
  have shift : Ev (∀ b ∈ box r, ∀ y : B, dist y b < 1/4 →
      ∀ s ∈ Icc 0 t, dist (F a s y) y < 1/4) := by
    refine ev_forall.mpr fun b => ev_imp.mpr fun hb => ev_forall.mpr fun y =>
      ev_imp.mpr fun hy => ev_forall.mpr fun s => ev_imp.mpr fun hs => ?_
    have bd : ‖y‖ ≲[subp] 1 := by vgrow! [compact_bd (box_compact _) hb,hy]
    have tiny := (ht.cut hs).tiny
    vgrow [tiny,(move ha tiny bd).shift]
  filter_upwards [shift,h.cd,h.sub,ht.nn,ha.cd 2,move_all ha ht (box_compact r)] with
    _ hs hc hg ht hd hl
  refine ⟨ht,box_compact _,hd,hc,hl,?_⟩
  intro b hb
  filter_upwards [ball_mem_nhds b (show (0:ℝ) < 1/4 by norm_num)] with y hy s hsub
  by_contra hn
  apply box_clear hb (hg hn)
  exact (dist_triangle ..).trans_lt ((add_lt_add
    (hs b ((box_compact r).isClosed.frontier_subset hb) y hy s hsub) hy).trans_le (by norm_num))

variable {k m P Q : Hy ℝ}

lemma pair_bound {D : Hy (Set B)} (hx : V ≲g[subp, L2 μ(D)] P)
    (hy : G ≲g[subp, L2 μ(D)] Q) : pair D V G ≲[subp] P*Q :=
  (hx.lcs hy (h := fun b => ⟪V b, G b⟫)
    (fun _ => .of_le (.of_forall (norm_nonneg _))
      (.of_forall (norm_inner_le_norm ..)))).lintegral_real

lemma pair_max (hx : V ≲g[subp, L1 μ(box r)] P)
    (hy : ∀ b : Hy B, Ev (b ∈ box r) → ‖G b‖ ≲[subp] Q) :
    pair (box r) V G ≲[subp] Q*P := by
  unfold pair
  refine (hx.lscaleOn (· ∈ box r)
    (.of_forall (ae_restrict_mem (box_compact r).measurableSet)) ?_).lintegral_real
  intro b hb
  vgrow [hy b hb, show Ev (‖⟪V b,G b⟫‖ ≤ ‖V b‖ * ‖G b‖) from
    .of_forall (norm_inner_le_norm ..)]

lemma box_l2 (hv : Ev (ContinuousOn V (box r)))
    (h : pair (box r) V V ≲[subp] P^2) : V ≲g[subp, L2 μ(box r)] P :=
  .lof_integral_sq (hv.mono fun g => (g.norm.pow _).integrableOn_compact (box_compact _))
    (by simpa only [pair_self] using h)

lemma acc_l2 (ha : Macro a) (hg : Test r G)
    (hc : ∀ t : Hy ℝ, Short t → pair (box r) G (acc a k G t) ≲[subp] Q^2)
    (ht : Short t) : acc a k G t ≲g[subp, L2 μ(box r)] √t * Q := by
  have h := hg.run ha ht
  obtain ⟨s,h'⟩ := ev_exists.mp (h.mono fun h => h.energy k)
  obtain ⟨hs,e⟩ := ev_and.mp h'
  apply box_l2 (h.mono fun h => (h.acc_c k).c)
  ugrow [e,ht.nn,hc s (ht.cut hs)]

/-- The estimates a wave packet transform will need to pass the
transport argument. "Cost" `P` corresponds to the atomic price. -/
structure Source (r : ℝ) (a : Hy Coeff) (k m P : Hy ℝ) (V : Hy (B → ℂ)) : Prop where
  mac : Macro a
  mk_low : Ev (1 ≤ m)
  mk_high : Ev (m ≤ k)
  cd : Ev (ContDiff ℝ 1 V)
  mass : V ≲g[subp, L2 μ(box r)] P / √(k*m)
  forced : op a k V ≲g[subp, L2 μ(box r)] P * √(m/k)
  elliptic : (fun b => (p a b) • V b) ≲g[subp, L2 μ(box r)] P / k

lemma Source.correlate (h : Source r a k m P V) (hg : Test r G)
    (hc : ∀ t : Hy ℝ, Short t → pair (box r) G (acc a k G t) ≲[subp] Q^2) :
    pair (box r) V G ≲[subp] P*Q/√k := by
  apply squeeze
  intro d hd
  have ht : Short (d/m) := ⟨by ugrow [hd.nn,h.mk_low], by ugrow [hd.tiny,h.mk_low]⟩
  obtain ⟨s,e⟩ := ev_exists.mp ((hg.run h.mac ht).and h.cd |>.mono
    fun q => q.1.transfer (V := V) (fun _ _ => q.2.contDiffAt) k)
  obtain ⟨hs,e⟩ := ev_and.mp e
  have x := pair_bound h.mass (acc_l2 h.mac hg hc ht)
  have y := pair_bound h.forced (acc_l2 h.mac hg hc (ht.cut hs))
  ugrow [x,y,e,hs.mono And.left,hs.mono And.right,h.mk_low,h.mk_high,hd.tiny]

def power (V : B → ℂ) (b : B) : ℂ := ↑⟪V b, V b⟫

omit [Zoom] in
lemma power_cd {V : B → ℂ} (h : ContDiff ℝ 1 V) : ContDiff ℝ 1 (power V) :=
  Complex.ofRealCLM.contDiff.comp (h.inner ℝ h)

omit [Zoom] in
lemma power_norm (V : B → ℂ) (b : B) : ‖power V b‖ = ‖V b‖^2 := by
  simp [power]

omit [Zoom] in
lemma op_power {V : B → ℂ} (h : ContDiff ℝ 1 V) (a : Coeff) (k : ℝ) (b : B) :
    ‖op a 0 (power V) b‖ ≤ 2 * (‖V b‖ * ‖op a k V b‖) := by
  have g := (Complex.ofRealCLM.hasFDerivAt.comp b
    ((h.inner ℝ h).differentiable_one b).hasFDerivAt).fderiv
  have e : fderiv ℝ (power V) b (H a b) =
      ↑(⟪op a k V b, V b⟫ + ⟪V b, op a k V b⟫) := by
    rw [← op_rule (h.differentiable_one b) (h.differentiable_one b)]
    exact DFunLike.congr_fun g _
  rw [real_inner_comm, ← two_mul] at e
  rw [op,e,zero_mul,Complex.ofReal_zero,zero_mul,zero_mul,sub_zero,Complex.norm_real]
  simpa [abs_mul] using (mul_le_mul_of_nonneg_left
    (norm_inner_le_norm (𝕜 := ℝ) (V b) (op a k V b)) (show (0:ℝ) ≤ 2 by norm_num))

lemma Source.localize (h : Source r a k m P V) (hg : Test r G)
    (hc : ∀ t : Hy ℝ, Short t → ∀ b : Hy B, Ev (b ∈ box r) →
      ‖acc a 0 G t b‖ ≲[subp] Q) :
    pair (box r) (power V) G ≲[subp] Q * (P^2/k) := by
  have hx : power V ≲g[subp, L1 μ(box r)] P^2/k :=
    (h.mass.lcs h.mass (h := power V) (fun _ => by
      simp only [power_norm]; ugrow [])).trans (by ugrow [h.mk_low,h.mk_high])
  have hy : op a 0 (power V) ≲g[subp, L1 μ(box r)] P^2/k := by
    refine (h.mass.lcs h.forced (h := op a 0 (power V)) ?_).trans
      (by ugrow [h.mk_low,h.mk_high])
    intro b
    vgrow [h.cd.mono (fun c => op_power c a k b)]
  apply squeeze
  intro t ht
  obtain ⟨s,e⟩ := ev_exists.mp ((hg.run h.mac ht).and h.cd |>.mono
    fun q => q.1.transfer (V := power V) (fun _ _ => (power_cd q.2).contDiffAt) 0)
  obtain ⟨hs,e⟩ := ev_and.mp e
  ugrow [e,pair_max hx (hc t ht),pair_max hy (hc s (ht.cut hs)),ht.tiny]

end

/-!
## Null ray occupancy for wave packets

Follows short phase motions close to the null cone by null rays and
applies the occupancy hypothesis.
-/

section

/-! ## Matching the Hamilton flow with rays -/

section

abbrev seg (t : ℝ) := Icc (-t) t

structure Bridge (g : Coeff) (q dq : ℝ → ℝ) (y : ℝ → Bichar.Phase) (t C : ℝ) : Prop where
  time : 0 ≤ t
  pos : 0 < C
  clock (u) : u ∈ seg t → HasDerivAt q (dq u) u
  rate (u) : u ∈ seg t → 1 ≤ C * |dq u|
  dom (u) : u ∈ seg t → (q u,y u) ∈ Bichar.domain g
  motion (u) : u ∈ seg t → HasDerivAt y (dq u • Bichar.field g (q u,y u)) u

namespace Bridge

variable {g : Coeff} {q dq : ℝ → ℝ} {y : ℝ → Bichar.Phase} {t C : ℝ}
  (h : Bridge g q dq y t C)

include h

lemma center : 0 ∈ seg t := ⟨neg_nonpos.mpr h.time,h.time⟩

lemma cont : ContinuousOn q (seg t) :=
  fun u hu => (h.clock u hu).continuousAt.continuousWithinAt

lemma lip_lt {u v} (hu : u ∈ seg t) (hv : v ∈ seg t) (hl : u < v) :
    dist v u ≤ C * dist (q v) (q u) := by
  have s : Icc u v ⊆ seg t := Icc_subset_Icc hu.1 hv.2
  obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope q dq hl (h.cont.mono s)
    (fun _ x => h.clock _ (s (Ioo_subset_Icc_self x)))
  have d := h.rate c (s (Ioo_subset_Icc_self hc))
  rw [e,abs_div,← mul_div_assoc,le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hl.ne')),
    one_mul] at d
  exact d

lemma lip {u v} (hu : u ∈ seg t) (hv : v ∈ seg t) : dist u v ≤ C * dist (q u) (q v) := by
  rcases lt_trichotomy v u with hl|rfl|hl
  · exact h.lip_lt hv hu hl
  · simp
  · rw [dist_comm,dist_comm (q u)]
    exact h.lip_lt hu hv hl

lemma inj : InjOn q (seg t) := by
  intro u hu v hv he
  have l := h.lip hu hv
  rwa [he, dist_self, mul_zero, dist_le_zero] at l

lemma lr : -t ≤ t := h.center.1.trans h.center.2

lemma image : q '' seg t = uIcc (q (-t)) (q t) := by
  have e : seg t = uIcc (-t) t := (uIcc_of_le h.lr).symm
  rw [e]
  have hc := e ▸ h.cont
  rcases h.cont.strictMonoOn_of_injOn_Icc' h.lr h.inj with hm | hm
  · exact hc.image_uIcc_of_monotoneOn (e ▸ hm.monotoneOn)
  · exact hc.image_uIcc_of_antitoneOn (e ▸ hm.antitoneOn)

lemma cover {x} (hx : C * dist x (q 0) ≤ t) : x ∈ q '' seg t := by
  have hl := h.lip (left_mem_Icc.mpr h.lr) h.center
  have hr := h.lip (right_mem_Icc.mpr h.lr) h.center
  simp only [Real.dist_eq, sub_zero, abs_neg, abs_of_nonneg h.time] at hl hr
  have l := le_of_mul_le_mul_left (hx.trans hl) h.pos
  have r := le_of_mul_le_mul_left (hx.trans hr) h.pos
  rw [Real.dist_eq,abs_le] at l r
  rw [h.image]
  have m : q 0 ∈ uIcc (q (-t)) (q t) := h.image ▸ mem_image_of_mem _ h.center
  rw [mem_uIcc] at m ⊢
  rcases m with ⟨a,b⟩ | ⟨a,b⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr a)] at l
    rw [abs_of_nonneg (sub_nonneg.mpr b)] at r
    left; exact ⟨by rarith [l.1], by rarith [r.2]⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr a)] at r
    rw [abs_of_nonneg (sub_nonneg.mpr b)] at l
    right; exact ⟨by rarith [r.1], by rarith [l.2]⟩

local notation "back" => Function.invFunOn q (seg t)

lemma rev {u} (hu : u ∈ seg t) : back (q u) = u := h.inj.leftInvOn_invFunOn hu

lemma inverse {x} (hx : x ∈ q '' seg t) : back x ∈ seg t ∧ q (back x) = x := by
  obtain ⟨u,hu,rfl⟩ := hx
  rw [h.rev hu]
  exact ⟨hu,rfl⟩

lemma lip_inv : LipschitzOnWith ⟨C,h.pos.le⟩ back (q '' seg t) := by
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun _ hx _ hy => ?_
  simpa only [(h.inverse hx).2, (h.inverse hy).2] using!
    h.lip (h.inverse hx).1 (h.inverse hy).1

lemma vol {S : Set ℝ} (hs : S ⊆ seg t) : volume.real S ≤ C * volume.real (q '' S) := by
  let L : NNReal := ⟨C,h.pos.le⟩
  have hm := (h.lip_inv.mono (image_mono hs)).hausdorffMeasure_image_le
    (show (0:ℝ) ≤ 1 by exact zero_le_one)
  rw [hausdorffMeasure_real, ENNReal.rpow_one] at hm
  have sub : S ⊆ back '' (q '' S) := fun u hu =>
    ⟨q u, mem_image_of_mem _ hu, h.rev (hs hu)⟩
  have fin : volume (q '' S) < ⊤ :=
    (measure_mono (image_mono hs)).trans_lt (isCompact_Icc.image_of_continuousOn h.cont).measure_lt_top
  have w := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := L)) fin.ne)
    ((measure_mono sub).trans hm)
  rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at w

lemma track : (Bichar.rays g).Sol (y ∘ back) (q '' seg t) := by
  intro x hx
  obtain ⟨m,e⟩ := h.inverse hx
  have d : dq (back x) ≠ 0 := by
    intro he; have := h.rate _ m; norm_num [he] at this
  have c := h.lip_inv.continuousOn x hx
  have fd := ((h.clock _ m).hasFDerivAt_equiv d).hasFDerivWithinAt (s := univ)
  have di := fd.of_local_left_inverse (c.tendsto_nhdsWithin (mapsTo_univ _ _)) hx
    (eventually_mem_nhdsWithin.mono (fun _ hx => (h.inverse hx).2))
  have r : HasDerivWithinAt back (dq (back x))⁻¹ (q '' seg t) x := by
    simpa using di.hasDerivWithinAt
  have dm := h.dom _ m
  have dt := (h.motion _ m).scomp_hasDerivWithinAt x r
  rw [e] at dm dt
  rw [inv_smul_smul₀ d] at dt
  exact ⟨dm,dt⟩

lemma visit {S : Set ℝ} (hs : S ⊆ seg t) {A : Set X}
    (hv : ∀ u ∈ S, tx (q u) (y u).1 ∈ A) :
    ∃ s r e, s ≤ r ∧ r-s = dist (q (-t)) (q t) ∧ Bichar.Lives g s e r ∧
      volume.real (q '' S) ≤ volume.real (visits A g s e r) := by
  let s := min (q (-t)) (q t)
  let r := max (q (-t)) (q t)
  have le : s ≤ r := min_le_max
  have w : q '' seg t = Icc s r := h.image
  have hc : IsPreconnected (q '' seg t) := by rw [w]; exact isPreconnected_Icc
  have sl : s ∈ q '' seg t := w.symm ▸ left_mem_Icc.mpr le
  have rr : r ∈ q '' seg t := w.symm ▸ right_mem_Icc.mpr le
  refine ⟨s,r,_,le,by rw [dist_comm]; exact max_sub_min_eq_abs ..,
    (Bichar.good g).lives_of_sol hc h.track sl rr, measureReal_mono ?_ ?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    have m := mem_image_of_mem q (hs hu)
    have e : Bichar.ray g s ((y ∘ back) s) (q u) = y (back (q u)) :=
      (Bichar.good g).eq_of_sol hc h.track sl m
    refine ⟨w ▸ m, ?_⟩
    rw [e,h.rev (hs hu)]
    exact hv u hu
  · exact (measure_mono (fun _ h => h.1) |>.trans_lt isCompact_Icc.measure_lt_top).ne

end Bridge

def proj (σ : ℝ) (b : B) : Bichar.Phase :=
  (sp b.1, sp (σ • b.2))

def qdot (a : Coeff) (b : B) : ℝ := (H a b).1 0

section

variable {g : Coeff}

lemma project {b : B} (hg : Bichar.Regular g b.1) (hd : DifferentiableAt ℝ g⁻¹ b.1)
    (hp : p g⁻¹ b = 0) {σ : ℝ} (hs : σ * qdot g⁻¹ b < 0) :
    (b.1 0, proj σ b) ∈ Bichar.domain g ∧
    proj σ (H g⁻¹ b) = qdot g⁻¹ b • Bichar.field g (b.1 0, proj σ b) := by
  let G := g b.1
  let η := sp (σ • b.2)
  have hf : (H g⁻¹ b).1 = (2:ℝ) • (G⁻¹ *ᵥ b.2) :=
    H_fst hd hg.sliced.toLorentz.inv.isSymm
  have hq : qdot g⁻¹ b = 2 * (G⁻¹ *ᵥ b.2) 0 := by rw [qdot,hf]; rfl
  have w : Bichar.Wav G (σ • b.2) := by
    constructor
    · change bil G⁻¹ b.2 b.2 = 0 at hp
      rw [bil_smul_left,bil_smul_right,hp,mul_zero,mul_zero]
    · rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      rw [hq] at hs; rarith [hs]
  have ne : η ≠ 0 := w.sp_ne hg.sliced
  have e : Bichar.wav G η = σ • b.2 := (w.eq hg.sliced).symm
  have a : 2 * Bichar.aff G η = σ * qdot g⁻¹ b := by
    rw [hq, Bichar.aff, e, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rarith
  have h1 : (H g⁻¹ b).1 = qdot g⁻¹ b • Bichar.tang G η := by
    apply smul_right_injective _ (left_ne_zero_of_mul hs.ne)
    dsimp only
    rw [smul_smul,← a,← smul_smul,← Bichar.raise_wav hg.sliced ne,e,Matrix.mulVec_smul,hf,
      smul_comm σ]
  have h2 : σ • (H g⁻¹ b).2 = qdot g⁻¹ b • Bichar.pushCov g b.1 η := by
    ext i
    rw [Pi.smul_apply,Pi.smul_apply,H_snd hd,Bichar.pushCov_apply hg ne, a,e,
      bil_smul_left,bil_smul_right,smul_eq_mul,smul_eq_mul,← mul_div_assoc,eq_div_iff hs.ne]
    change σ * -bil (pd i g⁻¹ b.1) _ _ * _ = qdot g⁻¹ b * -(_ * (_ * bil (pd i g⁻¹ b.1) _ _))
    rarith
  constructor
  · exact ⟨by simpa [proj,tx_sp] using hg,ne⟩
  · simp only [Bichar.field,proj,tx_sp]
    rw [h1,h2,sp_smul,sp_smul,Bichar.sp_tang,Bichar.sp_pushCov]
    rfl

def qpath (a : Coeff) (b : B) (u : ℝ) := (F a u b).1 0
def qprime (a : Coeff) (b : B) (u : ℝ) := qdot a (F a u b)
def liftProj (a : Coeff) (b : B) (σ u : ℝ) := proj σ (F a u b)

lemma make_bridge (hg : ∀ x, Bichar.Regular g x)
    {t} (ht : 0 ≤ t) {b : B} (hp : p g⁻¹ b = 0) {σ C : ℝ} (hc : 0 < C)
    (h : ∀ u ∈ seg t, Live g⁻¹ u b ∧ 1 ≤ C * |qprime g⁻¹ b u| ∧ σ * qprime g⁻¹ b u < 0) :
    Bridge g (qpath g⁻¹ b) (qprime g⁻¹ b) (liftProj g⁻¹ b σ) t C := by
  have p1 (u) (hu : u ∈ seg t) :=
    project (b := F g⁻¹ u b) (hg _) ((h u hu).1.cd.differentiable (by decide) _)
      ((h u hu).1.conserve.trans hp) (h u hu).2.2
  refine ⟨ht,hc,?_, fun u hu => (h u hu).2.1, fun u hu => (p1 u hu).1,?_⟩
  · intro u hu
    exact (ContinuousLinearMap.proj (R := ℝ) 0).hasFDerivAt.comp_hasDerivAt _
      (Bichar.deriv_fst (h u hu).1.deriv)
  · intro u hu
    have d := (h u hu).1.deriv
    have k : HasDerivAt _ (proj σ _) u :=
      (Bichar.deriv_fst d).sp.prodMk ((Bichar.deriv_snd d).const_smul σ).sp
    rw [(p1 u hu).2] at k
    exact k

end

/-! ## Quantitative near-null ray estimates -/

private lemma root (c : ℝ) (hc : c ≤ 1/4) :
    ∃ s ∈ Icc 0 2, 1-s+c*s^2 = 0 :=
  intermediate_value_Icc' (by norm_num)
    (f := fun s => 1-s+c*s^2) (by fun_prop)
    ⟨by rarith [hc], by rarith⟩

local notation "τ" => ei 0

lemma root_null (a : M) (ha : a.IsSymm) (v : X) :
    let q := 2 * bil a τ v
    let z := bil a v v
    q ≠ 0 → bil a τ τ * z / q^2 ≤ 1/4 →
    ∃ s ∈ Icc (0:ℝ) 2, bil a (v + (-z/q*s) • τ) (v + (-z/q*s) • τ) = 0 := by
  intro q z hn h
  obtain ⟨s,hs,e⟩ := root _ h
  refine ⟨s,hs,?_⟩
  simp only [bil_add_left,bil_add_right,bil_smul_left,bil_smul_right,bil_comm ha v τ]
  calc
    _ = z + q * (-z/q*s) + bil a τ τ * (-z/q*s)^2 := by unfold q z; rarith
    _ = z * (1-s+bil a τ τ*z/q^2*s^2) := by field_simp; rarith
    _ = 0 := by rw [e,mul_zero]

variable [Zoom] [Early] {g : Hy Coeff} {b : Hy B}

omit [Early] in
lemma regular (hg : GoodTor g) : Ev (∀ x, Bichar.Regular g x) := by
  obtain ⟨_,_,h⟩ := hg.range
  filter_upwards [h,hg.cd 2] with _ h hc
  exact fun x => ⟨hc.contDiffAt, .of_forall fun y => h.2.1 _ (h.2.2 y)⟩

lemma temporal_gap (hg : GoodTor g) (hp : p g⁻¹ b ≺[subp] 1)
    (hn : 1 ≲[subp] ‖b.2‖) :
    1 ≲[subp] 2 * bil (g⁻¹ b.1) τ b.2 := by
  have air := (air_of_good hg).air b.1
  have h := air.coerc b.2
  unfold flux at h
  unfold p at hp
  ugrow [hp,hn,h,bil_bd air.bd τ τ]

lemma near_null (hg : GoodTor g) (hp : p g⁻¹ b ≺[subp] 1)
    (hn : 1 ≲[subp] ‖b.2‖) :
    ∃ c : Hy B, Ev (p g⁻¹ c = 0) ∧ ‖c-b‖ ≲[subp] p g⁻¹ b := by
  let q : Hy ℝ := 2 * bil (g⁻¹ b.1) τ b.2
  have lo : 1 ≲[subp] q := temporal_gap hg hp hn
  have ht : Ev (bil (g⁻¹ b.1) τ τ * p g⁻¹ b / q^2 ≤ 1/4) := by
    ugrow [lo,hp,bil_bd (hg.inv.val b.1) τ τ]
  obtain ⟨s,hs⟩ := ev_exists.mp (show Ev (∃ s ∈ Icc (0:ℝ) 2,
      p g⁻¹ (b.1,b.2+(-(p g⁻¹ b)/q*s) • τ) = 0) by
    have nz : Ev (q ≠ 0) := by ugrow [lo]
    filter_upwards [ht,hg.inv.symm,nz] with _ ht hs hz using root_null _ (hs _) _ hz ht)
  obtain ⟨hs,e⟩ := ev_and.mp hs
  let c : Hy B := (b.1,b.2+(-(p g⁻¹ b)/q*s) • τ)
  refine ⟨c,e,?_⟩
  vgrow [lo,hs.mono And.left,hs.mono And.right,
    show Ev (c-b = (0,(-(p g⁻¹ b)/q*s) • τ)) from
      .of_forall (Prod.ext (sub_self _) (add_sub_cancel_left ..))]

lemma qdot_gap (hg : GoodTor g) (hp : Ev (p g⁻¹ b = 0))
    (hn : 1 ≲[subp] ‖b.2‖) : 1 ≲[subp] qdot g⁻¹ b := by
  have e : Ev (qdot g⁻¹ b = 2 * bil (g⁻¹ b.1) τ b.2) := by
    filter_upwards [hg.inv.symm,hg.inv.cd 2] with _ hs hd
    rw [qdot,H_fst (hd.differentiable (by decide) _) (hs _)]
    simp [bil,ei]
  ugrow [e,temporal_gap hg (by ugrow [hp]) hn]

variable {t : Hy ℝ}

omit [Early] in
lemma Short.side (ht : Short t) {u : Hy ℝ} (h : Ev (u ∈ seg t)) :
    u ≺[subp] 1 := by ugrow [ht.tiny,h.mono And.left,h.mono And.right]

omit [Zoom] [Early] in
private lemma pert {x y : ℝ} (h : |y-x| < |x|/2) :
    1 ≤ (2/|x|)*|y| ∧ -x*y < 0 := by
  rw [abs_lt] at h
  rcases lt_trichotomy x 0 with hx|hx|hx
  · rw [abs_of_neg hx] at h ⊢
    have hy : y < 0 := by rarith [hx,h.2]
    rw [div_mul_eq_mul_div, le_div_iff₀ (neg_pos.mpr hx), abs_of_neg hy]
    exact ⟨by rarith [h.2], mul_neg_of_pos_of_neg (neg_pos.mpr hx) hy⟩
  · subst x; simp at h; exfalso; rarith [h.1,h.2]
  · rw [abs_of_pos hx] at h ⊢
    have hy : 0 < y := by rarith [hx,h.1]
    rw [div_mul_eq_mul_div, le_div_iff₀ hx, abs_of_pos hy]
    exact ⟨by rarith [h.1], mul_neg_of_neg_of_pos (neg_lt_zero.mpr hx) hy⟩

lemma bridges (hg : GoodTor g) (ht : Short t) (hb : ‖b‖ ≲[subp] 1)
    (hp : Ev (p g⁻¹ b = 0)) (hn : 1 ≲[subp] ‖b.2‖) :
    ∃ σ C : Hy ℝ, C ≲[subp] 1 ∧
      Ev (Bridge g (qpath g⁻¹ b) (qprime g⁻¹ b) (liftProj g⁻¹ b σ) t C) := by
  let z : Hy ℝ := qdot g⁻¹ b
  have gap : 1 ≲[subp] z := qdot_gap hg hp hn
  have hc : Ev (0 < 2/|z|) := by ugrow [gap]
  have h : Ev (∀ u ∈ seg t, Live g⁻¹ u b ∧ 1 ≤ (2/|z|) * |qprime g⁻¹ b u|
      ∧ -z * qprime g⁻¹ b u < 0) := by
    refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
    have ht := ht.side hu
    have m := move hg.inv ht hb
    have lip := seg_lip (f := qdot g⁻¹) (fun _ hw =>
      ((H_o hg.inv (seg_bd m.o.val hb hw)).fst.apply 0))
    have e : Ev (|qprime g⁻¹ b u - z| < |z|/2) := by
      unfold qprime z
      ugrow [lip,gap,m.shift,ht]
    exact ev_and.mpr ⟨m.live,e.mono pert⟩
  refine ⟨-z,2/|z|,by ugrow [gap],?_⟩
  filter_upwards [regular hg,ht.nn,hp,hc,h] with _ hg ht hp hc h using make_bridge hg ht hp hc h

variable {A : Hy (Set X)} {d R l : Hy ℝ}

omit [Zoom] [Early] in
lemma coord (x y : X) : |x 0 - y 0| ≤ dist x y := by
  rw [dist_eq_norm]; exact norm_le_pi_norm (x-y) 0

omit [Zoom] [Early] in
lemma space (x y : X) : dist (sp x) (sp y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun i => norm_le_pi_norm (x-y) i.succ)

lemma qshift (hg : GoodTor g) (ht : t ≺[subp] 1) (hb : ‖b‖ ≲[subp] 1) :
    qpath g⁻¹ b t - b.1 0 ≺[subp] 1 := by
  change (F g⁻¹ t b - b).1 0 ≺[subp] 1
  vgrow [(move hg.inv ht hb).shift,ht]

lemma occupancy (hg : GoodTor g) (ha : IsShell g d R A)
    (hl : Ev (0 < l)) (hh : l ≺[poly] 1)
    (ht : Short t) (hb : ‖b‖ ≲[subp] 1)
    (hp : Ev (p g⁻¹ b = 0)) (hn : 1 ≲[subp] ‖b.2‖)
    {S : Hy (Set ℝ)} (hs : Ev (S ⊆ seg t))
    (hv : ∀ δ : Hy ℝ, Ev (0 < δ) → 1 ≲[poly] δ → ∀ u : Hy ℝ, Ev (u ∈ S) →
      Ev ((F g⁻¹ u b).1 ∈ fatten A l δ)) :
    volume.real S ≲[subp] R+l ∧ volume.real (qpath g⁻¹ b '' S) ≲[subp] R+l := by
  obtain ⟨δ,T,hδ,hT,he,hT',hw⟩ := ha.occupancy
  obtain ⟨σ,C,ch,h⟩ := bridges hg ht hb hp hn
  have f : Ev (∀ u ∈ S, tx (qpath g⁻¹ b u) (liftProj g⁻¹ b σ u).1 ∈ fatten A l δ) := by
    simp only [qpath,liftProj,proj,tx_sp]
    exact ev_forall.mpr fun u => ev_imp.mpr (hv δ hδ he u)
  obtain ⟨s,hv⟩ := ev_exists.mp ((h.and (hs.and f)).mono fun k => k.1.visit k.2.1 k.2.2)
  obtain ⟨r,hv⟩ := ev_exists.mp hv
  obtain ⟨e,hv⟩ := ev_exists.mp hv
  rw [ev_and,ev_and,ev_and] at hv
  obtain ⟨le,w,live,vol⟩ := hv
  have rt : Ev (r-s ≤ T) := by
    have a := qshift hg ht.tiny hb
    have c := qshift hg (show -t ≺[subp] 1 by ugrow [ht.tiny]) hb
    simp only [Real.dist_eq] at w
    have d : Ev (qpath g⁻¹ b (-t) - qpath g⁻¹ b t =
        (qpath g⁻¹ b (-t)-b.1 0) - (qpath g⁻¹ b t-b.1 0)) := .of_forall (by intro; rarith)
    ugrow [a,c,d,w,hT,hT']
  have hw := (hw l hl hh).2 s e r le rt live
  have p := (Budget.Bound.of_le (.of_forall measureReal_nonneg) vol).trans hw
  refine ⟨(Budget.Bound.of_le (.of_forall measureReal_nonneg)
    ((h.and hs).mono fun k => k.1.vol k.2)).trans ?_, p⟩
  ugrow [p,ch]

omit [Zoom] [Early] in
lemma unit_null {G : M} (hg : Sliced G) :
    ∃ η : X, bil G⁻¹ η η = 0 ∧ ‖η‖ = 1 := by
  have w := Bichar.wav_spec hg (show (1 : V 3) ≠ 0 from one_ne_zero)
  refine ⟨‖Bichar.wav G 1‖⁻¹ • Bichar.wav G 1, ?_, ?_⟩
  · rw [bil_smul_left,bil_smul_right,w.null,mul_zero,mul_zero]
  · rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr w.ne)]

/-- Any time projection near a fixed point costs at most the short ray
occupancy (use a ray starting there). -/
lemma times_bound (hg : GoodTor g) (ha : IsShell g d R A)
    (hl : Ev (0 < l)) (hh : l ≺[poly] 1)
    {v : Hy ℝ} (hp : Ev (0 < v)) (htiny : v ≺[poly] 1)
    {y : Hy X} (hy : ‖y‖ ≲[subp] 1) :
    volume.real (times (thickening l A ∩ closedBall y v)) ≲[subp] R+l := by
  obtain ⟨η,hη⟩ := ev_exists.mp ((regular hg).mono fun h => unit_null (h y).sliced)
  let b : Hy B := (y,η)
  have hb : ‖b‖ ≲[subp] 1 := by unfold b; vgrow [hy,hη.mono And.right]
  have hn : 1 ≲[subp] ‖b.2‖ := by change 1 ≲[subp] ‖η‖; ugrow [hη.mono And.right]
  have nz : Ev (p g⁻¹ b = 0) := hη.mono And.left
  let t : Hy ℝ := √v
  have ht' : t ≺[poly] 1 := by unfold t; ugrow [htiny]
  have ht : Short t := ⟨.of_forall (Real.sqrt_nonneg _), fun u => ht' (u.mono subp_poly)⟩
  obtain ⟨_,C,ch,hc⟩ := bridges hg ht hb nz hn
  let W : Hy (Set ℝ) := times (thickening l A ∩ closedBall y v)
  let S : Hy (Set ℝ) := seg t ∩ qpath g⁻¹ b ⁻¹' W
  have img : Ev (qpath g⁻¹ b '' S = W) := by
    have cv : Ev (C*v ≤ t) := by unfold t; ugrow [ch.mono subp_poly,hp,htiny]
    filter_upwards [hc,cv] with _ h cv
    refine Subset.antisymm (image_subset_iff.mpr inter_subset_right) ?_
    intro x hx
    have w := hx
    obtain ⟨z,⟨_,hz⟩,rfl⟩ := w
    obtain ⟨u,hu,e⟩ := h.cover (x := z 0) (by
      rw [qpath,F_zero]
      exact (mul_le_mul_of_nonneg_left ((coord _ _).trans hz) h.pos.le).trans cv)
    exact ⟨u,⟨hu,by rwa [mem_preimage,e]⟩,e⟩
  have wanted : volume.real (qpath g⁻¹ b '' S) ≲[subp] R+l := by
    refine (occupancy hg ha hl hh ht hb nz hn (S := S)
      (.of_forall (fun h => h.1)) ?_).2
    intro δ hδ hgap u hu
    have hm : Ev (u ∈ seg t) := hu.mono And.left
    have hd := (move hg.inv (ht.side hm) hb).shift.mono subp_poly
    have small : Ev (l + (v + ‖(F g⁻¹ u b - b).1‖) < δ) := by
      vgrow [hδ,hgap,hh,htiny,ht',hm.mono And.left,hm.mono And.right,hd]
    filter_upwards [hu,small] with _ hu h
    obtain ⟨z,⟨hz,hy⟩,e⟩ := hu.2
    obtain ⟨x,hx,d⟩ := mem_thickening_iff.mp hz
    rw [dist_comm] at d
    refine ⟨x,hx,?_, (space _ _).trans_lt ((dist_triangle x z _).trans_lt ?_)⟩
    · unfold qpath at e
      rw [← e]
      exact (coord _ _).trans_lt d
    · exact lt_trans (add_lt_add_of_lt_of_le d
        ((dist_triangle z y _).trans (add_le_add hy (by rw [dist_comm,dist_eq_norm]; exact le_rfl)))) h
  ugrow [wanted,img.mono (congrArg volume.real)]

/-- Near-null occupation on an enlarged spatial footprint. -/
lemma occupation (hg : GoodTor g) (ha : IsShell g d R A)
    (hl : Ev (0 < l)) (hh : l ≺[poly] 1)
    (ht : Short t) (hb : ‖b‖ ≲[subp] 1)
    {S : Hy (Set ℝ)} (hs : Ev (S ⊆ seg t))
    (hv : ∀ u : Hy ℝ, Ev (u ∈ S) →
      Ev ((F g⁻¹ u b).1 ∈ thickening l A) ∧
      p g⁻¹ (F g⁻¹ u b) ≺[subp] l ∧ 1 ≲[subp] ‖(F g⁻¹ u b).2‖) :
    volume.real S ≲[subp] R+l := by
  have hi : l ≺[subp] 1 := fun q => hh (q.mono subp_poly)
  by_cases h : Ev (S.Nonempty)
  swap
  · have e : Ev (volume.real S = 0) := (ev_not.mpr h).mono
      (fun e => by rw [not_nonempty_iff_eq_empty.mp e, measureReal_empty])
    ugrow [e]
  obtain ⟨u,hu⟩ := ev_exists.mp h
  have tiny := ht.side ((hs.and hu).mono fun ⟨h,k⟩ => h k)
  have m := move hg.inv tiny hb
  obtain ⟨_,hp,hn⟩ := hv u hu
  have sm : p g⁻¹ b ≺[subp] l := by ugrow [hp,m.live.mono Live.conserve]
  have hn : 1 ≲[subp] ‖b.2‖ := by
    have k : ‖(F g⁻¹ u b).2 - b.2‖ ≺[subp] 1 := by
      change ‖(F g⁻¹ u b - b).2‖ ≺[subp] 1
      vgrow [m.shift,tiny]
    vgrow! [k,hn]
  obtain ⟨c,e,diff⟩ := near_null hg (by ugrow [sm,hi]) hn
  have hc : ‖c‖ ≲[subp] 1 := by vgrow! [hb,diff,sm,hi]
  have val : 1 ≲[subp] ‖c.2‖ := by
    have k : ‖c.2-b.2‖ ≺[subp] 1 := by
      change ‖(c-b).2‖ ≺[subp] 1
      vgrow [diff,sm,hi]
    vgrow! [k,hn]
  refine (occupancy hg ha (l := 2*l) (by ugrow [hl]) (by ugrow [hh]) ht hc e val hs ?_).1.trans
    (by ugrow [ha.sizes.2.1,hl])
  intro δ pos gap s hs'
  have dδ : Ev (2*l ≤ δ) := by ugrow [pos,gap,hh]
  have lip := F_lip hg.inv (ht.side ((hs.and hs').mono fun ⟨h,k⟩ => h k)) hc hb
  have w : Ev (‖(F g⁻¹ s c - F g⁻¹ s b).1‖ < l) := by vgrow [lip,diff,sm,hl]
  filter_upwards [dδ,w,(hv s hs').1] with _ dδ w m
  obtain ⟨x,hx,dx⟩ := mem_thickening_iff.mp m
  have r : dist x (F g⁻¹ s c).1 < 2*l := by
    rw [dist_comm, two_mul]
    exact (dist_triangle ..).trans_lt (add_lt_add (by rw [dist_eq_norm]; exact w) dx)
  exact ⟨x,hx, (coord _ _).trans_lt r,(space _ _).trans_lt (r.trans_le dδ)⟩

end

/-! ## Shell localization of the source -/

section

lemma one_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K U : Set E} (hc : IsClosed K) (ho : IsOpen U) (hs : K ⊆ U) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, f x ∈ Icc 0 1) ∧
      (∀ x ∈ K, f x = 1) ∧ Function.support f ⊆ U := by
  obtain ⟨f,r,d,h,k⟩ := exists_smooth_cutoff K Uᶜ
  rw [hc.closure_eq,ho.isClosed_compl.closure_eq] at d h k
  refine ⟨f,contDiff_iff_contDiffAt.mpr (fun x => d x (fun q => q.2 (hs q.1))),r,
    fun x hx => (h x hx (fun n => n (hs hx))).self_of_nhds, ?_⟩
  intro x w
  by_contra n
  exact w (k x n (fun hx => n (hs hx))).self_of_nhds

abbrev ann (r : ℝ) : Set X := {ξ | ‖ξ‖ ∈ Icc r⁻¹ r}

lemma ann_closed (r : ℝ) : IsClosed (ann r) :=
  isClosed_Icc.preimage continuous_norm

lemma ann_room (r : ℝ) : ann r ⊆ room r :=
  fun _ h => by rw [mem_closedBall,dist_zero_right]; exact h.2

abbrev window (A : Set X) (l r : ℝ) := thickening l A ×ˢ ann r

structure Gate (a : Coeff) (A : Set X) (l r : ℝ) (f : B → ℝ) : Prop where
  cd : ContDiff ℝ ∞ f
  range (b) : f b ∈ Icc 0 1
  high (b) : b ∈ window A l r → |p a b| ≤ l^2 → f b = 1
  supp (b) : f b ≠ 0 → b ∈ window A (2*l) (r+1) ∧ |p a b| ≤ 2*l^2

lemma gate {a : Coeff} (hd : ContDiff ℝ 2 a) (A : Set X)
    {l r : ℝ} (hl : 0 < l) (hr : 0 < r) :
    ∃ f, Gate a A l r f := by
  let K := (cthickening l A ×ˢ ann r) ∩ {b | |p a b| ≤ l^2}
  let U := (thickening (2*l) A ×ˢ {ξ | ‖ξ‖ ∈ Ioo (r+1)⁻¹ (r+1)}) ∩ {b | |p a b| < 2*l^2}
  have hc : IsClosed K := (isClosed_cthickening.prod (ann_closed _)).inter
    (isClosed_le (p_cd hd).continuous.abs continuous_const)
  have ho : IsOpen U := (isOpen_thickening.prod (isOpen_Ioo.preimage continuous_norm)).inter
    (isOpen_lt (p_cd hd).continuous.abs continuous_const)
  have hr' : r < r+1 := lt_add_one _
  have hs : K ⊆ U := fun _ h =>
    ⟨⟨cthickening_subset_thickening' (by positivity) (by rarith [hl]) _ h.1.1,
       (inv_strictAnti₀ hr hr').trans_le h.1.2.1,
       h.1.2.2.trans_lt hr'⟩,
     lt_of_le_of_lt h.2 (show l^2 < 2*l^2 by rarith [pow_pos hl 2])⟩
  obtain ⟨f,d,w,k,u⟩ := one_zero hc ho hs
  refine ⟨f,d,w,(fun b h e => k b
    ⟨⟨thickening_subset_cthickening _ _ h.1,h.2⟩,e⟩),?_⟩
  intro b h
  obtain ⟨⟨m,n⟩,e⟩ := u h
  exact ⟨⟨m,Ioo_subset_Icc_self n⟩,e.le⟩

lemma acc_gate {f : B → ℝ} (hf : ∀ b, f b ∈ Icc 0 1) (a : Coeff)
    {t : ℝ} (ht : 0 ≤ t) (b : B) :
    ‖acc a 0 (fun x => ↑(f x)) t b‖ ≤
      volume.real {u ∈ Icc 0 t | f (F a u b) ≠ 0} := by
  let S := {u ∈ Icc 0 t | f (F a u b) ≠ 0}
  have hs : S ⊆ Icc 0 t := fun _ h => h.1
  rw [acc,intervalIntegral.integral_of_le ht,← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc hs, ← one_mul (volume.real S)]
  · refine norm_setIntegral_le_of_norm_le_const
      ((measure_mono hs).trans_lt isCompact_Icc.measure_lt_top) ?_
    intro u _
    simpa [adv,cis_zero,abs_of_nonneg (hf _).1] using (hf (F a u b)).2
  · intro u h
    have e : f (F a u b) = 0 := not_not.mp (fun n => h.2 ⟨h.1,n⟩)
    simp [adv,e]

variable [Zoom] [Early] {g : Hy Coeff} {A : Hy (Set X)} {d R l : Hy ℝ} {r : ℝ}

lemma gate_time (hg : GoodTor g) (ha : IsShell g d R A)
    (hl : Ev (0 < l)) (hh : l ≺[poly] 1) (hr : 0 < r)
    {f : Hy (B → ℝ)} (hf : Ev (Gate g⁻¹ A l r f))
    (t : Hy ℝ) (ht : Short t) (b : Hy B) (hb : Ev (b ∈ box r)) :
    ‖acc g⁻¹ 0 (fun x => ↑(f x)) t b‖ ≲[subp] R+l := by
  let S : Hy (Set ℝ) := {u ∈ Icc 0 t | f (F g⁻¹ u b) ≠ 0}
  have hs : Ev (S ⊆ seg t) := ht.nn.mono fun nn _ h =>
    ⟨le_trans (neg_nonpos.mpr nn) h.1.1,h.1.2⟩
  have hS : volume.real S ≲[subp] R+2*l := by
    refine occupation hg ha (by ugrow [hl]) (by ugrow [hh]) ht
      (compact_bd (box_compact _) hb) hs ?_
    intro u hu
    have s := (hf.and hu).mono (fun ⟨g,h⟩ => g.supp _ h.2)
    have tiny : l ≺[subp] 1 := fun h => hh (h.mono subp_poly)
    exact ⟨s.mono fun h => h.1.1, by ugrow [s.mono And.right,tiny,hl],
      by ugrow [s.mono (fun h => h.1.2.1), hr]⟩
  exact (Budget.Bound.of_le (.of_forall (norm_nonneg _))
    ((hf.and ht.nn).mono fun ⟨h,t⟩ => acc_gate h.range _ t _)).trans
      (by ugrow [hS,hl,ha.sizes.2.1])

omit [Early] in
lemma gate_test (ha : IsShell g d R A) (hh : l ≺[poly] 1)
    {f : Hy (B → ℝ)} (hf : Ev (Gate g⁻¹ A l r f)) :
    Test r (fun x => ↑(f x)) := by
  refine ⟨hf.mono fun h => Complex.ofRealCLM.contDiff.comp (h.cd.of_le (by simp)), ?_⟩
  have hl : Ev (2*l ≤ 1) := by ugrow [hh]
  filter_upwards [hf, thin_mem ha.toThin, hl] with _ h ha hl
  intro b hb
  have hb' : f b ≠ 0 := fun e => hb (by simp only [e,Complex.ofReal_zero])
  obtain ⟨⟨p,q⟩,_⟩ := h.supp b hb'
  exact ⟨closedBall_subset_closedBall
    (by norm_num : (1:ℝ)+1 ≤ 5/2) (thicken_room ha hl p), ann_room _ q⟩

omit [Zoom] [Early] in
lemma power_inner (V : B → ℂ) (b : B) (s : ℝ) :
    ⟪power V b, (s : ℂ)⟫ = s * ‖V b‖^2 := by
  rw [power,real_inner_self_eq_norm_sq,Complex.inner]
  simp [-Complex.ofReal_pow]

variable {V G : Hy (B → ℂ)} {k m P Q : Hy ℝ}

/-- Phase-window restriction. The mesoscopic width `l` is
super-polynomially small but not too small compared with the wavelength. -/
lemma Source.windowed (h : Source r g⁻¹ k m P V)
    (hg : GoodTor g) (ha : IsShell g d R A)
    (hl : Ev (0 < l)) (hh : l ≺[poly] 1) (hr : 0 < r)
    (hole : k⁻¹ ≲[subp] l^5) :
    (window A l r).indicator V ≲g[subp, L2 μ(box r)] P * √((R+l)/k) := by
  obtain ⟨f,hf⟩ := ev_exists.mp
    (((h.mac.cd 2).and hl).mono fun ⟨d,l⟩ => gate d A l hr)
  have hi := h.localize (gate_test ha hh hf) (gate_time hg ha hl hh hr hf)
  simp only [pair,power_inner] at hi
  have hk : Ev (1 ≤ k) := (h.mk_low.and h.mk_high).mono fun a => a.1.trans a.2
  have hrp := ha.sizes.2.1
  let Z : Hy ℝ := (P * √((R+l)/k))^2
  have hz : (fun b => f b * ‖V b‖^2) ≲g[subp, L1 μ(box r)] Z := by
    refine Cost.nn_bound
      (hf.mono fun g b => mul_nonneg (g.range b).1 (sq_nonneg _))
      ((hf.and h.cd).mono fun ⟨g,v⟩ =>
        (g.cd.continuous.mul (v.continuous.norm.pow 2)).continuousOn.integrableOn_compact
          (box_compact _)) ?_
    unfold Z; ugrow [hi,hl,hk,hrp]
  have he : (fun b => ‖(p g⁻¹ b) • V b‖^2 / l^4) ≲g[subp, L1 μ(box r)] Z := by
    refine (h.elliptic.lsq.lscale (s := (l^4)⁻¹) (fun _ => by ugrow [])).trans ?_
    unfold Z; ugrow [hole,hk,hrp,hl]
  refine .lof_sq (hz.lpair he ?_)
  intro b
  by_cases hb : Ev (b ∈ window A l r)
  swap
  · vgrow [(ev_not.mpr hb).mono (fun h => indicator_of_notMem h V)]
  have e := hb.mono (fun h => indicator_of_mem h V)
  by_cases hp : Ev (|p g⁻¹ b| ≤ l^2)
  · vgrow [e,(hf.and (hb.and hp)).mono (fun ⟨g,m,n⟩ => g.high b m n)]
  · simp only [norm_smul]
    vgrow [e,hp,hl]

omit [Early] in
lemma pair_inside {W : Hy (Set B)} (hs : Ev (Function.support G ⊆ W))
    (hx : W.indicator V ≲g[subp, L2 μ(box r)] P) (hy : G ≲g[subp, L2 μ(box r)] Q) :
    pair (box r) V G ≲[subp] P * Q := by
  have e : Ev (pair (box r) V G = pair (box r) (W.indicator V) G) := by
    filter_upwards [hs] with _ h
    refine integral_congr_ae (.of_forall fun b => ?_)
    by_cases hb : G b = 0
    · simp [hb]
    · simp [indicator_of_mem (h hb)]
  ugrow [pair_bound hx hy,e]

end

/-! ## Local sharpening

A current estimate upgrading a thick shell estimate (from packet
localization) to a thin shell estimate, using time projection at
an intermediate spatial scale. First the local cutoff. -/

structure ClockWeight (S : Set X) (f : ℝ → ℝ) : Prop where
  cd : ContDiff ℝ 1 f
  nn (x) : 0 ≤ deriv f x
  high (x) : x ∈ S → deriv f (x 0) = 1

lemma clock_weight (A : Set X) {l t : ℝ} (hl : 0 < l) (ht : 0 < t) (y : X) :
    ∃ f, ClockWeight (closedBall y l ∩ thickening t A) f ∧
      ∀ z, ‖f z‖ ≤ volume.real (times (thickening (2*t) A ∩ closedBall y (2*l))) := by
  let K := times (closedBall y l ∩ cthickening t A)
  let U := times (ball y (2*l) ∩ thickening (2*t) A)
  let W := times (thickening (2*t) A ∩ closedBall y (2*l))
  have hc : IsClosed K :=
    (((isCompact_closedBall ..).inter_right isClosed_cthickening).image
      (continuous_apply _)).isClosed
  have ho : IsOpen U := isOpenMap_eval _ _ (isOpen_ball.inter isOpen_thickening)
  have hs : K ⊆ U := image_mono (inter_subset_inter
    (closedBall_subset_ball (by rarith [hl]))
    (cthickening_subset_thickening' (by positivity) (by rarith [ht]) _))
  have hu : U ⊆ W := image_mono fun _ h => ⟨h.2, ball_subset_closedBall h.1⟩
  have fin : volume W < ⊤ :=
    (measure_mono (image_mono inter_subset_right)).trans_lt
      ((isCompact_closedBall ..).image (continuous_apply _)).measure_lt_top
  obtain ⟨g,d,r,hk,s⟩ := one_zero hc ho hs
  let f (z) := ∫ u in (0:ℝ)..z, g u
  have fd (z) : HasDerivAt f (g z) z := intervalIntegral.integral_hasDerivAt_right
    (d.continuous.intervalIntegrable _ _) (d.continuous.stronglyMeasurableAtFilter _ _)
      d.continuous.continuousAt
  have e : deriv f = g := funext fun _ => (fd _).deriv
  refine ⟨f,⟨contDiff_one_iff_deriv.mpr ⟨fun z => (fd z).differentiableAt, e.symm ▸ d.continuous⟩,
    fun z => e.symm ▸ (r z).1, ?_⟩, ?_⟩
  · intro x hx
    rw [e]
    exact hk _ ⟨x,⟨hx.1,thickening_subset_cthickening _ _ hx.2⟩,rfl⟩
  intro z
  have sub : uIoc 0 z ∩ W ⊆ W := inter_subset_right
  unfold f
  rw [intervalIntegral.norm_integral_eq_norm_integral_uIoc,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_uIoc
      (s := uIoc 0 z ∩ W) inter_subset_left (fun _ h =>
        not_not.mp fun n => h.2 ⟨h.1, hu (s n)⟩)]
  exact (norm_setIntegral_le_of_norm_le_const ((measure_mono sub).trans_lt fin) (C := 1)
    (fun x _ => by rw [Real.norm_of_nonneg (r x).1]; exact (r x).2)).trans
      (by rw [one_mul]; exact measureReal_mono sub fin.ne)

lemma clock_zero {K : Set X} (hc : IsCompact K)
    {u : I → X → ℝ} (hd : ∀ i, ContDiff ℝ 1 (u i)) (hs : ∀ i, tsupport (u i) ⊆ K)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Integrable (fun x => deriv f (x 0) * u 0 x + f (x 0) * Div u x) μ(K) ∧
      (∫ x in K, deriv f (x 0) * u 0 x + f (x 0) * Div u x) = 0 := by
  have d : ContDiff ℝ 1 (fun x : X => f (x 0)) := hf.comp (contDiff_apply ℝ ℝ _)
  have e (x : X) (i : I) :
      grad (fun y : X => f (y 0)) x i = (ei i) 0 * deriv f (x 0) :=
    DFunLike.congr_fun ((hf.differentiable_one _).hasDerivAt.hasFDerivAt.comp x
      (ContinuousLinearMap.proj _).hasFDerivAt).fderiv _
  have g : (fun x => deriv f (x 0)*u 0 x + f (x 0)*Div u x) =
      Div (fun i x => f (x 0)*u i x) := by
    funext x
    rw [Div_test hd d]
    simp [e,ei,Pi.single_apply]
  rw [g]
  exact ⟨(Div_cont (fun i => d.mul (hd i))).continuousOn.integrableOn_compact hc,
    Div_zero hc (fun i => d.mul (hd i)) (fun i => tsupport_mul_subset_right.trans (hs i))⟩

variable [Zoom] [Early] {g : Hy Coeff} {A : Hy (Set X)} {d R l t P : Hy ℝ}

structure Tube (g : Hy Coeff) (d R l t : Hy ℝ) (A : Hy (Set X)) : Prop where
  good : GoodTor g
  shell : IsShell g d R A
  pos : Ev (0 < l)
  tiny : l ≺[poly] 1
  thin : Ev (t ∈ Ioc 0 l)

lemma Tube.weight (T : Tube g d R l t A) {y : Hy X} (hy : ‖y‖ ≲[subp] 1) :
    ∃ f : Hy (ℝ → ℝ), Ev (ClockWeight (closedBall y l ∩ thickening t A) f) ∧
      ∀ z : Hy ℝ, f z ≲[subp] R+t := by
  have hp := T.thin.mono And.left
  obtain ⟨f,h⟩ := ev_exists.mp ((T.pos.and hp).mono (fun ⟨a,b⟩ => clock_weight A a b y))
  refine ⟨f,h.mono And.left,fun z => ?_⟩
  have w := times_bound T.good T.shell (l := 2*t) (v := 2*l)
    (by ugrow [hp]) (by ugrow [hp,T.thin.mono And.right,T.tiny])
    (by ugrow [T.pos]) (by ugrow [T.tiny]) hy
  ugrow [h.mono (fun H => H.2 z),w,hp,T.shell.sizes.2.1]

lemma Tube.flux (T : Tube g d R l t A) {y : Hy X} (hy : ‖y‖ ≲[subp] 1)
    {u : Hy (I → X → ℝ)} (hd : Ev (∀ i, ContDiff ℝ 1 (u i)))
    (hn : Ev (∀ x, 0 ≤ u 0 x))
    (hu : ∀ i : I, u i ≲g[subp, L1 μ(closedBall y (2*l))] l*P)
    (he : Div u ≲g[subp, L1 μ(closedBall y (2*l))] P) :
    u 0 ≲g[subp, L1 μ(closedBall y l ∩ thickening t A)] (R+t)*P := by
  obtain ⟨χ,b,dχ⟩ := mkBump (show Ev (0 < 2*l) by ugrow [T.pos]) y
  obtain ⟨f,hf,e⟩ := T.weight hy
  let K : Hy (Set X) := closedBall y (2*l)
  let v : Hy (I → X → ℝ) := fun i x => χ x * u i x
  have hd' : Div v ≲g[subp, L1 μ(K)] P := by
    have h1 : (fun x => χ x * Div u x) ≲g[subp, L1 μ(K)] P := by
      refine he.ldom (fun x => ?_)
      ugrow [(b.mono (fun h => (h.bd x).1)), b.mono (fun h => (h.bd x).2)]
    have h2 : (fun x => ∑ i, pd i χ x * u i x) ≲g[subp, L1 μ(K)] P := by
      refine .lsum (u := fun i x => pd i χ x * u i x) fun i _ =>
        ((hu i).lscale (s := l⁻¹) ?_).trans (by ugrow [])
      intro x
      ugrow [dχ i x]
    refine (h2.ladd h1).congr ((hd.and b).mono (fun ⟨h,g⟩ => ?_))
    exact (funext (Div_test h (g.cd.of_le (by simp)))).symm
  have q := ((hf.and hd).and b).mono (fun ⟨⟨h,d⟩,b⟩ =>
    clock_zero (u := v) (isCompact_closedBall y (2*l))
      (fun i => (b.cd.of_le (by simp)).mul (d i))
      (fun _ => tsupport_mul_subset_left.trans b.supp) h.cd)
  have w := save (q.mono And.left) (q.mono And.right)
    (fun x => ((hf.and b).and hn).mono (fun ⟨⟨h,b⟩,g⟩ =>
      mul_nonneg (h.nn _) (mul_nonneg (b.bd _).1 (g _))))
    (hd'.lscale (s := R+t) (fun x => by ugrow [e (x 0)]))
  refine (w.lsubset (T.pos.mono fun p =>
    inter_subset_left.trans (closedBall_subset_closedBall (by rarith [p])))).lcongr ?_
  filter_upwards [b,hf] with _ b h
  refine (ae_restrict_mem (measurableSet_closedBall.inter
    isOpen_thickening.measurableSet)).mono ?_
  intro x hx
  have dx := mem_closedBall.mp hx.1
  simp only [v,h.high x hx,b.high (y := x) (by rarith [dx]),one_mul]

omit [Early] in
lemma average_pay {F G : Hy (Set X)} (hf : Ev (MeasurableSet F)) (hg : Ev (MeasurableSet G))
    (hF : Ev (F ⊆ room 2)) (hG : Ev (G ⊆ room 2))
    (hl : Ev (l ∈ Ioc 0 (1/2))) {f g : Hy (X → ℝ)}
    (hi : Ev (Integrable f μ(F))) (hj : Ev (Integrable g μ(G)))
    (hu : g ≲g[subp, L1 μ(G)] P) {Z : Hy ℝ}
    (h : ∀ y : Hy X, Ev (y ∈ room (2+1)) → Ev ((closedBall y l ∩ F).Nonempty) →
      f ≲g[subp, L1 μ(closedBall y l ∩ F)] Z * ∫ x in closedBall y (2*l) ∩ G, ‖g x‖) :
    f ≲g[subp, L1 μ(F)] Z * P := by
  let u : Hy (X → ℝ) := fun y => ∫ x in closedBall y (2*l) ∩ G, ‖g x‖
  let D := room (2+1)
  have i : Ev (Integrable u μ(D)) := by
    filter_upwards [hj] with _ hj
    have hc : Integrable (fun _ => (1:ℝ)) μ(D) :=
      continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall ..)
    simpa only [u,one_mul,Measure.restrict_restrict measurableSet_closedBall]
      using (interaction hc hj.norm (2*l)).1
  have gate : u ≲g[subp, L1 μ(D)] P*l^4 := by
    refine Cost.nn_bound (.of_forall (fun _ => integral_nonneg (fun _ => norm_nonneg _))) i ?_
    have e : Ev ((∫ y in D, u y) = (∫ x in G, ‖g x‖) * (2*(2*l))^4) := by
      filter_upwards [hg,hG,hl,hj] with _ m g d i
      exact (average_ball m g ⟨by rarith [d.1], by rarith [d.2]⟩ i.norm).symm
    ugrow [e,hu.lnorm.lintegral_real]
  let v : Hy (X → ℝ) := fun y => ∫ x in closedBall y l ∩ F, ‖f x‖
  have w : v ≲g[subp, L1 μ(D)] Z * (P*l^4) := by
    refine gate.lscaleOn (· ∈ D) (.of_forall (ae_restrict_mem measurableSet_closedBall)) ?_
    intro y hy
    by_cases hn : Ev ((closedBall y l ∩ F).Nonempty)
    · unfold v u
      ugrow [(h y hy hn).lnorm.lintegral_real]
    · have e : Ev (v y = 0) := (ev_not.mpr hn).mono
        (fun h => by unfold v; rw [not_nonempty_iff_eq_empty.mp h,setIntegral_empty])
      ugrow [e]
  refine .lof_integral (hi.mono fun h => h.norm) ?_
  have e : Ev ((∫ y in D, v y) = (∫ x in F, ‖f x‖) * (2*l)^4) := by
    filter_upwards [hf,hF,hl,hi] with _ m f d i
    exact (average_ball m f ⟨d.1.le, by rarith [d.2]⟩ i.norm).symm
  ugrow [e,w.lintegral_real,hl.mono And.left]

omit [Early] in
lemma Tube.twoBall (T : Tube g d R l t A) {y : Hy X}
    (h : Ev ((closedBall y l ∩ thickening t A).Nonempty)) :
    Ev (closedBall y (2*l) ⊆ thickening (4*l) A) := by
  filter_upwards [h,T.thin] with _ h d
  obtain ⟨z,u,w⟩ := h
  obtain ⟨a,m,v⟩ := mem_thickening_iff.mp w
  intro x hx
  refine mem_thickening_iff.mpr ⟨a,m,?_⟩
  rw [mem_closedBall] at u hx
  rarith [dist_triangle x y a,hx,dist_triangle y z a,v,dist_comm y z,u,d.2]

lemma Tube.sharpen (T : Tube g d R l t A) {z : Hy (X → ℝ)}
    (h : Cost subp g⁻¹ z P)
    (meso : (fun x => ‖grad z x‖^2) ≲g[subp, L1 μ(thickening (4*l) A)] l*P) :
    (fun x => ‖grad z x‖^2) ≲g[subp, L1 μ(thickening t A)] (R+t)*P := by
  let F : Hy (Set X) := thickening t A
  let G : Hy (Set X) := thickening (4*l) A
  let f : Hy (X → ℝ) := fun x => ‖grad z x‖^2
  let u : Hy (I → X → ℝ) := J g⁻¹ z
  let w : Hy (X → ℝ) := fun x => ‖Div u x‖ + (f x)/l
  have a := thin_mem T.shell.toThin
  have hl4 : Ev (4*l ≤ 1) := by ugrow [T.tiny]
  have htl : Ev (t ≤ 1) := by ugrow [T.tiny,T.thin.mono And.right]
  have hF : Ev (F ⊆ room 2) := (a.and htl).mono fun ⟨h,l⟩ => by
    simpa only [one_add_one_eq_two] using thicken_room h l
  have hG : Ev (G ⊆ room 2) := (a.and hl4).mono fun ⟨h,l⟩ => by
    simpa only [one_add_one_eq_two] using thicken_room h l
  have dr : TR 0 (Div u) := h.reg.mono Div_reg
  have fc : Ev (Continuous f) := h.tr.mono fun hh => (grad_reg hh).c.norm.pow _
  have wc : Ev (Continuous w) := (fc.and dr.c).mono fun ⟨m,d⟩ => d.norm.add (m.div_const _)
  have wg : w ≲g[subp, L1 μ(G)] P := by
    refine ((expand dr.p dr.c h.div (isCompact_closedBall (0:X) 2)).lsubset hG).lnorm.ladd
      (((meso.lscale (s := l⁻¹) ?_).trans (by ugrow [])))
    intro x; unfold f; ugrow []
  have wi : Ev (Integrable w μ(G)) := (wc.and hG).mono fun ⟨c,s⟩ =>
    (c.continuousOn.integrableOn_compact (isCompact_closedBall ..)).mono_set s
  refine average_pay (.of_forall isOpen_thickening.measurableSet)
    (.of_forall isOpen_thickening.measurableSet) hF hG (ev_and.mpr ⟨T.pos,by ugrow [T.tiny]⟩)
    ((fc.and hF).mono fun ⟨c,s⟩ =>
      (c.continuousOn.integrableOn_compact (isCompact_closedBall ..)).mono_set s)
    wi wg ?_
  intro y hy hc
  let K : Hy (Set X) := closedBall y (2*l)
  let Z : Hy ℝ := ∫ x in K ∩ G, ‖w x‖
  have local_w : w ≲g[subp, L1 μ(K)] Z := by
    have b : w ≲g[subp, L1 μ(K ∩ G)] Z :=
      .lof_integral (wi.mono fun i => IntegrableOn.mono_set i.norm inter_subset_right) (.refl _)
    exact b.lsubset ((T.twoBall hc).mono fun s x hx => ⟨hx,s hx⟩)
  refine (T.flux (P := Z) (u := u)
    (compact_bd (isCompact_closedBall ..) hy)
    (h.reg.mono (fun g i => (g i).d))
    (ev_forall.mpr fun x => (h.cf.air x).nn _)
    (fun i => local_w.lscale ?_)
    (local_w.ldom ?_)).ldom ?_
  · intro x
    unfold w u f J
    vgrow [(h.cf.air x).flux_bd (ei i) (grad z x),T.pos]
  · intro x; unfold w f; vgrow [T.pos]
  · intro x
    unfold f u J
    vgrow [(h.cf.air x).coerc (grad z x)]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces.W
