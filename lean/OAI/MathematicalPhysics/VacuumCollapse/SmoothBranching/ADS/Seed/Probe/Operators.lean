module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIProbe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Wave.SymbolAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.DivAPI

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Probe packet: operator algebra

The raw linearization `L`, its differential compatibility and a
split lift `roll`; `L ∘ roll` is first order with simple symbol `sigma`.
At the nonzero carriers used in the packet, we show symbol exactness
in the residual space:
* active carrier lightlike: the residual readout includes a TT
  obstruction in addition to the compatibility principal operations;
* spacelike carrier (for means): compatibility alone suffices.

We furnish a smooth homotopy from this exactness. Also, lightlike
polarizations lift to the split kernel, with transport along rays
governing the obstruction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Probe

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix PolyFamily VRing

open Filter Set CEFE Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE.Wave ContinuousLinearMap

-- As FastInstances.Normed, also route topology diamonds through normed spaces.

namespace FastTopo

@[reducible] scoped instance (priority := 1300)
    (E : Type) [NormedAddCommGroup E] : TopologicalSpace E :=
  (NormedAddCommGroup.toSeminormedAddCommGroup (E := E)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

end FastTopo

open scoped FastTopo
local notation "X" => V 4
abbrev Smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : X → E) (x : X) := ContDiffAt ℝ ∞ f x

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : X} {w : X → Raw}

lemma Smooth.diff {f : X → E} (h : Smooth f x) : DifferentiableAt ℝ f x :=
  h.differentiableAt (by decide)

lemma Smooth.parts {f : X → E} (h : Smooth f x) : Smooth (parts f) x :=
  cd_parts h

lemma smooth_clm [FiniteDimensional ℝ E] {f : X → E →L[ℝ] F}
    (h : ∀ v, Smooth (fun x => f x v) x) : Smooth f x := by
  -- as Mathlib contDiffOn_clm_apply: identify with columns
  let d := Module.finrank ℝ E
  let e : E ≃L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let q := (e.arrowCongr (1 : F ≃L[ℝ] F)).trans (ContinuousLinearEquiv.piRing (Fin d))
  rw [← Function.id_comp f, ← q.symm_comp_self]
  exact q.symm.contDiff.comp_contDiffAt x (contDiffAt_pi.mpr fun _ => h _)

def lin [FiniteDimensional ℝ E] (f : E → F) (h : IsLinearMap ℝ f) :
    E →L[ℝ] F := (IsLinearMap.mk' f h).toContinuousLinearMap

def axis [FiniteDimensional ℝ E] : X →L[ℝ] E →L[ℝ] Frm E :=
  bi long4
    (fun _ => ⟨fun _ _ => funext fun _ => add_smul ..,
               fun _ _ => funext fun _ => mul_smul ..⟩)
    (fun _ => ⟨fun _ _ => funext fun _ => smul_add ..,
               fun _ _ => funext fun _ => smul_comm ..⟩)

/-! ## First order operators -/

structure Op (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  top : X → Frm E →L[ℝ] F
  low : X → E →L[ℝ] F

namespace Op

variable (D : Op E F) {u v : X → E}

def act (u : X → E) (x : X) := D.top x (parts u x) + D.low x (u x)

def Good (x : X) := Smooth D.top x ∧ Smooth D.low x

lemma smooth (hd : D.Good x) (hu : Smooth u x) : Smooth (D.act u) x :=
  (hd.1.clm_apply hu.parts).add (hd.2.clm_apply hu)

lemma add (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    D.act (u + v) x = D.act u x + D.act v x := by
  simp only [act, parts_add hu hv, Pi.add_apply, map_add]
  exact add_add_add_comm ..

lemma sub (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    D.act (u - v) x = D.act u x - D.act v x := by
  rw [eq_sub_iff_add_eq, ← D.add (hu.sub hv) hv, sub_add_cancel]

lemma smul (c : ℝ) (u : X → E) : D.act (c • u) x = c • D.act u x := by
  rw [act, parts_smul, map_smul, Pi.smul_apply, map_smul, ← smul_add]; rfl

lemma congr (h : u =ᶠ[𝓝 x] v) : D.act u x = D.act v x := by
  rw [act, parts_congr h, h.eq_of_nhds]; rfl

lemma zero : D.act 0 x = 0 := by
  rw [act, parts_zero, Pi.zero_apply, map_zero, map_zero, add_zero]

variable [FiniteDimensional ℝ E]

def sym (x k : X) : E →L[ℝ] F := (D.top x).comp (axis k)

lemma smooth_sym (hd : D.Good x) {k : X → X} (hk : Smooth k x) :
    Smooth (fun x => D.sym x (k x)) x :=
  hd.1.clm_comp ((axis (E := E)).contDiff.comp_contDiffAt x hk)

lemma weight {c : X → ℝ} (hc : DifferentiableAt ℝ c x) (hu : DifferentiableAt ℝ u x) :
    D.act (fun x => c x • u x) x =
      D.sym x (parts c x) (u x) + c x • D.act u x := by
  have h : parts (fun x => c x • u x) x =
      axis (parts c x) (u x) + c x • parts u x :=
    funext fun _ => pd_fun_smul hc hu
  rw [act, h, map_add, map_smul, map_smul, add_assoc, ← smul_add]
  rfl

end Op

def L (w : X → Raw) : Op Raw Errors := ⟨fun _ => slope, fun x => duet (w x)⟩

lemma L_act (y : X → Raw) : (L w).act y = ripple w y := rfl

lemma good_L (hw : Smooth w x) : (L w).Good x :=
  ⟨contDiffAt_const, duet.contDiff.comp_contDiffAt x hw⟩

/-! ## Compatibility

The nonlinear mismatch obeys a Bianchi identity: an outgoing
operator C(W) applied to it vanishes. We include both the
differential checks and the algebraic "low slot" test. Precisely,
C(W) = compatTop ∂ − compat(W), and the differential part vanishes
in the low slot.

Polarize to first and mixed order. In particular when the background
W is exact, the ripple L = L(W) satisfies C(W)L = 0. Further, C(W)
applied to the mixed term duet(y,z) is bilinear in the variations y,z,
with one factor a ripple.
-/

abbrev High := X × DivRes
abbrev Checks := High × LorAlg

def dW (w : Raw) (r : Res) :=
  w22 slotAct r.F (map₂ (fun v => (v, 0)) w.r) - w13 slotAct w.A r.W

def div0 (w : Raw) (r : Res) : DivRes :=
  (map₂ (fun f : TAlg => f.act w.I) r.F - w11 TAlg.act w.A r.E,
   w12 couple r.E (map₂ (fun v => (v, 0)) w.r) + (fun i => couple w.I (r.W i)) -
     w12 TAlg.br w.A r.F,
   dW w r)

private lemma div0_eq (w : Raw) (r : Res) : w.div 0 r 0 = div0 w r := by
  have a : w13 feed r.E 0 = 0 := by vring
  have b : feed w.I 0 = 0 := by vring
  have c : algErr w.I 0 0 = 0 := by vring
  unfold Raw.div divModel
  simp only [a, Prod.fst_zero, Prod.snd_zero, b, c, add_zero]
  rfl

def compatCoeff (w : Raw) (r : Errors) : Checks :=
  ((fun i => 2 * w.I.dot (r.2.E i), div0 w r.2),
   lowSlot (legs w.A) r.2.H)

def compat : Raw →L[ℝ] Errors →L[ℝ] Checks :=
  bi compatCoeff (fun _ => by poly_fam) (fun _ => by poly_fam)

def compatTop : Frm Errors →L[ℝ] Checks :=
  lin (fun p => ((fun i => (p i).1, divOf (fun i => (p i).2)), 0))
    (by poly_fam)

def C (w : X → Raw) : Op Errors Checks :=
  ⟨fun _ => compatTop, fun x => -compat (w x)⟩

lemma good_C (hw : Smooth w x) : (C w).Good x :=
  ⟨contDiffAt_const, (compat.contDiff.comp_contDiffAt x hw).neg⟩

private lemma smooth_M (hw : Smooth w x) : Smooth (mismatch 0 w) x := by
  unfold Smooth
  poly_fam [parts]
  all_goals first | exact hw | apply cd_parts; poly_fam; exact hw

lemma parts_const (a : E) : parts (fun _ => a) x = 0 := funext fun _ => pd_const _

lemma Smooth.plus {u v : X → E} (hu : Smooth u x) (hv : Smooth v x) :
    Smooth (u + v) x := hu.add hv

lemma Smooth.nDiff {u : X → E} (h : Smooth u x) :
    ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ u t :=
  ((h.of_le (show 1 ≤ (∞ : ℕ∞ω) by decide)).eventually (by decide)).mono
    fun _ g => g.differentiableAt (by decide)

variable {y z : X → Raw}

lemma C_act (r : X → Errors) :
    (C w).act r x = compatTop (parts r x) + -(compat (w x) (r x)) := rfl

private lemma shift_C (r : X → Errors) :
    (C w).act r x = (C (w + y)).act r x + compat (y x) (r x) := by
  rw [C_act, C_act, Pi.add_apply]
  rw [map_add, add_apply, neg_add, add_assoc, add_assoc, neg_add_cancel, add_zero]

lemma smooth_ripple (hw : Smooth w x) (hy : Smooth y x) :
    Smooth (ripple w y) x := by
  rw [← L_act]; exact Op.smooth _ (good_L hw) hy

private lemma ripple_shift :
    ripple (w + y) z x = ripple w z x + duet (y x) (z x) := by
  simp only [ripple, Pi.add_apply, map_add, add_apply, add_assoc]

private lemma evenOdd (a b : E) :
    (2 : ℝ)⁻¹ • ((a + b) - (-a + b)) = a := by
  rw [add_sub_add_right_eq_sub, sub_neg_eq_add, ← two_smul ℝ]
  exact inv_smul_smul₀ (by norm_num) _

section
variable [DivAPI]

private lemma nonlinear (hw : Smooth w x) :
    compatTop (parts (mismatch 0 w) x) = compat (w x) (mismatch 0 w x) := by
  have dm := (smooth_M hw).diff
  refine Prod.ext (Prod.ext (funext fun i => ?_) ?_) ?_
  · change (pd i (mismatch 0 w) x).1 = 2 * (w x).I.dot
      (pd i (fun t => (w t).I) x + ((w x).A i).act (w x).I)
    rw [← pd_fst dm]
    let b := bi Tcr.dot (fun _ => by poly_fam) (fun _ => by poly_fam)
    let f := fun t => (w t).I
    have df : DifferentiableAt ℝ f x := hw.diff.fst
    change pd i (fun t => b (f t) (f t) - 0) _ = 2 * (f x).dot (pd i f x + _)
    simp only [sub_zero]
    have hf : DifferentiableAt ℝ (fun x => b (f x)) x := b.differentiableAt.comp x df
    rw [pd_clm_apply hf df, pd_clm_comp b df]
    change (pd i f x).dot (f x) + (f x).dot _ = 2 * (f x).dot (_ + TAlg.act _ (f x))
    generalize f x = y, (w x).A i = a, pd i f x = v
    vring
  · have h : (fun i => (parts (mismatch 0 w) x i).2) =
        parts (fun t => unsplitAt w t 0) x :=
      funext fun _ => (pd_snd dm).symm
    change divOf _ = div0 _ _
    rw [h]
    have g := DivAPI.div_raw (hw.of_le (by decide)) (Y := 0) (differentiableAt_const (0 : Current)) 0
    rw [srcErrAt, parts_zero] at g
    simp only [Pi.zero_apply] at g
    rw [show srcErr (w x).I (w x).A 0 0 (d₃ 0) = 0 by vring, div0_eq] at g
    exact g
  · change 0 = lowSlot _ (resH _ _ _ _)
    rw [resH, show hTarget (w x).I.Ω 0 = 0 by vring, sub_zero, lowSlot_hWedge]

private lemma cubic (a : Raw) :
    compat a ((2 : ℝ)⁻¹ • duet a a) = 0 := by
  have h (x : X) : mismatch 0 (fun _ => a) x = (2 : ℝ)⁻¹ • duet a a := by
    rw [mismatch_zero_κ (differentiableAt_const _),
      parts_const, map_zero, zero_add]
  have e := nonlinear (w := fun _ => a) (x := 0) contDiffAt_const
  rw [funext h, parts_const, map_zero] at e
  exact e.symm

lemma compatibility (hw : Smooth w x) (hy : Smooth y x) :
    (C w).act (ripple w y) x = compat (y x) (mismatch 0 w x) := by
  have aux {z : X → Raw} (hz : Smooth z x) :
      (C w).act (mismatch 0 (w + z)) x =
        compat (z x) (mismatch 0 w x) + compat (z x) (ripple w z x) := by
    have h : (C (w + z)).act (mismatch 0 (w + z)) x = 0 := by
      rw [C_act]
      rw [nonlinear (hw.plus hz), add_neg_cancel]
    rw [shift_C (y := z), h, zero_add, mismatch_add hw.diff hz.diff, map_add, cubic, add_zero, map_add]
  have hn : Smooth ((-1 : ℝ) • y) x := hy.const_smul (-1 : ℝ)
  have c : ripple w y =ᶠ[𝓝 x]
      (2 : ℝ)⁻¹ • (mismatch 0 (w + y) - mismatch 0 (w + (-1 : ℝ) • y)) := by
    filter_upwards [hw.nDiff, hy.nDiff] with _ dw dy
    rw [Pi.smul_apply, Pi.sub_apply]
    exact ripple_of_mismatch dw dy
  rw [(C w).congr c, Op.smul, Op.sub _ (smooth_M (hw.plus hy)).diff
    (smooth_M (hw.plus hn)).diff, aux hy, aux hn, Pi.smul_apply,
    ripple_smul, neg_one_smul, neg_one_smul, map_neg, neg_apply, neg_apply, map_neg, neg_neg, evenOdd]

lemma compatibility_duet (hw : Smooth w x) (hy : Smooth y x) (hz : Smooth z x) :
    (C w).act (fun x => duet (y x) (z x)) x =
      compat (z x) (ripple w y x) + compat (y x) (ripple w z x) := by
  have hn : Smooth ((-1 : ℝ) • y) x := hy.const_smul (-1 : ℝ)
  have e : (fun x => duet (y x) (z x)) =
      (2 : ℝ)⁻¹ • (ripple (w + y) z - ripple (w + (-1 : ℝ) • y) z) := by
    funext x
    rw [Pi.smul_apply, Pi.sub_apply, ripple_shift, ripple_shift, Pi.smul_apply, neg_one_smul,
      map_neg, neg_apply, add_comm (ripple ..), add_comm (ripple ..), evenOdd]
  rw [e, Op.smul, Op.sub _ (smooth_ripple (hw.plus hy) hz).diff
    (smooth_ripple (hw.plus hn) hz).diff]
  rw [shift_C (y := y), compatibility (hw.plus hy) hz,
      shift_C (y := (-1 : ℝ) • y), compatibility (hw.plus hn) hz,
      add_sub_add_comm, smul_add, ← map_sub, ← map_smul, ← ripple_of_mismatch hw.diff hy.diff]
  rw [ripple_shift, ripple_shift, Pi.smul_apply, neg_one_smul, map_neg, neg_apply, map_neg,
    neg_apply, map_add, map_add, map_neg, neg_add, neg_neg, evenOdd]

end

/-! ## Pre-composing with zeroth order maps -/

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace Op

variable (D : Op E F)

def link [FiniteDimensional ℝ G] (t : G →L[ℝ] E) : Frm G →L[ℝ] Frm E :=
  lin (fun p i => t (p i)) ⟨fun _ _ => funext fun _ => map_add ..,
                             fun _ _ => funext fun _ => map_smul ..⟩

def chain [FiniteDimensional ℝ G] (q : Frm (G →L[ℝ] E)) : G →L[ℝ] Frm E :=
  lin (fun v i => q i v) ⟨fun _ _ => funext fun _ => map_add ..,
                           fun _ _ => funext fun _ => map_smul ..⟩

variable [FiniteDimensional ℝ G]

def pre (T : X → G →L[ℝ] E) : Op G F :=
  ⟨fun x => (D.top x).comp (link (T x)),
   fun x => (D.top x).comp (chain (parts T x)) + (D.low x).comp (T x)⟩

variable {T : X → G →L[ℝ] E}

lemma good_pre (hd : D.Good x) (ht : Smooth T x) : (D.pre T).Good x := by
  have l : Smooth (fun x => link (T x)) x :=
    smooth_clm fun p => contDiffAt_pi.mpr fun i => ht.clm_apply contDiffAt_const
  have c : Smooth (fun x => chain (parts T x)) x :=
    smooth_clm fun v => contDiffAt_pi.mpr fun i =>
      (contDiffAt_pi.mp ht.parts i).clm_apply contDiffAt_const
  exact ⟨hd.1.clm_comp l, (hd.1.clm_comp c).add (hd.2.clm_comp ht)⟩

lemma act_pre (ht : Smooth T x) {u : X → G} (hu : Smooth u x) :
    (D.pre T).act u x = D.act (fun x => T x (u x)) x := by
  have e : parts (fun x => T x (u x)) x =
      chain (parts T x) (u x) + link (T x) (parts u x) :=
    funext fun _ => pd_clm_apply ht.diff hu.diff
  simp only [pre, act, e, map_add, add_apply, comp_apply]
  exact (add_assoc ..).symm.trans (congrArg (· + _) (add_comm ..))

lemma sym_pre [FiniteDimensional ℝ E] (k : X) (v : G) :
    (D.pre T).sym x k v = D.sym x k (T x v) := by
  have e : link (T x) (axis k v) = axis k (T x v) :=
    funext fun i => map_smul (T x) (k i) v
  exact congrArg (D.top x) e

end Op

/-! ## Potential slots and cancellation -/

def wheel : Frm Split →L[ℝ] Raw :=
  lin (fun p => (0, 0, d₁ (fun i => (p i).a))) (by poly_fam)

def rolled (w : Raw) (v : Split) : Raw :=
  (v.I, v.U + insertJ₁ w.I v.a, v.b + w11 TAlg.op w.A v.a)

def rolledL (w : Raw) : Split →L[ℝ] Raw :=
  lin (rolled w) (by poly_fam)

/-- Map split slots to a raw variation. Only the potential is
differentiated (in the curvature slot). -/
def roll (w : X → Raw) : Op Split Raw :=
  ⟨fun _ => wheel, fun x => rolledL (w x)⟩

lemma good_roll (hw : Smooth w x) : (roll w).Good x := by
  refine ⟨contDiffAt_const, smooth_clm fun v => ?_⟩
  change ContDiffAt ℝ ∞ (fun x => rolled (w x) v) x
  poly_fam; exact hw

/-- Split operator `L ∘ roll` in first order form. -/
def plow (w : X → Raw) : Op Split Errors :=
  let D := (L w).pre (roll w).low
  ⟨fun x => ((L w).low x).comp wheel + D.top x, D.low⟩

lemma good_plow (hw : Smooth w x) : (plow w).Good x := by
  have h := (L w).good_pre (good_L hw) (good_roll hw).2
  exact ⟨((good_L hw).2.clm_comp contDiffAt_const).add h.1, h.2⟩

private lemma cancel (p : Frm (Frm Split)) (h : ∀ i j, p i j = p j i) :
    slope (fun i => wheel (p i)) = 0 := by
  have g (q : Frm (Frm Split)) :
      slope (fun i => wheel (fun j => (2 : ℝ)⁻¹ • (q i j + q j i))) = 0 := by vring
  have e (i j) : (2 : ℝ)⁻¹ • (p i j + p j i) = p i j := by
    rw [← h i j, ← two_smul ℝ]
    exact inv_smul_smul₀ (by norm_num) _
  simpa only [e] using g p

private lemma sym_parts {u : X → E} (hu : Smooth u x) (i j : Fin 4) :
    parts (parts u) x i j = parts (parts u) x j i :=
  (pd_apply hu.parts.diff j).symm.trans
    ((pd_comm (hu.of_le (by decide)) i j).trans (pd_apply hu.parts.diff i))

lemma L_roll (hw : Smooth w x) {u : X → Split} (hu : Smooth u x) :
    (L w).act ((roll w).act u) x = (plow w).act u x := by
  let v := fun x => wheel (parts u x)
  have dv : DifferentiableAt ℝ v x := wheel.differentiableAt.comp x hu.parts.diff
  have dt := (good_roll hw).2
  have h : (L w).act v x = (L w).low x (v x) := by
    have e : parts v x = fun i => wheel (parts (parts u) x i) :=
      funext fun _ => pd_clm_comp wheel hu.parts.diff
    rw [Op.act, e, show (L w).top x = slope from rfl, cancel _ (sym_parts hu), zero_add]
  rw [show (roll w).act u = v + fun x => (roll w).low x (u x) from rfl,
      Op.add _ dv (dt.diff.clm_apply hu.diff), h, ← Op.act_pre _ dt hu]
  simp only [plow, Op.act, add_apply, comp_apply, v, add_assoc]

def wedge₂ [FiniteDimensional ℝ E] (k : X) (a : Two E) := d₂ (axis k a)

def sigma (w : Raw) (k : X) : Split →L[ℝ] Errors :=
  lin (fun v => (0, long4 k v.I, wedgeK k v.U, wedge₂ k v.b, kin w.cof k v.a)) (by poly_fam)

lemma roll_sym (k : X) (v : Split) :
    (roll w).sym x k v = (0, 0, wedgeK k v.a) := rfl

-- The k ∧ a contribution to F resp. G cancels the k wedge of
-- insertJ resp. A.op wedge a in the zeroth order lift.

private lemma sigma_aux (w : Raw) (k : X) (v : Split) :
    duet w (0, 0, wedgeK k v.a) + slope (axis k (rolled w v)) = sigma w k v := by
  erw [duet_apply]
  vring

lemma plow_sym (k : X) : (plow w).sym x k = sigma (w x) k := by
  refine ContinuousLinearMap.ext fun v => ?_
  change duet (w x) (0, 0, wedgeK k v.a) +
      ((L w).pre (roll w).low).sym x k v = _
  rw [Op.sym_pre]
  exact sigma_aux _ _ _

lemma smooth_sigma {k : X → X} (hw : Smooth w x) (hk : Smooth k x) :
    Smooth (fun x => sigma (w x) (k x)) x := by
  simpa only [plow_sym] using (plow w).smooth_sym (good_plow hw) hk

/-! ## Carrier symbol complex

At covector k, combine the compatibility principal readout
(including low slot) with a possible TT obstruction. Establish
middle exactness using exterior algebra in the first slots and
kinetic symbol properties in H.
-/

def tests (w : Raw) (k : X) : Errors →L[ℝ] Checks :=
  ((fst ℝ ..).comp (compatTop.comp (axis k))).prod
    ((snd ℝ ..).comp (compat w))

lemma smooth_tests {k : X → X} (hw : Smooth w x) (hk : Smooth k x) :
    Smooth (fun x => tests (w x) (k x)) x := by
  refine smooth_clm fun r => ?_
  have a := (axis (E:=Errors)).contDiff.comp_contDiffAt x hk
  have h := compatTop.contDiff.comp_contDiffAt x (a.clm_apply (contDiffAt_const (c:=r)))
  have b := compat.contDiff.comp_contDiffAt x hw
  exact h.fst.prodMk (b.clm_apply contDiffAt_const).snd

lemma tests_split (k : X) (r : Errors) :
    tests (w x) k r = (((C w).sym x k r).1, (compat (w x) r).2) := rfl

lemma test_low (r : X → Errors) :
    (compat (w x) (r x)).2 = -((C w).act r x).2 := by
  rw [C_act, Prod.snd_add, Prod.snd_neg,
    show (compatTop (parts r x)).2 = 0 from rfl, zero_add, neg_neg]

lemma tests_apply (w : Raw) (k : X) (r : Errors) :
    tests w k r = (
      (long4 k r.1, wedgeK k r.2.E, wedge₂ k r.2.F, contract4 k r.2.G, contract4 k r.2.H),
      lowSlot (colegs w.cof) r.2.H) := rfl

lemma sigma_apply (w : Raw) (k : X) (v : Split) :
    sigma w k v =
      (0, long4 k v.I, wedgeK k v.U, wedge₂ k v.b, kin w.cof k v.a) := rfl

lemma tests_sigma (w : Raw) (k : X) (v : Split) :
    tests w k (sigma w k v) = 0 := by
  simp only [sigma_apply]
  vring

private def interior₂ (v : X) (f : Two E) : Frm E :=
  fun i => contract4 v fun j => f.get j i

private def interior₃ (v : X) (g : Tri E) : Two E :=
  let r := wedgeK v g
  (-r.2, -r.1)

private lemma cartanE (v k : X) (e : Frm Tcr) :
    long4 k (contract4 v e) + interior₂ v (wedgeK k e) =
      contract4 v k • e := by vring

private lemma cartanF (v k : X) (f : Two TAlg) :
    wedgeK k (interior₂ v f) + interior₃ v (wedge₂ k f) =
      contract4 v k • f := by vring

private lemma cartanG (v k : X) (g : Tri LorAlg) :
    wedge₂ k (interior₃ v g) + long4 v (contract4 k g) =
      contract4 v k • g := by vring

lemma contract_sum (k : X) (a : Frm E) :
    contract4 k a = ∑ i, k i • a i := by
  rw [Fin.sum_univ_four]; rfl

private lemma unit_cov {k : X} (hk : k ≠ 0) : ∃ v : X, contract4 v k = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra! h
    exact hk (funext h)
  exact ⟨Pi.single i (k i)⁻¹, by simp [contract_sum, Pi.single_apply, hi]⟩

set_option backward.isDefEq.respectTransparency.types false in
private lemma deRham {w : Raw} {k : X} (hk : k ≠ 0)
    {r : Errors} (h : tests w k r = 0)
    (ha : lowSlot (colegs w.cof) r.2.H = 0 → contract4 k r.2.H = 0 →
      ∃ a, kin w.cof k a = r.2.H) :
    ∃ v, sigma w k v = r := by
  rw [tests_apply] at h
  change _ = ((0, 0, 0, 0, 0), 0) at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨⟨hs, he, hf, hg, hh⟩, hl⟩ := h
  obtain ⟨a, hk'⟩ := ha hl hh
  obtain ⟨v, hv⟩ := unit_cov hk
  have zs : r.1 = 0 := by
    by_contra hn
    exact hk (funext fun i => (mul_eq_zero.mp (congrFun hs i)).resolve_right hn)
  have e := cartanE v k r.2.E
  have f := cartanF v k r.2.F
  have g := cartanG v k r.2.G
  rw [hv, one_smul, he, show interior₂ v (0 : Two Tcr) = 0 by vring, add_zero] at e
  rw [hv, one_smul, hf, show interior₃ v (0 : Tri TAlg) = 0 by vring, add_zero] at f
  rw [hv, one_smul, hg, show long4 v (0 : LorAlg) = 0 by vring, add_zero] at g
  use (contract4 v r.2.E, interior₂ v r.2.F, interior₃ v r.2.G, a)
  simp only [sigma_apply, Split.I, Split.U, Split.b, Split.a, e, f, g, hk', ← zs]; rfl

def block (w : Raw) (n : V 3) :=
  lin (fun r : Errors => obstruction w.cof n r.2.H) (by poly_fam)

def outgoing (w : Raw) (k : X) (o : Errors →L[ℝ] Pol) :=
  (tests w k).prod o

lemma smooth_outgoing {k : X → X} {o : X → (Errors →L[ℝ] Pol)}
    (hw : Smooth w x) (hk : Smooth k x) (ho : Smooth o x) :
    Smooth (fun x => outgoing (w x) (k x) (o x)) x :=
  smooth_clm fun _ =>
    ((smooth_tests hw hk).clm_apply contDiffAt_const).prodMk (ho.clm_apply contDiffAt_const)

structure ExactPair (A : E →L[ℝ] F) (B : F →L[ℝ] G) : Prop where
  zero (v : E) : B (A v) = 0
  exact (v : F) : B v = 0 → ∃ u, A u = v

def Exact (w : Raw) (k : X) (o : Errors →L[ℝ] Pol) :=
  ExactPair (sigma w k) (outgoing w k o)

lemma exact_spacelike [KineticAPI] {w : Raw} (hw : w.cof.det ≠ 0)
    {k : X} (hk : k ≠ 0) (hq : quad w.cof k ≠ 0) : Exact w k 0 := by
  refine ⟨fun v => Prod.ext (tests_sigma _ _ v) rfl, fun r h => ?_⟩
  refine deRham hk (congrArg Prod.fst h) fun hl hd => ?_
  have h : IsLinearMap ℝ (kin w.cof k) := by poly_fam
  use (quad w.cof k)⁻¹ • pole w.cof k r.2.H
  rw [h.map_smul, KineticAPI.kin_pole hw hl hd, inv_smul_smul₀ hq]

structure Null (w : Raw) (k : X) (t : ℝ) (n : V 3) : Prop where
  det : w.cof.det ≠ 0
  nonzero : k ≠ 0
  rate : t ≠ 0
  unit : dot n n = 1
  freq : k = freq w.cof t n

lemma Null.exact [KineticAPI] {w : Raw} {k : X} {t : ℝ} {n : V 3} (h : Null w k t n) :
    Exact w k (block w n) := by
  obtain ⟨hw, hk, ht, hn, rfl⟩ := h
  constructor
  · intro v
    exact Prod.ext (tests_sigma _ _ v)
      (KineticAPI.obstruction_kin hw t hn v.a)
  · intro r he
    have hb : obstruction w.cof n r.2.H = 0 := congrArg Prod.snd he
    refine deRham hk (congrArg Prod.fst he) fun hl hd => ?_
    use nullSolve w.cof t n r.2.H
    rw [KineticAPI.kin_nullSolve hw ht hn hl hd, hb,
      (KineticAPI.linear_obstructLift w.cof n).map_zero, sub_zero]

lemma Smooth.cof (hw : Smooth w x) : Smooth (fun x => (w x).cof) x := by
  unfold Smooth; poly_fam; exact hw

lemma block_apply (w : Raw) (n : V 3) (r : Errors) :
    block w n r = obstruction w.cof n r.2.H := rfl

lemma smooth_block [KineticAPI] {n : X → V 3} (hw : Smooth w x)
    (hd : (w x).cof.det ≠ 0) (hn : Smooth n x) :
    Smooth (fun x => block (w x) (n x)) x := by
  refine smooth_clm fun r => ?_
  have c := hn.prodMk (contDiffAt_const (c := r.2.H))
  simp only [block_apply]
  have h := hw.cof.prodMk c
  exact (KineticAPI.cd_obstruction ∞ ((w x).cof, n x, r.2.H) hd).comp x h

/-! ## Smooth homotopy

In finite dimensional spaces (with their given norms) choose an
auxiliary dot product. Two sequential arrows A,B exact in the middle
give a Laplacian AA* + B*B which is invertible. Thus we also have
smooth dependence in a family of exact pairs.
-/

namespace Homotopy

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

open Module

def pair (v w : E) :=
  ∑ i, (finBasis ℝ E).coord i v * (finBasis ℝ E).coord i w

lemma flip (v w : E) : pair v w = pair w v :=
  Finset.sum_congr rfl fun _ _ => mul_comm ..

lemma positive {v : E} (h : pair v v = 0) : v = 0 := by
  apply (finBasis ℝ E).repr.injective
  rw [map_zero]
  refine Finsupp.ext fun i => ?_
  have g := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => mul_self_nonneg _)).mp h i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp g

def ip (v : E) : E →ₗ[ℝ] ℝ where
  toFun := pair v
  map_add' _ _ := by simp only [pair, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' c _ := by simp only [pair, map_smul, RingHom.id_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm c]

def adj : (E →L[ℝ] F) →L[ℝ] F →L[ℝ] E :=
  let b := finBasis ℝ E
  bi (fun A v => b.equivFun.symm fun i => pair v (A (b i)))
    (fun v => ⟨fun _ _ => by
                  rw [← map_add]; exact congrArg _ (funext fun _ => (ip v).map_add ..),
               fun _ _ => by
                  rw [← map_smul]; exact congrArg _ (funext fun _ => (ip v).map_smul ..)⟩)
    (fun A => by
      simp only [flip _ (A _)]
      constructor
      · intro v w; rw [← map_add]; exact congrArg _ (funext fun _ => (ip _).map_add ..)
      · intro c v; rw [← map_smul]; exact congrArg _ (funext fun _ => (ip _).map_smul ..))

lemma transfer (A : E →L[ℝ] F) (u : E) (v : F) :
    pair u (adj A v) = pair v (A u) := by
  let b := finBasis ℝ E
  change (∑ i, b.repr u i * b.equivFun (b.equivFun.symm _) i) = ip v (A u)
  simp only [LinearEquiv.apply_symm_apply]
  conv_rhs => rw [← b.sum_repr u, map_sum, map_sum]
  simp only [map_smul]; rfl

variable (A : E →L[ℝ] F) (B : F →L[ℝ] G)

def lap := A.comp (adj A) + (adj B).comp B

def pre := (adj A).comp (lap A B).inverse
def post := (lap A B).inverse.comp (adj B)

variable {A B}

lemma nonneg (v : E) : 0 ≤ pair v v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma inj (h : ExactPair A B) : Function.Injective (lap A B) := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv => positive ?_
  change A (adj A v) + adj B (B v) = 0 at hv
  have g := congrArg (ip v) hv
  rw [map_add, map_zero] at g
  change pair v _ + pair v _ = 0 at g
  rw [← transfer, transfer B] at g
  obtain ⟨ha, hb⟩ := (add_eq_zero_iff_of_nonneg (nonneg _) (nonneg _)).mp g
  obtain ⟨u, hu⟩ := h.exact v (positive hb)
  rw [← transfer A u v |>.trans (congrArg (pair v) hu), positive ha]
  exact (ip u).map_zero

lemma equiv (h : ExactPair A B) : ∃ e : F ≃L[ℝ] F, lap A B = e :=
  ⟨(LinearEquiv.ofInjectiveEndo (lap A B).toLinearMap (inj h)).toContinuousLinearEquiv, rfl⟩

lemma adj_zero (h : ExactPair A B) (g : G) : adj A (adj B g) = 0 := by
  apply positive
  rw [transfer A, flip, transfer B, h.zero]
  exact (ip g).map_zero

lemma contract (h : ExactPair A B) (v : F) :
    v - A (pre A B v) = post A B (B v) := by
  let w := (lap A B).inverse v
  have inv (v : F) : lap A B ((lap A B).inverse v) = v := by
    obtain ⟨e, he⟩ := equiv h
    rw [he, inverse_equiv]
    exact e.apply_symm_apply v
  apply inj h
  rw [post, comp_apply, inv, map_sub]
  have hu : adj A v = adj A (A (pre A B v)) := by
    have g : A (pre A B v) + adj B (B w) = v := inv v
    calc
      _ = adj A (A (pre A B v) + adj B (B w)) := congrArg _ g.symm
      _ = _ := by rw [map_add, adj_zero h, add_zero]
  simp only [lap, add_apply, comp_apply]
  rw [h.zero, map_zero, add_zero, hu, add_sub_cancel_left]

lemma smooth {A : X → (E →L[ℝ] F)} {B : X → (F →L[ℝ] G)}
    (ha : Smooth A x) (hb : Smooth B x) (h : ExactPair (A x) (B x)) :
    Smooth (fun x => pre (A x) (B x)) x ∧ Smooth (fun x => post (A x) (B x)) x := by
  have a := (adj (E:=E) (F:=F)).contDiff.comp_contDiffAt x ha
  have b := (adj (E:=F) (F:=G)).contDiff.comp_contDiffAt x hb
  have l : Smooth (fun x => lap (A x) (B x)) x :=
    (ha.clm_comp a).add (b.clm_comp hb)
  obtain ⟨e, he⟩ := equiv h
  let := FiniteDimensional.complete ℝ F
  have hi := contDiffAt_map_inverse (n := ∞) e
  rw [← he] at hi
  have c := hi.comp x l
  exact ⟨a.clm_comp c, c.clm_comp b⟩

end Homotopy

/-! ## Polarization and transport -/

def polarization (w : Raw) (t : ℝ) (n : V 3) : Pol →L[ℝ] Split :=
  lin (fun v => (0, 0, 0, waveA w.cof t n v)) (by poly_fam)

lemma smooth_polarization {t : X → ℝ} {n : X → V 3}
    (hw : Smooth w x) (ht : Smooth t x) (hn : Smooth n x) :
    Smooth (fun x => polarization (w x) (t x) (n x)) x := by
  refine smooth_clm fun v => ?_
  change ContDiffAt ℝ ∞ (fun x => (show Split from
    (0, 0, 0, waveA (w x).cof (t x) (n x) v))) x
  poly_fam
  · exact hw
  · exact ht
  · exact hn

lemma Null.kernel [LiftAPI] {w : Raw} {k : X} {t : ℝ} {n : V 3}
    (h : Null w k t n) (v : Pol) :
    sigma w k (polarization w t n v) = 0 := by
  have z : sigma w k 0 = 0 := map_zero _
  rw [sigma_apply] at z ⊢
  refine Prod.ext rfl (Prod.ext (congrArg (·.2.E) z)
    (Prod.ext (congrArg (·.2.F) z) (Prod.ext (congrArg (·.2.G) z) ?_)))
  rw [h.freq]
  exact LiftAPI.kin_wave _ _ h.unit v

lemma crossing [KineticAPI] {w : Raw} (hw : w.cof.det ≠ 0)
    (p : X) (t : ℝ) {n : V 3} (hn : dot n n = 1) (v : Pol) :
    block w n (sigma w p (polarization w t n v)) =
      (-contract4 p (ray w.cof t n)) • tt n v := by
  rw [block_apply, sigma_apply]
  exact KineticAPI.obstruction_wave hw p t hn v

lemma tt_block [KineticAPI] (w : Raw) {n : V 3} (hn : dot n n = 1) (r : Errors) :
    tt n (block w n r) = block w n r := by
  rw [block_apply, KineticAPI.tt_obstruction _ hn]

lemma linear_tt (n : V 3) : IsLinearMap ℝ (tt n) := by poly_fam

lemma Op.trace [FiniteDimensional ℝ E] (D : Op E F) (o : F →L[ℝ] G)
    (r : X) {π : E → G} (l : IsLinearMap ℝ π)
    (h : ∀ p v, o (D.sym x p v) = (-contract4 p r) • π v)
    (v : X → E) :
    o (D.act v x) = -π (fderiv ℝ v x r) + o (D.low x (v x)) := by
  have e : parts v x = ∑ i, axis (Pi.single i 1) (pd i v x) := by
    funext j
    rw [Finset.sum_apply]
    change pd j v x = ∑ i, (Pi.single i 1 : X) j • pd i v x
    simp [Pi.single_apply]
  rw [act, map_add, e, map_sum, map_sum, fderiv_apply_eq_sum_pd]
  congr 1
  change _ = -((IsLinearMap.mk' π l) _)
  rw [map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  refine (h _ _).trans ?_
  rw [show contract4 (Pi.single i 1) r = r i by simp [contract_sum, Pi.single_apply], neg_smul]
  rfl

variable {t : X → ℝ} {n : X → V 3}

/-- Zeroth order term of projected transport equation. -/
def potential (w : X → Raw) (t : X → ℝ) (n : X → V 3) (x : X) :=
  (block (w x) (n x)).comp
    (((plow w).pre (fun x => polarization (w x) (t x) (n x))).low x)

variable [KineticAPI]

lemma smooth_potential (hw : Smooth w x) (ht : Smooth t x) (hn : Smooth n x)
    (hd : (w x).cof.det ≠ 0) :
    Smooth (potential w t n) x :=
  let h := (plow w).good_pre (good_plow hw) (smooth_polarization hw ht hn)
  (smooth_block hw hd hn).clm_comp h.2

lemma tt_potential (hn : dot (n x) (n x) = 1) (v : Pol) :
    tt (n x) (potential w t n x v) = potential w t n x v := by
  rw [potential, comp_apply, tt_block _ hn]

lemma transport (hw : Smooth w x) (ht : Smooth t x) (hn : Smooth n x)
    (hd : (w x).cof.det ≠ 0) (hu : dot (n x) (n x) = 1)
    {v : X → Pol} (hv : Smooth v x) :
    block (w x) (n x)
      ((plow w).act (fun x => polarization (w x) (t x) (n x) (v x)) x) =
      -tt (n x) (fderiv ℝ v x (ray (w x).cof (t x) (n x))) +
        potential w t n x (v x) := by
  rw [← Op.act_pre _ (smooth_polarization hw ht hn) hv, potential, comp_apply]
  apply Op.trace _ _ _ (linear_tt _)
  intro p u
  rw [Op.sym_pre, plow_sym, crossing hd p _ hu]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Probe
