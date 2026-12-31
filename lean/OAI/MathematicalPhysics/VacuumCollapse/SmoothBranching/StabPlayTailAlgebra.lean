module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.StabPlayTailTangent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabCuspRoll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.LC.WKB
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Gains from the operator on a zoom tail

To leading order the wave operator (after a roll out of expanding
coordinates, then possibly another chart to ray labels) is
`(∂₀ − R) spatial_derivative` in frozen-coefficient convention.
Here are the gains in the symbol, transport rate and residual.
Everything is pointwise in arbitrary input variables, controlled
also for tangents as in `TJetAt`. The last section bounds angular
derivatives of the spatial phase gradient. See V.H5, V.K and V.L3.

* For coefficients `l`, `Nice` packages having a model `R` up
  to gain `η`: the operator looks like
  `-(∂₀ − R)∂_v`, with `v` a spatial direction including the
  mixed coefficient. We use coefficient conditions individually
  (also working for not-necessarily-symmetric principal matrices).
* `of_leading` constructs this on a zoom tail;
  `push` preserves it through suitable space chart changes.
* Thus `symb`, `vel_sp`, `phaseRate_sub`, `transport`, `resid`
  all exhibit gains. See also `resid_j2`, avoiding a mixed Hessian
  hypothesis when using on fields.
* `Timid` is the phase hypothesis (through Hessian order); see
  `TJetAt.timid` to reduce to the single first-order time charge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open WJ SmoothBranching.Frame Ultra Function Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {I : Type*}

local notation "T" => Fin 4

/-- Symmetrized mixed coefficient. -/
def WJ.LC.mix (l : LC I ℝ) (i : T) : ℝ := l.a 0 i + l.a i 0

/-- Defect of the first order part compared with the matrix model. -/
def WJ.LC.flaw (l : LC I ℝ) (R : Matrix I I ℝ) (i : T) : Matrix I I ℝ :=
  l.b i + l.mix i • R

namespace Wedge

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

section
variable [Fintype I]

/-- Rate model with gain `η`. -/
structure Nice (B : Budget) (w η : Hy ℝ)
    (l : Hy (ℝ → X → LC I ℝ)) (R : Hy (ℝ → X → Matrix I I ℝ))
    (x : Hy X) : Prop where
  coeff : TJetAt B w 1 l x
  model : TJetAt B w 1 R x
  /-- All but mixed coefficients. -/
  diag {i j : T} (h : i = 0 ↔ j = 0) :
    TJetAt B w η (fun s y => (l s y).a i j) x
  flaw (i : T) : TJetAt B w η (fun s y => (l s y).flaw (R s y) i) x
  pot : TJetAt B w η (fun s y => (l s y).c) x

end

/-- Phase asymptotically stationary. -/
structure Timid (B : Budget) (w η : Hy ℝ) (ξ : Hy (ℝ → X → Cov))
    (x : Hy X) : Prop where
  cost : TJetAt B w 1 ξ x
  time : TJetAt B w η (fun s y => (ξ s y).1 0) x
  cross {i j : T} (h : ¬ (i = 0 ↔ j = 0)) :
    TJetAt B w η (fun s y => (ξ s y).2 i j) x

variable {B : Budget} {w η a b : Hy ℝ} {x : Hy X}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Operations on `TJetAt` -/

namespace TJetAt

theorem cst (z : E) : TJetAt B w 1 (fun _ _ => z) x := const (by ugrow [])

theorem cong {f g : Hy (ℝ → X → E)} (hf : TJetAt B w a f x)
    (e : Ev (∀ s y, g s y = f s y)) : TJetAt B w a g x := by
  apply hf.congr
  filter_upwards [e] with i hi using .of_forall fun _ => hi _ _

theorem smul₁ {f : Hy (ℝ → X → ℝ)} {g : Hy (ℝ → X → E)}
    (hf : TJetAt B w 1 f x) (hg : TJetAt B w a g x) :
    TJetAt B w a (fun s y => f s y • g s y) x := by
  simpa only [one_mul] using hf.smul hg

theorem smul₁' {f : Hy (ℝ → X → ℝ)} {g : Hy (ℝ → X → E)}
    (hf : TJetAt B w a f x) (hg : TJetAt B w 1 g x) :
    TJetAt B w a (fun s y => f s y • g s y) x := by
  simpa only [mul_one] using hf.smul hg

theorem mul₁ {f g : Hy (ℝ → X → ℝ)}
    (hf : TJetAt B w 1 f x) (hg : TJetAt B w a g x) :
    TJetAt B w a (fun s y => f s y * g s y) x := hf.smul₁ hg

theorem mul₁' {f g : Hy (ℝ → X → ℝ)}
    (hf : TJetAt B w a f x) (hg : TJetAt B w 1 g x) :
    TJetAt B w a (fun s y => f s y * g s y) x := hf.smul₁' hg

section
variable {J K : Type*} [Fintype I] [Fintype J] [Fintype K]
variable {f : Hy (ℝ → X → Matrix I J ℝ)}

theorem entry (hf : TJetAt B w a f x) (i : I) (j : J) :
    TJetAt B w a (fun s y => f s y i j) x :=
  let h : TJetAt B w a (fun s y (i : I) (j : J) => f s y i j) x := hf
  (h.apply i).apply j

theorem matrix (hf : ∀ i j, TJetAt B w a (fun s y => f s y i j) x) :
    TJetAt B w a f x := by
  change TJetAt B w a (fun s y (i : I) (j : J) => f s y i j) x
  exact pi fun i => pi (hf i)

theorem transpose (hf : TJetAt B w a f x) :
    TJetAt B w a (fun s y => (f s y)ᵀ) x :=
  matrix fun i j => hf.entry j i

theorem mat_mul {g : Hy (ℝ → X → Matrix J K ℝ)}
    (hf : TJetAt B w a f x) (hg : TJetAt B w b g x) :
    TJetAt B w (a*b) (fun s y => f s y * g s y) x := hf.bilinear matrixMulB hg

theorem mulVec {g : Hy (ℝ → X → J → ℝ)}
    (hf : TJetAt B w a f x) (hg : TJetAt B w b g x) :
    TJetAt B w (a*b) (fun s y => f s y *ᵥ g s y) x := hf.bilinear mulVecB hg

end

section
variable {z : Hy (V 4)} {f : Hy (ℝ → V 4 → E)}

protected theorem pd (hf : TJetAt B w a f z) (i : T) :
    TJetAt B w a (fun s => pd i (f s)) z :=
  hf.fderiv.map (.apply ℝ E (Pi.single i 1))

protected theorem grad (hf : TJetAt B w a f z) :
    TJetAt B w a (fun s => grad (f s)) z := pi hf.pd

protected theorem j1 (hf : TJetAt B w a f z) :
    TJetAt B w a (fun s => j1 (f s)) z := hf.prodMk hf.grad

protected theorem hess (hf : TJetAt B w a f z) :
    TJetAt B w a (fun s => hess (f s)) z := pi fun i => pi fun j => (hf.pd j).pd i

protected theorem j2 (hf : TJetAt B w a f z) :
    TJetAt B w a (fun s => j2 (f s)) z := hf.j1.prodMk hf.hess

protected theorem jCov {f : Hy (ℝ → V 4 → ℝ)} (hf : TJetAt B w a f z) :
    TJetAt B w a (fun s => jCov (f s)) z := hf.grad.prodMk hf.hess

end

theorem eventually_pd_comm (j i : T) {z : Hy (V 4)} {f : Hy (ℝ → V 4 → E)}
    (hf : TJetAt B w a f z) :
    Ev (∀ᶠ p : ℝ × V 4 in 𝓝 (0, z), pd j (pd i (f p.1)) p.2 = pd i (pd j (f p.1)) p.2) := by
  filter_upwards [hf.cd 2] with n hn
  filter_upwards [hn.eventually (by decide)] with p hp
  exact pd_comm (hp.comp (f := fun y => (p.1, y)) p.2 (contDiffAt_const.prodMk contDiffAt_id)) _ _

theorem timid {z : Hy (V 4)} {f : Hy (ℝ → V 4 → ℝ)}
    (hf : TJetAt B w 1 f z) (ht : TJetAt B w η (fun s => pd 0 (f s)) z) :
    Timid B w η (fun s => jCov (f s)) z where
  cost := hf.jCov
  time := ht
  cross := by
    intro i j h
    by_cases hj : j = 0
    · subst j; exact ht.pd i
    · have : i = 0 := by tauto
      subst i
      exact (ht.pd j).congr (hf.eventually_pd_comm ..)

theorem box {A : Hy (ℝ → X → Mat 4 4)} {q : Hy (ℝ → X → Hess E)}
    (hA : TJetAt B w a A x) (hq : TJetAt B w b q x) :
    TJetAt B w (a*b) (fun s y => boxJet (A s y) (q s y)) x := by
  unfold boxJet
  refine sum (f := fun i s y => ∑ j, A s y i j • q s y i j) fun i _ =>
    sum (f := fun j s y => A s y i j • q s y i j) fun j _ => ?_
  exact (hA.entry i j).smul ((hq.apply i).apply j)

variable [Fintype I] {l : Hy (ℝ → X → LC I ℝ)} {k : Hy (ℝ → X → V 4)}

theorem resid {q : Hy (ℝ → X → Jet2 (I → ℝ))}
    (hl : TJetAt B w a l x) (hq : TJetAt B w b q x) :
    TJetAt B w (a*b) (fun s y => (l s y).resid (q s y)) x := hl.bilinear (LC.residL I ℝ) hq

theorem vec (hl : TJetAt B w a l x) (hk : TJetAt B w b k x) :
    TJetAt B w (a*b) (fun s y => (l s y).vec (k s y)) x :=
  ((hl.fst.add hl.fst.transpose).mulVec hk).neg

theorem tc (hl : TJetAt B w 1 l x) (hk : TJetAt B w 1 k x) :
    TJetAt B w 1 (fun s y => (l s y).tc (k s y)) x := by
  simpa only [one_mul, LC.tc] using (hl.vec hk).apply 0

theorem mix (hl : TJetAt B w a l x) (i : T) :
    TJetAt B w a (fun s y => (l s y).mix i) x :=
  (hl.fst.entry 0 i).add (hl.fst.entry i 0)

theorem flaw {R : Hy (ℝ → X → Matrix I I ℝ)}
    (hl : TJetAt B w a l x) (hR : TJetAt B w 1 R x) (i : T) :
    TJetAt B w a (fun s y => (l s y).flaw (R s y) i) x :=
  (hl.snd.fst.apply i).add ((hl.mix i).smul₁' hR)

theorem wLC (hl : TJetAt B w a l x) :
    TJetAt B w a (fun s y => (l s y).w) x := hl.fst.entry 0 1

variable [DecidableEq I] {r : Hy (ℝ → X → Rates)}

theorem leading (hl : TJetAt B w a l x) (hr : TJetAt B w 1 (fun s y => (r s y).κ) x) :
    TJetAt B w a (fun s y => LC.leading (r s y) (l s y)) x := by
  unfold LC.leading
  refine prodMk (add (matrix fun i j => ?_) (matrix fun i j => ?_)) (prodMk (pi fun i => ?_) zero)
  · simp only [Matrix.single_apply]
    split
    · exact hl.wLC
    · exact zero
  · simp only [Matrix.single_apply]
    split
    · exact hl.wLC
    · exact zero
  · by_cases hi : i = 1
    · subst i
      simp only [Pi.single_eq_same]
      exact (hl.snd.fst.apply 1).sub ((((cst _).mul₁ hr).mul₁ hl.wLC).smul₁' (cst _))
    · simp only [Pi.single_eq_of_ne hi]
      exact zero

theorem redR (hl : TJetAt B w 1 l x) (hr : TJetAt B w 1 (fun s y => (r s y).κ) x)
    (h : 1 ≲[B] (l 0 x).w) :
    TJetAt B w 1 (fun s y => (l s y).redR (r s y)) x :=
  (hr.smul₁ (cst _)).sub
    ((((cst _).mul₁ hl.wLC).inv_one (by ugrow [h])).smul₁ (hl.snd.fst.apply 1))

theorem ev_ne {f : Hy (ℝ → X → ℝ)} (hf : TJetAt B w a f x)
    (h : 1 ≲[B] f 0 x) :
    Ev (∀ᶠ p : ℝ × X in 𝓝 (0, x), f p.1 p.2 ≠ 0) := by
  filter_upwards [hf.diff, h.nz (.of_forall one_ne_zero)] with i hi hj
  exact hi.continuousAt.eventually_ne hj

end TJetAt
end Wedge

/-! ## Pointwise identities -/

namespace WJ.LC

variable (l l' : LC I ℝ) (R : Matrix I I ℝ)

theorem add_flaw (i : T) : (l + l').flaw R i = l.flaw R i + l'.flaw R i := by
  simp only [flaw, mix, b, a, Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.add_apply, add_smul]
  abel

theorem phasePot_sub [DecidableEq I] (ξ : Cov) :
    l.phasePot ξ - l.tc ξ.1 • R =
      boxJet l.a ξ.2 • 1 + ∑ i, ξ.1 i • l.flaw R i := by
  have ht : l.tc ξ.1 = -(∑ i, l.mix i * ξ.1 i) := rfl
  simp only [phasePot, flaw, ht, neg_smul, sub_neg_eq_add, Finset.sum_smul, smul_add,
    smul_smul, Finset.sum_add_distrib, add_assoc]
  simp only [mul_comm]

section
variable [DecidableEq I] (r : Rates)

theorem leading_diag {i j : T} (h : i = 0 ↔ j = 0) :
    (l.leading r).a i j = 0 := by
  simp only [leading, a, Matrix.add_apply, Matrix.single_apply]
  split_ifs <;> grind

theorem leading_flaw (hw : l.w ≠ 0) (i : T) :
    (l.leading r).flaw (l.redR r) i = 0 := by
  by_cases hi : i = 1
  · subst i
    have hm : (l.leading r).mix 1 = 2 * l.w := by
      simp [leading, mix, a, two_mul]
    rw [flaw, hm, redR, smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero hw),
      one_smul, mul_right_comm]
    simp only [leading, b, Pi.single_eq_same, sub_add_sub_cancel, sub_self]
  · simp [leading, flaw, mix, a, b, hi, Ne.symm hi]

end

section
variable [DecidableEq I] (f : Jet2 (V 4))

theorem push_a_box (i j : T) :
    (l.push f).a i j =
      boxJet l.a (fun p q => f.1.2 p i * f.1.2 q j) := by
  rw [a_push, Matrix.mul_apply, boxJet, Finset.sum_comm]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Jet1.jac, Matrix.of_apply,
    Finset.sum_mul, smul_eq_mul, mul_assoc, mul_left_comm]

variable (ht : ∀ i, f.1.2 i 0 = if i = 0 then 1 else 0)
include ht

theorem push_mix (i : T) :
    (l.push f).mix i = ∑ j, f.1.2 j i * l.mix j := by
  simp [mix, push_a_box, boxJet, ht, Finset.sum_ite_irrel, mul_add, Finset.sum_add_distrib]
  simp only [mul_comm]

theorem push_flaw (i : T) :
    (l.push f).flaw R i =
      (∑ j, f.1.2 j i • l.flaw R j) + boxJet l.a f.2 i • 1 := by
  rw [flaw, b_push, push_mix _ _ ht]
  simp only [flaw, smul_add, smul_smul, Finset.sum_add_distrib, Finset.sum_smul]
  exact add_right_comm ..

end

section
variable [Fintype I]

def covHess (p : Jet2 (I → ℝ)) : Hess (I → ℝ) :=
  fun i j => p.2 i j - ((if i = 0 then R *ᵥ p.1.2 j else 0) +
    (if j = 0 then R *ᵥ p.1.2 i else 0))

theorem resid_flaw (p : Jet2 (I → ℝ)) :
    l.resid p = -(boxJet l.a (covHess R p) +
      (∑ i, l.flaw R i *ᵥ p.1.2 i) + l.c *ᵥ p.1.1) := by
  simp only [resid, lower, flaw, mix, covHess, Matrix.add_mulVec, Matrix.smul_mulVec, add_smul,
    boxJet, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [smul_ite, smul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  abel

theorem transport_phasePot_sub [DecidableEq I] (ξ : Cov) (p : Jet1 (I → ℝ)) :
    l.transport ξ p =
      (l.tc ξ.1 • (p.2 0 - R *ᵥ p.1) + ∑ i : Fin 3, l.vec ξ.1 i.succ • p.2 i.succ) -
      (l.phasePot ξ - l.tc ξ.1 • R) *ᵥ p.1 := by
  rw [transport_eq_vec, Matrix.sub_mulVec, Matrix.smul_mulVec, smul_sub, tc, Fin.sum_univ_succ]
  abel

end
end WJ.LC

namespace Wedge

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [Fintype I]
variable {B : Budget} {w η a : Hy ℝ} {x : Hy X}
variable {l : Hy (ℝ → X → LC I ℝ)} {R : Hy (ℝ → X → Matrix I I ℝ)}
variable {k : Hy (ℝ → X → V 4)} {ξ : Hy (ℝ → X → Cov)}

/-! ## Stability and gains -/

namespace Nice

theorem triv (hl : TJetAt B w 1 l x) (hR : TJetAt B w 1 R x) (h : 1 ≲[B] η) :
    Nice B w η l R x :=
  ⟨hl, hR, fun _ => (hl.fst.entry ..).mono h,
    fun _ => (hl.flaw hR _).mono h, hl.snd.snd.mono h⟩

theorem mono (h : Nice B w η l R x) (ha : η ≲[B] a) : Nice B w a l R x :=
  ⟨h.coeff, h.model, fun e => (h.diag e).mono ha,
    fun _ => (h.flaw _).mono ha, h.pot.mono ha⟩

theorem mono_w (h : Nice B w η l R x) (hw : w ≲[B] a) : Nice B a η l R x :=
  ⟨h.coeff.mono_w hw, h.model.mono_w hw, fun e => (h.diag e).mono_w hw,
    fun _ => (h.flaw _).mono_w hw, h.pot.mono_w hw⟩

theorem mono_budget {C : Budget} (h : Nice B w η l R x) (le : B ≤ C) :
    Nice C w η l R x :=
  ⟨h.coeff.mono_budget le, h.model.mono_budget le, fun e => (h.diag e).mono_budget le,
    fun _ => (h.flaw _).mono_budget le, h.pot.mono_budget le⟩

theorem add {m : Hy (ℝ → X → LC I ℝ)}
    (h : Nice B w η l R x) (g : Nice B w η m R x) :
    Nice B w η (fun s y => l s y + m s y) R x :=
  ⟨h.coeff.add g.coeff, h.model, fun e => (h.diag e).add (g.diag e),
    fun i => ((h.flaw i).add (g.flaw i)).cong (.of_forall fun _ _ => LC.add_flaw ..),
    h.pot.add g.pot⟩

theorem small (hl : TJetAt B w η l x) (hR : TJetAt B w 1 R x) (h : η ≲[B] 1) :
    Nice B w η l R x :=
  ⟨hl.mono h, hR, fun _ => hl.fst.entry .., hl.flaw hR, hl.snd.snd⟩

theorem perturb {m : Hy (ℝ → X → LC I ℝ)}
    (h : Nice B w η l R x)
    (hd : TJetAt B w η (fun s y => m s y - l s y) x) (hη : η ≲[B] 1) :
    Nice B w η m R x := by
  simpa only [sub_add_cancel] using (small hd h.model hη).add h

theorem comp_centered {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {y : Hy Y} {f : Hy (ℝ → Y → X)} (h : Nice B w η l R (f 0 y))
    (hf : TJetAt B w 1 (fun s z => f s z - f 0 y) y) :
    Nice B w η (fun s z => l s (f s z)) (fun s z => R s (f s z)) y :=
  ⟨h.coeff.comp_centered hf, h.model.comp_centered hf,
    fun e => (h.diag e).comp_centered hf, fun _ => (h.flaw _).comp_centered hf,
    h.pot.comp_centered hf⟩

theorem congr {m : Hy (ℝ → X → LC I ℝ)} {S : Hy (ℝ → X → Matrix I I ℝ)}
    (h : Nice B w η l R x)
    (e : Ev (uncurry m =ᶠ[𝓝 (0, x)] uncurry l))
    (f : Ev (uncurry S =ᶠ[𝓝 (0, x)] uncurry R)) :
    Nice B w η m S x := by
  refine ⟨h.coeff.congr e, h.model.congr f, fun g => (h.diag g).congr ?_,
    fun i => (h.flaw i).congr ?_, h.pot.congr ?_⟩
  all_goals
    filter_upwards [e, f] with n he hf
    filter_upwards [he, hf] with y
    simp only [uncurry]
    intro h k
    rw [h]
  rw [k]

theorem leading [DecidableEq I] {r : Hy (ℝ → X → Rates)}
    (hl : TJetAt B w 1 l x) (hr : TJetAt B w 1 (fun s y => (r s y).κ) x)
    (hw : 1 ≲[B] (l 0 x).w) :
    Nice B w η (fun s y => (l s y).leading (r s y)) (fun s y => (l s y).redR (r s y)) x where
  coeff := hl.leading hr
  model := hl.redR hr hw
  diag e := TJetAt.zero.cong (.of_forall fun _ _ => LC.leading_diag _ _ e)
  flaw i := by
    refine TJetAt.zero.congr ?_
    filter_upwards [hl.wLC.ev_ne hw] with n hn
    exact hn.mono fun _ hz => LC.leading_flaw _ _ hz _
  pot := .zero

/-- For the rolled operator: the matrix model (red slot generator)
persists when the rolled LC agrees with `leading` up to gain. -/
theorem of_leading [DecidableEq I] {r : Hy (ℝ → X → Rates)}
    {red : Hy (ℝ → X → LC I ℝ)}
    (hl : TJetAt B w 1 red x) (hr : TJetAt B w 1 (fun s y => (r s y).κ) x)
    (hw : 1 ≲[B] (red 0 x).w)
    (he : TJetAt B w η (fun s y => l s y - (red s y).leading (r s y)) x)
    (hη : η ≲[B] 1) :
    Nice B w η l (fun s y => (red s y).redR (r s y)) x :=
  (leading hl hr hw).perturb he hη

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {q : Hy (ℝ → X → Hess E)}

theorem box (h : Nice B w η l R x)
    (hq : TJetAt B w a q x)
    (hc : ∀ i j, ¬ (i = 0 ↔ j = 0) → TJetAt B w (η*a) (fun s y => q s y i j) x) :
    TJetAt B w (η*a) (fun s y => boxJet (l s y).a (q s y)) x := by
  unfold boxJet
  refine .sum (f := fun i s y => ∑ j, (l s y).a i j • q s y i j) fun i _ =>
    .sum (f := fun j s y => (l s y).a i j • q s y i j) fun j _ => ?_
  by_cases e : i = 0 ↔ j = 0
  · exact (h.diag e).smul ((hq.apply i).apply j)
  · exact (h.coeff.fst.entry i j).smul₁ (hc _ _ e)

theorem box_one (h : Nice B w η l R x)
    (hq : TJetAt B w 1 q x)
    (hc : ∀ i j, ¬ (i = 0 ↔ j = 0) → TJetAt B w η (fun s y => q s y i j) x) :
    TJetAt B w η (fun s y => boxJet (l s y).a (q s y)) x := by
  simpa only [mul_one] using h.box hq (by simpa only [mul_one])

end

protected theorem symb (h : Nice B w η l R x)
    (hk : TJetAt B w 1 k x) (hk0 : TJetAt B w η (fun s y => k s y 0) x) :
    TJetAt B w η (fun s y => symb (l s y).a (k s y)) x := by
  unfold symb
  refine h.box_one (.pi fun i => .pi fun j => (hk.apply i).mul₁ (hk.apply j)) fun i j e => ?_
  rcases show i = 0 ∨ j = 0 by tauto with rfl | rfl
  · exact hk0.mul₁' (hk.apply j)
  · exact (hk.apply i).mul₁ hk0

theorem vec_sp (h : Nice B w η l R x)
    (hk : TJetAt B w 1 k x) (hk0 : TJetAt B w η (fun s y => k s y 0) x) :
    TJetAt B w η (fun s y => sp ((l s y).vec (k s y))) x := by
  refine TJetAt.pi fun i => TJetAt.neg (TJetAt.sum (s := Finset.univ)
    (f := fun j s y => ((l s y).a i.succ j + (l s y).a j i.succ) * k s y j) fun j _ => ?_)
  by_cases hj : j = 0
  · subst j
    exact ((h.coeff.fst.entry _ _).add (h.coeff.fst.entry _ _)).mul₁ hk0
  · have e : i.succ = 0 ↔ j = 0 := iff_of_false i.succ_ne_zero hj
    exact ((h.diag e).add (h.diag e.symm)).mul₁' (hk.apply j)

theorem vel_sp (h : Nice B w η l R x)
    (hk : TJetAt B w 1 k x) (hk0 : TJetAt B w η (fun s y => k s y 0) x)
    (hn : 1 ≲[B] (l 0 x).tc (k 0 x)) :
    TJetAt B w η (fun s y => sp ((l s y).vel (k s y))) x :=
  ((h.coeff.tc hk).inv_one hn).smul₁ (h.vec_sp hk hk0)

section
variable [DecidableEq I]

theorem phasePot_sub (h : Nice B w η l R x)
    (hc : Timid B w η ξ x) :
    TJetAt B w η
      (fun s y => (l s y).phasePot (ξ s y) - (l s y).tc (ξ s y).1 • R s y) x := by
  simp only [LC.phasePot_sub]
  exact ((h.box_one hc.cost.snd (fun _ _ => hc.cross)).smul₁' (.cst _)).add
    (.sum (f := fun i s y => (ξ s y).1 i • (l s y).flaw (R s y) i) fun i _ =>
      (hc.cost.fst.apply i).smul₁ (h.flaw i))

theorem phaseRate_sub (h : Nice B w η l R x)
    (hc : Timid B w η ξ x)
    (hn : 1 ≲[B] (l 0 x).tc (ξ 0 x).1) :
    TJetAt B w η (fun s y => (l s y).phaseRate (ξ s y) - R s y) x := by
  have ht := h.coeff.tc hc.cost.fst
  apply ((ht.inv_one hn).smul₁ (h.phasePot_sub hc)).congr
  filter_upwards [ht.ev_ne hn] with n he
  filter_upwards [he] with p hp
  simp only [uncurry, LC.phaseRate, smul_sub, smul_smul, inv_mul_cancel₀ hp, one_smul]

theorem transport {p : Hy (ℝ → X → Jet1 (I → ℝ))}
    (h : Nice B w η l R x) (hc : Timid B w η ξ x)
    (hp : TJetAt B w a p x)
    (hg : TJetAt B w (η*a) (fun s y => (p s y).2 0 - R s y *ᵥ (p s y).1) x) :
    TJetAt B w (η*a) (fun s y => (l s y).transport (ξ s y) (p s y)) x := by
  refine (((h.coeff.tc hc.cost.fst).smul₁ hg).add
    (.sum (f := fun (i : Fin 3) s y =>
        (l s y).vec (ξ s y).1 i.succ • (p s y).2 i.succ)
      (s := Finset.univ) fun i _ =>
      ((h.vec_sp hc.cost.fst hc.time).apply i).smul (hp.snd.apply i.succ))).sub
        ((h.phasePot_sub hc).mulVec hp.fst) |>.cong ?_
  exact .of_forall fun _ _ => LC.transport_phasePot_sub ..

end

theorem resid {p : Hy (ℝ → X → Jet2 (I → ℝ))}
    (h : Nice B w η l R x) (hp : TJetAt B w a p x)
    (hL : ∀ i ≠ 0, TJetAt B w (η*a)
      (fun s y => (p s y).2 0 i - R s y *ᵥ (p s y).1.2 i) x)
    (hR : ∀ i ≠ 0, TJetAt B w (η*a)
      (fun s y => (p s y).2 i 0 - R s y *ᵥ (p s y).1.2 i) x) :
    TJetAt B w (η*a) (fun s y => (l s y).resid (p s y)) x := by

  have hp₁ := hp.fst.snd
  have eq (i j : T) : TJetAt B w a (fun s y =>
      if i = 0 then R s y *ᵥ (p s y).1.2 j else 0) x := by
    split
    · simpa only [one_mul] using h.model.mulVec (hp₁.apply j)
    · exact .zero
  have b := h.box (q := fun s y => LC.covHess (R s y) (p s y))
    (.pi fun i => .pi fun j =>
      ((hp.snd.apply i).apply j).sub ((eq i j).add (eq j i))) (by
        intro i j hij
        rcases show i = 0 ∧ j ≠ 0 ∨ i ≠ 0 ∧ j = 0 by tauto with ⟨rfl, e⟩|⟨e, rfl⟩
        · simpa [LC.covHess, e] using hL j e
        · simpa [LC.covHess, e] using hR i e)
  exact ((b.add (.sum (f := fun i s y =>
    (l s y).flaw (R s y) i *ᵥ (p s y).1.2 i) (s := Finset.univ)
      fun i _ => (h.flaw i).mulVec (hp₁.apply i))).add
        (h.pot.mulVec hp.fst.fst)).neg.cong (.of_forall fun _ _ => LC.resid_flaw ..)

end Nice

lemma pd_hasDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} {z : V 4} (hf : DifferentiableAt ℝ f z) (i : T) :
    HasDerivAt (fun t : ℝ => f (z + t • Pi.single i 1)) (pd i f z) 0 := by
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_linearize ..) (by simp)

lemma pd_rate_error {f g : V 4 → I → ℝ} {z : V 4} {r : ℝ → Matrix I I ℝ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (he : DifferentiableAt ℝ (fun y => g y - r (y 0) *ᵥ f y) z)
    {i : T} (hi : i ≠ 0) :
    pd i (fun y => g y - r (y 0) *ᵥ f y) z =
      pd i g z - r (z 0) *ᵥ pd i f z := by
  refine (pd_hasDeriv he i).unique ?_
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hi.symm, smul_zero, add_zero]
  exact (pd_hasDeriv hg i).sub ((mulVecB (r (z 0))).hasFDerivAt.comp_hasDerivAt 0 (pd_hasDeriv hf i))

lemma TJetAt.ediff_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (ℝ → X → E)} (hf : TJetAt B w a f x) :
    Ev (∀ᶠ p : ℝ × X in 𝓝 (0, x), DifferentiableAt ℝ (f p.1) p.2) := by
  filter_upwards [hf.cd 1] with n hn
  filter_upwards [hn.eventually (by decide)] with p hp
  exact (hp.differentiableAt (by decide)).comp (f := fun y => (p.1, y)) p.2
    ((differentiableAt_const p.1).prodMk differentiableAt_id)

namespace Nice

/-- For a time-only matrix model the Hessian gains follow by differentiation
of a single time derivative gain. -/
theorem resid_j2 {x : Hy (V 4)} {l : Hy (ℝ → V 4 → LC I ℝ)}
    {R : Hy (ℝ → ℝ → Matrix I I ℝ)} {f : Hy (ℝ → V 4 → I → ℝ)}
    (h : Nice B w η l (fun s y => R s (y 0)) x)
    (hf : TJetAt B w a f x)
    (he : TJetAt B w (η*a) (fun s y => pd 0 (f s) y - R s (y 0) *ᵥ f s y) x) :
    TJetAt B w (η*a) (fun s y => (l s y).resid (j2 (f s) y)) x := by
  have hv (i : T) (hi : i ≠ 0) : TJetAt B w (η*a)
      (fun s y => pd i (pd 0 (f s)) y - R s (y 0) *ᵥ pd i (f s) y) x := by
    apply (he.pd i).congr
    filter_upwards [hf.ediff_right, (hf.pd 0).ediff_right, he.ediff_right] with n h₁ h₂ h₃
    filter_upwards [h₁, h₂, h₃] with p a b c using (pd_rate_error a b c hi).symm
  refine h.resid hf.j2 (fun i hi => (hv i hi).congr ?_) hv
  filter_upwards [hf.eventually_pd_comm 0 i] with n hn
  exact hn.mono fun _ e => congrArg (· - _) e

end Nice

section Push
variable [DecidableEq I] {f : Hy (ℝ → X → Jet2 (V 4))}

theorem TJetAt.push (hl : TJetAt B w a l x)
    (hd : TJetAt B w 1 (fun s y => (f s y).1.2) x)
    (hh : TJetAt B w 1 (fun s y => (f s y).2) x) :
    TJetAt B w a (fun s y => (l s y).push (f s y)) x := by
  unfold LC.push
  refine TJetAt.prodMk ?_ (TJetAt.prodMk (TJetAt.pi fun i => TJetAt.add ?_ ?_) hl.snd.snd)
  · have hj : TJetAt B w 1 (fun s y => (f s y).1.jac) x :=
      .matrix fun i j => (hd.apply j).apply i
    simpa only [one_mul, mul_one] using (hj.mat_mul hl.fst).mat_mul hj.transpose
  · exact .sum (f := fun j s y => (f s y).1.2 j i • (l s y).b j)
      fun j _ => ((hd.apply j).apply i).smul₁ (hl.snd.fst.apply j)
  · simpa only [mul_one] using ((hl.fst.box hh).apply i).smul₁' (.cst (1 : Matrix I I ℝ))

/-- The model rate survives a change of space coordinates which is
stationary to leading order. -/
theorem Nice.push (h : Nice B w η l R x)
    (hd : TJetAt B w 1 (fun s y => (f s y).1.2) x)
    (hh : TJetAt B w 1 (fun s y => (f s y).2) x)
    (ht : Ev (∀ᶠ p : ℝ × X in 𝓝 (0, x),
      ∀ i, (f p.1 p.2).1.2 i 0 = if i = 0 then 1 else 0))
    (hv : TJetAt B w η (fun s y => sp ((f s y).1.2 0)) x)
    (hc : ∀ i j, ¬ (i = 0 ↔ j = 0) → TJetAt B w η (fun s y => (f s y).2 i j) x) :
    Nice B w η (fun s y => (l s y).push (f s y)) R x where
  coeff := h.coeff.push hd hh
  model := h.model
  pot := h.pot
  flaw i := by
    refine TJetAt.add
      (TJetAt.sum (f := fun j s y => (f s y).1.2 j i • (l s y).flaw (R s y) j)
        (s := Finset.univ) (fun j _ => ((hd.apply j).apply i).smul₁ (h.flaw j)))
      (((h.box_one hh hc).apply i).smul₁' (.cst (1 : Matrix I I ℝ))) |>.congr ?_
    filter_upwards [ht] with n hn
    exact hn.mono fun _ e => LC.push_flaw _ _ _ e _

  diag := by
    have bad (p i : T) (e : ¬ (p = 0 ↔ i = 0)) :
        TJetAt B w η (fun s y => (f s y).1.2 p i) x := by
      cases i using Fin.cases with
      | zero =>
        have ep : p ≠ 0 := by tauto
        refine TJetAt.zero.congr ?_
        filter_upwards [ht] with n hn
        exact hn.mono fun z hz => (hz p).trans (ite_eq_right ep)
      | succ i =>
        have : p = 0 := not_not.mp fun hp => e (iff_of_false hp i.succ_ne_zero)
        subst p
        exact hv.apply i
    intro i j e
    simp only [LC.push_a_box]
    refine h.box_one (.pi fun p => .pi fun q =>
      ((hd.apply p).apply i).mul₁ ((hd.apply q).apply j)) fun p q epq => ?_
    by_cases ep : p = 0 ↔ i = 0
    · exact ((hd.apply p).apply i).mul₁ (bad q j fun eq => epq ((ep.trans e).trans eq.symm))
    · exact (bad p i ep).mul₁' ((hd.apply q).apply j)

end Push
end Wedge

namespace Wedge

/-! ## Angular derivative through a rolled coordinate change

The Hessian after pushing forward through a time-preserving chart
could be as large as `d⁻²`, where `d` is the longitudinal dilation.
But contracted with **tangents to a spatial phase level set**
in both slots, it costs at most the spatial frequency (`≐ d⁻¹`).
See V.L3 on the red halo.

We work with just 2 pointed jets, allowing a time translation,
no uniformity of the neighborhood needed.
-/

namespace RollAngular
local notation "Y" => V 3
local notation "Z" => V 4

section
open SmoothBranching.Extensions
variable {χ : Z → Z} {φ : Z → ℝ} {r : Rates} {p : ℝ} {z : Z}

/-- Phase in zoom coordinates. -/
def phase (φ : Z → ℝ) (χ : Z → Z) (r : Rates) (p : ℝ) := φ ∘ χ ∘ r.roll p

def k (φ : Z → ℝ) (x : Z) := sp (grad φ x)

lemma fderiv_space {x w : Z} (hw : w 0 = 0) :
    fderiv ℝ φ x w = sp w ⬝ᵥ k φ x := by
  rw [fderiv_apply_eq_sum_pd, Fin.sum_univ_succ, hw, zero_smul, zero_add]; rfl

/-- Differentiation of a rolled line. -/
lemma roll_line (r : Rates) (p : ℝ) (z : Z) (v : Y) :
    HasDerivAt (fun t : ℝ => r.roll p (z + t • tx 0 v))
      (tx 0 (r.dil (z 0 - p) * v)) 0 := by
  let n := r.dil (z 0 - p) * v
  refine (hasDerivAt_linearize (r.roll p z) (tx 0 n)).congr_of_eventuallyEq
    (.of_forall fun t => ?_)
  beta_reduce
  symm
  rw [← tx_smul, Rates.roll, Rates.roll, ← tx_add]
  simp [n, sp_add, sp_smul, mul_add]

structure At (φ : Z → ℝ) (χ : Z → Z) (r : Rates) (p : ℝ) (z : Z) : Prop where
  chart : ContDiffAt ℝ 2 χ (r.roll p z)
  field : ContDiffAt ℝ 2 φ (χ (r.roll p z))
  time : ∀ᶠ y in 𝓝 (r.roll p z), ∀ w, fderiv ℝ χ y w 0 = w 0

lemma At.cd (h : At φ χ r p z) : ContDiffAt ℝ 2 (phase φ χ r p) z :=
  h.field.comp z (h.chart.comp z (r.contDiff_roll p).contDiffAt)

lemma At.ev (h : At φ χ r p z) : ∀ᶠ z in 𝓝 z, At φ χ r p z := by
  have g := (r.contDiff_roll p (k := 0)).continuous.tendsto z
  filter_upwards [g.eventually (h.chart.eventually (by decide)), g.eventually h.time.eventually_nhds,
    g.eventually (h.chart.continuousAt.eventually (h.field.eventually (by decide)))] with y h₁ h₂ h₃
  exact ⟨h₁, h₃, h₂⟩

lemma At.gradient (h : At φ χ r p z) {v n : Y} (hn : r.dil (z 0 - p) * v = n) :
    fderiv ℝ (phase φ χ r p) z (tx 0 v) =
      sp (fderiv ℝ χ (r.roll p z) (tx 0 n)) ⬝ᵥ k φ (χ (r.roll p z)) := by
  rw [← fderiv_space (by rw [h.time.self_of_nhds]; rfl)]
  have dv := hasDerivAt_linearize z (tx 0 v)
  have dn := hn ▸ roll_line r p z v

  have dy := (h.chart.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 dn (by simp)
  exact ((h.cd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 dv (by simp)).unique
    ((h.field.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 dy (by simp))

private lemma dDot {f g : ℝ → Y} {u v : Y}
    (hf : HasDerivAt f u 0) (hg : HasDerivAt g v 0) :
    HasDerivAt (fun t => f t ⬝ᵥ g t) (u ⬝ᵥ g 0 + f 0 ⬝ᵥ v) 0 :=
  (dotProductB.hasFDerivAt.comp_hasDerivAt 0 hf).clm_apply hg

private lemma dTest {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Z → E} {y : Z} {u : ℝ → Z} {v : Z}
    (hf : ContDiffAt ℝ 2 f y) (hu : HasDerivAt u v 0)
    (he : y = u 0) (w : Z) :
    HasDerivAt (fun t => fderiv ℝ f (u t) w) (fderiv ℝ (fderiv ℝ f) y v w) 0 :=
  (ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp_hasDerivAt 0
    (((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 hu he)

lemma At.dk (h : At φ χ r p z) {v n w m : Y}
    (hn : r.dil (z 0 - p) * v = n)
    (hm : r.dil (z 0 - p) * w = m) :
    let y := r.roll p z
    let x := χ y
    let c := fderiv ℝ χ y
    sp (c (tx 0 m)) ⬝ᵥ fderiv ℝ (k φ) x (c (tx 0 n)) =
      fderiv ℝ (fderiv ℝ (phase φ χ r p)) z (tx 0 v) (tx 0 w) -

      sp (fderiv ℝ (fderiv ℝ χ) y (tx 0 n) (tx 0 m)) ⬝ᵥ k φ x := by
  have dv := hasDerivAt_linearize z (tx 0 v)
  have dn := hn ▸ roll_line r p z v
  have dx := (h.chart.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 dn (by simp)
  have dk : DifferentiableAt ℝ (k φ) (χ (r.roll p z)) :=
    ((j1_cd h.field (m := 1) (by norm_num)).snd.sp).differentiableAt (by decide)
  have dl := dTest h.cd dv (by simp) (tx 0 w)
  have dr := dDot ((dTest h.chart dn (by simp) (tx 0 m)).sp)
    (dk.hasFDerivAt.comp_hasDerivAt_of_eq 0 dx (by simp))
  dsimp only
  apply eq_sub_of_add_eq'
  symm
  refine dl.unique ?_
  simp only [Function.comp_apply, zero_smul, add_zero] at dr
  refine dr.congr_of_eventuallyEq ?_
  have t : Tendsto (fun t : ℝ => z + t • tx 0 v) (𝓝 0) (𝓝 z) := by
    simpa using dv.continuousAt.tendsto
  filter_upwards [t.eventually h.ev] with t ht
  exact ht.gradient (by simpa)

end

/-- Pullback hypotheses at a pointed zoom. `preimage` can use
a bounded inverse differential (e.g. derivative in inverse chart);
time preservation takes care of restricting to the spatial slice. -/
structure Good (φ : Hy (Z → ℝ)) (χ : Hy (Z → Z))
    (r : Hy Rates) (p : Hy ℝ) (z : Hy Z) : Prop where
  valid : Ev (∃ a, r.Valid a)
  size : r.d p (z 0) ≲ 1
  jet : JetAt .base 2 1 (phase φ χ r p) z
  long : 1 ≲ pd 1 (phase φ χ r p) z
  regular : Ev (At φ χ r p z)
  jac : ‖fderiv ℝ χ (r.roll p z)‖ ≲ 1
  dJac : ‖fderiv ℝ (fderiv ℝ χ) (r.roll p z)‖ ≲ 1
  preimage (v : Hy Z) : ∃ u : Hy Z,
    Ev (fderiv ℝ χ (r.roll p z) u = v) ∧ ‖u‖ ≲ ‖v‖

/-- Conclusion of `Good.angular`. -/
structure Angular (φ : Hy (Z → ℝ)) (x : Hy Z) (d : Hy ℝ) : Prop where
  frequency : ‖k φ x‖ ≐ d⁻¹
  transverse (b c : Hy Y) (hb : Ev (b ⬝ᵥ k φ x = 0)) (hc : Ev (c ⬝ᵥ k φ x = 0)) :
    c ⬝ᵥ fderiv ℝ (k φ) x (tx 0 b) ≲ ‖k φ x‖ * ‖b‖ * ‖c‖

private lemma pi_bd {n : ℕ} {x : Hy (V n)} {a : Hy ℝ}
    (h : ∀ i, x i ≲ a) : ‖x‖ ≲ a := by
  have g : (∑ i, |x i|) ≲ a :=
    Bound.sum (f := fun i => |x i|) fun i _ => by ugrow [h i]
  refine (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)).trans g
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

private lemma tx_bd (x : Hy Y) : ‖tx 0 x‖ ≲ ‖x‖ := by
  simp only [norm_tx, norm_zero, max_eq_right (norm_nonneg _)]
  exact .refl _

private lemma sp_bd (x : Hy Z) : ‖sp x‖ ≲ ‖x‖ :=
  .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sp_le _))

private lemma dot_bd (x y : Hy Y) : x ⬝ᵥ y ≲ ‖x‖ * ‖y‖ := by
  simp only [← dotProductB_apply]
  vgrow []

private lemma sqrt_d_le {r : Rates} {a : ℕ} (hr : r.Valid a)
    (p t : ℝ) (i : Fin 2) :
    Real.sqrt (r.d p t) ≤ r.dil (t-p) i.succ * (r.d p t + 1) := by
  have sq (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x/2) := by
    nth_rw 1 [← add_halves x]
    rw [Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
  rw [Rates.d_eq, sq, Rates.dil, Rates.speed_succ]
  rcases le_total (t-p) 0 with h | h
  · have hb : r.b i ≤ r.κ / 2 := by
      rw [← hr.κ_mul_α]
      nlinarith only [hr.α_small i, hr.κ_pos]
    refine le_trans ?_ (le_mul_of_one_le_right (Real.exp_pos _).le
      (le_add_of_nonneg_left (Real.exp_pos _).le))
    rw [mul_div_assoc]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hb h)
  · refine le_trans ?_ (le_mul_of_one_le_left (by positivity)
      (Real.one_le_exp (mul_nonneg h (hr.b_pos i).le)))
    exact le_trans (Real.exp_le_exp.mpr (half_le_self (mul_nonneg h (hr.κ_pos).le)))
      (le_add_of_nonneg_right zero_le_one)

namespace Good

variable {φ : Hy (Z → ℝ)} {χ : Hy (Z → Z)} {r : Hy Rates} {p : Hy ℝ} {z : Hy Z}

local notation "z₁" => r.roll p z
local notation "z₂" => χ (r.roll p z)
local notation "κx" => k φ (χ (r.roll p z))
local notation "ξz" => fderiv ℝ (phase φ χ r p) z
local notation "J" => fderiv ℝ χ (r.roll p z)
local notation "D" => r.dil (z 0 - p)
local notation "d" => r.d p (z 0)

private lemma qcost (h : Good φ χ r p z) : ‖ξz‖ ≲ 1 :=
  Budget.bound_base.mp (h.jet.fderiv (k := 1)).val

private lemma lower (h : Good φ χ r p z) : d⁻¹ ≲ ‖κx‖ := by
  let n : Hy Y := Pi.single 0 d
  have eq : Ev (pd 1 (phase φ χ r p) z = sp (J (tx 0 n)) ⬝ᵥ κx) := by
    filter_upwards [h.regular] with i hi
    have hn : D * (Pi.single 0 1) = n := by
      funext j
      by_cases hj : j = 0
      · subst j
        simp [n, Rates.d]
      · simp [n, Pi.single_eq_of_ne hj]
    simpa only [tx_single_succ, pd, Fin.succ_zero_eq_one] using hi.gradient hn
  have nn : Ev (‖n‖ = |d|) := .of_forall (by intro; exact (Pi.norm_single ..).trans (Real.norm_eq_abs _))
  have jc : ‖sp (J (tx 0 n))‖ ≲ d := by
    apply (sp_bd _).trans
    vgrow [h.jac, tx_bd n, nn]
  ugrow [eq, h.long, dot_bd (sp (J (tx 0 n))) κx, jc]

private lemma transverse (h : Good φ χ r p z) (i : Fin 2) :
    Real.sqrt d ≲ D i.succ := by
  have e : Ev (Real.sqrt d ≤ D i.succ * (d+1)) := by
    filter_upwards [h.valid] with j hj
    exact hj.elim fun _ hr => sqrt_d_le hr ..
  have hp : Ev (0 < d) := .of_forall (r.d_pos ..)
  ugrow [hp, e, h.size]

-- Pull back a vector. The last bound uses longitudinal transversality
-- to get the angular cost even for the longitudinal component.

private lemma pre (h : Good φ χ r p z) (b : Hy Y) :
    ∃ v n : Hy Y, Ev (D * v = n) ∧ Ev (J (tx 0 n) = tx 0 b) ∧
      Ev (ξz (tx 0 v) = b ⬝ᵥ κx) ∧
      ‖n‖ ≲ ‖b‖ ∧ ‖v‖ ≲ d⁻¹ * ‖b‖ ∧
      (Ev (b ⬝ᵥ κx = 0) → ‖v‖ ≲ (Real.sqrt d)⁻¹ * ‖b‖) := by
  obtain ⟨u, he, hu⟩ := h.preimage (tx 0 b)
  let n : Hy Y := sp u
  let v : Hy Y := n / D
  have en : Ev (D * v = n) := .of_forall (by
    intro
    funext i
    exact mul_div_cancel₀ (n i) (r.dil_pos _ i).ne')
  have ej : Ev (J (tx 0 n) = tx 0 b) := by
    filter_upwards [he, h.regular] with i he hi
    have : u 0 = 0 := by rw [← hi.time.self_of_nhds u, he]; rfl
    unfold n
    rw [show tx 0 (sp u) = u from by nth_rw 1 [← this]; simp, he]

  have eq : Ev (ξz (tx 0 v) = b ⬝ᵥ κx) := by
    filter_upwards [h.regular, en, ej] with i hi he hj
    rw [hi.gradient he, hj, sp_tx]
  have hn : ‖n‖ ≲ ‖b‖ := (sp_bd u).trans (hu.trans (tx_bd b))
  have hp : Ev (0 < d) := .of_forall (r.d_pos ..)
  have hs (i : Fin 2) : v i.succ ≲ (Real.sqrt d)⁻¹ * ‖b‖ := by
    change n i.succ / D i.succ ≲ _
    vgrow [hp, hn, h.transverse i]
  refine ⟨v, n, en, ej, eq, hn, pi_bd (fun i => ?_), ?_⟩
  · cases i using Fin.cases with
    | zero =>
      change n 0 / d ≲ _
      vgrow [hn]
    | succ i =>
      ugrow [hp, h.size, hs i]
  intro e
  refine pi_bd (fun i => ?_)
  cases i using Fin.cases with
  | succ i => exact hs i
  | zero =>
    let ψ : Hy (T → ℝ) := fun j => pd j (phase φ χ r p) z
    have cost (j : T) : ψ j ≲ 1 := by
      change ξz (Pi.single j 1) ≲ _
      vgrow [h.qcost]
    have sum : (∑ i : Fin 2, v i.succ * ψ i.succ.succ) ≲ (Real.sqrt d)⁻¹ * ‖b‖ :=
      Bound.sum (f := fun i : Fin 2 => v i.succ * ψ i.succ.succ) fun i _ => by
        ugrow [hs i, cost i.succ.succ]
    have eq : Ev (v 0 * ψ 1 = -(∑ i : Fin 2, v i.succ * ψ i.succ.succ)) := by
      filter_upwards [e, eq] with n he hq
      rw [fderiv_apply_eq_sum_pd, Fin.sum_univ_succ, Fin.sum_univ_succ,
        tx_zero, zero_smul, zero_add, he] at hq
      exact eq_neg_of_add_eq_zero_left hq
    have lng : 1 ≲ ψ 1 := h.long
    ugrow [eq, sum, lng]

private lemma upper (h : Good φ χ r p z) : ‖κx‖ ≲ d⁻¹ := by
  refine pi_bd fun i => ?_
  obtain ⟨v, n, -, -, e, -, hv, -⟩ := h.pre (Pi.single i 1)
  simp only [single_dotProduct, one_mul] at e
  vgrow [e, hv, h.qcost, tx_bd v]

theorem angular (h : Good φ χ r p z) : Angular φ z₂ d where
  frequency := ⟨h.upper, h.lower⟩
  transverse b c hb hc := by
    obtain ⟨v, n, e₁, e₂, -, hn, -, hv⟩ := h.pre b
    obtain ⟨w, m, e₃, e₄, -, hm, -, hw⟩ := h.pre c
    let C : Hy (Z →L[ℝ] Z →L[ℝ] Z) := fderiv ℝ (fderiv ℝ χ) z₁
    let P : Hy (Z →L[ℝ] Z →L[ℝ] ℝ) := fderiv ℝ (fderiv ℝ (phase φ χ r p)) z
    have eq : Ev (c ⬝ᵥ fderiv ℝ (k φ) z₂ (tx 0 b) =
        P (tx 0 v) (tx 0 w) - sp (C (tx 0 n) (tx 0 m)) ⬝ᵥ κx) := by
      filter_upwards [e₁, e₂, e₃, e₄, h.regular] with i h₁ h₂ h₃ h₄ hi
      have := hi.dk h₁ h₃
      dsimp only at this
      rw [h₂, h₄, sp_tx] at this
      exact this

    have hp : Ev (0 < d) := .of_forall (r.d_pos ..)
    have cP : ‖P‖ ≲ 1 := Budget.bound_base.mp ((h.jet.fderiv (k := 1)).fderiv (k := 0)).val
    have cC : ‖C‖ ≲ 1 := h.dJac
    have cost : P (tx 0 v) (tx 0 w) ≲ d⁻¹ * ‖b‖ * ‖c‖ := by
      vgrow [hp, cP, hv hb, hw hc, tx_bd v, tx_bd w]
    have cost' : ‖sp (C (tx 0 n) (tx 0 m))‖ ≲ ‖b‖ * ‖c‖ := by
      refine (sp_bd _).trans ?_
      vgrow [hn, hm, cC, tx_bd n, tx_bd m]
    ugrow [cost, cost', eq, h.lower, dot_bd (sp (C (tx 0 n) (tx 0 m))) κx]

end Good
end RollAngular
end Wedge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
