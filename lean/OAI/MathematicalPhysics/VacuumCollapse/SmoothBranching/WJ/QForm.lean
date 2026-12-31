module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.WaveJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Rescaled wave forms and single-phase residuals

`WJ.QForm` data: quasilinear forms `Form` with lower-order terms at most
quadratic in first derivatives. We keep a scaling parameter `s`: replace
spacetime derivatives by `s ∂`, and the residual by `s ^ 2` times the residual.

Hl ([V] K2.1). A fast phase `φ` contributes derivatives in an auxiliary
variable `θ`, formally `φ / wavelength`. `QForm.del` is the residual with
eikonal term **deleted**, in scaled jets, with relative wavelength `p`.
The origin of the formula is in `QForm.del_restore`. After deletion there
is no pole at `p = 0` — at that face the slow equation, ray transport
and collinear quadratic term appear exactly, see `QForm.del_zero`.
The symbols are written without requiring symmetry of Hessians.

Used in K both on outer domains with `s=1` and on the blow-up with `s`
a radial scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix

open scoped _root_.ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {I P : Type*}

local notation "X" => V 4
local notation "U" => (I → ℝ)
local notation "D" E : max => (Fin 4 → E)

/-- A rescalable wave form. -/
structure QForm (P I : Type*) [Fintype I] where
  a : P × (I → ℝ) → Mat 4 4
  c : P × (I → ℝ) → (I → ℝ)
  b : P × (I → ℝ) → D (I → ℝ) →L[ℝ] (I → ℝ)
  q : P × (I → ℝ) → D (I → ℝ) →L[ℝ] D (I → ℝ) →L[ℝ] (I → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

def scaleJ (s : ℝ) (j : Jet2 E) : Jet2 E :=
  ((j.1.1, s • j.1.2), s ^ 2 • j.2)

namespace QForm

variable (F : QForm P I)

def form (s : ℝ) : Form P I where
  a := F.a
  rhs z :=
    let y := (z.1, z.2.1)
    let d := z.2.2
    s ^ 2 • F.c y + s • F.b y d + F.q y d d

@[simp] theorem form_a (s : ℝ) : (F.form s).a = F.a := rfl

theorem form_rhs (s : ℝ) (y : P) (u : U) (d : D U) :
    (F.form s).rhs (y, u, d) = s ^ 2 • F.c (y, u) + s • F.b (y, u) d + F.q (y, u) d d := rfl

theorem scale_rhs (t s : ℝ) (y : P) (u : U) (d : D U) :
    (F.form (t * s)).rhs (y, u, t • d) = t ^ 2 • (F.form s).rhs (y, u, d) := by
  rw [form_rhs, form_rhs]
  rw [map_smul, map_smul, map_smul, smul_apply, smul_smul (t * s) t,
    mul_right_comm t s t, mul_pow]
  simp only [pow_two, mul_smul, smul_add]

theorem scale_resid (t s : ℝ) (y : P) (g : Jet2 U) :
    (F.form (t * s)).resid (y, scaleJ t g) = t ^ 2 • (F.form s).resid (y, g) := by
  simp only [Form.resid, form_a, scaleJ, ← boxJetL_apply]
  rw [map_smul, scale_rhs, smul_neg, smul_sub]

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

def Smooth (z : P × U) : Prop :=
  ContDiffAt ℝ ∞ F.a z ∧ ContDiffAt ℝ ∞ F.c z ∧
    ContDiffAt ℝ ∞ F.b z ∧ ContDiffAt ℝ ∞ F.q z

variable {F}

theorem Smooth.rhs {x : E} {s : E → ℝ} {z : E → P × Jet1 U}
    (h : F.Smooth ((z x).1, (z x).2.1))
    (hs : ContDiffAt ℝ ∞ s x) (hz : ContDiffAt ℝ ∞ z x) :
    ContDiffAt ℝ ∞ (fun y => (F.form (s y)).rhs (z y)) x := by
  have v := hz.fst.prodMk hz.snd.fst
  have d := hz.snd.snd
  have c := (hs.pow 2).smul (h.2.1.fun_comp x v)
  have b := hs.smul ((h.2.2.1.fun_comp x v).clm_apply d)
  exact (c.add b).add (((h.2.2.2.fun_comp x v).clm_apply d).clm_apply d)

theorem Smooth.form {z : P × U} (h : F.Smooth z) (s : ℝ) :
    (F.form s).smoothAt z :=
  ⟨h.1, fun _ => Smooth.rhs h contDiffAt_const contDiffAt_id⟩

theorem Smooth.resid {x : E} {s : E → ℝ} {z : E → P × Jet2 U}
    (h : F.Smooth ((z x).1, (z x).2.1.1))
    (hs : ContDiffAt ℝ ∞ s x) (hz : ContDiffAt ℝ ∞ z x) :
    ContDiffAt ℝ ∞ (fun y => (F.form (s y)).resid (z y)) x := by
  have a := h.1.fun_comp x (hz.fst.prodMk hz.snd.fst.fst)
  have r := Smooth.rhs (F := F) (z := fun y => ((z y).1, (z y).2.1)) h hs
    (hz.fst.prodMk hz.snd.fst)
  exact ((((boxJetL U).contDiff.contDiffAt.fun_comp x a).clm_apply hz.snd.snd).sub r).neg

end QForm

/-! ## Symbols -/

abbrev Cov := Jet1 (V 4)

/-- Amplitude jet: spatial two-jet, spatial one-jet of θ derivative,
second θ derivative (here spatial refers to **all four** spacetime coordinates). -/
abbrev Fast (E : Type*) := Jet2 E × Jet1 E × E

def scaleCov (s : ℝ) (ξ : Cov) : Cov := (ξ.1, s • ξ.2)

def scaleFast (s : ℝ) (v : Fast E) : Fast E :=
  s • (scaleJ s v.1, (v.2.1.1, s • v.2.1.2), v.2.2)

def symb (a : Mat 4 4) (ξ : X) :=
  boxJet a (fun i j => ξ i * ξ j)

def topHess (ξ : X) (u : E) : Hess E :=
  fun i j => (ξ i * ξ j) • u

theorem boxJet_topHess (a : Mat 4 4) (ξ : X) (u : E) :
    boxJet a (topHess ξ u) = symb a ξ • u := by
  simp only [symb, topHess, boxJet, smul_eq_mul, Finset.sum_smul, mul_smul]

def modGrad (ξ : X) (u : E) : D E :=
  fun i => ξ i • u

def crossJet (ξ : Cov) (w : Jet1 E) : Jet2 E :=
  ((0, modGrad ξ.1 w.1), fun i j =>
    ξ.1 i • w.2 j + ξ.1 j • w.2 i + ξ.2 i j • w.1)

/-- Signed transport part, with sign as in the linear residual.
For symmetric principal matrix this is minus twice the derivative along
`a ξ`, minus `□φ + bξ` zeroth-order. -/
def LC.transport {K : Type*} [NormedRing K] [NormedAlgebra ℝ K]
    (l : LC I K) (ξ : Cov) (w : Jet1 (I → K)) : I → K :=
  l.resid (crossJet ξ w)

/-- Modulated two-jet with eikonal singular Hessian term dropped. -/
def beat (p : ℝ) (g : Jet2 E) (ξ : Cov) (v : Fast E) : Jet2 E :=
  g + p • v.1 + crossJet ξ v.2.1

theorem beat_val (p : ℝ) (g : Jet2 E) (ξ : Cov) (v : Fast E) :
    (beat p g ξ v).1.1 = g.1.1 + p • v.1.1.1 :=
  add_zero _

/-- Full modulated two-jet. -/
def beatFull (p : ℝ) (g : Jet2 E) (ξ : Cov) (v : Fast E) : Jet2 E :=
  let k := beat p g ξ v
  (k.1, k.2 + p⁻¹ • topHess ξ.1 v.2.2)

section calculus
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {n : ℕ∞ω} {x : G}

private theorem Extensions.ContDiffAt.at_coord {κ : Type*} [Fintype κ] {f : G → κ → E}
    (h : ContDiffAt ℝ n f x) (i : κ) :
    ContDiffAt ℝ n (fun y => f y i) x := (contDiffAt_pi.mp h) i

open WJ.Extensions

theorem cd_symb {a : G → Mat 4 4} {ξ : G → X}
    (ha : ContDiffAt ℝ n a x) (hx : ContDiffAt ℝ n ξ x) :
    ContDiffAt ℝ n (fun y => symb (a y) (ξ y)) x :=
  ((boxJetL ℝ).contDiff.contDiffAt.fun_comp x ha).clm_apply
    (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      (hx.at_coord i).mul (hx.at_coord j))

theorem cd_modGrad {ξ : G → X} {u : G → E}
    (hx : ContDiffAt ℝ n ξ x) (hu : ContDiffAt ℝ n u x) :
    ContDiffAt ℝ n (fun y => modGrad (ξ y) (u y)) x :=
  contDiffAt_pi.mpr fun i => (hx.at_coord i).smul hu

theorem cd_crossJet {ξ : G → Cov} {w : G → Jet1 E}
    (hx : ContDiffAt ℝ n ξ x) (hw : ContDiffAt ℝ n w x) :
    ContDiffAt ℝ n (fun y => crossJet (ξ y) (w y)) x :=
  (contDiffAt_const.prodMk (cd_modGrad hx.fst hw.fst)).prodMk
    (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      (((hx.fst.at_coord i).smul (hw.snd.at_coord j)).add
        ((hx.fst.at_coord j).smul (hw.snd.at_coord i))).add
        (((hx.snd.at_coord i).at_coord j).smul hw.fst))

theorem cd_beat {p : G → ℝ} {g : G → Jet2 E}
    {ξ : G → Cov} {v : G → Fast E}
    (hp : ContDiffAt ℝ n p x) (hg : ContDiffAt ℝ n g x)
    (hx : ContDiffAt ℝ n ξ x) (hv : ContDiffAt ℝ n v x) :
    ContDiffAt ℝ n (fun y => beat (p y) (g y) (ξ y) (v y)) x :=
  (hg.add (hp.smul hv.fst)).add (cd_crossJet hx hv.snd.fst)

end calculus

theorem scale_beat (s p : ℝ) (g : Jet2 E) (ξ : Cov) (v : Fast E) :
    beat p (scaleJ s g) (scaleCov s ξ) (scaleFast s v) =
      scaleJ s (beat (s * p) g ξ v) := by
  apply Prod.ext
  · apply Prod.ext
    · rw [beat_val]
      change _ + p • (s • _) = _ + _ + (0 : E)
      rw [add_zero, smul_smul, mul_comm p s]
      rfl
    · funext i
      change s • g.1.2 i + p • s • s • v.1.1.2 i + ξ.1 i • s • v.2.1.1 =
        s • (g.1.2 i + (s * p) • v.1.1.2 i + ξ.1 i • v.2.1.1)
      rw [smul_comm (ξ.1 i) s, mul_comm s p, mul_smul, smul_comm p s (s • _)]
      simp only [smul_add]
  funext i j
  simp only [beat, scaleJ, scaleCov, scaleFast, crossJet, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply]
  simp only [smul_add, smul_smul, smul_eq_mul]
  ring_nf

/-! ## Difference quotient at a smooth family -/

section

open _root_.Filter _root_.Set
open scoped Topology

variable {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

def stepDiff (f : E → G) (x : E) (t : ℝ) (v : E) : G :=
  if t = 0 then fderiv ℝ f x v else t⁻¹ • (f (x + t • v) - f x)

theorem stepDiff_zero (f : E → G) (x v : E) :
    stepDiff f x 0 v = fderiv ℝ f x v := ite_eq_left rfl

theorem stepDiff_self (f : E → G) (x : E) (t : ℝ) :
    stepDiff f x t 0 = 0 := by simp [stepDiff]

theorem stepDiff_smul (f : E → G) (x : E) (s t : ℝ) (v : E) :
    stepDiff f x t (s • v) = s • stepDiff f x (s * t) v := by
  by_cases hs : s = 0
  · simp [hs, stepDiff_self]
  by_cases ht : t = 0
  · simp [ht, stepDiff_zero]
  unfold stepDiff
  rw [ite_eq_right ht, ite_eq_right (mul_ne_zero hs ht)]
  rw [mul_comm s t, mul_inv_rev, mul_smul, smul_inv_smul₀ hs, smul_smul]

theorem cd_stepDiff [FiniteDimensional ℝ E] [CompleteSpace G]
    {z : H} {x v : H → E} {t : H → ℝ} {f : E → G}
    (hx : ContDiffAt ℝ ∞ x z) (ht : ContDiffAt ℝ ∞ t z) (hv : ContDiffAt ℝ ∞ v z)
    (h0 : ContDiffAt ℝ ∞ f (x z))
    (h1 : ContDiffAt ℝ ∞ f (x z + t z • v z)) :
    ContDiffAt ℝ ∞ (fun y => stepDiff f (x y) (t y) (v y)) z := by
  let w := fun y => x y + t y • v y
  have hw : ContDiffAt ℝ ∞ w z := hx.add (ht.smul hv)
  rw [contDiffAt_infty]
  intro n
  have hn : (n : ℕ∞ω) ≤ ∞ := by
    simpa only [WithTop.coe_natCast] using WithTop.coe_le_coe.mpr (show (n : ℕ∞) ≤ ⊤ from le_top)
  have hns : (n : ℕ∞ω) + 1 ≤ ∞ := calc
    _ ≤ ∞+1 := add_le_add_left hn _
    _ = ∞ := rfl
  have pack (a : E) (ha : ContDiffAt ℝ ∞ f a) :
      ∃ K ∈ 𝓝 a, IsCompact K ∧ ∀ y ∈ K, ContDiffAt ℝ (n + 1) f y := by
    obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      ((ha.of_le (m := n + 1) hns).eventually (by simp))
    exact ⟨_, Metric.closedBall_mem_nhds _ hr, isCompact_closedBall _ _, fun _ hy => hr' hy⟩
  obtain ⟨K, hK, cK, sK⟩ := pack _ h0
  obtain ⟨L, hL, cL, sL⟩ := pack _ h1
  obtain ⟨S, hS, hsub, hdiag⟩ := PDE.exists_secant n (cK.union cL) (by
    rintro y (hy | hy)
    · exact sK y hy
    · exact sL y hy)
  have aux := (hS.contDiffAt.fun_comp z ((hw.prodMk hx).of_le hn)).clm_apply (hv.of_le hn)
  refine aux.congr_of_eventuallyEq ?_
  filter_upwards [hx.continuousAt hK, hw.continuousAt hL] with y hky hly
  by_cases ty : t y = 0
  · simp only [w, ty, zero_smul, add_zero, stepDiff_zero,
      hdiag _ (mem_union_left _ hky)]
  · rw [stepDiff, ite_eq_right ty, hsub _ (mem_union_right _ hly) _ (mem_union_left _ hky)]
    rw [add_sub_cancel_left, map_smul, inv_smul_smul₀ ty]

end

/-! ## The deleted wave map -/

lemma symb_sub (a b : Mat 4 4) (ξ : X) :
    symb (a-b) ξ = symb a ξ - symb b ξ := by
  simp [symb, boxJet, sub_mul, Finset.sum_sub_distrib]

lemma symb_smul (t : ℝ) (a : Mat 4 4) (ξ : X) :
    symb (t • a) ξ = t * symb a ξ := by
  simp [symb, boxJet, Finset.mul_sum, mul_assoc]

namespace QForm

variable [NormedAddCommGroup P] [NormedSpace ℝ P] (F : QForm P I)

/-- Wave residual with the singular eikonal term deleted.
Inputs are:
* `s`: differential scale
* `p`: relative wavelength (so wavelength in `s=1` coordinates is `s * p`)
* `y`: equation parameters as in `Form`
* `g`: scaled slow jet
* `ξ`: phase derivative (unscaled), scaled jet thereof
* `v`: amplitude times scale, scaled jets thereof.
-/
def del (s p : ℝ) (y : P) (g : Jet2 U) (ξ : Cov) (v : Fast U) : U :=
  (F.form s).resid (y, beat p g ξ v) -
    symb (stepDiff F.a (y, g.1.1) p (0, v.1.1.1)) ξ.1 • v.2.2

theorem del_restore (s p : ℝ) (y : P) (g : Jet2 U) (ξ : Cov) (v : Fast U)
    (hp : p ≠ 0) :
    F.del s p y g ξ v = (F.form s).resid (y, beatFull p g ξ v) +
      (p⁻¹ * symb (F.a (y, g.1.1)) ξ.1) • v.2.2 := by
  have sym : symb (stepDiff F.a (y, g.1.1) p (0, v.1.1.1)) ξ.1 =
      p⁻¹ * (symb (F.a (y, (beat p g ξ v).1.1)) ξ.1 - symb (F.a (y, g.1.1)) ξ.1) := by
    rw [stepDiff, ite_eq_right hp, symb_smul, symb_sub, beat_val,
      show (y, g.1.1) + p • (0, v.1.1.1) = (y, g.1.1 + p • v.1.1.1) from
        Prod.ext (by simp) rfl]
  simp only [del, sym, Form.resid, beatFull, form_a]
  rw [← boxJetL_apply, ← boxJetL_apply, map_add, map_smul, boxJetL_apply _ (topHess _ _),
    boxJet_topHess, mul_sub, sub_smul, ← mul_smul]
  abel

theorem del_scale (t s p : ℝ) (y : P) (g : Jet2 U) (ξ : Cov) (v : Fast U) :
    F.del (t * s) p y (scaleJ t g) (scaleCov t ξ) (scaleFast t v) =
      t ^ 2 • F.del s (t * p) y g ξ v := by
  unfold del
  rw [scale_beat, scale_resid, smul_sub]
  rw [show ((0 : P), (scaleFast t v).1.1.1) = t • (0, v.1.1.1) from Prod.ext (by simp) rfl,
    stepDiff_smul, symb_smul]
  change _ - (t * _) • t • v.2.2 = _
  rw [smul_smul, mul_right_comm t _ t, ← pow_two, mul_smul]
  rfl

variable {F}

theorem smooth_del [FiniteDimensional ℝ P]
    {x : E} {s p : E → ℝ} {y : E → P} {g : E → Jet2 U}
    {ξ : E → Cov} {v : E → Fast U}
    (hs : ContDiffAt ℝ ∞ s x)
    (hp : ContDiffAt ℝ ∞ p x)
    (hy : ContDiffAt ℝ ∞ y x)
    (hg : ContDiffAt ℝ ∞ g x)
    (hξ : ContDiffAt ℝ ∞ ξ x)
    (hv : ContDiffAt ℝ ∞ v x)
    (h0 : F.Smooth (y x, (g x).1.1))
    (h1 : F.Smooth (y x, (g x).1.1 + p x • (v x).1.1.1)) :
    ContDiffAt ℝ ∞ (fun z => F.del (s z) (p z) (y z) (g z) (ξ z) (v z)) x := by
  have r := (hy.prodMk (cd_beat hp hg hξ hv))
  have h := Smooth.resid (F := F) (by simpa only [beat_val] using h1) hs r
  have u := cd_stepDiff (hy.prodMk hg.fst.fst) hp
    ((contDiffAt_const (c := (0 : P))).prodMk hv.fst.fst.fst) h0.1
    (by simpa using h1.1)
  exact h.sub ((cd_symb u hξ.fst).smul hv.snd.snd)

private theorem quadLineAux
    {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (s : ℝ) (a : G →L[ℝ] E) (b : H →L[ℝ] E)
    (q : H →L[ℝ] H →L[ℝ] E) (c : E)
    (x x' : G) (y y' : H) (R : ℝ → E)
    (eq : ∀ t, R t = -(a (x + t • x') - (c + s • b (y + t • y') + q (y + t • y') (y + t • y'))))
    (d : E) (hd : HasDerivAt R d 0) :
    R 1 = R 0 + d + q y' y' := by
  let l := -a x' + s • b y' + q y' y + q y y'
  have e : R = (fun t => R 0 + t • l + t • t • q y' y') := by
    funext t
    rw [eq, eq]
    simp only [l, zero_smul, add_zero, map_add, map_smul, smul_apply, add_apply,
      smul_add, smul_neg]
    rw [smul_comm s t]
    abel
  have h : HasDerivAt R l 0 := by
    rw [e]
    have hl := (((hasDerivAt_id' (0 : ℝ)).smul_const l).const_add (R 0)).add
      ((hasDerivAt_id' (0 : ℝ)).smul ((hasDerivAt_id' _).smul_const (q y' y')))
    simp only [one_smul, zero_smul, add_zero] at hl
    exact hl
  rw [hd.unique h]
  simpa using congrFun e 1

/-- Face value identity, first in an auxiliary general form. -/
theorem Smooth.resid_add {y : P} {g : Jet2 U} (h : F.Smooth (y, g.1.1))
    (s : ℝ) (k : Jet2 U) (hk : k.1.1 = 0) :
    (F.form s).resid (y, g + k) =
      (F.form s).resid (y, g) + ((F.form s).lin (y, g)).resid k +
        F.q (y, g.1.1) k.1.2 k.1.2 := by
  let R := (F.form s).resid

  have hs := h.form s
  have dh : HasDerivAt (fun t : ℝ => R (y, g + t • k)) (((F.form s).lin (y, g)).resid k) 0 := by
    rw [hs.lin_resid]
    have de := ((hs.resid (z := (y, g))).differentiableAt (by decide)).hasFDerivAt.hasLineDerivAt (0, k)
    simpa only [HasLineDerivAt, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero] using de
  let z := (y, g.1.1)
  have e := quadLineAux s (boxJetL U (F.a z)) (F.b z) (F.q z) (s ^ 2 • F.c z)
    g.2 k.2 g.1.2 k.1.2 (fun t => R (y, g + t • k)) (by
      intro t
      rw [show g + t • k = ((g.1.1, g.1.2 + t • k.1.2), g.2 + t • k.2) from
        Prod.ext (Prod.ext (by simp [hk]) rfl) rfl]
      rfl) _ dh
  simpa only [zero_smul, add_zero, one_smul] using e

variable (F)

/-- Quadratic interaction of the fast fields at zero relative wavelength. -/
def fastQuad (z : P × U) (ξ : X) (v : Fast U) : U :=
  let d := modGrad ξ v.2.1.1
  F.q z d d - symb (fderiv ℝ F.a z (0, v.1.1.1)) ξ • v.2.2

theorem del_zero (s : ℝ) (y : P) (g : Jet2 U) (ξ : Cov) (v : Fast U)
    (h : F.Smooth (y, g.1.1)) :
    F.del s 0 y g ξ v =
      (F.form s).resid (y, g) + ((F.form s).lin (y, g)).transport ξ v.2.1 +
        F.fastQuad (y, g.1.1) ξ.1 v := by
  rw [del, beat, zero_smul, add_zero, h.resid_add _ _ rfl, stepDiff_zero, add_sub_assoc]
  rfl

theorem del_no_amp (s p : ℝ) (y : P) (g : Jet2 U) (ξ : Cov) :
    F.del s p y g ξ 0 = (F.form s).resid (y, g) := by
  have hx : crossJet ξ (0 : Jet1 U) = 0 := by
    simp [crossJet]
    exact ⟨funext fun _ => smul_zero _, rfl⟩
  simp [del, beat, hx]

end QForm

/-! ## Evaluation at the fast angle -/

open _root_.Filter
open scoped Topology
local notation "Z" => X × ℝ

/-- Phase data. -/
def jCov (φ : X → ℝ) (x : X) : Cov := (grad φ x, hess φ x)

/-- Angle derivative. -/
def dTheta (v : Z → E) (z : Z) : E :=
  fderiv ℝ v z (0, 1)

/-- Ordinary partial derivative keeping the angle fixed. -/
def dSpace (i : Fin 4) (v : Z → E) (z : Z) : E :=
  fderiv ℝ v z (Pi.single i 1, 0)

def jFast (v : Z → E) (z : Z) : Fast E :=
  (((v z, fun i => dSpace i v z), fun i j => dSpace i (dSpace j v) z),
    (dTheta v z, fun i => dSpace i (dTheta v) z),
    dTheta (dTheta v) z)

variable {v : Z → E} {z : Z} {m n : ℕ∞ω}

theorem cd_dTheta (h : ContDiffAt ℝ n v z) (le : m + 1 ≤ n) :
    ContDiffAt ℝ m (dTheta v) z :=
  (h.fderiv_right le).clm_apply contDiffAt_const

theorem cd_dSpace (h : ContDiffAt ℝ n v z) (i : Fin 4) (le : m + 1 ≤ n) :
    ContDiffAt ℝ m (dSpace i v) z :=
  (h.fderiv_right le).clm_apply contDiffAt_const

theorem dTheta_dSpace (h : ContDiffAt ℝ 2 v z) (i : Fin 4) :
    dTheta (dSpace i v) z = dSpace i (dTheta v) z := by
  have d := (h.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have calc' (u : Z) :
      fderiv ℝ (fun y => fderiv ℝ v y u) z = (fderiv ℝ (fderiv ℝ v) z).flip u := by
    simpa using fderiv_clm_apply d (differentiableAt_const u)
  unfold dSpace dTheta
  rw [calc', calc']
  exact h.isSymmSndFDerivAt (by simp) _ _

theorem dSpace_slice (h : DifferentiableAt ℝ v z) (i : Fin 4) :
    dSpace i v z = pd i (fun x => v (x, z.2)) z.1 := by
  rcases z with ⟨x, t⟩
  rw [show (fun y => v (y, (x, t).2)) = v ∘ (fun x => (id x, t)) from rfl]
  rw [pd_comp (by exact h) (differentiableAt_id.prodMk (differentiableAt_const t)),
    pd_prodMk differentiableAt_id (differentiableAt_const t), pd_id, pd_const]
  rfl

theorem dTheta_slice (h : DifferentiableAt ℝ v z) :
    HasDerivAt (fun t => v (z.1, t)) (dTheta v z) z.2 := by
  exact h.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' _))

variable {φ : X → ℝ} {g : X → E} {p : ℝ} {x : X}

/-- Phase evaluation point. -/
def angle (φ : X → ℝ) (p : ℝ) (x : X) : Z :=
  (x, p⁻¹ * φ x)

theorem cd_angle (h : ContDiffAt ℝ n φ x) (p : ℝ) :
    ContDiffAt ℝ n (angle φ p) x :=
  contDiffAt_id.prodMk (contDiffAt_const.mul h)

theorem pd_angle (h : DifferentiableAt ℝ φ x)
    (hv : DifferentiableAt ℝ v (angle φ p x)) (i : Fin 4) :
    pd i (v ∘ angle φ p) x =
      dSpace i v (angle φ p x) + p⁻¹ • pd i φ x • dTheta v (angle φ p x) := by
  have hs : DifferentiableAt ℝ (p⁻¹ • φ) x := (differentiableAt_const _).smul h
  have ha : pd i (angle φ p) x =
      (Pi.single i 1, 0) + p⁻¹ • pd i φ x • ((0, 1) : Z) := by
    suffices pd i (fun y => (id y, (p⁻¹ • φ) y)) x = _ from this
    rw [pd_prodMk differentiableAt_id hs, pd_id, pd_const_smul]
    exact Prod.ext (by simp) (by simp)
  rw [pd_comp hv (show DifferentiableAt ℝ (angle φ p) x from
          differentiableAt_id.prodMk hs), ha, map_add, map_smul, map_smul]
  rfl

theorem pd_modulated (hp : p ≠ 0)
    (hg : DifferentiableAt ℝ g x) (hφ : DifferentiableAt ℝ φ x)
    (hv : DifferentiableAt ℝ v (angle φ p x)) (i : Fin 4) :
    pd i (g + p • (v ∘ angle φ p)) x =
      pd i g x + p • dSpace i v (angle φ p x) + pd i φ x • dTheta v (angle φ p x) := by
  have ha : DifferentiableAt ℝ (angle φ p) x :=
    differentiableAt_id.prodMk ((differentiableAt_const _).mul hφ)
  have gd : DifferentiableAt ℝ (p • (v ∘ angle φ p)) x :=
    (differentiableAt_const _).smul (hv.comp _ ha)
  rw [pd_add hg gd, pd_const_smul, pd_angle hφ hv, smul_add, smul_inv_smul₀ hp, add_assoc]

theorem jet_modulated (hp : p ≠ 0)
    (hg : ContDiffAt ℝ 2 g x) (hφ : ContDiffAt ℝ 2 φ x)
    (hv : ContDiffAt ℝ 2 v (angle φ p x)) :
    j2 (g + p • (v ∘ angle φ p)) x =
      beatFull p (j2 g x) (jCov φ x) (jFast v (angle φ p x)) := by
  apply Prod.ext
  · apply Prod.ext
    · exact (add_zero _).symm
    funext i
    exact pd_modulated hp (hg.differentiableAt (by decide)) (hφ.differentiableAt (by decide))
      (hv.differentiableAt (by decide)) i
  funext i j
  have ha := cd_angle hφ p
  have ej : pd j (g + p • (v ∘ angle φ p)) =ᶠ[𝓝 x]
      pd j g + p • (dSpace j v ∘ angle φ p) + pd j φ • (dTheta v ∘ angle φ p) := by
    filter_upwards [hg.eventually (by decide), hφ.eventually (by decide),
      ha.continuousAt.tendsto.eventually (hv.eventually (by decide))]
      with y hg' hφ' hv'
    exact pd_modulated hp (hg'.differentiableAt (by decide)) (hφ'.differentiableAt (by decide))
      (hv'.differentiableAt (by decide)) j
  have dg := (hg.pd j (m := 1) (by decide)).differentiableAt (by decide)
  have dφ := (hφ.pd j (m := 1) (by decide)).differentiableAt (by decide)
  have dv := (cd_dSpace hv j (m := 1) (by decide)).differentiableAt (by decide)
  have dt := (cd_dTheta hv (m := 1) (by decide)).differentiableAt (by decide)
  have da := ha.differentiableAt (by decide)
  have dp : DifferentiableAt ℝ (p • (dSpace j v ∘ angle φ p)) x :=
    (differentiableAt_const _).smul (dv.comp _ da)
  change pd i _ x =
    (pd i (pd j g) x + p • dSpace i (dSpace j v) _ +
      (pd i φ x • dSpace j (dTheta v) _ + pd j φ x • dSpace i (dTheta v) _ +
        pd i (pd j φ) x • dTheta v _)) +
      p⁻¹ • (pd i φ x * pd j φ x) • dTheta (dTheta v) _
  rw [ej.pd_eq, pd_add (dg.add dp) (dφ.smul (dt.comp _ da)), pd_add dg dp, pd_const_smul,
    pd_angle (hφ.differentiableAt (by decide)) dv, dTheta_dSpace hv,
    pd_smul dφ (dt.comp _ da), pd_angle (hφ.differentiableAt (by decide)) dt]
  rw [smul_add, smul_inv_smul₀ hp, smul_add (pd j φ x), smul_comm (pd j φ x) p⁻¹,
    smul_comm (pd j φ x) (pd i φ x), mul_smul]
  simp only [Function.comp_apply]
  abel

theorem QForm.del_eval [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g : X → U} {v : Z → U} (F : QForm P I)
    (s : ℝ) (hp : p ≠ 0) (y : P)
    (hg : ContDiffAt ℝ 2 g x) (hφ : ContDiffAt ℝ 2 φ x)
    (hv : ContDiffAt ℝ 2 v (angle φ p x)) :
    F.del s p y (j2 g x) (jCov φ x) (jFast v (angle φ p x)) =
      (F.form s).resid (y, j2 (g + p • (v ∘ angle φ p)) x) +
        (p⁻¹ * symb (F.a (y, g x)) (grad φ x)) • dTheta (dTheta v) (angle φ p x) := by
  rw [jet_modulated hp hg hφ hv, F.del_restore _ _ _ _ _ _ hp]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ
