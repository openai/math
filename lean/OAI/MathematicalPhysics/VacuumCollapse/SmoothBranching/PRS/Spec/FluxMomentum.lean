module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.FluxPhysical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.GasAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Path
import Mathlib.MeasureTheory.Function.Jacobian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The EF momentum map

Foundational lemmas to pass between Cartesian linearized equations and a
radial system (the scattering step, cf. PRS I.C and SB Rb4).

* `Canon`: Hamiltonian change of coordinates on the null shell;
  `variation` is the resulting linearized transport formula.
* `Lens`: dictionary at one point, using a nonlinear family and the
  `Sphere` momentum frames.
* `Lens.deriv_pulled`: variation of stress. We pass to fixed EF
  momentum indices before varying, using angular covector coordinates;
  then express the result in polar variables.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions Sphere.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter _root_.Matrix
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Bichar Render

/-!
# Canonical momentum changes and linearization

Our radial perturbations will prescribe the gas at fixed **EF spatial covector**.
For transport it's convenient to use this spatial covector all through the
perturbation, i.e., the **Cartesian** momentum variable in `L` follows the moving
chart. Since EF time is characteristic we only do this on a momentum chart
(away from a radial pole).

Here is the abstract calculation. For each metric in a family, the EF Hamiltonian
`H` is given; verify it by checking
`Aᵀ wav = ε (-H, p)`, with `A` the EF coordinate Jacobian (here the sign ε is written σ and may differ from the later panel sign).
Exterior differentiation then takes the characteristic direction of
`d[(-H,p) dx]` to the Cartesian one, giving a formula for transport
in EF coordinates. Finally differentiate this formula in the family.
-/

namespace Canon
open Function

abbrev Phase := V 4 × V 3

/-- Spatial Hamiltonian operator: `dH ↦ (0,∂ₚH,−∂ₓH)`. -/
def sharp : (Phase →L[ℝ] ℝ) →L[ℝ] Phase :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L => (tx 0 (fun i => L (0, Pi.single i 1)),
                         fun i => -L (tx 0 (Pi.single i 1), 0))
      map_add' := fun _ _ => Prod.ext
        (by dsimp; rw [← tx_add, add_zero]; rfl)
        (by ext; exact neg_add ..)
      map_smul' := fun _ _ => Prod.ext
        (by dsimp; rw [← tx_smul, mul_zero]; rfl)
        (by ext; exact (mul_neg ..).symm) }

def dt : Phase := (tx 1 0, 0)

/-- Characteristic vector with time component 1. -/
def char (L : Phase →L[ℝ] ℝ) : Phase := dt + sharp L

variable (L : Phase →L[ℝ] ℝ)

lemma sharp_time : (sharp L).1 0 = 0 := rfl

lemma char_time : (char L).1 0 = 1 := add_zero _

lemma sharp_vertical (p : V 3) : L (0,p) = sp (sharp L).1 ⬝ᵥ p := by
  induction p using Pi.single_induction with
  | zero => rw [dotProduct_zero]; exact map_zero L
  | add f g ih jh =>
    rw [dotProduct_add, ← ih, ← jh, ← map_add]; simp
  | single i a =>
    rw [dotProduct_single, _root_.mul_comm]
    convert L.map_smul a ((0, Pi.single i 1) : Phase) using 1
    simp [← Pi.single_smul]
    change a * sp (tx 0 _) i = _
    rw [sp_tx]
    rfl

lemma sharp_horizontal (x : V 3) : L (tx 0 x, 0) = -((sharp L).2 ⬝ᵥ x) := by
  induction x using Pi.single_induction with
  | zero => rw [tx_zero_zero, dotProduct_zero, neg_zero]; exact map_zero L
  | add f g ih jh =>
    rw [dotProduct_add, neg_add, ← ih, ← jh, ← map_add]; simp [← tx_add]
  | single i a =>
    rw [dotProduct_single, _root_.mul_comm]
    change _ = -(a * -L (tx 0 (Pi.single i 1), 0))
    rw [mul_neg, neg_neg, ← smul_eq_mul, ← map_smul]
    simp [← tx_smul, ← Pi.single_smul]

lemma sharp_eval (v : Phase) :
    L v = v.1 0 * L dt - (sharp L).2 ⬝ᵥ sp v.1 + sp (sharp L).1 ⬝ᵥ v.2 := by
  rw [← sharp_vertical, sub_eq_add_neg, ← sharp_horizontal, ← smul_eq_mul, ← map_smul,
    ← map_add, ← map_add]
  simp [dt, ← tx_smul, ← tx_add]

lemma sharp_skew (M : Phase →L[ℝ] ℝ) : L (sharp M) = -M (sharp L) := by
  rw [sharp_eval L, sharp_eval M, sharp_time, sharp_time,
    dotProduct_comm (sharp M).2, dotProduct_comm (sharp L).2]
  ring

lemma sharp_eq (v : Phase) (ht : v.1 0 = 0)
    (hx : ∀ x, L (tx 0 x, 0) = -(v.2 ⬝ᵥ x))
    (hp : ∀ p, L (0, p) = sp v.1 ⬝ᵥ p) : sharp L = v := by
  apply Prod.ext
  · have : sp (sharp L).1 = sp v.1 := dotProduct_eq_iff.mp (fun p => by rw [← sharp_vertical, hp])
    exact (tx_sp _).symm.trans (by rw [sharp_time, this, ← ht, tx_sp])
  · exact dotProduct_eq_iff.mp fun x => neg_injective (by rw [← sharp_horizontal, hx])

lemma char_eq (x p : V 3)
    (hx : ∀ u, L (tx 0 u, 0) = -(p ⬝ᵥ u))
    (hp : ∀ w, L (0, w) = x ⬝ᵥ w) :
    char L = (tx 1 x, p) := by
  rw [char, sharp_eq L (tx 0 x, p) rfl hx (fun w => by simp [hp])]
  simp [dt, ← tx_add]

private def pair (v w : Phase) : ℝ := tx (-L v) v.2 ⬝ᵥ w.1

/-- At L=dH, exterior derivative of (-H,p) dx. -/
private def two (v w : Phase) := pair L v w - pair L w v

private lemma pair_eq (v w : Phase) : pair L v w = -(w.1 0 * L v) + v.2 ⬝ᵥ sp w.1 := by
  rw [pair, dotProduct_comm, dot_tx, mul_neg, dotProduct_comm]

private lemma two_char (w : Phase) : two L (char L) w = 0 := by
  have hl : L (sharp L) = 0 := by linarith [sharp_skew L L]
  rw [two, pair_eq, pair_eq, char_time, sharp_eval L w, char, map_add, hl]
  simp only [Prod.fst_add, Prod.snd_add, dt, sp_add, sp_tx, zero_add]
  rw [dotProduct_comm w.2]; ring

private lemma two_kernel {v : Phase} (h : ∀ w, two L v w = 0) :
    v = v.1 0 • char L := by
  apply Prod.ext
  · have hz : sp v.1 = v.1 0 • sp (sharp L).1 := by
      refine dotProduct_eq_iff.mp fun p => ?_
      have hp := h (0,p)
      rw [two, pair_eq, pair_eq, sharp_vertical] at hp
      simp only [Pi.zero_apply, sp_zero, dotProduct_zero] at hp
      rw [dotProduct_comm (sp v.1), smul_dotProduct, smul_eq_mul]
      linarith
    refine (tx_sp _).symm.trans ?_
    rw [hz, char, dt]
    simp only [Prod.smul_fst, Prod.fst_add]
    have e : tx 1 (sp (sharp L).1) = tx 1 0 + (sharp L).1 := by
      conv_rhs => rhs; rw [← tx_sp (sharp L).1]
      rw [← tx_add, sharp_time, add_zero, zero_add]
    rw [← e, ← tx_smul, mul_one]
  · refine dotProduct_eq_iff.mp fun x => ?_
    have hx := h (tx 0 x, 0)
    rw [two, pair_eq, pair_eq, sharp_horizontal] at hx
    simp only [tx_zero, sp_tx, zero_dotProduct] at hx
    simp only [Prod.smul_snd, char, dt, Prod.snd_add, zero_add, smul_dotProduct, smul_eq_mul]
    linarith

/-! ## Change of momentum chart -/

lemma path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x v : E) :
    ∃ c : ℝ → E, c 0 = x ∧ HasDerivAt c v 0 := by
  refine ⟨fun t => x + t • v, by simp, ?_⟩
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x

section Chart

def lift (X : V 4 → V 4) (p : Phase → V 3) (z : Phase) : Phase := (X z.1, p z)

abbrev χ (H : Phase → ℝ) (z : Phase) := char (fderiv ℝ H z)

/-- The velocity of Cartesian time along the chart characteristic. -/
def speed (H : Phase → ℝ) (X : V 4 → V 4) (z : Phase) :=
  fderiv ℝ X z.1 (χ H z).1 0

structure Change (σ : ℝ) (H K : Phase → ℝ) (X : V 4 → V 4) (p : Phase → V 3)
    (z : Phase) : Prop where
  sign : σ ≠ 0
  cd : ContDiffAt ℝ 2 X z.1
  inj : Injective (fderiv ℝ X z.1)
  dp : DifferentiableAt ℝ p z
  dH : DifferentiableAt ℝ H z
  dK : DifferentiableAt ℝ K (lift X p z)
  rule : ∀ᶠ z' in 𝓝 z, ∀ v,
    tx (-K (lift X p z')) (p z') ⬝ᵥ fderiv ℝ X z'.1 v =
    σ * (tx (-H z') z'.2 ⬝ᵥ v)

namespace Change
variable {σ H K X p z} (h : Change σ H K X p z)
include h

local notation "D" => fderiv ℝ (lift X p) z

lemma diff : DifferentiableAt ℝ (lift X p) z :=
  ((h.cd.differentiableAt (by decide)).comp z differentiableAt_fst).prodMk h.dp

lemma fst (v : Phase) : (D v).1 = fderiv ℝ X z.1 v.1 := by
  obtain ⟨c,rfl,dc⟩ := path z v
  exact HasDerivAt.unique (derGo 0 dc h.diff).fst
    (derGo 0 dc.fst (h.cd.differentiableAt (by decide)))

private lemma pair_lift (v w : Phase) :
    pair (fderiv ℝ K (lift X p z)) (D v) (D w) +
      tx (-K (lift X p z)) (p z) ⬝ᵥ fderiv ℝ (fderiv ℝ X) z.1 v.1 w.1 =
    σ * pair (fderiv ℝ H z) v w := by
  obtain ⟨c,rfl,dc⟩ := path z v
  have dl := derGo 0 dc h.diff
  have de := derGo 0 dc.fst
    ((h.cd.fderiv_right (m := 1) (by decide)).differentiableAt_one)
  have lhs := ((derGo 0 dl h.dK).neg.tx dl.snd).dotProduct
    (de.clm_apply (hasDerivAt_const 0 w.1))
  have rhs := (((derGo 0 dc h.dH).neg.tx dc.snd).dotProduct
    (hasDerivAt_const 0 w.1)).const_mul σ
  simp only [map_zero, dotProduct_zero, add_zero] at lhs rhs
  rw [pair, h.fst]
  refine lhs.unique (rhs.congr_of_eventuallyEq ?_)
  exact (dc.continuousAt.eventually h.rule).mono (fun _ he => he w.1)

private lemma two_lift (v w : Phase) :
    two (fderiv ℝ K (lift X p z)) (D v) (D w) =
    σ * two (fderiv ℝ H z) v w := by
  rw [two, two, mul_sub, ← h.pair_lift, ← h.pair_lift w v,
    h.cd.isSymmSndFDerivAt (by simp) v.1 w.1, add_sub_add_right_eq_sub]

lemma injective : Injective D := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have e : v.1 = 0 := h.inj (by rw [map_zero, ← h.fst, hv]; rfl)
  have hk : ∀ w, two (fderiv ℝ H z) v w = 0 := by
    intro w
    refine (mul_eq_zero.mp ?_).resolve_left h.sign
    rw [← h.two_lift, hv]
    simp [two, pair]
  exact (two_kernel _ hk).trans (by simp [e])

lemma char_lift : D (χ H z) = speed H X z • χ K (lift X p z) := by
  have hs : Surjective D :=
    LinearMap.surjective_of_injective (f := (D).toLinearMap) h.injective
  rw [speed, ← h.fst]
  apply two_kernel
  intro w
  obtain ⟨w,rfl⟩ := hs w
  rw [h.two_lift, two_char, mul_zero]

lemma transport {B C : Phase → ℝ} (dB : DifferentiableAt ℝ B (lift X p z))
    (he : C =ᶠ[𝓝 z] B ∘ lift X p) :
    fderiv ℝ C z (χ H z) =
      speed H X z * fderiv ℝ B (lift X p z) (χ K (lift X p z)) := by
  rw [he.fderiv_eq, fderiv_comp _ dB h.diff, ContinuousLinearMap.comp_apply,
      h.char_lift, map_smul, smul_eq_mul]

end Change
end Chart

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

lemma partial_fst {f : E × F → G} {a b} (hf : DifferentiableAt ℝ f (a,b)) (v : E) :
    fderiv ℝ f (a,b) (v,0) = fderiv ℝ (fun x => f (x,b)) a v := by
  have := hf.hasFDerivAt.comp (f := fun x => (x,b)) a ((hasFDerivAt_id a).prodMk (hasFDerivAt_const b a))
  change _ = fderiv ℝ (f ∘ fun x => (x,b)) a v
  rw [this.fderiv]
  rfl

lemma partial_snd {f : E × F → G} {a b} (hf : DifferentiableAt ℝ f (a,b)) (w : F) :
    fderiv ℝ f (a,b) (0,w) = fderiv ℝ (fun y => f (a,y)) b w := by
  have := hf.hasFDerivAt.comp (f := fun y => (a,y)) b ((hasFDerivAt_const a b).prodMk (hasFDerivAt_id b))
  change _ = fderiv ℝ (f ∘ fun y => (a,y)) b w
  rw [this.fderiv]
  rfl

end

def cart (g : Met) (z : Phase) := ham (g z.1) z.2

lemma diff_cart {g : Met} {x : V 4} {p : V 3}
    (hg : DifferentiableAt ℝ g x) (hs : Sliced (g x)) (hp : p ≠ 0) :
    DifferentiableAt ℝ (cart g) (x,p) := by
  exact ((cd_ham (n := 1) hs hp).differentiableAt_one.comp (f := fun z => (g z.1,z.2)) (x,p)
    ((hg.comp (f := Prod.fst) (x,p) differentiableAt_fst).prodMk differentiableAt_snd) :)

lemma char_cart {g : Met} {x : V 4} {p : V 3}
    (hd : DifferentiableAt ℝ (cart g) (x,p)) (hs : Sliced (g x)) (hp : p ≠ 0) :
    χ (cart g) (x,p) = (tang (g x) p, force g x p) := by
  apply char_eq
  · intro u; rw [partial_fst hd, force_dot, neg_neg]; rfl
  · intro w; rw [partial_snd hd, dotProduct_comm]; exact fderiv_ham hs hp w

/-! ## Differentiation -/

variable {H C : ℝ → Phase → ℝ} {z : Phase} {J D : Phase → ℝ}

structure Var (H : ℝ → Phase → ℝ) (J : Phase → ℝ) (z : Phase) : Prop where
  cd : ContDiffAt ℝ 3 (uncurry H) (0,z)
  der : ∀ᶠ w in 𝓝 z, HasDerivAt (fun t => H t w) (J w) 0

lemma Var.diff (h : Var H J z) : DifferentiableAt ℝ J z := by
  refine ((cd_deriv (k := 2) h.cd).congr_of_eventuallyEq ?_).differentiableAt (by decide)
  exact h.der.mono fun _ e => e.deriv.symm

lemma Var.mixed (h : Var H J z) :
    HasDerivAt (fun t => fderiv ℝ (H t) z) (fderiv ℝ J z) 0 := by
  let g t w := dslope (fun s => H s w) 0 t
  have cg : ContDiffAt ℝ (1+1) (uncurry g) (0,z) := cd_dslope (k := 2) h.cd
  have eg : J =ᶠ[𝓝 z] g 0 := h.der.mono fun _ e => e.deriv.symm.trans (dslope_same _ _).symm
  rw [eg.fderiv_eq]
  have hd := (((cdGo (0:ℝ) (contDiffAt_id.prodMk (contDiffAt_const (c := z)))
    (cd_fderiv cg)).differentiableAt_one).hasDerivAt)
  have de := ((hasDerivAt_id' 0).smul hd).const_add (fderiv ℝ (H 0) z)
  simp only [one_smul, zero_smul, zero_add] at de
  refine de.congr_of_eventuallyEq ?_
  have dh := (cdGo z ((contDiffAt_const (c := (0:ℝ))).prodMk contDiffAt_id) h.cd)
    |>.differentiableAt (by decide)
  filter_upwards [(continuousAt_id.prodMk (continuousAt_const (y := z))).eventually
    (cg.eventually (by decide))] with t ct
  have dg := (cdGo z ((contDiffAt_const (c := t)).prodMk contDiffAt_id) ct)
    |>.differentiableAt (by decide)
  have he : H t = H 0 + t • g t := by
    ext w
    simp only [Pi.add_apply, Pi.smul_apply, g]
    have := sub_smul_dslope (fun s => H s w) 0 t
    rw [sub_zero] at this
    rw [this, add_sub_cancel]
  rw [he]
  exact (dh.hasFDerivAt.add (dg.hasFDerivAt.const_smul t)).fderiv

lemma Var.deriv_char (h : Var H J z) :
    HasDerivAt (fun t => χ (H t) z) (sharp (fderiv ℝ J z)) 0 :=
  (sharp.hasFDerivAt.comp_hasDerivAt 0 h.mixed).const_add dt

lemma Var.diff_speed (h : Var H J z) (X : V 4 → V 4) :
    DifferentiableAt ℝ (fun t => speed (H t) X z) 0 :=
  differentiableAt_pi.mp
    ((fderiv ℝ X z.1).differentiableAt.comp 0 h.deriv_char.differentiableAt.fst) 0

lemma Var.deriv_transport (h : Var H J z) (c : Var C D z) :
    HasDerivAt (fun t => fderiv ℝ (C t) z (χ (H t) z))
      (fderiv ℝ D z (χ (H 0) z) - fderiv ℝ J z (sharp (fderiv ℝ (C 0) z))) 0 := by
  rw [sharp_skew, sub_neg_eq_add]
  exact c.mixed.clm_apply h.deriv_char

private lemma deriv_moving {F : ℝ → V 3 → ℝ} {p : ℝ → V 3} {a : ℝ}
    (dp : DifferentiableAt ℝ p 0) (dF : DifferentiableAt ℝ (uncurry F) (0,p 0))
    (hz : F 0 =ᶠ[𝓝 (p 0)] 0) (h : HasDerivAt (fun t => F t (p 0)) a 0) :
    HasDerivAt (fun t => F t (p t)) a 0 := by
  have ds := derGo 0 ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const 0 (p 0))) dF
  rw [h.unique ds]
  have hk : fderiv ℝ (uncurry F) (0,p 0) (0, deriv p 0) = 0 := by
    rw [partial_snd dF, show (fun w => uncurry F (0,w)) = F 0 from rfl,
      hz.fderiv_eq, fderiv_zero]; rfl
  have d := derGo 0 ((hasDerivAt_id' (0:ℝ)).prodMk dp.hasDerivAt) dF
  rw [show ((1,deriv p 0) : ℝ × V 3) = (1,0) + (0,deriv p 0) by simp,
    map_add, hk, add_zero] at d
  exact d

lemma eventually_diff {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    {f : E → F → G} {a : E} {b : F} {n : ℕ∞ω}
    (hf : ContDiffAt ℝ n (uncurry f) (a,b)) (hn : 1 ≤ n) :
    ∀ᶠ v : E × F in 𝓝 (a,b), DifferentiableAt ℝ (f v.1) v.2 :=
  ((hf.of_le hn).eventually (by decide)).mono fun v hv => (cdGo _ ((contDiffAt_const
    (c := v.1)).prodMk contDiffAt_id) hv).differentiableAt_one

/-- Linearized transport in canonical coordinates.
`C` is the physical root evaluated at the moving Cartesian momentum. -/
theorem variation
    {M : ℝ → Motion} {X : V 4 → V 4} {p : ℝ → Phase → V 3} {σ : ℝ}
    (m : Motion.Family M 4 0 (X z.1))
    (hz : ∀ k, k ≠ 0 → (M 0).L (X z.1) k = 0)
    (h : Var H J z) (c : Var C D z)
    (hx : ContDiffAt ℝ 2 X z.1) (hi : Injective (fderiv ℝ X z.1))
    (dp : ContDiffAt ℝ 1 (uncurry p) (0,z)) (hs : σ ≠ 0)
    (rule : ∀ᶠ r : ℝ × Phase in 𝓝 (0,z),
      let t := r.1
      let w := r.2
      let x := X w.1
      Sliced ((M t).g x) ∧ p t w ≠ 0 ∧
      C t w = (M t).B x (p t w) ∧
      ∀ v, wav ((M t).g x) (p t w) ⬝ᵥ fderiv ℝ X w.1 v =
           σ * (tx (-H t w) w.2 ⬝ᵥ v)) :
    speed (H 0) X z * (M 0).dL (Motion.velocity M) (X z.1) (p 0 z) =
      fderiv ℝ D z (χ (H 0) z) - fderiv ℝ J z (sharp (fderiv ℝ (C 0) z)) := by
  obtain ⟨hd,hp,_⟩ := rule.self_of_nhds
  have cp := (cdGo (0:ℝ) (contDiffAt_id.prodMk (contDiffAt_const (c := z))) dp)
  have cd := cdGo ((0:ℝ),p 0 z) (contDiffAt_fst.prodMk
    ((contDiffAt_const (c := X z.1)).prodMk contDiffAt_snd)) (m.cd_L (k := 3) hd hp)
  have dm := deriv_moving (F := fun t => (M t).L (X z.1)) cp.differentiableAt_one
    (cd.differentiableAt (by decide)) ((eventually_ne_nhds hp).mono fun k => hz k)
    (m.deriv_L hd hp)
  have lhs := (h.diff_speed X).hasDerivAt.mul dm
  dsimp only [id_eq, uncurry] at lhs
  rw [hz _ hp, mul_zero, zero_add] at lhs
  refine lhs.unique ((h.deriv_transport c).congr_of_eventuallyEq ?_)

  have lt := continuousAt_id (x := (0:ℝ))
  have lx := lt.prodMk (continuousAt_const (y := X z.1))
  have lz := lt.prodMk (continuousAt_const (y := z))
  have lb := lt.prodMk ((continuousAt_const (y := X z.1)).prodMk cp.continuousAt)
  filter_upwards [
    lx.eventually (eventually_diff m.metric (by decide)),
    lb.eventually (eventually_diff (m.root _ hp) (by decide)),
    lz.eventually (eventually_diff dp le_rfl),
    lz.eventually (eventually_diff h.cd (by decide)),
    lz.eventually rule.eventually_nhds
  ] with t dg dB dp dH rule
  have law := ((continuousAt_const (y := t)).prodMk (continuousAt_id (x := z))).eventually rule
  obtain ⟨hd,hp,_⟩ := law.self_of_nhds
  have dc := diff_cart dg hd hp
  have hch : Change σ (H t) (cart (M t).g) X (p t) z :=
    ⟨hs,hx,hi,dp,dH,dc,law.mono fun _ e => e.2.2.2⟩
  have hf := hch.transport (B := uncurry (M t).B) (C := C t) dB (law.mono fun _ e => e.2.2.1)
  have hc : χ (cart (M t).g) (lift X (p t) z) = _ := char_cart dc hd hp
  rw [hc] at hf
  exact hf.symm

end Canon

/-!
# The pointwise EF ansatz

We will compute the linearization using a nonlinear family, here at one
spacetime point. In EF coordinates and an orthonormal angular frame we
specify the metric:
```
 r exp(2f) [ 2(q+v) ds² - 2 ds dy + |a (dθ + Z ds)|² ],
 a = M⁻ᵀ,   M = I − H/2.
```
Thus `A` is the EF frame; `R` is a change of frame so that `A R` sees
the form with round angular block. If well-posed the data is
`Valid` and the latter frame gives a `View`.

We prescribe the gas root in this metric at **fixed EF momentum**.
More precisely let the orientation-adjusted null covector have EF
components
```
 (-hamil c ζ, -c, ζ),     c > 0.
```
(The corresponding angular covector in the `View` is `M ζ`.)
The physical gas root at the corresponding Cartesian momentum `cart c ζ`
is prescribed to be `hom g c ζ = g(ζ/c)/c²`. This pairs well with
transport, which we will compute by Hamiltonian methods; and with the
`Sphere` API: `ζ/c` is the EF `arcW`.
-/

open Sphere

abbrev Strain := ℝ × ℝ × V 2 × Mat 2 2

abbrev Lens := Mat 4 4 × ℝ × ℝ

namespace Strain
variable (u : Strain)
abbrev f := u.1
abbrev v := u.2.1
abbrev Z := u.2.2.1
abbrev H := u.2.2.2
end Strain

namespace Lens
variable (l : Lens) (σ : ℝ) (u : Strain)

abbrev A := l.1
abbrev q := l.2.1
abbrev r := l.2.2

def ds := pack4 1 0 0

def ang (w : V 2) := pack4 0 0 w

def M := (1 : Mat 2 2) + (-1/2:ℝ) • u.H

def R := angBlock (M u)ᵀ + vecMulVec (ang (-u.Z)) ds

def frame := l.A * R u

def Q := l.q + u.v

def area := Real.exp (2 * u.f) * l.r

def metric := l.area u • pull (baseMat (l.Q u)) (l.frame u)⁻¹

structure Valid : Prop where
  view : View (l.metric u) (l.frame u) (l.Q u) (l.area u) σ
  detA : l.A.det ≠ 0
  detM : 0 < (M u).det

def hamil (c : ℝ) (ζ : V 2) :=
  -(l.Q u * c) + (M u *ᵥ ζ) ⬝ᵥ (M u *ᵥ ζ) / (2*c) - u.Z ⬝ᵥ ζ

def covector (c : ℝ) (ζ : V 2) := pack4 (-l.hamil u c ζ) (-c) ζ

def cart (c : ℝ) (ζ : V 2) := sp (outCov l.A σ (l.covector u c ζ))

def hom (g : V 2 → ℝ) (c : ℝ) (ζ : V 2) := g (c⁻¹ • ζ) / c^2

def root (g : V 2 → ℝ) (p : V 3) :=
  let k := into (l.metric u) l.A σ p
  hom g (-k 1) (tail2 k)

lemma R_mul (s y : ℝ) (w : V 2) :
    R u *ᵥ pack4 s y w = pack4 s y ((M u)ᵀ *ᵥ w - s • u.Z) := by
  rw [R, add_mulVec, angBlock_mulVec, vecMulVec_mulVec_real]
  simp [ang, ds, dot_pack4, smul_pack4, add_pack4, sub_eq_add_neg]

lemma trans_R_mul (s y : ℝ) (w : V 2) :
    (R u)ᵀ *ᵥ pack4 s y w = pack4 (s - u.Z ⬝ᵥ w) y (M u *ᵥ w) := by
  rw [R, transpose_add, transpose_angBlock, transpose_transpose, transpose_vecMulVec,
    add_mulVec, angBlock_mulVec, vecMulVec_mulVec_real]
  simp [ang, ds, dot_pack4, smul_pack4, add_pack4, sub_eq_add_neg]

lemma metric_symm : (l.metric u).IsSymm :=
  ((symm_baseMat _).pull _).smul _

lemma metric_pull (h : (l.frame u).det ≠ 0) :
    pull (l.metric u) (l.frame u) = l.area u • baseMat (l.Q u) := by
  rw [metric, smul_pull, ← pull_mul, mat_inv_mul h, pull_one]

@[simp] lemma M_zero : M 0 = 1 := by simp [M, Strain.H]

@[simp] lemma R_zero : R 0 = 1 := by
  apply ext_mulVec_pack4; simp [R_mul, Strain.Z]

@[simp] lemma frame_zero : l.frame 0 = l.A := by simp [frame]

@[simp] lemma Q_zero : l.Q 0 = l.q := add_zero _

@[simp] lemma area_zero : l.area 0 = l.r := by simp [area, Strain.f]

section

variable {σ} {G : Mat 4 4} (h : View G l.A l.q l.r σ)
include h

lemma metric_zero : l.metric 0 = G := by
  rw [metric, frame_zero, area_zero, Q_zero, ← smul_pull, ← h.eqn, ← pull_mul, mat_mul_inv h.det,
    pull_one]

lemma valid_zero : l.Valid σ 0 :=
  ⟨by simpa [metric_zero l h], h.det, by simp⟩

lemma root_base {B : V 3 → ℝ} {f : ℝ → ℝ} (ha : ArcRoot l.A l.q σ B f) (h0 : B 0 = 0)
    {g : V 2 → ℝ} (hg : ∀ w, g w = f (rad w) / rad w ^ 2 / √Real.pi) :
    l.root σ 0 g = B := by
  rw [ha.eq_image h h0]
  ext p
  simp only [root, hom, metric_zero l h, hg, arcImage, arcW, arcC, mul_pow,
    div_eq_mul_inv, mul_inv]
  ring

end

/-! ## Regularity -/

variable {l σ u}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {n : ℕ∞ω}

section

variable {l : E → Lens} {u : E → Strain}
    (dl : ContDiffAt ℝ n l x) (du : ContDiffAt ℝ n u x)

include du

lemma cd_M : ContDiffAt ℝ n (fun y => M (u y)) x :=
  contDiffAt_const.add (du.snd.snd.snd.const_smul _)

lemma cd_R : ContDiffAt ℝ n (fun y => R (u y)) x :=
  (cdGo x (cd_M du).matrix_transpose contDiff_angBlock.contDiffAt).add
    (Gas.cd_vecMulVec (contDiffAt_const.pack4 contDiffAt_const du.snd.snd.fst.neg)
      contDiffAt_const)

include dl

lemma cd_frame : ContDiffAt ℝ n (fun y => (l y).frame (u y)) x :=
  dl.fst.matrix_mul (cd_R du)

lemma cd_area : ContDiffAt ℝ n (fun y => (l y).area (u y)) x :=
  (du.fst.const_smul (2:ℝ)).exp.mul dl.snd.snd

lemma cd_Q : ContDiffAt ℝ n (fun y => (l y).Q (u y)) x := dl.snd.fst.add du.snd.fst

lemma cd_metric (h : (l x).Valid σ (u x)) :
    ContDiffAt ℝ n (fun y => (l y).metric (u y)) x :=
  (cd_area dl du).smul ((cdGo x (cd_Q dl du) contDiff_baseMat.contDiffAt).pull
    ((cd_frame dl du).matrix_inv h.view.det))

lemma cd_hamil {c : E → ℝ} {ζ : E → V 2}
    (dc : ContDiffAt ℝ n c x) (dz : ContDiffAt ℝ n ζ x) (hc : c x ≠ 0) :
    ContDiffAt ℝ n (fun y => (l y).hamil (u y) (c y) (ζ y)) x := by
  have mv := (cd_M du).matrix_mulVec dz
  exact ((((cd_Q dl du).mul dc).neg).add ((mv.dotProduct mv).div
    (dc.const_smul (2:ℝ)) (mul_ne_zero two_ne_zero hc))).sub (du.snd.snd.fst.dotProduct dz)

lemma cd_cart {c : E → ℝ} {ζ : E → V 2}
    (dc : ContDiffAt ℝ n c x) (dz : ContDiffAt ℝ n ζ x) (hc : c x ≠ 0)
    (hd : (l x).A.det ≠ 0) :
    ContDiffAt ℝ n (fun y => (l y).cart σ (u y) (c y) (ζ y)) x :=
  (cd_outCov dl.fst hd contDiffAt_const ((cd_hamil dl du dc dz hc).neg.pack4 dc.neg dz)).sp

lemma ev_valid (h : (l x).Valid σ (u x)) :
    ∀ᶠ y in 𝓝 x, (l y).Valid σ (u y) := by
  have hv := h.view
  have fc := (cd_frame dl du).continuousAt
  filter_upwards [
    fc.matrix_det.eventually_ne hv.det,
    (cd_area dl du).continuousAt.eventually (lt_mem_nhds hv.pos),
    (cd_metric dl du h).continuousAt.eventually_sliced hv.sliced
      (.of_forall fun _ => metric_symm ..),
    ((fc.matrix_elem 0 1).const_mul σ).eventually (lt_mem_nhds hv.orient),
    dl.fst.continuousAt.matrix_det.eventually_ne h.detA,
    (cd_M du).continuousAt.matrix_det.eventually (lt_mem_nhds h.detM)
  ] with y hd hp hs ho ha hm
  exact ⟨⟨⟨hp,metric_pull _ _ hd⟩,hs,hv.sign,ho⟩,ha,hm⟩

end

/-! ## Gas root -/

variable (l σ u)

@[simp] lemma root_zero (g) : l.root σ u g 0 = 0 := by simp [root, into, hom]

lemma root_homo (g) : Gas.Homo (-2) (l.root σ u g) := by
  intro r p hr _
  have e : into (l.metric u) l.A σ (r • p) = r • into (l.metric u) l.A σ p := by
    rw [into, into, wav_smul _ _ hr.le, mulVec_smul, smul_comm]
  simp only [root, e, hom, tail2, sp_smul, Pi.smul_apply, smul_eq_mul]
  rw [← mul_neg, _root_.mul_inv_rev, mul_smul, inv_smul_smul₀ hr.ne', mul_pow]
  simp only [_root_.zpow_neg, zpow_ofNat, div_eq_mul_inv, mul_inv]
  ring

lemma trans_covector {c : ℝ} (hc : 0 < c) (ζ : V 2) :
    (R u)ᵀ *ᵥ l.covector u c ζ =
      c • arcCov (l.Q u) (c⁻¹ • (M u *ᵥ ζ)) := by
  rw [covector, trans_R_mul, hamil, arcCov, smul_pack4,
    smul_inv_smul₀ hc.ne', mul_neg_one, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  congr 1
  field_simp
  ring

namespace Valid

variable {l σ u} (h : l.Valid σ u)
include h

lemma Rdet : (R u).det ≠ 0 := by
  have := h.view.det
  rw [frame, det_mul] at this
  exact right_ne_zero_of_mul this

variable {c : ℝ}

lemma out_covector (hc : 0 < c) (ζ : V 2) :
    outCov l.A σ (l.covector u c ζ) =
      c • outCov (l.frame u) σ (arcCov (l.Q u) (c⁻¹ • (M u *ᵥ ζ))) := by
  rw [← outCov_smul, ← trans_covector l u hc, frame, outCov_mul_right,
    mulVec_mulVec, ← transpose_mul, mat_mul_inv h.Rdet, transpose_one, one_mulVec]

lemma cart_aux (hc : 0 < c) (ζ : V 2) :
    l.cart σ u c ζ = c • momentum (l.frame u) (l.Q u) σ (c⁻¹ • (M u *ᵥ ζ)) := by
  rw [cart, h.out_covector hc, sp_smul, momentum]

lemma cart_ne (hc : 0 < c) (ζ : V 2) : l.cart σ u c ζ ≠ 0 := by
  rw [h.cart_aux hc]
  exact smul_ne_zero hc.ne' (h.view.momentum_ne _)

lemma wav_cart (hc : 0 < c) (ζ : V 2) :
    wav (l.metric u) (l.cart σ u c ζ) = outCov l.A σ (l.covector u c ζ) := by
  rw [h.cart_aux hc, wav_smul _ _ hc.le, h.view.wav_momentum, h.out_covector hc]

lemma root_cart (g) (hc : 0 < c) (ζ : V 2) :
    l.root σ u g (l.cart σ u c ζ) = hom g c ζ := by
  simp only [root, into, h.wav_cart hc, transpose_outCov _ _ h.detA,
    smul_smul, neg_mul_neg, h.view.sign, one_smul, covector, pack4_one, neg_neg,
    tail2_pack4]

lemma root_aux (g) (hc : 0 < c) (w : V 2) :
    l.root σ u g (c • momentum (l.frame u) (l.Q u) σ w) =
      g ((M u)⁻¹ *ᵥ w) / c^2 := by
  have := h.root_cart g hc (c • ((M u)⁻¹ *ᵥ w))
  rwa [h.cart_aux hc, mulVec_smul, inv_smul_smul₀ hc.ne',
    mulVec_mulVec, mat_mul_inv h.detM.ne', one_mulVec, hom, inv_smul_smul₀ hc.ne'] at this

lemma root_pole (g) (hc : 0 < c) :
    l.root σ u g (c • pole (l.frame u) σ) = 0 := by
  let p := c • pole (l.frame u) σ
  have he : into (l.metric u) (l.frame u) σ p =
      (R u)ᵀ *ᵥ into (l.metric u) l.A σ p := by
    rw [into, frame, transpose_mul, into, mulVec_smul, mulVec_mulVec]
  have he1 (k : V 4) : ((R u)ᵀ *ᵥ k) 1 = k 1 := by
    induction k using pack4_cases
    rw [trans_R_mul, pack4_one, pack4_one]
  have hh : -into (l.metric u) l.A σ p 1 = 0 := by
    rw [← he1 (into _ l.A σ p), ← he]
    exact h.view.c_pole hc.le
  change l.root σ u g p = 0
  simp [root, hom, hh]

end Valid

variable {l σ u}

lemma cd_root
    {l : E → Lens} {u : E → Strain} {g : E → V 2 → ℝ} {p : E → V 3}
    (dl : ContDiffAt ℝ n l x) (du : ContDiffAt ℝ n u x)
    (dg : ∀ w : E → V 2, ContDiffAt ℝ n w x → ContDiffAt ℝ n (fun y => g y (w y)) x)
    (hz : ∃ K, ∀ᶠ y in 𝓝 x, ∀ w : V 2, K < rad w → g y w = 0)
    (dp : ContDiffAt ℝ n p x) (hp : p x ≠ 0)
    (h : (l x).Valid σ (u x)) :
    ContDiffAt ℝ n (fun y => (l y).root σ (u y) (g y) (p y)) x := by
  have hv := ev_valid dl du h
  have hd := cd_M du
  obtain ⟨K,hz⟩ := hz
  have cp := (isCompact_closedBall (M (u x)) 1).prod (isCompact_closedBall (0 : V 2) K)
  obtain ⟨B,hB⟩ := cp.bddAbove_image (continuous_rad.comp
    (continuous_fst.matrix_mulVec continuous_snd)).continuousOn
  have hr : SmoothRay n (fun y => (l y).metric (u y)) (fun y => (l y).frame (u y))
      (fun y => (l y).Q (u y)) σ p x :=
    ⟨cd_metric dl du h, cd_frame dl du, (cd_Q dl du).continuousAt, dp, hp,
      hv.mono fun _ e => ⟨_,e.view⟩⟩
  apply hr.smooth (M := B)
  · filter_upwards [hv, hz, hd.continuousAt.eventually (Metric.closedBall_mem_nhds _ one_pos)]
      with y hy hz hb c hc
    refine ⟨hy.root_pole _ hc, fun w hw => ?_⟩
    rw [hy.root_aux _ hc, hz, zero_div]
    by_contra! he
    refine hw.not_ge (hB (a := rad w) ?_)
    refine ⟨(M (u y), (M (u y))⁻¹ *ᵥ w), ⟨hb, mem_closedBall_zero_iff.mpr ((norm_le_rad _).trans he)⟩, ?_⟩
    change rad (M (u y) *ᵥ (M (u y))⁻¹ *ᵥ w) = rad w
    rw [mulVec_mulVec, mat_mul_inv hy.detM.ne', one_mulVec]
  · intro c w dc dw hc
    refine ((dg _ ((hd.matrix_inv h.detM.ne').matrix_mulVec dw)).div (dc.pow 2)
      (pow_ne_zero _ hc.ne')).congr_of_eventuallyEq ?_
    filter_upwards [hv, dc.continuousAt.eventually (lt_mem_nhds hc)] with y hy hc using
      hy.root_aux _ hc _

/-! ## Independence of the angular frame -/

def rotate (l : Lens) (O : Mat 2 2) : Lens := (l.A * angBlock O, l.q, l.r)

structure Rot (u v : Strain) (O : Mat 2 2) : Prop where
  f : v.f = u.f
  speed : v.v = u.v
  Z : v.Z = Oᵀ *ᵥ u.Z
  H : v.H = pull u.H O

namespace Rot
variable {u v : Strain} {O} (h : Rot u v O) (ho : Oᵀ * O = 1)
include h ho

lemma rotM : M v = Oᵀ * M u * O := by
  rw [M, M, h.H, pull, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
    Matrix.add_mul, Matrix.smul_mul, ho]

lemma rotR : angBlock O * R v = R u * angBlock O := by
  have eo := _root_.mul_eq_one_comm.mp ho
  have e : O * (M v)ᵀ = (M u)ᵀ * O := by
    rw [h.rotM ho, transpose_mul, transpose_mul, transpose_transpose,
      ← Matrix.mul_assoc, eo, Matrix.one_mul]
  refine ext_mulVec_pack4 fun s y w => ?_
  rw [← mulVec_mulVec, R_mul, angBlock_mulVec, mulVec_sub, mulVec_mulVec, e,
    mulVec_smul, h.Z, mulVec_mulVec, eo, one_mulVec]
  rw [← mulVec_mulVec (pack4 s y w), angBlock_mulVec, R_mul, mulVec_mulVec]

lemma rot_metric (l) : (rotate l O).metric v = l.metric u := by
  have e : (l.rotate O).frame v = l.frame u * angBlock O := by
    simp only [frame, rotate, A, Matrix.mul_assoc, h.rotR ho]
  rw [metric, e, Matrix.mul_inv_rev, inv_angBlock ho, pull_mul, baseMat,
    pull_blocks_angBlock, show pull 1 Oᵀ = Oᵀᵀ * 1 * Oᵀ from rfl, transpose_transpose, Matrix.mul_one,
    _root_.mul_eq_one_comm.mp ho]
  simp only [metric, baseMat, rotate, Q, area, q, r, h.f, h.speed]

lemma rot_root {g g' : V 2 → ℝ} (hg : ∀ w, g' w = g (O *ᵥ w)) (l) (σ) :
    (rotate l O).root σ v g' = l.root σ u g := by
  ext p
  have e : into ((rotate l O).metric v) (rotate l O).A σ p =
      angBlock Oᵀ *ᵥ into (l.metric u) l.A σ p := by
    rw [into, h.rot_metric ho, into, mulVec_smul, mulVec_mulVec, ← transpose_angBlock,
      ← transpose_mul]; rfl
  simp only [root, e]
  generalize into _ _ _ _ = k
  induction k using pack4_cases
  simp only [angBlock_mulVec, pack4_one, tail2_pack4, hom, hg]
  rw [mulVec_smul, mulVec_mulVec, _root_.mul_eq_one_comm.mp ho, one_mulVec]

end Rot

def scale (l : Lens) (a : ℝ) : Lens := (a • l.A, l.q, a^2 * l.r)

lemma metric_scale (l : Lens) {a : ℝ} (ha : a ≠ 0) (u : Strain) :
    (l.scale a).metric u = l.metric u := by
  simp only [metric, frame, Q, area, A, q, r, scale, Matrix.smul_mul]
  rw [mat_inv_real_smul, pull_smul, smul_smul]
  congr 1
  field_simp

lemma root_scale (l : Lens) (σ) {a : ℝ} (ha : a ≠ 0) (u : Strain)
    {g g' : V 2 → ℝ} (hg : ∀ w, g' w = a * g w) :
    (l.scale a).root σ u g' = a⁻¹ • l.root σ u g := by
  ext p
  have e : into ((l.scale a).metric u) (l.scale a).A σ p =
      a • into (l.metric u) l.A σ p := by
    rw [l.metric_scale ha]; simp only [into, A, scale, transpose_smul, smul_mulVec]
    rw [smul_comm]
  simp only [root, e, hom, tail2, sp_smul, Pi.smul_apply, smul_eq_mul]
  rw [← mul_neg, _root_.mul_inv_rev, mul_smul, inv_smul_smul₀ ha, mul_pow, hg]
  simp only [div_eq_mul_inv, mul_inv]
  rw [mul_mul_mul_comm, show a * (a ^ 2)⁻¹ = a⁻¹ by field_simp]

/-! ## Variation -/

variable (l u)

def dR := blocks 0 0 0 0 ((-1/2:ℝ) • u.Hᵀ) + vecMulVec (ang (-u.Z)) ds

def baseVariation := blocks (2*u.v) 0 0 0 0

/-- Variation of the frame metric divided by the background squared-radius factor. -/
def strain (q : ℝ) (u : Strain) :=
  baseVariation u - ((dR u)ᵀ + dR u) + (2*u.f) • baseMat q

def jump (c : ℝ) (ζ : V 2) :=
  -(u.v * c) - ζ ⬝ᵥ (u.H *ᵥ ζ) / (2*c) - u.Z ⬝ᵥ ζ

lemma deriv_line (w : E) : HasDerivAt (fun t : ℝ => t • w) w 0 := by
  simpa using (hasDerivAt_id' (0:ℝ)).smul_const w

lemma deriv_Q : HasDerivAt (fun t : ℝ => l.Q (t • u)) u.v 0 :=
  (deriv_line u.v).const_add l.q

lemma deriv_area :
    HasDerivAt (fun t : ℝ => l.area (t • u)) (2*u.f * l.r) 0 := by
  have d := ((deriv_line u.f).const_mul 2).exp.mul_const l.r
  simp only [zero_smul, mul_zero, Real.exp_zero, one_mul] at d
  exact d

lemma deriv_M :
    HasDerivAt (fun t : ℝ => M (t • u)) ((-1/2:ℝ) • u.H) 0 :=
  ((deriv_line u.H).const_smul (-1/2:ℝ)).const_add 1

lemma deriv_detM (h : u.H.trace = 0) :
    HasDerivAt (fun t : ℝ => (M (t • u)).det) 0 0 := by
  have d := derGo (f := Matrix.det) 0 (deriv_M u)
    ((contDiffAt_id (n := 1)).matrix_det.differentiableAt_one)
  rw [zero_smul, M_zero, fderiv_det_apply_of_ne_zero (by simp), inv_one, Matrix.one_mul,
    trace_smul, h, smul_zero, mul_zero] at d
  exact d

lemma deriv_hamil (c : ℝ) (ζ : V 2) :
    HasDerivAt (fun t : ℝ => l.hamil (t • u) c ζ) (jump u c ζ) 0 := by
  have dc := hasDerivAt_const (0:ℝ) ζ
  have mv := (deriv_M u).matrix_mulVec dc
  have d := (((deriv_Q l u).mul_const c).neg.add
    ((mv.dotProduct mv).div_const (2*c))).sub ((deriv_line u.Z).dotProduct dc)
  simp only [zero_smul, M_zero, one_mulVec, smul_mulVec, add_zero,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_zero] at d
  rw [dotProduct_comm (u.H *ᵥ ζ)] at d
  unfold jump
  convert! d using 1
  · ext; simp [hamil, Strain.Z]
  · ring

lemma deriv_covector (c : ℝ) (ζ : V 2) :
    HasDerivAt (fun t : ℝ => l.covector (t • u) c ζ) ((-jump u c ζ) • ds) 0 := by
  rw [ds, smul_pack4, mul_one, mul_zero, smul_zero]
  exact (l.deriv_hamil u c ζ).neg.pack4 (hasDerivAt_const ..) (hasDerivAt_const ..)

lemma R_smul (t : ℝ) : R (t • u) = 1 + t • dR u := by
  simp only [R, dR, smul_add, M, Strain.H, Strain.Z, Prod.smul_fst, Prod.smul_snd]
  rw [transpose_add, transpose_one, transpose_smul, transpose_smul, smul_comm _ t,
    ← add_assoc, ← blocks_one_eq, smul_blocks, ← blocks_add]
  simp only [mul_zero, add_zero, angBlock]
  rw [← smul_vecMulVec, ang, ang, smul_pack4, mul_zero, smul_neg]

lemma deriv_R : HasDerivAt (fun t : ℝ => R (t • u)) (dR u) 0 := by
  simp only [R_smul]
  exact (deriv_line _).const_add 1

lemma deriv_base : HasDerivAt (fun t : ℝ => baseMat (l.Q (t • u))) (baseVariation u) 0 :=
  blocksL.hasFDerivAt.comp_hasDerivAt 0
    (((l.deriv_Q u).const_mul 2).prodMk (hasDerivAt_const _ (-1,-1,0,1)))

lemma base_dR (q : ℝ) : baseMat q * dR u = dR u := by
  rw [dR, Matrix.mul_add]
  simp [baseMat, blocks_mul, ang, mul_vecMulVec, blocks_mulVec]

lemma trans_dR_base (q : ℝ) : (dR u)ᵀ * baseMat q = (dR u)ᵀ := by
  rw [← (symm_baseMat q).eq, ← transpose_mul, base_dR]

lemma pull_metric (hd : l.A.det ≠ 0) :
    pull (l.metric u) l.A = l.area u • pull (baseMat (l.Q u)) (R u)⁻¹ := by
  rw [metric, frame, Matrix.mul_inv_rev, smul_pull, ← pull_mul, Matrix.mul_assoc,
    mat_inv_mul hd, Matrix.mul_one]

lemma deriv_metric (hd : l.A.det ≠ 0) :
    HasDerivAt (fun t : ℝ => pull (l.metric (t • u)) l.A) (l.r • strain l.q u) 0 := by
  have dr := (deriv_R u).matrix_inv (by simp)
  have h := (l.deriv_area u).smul
    ((dr.matrix_transpose.matrix_mul (l.deriv_base u)).matrix_mul dr)
  simp only [zero_smul, Q_zero, area_zero, R_zero, inv_one, transpose_one,
    transpose_neg, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg,
    trans_dR_base, base_dR] at h
  simp only [l.pull_metric _ hd]
  convert! h using 1
  rw [strain, smul_add, smul_smul, _root_.mul_comm l.r]
  congr 2
  abel

end Lens

/-!
# EF stress variation
-/

open Sphere MeasureTheory
open scoped Real
namespace Lens

private lemma change_vars {N : Mat 2 2} (hn : 0 < N.det) (f : V 2 → Mat 4 4) :
    ∫ w, f w = N.det • ∫ w, f (N *ᵥ w) := by
  let L : V 2 →L[ℝ] V 2 := LinearMap.toContinuousLinearMap (Matrix.toLin' N)
  have hi : Function.Injective L := mulVec_injective_iff_det_ne.mpr hn.ne'
  have hs : Function.Surjective L :=
    LinearMap.surjective_of_injective (f := L.toLinearMap) hi
  have hd : L.det = N.det := LinearMap.det_toLin' N
  have := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun _ _ => L.hasFDerivAt.hasFDerivWithinAt) hi.injOn f
  rw [image_univ, hs.range_eq, setIntegral_univ, setIntegral_univ, integral_smul, hd,
    abs_of_pos hn] at this
  exact this

variable (l : Lens) (σ : ℝ) (u : Strain)

def pulled (g : V 2 → ℝ) :=
  pull (Gas.tensor (l.metric u) ((l.root σ u g)^2)) l.A

/-- Density in `dζ`, at c=1. Only the determinant comes from changing the
angular variable; we keep the two copies of the wave covector in the original
EF frame. -/
def kernel (g : V 2 → ℝ) (ζ : V 2) :=
  ((l.area u)⁻¹ * (M u).det * g ζ^2) •
    vecMulVec (l.covector u 1 ζ) (l.covector u 1 ζ)

variable {l σ u}

lemma pulled_eq (h : l.Valid σ u) (g)
    (hg : ∀ p, p ≠ 0 → ContinuousAt (l.root σ u g) p) :
    l.pulled σ u g = ∫ w, l.kernel u g w := by
  have hb : Gas.Homo (-4) ((l.root σ u g)^2) := by
    intro c p hc hp
    rw [Pi.pow_apply, l.root_homo _ _ _ hc hp, Pi.pow_apply, mul_pow]
    congr 1
    simp only [_root_.zpow_neg, zpow_ofNat, inv_pow, ← pow_mul]
  have e : l.A = l.frame u * (R u)⁻¹ := by
    rw [frame, Matrix.mul_assoc, mat_mul_inv h.Rdet, Matrix.mul_one]
  rw [pulled, e, pull_mul,
    (Path.arc_tensor h.view hb (fun p hp => (hg p hp).pow 2)).2,
    smul_pull, Gas.pull_integral (by rw [det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero h.Rdet),
    change_vars h.detM, smul_smul, ← integral_smul]
  refine integral_congr_ae (.of_forall fun w => ?_)
  have hc := l.trans_covector u one_pos w
  rw [one_smul, inv_one, one_smul] at hc
  have hr := h.root_aux g one_pos (M u *ᵥ w)
  rw [one_smul, one_pow, div_one, mulVec_mulVec, mat_inv_mul h.detM.ne', one_mulVec] at hr
  beta_reduce
  rw [arcKernel, Pi.pow_apply, hr, smul_pull, pull_vecMulVec,
    ← hc, mulVec_mulVec, ← transpose_mul, mat_mul_inv h.Rdet, transpose_one,
    one_mulVec, smul_smul, kernel]

section

variable {f : ℝ → V 2 → Mat 4 4}

/-- Differentiate on compact support, *then* take polar coordinates; no cutoff at
the origin in `w`. -/
private lemma deriv_polar
    (df : ∀ w, ContDiffAt ℝ 1 (Function.uncurry f) (0,w))
    {K : Set (V 2)} (hc : IsCompact K)
    (hz : ∀ w, w ∉ K → ∀ t, f t w = 0) :
    HasDerivAt (fun t => ∫ w, f t w)
      (∫ z in Ioi 0, ∫ θ in Ioc (-π) π, z • deriv (fun t => f t (polarW θ z)) 0) 0 := by
  let d w := deriv (fun t => f t w) 0
  have dc : Continuous d := continuous_iff_continuousAt.mpr fun w =>
    (cd_deriv (k := 0) (df w)).continuousAt
  have dz : ∀ w, w ∉ K → d w = 0 := by
    intro w hw
    simp [d, hz w hw]
  have di : Integrable d := dc.integrable_of_hasCompactSupport
    (.of_support_subset_isCompact hc (fun w h => by_contra fun hw => h (dz w hw)))
  obtain ⟨ip,eq⟩ := Path.to_polar di
  rw [integral_prod _ ip] at eq
  have hd : HasDerivAt (fun t => ∫ w in K, f t w) (∫ w in K, d w) 0 :=
    hasDerivAt_setIntegral_compact hc (fun w _ => df w)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero dz, eq] at hd
  exact hd.congr_of_eventuallyEq (.of_forall fun t =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw => hz w hw t)).symm)

end

private lemma deriv_square {k : ℝ → V 4} {v} (d : HasDerivAt k v 0) :
    HasDerivAt (fun t => vecMulVec (k t) (k t))
      (vecMulVec v (k 0) + vecMulVec (k 0) v) 0 := by
  apply (hasDerivAt_pi (E' := fun _ : Fin 4 => V 4)).mpr
  intro i
  exact hasDerivAt_pi.mpr fun j => (hasDerivAt_pi.mp d i).mul (hasDerivAt_pi.mp d j)

/-- Variation of the two-tensor density in logarithmic-angular variables.
Here `f` varies the conformal radius, `p` is the root, `w` its variation
(at fixed EF spatial momentum), `j` varies the Hamiltonian, `k` is the
EF wave covector. Does not include the overall inverse-area factor. -/
def response (f p w j : ℝ) (k : V 4) : Mat 4 4 :=
  (2*p*w - 2*f*p^2) • vecMulVec k k -
  (j*p^2) • (vecMulVec ds k + vecMulVec k ds)

variable (l u)

private def weight (c : ℝ) (ζ : V 2) (p : ℝ) :=
  ((l.area u)⁻¹ * (M u).det * p^2) •
    vecMulVec (l.covector u c ζ) (l.covector u c ζ)

private lemma deriv_weight (hr : l.r ≠ 0) (ht : u.H.trace = 0)
    (c : ℝ) (ζ : V 2) {p : ℝ → ℝ} {w} (dp : HasDerivAt p w 0) :
    HasDerivAt (fun t : ℝ => weight l (t • u) c ζ (p t))
      (l.r⁻¹ • response u.f (p 0) w (jump u c ζ) (l.covector 0 c ζ)) 0 := by
  have d := ((((l.deriv_area u).inv (by simpa)).mul (deriv_detM u ht)).mul (dp.pow 2)).smul
    (deriv_square (l.deriv_covector u c ζ))
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, zero_smul, area_zero,
    M_zero, det_one, mul_one, mul_zero, add_zero, smul_vecMulVec, vecMulVec_smul,
    ← smul_add, smul_smul] at d
  convert! d using 1
  rw [response, sub_eq_add_neg, add_comm, smul_add, smul_neg, smul_smul,
    ← neg_smul, smul_smul]
  congr 2 <;> field_simp
  ring

lemma covector_scaled {z : ℝ} (hz : z ≠ 0) (ζ : V 2) :
    l.covector u 1 (z • ζ) = z • l.covector u z⁻¹ ζ := by
  simp only [covector, hamil, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_pack4]
  congr 1 <;> field_simp

private lemma kernel_scaled (g) {z : ℝ} (hz : z ≠ 0) (ζ : V 2) :
    l.kernel u g (z • ζ) = (z⁻¹)^2 • weight l u z⁻¹ ζ (hom g z⁻¹ ζ) := by
  rw [kernel, l.covector_scaled u hz, smul_vecMulVec, vecMulVec_smul,
    weight, hom, inv_inv, smul_smul, smul_smul, smul_smul]
  congr 1
  field_simp

variable {l u}

private lemma eq_jac (hr : l.r ≠ 0) (ht : u.H.trace = 0)
    (g w : V 2 → ℝ) {z : ℝ} (hz : z ≠ 0) (θ : ℝ) :
    z • deriv (fun t : ℝ => l.kernel (t • u) (g + t • w) (polarW θ z)) 0 =
    let ζ := polarW θ 1
    (l.r⁻¹ * z⁻¹) • response u.f (hom g z⁻¹ ζ) (hom w z⁻¹ ζ)
      (jump u z⁻¹ ζ) (l.covector 0 z⁻¹ ζ) := by
  dsimp only
  set ζ := polarW θ 1
  have e : polarW θ z = z • ζ := by
    unfold ζ polarW; rw [← mulVec_smul, smul_ax, mul_one]
  have dp : HasDerivAt (fun t : ℝ => hom (g + t • w) z⁻¹ ζ) (hom w z⁻¹ ζ) 0 :=
    ((deriv_line _).const_add _).div_const _
  simp_rw [e, kernel_scaled _ _ _ hz]
  have dw := ((deriv_weight l u hr ht z⁻¹ ζ dp).const_smul (z⁻¹ ^ 2)).deriv
  simp only [zero_smul, add_zero] at dw
  refine (congrArg (z • ·) dw).trans ?_
  rw [smul_smul, smul_smul]
  congr 1
  field_simp

private lemma cd_kernel {g w : V 2 → ℝ}
    (u) (hr : l.r ≠ 0) (dg : ContDiff ℝ 1 g) (dw : ContDiff ℝ 1 w)
    (ζ : V 2) :
    ContDiffAt ℝ 1 (fun x : ℝ × V 2 =>
      l.kernel (x.1 • u) (g + x.1 • w) x.2) (0,ζ) := by
  have du : ContDiffAt ℝ 1 (fun x : ℝ × V 2 => x.1 • u) (0,ζ) :=
    contDiffAt_fst.smul contDiffAt_const
  have dp := (dg.comp contDiff_snd).contDiffAt (x := ((0:ℝ),ζ)) |>.add
    (contDiffAt_fst.smul (dw.comp contDiff_snd).contDiffAt)
  have dm := (cd_area (contDiffAt_const (c := l)) du).inv (by simpa)
  have dk := (cd_hamil (contDiffAt_const (c := l)) du contDiffAt_const contDiffAt_snd
    one_ne_zero).neg.pack4 (contDiffAt_const (c := -1)) contDiffAt_snd
  exact ((dm.mul (cd_M du).matrix_det).mul (dp.pow 2)).smul (Gas.cd_vecMulVec dk dk)

theorem deriv_pulled (h : l.Valid σ 0) (ht : u.H.trace = 0)
    {g w : V 2 → ℝ} (dg : ContDiff ℝ 1 g) (dw : ContDiff ℝ 1 w)
    (hz : ∃ K, ∀ ζ, K < rad ζ → g ζ = 0 ∧ w ζ = 0) :
    HasDerivAt (fun t : ℝ => l.pulled σ (t • u) (g + t • w))
      (∫ z in Ioi 0, ∫ θ in Ioc (-π) π,
        let ζ := polarW θ 1
        (l.r⁻¹ * z⁻¹) • response u.f (hom g z⁻¹ ζ) (hom w z⁻¹ ζ)
          (jump u z⁻¹ ζ) (l.covector 0 z⁻¹ ζ)) 0 := by
  have hr : l.r ≠ 0 := by simpa using h.view.pos.ne'
  obtain ⟨K,hz⟩ := hz
  have he (t : ℝ) (ζ) (hζ : K < rad ζ) : (g + t • w) ζ = 0 := by
    simp [(hz ζ hζ).1,(hz ζ hζ).2]
  let f (t : ℝ) := l.kernel (t • u) (g + t • w)
  have hv : ∀ᶠ t : ℝ in 𝓝 0, l.Valid σ (t • u) :=
    ev_valid (n := 0) contDiffAt_const (contDiffAt_id.smul contDiffAt_const) (by simpa)
  have eq : (fun t : ℝ => l.pulled σ (t • u) (g + t • w)) =ᶠ[𝓝 0] fun t => ∫ ζ, f t ζ := by
    filter_upwards [hv] with t hv
    apply pulled_eq hv
    intro p hp
    refine (cd_root (n := 1) (g := fun _ => g + t • w) contDiffAt_const contDiffAt_const
      ?_ ⟨K,.of_forall fun _ => he t⟩ contDiffAt_id hp hv).continuousAt
    exact fun _ dq => cdGo _ dq (dg.add (dw.const_smul t)).contDiffAt
  have hh (ζ) (hζ : ζ ∉ Metric.closedBall (0 : V 2) K) (t) : f t ζ = 0 := by
    have := he t ζ (lt_of_lt_of_le (not_le.mp (mt mem_closedBall_zero_iff.mpr hζ)) (norm_le_rad _))
    simp only [f, kernel, this, sq, mul_zero, zero_smul]
  have hd := deriv_polar (f := f) (cd_kernel u hr dg dw) (isCompact_closedBall _ _) hh
  convert! hd.congr_of_eventuallyEq eq using 1
  exact setIntegral_congr_fun measurableSet_Ioi fun z hz =>
    setIntegral_congr_fun measurableSet_Ioc fun θ _ =>
      (eq_jac hr ht g w (mem_Ioi.mp hz).ne' θ).symm

end Lens

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec
