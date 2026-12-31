module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.FaceDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Components
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalQShellFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.FaceExtension
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SmoothStep

/-!
# Scri charges and silence

[V] Q4.4. Corrected charge flux; Weyl components on silent intervals.
Then radiation prescription theorem `radiate`: extend a normalized
incoming face with pulses targeted to a constant positive mass; constraints
used in the calculation will hold in the subsequent development.

`Cut`: full constraints and normalization at a section; `Cut.flux`.
`Silent`: shear, news and d₄ vanish in addition.
`Quiet`: also mass prescribed. Includes the transverse derivative checks
of S_screen and d₃ (Z copy) needed at the cut for the asymptotic comparison.

See [V]. We assume the DN shear prescription API;
though its proof also considers shear-news identities, we rederive
the formulas we need directly from the component equations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Radiation

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Set Filter Topology

open DN
open scoped Quaternion ComplexConjugate

/-! ## Component projections -/

def Xp (i : ix) : State →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (.fst ℝ A B)

def Zp (i : iz) : State →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (.snd ℝ A B)

def pairC (a b : State →L[ℝ] ℝ) : State →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp (a.prod b)

def chiP (i j : Fin 2) := Zp (.chi (pair i j))
def ssP (i j : Fin 2) := Xp (.ss (pair i j))
def sLP (i : Fin 2) := Xp (.sL i)

def dxP (i : Fin 4) := pairC (Xp (.d i 0)) (Xp (.d i 1))
def dzP (i : Fin 4) := pairC (Zp (.d i 0)) (Zp (.d i 1))

def shearP := pairC ((chiP 0 0 - chiP 1 1).smulRight (2 : ℝ)⁻¹) (chiP 0 1)
def newsP := pairC ((ssP 0 0 - ssP 1 1).smulRight (2 : ℝ)⁻¹) (ssP 0 1)
def rhoP := Complex.reCLM.comp (dxP 2)

lemma shearP_apply : ⇑shearP = shear := rfl
lemma newsP_apply : ⇑newsP = news := rfl

section

variable {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

lemma project_deriv (p : Y →L[ℝ] Z) {f : ℝ → Y} {a : ℝ} {x : Y}
    (hf : HasDerivAt f x a) : HasDerivAt (fun t => p (f t)) (p x) a :=
  p.hasFDerivAt.comp_hasDerivAt a hf

lemma deriv_congr {a b u : ℝ} (hab : a < b) (hu : u ∈ Icc a b)
    {f g : ℝ → Y} {x y : Y}
    (hf : HasDerivAt f x u) (hg : HasDerivAt g y u) (h : EqOn f g (Icc a b)) :
    x = y :=
  (uniqueDiffOn_Icc hab u hu).eq_deriv _ hf.hasDerivWithinAt
    (hg.hasDerivWithinAt.congr h (h hu))

end

/-! ## Corrected mass aspect -/

def pt (u : ℝ) (g : ℍ[ℝ]) : Shell := ((u, 0), g)

private lemma pt_y (u g) : (pt u g).1.2 = 0 := rfl

def divs (v : DN.Field) (x : Shell) :=
  sL (dang 0 v x) 0 + sL (dang 1 v x) 1

/-- Corrected Scri charge (−2 times the corrected mass aspect of [V]).
Uses the X copy of d₂. `divs` is div of S_L-screen; this component is
itself div of shear by Codazzi. -/
def charge (v : DN.Field) (x : Shell) :=
  rhoP (v x) - divs v x + 2 * (shear (v x) * conj (news (v x))).re

structure Cut (v : DN.Field) (u : ℝ) : Prop where
  reg {g : ℍ[ℝ]} : ‖g‖ = 1 → CAt 2 v (pt u g)
  perfect {g : ℍ[ℝ]} : ‖g‖ = 1 → DN.Perfect v (pt u g)
  gauge {g : ℍ[ℝ]} : ‖g‖ = 1 → Gauge u (v (pt u g))

variable {v : DN.Field} {u : ℝ} {g : ℍ[ℝ]}

-- When doing the cut calculation at g:

local notation "x₀" => (pt u g)

namespace Cut

variable (h : Cut v u) (hg : ‖g‖ = 1)
include h hg

lemma diff : DifferentiableAt ℝ v x₀ :=
  (h.reg hg).differentiableAt (by decide)

lemma d : HasDerivAt (fun t => v (pt t g)) (du v x₀) u :=
  hasDerivAt_u (h.diff hg)

lemma N_eq : N v x₀ = du v x₀ := by
  simp [N, f, (h.gauge hg).F_eq, (h.gauge hg).b_eq]

lemma e_eq (i : Fin 2) : e v x₀ i = dang i.castSucc v x₀ := by
  simp [e, (h.gauge hg).E_eq, ite_smul]

lemma dup : agree (v x₀) := (h.perfect hg).inc.dup

lemma droll (i : Fin 2) :
    HasDerivAt (fun t => v (pt u (g * turn i.castSucc t))) (e v x₀ i) 0 := by
  rw [h.e_eq hg]
  exact hasDerivAt_roll_zero _ (h.diff hg)

lemma e_zero {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (p : State →L[ℝ] Y) (i : Fin 2) {c : Y}
    (hp : ∀ g', ‖g'‖ = 1 → p (v (pt u g')) = c) : p (e v x₀ i) = 0 :=
  (project_deriv p (h.droll hg i)).unique
    ((hasDerivAt_const 0 c).congr_of_eventuallyEq
      (Eventually.of_forall fun t => hp _ (by simp [norm_mul, hg])))

lemma du_chi (i j) : chi (du v x₀) i j = ss (v x₀) i j := by
  have H := (h.perfect hg).inc.ric_eq i j
  have hz : P (e v x₀ i) j = 0 :=
    h.e_zero hg (Zp (.P j)) i (fun _ hg' => (h.gauge hg').P_eq j)
  simpa [pt_y, ric, hz, (h.gauge hg).P_eq, mu,
    h.N_eq hg, sub_eq_zero] using H

-- Shear → news → radiative Weyl component

lemma d_shear :
    HasDerivAt (fun t => shear (v (pt t g))) (news (v x₀)) u :=
  (project_deriv shearP (h.d hg)).congr_deriv (by
    simp [shearP_apply, shear, h.du_chi hg, news])

lemma d_news :
    HasDerivAt (fun t => news (v (pt t g))) (conj (weyl (v x₀) 4) / 4) u := by
  refine (project_deriv newsP (h.d hg)).congr_deriv ?_
  have H (i j) : ss (du v x₀) i j =
      stf (conj (weyl (v x₀) 4)) (pair i j) / 4 := by
    rw [← h.N_eq hg, (h.perfect hg).inc.rowsN.ss_eq]
    simp [pt]
  rw [newsP_apply, news, H, H, H]
  generalize (conj _ : ℂ) = z
  apply Complex.ext
  · rw [Complex.div_ofNat_re]
    change (z.re / 4 - -z.re / 4) / 2 = _
    ring
  · rw [Complex.div_ofNat_im]
    rfl

lemma du_sL :
    sL (du v x₀) 0 = (dz (v x₀).2 2).re / 2 ∧
    sL (du v x₀) 1 = -(dz (v x₀).2 2).im / 2 := by
  rw [← h.N_eq hg, (h.perfect hg).inc.rowsN.sL_eq, (h.perfect hg).inc.rowsN.sL_eq]
  simp [(h.gauge hg).P_eq, pt_y, weyl, part]

-- Commute the roll past ∂u; at this cut we can substitute q/spatial
-- derivative of q for projected ∂u/spatial derivative thereof.

private lemma du_e_component (i : Fin 2) (p q : State →L[ℝ] ℝ)
    (hp : ∀ g', ‖g'‖ = 1 → p (du v (pt u g')) = q (v (pt u g'))) :
    HasDerivAt (fun t => p (dang i.castSucc v (pt t g))) (q (e v x₀ i)) u := by
  have hu := ((h.reg hg).du (l := 1) (by decide)).differentiableAt (by decide)
  have ha := ((h.reg hg).dang (l := 1) i.castSucc (by decide)).differentiableAt (by decide)
  refine (project_deriv p (hasDerivAt_u ha)).congr_deriv ?_
  rw [du_dang _ (h.reg hg)]
  exact (project_deriv p (hasDerivAt_roll_zero i.castSucc hu)).unique
    ((project_deriv q (h.droll hg i)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => hp (g * turn i.castSucc t) (by simp [norm_mul, hg])))

lemma d_divs :
    HasDerivAt (fun t => divs v (pt t g))
      ((dz (e v x₀ 0).2 2).re / 2 + -(dz (e v x₀ 1).2 2).im / 2) u := by
  let p := (Zp (.d 2 0)).smulRight (2 : ℝ)⁻¹
  let q := (-Zp (.d 2 1)).smulRight (2 : ℝ)⁻¹
  exact (h.du_e_component hg 0 (sLP 0) p (fun _ hg' => (h.du_sL hg').1)).add
    (h.du_e_component hg 1 (sLP 1) q (fun _ hg' => (h.du_sL hg').2))

-- Bianchi for the X copy of d₂

lemma connN_zero (i) : connN (v x₀) i = 0 := by
  have hp : P (v x₀) = 0 := funext (h.gauge hg).P_eq
  simp [connN, conn, hp, show cplx 0 = 0 by rfl]

omit h hg in
lemma connE_eq (s : State) (a i) :
    connE 0 s a i = (4 - i) / 2 * cplx (chi s a) * weyl s (i + 1) := by
  have hm : mu 0 s a = 0 := funext (fun _ => by simp [mu])
  simp [connE, conn, hm, q, show cplx 0 = 0 by rfl]

omit h hg in
private lemma connE_three (s : State) :
    connE 0 s 0 3 + Complex.I * connE 0 s 1 3 = shear s * weyl s 4 := by
  rw [connE_eq, connE_eq, ← mul_assoc Complex.I, ← add_mul]
  congr 1
  apply Complex.ext <;>
    simp only [shear, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.sub_re, Complex.sub_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.natCast_re, Complex.natCast_im,
      Complex.I_re, Complex.I_im, cplx, chi_symm s 1 0] <;>
    ring

lemma du_dx_two :
    dx (du v x₀).1 2 =
      -(shear (v x₀) * weyl (v x₀) 4 / 2) +
      (dz (e v x₀ 0).2 2 + Complex.I * dz (e v x₀ 1).2 2) / 2 := by
  rw [← h.N_eq hg, (h.perfect hg).inc.rowsN.d, h.connN_zero hg,
    pt_y, show (2 : Fin 4).val + 1 = 3 by rfl,
    connE_three, zero_sub]

omit h hg in
private lemma flux_id (a b d p q : ℂ) :
    (-(a * d / 2) + (p + Complex.I * q) / 2).re - (p.re / 2 + -q.im / 2)
      + 2 * (b * conj b + a * conj (conj d / 4)).re = 2 * ‖b‖ ^ 2 := by
  rw [map_div₀, map_ofNat]
  simp only [Complex.add_re, Complex.neg_re, Complex.div_ofNat_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.div_ofNat_im,
    Complex.sq_norm, Complex.normSq_apply]
  ring

/-- Pointwise Scri flux law. -/
theorem flux :
    HasDerivAt (fun t => charge v (pt t g)) (2 * ‖news (v x₀)‖ ^ 2) u := by
  have hd := project_deriv Complex.conjCLE.toContinuousLinearMap (h.d_news hg)
  have hm := project_deriv Complex.reCLM ((h.d_shear hg).mul hd)
  refine (((project_deriv rhoP (h.d hg)).sub (h.d_divs hg)).add
    (hm.const_mul 2)).congr_deriv ?_
  rw [show rhoP (du v x₀) = (dx (du v x₀).1 2).re by rfl, h.du_dx_two hg]
  exact flux_id ..

end Cut

/-! ## Silent and quiet intervals -/

/-- Pointwise silence conditions as on a cut of a silent interval. -/
structure Silent (v : DN.Field) (u : ℝ) : Prop extends Cut v u where
  shear_zero {g : ℍ[ℝ]} : ‖g‖ = 1 → shear (v (pt u g)) = 0
  news_zero {g : ℍ[ℝ]} : ‖g‖ = 1 → news (v (pt u g)) = 0
  d4 {g : ℍ[ℝ]} : ‖g‖ = 1 → weyl (v (pt u g)) 4 = 0

lemma silent_interval {a b : ℝ} (hab : a < b) (hc : ∀ u ∈ Icc a b, Cut v u)
    (hs : ∀ u ∈ Icc a b, ∀ g, ‖g‖ = 1 → shear (v (pt u g)) = 0) :
    ∀ u ∈ Icc a b, Silent v u := by
  have hn (u) (hu : u ∈ Icc a b) (g) (hg : ‖g‖ = 1) : news (v (pt u g)) = 0 :=
    deriv_congr hab hu ((hc u hu).d_shear hg) (hasDerivAt_const u 0)
      (fun _ ht => hs _ ht g hg)
  intro u hu
  refine ⟨hc u hu, hs u hu _, hn u hu _, ?_⟩
  intro g hg
  simpa using deriv_congr hab hu ((hc u hu).d_news hg) (hasDerivAt_const u 0)
    (fun _ ht => hn _ ht g hg)

private lemma isotropic (m : Fin 2 → Fin 2 → ℝ) (hm : m 1 0 = m 0 1)
    (a : ℝ) (ha : m 0 0 + m 1 1 = a)
    (hs : (⟨(m 0 0 - m 1 1) / 2, m 0 1⟩ : ℂ) = 0) (i j) :
    m i j = if i = j then a / 2 else 0 := by
  have hre : (m 0 0 - m 1 1) / 2 = 0 := congrArg Complex.re hs
  have him : m 0 1 = 0 := congrArg Complex.im hs
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte,
    zero_ne_one, one_ne_zero]
  · linear_combination ha / 2 + hre
  · exact him
  · exact hm.trans him
  · linear_combination ha / 2 - hre

namespace Silent

variable (h : Silent v u) (hg : ‖g‖ = 1)
include h hg

lemma chi_eq (i j) : chi (v x₀) i j = if i = j then u / 2 else 0 :=
  isotropic _ rfl _ (h.gauge hg).chi_tr (h.shear_zero hg) ..

lemma ss_eq (i j) : ss (v x₀) i j = if i = j then 1 / 2 else 0 :=
  isotropic _ rfl _ (h.gauge hg).ss_tr (h.news_zero hg) ..

lemma sL_zero (i) : sL (v x₀) i = 0 := by
  have he (i j k) : chi (e v x₀ i) j k = 0 :=
    h.e_zero hg (chiP j k) i (fun _ hg' => h.chi_eq hg' j k)
  have H j : DN.rot (sL (v x₀)) j = 0 := by
    simpa [codazzi, he, pt_y, q] using (h.perfect hg).corner.codazzi_eq j
  fin_cases i
  · simpa [DN.rot] using H 1
  · exact H 0

lemma d3 : weyl (v x₀) 3 = 0 := by
  have he (i j k) : ss (e v x₀ i) j k = 0 :=
    h.e_zero hg (ssP j k) i (fun _ hg' => h.ss_eq hg' j k)
  have H j : incoming (v x₀) j = 0 := by
    simpa [coeScr, he, pt_y, mu] using (h.perfect hg).corner.coeScr_eq j
  apply Complex.ext
  · simpa [incoming] using H 1
  · simpa [incoming] using H 0

lemma e_sL (i j) : sL (e v x₀ i) j = 0 :=
  h.e_zero hg (sLP j) i (fun _ hg' => h.sL_zero hg' j)

lemma im_d2 : (weyl (v x₀) 2).im = 0 := by
  simpa [col, h.e_sL hg, h.sL_zero hg, h.chi_eq hg, h.ss_eq hg, Fin.sum_univ_two]
    using (h.perfect hg).corner.col_eq

lemma charge_eq : charge v x₀ = rhoP (v x₀) := by
  have he (i j) := h.e_sL hg i j
  simp only [h.e_eq hg] at he
  have hz : divs v x₀ = 0 := by
    have h0 : sL (dang 0 v x₀) 0 = 0 := he 0 0
    have h1 : sL (dang 1 v x₀) 1 = 0 := he 1 1
    rw [divs, h0, h1, zero_add]
  simp [charge, hz, h.shear_zero hg]

lemma stationary : HasDerivAt (fun t => charge v (pt t g)) 0 u :=
  (h.flux hg).congr_deriv (by simp [h.news_zero hg])

end Silent

/-- Silent cut with prescribed mass aspect (M twice mass). -/
structure Quiet (v : DN.Field) (M u : ℝ) : Prop extends Silent v u where
  rho {g : ℍ[ℝ]} : ‖g‖ = 1 → rhoP (v (pt u g)) = -M

variable {M : ℝ}

namespace Quiet

variable (h : Quiet v M u) (hg : ‖g‖ = 1)
include h hg

lemma dx2 : dx (v x₀).1 2 = ((-M : ℝ) : ℂ) := by
  have h2 : dx (v x₀).1 2 = weyl (v x₀) 2 := h.dup hg 1
  exact Complex.ext (h.rho hg) ((congrArg Complex.im h2).trans (h.im_d2 hg))

lemma d2 : weyl (v x₀) 2 = ((-M : ℝ) : ℂ) :=
  (h.dup hg 1).symm.trans (h.dx2 hg)

lemma dx3 : dx (v x₀).1 3 = 0 :=
  (h.dup hg 2).trans (h.d3 hg)

lemma connE_two (a) : connE 0 (v x₀) a 2 = 0 := by
  rw [Cut.connE_eq, h.d3 hg, mul_zero]

omit h hg in
private lemma connL_zero (s i) : connL 0 s i = 0 := by
  have hq : q 0 s = 0 := funext (fun _ => by simp [q])
  simp [connL, conn, k, hq, show cplx 0 = 0 by rfl]

-- No match required for d₁; X copy stationary, so both constant along u on quiet intervals.

lemma d1 : HasDerivAt (fun t => dx (v (pt t g)).1 1) 0 u := by
  have he (i) : dz (e v x₀ i).2 1 = 0 :=
    h.e_zero hg (dzP 1) i (fun _ hg' => h.d2 hg')
  refine (project_deriv (dxP 1) (h.d hg)).congr_deriv ?_
  change dx (du v x₀).1 1 = 0
  rw [← h.N_eq hg, (h.perfect hg).inc.rowsN.d, pt_y]
  simp [he, h.connN_zero hg, h.connE_two hg]

-- First-order transverse matching

lemma dy_d3 : dz (dy v x₀).2 2 = 0 := by
  have he (i) : dx (e v x₀ i).1 2 = 0 :=
    h.e_zero hg (dxP 2) i (fun _ hg' => h.dx2 hg')
  change dzP 2 (dy v x₀) = 0
  rw [← neg_eq_zero, ← map_neg]
  change dz (L v x₀).2 2 = 0
  rw [(h.perfect hg).out.rowsL.d, pt_y]
  simp [he, connL_zero, h.connE_two hg]

lemma dy_ss (i j) :
    ss (dy v x₀) i j = if i = j then u / 4 - M / 2 else 0 := by
  have hs (i j) : ss (L v x₀) i j = -ss (dy v x₀) i j := rfl
  have ct i j :
      cot x₀.1.2 (v x₀) (e v x₀) (L v x₀) i j =
      -ss (dy v x₀) i j + (if i = j then u / 2 * (1 / 2) else 0) +
        (if j = i then -M else 0) / 2 := by
    simp [cot, hs, h.e_sL hg, h.sL_zero hg, h.ss_eq hg, h.chi_eq hg, coul, h.d2 hg, mu, pt_y]
  have hc := (h.perfect hg).out.cs i j
  rw [ct, ct, ss_symm _ j i] at hc
  simp only [eq_comm (a := j)] at hc
  split_ifs at hc ⊢ <;> linear_combination -hc / 2

end Quiet

lemma const_interval {a b c d : ℝ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℝ → Y} (hf : ∀ u ∈ Icc a b, HasDerivAt f 0 u)
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) : f c = f d := by
  simpa [sub_eq_zero] using
    (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun _ => 0) (C := 0)
      (fun u hu => (hf u hu).hasDerivWithinAt) (by simp) hd hc

lemma quiet_interval {a b c : ℝ} (h : ∀ u ∈ Icc a b, Silent v u)
    (hc : c ∈ Icc a b)
    (hm : ∀ g, ‖g‖ = 1 → charge v (pt c g) = -M) :
    ∀ u ∈ Icc a b, Quiet v M u := by
  intro u hu
  refine ⟨h _ hu, fun {g} hg => ?_⟩
  rw [← (h _ hu).charge_eq hg]
  exact (const_interval (fun t ht => (h t ht).stationary hg) hu hc).trans (hm g hg)

lemma dz1_const {a b c d : ℝ} (h : ∀ u ∈ Icc a b, Quiet v M u)
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hg : ‖g‖ = 1) :
    dz (v (pt c g)).2 0 = dz (v (pt d g)).2 0 :=
  ((h _ hc).dup hg 0).symm.trans
    ((const_interval (fun t ht => (h t ht).d1 hg) hc hd).trans ((h _ hd).dup hg 0))

/-! ## Prescribing shear -/

def scriSeg (a b : ℝ) := tube (Icc a b ×ˢ {0})

/-- Normalized incoming-face data without a development yet. -/
structure Incoming (r : ℕ∞) (v : DN.Field) (a b : ℝ) : Prop where
  reg : COn r v (scriSeg a b)
  inc {x} : x ∈ scriSeg a b → InAt v x
  gauge {x} : x ∈ scriSeg a b → Gauge x.1.1 (v x)

/-- Spin condition on prescribed shear. -/
structure Spin (r : ℕ∞) (z : Shell → ℂ) (x : Shell) : Prop where
  reg : CAt r z x
  spin : HasDerivAt (fun t => z (roll 2 t x)) (-2 * Complex.I * z x) 0

variable {a b c : ℝ} {z w : Shell → ℂ} {x : Shell} {r : ℕ∞}

lemma pt_mem (hu : u ∈ Icc a b) (hg : ‖g‖ = 1) : pt u g ∈ scriSeg a b :=
  ⟨⟨hu, rfl⟩, hg⟩

lemma seg_mono {d : ℝ} (ha : c ≤ a) (hb : b ≤ d) : scriSeg a b ⊆ scriSeg c d :=
  tube_mono (Set.prod_mono (Icc_subset_Icc ha hb) (Subset.refl _))

lemma Incoming.mono {d : ℝ} {s : ℕ∞} (h : Incoming r v c d)
    (hs : s ≤ r) (ha : c ≤ a) (hb : b ≤ d) : Incoming s v a b :=
  ⟨fun _ hx => (h.reg _ (seg_mono ha hb hx)).of_le (by exact_mod_cast hs),
    fun hx => h.inc (seg_mono ha hb hx),
    fun hx => h.gauge (seg_mono ha hb hx)⟩

lemma Spin.zero : Spin r (fun _ => 0) x :=
  ⟨contDiffAt_const, (hasDerivAt_const _ 0).congr_deriv (mul_zero _).symm⟩

lemma Spin.add (hz : Spin r z x) (hw : Spin r w x) :
    Spin r (fun y => z y + w y) x :=
  ⟨hz.reg.add hw.reg, (hz.spin.add hw.spin).congr_deriv (mul_add ..).symm⟩

lemma Spin.smul (hz : Spin r z x) {A : Shell → ℝ} (hr : CAt r A x)
    (hd : HasDerivAt (fun t => A (roll 2 t x)) 0 0) :
    Spin r (fun y => A y • z y) x :=
  ⟨hr.smul hz.reg, (hd.smul hz.spin).congr_deriv (by simp [mul_left_comm])⟩

lemma Spin.weight (hz : Spin r z x) {f : ℝ → ℝ} (hf : ContDiff ℝ r f) :
    Spin r (fun y => f y.1.1 • z y) x :=
  hz.smul (hf.contDiffAt.comp x contDiffAt_fst.fst) (hasDerivAt_const 0 (f x.1.1))

theorem Incoming.extend {k : ℕ} (h : Incoming (k + 20) v b c)
    (hk : 1 ≤ k) (hab : a ≤ b) (hbc : b < c)
    (hz : ∀ x ∈ scriSeg a c, Spin (k + 20) z x)
    (hs : ∀ x ∈ scriSeg b c, shear (v x) = z x) :
    ∃ v', Incoming k v' a c ∧ EqOn v' v (scriSeg b c) ∧
      ∀ x ∈ scriSeg a c, shear (v' x) = z x := by
  have hd (x) (hx : x ∈ scriSeg a c) : dv z x = -2 * Complex.I * z x := by
    have hd := (hz x hx).reg.differentiableAt (by norm_cast)
    rw [← dang_two]
    exact (hasDerivAt_roll_zero 2 hd).unique (hz x hx).spin
  have he (u) (hu : u < c) :
      Icc u c ×ˢ ({0} : Set ℝ) = uIcc c u ×ˢ {0} := by rw [uIcc_of_ge hu.le]
  have hac := hab.trans_lt hbc
  have hb : b ∈ uIcc c a := by rw [uIcc_of_ge hac.le]; exact ⟨hab, hbc.le⟩
  obtain ⟨v', hr, h', heq⟩ := extendScri hac.ne' (he _ hac) hb hbc.ne' (he _ hbc) hk
    (fun x hx => (hz x hx).reg) hd h.reg (fun x hx => ⟨h.inc hx, h.gauge hx, hs x hx⟩)
  exact ⟨_, ⟨hr, fun hx => (h' _ hx).1, fun hx => (h' _ hx).2.1⟩, heq,
    fun x hx => (h' _ hx).2.2⟩

lemma Incoming.droll (h : Incoming r v a b) (hr : 1 ≤ r) (hx : x ∈ scriSeg a b) :
    HasDerivAt (fun t => v (roll 2 t x)) (vA (v x), vB (v x)) 0 := by
  rw [← (h.inc hx).spin, ← dang_two]
  exact hasDerivAt_roll_zero _ ((h.reg x hx).differentiableAt (by
    exact_mod_cast (zero_lt_one.trans_le hr).ne'))

private lemma shear_vert (s : State) :
    shear (vA s, vB s) = -2 * Complex.I * shear s := by
  have h (i j) : chi (vA s, vB s) i j = rot2 (chi s) (pair i j) := rfl
  apply Complex.ext <;>
    simp only [shear, h, rot2, DN.rot, Pair.fst, Pair.snd, pair, ne_eq,
      Fin.isValue, ↓reduceIte, not_true_eq_false, not_false_eq_true, one_ne_zero, zero_ne_one,
      chi_symm s 1 0, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im] <;>
    ring

lemma Incoming.spin (h : Incoming r v a b) (hr : 1 ≤ r) (hx : x ∈ scriSeg a b) :
    Spin r (fun y => shear (v y)) x :=
  ⟨shearP.contDiff.contDiffAt.comp x (h.reg _ hx),
    (project_deriv shearP (h.droll hr hx)).congr_deriv (shear_vert _)⟩

lemma taper (h : Incoming r v a c) (hr : 1 ≤ r) (hab : a < b) :
    ∃ z : Shell → ℂ, (∀ x, x.1.1 ≤ c → x.1.2 = 0 → ‖x.2‖ = 1 → Spin r z x) ∧
      (∀ x, x.1.1 ≤ a → z x = 0) ∧
      (∀ x, b ≤ x.1.1 → shear (v x) = z x) := by
  let z (x : Shell) := SmoothStep.step a b x.1.1 • shear (v x)
  have hz (x : Shell) (hx : x.1.1 ≤ a) : z x = 0 := by
    simp [z, SmoothStep.step_zero hab hx]
  refine ⟨z, ?_, hz, ?_⟩
  · intro x hu hy hg
    rcases lt_or_ge x.1.1 a with ha | ha
    · have he : z =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [continuous_fst.fst.continuousAt.eventually (gt_mem_nhds ha)] with y hy
        exact hz y (le_of_lt hy)
      refine ⟨contDiffAt_const.congr_of_eventuallyEq he, ?_⟩
      rw [hz x ha.le, mul_zero]
      exact (hasDerivAt_const 0 (0 : ℂ)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => hz _ ha.le)
    · exact (h.spin hr (x := x) ⟨⟨⟨ha, hu⟩, hy⟩, hg⟩).weight (SmoothStep.step_contDiff ..)
  · intro x hx
    simp [z, SmoothStep.step_one hab hx]

/-! ## Pulse timing -/

def cutoff (a u : ℝ) := Real.smoothTransition (4 * (u - a) * (a + 1 - u))

def bump (a u : ℝ) := (u - (a + 1 / 2)) * cutoff a u

def density (a u : ℝ) := 2 * deriv (bump a) u ^ 2

def energy (a s t : ℝ) := ∫ u in s..t, density a u

lemma cutoff_reg (a : ℝ) : ContDiff ℝ r (cutoff a) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

lemma bump_reg (a : ℝ) : ContDiff ℝ r (bump a) :=
  (contDiff_id.sub contDiff_const).mul (cutoff_reg _)

lemma bump_zero (h : u ≤ a ∨ a + 1 ≤ u) : bump a u = 0 := by
  have hn : 4 * (u - a) * (a + 1 - u) ≤ 0 := by rcases h with h | h <;> nlinarith
  rw [bump, cutoff, Real.smoothTransition.zero_of_nonpos hn, mul_zero]

lemma bump_mid (a : ℝ) : deriv (bump a) (a + 1 / 2) = 1 := by
  let u := a + 1 / 2
  have d := ((cutoff_reg (r := 1) a).differentiable (by decide) u).hasDerivAt
  have e : cutoff a u = 1 :=
    Real.smoothTransition.one_of_one_le (by dsimp [u]; linarith)
  change deriv (fun t => (t - u) * cutoff a t) u = 1
  simpa [e] using! (((hasDerivAt_id' u).sub_const u).mul d).deriv

lemma density_cont (a : ℝ) : Continuous (density a) :=
  continuous_const.mul
    (((bump_reg (r := 1) a).continuous_deriv (by decide)).pow 2)

lemma energy_pos {s t : ℝ} (hst : s < t) (h : a + 1 / 2 ∈ Icc s t) : 0 < energy a s t :=
  intervalIntegral.integral_pos hst (density_cont a).continuousOn
    (fun u _ => by unfold density; positivity) ⟨_, h, by rw [density, bump_mid]; norm_num⟩

/-- Integrate through a pulse. -/
lemma charge_sub {s t : ℝ} (hst : s < t) (hc : ∀ u ∈ Icc s t, Cut v u)
    (hg : ‖g‖ = 1) (z : ℂ) (hz : ∀ u ∈ Icc s t, shear (v (pt u g)) = bump a u • z) :
    charge v (pt t g) - charge v (pt s g) = energy a s t * ‖z‖ ^ 2 := by
  rw [energy, ← intervalIntegral.integral_mul_const]
  symm
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u => charge v (pt u g)) ?_
    (((density_cont a).mul continuous_const).intervalIntegrable s t)
  rw [uIcc_of_le hst.le]
  intro u hu
  have hd := ((bump_reg (r := 1) a).differentiable (by decide) u).hasDerivAt
  have hn := deriv_congr hst hu ((hc u hu).d_shear hg) (hd.smul_const z) (fun _ => hz _)
  exact ((hc u hu).flux hg).congr_deriv (by
    rw [hn, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, density, mul_assoc])

/-! ## Angular amplitudes -/

-- Complex quaternion coordinates; fourth powers have the required spin.

def z₀ : ℍ[ℝ] →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun g => ⟨g.re, -g.imK⟩
    map_add' := by intros; apply Complex.ext <;> simp [add_comm]
    map_smul' := by intros; apply Complex.ext <;> simp }

def z₁ : ℍ[ℝ] →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun g => ⟨g.imI, g.imJ⟩
    map_add' := by intros; rfl
    map_smul' := by intros; apply Complex.ext <;> simp }

lemma z₀_apply (g : ℍ[ℝ]) : z₀ g = ⟨g.re, -g.imK⟩ := rfl
lemma z₁_apply (g : ℍ[ℝ]) : z₁ g = ⟨g.imI, g.imJ⟩ := rfl

lemma coords_ne (hg : ‖g‖ = 1) : z₀ g ≠ 0 ∨ z₁ g ≠ 0 := by
  by_contra! h
  have he : g = 0 :=
    Quaternion.ext g 0 (congrArg Complex.re h.1) (congrArg Complex.re h.2)
      (congrArg Complex.im h.2) (neg_eq_zero.mp (congrArg Complex.im h.1))
  simp [he] at hg

private lemma spin_pow (F : ℍ[ℝ] →L[ℝ] ℂ)
    (h : ∀ g, F (g * axisQ 2) = -Complex.I * F g) :
    Spin r (fun y => F y.2 ^ 4) x := by
  refine ⟨(F.contDiff.contDiffAt.comp x contDiffAt_snd).pow 4, ?_⟩
  have d := hasDerivAt_roll 2 0 x
  rw [roll_zero] at d
  have d₁ : HasDerivAt (fun t => F (roll 2 t x).2) (F (angular x.2 2)) 0 :=
    project_deriv (F.comp (.snd ℝ Plane _)) d
  apply (d₁.pow 4).congr_deriv
  rw [roll_zero, angular_axis, map_smul, h, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_ofNat]
  ring

private lemma coord_spin :
    Spin r (fun y => z₀ y.2 ^ 4) x ∧ Spin r (fun y => z₁ y.2 ^ 4) x := by
  constructor <;> apply spin_pow <;> intro g <;> apply Complex.ext <;>
    simp [axisQ_two, z₀_apply, z₁_apply]

lemma Spin.norm_d (hz : Spin r z x) :
    HasDerivAt (fun t => ‖z (roll 2 t x)‖ ^ 2) 0 0 := by
  apply hz.spin.norm_sq.congr_deriv
  rw [roll_zero, Complex.inner, mul_assoc, Complex.mul_conj]
  simp

/-- Choose two amplitudes so that pulsing to the past
of a silent cut (`charge` there given by ρ) will give
a constant charge −M a little farther in the past.
The two fixed spin sections have no common zero:
we can just scale both by one square-root function. -/
lemma amplitudes (h : Incoming r v a b) (hr : 1 ≤ r) (hu : u ∈ Icc a b)
    {E₀ E₁ : ℝ} (he₀ : 0 < E₀) (he₁ : 0 < E₁) :
    ∃ M : ℝ, 0 < M ∧ ∃ A B : ℍ[ℝ] → ℂ,
      (∀ x : Shell, ‖x.2‖ = 1 → Spin r (fun y => A y.2) x ∧ Spin r (fun y => B y.2) x) ∧
      ∀ g, ‖g‖ = 1 → E₀ * ‖A g‖ ^ 2 + E₁ * ‖B g‖ ^ 2 = M + rhoP (v (pt u g)) := by
  -- Choose M large enough. No specific final mass is needed here.
  let p g := rhoP (v (pt u g))
  have preg {g} (hg : ‖g‖ = 1) : CAt r p g :=
    rhoP.contDiff.contDiffAt.comp g
      ((h.reg _ (pt_mem hu hg)).comp (f := pt u) g (contDiffAt_const.prodMk contDiffAt_id))
  have pc : ContinuousOn p (Metric.sphere 0 1) :=
    fun _ hg => (preg (by simpa using hg)).continuousAt.continuousWithinAt
  obtain ⟨m, hm⟩ := ((isCompact_sphere 0 1).image_of_continuousOn pc).bddBelow
  let M := |m| + 1
  have ppos {g} (hg : ‖g‖ = 1) : 0 < M + p g := by
    have : m ≤ p g := hm (mem_image_of_mem p (by simpa using hg))
    unfold M
    linarith only [this, neg_abs_le m]
  -- Unscaled sections and flux denominator
  let f (g : ℍ[ℝ]) := z₀ g ^ 4
  let l (g : ℍ[ℝ]) := z₁ g ^ 4
  let d g := E₀ * ‖f g‖ ^ 2 + E₁ * ‖l g‖ ^ 2
  have dpos {g} (hg : ‖g‖ = 1) : 0 < d g := by
    simp only [d, f, l, norm_pow]
    rcases coords_ne hg with hz | hz <;> positivity
  let k g := Real.sqrt ((M + p g) / d g)
  refine ⟨M, by unfold M; positivity, fun g => k g • f g, fun g => k g • l g, ?_, ?_⟩
  · -- Spin: squared norms have vertical derivative zero; so does p by spin of Weyl.
    intro x hx
    have hf : Spin r (fun y => f y.2) x := coord_spin.1
    have hl : Spin r (fun y => l y.2) x := coord_spin.2
    have hdn := (dpos hx).ne'
    have hqn := (div_pos (ppos hx) (dpos hx)).ne'
    have dreg : CAt r (fun y => d y.2) x :=
      (contDiffAt_const.mul (hf.reg.norm_sq ℝ)).add
        (contDiffAt_const.mul (hl.reg.norm_sq ℝ))
    have kreg : CAt r (fun y => k y.2) x :=
      (((contDiffAt_const.add ((preg hx).comp x contDiffAt_snd)).div dreg hdn).sqrt hqn)
    have dd : HasDerivAt (fun t => d (roll 2 t x).2) 0 0 :=
      ((hf.norm_d.const_mul E₀).add (hl.norm_d.const_mul E₁)).congr_deriv (by simp)
    have dp : HasDerivAt (fun t => p (roll 2 t x).2) 0 0 := by
      refine (project_deriv rhoP (h.droll hr (pt_mem hu hx))).congr_deriv ?_
      change vA _ (.d 2 0) = 0
      simp [vA, part]
    have dk : HasDerivAt (fun t => k (roll 2 t x).2) 0 0 :=
      (((dp.const_add M).div dd (by simpa)).sqrt (by simpa using hqn)).congr_deriv (by simp)
    exact ⟨hf.smul kreg dk, hl.smul kreg dk⟩
  · intro g hg
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    calc
      _ = k g ^ 2 * d g := by unfold d; ring
      _ = M + p g := by
        rw [show k g ^ 2 = _ from Real.sq_sqrt (div_pos (ppos hg) (dpos hg)).le,
          div_mul_cancel₀ _ (dpos hg).ne']

/-! ## Prescribing mass -/

-- Layout in u: silent [−8,−7], pulses [−6,−5] and [−5,−4], silent [−4,−3].

private lemma pulses_quiet (hc : ∀ u ∈ Icc (-8) (-3), Cut v u)
    {A B : ℍ[ℝ] → ℂ}
    (hs : ∀ u ∈ Icc (-8) (-3), ∀ g, ‖g‖ = 1 →
      shear (v (pt u g)) = bump (-6) u • A g + bump (-5) u • B g)
    (he : ∀ g, ‖g‖ = 1 →
      energy (-6) (-8) (-5) * ‖A g‖ ^ 2 + energy (-5) (-5) (-3) * ‖B g‖ ^ 2 =
        M + rhoP (v (pt (-3) g))) :
    ∀ u ∈ Icc (-8) (-7), Quiet v M u := by
  have hl : Icc (-8 : ℝ) (-5) ⊆ Icc (-8) (-3) := Icc_subset_Icc_right (by norm_num)
  have hr : Icc (-5 : ℝ) (-3) ⊆ Icc (-8) (-3) := Icc_subset_Icc_left (by norm_num)
  have hs₁ u (hu : u ∈ Icc (-8) (-5)) g (hg : ‖g‖ = 1) :
      shear (v (pt u g)) = bump (-6) u • A g := by
    rw [hs u (hl hu) g hg, bump_zero (.inl hu.2), zero_smul, add_zero]
  have hs₂ u (hu : u ∈ Icc (-5) (-3)) g (hg : ‖g‖ = 1) :
      shear (v (pt u g)) = bump (-5) u • B g := by
    rw [hs u (hr hu) g hg, bump_zero (.inr (by linarith only [hu.1])), zero_smul, zero_add]
  have h₁ : ∀ u ∈ Icc (-8) (-7), Silent v u := by
    have hi : Icc (-8 : ℝ) (-7) ⊆ Icc (-8) (-5) := Icc_subset_Icc_right (by norm_num)
    refine silent_interval (by norm_num) (fun u hu => hc u (hl (hi hu))) ?_
    intro u hu g hg
    rw [hs₁ u (hi hu) g hg, bump_zero (.inl (by linarith only [hu.2])), zero_smul]
  have h₂ : ∀ u ∈ Icc (-4) (-3), Silent v u := by
    have hi : Icc (-4 : ℝ) (-3) ⊆ Icc (-5) (-3) := Icc_subset_Icc_left (by norm_num)
    refine silent_interval (by norm_num) (fun u hu => hc u (hr (hi hu))) ?_
    intro u hu g hg
    rw [hs₂ u (hi hu) g hg, bump_zero (.inr (by linarith only [hu.1])), zero_smul]
  refine quiet_interval h₁ (left_mem_Icc.mpr (by norm_num)) ?_
  intro g hg
  have ha := charge_sub (by norm_num) (fun u hu => hc u (hl hu)) hg (A g)
    (fun u hu => hs₁ u hu g hg)
  have hb := charge_sub (by norm_num) (fun u hu => hc u (hr hu)) hg (B g)
    (fun u hu => hs₂ u hu g hg)
  rw [(h₂ (-3) (by norm_num)).charge_eq hg] at hb
  linear_combination -ha - hb - he g hg

/-- Taper the shear and add two pulses with non-overlapping interiors. This prescribes
incoming data with a quiet interval and constant positive mass.
Here the quietness conclusion applies in any matching development
(post hoc we have all corner constraints). -/
theorem radiate (h : Incoming 45000 v a c)
    (ha : -3 < a) (hab : a < b) (hbc : b < c) :
    ∃ M : ℝ, 0 < M ∧ ∃ w, Incoming 44960 w (-8) c ∧ EqOn w v (scriSeg b c) ∧
      ∀ v', (∀ u ∈ Icc (-8) c, Cut v' u) → EqOn v' w (scriSeg (-8) c) →
        ∀ u ∈ Icc (-8) (-7), Quiet v' M u := by
  obtain ⟨z, hz, hz₀, hz₁⟩ := taper h (by decide) hab
  have hb := ha.trans hab
  have hc := hb.trans hbc
  -- Prescribe to −3 with the taper.
  obtain ⟨w₁, h₁, he₁, hs₁⟩ := (h.mono le_rfl hab.le le_rfl).extend (k := 44980)
    (by decide) hb.le hbc
    (fun x hx => hz x hx.1.1.2 hx.1.2 hx.2) (fun x hx => hz₁ x hx.1.1.1)
  have e₀ : 0 < energy (-6) (-8) (-5) := energy_pos (by norm_num) (by norm_num)
  have e₁ : 0 < energy (-5) (-5) (-3) := energy_pos (by norm_num) (by norm_num)
  have hm := left_mem_Icc.mpr hc.le
  obtain ⟨M, hM, A, B, hAB, he⟩ := amplitudes h₁ (by decide) hm e₀ e₁
  -- Prescribe to −8 with the pulses.
  let w x := z x + (bump (-6) x.1.1 • A x.2 + bump (-5) x.1.1 • B x.2)
  have hw (x) (hx : x ∈ scriSeg (-8) c) : Spin 44980 w x := by
    have z' := hz x hx.1.1.2 hx.1.2 hx.2
    have zr : Spin 44980 z x := ⟨z'.reg.of_le (by decide), z'.spin⟩
    exact zr.add (((hAB x hx.2).1.weight (bump_reg _)).add
      ((hAB x hx.2).2.weight (bump_reg _)))
  have hws (x) (hx : x ∈ scriSeg (-3) c) : shear (w₁ x) = w x := by
    unfold w
    rw [hs₁ x hx, bump_zero (.inr (by linarith only [hx.1.1.1])),
      bump_zero (.inr (by linarith only [hx.1.1.1])), zero_smul, zero_smul, add_zero, add_zero]
  obtain ⟨w₂, h₂, he₂, hs₂⟩ := h₁.extend (k := 44960) (by decide) (by norm_num) hc hw hws
  refine ⟨M, hM, w₂, h₂, (he₂.mono (seg_mono hb.le le_rfl)).trans he₁, ?_⟩
  intro v' h' he'
  have hi : Icc (-8) (-3) ⊆ Icc (-8) c := Icc_subset_Icc_right hc.le
  refine pulses_quiet (A := A) (B := B) (fun u hu => h' _ (hi hu)) ?_ ?_
  · intro u hu g hg
    have hx := pt_mem (hi hu) hg
    rw [he' hx, hs₂ _ hx]
    unfold w
    rw [hz₀ _ (hu.2.trans ha.le), zero_add]
    rfl
  · intro g hg
    have hx := pt_mem hm hg
    rw [he' (seg_mono (by norm_num) le_rfl hx), he₂ hx]
    exact he g hg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Radiation
