module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Lift
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiffSpecial
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.SpinorCalculus
import OAI.MathematicalPhysics.NewtonianGravity.Y.Flow
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Flow
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Hamilton
import OAI.MathematicalPhysics.NewtonianGravity.Three.Arr
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.ArrReg

/-!
# Section forms

`fullForm_apply`: Explicit formula, valid also at λ=0 with base form there
interpreted by 0⁻¹ = 0.
`toStd_pull`: On sections gauged by a symmetric primitive,
conversion to standard action gives the standard section form.
`LiftOK.preserves_apply`: The full lift preserves these forms at λ ≠ 0,
and also on slices of fixed sticking data at zero.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open scoped FastNormed FastCore

open Two Two.Final Symp Filter
open scoped Topology
noncomputable section

variable {D : Dim} {I : D.Idx} {t : Prim D.d} {a : D.Args}

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem leaf {z : E × F} {f : E × F → G} (h : AnalyticAt ℝ f z) :
    AnalyticAt ℝ (fun w => f (z.1, w)) z.2 :=
  h.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

private theorem leaf_deriv {z : E × F} {f : E × F → G} (h : AnalyticAt ℝ f z) (v : F) :
    fderiv ℝ (fun w => f (z.1, w)) z.2 v = fderiv ℝ f z (0, v) := by
  fd [h]

private theorem dBack {f g : E × F → F} {z z'} (hf : AnalyticAt ℝ f z)
    (hg : AnalyticAt ℝ g z') (e : (z.1, f z) = z')
    (h : ∀ᶠ x in 𝓝 z, g (x.1, f x) = x.2) (v : F) :
    fderiv ℝ g z' (0, fderiv ℝ f z (0, v)) = v := by
  subst z'
  have := AutoDiff.diffEq ℝ h (0, v)
  fd [hg, hf] at this
  exact this

end

public section Form

variable (h : a.1.Good I a.2.1) (ht : t.Good (a.loc I).1)
include h ht

theorem fullScale_pos : 0 < fullScale I t a := by
  exact mul_pos h.sc_pos ht.1

theorem analytic_fullScale : AnalyticAt ℝ (fullScale I t) a := by
  obtain ⟨hs, -⟩ := h.ncAt_sc
  unfold fullScale
  cd [hs, ht.2, analytic_loc h]

theorem d_fullScale (v : D.Box) :
    fderiv ℝ (fullScale I t) a (0, v) =
      fderiv ℝ (fullScale I t) a (0, v.1, 0) := by
  have he : ∀ᶠ b : D.Args in 𝓝 a,
      fullScale I t b = fullScale I t (b.1, b.2.1, a.2.2) := .of_forall fun _ => rfl
  have := AutoDiff.diffEq ℝ he (0, v)
  fd [analytic_fullScale h ht] at this
  exact this

omit h ht

/-- Bilinear part of the primitive in the chosen gauge. -/
private def raw (t : Prim D.d) : Bil D.Box :=
  pull (Prim.bil t.wt) ((pairsPC _).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.snd ..))

private theorem fullBeta_eq :
    fullBeta I t = fun a => fullScale I t a • raw t a.2 := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  exact (mul_assoc (x.1.sc I x.2.1.1) (t.scale (x.loc I).1) (raw t x.2 v)).symm

include h ht

theorem analytic_fullBeta : AnalyticAt ℝ (fullBeta I t) a := by
  rw [fullBeta_eq]
  cd [analytic_fullScale h ht]

omit h ht in
private theorem alt_raw (v w : D.Box) :
    raw t v w - raw t w v = -pairsForm D.d v.2 w.2 := by
  change Prim.bil t.wt (pairsPC _ v.2) (pairsPC _ w.2)
    - Prim.bil t.wt (pairsPC _ w.2) (pairsPC _ v.2) = _
  rw [Prim.bil_apply, Prim.bil_apply, ← Finset.sum_sub_distrib, pairsForm_apply,
    Pairs.bracket_apply, Pairs.pq_apply, Pairs.pq_apply, neg_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fst_pairsPC, snd_pairsPC, fst_pairsPC, snd_pairsPC]
  ring

theorem fullForm_apply (v w : D.Box) :
    fullForm I t a v w = D.baseForm a.1.lam v.1 w.1 +
      fullScale I t a * pairsForm D.d v.2 w.2 -
      (fderiv ℝ (fullScale I t) a (0, v) * Prim.bil t.wt (a.loc I).2 (pairsPC _ w.2) -
       fderiv ℝ (fullScale I t) a (0, w) * Prim.bil t.wt (a.loc I).2 (pairsPC _ v.2)) := by
  change D.baseForm a.1.lam v.1 w.1 -
      d1 (fun x => fullBeta I t (a.1, x)) a.2 v w =
    _ + _ - (_ * raw t a.2 w - _ * raw t a.2 v)
  rw [fullBeta_eq, d1_apply]
  fd [analytic_fullScale h ht]
  vector [alt_raw (t := t) v w]

/-! ## Standard actions -/

theorem analytic_toStd : AnalyticAt ℝ (toStd I t) a := by
  unfold toStd
  cd [analytic_fullScale h ht]
  exact (fullScale_pos h ht).ne'

theorem analytic_fromStd : AnalyticAt ℝ (fromStd I t) a := by
  unfold fromStd
  cd [analytic_fullScale h ht]
  · exact (fullScale_pos h ht).ne'
  · exact (Real.sqrt_pos.mpr (fullScale_pos h ht)).ne'

theorem toStd_fromStd : toStd I t (a.1, fromStd I t a) = a.2 := by
  exact Prod.ext rfl (smul_inv_smul₀ (Real.sqrt_pos.mpr (fullScale_pos h ht)).ne' a.2.2)

theorem fromStd_toStd : fromStd I t (a.1, toStd I t a) = a.2 := by
  exact Prod.ext rfl (inv_smul_smul₀ (Real.sqrt_pos.mpr (fullScale_pos h ht)).ne' a.2.2)

omit ht in
private theorem sqrt_sym (g : D.Symmetry) :
    √(fullScale I t (g.vargs a)) = g.factor * √(fullScale I t a) := by
  have he := g.sc_inputs a.1 I _ h.pos h.dom
  rw [fullScale, loc_symmetry h]
  change √((g.inputs a.1).sc I (g.stick a.2.1.1) * _) = _
  rw [he, mul_assoc, Real.sqrt_mul g.action_pos.le, Dim.Symmetry.action, Real.sqrt_sq g.pos.le]
  rfl

-- We keep a uniform interface on the natural domain.
set_option linter.unusedSectionVars false in
theorem toStd_symmetry (g : D.Symmetry) :
    toStd I t (g.vargs a) = g.box (toStd I t a) := by
  refine Prod.ext rfl ?_
  rw [toStd, sqrt_sym h, mul_smul]
  rfl

set_option linter.unusedSectionVars false in
theorem fromStd_symmetry (g : D.Symmetry) :
    fromStd I t (g.args a) = g.vbox (fromStd I t a) := by
  refine Prod.ext rfl ?_
  change (√(fullScale I t (g.vargs a)))⁻¹ • (g.factor • a.2.2) = _
  rw [sqrt_sym h, mul_inv_rev, mul_smul, inv_smul_smul₀ g.pos.ne']
  rfl

private theorem dStd (v : D.Box) :
    fderiv ℝ (toStd I t) a (0, v) = (v.1,
      (fderiv ℝ (fullScale I t) a (0, v) / (2 * √(fullScale I t a))) • a.2.2 +
        √(fullScale I t a) • v.2) := by
  unfold toStd
  fd [analytic_fullScale h ht]
  exact (fullScale_pos h ht).ne'

omit h ht in
private theorem bilScale {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {ω : Bil Z}
    (hk : IsSkew ω) {S : ℝ} (hs : 0 < S) (z v w : Z) (p q : ℝ) :
    ω ((p / (2 * √S)) • z + √S • v) ((q / (2 * √S)) • z + √S • w) =
      S * ω v w - (p * (ω w z / 2) - q * (ω v z / 2)) := by
  vector [hk, hs, Real.sq_sqrt hs.le, Real.sqrt_pos.mpr hs]

theorem toStd_pull (hsym : t.wt = fun _ => 1 / 2) (v w : D.Box) :
    D.boxForm a.1.lam (fderiv ℝ (toStd I t) a (0, v)) (fderiv ℝ (toStd I t) a (0, w)) =
      fullForm I t a v w := by
  have half (z : D.Z) : Prim.bil t.wt (a.loc I).2 (pairsPC _ z) =
      pairsForm D.d z a.2.2 / 2 := by
    rw [hsym]
    exact bil_half_pairsPC a.2.2 z
  rw [fullForm_apply h ht, half, half, Dim.boxForm, dStd h ht, dStd h ht,
    prodForm_apply, bilScale (pairsForm_isSymp D.d).skew (fullScale_pos h ht), add_sub_assoc]

theorem fromStd_pull (hsym : t.wt = fun _ => 1 / 2) (v w : D.Box) :
    fullForm I t (a.1, fromStd I t a)
      (fderiv ℝ (fromStd I t) a (0, v)) (fderiv ℝ (fromStd I t) a (0, w)) =
      D.boxForm a.1.lam v w := by
  let b : D.Args := (a.1, fromStd I t a)
  have hb : b.1.Good I b.2.1 := h
  have ht' : t.Good (b.loc I).1 := ht
  have cont : ContinuousAt (fun x : D.Args => (x.1, x.2.1)) a := by fun_prop
  have he := cont.eventually h.eventually
  have he' := (AnalyticAt.ngFst (analytic_loc h)).continuousAt.eventually ht.eventually
  have comp := dBack (analytic_fromStd h ht) (analytic_toStd hb ht') rfl
    ((he.and he').mono fun _ h => toStd_fromStd h.1 h.2)
  rw [← toStd_pull hb ht' hsym, comp, comp]

end Form

/-! ## Preservation by a full lift

Work at fixed inputs θ, so all differentials are in the box. Write:
* S : action unit;
* T, Y : triple clock and yaw;
* τ : encounter clock shift (time unit × T);
* F : full lift;
* K : triple scalar increment;
* B : exterior Hamiltonian minus energy;
* J : spin action.

By isolated lift identities and variation of action unit, we have

  F* β_out = β_in + d(S K) + τ dB + Y dJ.

Exterior differentiation thus adds dτ ∧ dB and dY ∧ dJ to dβ.
The pullback of the base form adds **the same** terms, by the rule
for variable-time flows, so fullForm is preserved. At λ=0 keep
only tangents fixing sticking data; dB vanishes.
-/

namespace Preservation

section Identities

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {F : E → E}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private def crossD (f g : E → ℝ) (x : E) : Bil E :=
  wedge1 (fderiv ℝ f x) (fderiv ℝ g x)

private theorem d_add [CompleteSpace E]
    {α β : E → E →L[ℝ] ℝ} {τ B Y J L : E → ℝ}
    (hα : AnalyticAt ℝ α x) (hβ : AnalyticAt ℝ β (F x)) (hF : AnalyticAt ℝ F x)
    (ht : AnalyticAt ℝ τ x) (hb : AnalyticAt ℝ B x)
    (hy : AnalyticAt ℝ Y x) (hj : AnalyticAt ℝ J x) (hl : AnalyticAt ℝ L x)
    (he : ∀ᶠ z in 𝓝 x, ∀ v,
      β (F z) (fderiv ℝ F z v) = α z v + fderiv ℝ L z v +
        τ z * fderiv ℝ B z v + Y z * fderiv ℝ J z v)
    (v w : E) :
    d1 β (F x) (fderiv ℝ F x v) (fderiv ℝ F x w) =
      d1 α x v w + crossD τ B x v w + crossD Y J x v w := by
  -- Antisymmetrize the differentiated identity.
  have e (v w : E) := AutoDiff.diffEq ℝ (he.mono fun _ h => h w) v
  have h := congrArg₂ (· - ·) (e v w) (e w v)
  fd [hβ, hF, hα, hl, ht, hb, hy, hj] at h
  simp only [d1_apply, crossD, wedge1_apply]
  vector [h, congrArg (β (F x)) (hF.contDiffAt.isSymmSndFDerivAt le_top v w),
    hl.contDiffAt.isSymmSndFDerivAt le_top v w,
    hb.contDiffAt.isSymmSndFDerivAt le_top v w,
    hj.contDiffAt.isSymmSndFDerivAt le_top v w]

/-- Sticking contribution, including zero coupling (on vertical slices). -/
private theorem flow_shift [CompleteSpace V]
    (P : E →L[ℝ] V) (r : ℝ) (X : VF V) {ω : Bil V} (hw : IsSkew ω) {H : V → ℝ}
    (hh : ∀ y ∈ X.dom, HasFDerivAt H (ω (X.vec y)) y) (hF : AnalyticAt ℝ F x)
    {τ : E → ℝ} (ht : AnalyticAt ℝ τ x) (hm : r * τ x ∈ X.times (P x))
    (e : P ∘ F = fun z => X.flow (r * τ z) (P z))
    (v w : E) (h0 : r = 0 → P v = 0 ∧ P w = 0) :
    r⁻¹ * ω (P (fderiv ℝ F x v)) (P (fderiv ℝ F x w)) =
      r⁻¹ * ω (P v) (P w) + crossD τ (H ∘ P) x v w := by
  by_cases hr : r = 0
  · have hd := hh _ (X.mem_dom hm)
    rw [hr, inv_zero, zero_mul, zero_mul, zero_add, crossD, wedge1_apply]
    fd [hd, ht]
    simp [(h0 hr).1, (h0 hr).2]
  have shift := pull2_time_flow_hamilton X (Ω := fun _ => ω)
    (fun _ _ => isClosedAt_const hw _) hh (ht.differentiableAt.const_mul r) P.differentiableAt hm
  rw [← e] at shift
  have p := DFunLike.congr_fun (DFunLike.congr_fun shift v) w
  rw [pull2_apply, add_apply, add_apply, pull2_apply, wedge1_apply] at p
  rw [crossD, wedge1_apply]
  have hd := hh _ (X.mem_dom hm)
  fd [hF, ht, hd] at p
  fd [hF, ht, hd]
  vector [p, show r ≠ 0 from hr]

private def yawVF (d : ℕ) : VF (Spinor d) where
  dom := Set.univ
  vec := ham (fun _ => canon _) Spinor.I
  isOpen := isOpen_univ
  contDiff := by
    rw [funext Spinor.ham_I]
    exact (Spinor.halfTurnGen.contDiff.const_smul ((2 : ℝ)⁻¹)).contDiffOn

private theorem yaw_flow {d : ℕ} (z : Spinor d) (t : ℝ) :
    t ∈ (yawVF d).times z ∧ (yawVF d).flow t z = Spinor.yaw t z := by
  have h : (yawVF d).SolvesOn (fun t => Spinor.yaw t z) (Set.uIcc 0 t) :=
    ⟨fun _ _ => trivial, fun _ _ => (Spinor.hasDerivAt_yaw _ _).hasDerivWithinAt⟩
  exact h.flow_end (by simp)

private theorem yaw_shift {d : ℕ} (P : E →L[ℝ] Spinor d) {Y : E → ℝ}
    (hF : AnalyticAt ℝ F x) (hY : AnalyticAt ℝ Y x)
    (e : ∀ z, P (F z) = Spinor.yaw (Y z) (P z)) (v w : E) :
    canon _ (P (fderiv ℝ F x v)) (P (fderiv ℝ F x w)) =
      canon _ (P v) (P w) + crossD Y (Spinor.I ∘ P) x v w := by
  have hh (y : Spinor d) : HasFDerivAt Spinor.I (canon _ ((yawVF d).vec y)) y :=
    hasFDerivAt_ham (Ω := fun _ => canon _) (isSymp_canon _)
      (Spinor.analyticAt_I y).differentiableAt
  have h := flow_shift P 1 (yawVF d) (isSymp_canon _).skew (fun y _ => hh y)
    hF hY (yaw_flow _ _).1 (by funext z; rw [Function.comp_apply, one_mul, e, (yaw_flow _ _).2])
    v w (fun h => (one_ne_zero h).elim)
  rwa [inv_one, one_mul, one_mul] at h

end Identities

/-- Data held fixed throughout the leaf calculation. -/
private structure Data (D : Dim) where
  θ : D.Inputs
  i : D.Idx
  A : Arr D.d
  s : Prim D.d
  t : Prim D.d

namespace Data

private def stick : D.Box →L[ℝ] D.Stick :=
  (ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.fst ..)
private def spin : D.Box →L[ℝ] Spinor D.d :=
  (ContinuousLinearMap.snd ..).comp (ContinuousLinearMap.fst ..)
private def pairs : D.Box →L[ℝ] PC D.d :=
  (pairsPC _).toContinuousLinearEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.snd ..)
private def J : D.Box → ℝ := Spinor.I ∘ spin

variable (d : Data D)

private def F (x : D.Box) := fullLift d.i d.A d.t (d.θ, x)
private def β (r : Prim D.d) (x : D.Box) := fullBeta d.i r (d.θ, x)
private def B := d.θ.B d.i ∘ stick
private def S := d.θ.sc d.i ∘ stick
private def u := d.θ.time d.i ∘ stick
private def j (x : D.Box) := d.θ.j d.i x.1
private def loc (x : D.Box) := Dim.Args.loc (d.θ, x) d.i
private def K := d.A.K ∘ d.loc
private def Y := d.A.yaw d.t ∘ d.loc
private def τ := d.u * (d.A.clock d.t ∘ d.loc)

variable {x : D.Box} (h : LiftOK d.i d.A d.s d.t (d.θ, x))
include h

private theorem analytic_F : AnalyticAt ℝ d.F x :=
  (leaf h.analytic :)

private theorem analytic_loc : AnalyticAt ℝ d.loc x :=
  (leaf (Three.analytic_loc h.good) :)

private theorem analytic_j : AnalyticAt ℝ d.j x :=
  (AnalyticAt.ngFst (AnalyticAt.ngFst (d.analytic_loc h)) :)

private theorem analytic_sc : AnalyticAt ℝ (d.θ.sc d.i) (stick x) := by
  obtain ⟨ha, -⟩ := h.good.ncAt_sc
  exact leaf ha

private theorem analytic_B_raw : AnalyticAt ℝ (d.θ.B d.i) (stick x) := by
  obtain ⟨ha, -⟩ := Dim.Inputs.ncAt_B d.i h.good.pos h.good.dom
  exact leaf ha

private theorem analytic_S : AnalyticAt ℝ d.S x :=
  ((d.analytic_sc h).comp (stick.analyticAt x) :)

private theorem analytic_B : AnalyticAt ℝ d.B x :=
  ((d.analytic_B_raw h).comp (stick.analyticAt x) :)

private theorem analytic_K : AnalyticAt ℝ d.K x :=
  (h.reg.analytic_K.comp_of_eq (d.analytic_loc h) rfl :)

private theorem analytic_Y : AnalyticAt ℝ d.Y x :=
  (h.reg.analytic_yaw.comp_of_eq (d.analytic_loc h) rfl :)

private theorem analytic_τ : AnalyticAt ℝ d.τ x := by
  obtain ⟨ha, -⟩ := h.good.ncAt_time
  have u : AnalyticAt ℝ d.u x :=
    ((leaf ha).comp_of_eq (stick.analyticAt x) rfl :)
  exact (u.mul (h.reg.analytic_clock.comp_of_eq (d.analytic_loc h) rfl) :)

private theorem ds (v : D.Box) :
    fderiv ℝ d.S x v = -(d.u x * fderiv ℝ d.B x v) := by
  unfold S B
  fd [d.analytic_sc h, d.analytic_B_raw h]
  exact (DFunLike.congr_fun h.good.fderiv_sc (stick v) :)

private theorem dJ (v : D.Box) :
    fderiv ℝ J x v = d.S x * fderiv ℝ d.j x v + d.j x * fderiv ℝ d.S x v := by
  have eq : J =ᶠ[𝓝 x] d.S * d.j := by
    have hc : ContinuousAt (fun z : D.Box => (d.θ, z.1)) x := by fun_prop
    exact (hc.eventually h.good.eventually).mono fun _ g => g.j_mul_sc.symm.trans (mul_comm ..)
  rw [eq.fderiv_eq]
  change fderiv ℝ (fun y => d.S y * d.j y) x v = _
  fd [d.analytic_S h, d.analytic_j h]
  vector

private theorem dK (v : D.Box) :
    fderiv ℝ d.K x v =
      d.t.beta (d.loc (d.F x)) (pairs (fderiv ℝ d.F x v)) -
      d.s.beta (d.loc x) (pairs v) - d.Y x * fderiv ℝ d.j x v := by
  have ep : ∀ᶠ z in 𝓝 x, pairs (d.F z) = d.A.f (d.loc z) :=
    .of_forall fun z => (pairsPC _).apply_symm_apply (d.A.f (d.loc z))
  have dl : d.loc = fun z => ((d.j z, d.θ.w.1), pairs z) := rfl
  have dp := AutoDiff.diffEq ℝ ep v
  rw [dl] at dp
  fd [d.analytic_F h, h.reg.analytic_f, d.analytic_j h] at dp
  · have el : d.loc (d.F x) = d.A.eval (d.loc x) := h.loc_fullLift
    rw [el, dp, K, dl]
    fd lhs [h.reg.analytic_K, d.analytic_j h]
    · exact h.reg.differential _ _
    · rfl
  · rfl

omit h in
private theorem beta_eq (r : Prim D.d) (x v : D.Box) :
    d.β r x v = d.S x * r.beta (d.loc x) (pairs v) := rfl

/-- Primitive identity before exterior differentiation. -/
private theorem beta (v : D.Box) :
    d.β d.t (d.F x) (fderiv ℝ d.F x v) =
      d.β d.s x v + fderiv ℝ (fun y => d.S y * d.K y) x v +
      d.τ x * fderiv ℝ d.B x v + d.Y x * fderiv ℝ J x v := by
  have es : d.S (d.F x) = d.S x := h.adv.sc_advance (d.Y x)
  have eq : d.τ x = d.u x * (d.K x + d.j x * d.Y x) := rfl
  rw [d.dJ h, beta_eq, beta_eq, es, eq]
  fd [d.analytic_F h, d.analytic_S h, d.analytic_K h, d.analytic_B h, d.analytic_j h]
  vector [d.dK h v, d.ds h v]

private theorem dbeta (v w : D.Box) :
    d1 (d.β d.t) (d.F x) (fderiv ℝ d.F x v) (fderiv ℝ d.F x w) =
      d1 (d.β d.s) x v w + crossD d.τ d.B x v w + crossD d.Y J x v w := by
  have ha : AnalyticAt ℝ (d.β d.s) x := (leaf (analytic_fullBeta h.good h.reg.source) :)
  have hb : AnalyticAt ℝ (d.β d.t) (d.F x) :=
    (leaf (analytic_fullBeta h.good_fullLift (by rw [h.loc_fullLift]; exact h.reg.target)) :)
  have hj : AnalyticAt ℝ J x := ((Spinor.analyticAt_I _).comp (spin.analyticAt x) :)
  have hc : ContinuousAt (fun z : D.Box => (d.θ, z)) x := by fun_prop
  exact (d_add ha hb (d.analytic_F h) (d.analytic_τ h) (d.analytic_B h) (d.analytic_Y h)
    hj ((d.analytic_S h).mul (d.analytic_K h))
    ((hc.eventually h.eventually).mono fun _ g => d.beta g) v w :)

omit h in
private theorem stick_eq :
    stick ∘ d.F =
      fun z => (d.θ.exterior d.i).flow (d.θ.lam * d.τ z) (stick z) := by
  funext z
  rw [τ, Pi.mul_apply, ← mul_assoc]
  rfl

private theorem stick_base (v w : D.Box)
    (h0 : d.θ.lam = 0 → stick v = 0 ∧ stick w = 0) :
    d.θ.lam⁻¹ * Y.omega _ _ (stick (fderiv ℝ d.F x v)) (stick (fderiv ℝ d.F x w)) =
      d.θ.lam⁻¹ * Y.omega _ _ (stick v) (stick w) + crossD d.τ d.B x v w := by
  have hm : d.θ.lam * d.τ x ∈ (d.θ.exterior d.i).times (stick x) := by
    rw [τ, Pi.mul_apply, ← mul_assoc]
    exact h.adv.times
  have hh : ∀ y ∈ (d.θ.exterior d.i).dom,
      HasFDerivAt (d.θ.B d.i) (Y.omega _ _ ((d.θ.exterior d.i).vec y)) y :=
    fun y hy => ((Y.hasFDerivAt_H (d.θ.w.site d.i) d.θ.lam hy).sub_const d.θ.e :)
  exact (flow_shift stick d.θ.lam (d.θ.exterior d.i) Y.isSymp_omega.skew hh
    (d.analytic_F h) (d.analytic_τ h) hm d.stick_eq v w h0 :)

omit h in
private theorem cancel_shifts {a b c p q a' b' c' : ℝ}
    (ha : a' = a + p) (hb : b' = b + q) (hc : c' = c + p + q) :
    a' + b' - c' = a + b - c := by vector [ha, hb, hc]

private theorem preserves (v w : D.Box) (h0 : d.θ.lam = 0 → stick v = 0 ∧ stick w = 0) :
    fullForm d.i d.t (d.θ, d.F x) (fderiv ℝ d.F x v) (fderiv ℝ d.F x w) =
      fullForm d.i d.s (d.θ, x) v w := by
  exact (cancel_shifts (d.stick_base h v w h0)
    (yaw_shift spin (d.analytic_F h) (d.analytic_Y h) (fun _ => rfl) v w)
    (d.dbeta h v w) :)

private theorem stick_zero (hl : d.θ.lam = 0) (v : D.Box) :
    stick (fderiv ℝ d.F x v) = stick v := by
  have he : ∀ᶠ z in 𝓝 x, stick (d.F z) = stick z :=
    .of_forall fun z => (congrFun d.stick_eq z).trans (by simp [hl])
  have := AutoDiff.diffEq ℝ he v
  fd [d.analytic_F h] at this
  exact this

end Data
end Preservation

public section

variable {s : Prim D.d} {A : Arr D.d}

theorem LiftOK.preserves_apply (h : LiftOK I A s t a)
    (v w : D.Box) (hl : a.1.lam = 0 → v.1.1 = 0 ∧ w.1.1 = 0) :
    fullForm I t (a.1, fullLift I A t a)
      (fderiv ℝ (fullLift I A t) a (0, v)) (fderiv ℝ (fullLift I A t) a (0, w)) =
      fullForm I s a v w := by
  rw [← leaf_deriv h.analytic, ← leaf_deriv h.analytic]
  let d : Preservation.Data D := ⟨a.1, I, A, s, t⟩
  exact (d.preserves (x := a.2) h v w hl :)

theorem LiftOK.fderiv_stick (h : LiftOK I A s t a) (hl : a.1.lam = 0) (v : D.Box) :
    (fderiv ℝ (fullLift I A t) a (0, v)).1.1 = v.1.1 := by
  rw [← leaf_deriv h.analytic]
  let d : Preservation.Data D := ⟨a.1, I, A, s, t⟩
  exact (d.stick_zero (x := a.2) h hl v :)

end
end
end OAI.MathematicalPhysics.NewtonianGravity.Three
