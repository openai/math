module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.QAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp.FourthEngineJetDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric -- internal
import Mathlib.Analysis.Calculus.Deriv.Add -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

-- internal

/-!
# Einstein reduction in wave coefficient conventions

Slots (symmetrizing the Hessian input as it appears contracted with
symmetric coefficients). RHS and derivative formulas. Field operators
and local regularity.

See in particular:
* `Inp.F_eq_rhs`, `Frozen.F_eq_acc`: compatible definitions of
  acceleration RHS for the quasilinear equation.
* `Inp.linF_eq_rhs`, `Inp.qsym_coeff`: our explicit coefficients
  of the reduced linearization agree with the generic ones, obtained
  by differentiating the RHS with respect to the jet slots. See also
  `Frozen.linF_eq_acc`, `Frozen.linear_eq` (on fields), and Hessian identities.
* `Inp.xF_eq_rhs`, `Frozen.xF_eq_acc` and similarly for cF: coefficients
  of the auxiliary equations.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped PolyRel.Tactic Tensor

open Wave

variable {ι : Type}

/-- Velocities together with the value, in coefficient order. -/
def lo (v : ι → ℝ) (p : Four (ι → ℝ)) : Option (Fin 4) → ι → ℝ
  | none => v
  | some i => p i

def slotOf (v : ι → ℝ) (p : Four (ι → ℝ)) (q : Four (Four (ι → ℝ))) :
    Slot ι → ℝ :=
  Slot.make (lo v p) (fun i k => (1/2 : ℝ) • (q i.succ k + q k i.succ))

lemma slotOf_field [Fintype ι] {u : X 4 → ι → ℝ} {x : X 4} (hu : CAt 2 u x) :
    slotOf (u x) (grad4 u x) (hes4 u x) = slots u (pd 0 u) x := /-impl-/ by
  unfold slotOf slots
  congr 1
  · funext k
    cases k with
    | none => rfl
    | some i => cases i using Fin.cases <;> rfl
  · funext i j
    rw [hes4_comm hu j, smul_add, ← add_smul, add_halves, one_smul]
    cases j using Fin.cases <;> rfl

lemma wp_good {g : Ten ℝ} (ht : Temporal (unpack g)) :
    (wp g).Good := /-impl-/
  ht.wpOf_good

lemma wp_cAt {g : Ten ℝ} (ht : Temporal (unpack g)) :
    CAt ⊤ wp g := /-impl-/
  ht.cAt_wpOf.comp g (f := unpack) (CAt.unpack contDiffAt_id)

lemma wave_eq_rhs {g : Ten ℝ} (ht : Temporal (unpack g))
    (v : ι → ℝ) (p : Four (ι → ℝ)) (q : Four (Four (ι → ℝ))) :
    normalizer g • Raw.wave (invTen g) q =
      q 0 0 - (wp g).rhs (slotOf v p q) := /-impl-/ by
  unfold Raw.wave WP.rhs
  simp only [slotOf, Slot.hess_make, wp, wpOf, WP.c, WP.d, Mat.shift, ← invTen_unpack]
  funext a
  simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_succ (n := 3)]
  ein_tensor [div_eq_mul_inv, normalizer] with [mul_normalizer ht]

lemma mkCoeff_cAt [Fintype ι] [DecidableEq ι] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ∞} {x : E} {g : E → Ten ℝ}
    {first : E → Four (ι → ℝ) → ι → ℝ} {pot : E → (ι → ℝ) → ι → ℝ}
    (ht : Temporal (unpack (g x))) (hg : CAt k g x)
    (hf : ∀ v, CAt k (fun y => first y v) x)
    (hp : ∀ v, CAt k (fun y => pot y v) x) :
    CAt k (fun y => mkCoeff (g y) (first y) (pot y)) x := /-impl-/ by
  have := ((wp_cAt ht).lower le_top).comp x hg
  refine this.prodMk (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun a =>
    contDiffAt_pi.mpr fun b => ?_)
  cases i
  · exact contDiffAt_pi.mp (hp _) _
  · exact contDiffAt_pi.mp (hf _) _

lemma rhs_linear [Fintype ι] (v : Slot ι → ℝ) :
    IsLinearMap ℝ (fun a : Coeff ι => a.rhs v) := /-impl-/ by
  delta Coeff.rhs WP.rhs WP.c WP.d Coeff.p Coeff.lower Coeff.low
  polylinear

lemma qsym_reg {g : Ten ℝ} (ht : Temporal (unpack g)) (d : Data ℝ) :
    qsym.Reg ⊤ d g := /-impl-/ by
  refine ⟨(wp_cAt ht).comp (d, g) (f := Prod.snd) contDiffAt_snd, ?_⟩
  intro j e
  subst g
  have hd := ht.lorentz.det
  have hr := left_ne_zero_of_mul_eq_one (mul_normalizer ht)
  let G : Data ℝ × (Option (Fin 4) → Ten ℝ) → Ten ℝ := fun z => z.2 none
  have sm : CAt ⊤ G (d, j) := contDiffAt_pi.mp contDiffAt_snd _
  simp only [qsym, rhsLow]
  polysmooth
  · exact (normalizer_cAt hd hr).comp _ (f := G) sm
  · exact (invTen_cAt hd).comp _ (f := G) sm

lemma lower_mkCoeff [Fintype ι] [DecidableEq ι]
    {first : Four (ι → ℝ) → ι → ℝ} {pot : (ι → ℝ) → ι → ℝ}
    (h1 : IsLinearMap ℝ first) (h2 : IsLinearMap ℝ pot)
    (g : Ten ℝ) (v : ι → ℝ) (p : Four (ι → ℝ)) :
    (mkCoeff g first pot).lower (lo v p) = first p + pot v := /-impl-/ by
  let f := h1.mk' first
  let b := h2.mk' pot
  change (mkCoeff g f b).lower (lo v p) = f p + b v
  have hv : b v = b (∑ j, v j • Pi.single j 1) := by
    congr 1
    funext i
    simp [Pi.single_apply]
  have hp : f p = f (∑ k, ∑ j, p k j • Pi.single k (Pi.single j 1)) := by
    congr 1
    funext k j
    simp [Pi.single_apply, apply_ite (fun x : ι → ℝ => x j)]
  funext i
  rw [Coeff.lower, Fintype.sum_option, add_comm, hv, hp]
  simp only [mkCoeff, Coeff.low, lo, map_sum, map_smul, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm]

-- begin internal

private lemma fold_rhs {g : Ten ℝ} (ht : Temporal (unpack g))
    (v : ι → ℝ) (p : Four (ι → ℝ)) (q : Four (Four (ι → ℝ))) (low : ι → ℝ) :
    normalizer g • (Raw.wave (invTen g) q + low) =
      q 0 0 - ((wp g).rhs (slotOf v p q) + (-normalizer g) • low) := by
  rw [smul_add, wave_eq_rhs ht v p, neg_smul, sub_add_eq_sub_sub, sub_neg_eq_add]

-- end internal

namespace Inp

def slot (j : Inp ℝ) : Slot IdS → ℝ := slotOf j.g j.p j.q

/-! ## Action on the lower slot -/

variable (j : Inp ℝ)

lemma eCoeff_lower (h : Ten ℝ) (dh : Four (Ten ℝ)) :
    j.eCoeff.lower (lo h dh) =
      (-j.r) • Raw.eFirst j.g j.u j.p j.a dh - j.linF j.u j.r (mk h 0 0 0) := /-impl-/ by
  rw [eCoeff, lower_mkCoeff]
  · rw [sub_eq_add_neg]
  · polylinear
  · polylinear

lemma xCoeffWith_lower (w : X 4) (dw : Mat 4) (v : X 4) (dv : Mat 4) :
    (j.xCoeffWith w dw).lower (lo v dv) =
      (-j.r) • (Raw.xFirst j.u j.a w dv + Raw.xPot j.u j.a j.da dw v) := /-impl-/ by
  rw [xCoeffWith, lower_mkCoeff]
  · rw [smul_add]
  · polylinear
  · polylinear

lemma cCoeffWith_lower (w : X 4) (c : X 4) (dc : Mat 4) :
    (j.cCoeffWith w).lower (lo c dc) =
      (-j.r) • (Raw.cFirst j.g j.u j.a w dc + Raw.cPot j.g j.u j.p j.a j.da c) := /-impl-/ by
  rw [cCoeffWith, lower_mkCoeff]
  · rw [smul_add]
  · polylinear
  · polylinear

variable {j} (ht : Temporal (unpack j.g))
include ht

/-! ## Acceleration identities, on jets -/

lemma F_eq_rhs :
    j.F j.u j.r = j.q 0 0 - qsym.rhs j.data j.slot := /-impl-/ by
  exact fold_rhs ht j.g j.p j.q _

lemma linF_eq_rhs {δ : Inp ℝ} (hd : δ.data = 0) :
    j.linF j.u j.r δ = δ.q 0 0 - j.eCoeff.rhs δ.slot := /-impl-/ by
  rw [linF_decomp (u := j.u) (invTen_isInv_temporal ht), hd, Coeff.rhs,
    show Slot.lower δ.slot = lo δ.g δ.p from rfl, eCoeff_lower, u, r, fold_rhs ht δ.g δ.p]
  rw [sub_add, add_sub_assoc]; rfl

lemma xF_eq_rhs (v : X 4) (dv : Mat 4) (ddv : Four (Mat 4)) :
    j.xF j.u j.r v dv ddv = ddv 0 0 - j.xCoeff.rhs (slotOf v dv ddv) := /-impl-/ by
  simp only [Coeff.rhs, xCoeff, slotOf, Slot.lower_make, xCoeffWith_lower]
  exact fold_rhs ht v dv ddv _

lemma cF_eq_rhs (c : X 4) (dc : Mat 4) (ddc : Four (Mat 4)) :
    j.cF j.u j.r c dc ddc = ddc 0 0 - j.cCoeff.rhs (slotOf c dc ddc) := /-impl-/ by
  simp only [Coeff.rhs, cCoeff, slotOf, Slot.lower_make, cCoeffWith_lower]
  exact fold_rhs ht c dc ddc _

omit ht in
lemma slot_linear : IsLinearMap ℝ slot := /-impl-/ by
  constructor <;> intro x y <;> funext ⟨k, i⟩
  all_goals
    cases k with
    | inl k => cases k <;> rfl
    | inr k =>
      simp only [slot, slotOf, Slot.make, Sum.elim_inr, q, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring

open Filter Topology in
/-- Compare the actions by differentiating F along a metric increment. -/
lemma qsym_coeff_rhs {δ : Inp ℝ} (hd : δ.data = 0) :
    (qsym.coeff j.data j.slot).rhs δ.slot = j.eCoeff.rhs δ.slot := /-impl-/ by
  have hj := good_of_temporal (j := j) ht
  have d := Frozen.deriv_line (localF_cAt hj) (fderiv_localF hj δ)
  rw [linF_eq_rhs ht hd] at d
  have hr : qsym.Reg ⊤ j.data (Slot.lower j.slot none) := qsym_reg ht j.data
  have dq := Frozen.deriv_line hr.rhs_right ((hr.of_le le_top).fderiv_rhs δ.slot)
  have dd := hasDerivAt_affine (j.q 0 0) (δ.q 0 0) 0
  have ct : Tendsto (fun t : ℝ => j.g + t • δ.g) (𝓝 0) (𝓝 j.g) := by
    simpa using (hasDerivAt_affine j.g δ.g 0).continuousAt.tendsto
  refine sub_right_injective (d.unique ((dd.sub dq).congr_of_eventuallyEq ?_)).symm
  filter_upwards [ct.eventually (temporal_eventually ht)] with t ht'
  have de : (j + t • δ).data = j.data := by
    change j.data + t • δ.data = _
    rw [hd, smul_zero, add_zero]
  simp only [localF]
  rw [F_eq_rhs (j := j + t • δ) ht', de, slot_linear.map_add, slot_linear.map_smul]
  rfl

/-- Agreement of coefficients: test the action at basis lower slots. -/
lemma qsym_coeff :
    qsym.coeff j.data j.slot = j.eCoeff := /-impl-/ by
  have hwp : (qsym.coeff j.data j.slot).p = j.eCoeff.p := rfl
  refine Prod.ext hwp ?_
  funext k i a
  let v : Option (Fin 4) → Ten ℝ := Pi.single k (Pi.single a 1)
  let δ := mk (v none) (fun l => v (some l)) 0 0
  have hv : Slot.lower δ.slot = v := funext fun k => by cases k <;> rfl
  have e := qsym_coeff_rhs ht (δ := δ) rfl
  rw [Coeff.rhs, Coeff.rhs, hwp, hv] at e
  have z := congrFun (add_left_cancel e) i
  simpa [-Fintype.sum_option, Coeff.lower, v, Pi.single_apply, ite_apply] using z

/-! ## Coefficient smoothness and derivative -/

lemma eCoeff_cAt : CAt ⊤ eCoeff j := /-impl-/ by
  have hj := good_of_temporal (j := j) ht
  have hu := smooth_u hj.1
  have hr := smooth_r hj
  delta eCoeff
  refine mkCoeff_cAt ht (smooth_g j) (fun _ => ?_) (fun _ => ?_) <;> polysmooth

-- begin internal

private lemma smooth_fst {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    CAt ⊤ (fun y => u y.1) (j, x) ∧ CAt ⊤ (fun y => r y.1) (j, x) := by
  have hj := good_of_temporal (j := j) ht
  exact ⟨(smooth_u hj.1).comp (f := Prod.fst) (j, x) contDiffAt_fst,
    (smooth_r hj).comp (f := Prod.fst) (j, x) contDiffAt_fst⟩

-- end internal

lemma xCoeffWith_cAt (w : X 4) (dw : Mat 4) :
    CAt ⊤ (fun z : Inp ℝ × X 4 × Mat 4 => xCoeffWith z.1 z.2.1 z.2.2) (j, w, dw) := /-impl-/ by
  obtain ⟨hu, hr⟩ := smooth_fst (j := j) ht (w, dw)
  delta xCoeffWith
  refine mkCoeff_cAt ht ?_ (fun _ => ?_) (fun _ => ?_) <;> polysmooth

lemma cCoeffWith_cAt (w : X 4) :
    CAt ⊤ (Function.uncurry cCoeffWith) (j, w) := /-impl-/ by
  obtain ⟨hu, hr⟩ := smooth_fst (j := j) ht w
  delta Function.uncurry cCoeffWith
  refine mkCoeff_cAt ht ?_ (fun _ => ?_) (fun _ => ?_) <;> polysmooth

lemma xCoeff_cAt : CAt ⊤ xCoeff j := /-impl-/ by
  have hd := (good_of_temporal (j := j) ht).1
  have hu := smooth_u hd
  have dd : CAt ⊤ (fun i => dC i i.u) j := by polysmooth
  exact ((xCoeffWith_cAt ht _ _).comp j
    (contDiffAt_id.prodMk ((localC_cAt hd).prodMk dd)) :)

lemma cCoeff_cAt : CAt ⊤ cCoeff j := /-impl-/ by
  have hd := (good_of_temporal (j := j) ht).1
  exact ((cCoeffWith_cAt ht _).comp j (contDiffAt_id.prodMk (localC_cAt hd)) :)

/-- Hessian via coefficient variation. Second slot metric-only;
differentiate `linF_eq_rhs` with this slot fixed. -/
lemma hessF_eq_rhs (k : Inp ℝ) {δ : Inp ℝ} (hd : δ.data = 0) :
    j.hessF k δ = -(fderiv ℝ eCoeff j k).rhs δ.slot := /-impl-/ by
  let A := ContinuousLinearMap.apply ℝ (Ten ℝ) δ
  let B := ((rhs_linear δ.slot).mk' _).toContinuousLinearMap
  have sm : CAt 1 (fderiv ℝ localF) j :=
    (localF_cAt (good_of_temporal ht)).fderiv_c le_top
  have d := A.hasFDerivAt.comp j (sm.diff le_rfl).hasFDerivAt
  have c := B.hasFDerivAt.comp j ((eCoeff_cAt ht).diff le_top).hasFDerivAt
  have eq := d.unique ((c.const_sub (δ.q 0 0)).congr_of_eventuallyEq ?_)
  · exact DFunLike.congr_fun eq k
  · filter_upwards [(smooth_g j).continuousAt.eventually (temporal_eventually ht)] with y hy
    exact (fderiv_localF (good_of_temporal hy) δ).trans (linF_eq_rhs hy hd)

end Inp

namespace Frozen

variable {s : Frozen} {k : ℕ∞} {x : X 4} {g : TenF}

lemma qeq_reg (hs : CAt k s.data x) {v : Ten ℝ} (ht : Temporal (unpack v)) :
    s.qeq.Reg k x v := /-impl-/
  ((qsym_reg ht (s.data x)).of_le le_top).rebase hs

/-! ## Field equations -/

section
variable (s) (ht : Temporal (unpack (g x)))
include ht

lemma F_eq_acc (hg : CAt 2 g x) :
    s.F g x = pd 0 (pd 0 g) x - s.qeq.acc g x := /-impl-/ by
  refine (Inp.F_eq_rhs (j := s.input g x) ht).trans ?_
  change _ - s.qeq.rhs x (slotOf (g x) (grad4 g x) (hes4 g x)) = _
  rw [slotOf_field hg, QSym.rhs_slots]
  rfl

lemma linear_eq (hg : CAt 2 g x) :
    s.qeq.linear g x = s.eWave g x := /-impl-/ by
  rw [QSym.linear, ← slotOf_field hg]
  exact Inp.qsym_coeff (j := s.input g x) ht

lemma linF_eq_acc {h : TenF} (hh : CAt 2 h x) :
    s.linF g h x = pd 0 (pd 0 h) x - (s.eWave g x).acc h x := /-impl-/ by
  have d : ((0 : Frozen).input h x).data = 0 := congrFun data_zero x
  refine (Inp.linF_eq_rhs (j := s.input g x) ht d).trans ?_
  change _ - (s.eWave g x).rhs (slotOf (h x) (grad4 h x) (hes4 h x)) = _
  rw [slotOf_field hh, Coeff.rhs_slots]
  rfl

lemma xF_eq_acc {v : VecF} (hv : CAt 2 v x) :
    s.xF g v x = pd 0 (pd 0 v) x - (s.xWave g x).acc v x := /-impl-/ by
  refine (Inp.xF_eq_rhs (j := s.input g x) ht _ _ _).trans ?_
  rw [slotOf_field hv, Coeff.rhs_slots]
  rfl

lemma cF_eq_acc {c : VecF} (hc : CAt 2 c x) :
    s.cF g c x = pd 0 (pd 0 c) x - (s.cWave g x).acc c x := /-impl-/ by
  refine (Inp.cF_eq_rhs (j := s.input g x) ht _ _ _).trans ?_
  rw [slotOf_field hc, Coeff.rhs_slots]
  rfl

end

/-! ## Coefficient regularity -/

lemma eWave_cAt (hg : CAt (k+2) g x) (ht : Temporal (unpack (g x)))
    (hs : CAt k s.data x) : CAt k (s.eWave g) x := /-impl-/ by
  exact ((Inp.eCoeff_cAt (j := s.input g x) ht).lower le_top).comp x (input_cAt hg hs)

lemma xWave_cAt (hg : CAt (k+2) g x) (ht : Temporal (unpack (g x)))
    (ha : CAt (k+1) s.a x) : CAt k (s.xWave g) x := /-impl-/ by
  let t : Frozen := ⟨s.a, 0, 0⟩
  have d : CAt k t.data x := data_cAt ha contDiffAt_const contDiffAt_const
  exact ((Inp.xCoeff_cAt (j := t.input g x) ht).lower le_top).comp x (input_cAt hg d)

lemma cWave_cAt (hg : CAt (k+1) g x) (ht : Temporal (unpack (g x)))
    (ha : CAt (k+1) s.a x) : CAt k (s.cWave g) x := /-impl-/ by
  let t : Frozen := ⟨s.a, 0, 0⟩
  have d : CAt k t.data x := data_cAt ha contDiffAt_const contDiffAt_const
  let j y := Inp.mk (g y) (grad4 g y) 0 (t.data y)
  have hj : CAt k j x := by
    unfold j
    polysmooth
    · exact hg.lower le_self_add
    · exact grad4_cAt hg
  exact ((Inp.cCoeff_cAt (j := j x) ht).lower le_top).comp x hj

end Frozen

lemma Inp.hessF_eq_acc {j : Inp ℝ} (ht : Temporal (unpack j.g)) (k : Inp ℝ)
    {h : TenF} {x : X 4} (hh : CAt 2 h x) :
    j.hessF k ((0 : Frozen).input h x) =
      -(fderiv ℝ Inp.eCoeff j k).acc h x := /-impl-/ by
  have d : ((0 : Frozen).input h x).data = 0 := congrFun Frozen.data_zero x
  rw [hessF_eq_rhs ht k d]
  change -Coeff.rhs _ (slotOf (h x) (grad4 h x) (hes4 h x)) = _
  rw [slotOf_field hh, Coeff.rhs_slots]
  rfl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
