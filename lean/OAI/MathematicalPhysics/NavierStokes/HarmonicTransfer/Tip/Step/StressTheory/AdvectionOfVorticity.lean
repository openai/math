module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Step.Statement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.CoLocal
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.SingleStepChartsAndVorticity
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Weak.EstimatesOnPatches


open OAI.Analysis.AsymptoticField.ConormalBounds
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.Tip.Step

open Analysis.AsymptoticField Set Filter Matrix
open scoped FastCol FastMatrix Matrix.Norms.Elementwise

namespace StressTheory

/-! ### Transport estimate -/

variable [Scale] {x : AsymptoticVector3} {U : AsymptoticVector3 → AsymptoticVector3} {A B : ℝ}
variable {Y : Type} {F : ℕ → Type} [Model Y F] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

local notation:max "∂ₐ " i:max => dirDerivWithin univ (asymptoticUnitVec i)

variable [Params] [FarApart] [ModelVectorSpace Y F] {f : AsymptoticVector3 → Y} {s : Shape}

theorem axis (hx : Spot x) (hf : s.Co x f A) (i : Fin 3) :
    s.Co x (∂ₐ i f) (A / shortLen x * de 1.001) := by
  exact (hf.cd hx (asymptoticUnitVec i)).mono (by trop [hf.nonneg, norm_asymptoticUnitVec i])

theorem linear (hx : Spot x) (hf : s.Co x f A) (hu : s.Co x U B) :
    s.Co x (fun y => dirDerivWithin univ (U y) f y) (B * (A / shortLen x * de 1.001)) := by
  simp only [dirDerivWithin_eq_sum_asymptoticUnitVec univ (U _) f]
  exact Shape.Co.sum (by trop [hf.nonneg, hu.nonneg]) fun _ _ =>
    (hu.apply _).smul (axis hx hf _)

/-- The drift transport term gets a saving in label conormal bounds. -/
public theorem transport (hs : s.Good) (hu : Drift s U) (hx : s.mark x) (hf : s.Co x f A) :
    s.Co x (fun y => dirDerivWithin univ (U y) f y) (A * de (-0.44)) := by
  by_cases hc : s.cap x
  · exact (linear (hs.box hx) hf (hu.cap hx hc)).mono (by
      trop [hf.nonneg, (hs.cap_len hx hc).2])
  refine (linear (hs.box hx) hf (hu.safe hx hc)).interp hs hx fun v hv => ?_
  exact (hf.dirDerivWithin_est hs hx hc hv _).trans (by
    trop [hf.nonneg, ((hu.safe hx hc).jets hv).le, hu.normal hx hc _ hv, (hs.box hx).horiz_le])

theorem curl (hx : Spot x) (hu : s.Co x U A) :
    s.Co x (ccurl univ U) (A / shortLen x * de 1.001) := by
  refine Shape.Co.pi (by trop [hu.nonneg]) fun i => ?_
  simp only [ccurl_apply]
  exact ((axis hx hu _).apply _).sub_same ((axis hx hu _).apply _)

/-! ### Weak generation in physical label coordinates -/

section
omit [Params] [FarApart]

omit [ModelVectorSpace Y F] in
theorem loc (hx : Spot x) (h : Regular f) (i : Fin 3) :
    ∂ₐ i f ∘ pos x = ∂ₐ i ((fun y => (len x i)⁻¹ • f y) ∘ pos x) := by
  funext v
  change _ = ∂ₐ i (fun w => (len x i)⁻¹ • f (pos x w)) v
  have hv := (regular_pos x).atPoint (x := v)
  have hw := h.atPoint (x := pos x v)
  rw [(hw.comp hv).cdr.dirDerivWithin_const_smul, Function.comp_apply,
    hw.cdr.dirDerivWithin_after hv.cdr, dirDerivWithin_pos, S_asymptoticUnitVec,
      dirDerivWithin_smul_dir, inv_smul_smul₀ (hx.len_pos _).ne']

theorem loc₂ (hx : Spot x) (h : Regular f) (i j : Fin 3) :
    ∂ₐ i (∂ₐ j f) ∘ pos x =
      ∂ₐ i (∂ₐ j ((fun y => (len x j)⁻¹ • (len x i)⁻¹ • f y) ∘ pos x)) := by
  have e c : (fun y => c • ∂ₐ j f y) = ∂ₐ j (fun y => c • f y) :=
    funext fun _ => (h.atPoint.cdr.dirDerivWithin_const_smul c _).symm
  rw [loc hx (h.cd uniqueDiffOn_univ _), e, loc hx ((RegularOn.const _).smul h)]

theorem inv_length (hx : Spot x) (i : Fin 3) :
    ‖(len x i)⁻¹‖ ≤ (shortLen x)⁻¹ := by
  rw [norm_inv]
  exact inv_anti₀ hx.short_pos (le_norm_len _ _)

end

section
omit [FarApart]

theorem patch_jets (hc : ¬ s.cap x) {g : AsymptoticVector3 → 𝓡}
    (h : s.Co x g A) (v : AsymptoticVector3)
    (hv : ‖v‖ < 1) : CoAt (s.patch x).fields (g ∘ pos x) v A := by
  have := h.jets hv
  rw [Shape.fields_safe hc] at this
  exact this

/-- Weak bound on a derivative when g is a divergence with a remainder. -/
theorem weak_dir (hs : s.Good) (hx : s.mark x) (hc : ¬ s.cap x)
    {g : AsymptoticVector3 → 𝓡} (hr : Regular g) (hu : Regular U)
    (h₁ : s.Co x (fun y => g y + cdiv univ U y) A)
    (h₂ : s.Co x U B)
    {C : ℝ} (b₁ : A / shortLen x * te 10 ≤ C)
    (b₂ : B / shortLen x ^ 2 * te 10 ≤ C) (i) :
    Weak ((s.patch x).n 0) (∂ₐ i g ∘ pos x) C := by
  have hdiv := hu.cdiv uniqueDiffOn_univ
  have slope := hs.slope hx hc
  have inv := inv_length (hs.box hx)
  -- One order of cancellation; two on the flux.
  have one : Weak ((s.patch x).n 0) (∂ₐ i (fun y => g y + cdiv univ U y) ∘ pos x) C := by
    rw [loc (hs.box hx) (hr.add hdiv)]
    have h := h₁.const_smul (len x i)⁻¹
    exact (Weak.generate_one slope h.reg (patch_jets hc h) i).mono
      (le_trans (by trop [inv i, h₁.nonneg]) b₁)
  have two j : Weak ((s.patch x).n 0) (∂ₐ i (∂ₐ j fun y => U y j) ∘ pos x) C := by
    rw [loc₂ (hs.box hx) (hu.apply j)]
    have h := ((h₂.apply j).const_smul (len x i)⁻¹).const_smul (len x j)⁻¹
    exact (Weak.generate slope h.reg (patch_jets hc h) i j).mono
      (le_trans (by trop [inv i, inv j, h₂.nonneg]) b₂)
  refine (one.sub (Weak.sum one.nonneg (s := Finset.univ) fun j _ => two j)).congr fun v _ => ?_
  simp only [Function.comp_apply]
  rw [hr.atPoint.cdr.dirDerivWithin_add hdiv.atPoint.cdr]
  unfold cdiv
  simp only [← hu.atPoint.cdr.dirDerivWithin_apply]
  rw [dirDerivWithin_sum (fun j _ => (((hu.apply j).atPoint).cd _).cdr), add_sub_cancel_right]

end

/-! ### Bernoulli rewrite -/

theorem co_div (hx : Spot x) (hu : s.Co x U A) :
    s.Co x (cdiv univ U) (A / shortLen x * de 1.001) :=
  Shape.Co.sum (by trop [hu.nonneg]) fun _ _ => (axis hx hu _).apply _

/-- Estimate in safe cells once we've established the transport-form rewrite. -/
theorem residual (hs : s.Good) (hu : Drift s U)
    (hx : s.mark x) (hc : ¬ s.cap x)
    (hd : s.Co x (cdiv univ U) (de (-0.94)))
    {P q : AsymptoticVector3 → AsymptoticVector3} (hr : Regular P) (hrq : Regular q)
    (hq : s.Co x q (‖L x‖ * shortLen x * de (-0.949)))
    (h : s.Co x (fun y => P y + dirDerivWithin univ (U y) q y)
      (‖L x‖ * shortLen x * de (-1.88))) :
    s.Co x (ccurl univ P) (‖L x‖ * de (-0.3)) ∧
    Weak ((s.patch x).n 0) (ccurl univ P ∘ pos x) (‖L x‖ * de (-1.85)) := by
  constructor
  · have hp := h.sub (transport hs hu hx hq)
    simp only [add_sub_cancel_right] at hp
    exact (curl (hs.box hx) hp).mono (by trop [])
  · have w (i k) : Weak ((s.patch x).n 0) (∂ₐ i (fun y => P y k) ∘ pos x)
        (‖L x‖ * de (-1.85)) := by
      refine weak_dir hs hx hc (hr.apply k) ((hrq.apply k).smul hu.reg)
        (((h.apply k).add ((hq.apply k).mul hd)).congr fun v _ => ?_)
        ((hq.apply k).smul (hu.safe hx hc)) (by trop []) (by trop [(hs.box hx).horiz_le]) i
      rw [((hrq.apply k).atPoint).cdiv_smul hu.reg.atPoint,
        hrq.atPoint.cdr.dirDerivWithin_apply, ← add_assoc, Pi.add_apply]
    refine Weak.pi fun i => ?_
    simp only [Function.comp_apply, ccurl_apply, ← hr.atPoint.cdr.dirDerivWithin_apply]
    exact (w _ _).sub (w _ _)

section
omit [Params] [FarApart]

/-- Covariant Bernoulli identity. -/
theorem bernoulli {J : AsymptoticVector3 → Mat} (hj : RegularAt J x) (hu : RegularAt U x)
    (w : AsymptoticVector3) :
    let V y := J y *ᵥ U y
    let q y := (J y)ᵀ *ᵥ V y
    U x ⨯₃ w - (jacobianWithin univ V x)ᵀ *ᵥ V x + dirDerivWithin univ (U x) q x =
      (fun i => U x ⬝ᵥ ((∂ₐ i J x)ᵀ *ᵥ V x)) - U x ⨯₃ (ccurl univ q x - w) := by
  intro V q
  have hv : RegularAt V x := hj.mulVec hu
  rw [map_sub, ← cross_anticomm (ccurl univ q x), cross_ccurl, sub_mulVec, jacobianWithin_mulVec]
  have e : (jacobianWithin univ q x)ᵀ *ᵥ U x =
      (fun i => U x ⬝ᵥ ((∂ₐ i J x)ᵀ *ᵥ V x)) + (jacobianWithin univ V x)ᵀ *ᵥ V x := by
    funext i
    change ∂ₐ i (fun y => (J y)ᵀ *ᵥ V y) x ⬝ᵥ U x = _
    rw [hj.transpose.cdr.dirDerivWithin_mulVec hv.cdr, hj.cdr.dirDerivWithin_transpose,
      dotProduct_comm, dotProduct_add, Pi.add_apply,
      dotProduct_mulVec _ (J x)ᵀ, vecMul_transpose, dotProduct_comm (V _)]
    rfl
  rw [e]
  abel

end

/-! ### Paying for advection -/

variable {r R : ℝ} {Φ ω : AsymptoticVector3 → AsymptoticVector3}

theorem jac (hs : s.Good) (hr : Rates r R) (h : Chart s r R Φ) (hx : s.mark x) :
    let J := jacobianWithin univ Φ
    s.Co x J r ∧
    ∀ i, s.Co x (∂ₐ i J) (de 0.001 / longLen x) := by
  intro J
  have hl : 0 < longLen x * te (-1) := by trop [(hs.box hx).short_pos]
  have hj v (hv : ‖v‖ < 1) : JetBound (box (longLen x * te (-1))) J (pos x v) r := by
    have hy := hs.full hx hv
    refine (h.jet _ (hs.norm_le hy)).mono_set (box_mono ?_)
    unfold Shape.clip
    have hb := hs.box hx
    have hm := hb.pos_mem_cell.mpr hv
    rw [← hs.reach hy, show longLen (pos x v) = max _ _ from rfl, hb.norm_L_eq hm, hb.norm_K_eq hm]
    trop [(hs.box hx).long_le, hr.base, hr.frame]
  have hjr := h.reg.cjac uniqueDiffOn_univ
  refine ⟨Shape.Co.of_jet hs hx hjr hj, fun i =>
    Shape.Co.of_jet hs hx (hjr.cd uniqueDiffOn_univ _) fun v hv => ?_⟩
  refine ((hj v hv).dirDerivWithin_of_ball_subset hl (fun _ => mem_closedBall_zero_iff.mp) _).mono ?_
  rw [norm_asymptoticUnitVec, one_mul]
  trop [hr.pose]

theorem safe (hs : s.Good) (hr : Rates r R) (h : Chart s r R Φ)
    (hw : s.Splits ω) (hu : Induced s Φ ω U) (hx : s.mark x) (hc : ¬ s.cap x) :
    let crossField := fun y => U y ⨯₃ ω y
    s.Co x (ccurl univ crossField) (‖L x‖ * de (-0.3)) ∧
    Weak ((s.patch x).n 0) (ccurl univ crossField ∘ pos x) (‖L x‖ * de (-1.85)) := by
  intro crossField
  let J := jacobianWithin univ Φ
  let V y := J y *ᵥ U y
  let P y := crossField y - (jacobianWithin univ V y)ᵀ *ᵥ V y
  have rJ := h.reg.cjac uniqueDiffOn_univ
  have rV : Regular V := rJ.mulVec hu.reg
  -- The Bernoulli correction (cjac V)ᵀV is closed.
  have re := (rV.cjac uniqueDiffOn_univ).transpose.mulVec rV
  have rc := hu.reg.cross hw.reg
  have rp : Regular P := rc.sub re
  have e : ccurl univ P = ccurl univ crossField := by
    funext y
    have vy := rV.atPoint (x := y)
    unfold P
    rw [rc.atPoint.ccurl_sub re.atPoint, ccurl_jacobianWithin_transpose vy vy,
      (axial_eq_zero _).mpr (isSymm_transpose_mul_self _), sub_zero]
  rw [← e]
  obtain ⟨j, dj⟩ := jac hs hr h hx
  have hb := hs.box hx
  have u := hu.safe hx hc
  have v := j.mulVec u
  have q : s.Co x (kin Φ U) (‖L x‖ * shortLen x * de (-0.949)) :=
    (j.transpose.mulVec v).mono (by trop [hr.pose, hr.one_le])
  have err : s.Co x (fun y => ccurl univ (kin Φ U) y - ω y) (de (-0.94)) :=
    ((curl hb q).sub (hw.co hx)).interp hs hx fun w hw' =>
      hu.curl (hs.full hx hw') (mt (hs.cap_pos hx hw').mp hc)
  have hd := (co_div hb u).interp hs hx fun w hw' =>
    hu.div (hs.full hx hw') (mt (hs.cap_pos hx hw').mp hc)
  refine residual hs hu.toDrift hx hc hd rp ?_ q ?_
  · exact rJ.transpose.mulVec rV
  have workTerm : s.Co x (fun y i => U y ⬝ᵥ ((∂ₐ i J y)ᵀ *ᵥ V y))
      (‖L x‖ * shortLen x * de (-1.88)) :=
    Shape.Co.pi (by trop []) fun i =>
      (u.dot ((dj i).transpose.mulVec v)).mono (by trop [hb.short_le, hr.pose])
  exact (workTerm.sub_same ((u.cross err).mono (by trop []))).congr fun _ _ =>
    bernoulli rJ.atPoint hu.reg.atPoint _

/-- The advection stress fits both budgets. -/
public theorem advect (hs : s.Good) (hr : Rates r R) (h : Chart s r R Φ)
    (hw : s.Splits ω) (hu : Induced s Φ ω U) :
    s.Vort (de (-0.3)) (de (-1.85)) (ccurl univ (fun y => U y ⨯₃ ω y)) where
  reg := (hu.reg.cross hw.reg).ccurl uniqueDiffOn_univ
  supp {x} hx := by
    refine (ccurl_congr ?_).trans (ccurl_const _ 0 x)
    filter_upwards [hs.open_unmark.mem_nhds hx] with y hy
    rw [hw.supp hy, map_zero]
  div _ := ((hu.reg.cross hw.reg).atPoint).cdiv_ccurl
  co {x} hx := by
    by_cases hc : s.cap x
    · exact (curl (hs.box hx) ((hu.cap hx hc).cross (hw.co hx))).mono
        (by trop [(hs.cap_len hx hc).2])
    exact (safe hs hr h hw hu hx hc).1
  weak _ hx hc := (safe hs hr h hw hu hx hc).2

end StressTheory

end HarmonicTransfer.Tip.Step

end

end OAI.MathematicalPhysics.NavierStokes
