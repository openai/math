module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Jac.obiMomentLaw
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Jac.Charge
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Bridge.RayKernelsAndEstimates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.SpinJetsAndGateCondition
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MotionInProfileCoordinates


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.BroadInversion.Jac

open Analysis.AsymptoticField Set Bridge TrigonometricField Milieu
open scoped FastPack

variable [Scale]

/-!
## Jacobi force

Costing the wake variations. The most significant algebra here
is in the angular source: see `J_eq`.
-/

namespace Scene
variable (p : Scene)

/-! ### Mode pairs with budgets -/

abbrev κ (e : Bool) : 𝓒 := cI * (sign e p.a : ℤ)

abbrev row (f : PhysY) := extract p.a p.d f

lemma θ_pair {f : PhysY} {g} (h : HasPair p.a p.d f g) :
    HasPair p.a p.d (PhysY.da f) (fun e s => p.κ e * g e s) :=
  h.da.congr fun _ hx => (pd_apply _ _ hx).symm

abbrev lift (v : BandPt) : YPt := placeY v 0 0

lemma surf_pair {f : PhysY} {g v} (h : HasPair p.a p.d f g) (hv : v ∈ bandCap) :
    HasPair p.a p.d (pd (lift v) f) (fun e => dirDerivWithin univ v (g e)) :=
  (h.csurf hv).congr fun _ hx => (pd_apply _ _ hx).symm

structure Graded (P : HalfOrder) (n : ℕ) (f : PhysY) (m : ℝ) : Prop where
  pair : Pair p.a p.d f
  bound (e) : Grade P p.i p.a n (p.row f e) m

lemma κ_small (e) : ‖p.κ e‖ ≤ 1 := by
  rw [κ, norm_mul, norm_cI, one_mul, ← map_intCast (fixedHom (𝕜 := ℂ))]
  exact norm_fixed_le _

lemma κ_zero (ha : p.a = 0) (e) : p.κ e = 0 := by
  simp [κ, ha, sign]

lemma da_zero {f : PhysY} (ha : p.a = 0) (h : Pair p.a p.d f) :
    PhysY.da f = 0 := by
  refine TrigonometricField.ext fun _ hx => ?_
  rw [(p.θ_pair h.hasPair).eq hx]
  simp [pairSum, p.κ_zero ha]

namespace Graded
variable {p} {P : HalfOrder} {m : ℝ} {n : ℕ} {f : PhysY}

lemma of_pair {g} (hp : HasPair p.a p.d f g)
    (h : ∀ e, Grade P p.i p.a n (g e) m) : p.Graded P n f m :=
  ⟨hp.pair, fun e => (h e).congr (hp.eq_extract e)⟩

lemma da (hf : p.Graded P n f m) : p.Graded P n (PhysY.da f) m :=
  .of_pair (p.θ_pair hf.pair.hasPair) fun e => ((hf.bound e).const_mul _).mono
    (mul_le_of_le_one_left (hf.bound e).nonneg (p.κ_small e))

lemma scale (hf : p.Graded P n f m) {c : 𝓒} (hc : ‖c‖ ≤ 1) :
    p.Graded P n (TrigonometricField.const c * f) m :=
  .of_pair (hf.pair.hasPair.const_mul _) fun e =>
    ((hf.bound e).const_mul _).mono (mul_le_of_le_one_left (hf.bound e).nonneg hc)

end Graded

/-- Surface field with area budget and silence. -/
structure Shape (f : PhysY) : Prop where
  grade : p.Graded .plus (order p.a) f p.M
  quiet : Quiet f

lemma area : p.Shape p.c.Y :=
  ⟨⟨p.drive.pairY, p.drive.area⟩, p.changeOk.quietY⟩

lemma Shape.da {p : Scene} {f : PhysY} (hf : p.Shape f) : p.Shape (PhysY.da f) :=
  ⟨hf.grade.da, hf.quiet.pd _⟩

lemma shear : p.Shape p.shearY := by
  refine ⟨p.area.da.grade.scale ?_, p.quiet_shear⟩
  rw [← map_intCast (fixedHom (𝕜 := ℂ)), ← map_pow, ← map_inv₀]
  exact norm_fixed_le _

lemma shear_mean (ha : p.a = 0) : p.S = 0 := by
  rw [S, shearY, p.da_zero ha p.drive.pairY, mul_zero, map_zero]

lemma area_mean (ha : p.a = 0) : da p.R = 0 := by
  rw [R, Change.area, da_pull, p.da_zero ha p.drive.pairY, map_zero]

lemma κ_sq (e) : (p.κ e) ^ 2 = -((p.a : 𝓒) ^ 2) := by
  have hs : ((sign e p.a : ℤ) : 𝓒) ^ 2 = (p.a : 𝓒) ^ 2 := by
    cases e <;> simp [sign]
  rw [κ, mul_pow, hs, pow_two cI, cI_mul_cI, neg_one_mul]

lemma shear_cancel (ha : p.a ≠ 0) : da p.S = -p.R := by
  let c := ((p.a : 𝓒) ^ 2)⁻¹
  have h := p.drive.pairY.hasPair
  have sh : HasPair p.a p.d p.shearY (fun e s => c * (p.κ e * p.row p.c.Y e s)) :=
    (p.θ_pair h).const_mul _
  have eq (e) (x : 𝓒) : p.κ e * (c * (p.κ e * x)) = -x := by
    have nz : (p.a : 𝓒) ≠ 0 := by exact_mod_cast ha
    rw [mul_left_comm, ← mul_assoc (p.κ e), ← pow_two, p.κ_sq, neg_mul, mul_neg,
      inv_mul_cancel_left₀ (pow_ne_zero _ nz)]
  rw [S, da_pull, R, Change.area, ← map_neg]
  refine congrArg pull (TrigonometricField.ext fun _ hx => ?_)
  rw [TrigonometricField.neg_apply, (p.θ_pair sh).eq hx, h.eq hx]
  simp only [pairSum, eq, mul_neg, ← neg_add]

/-! ### Weight comparison -/

abbrev wgt (x : BandPt) := wt p.i p.a x.1

abbrev seenW (x : Ray.Pt) := ‖p.wgt (prime p.k x)‖

lemma wgt_ne (x) : p.wgt x ≠ 0 := wt_ne _ _ _

lemma regular_wgt : Regular p.wgt := regular_strip_wt _ _

lemma jet_wgt (x) : JetBound macroCap p.wgt x ‖p.wgt x‖ :=
  slow_strip_wt ..

lemma wgt_modest (n : ℕ) :
    p.k.Modest (fun x => p.wgt (drop x) ^ n) (fun x => p.seenW x ^ n) :=
  p.from_macro ((p.regular_wgt.mono (subset_univ _)).pow _)
    (fun _ _ => (p.jet_wgt _).pow _) (fun _ _ => rfl)

lemma inv_wgt_modest (n : ℕ) :
    p.k.Modest (fun x => (p.wgt (drop x))⁻¹ ^ n) (fun x => (p.seenW x)⁻¹ ^ n) :=
  p.from_macro (((p.regular_wgt.mono (subset_univ _)).inv (fun _ _ => p.wgt_ne _)).pow _)
    (fun _ _ => ((p.jet_wgt _).inv (p.wgt_ne _) le_rfl).pow _) (fun _ _ => rfl)

lemma floor_le_seen (ha : p.a ≠ 0) {x} (hx : x ∈ p.k.active) :
    floorW (p.k.spin x.1) ≤ p.seenW x := by
  refine max_le (sig_le_wt ..) ?_
  simpa only [Chart.eff, ite_eq_right ha] using (p.chartOk.compare p.a x hx).1

/-! ### Inputs into span -/

lemma quiet_coeff {f : PhysY} {g} (hf : HasPair p.a p.d f g) (hq : Quiet f) (e) :
    Silent (g e) :=
  fun _ hd h => (hf.eq_extract e hd).trans
    (silent_extract (fun _ hy h => hq _ hy (mem_head h)) _ _ _ _ hd h)

lemma span_flat {f : PhysY} {g} (hf : HasPair p.a p.d f g) (hq : Quiet f)
    {m} (hm : 0 < m) (h : ∀ e, Plus (g e) m) :
    p.k.Span p.a p.d (fun _ => m) (pull f) :=
  (Chart.Span.paired p.good hf h hm (p.quiet_coeff hf hq)).congr
    fun _ hx => (fst_apply _ (p.good.seen_sub hx)).symm

lemma var_wgt {f : PhysY} {g} (hf : HasPair p.a p.d f g) (hq : Quiet f)
    (n : ℕ) (h : ∀ e, Plus (fun x => p.wgt x ^ n * g e x) p.M)
    {r} (hr : ∀ x ∈ p.k.active, (p.seenW x)⁻¹ ^ n ≤ r (p.k.spin x.1)) :
    p.Var (pull f) r := by
  have hs (e) : Silent (fun x => p.wgt x ^ n * g e x) := by
    intro x xd h; dsimp only; rw [p.quiet_coeff hf hq _ _ xd h, mul_zero]
  have a := Chart.Span.paired p.good (hf.mul (factor_wt p.i p.a n).toFieldOn) h p.M_pos hs
  refine ((a.mulLeft (p.inv_wgt_modest n)).mono (fun x hx =>
    mul_le_mul_of_nonneg_right (hr x hx) p.M_pos.le)).congr ?_
  intro x hx
  change (p.wgt (drop x))⁻¹ ^ n * (p.wgt (drop x) ^ n * f x.1) = pull f x
  rw [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ (p.wgt_ne _))]
  exact (fst_apply _ (p.good.seen_sub hx)).symm

lemma var_unit {f : PhysY} {g} (hf : HasPair p.a p.d f g) (hq : Quiet f)
    (h : ∀ e, Plus (g e) p.M) :
    p.Var (pull f) (fun _ => 1) :=
  (p.span_flat hf hq p.M_pos h).mono (fun _ _ => (one_mul _).ge)

lemma var_pz : p.Var (pull p.c.pz) (fun _ => premium) :=
  p.span_flat p.drive.pairZ.hasPair p.changeOk.quietZ
    (mul_pos (Real.exp_pos _) p.M_pos) p.drive.axial

lemma var_pa : p.Var (pull p.c.pa) (fun _ => premium) :=
  p.span_flat p.drive.pairA.hasPair p.changeOk.quietA
    (mul_pos (Real.exp_pos _) p.M_pos) p.drive.angular

abbrev longDir (v : BandPt) : PhysPt := (lift v, 0)

/-- Worst lower-order costs (also sufficient at zero mode). -/
abbrev rawCost (L : ℝ) := (floorW L)⁻¹ ^ 2
abbrev firstCost (L : ℝ) := (floorW L)⁻¹
abbrev matCost (L : ℝ) := L * rawCost L

lemma raw_cmp {x} (hx : x ∈ p.k.active) :
    (p.seenW x)⁻¹ ^ order p.a ≤ rawCost (p.k.spin x.1) := by
  have hs : ‖sig‖ ≤ p.seenW x := sig_le_wt ..
  obtain ⟨lo, hi⟩ := p.good.spin_bounds hx
  by_cases ha : p.a = 0
  · rw [ha, order_zero]
    cost_le [lo, hi, hs]
  · rw [order_eq ha]
    cost_le [lo, hs, p.floor_le_seen ha hx]

namespace Shape
variable {p} {f : PhysY}

lemma raw (hf : p.Shape f) : p.Var (pull f) rawCost :=
  p.var_wgt hf.grade.pair.hasPair hf.quiet (order p.a)
    (fun e => (hf.grade.bound e).base) (fun _ => p.raw_cmp)

lemma first_mean (hf : p.Shape f) (ha : p.a = 0) {v} (hv : v ∈ bandCap) :
    p.Var (pd (longDir v) (pull f)) (fun _ => 1) := by
  rw [pull, pd_fst]
  exact p.var_unit (p.surf_pair hf.grade.pair.hasPair hv) (hf.quiet.pd _)
    (fun e => (hf.grade.bound e).high [v] (by simp [hv]) (by simp [ha, order_zero]))

lemma first (hf : p.Shape f) {v} (hv : v ∈ bandCap) :
    p.Var (pd (longDir v) (pull f)) firstCost := by
  by_cases ha : p.a = 0
  · exact (hf.first_mean ha hv).mono (by toll)
  rw [pull, pd_fst]
  refine p.var_wgt (p.surf_pair hf.grade.pair.hasPair hv) (hf.quiet.pd _) 1 ?_ ?_
  · intro e
    have h := hf.grade.bound e [v] (by simp [hv])
    rw [order_eq ha] at h
    exact h
  · intro x hx
    rw [pow_one]
    exact inv_anti₀ ((show 0 < ‖sig‖ by cost_le).trans_le (le_max_left ..))
      (p.floor_le_seen ha hx)

lemma second (hf : p.Shape f) {v w} (hv : v ∈ bandCap) (hw : w ∈ bandCap) :
    p.Var (pd (longDir v) (pd (longDir w) (pull f))) (fun _ => 1) := by
  rw [pull, pd_fst, pd_fst]
  exact p.var_unit (p.surf_pair (p.surf_pair hf.grade.pair.hasPair hw) hv)
    ((hf.quiet.pd _).pd _) (fun e =>
      (hf.grade.bound e).high [v, w] (by simp [hv, hw]) (order_le_two _))

lemma axial (hf : p.Shape f) : p.Var (dz (pull f)) firstCost :=
  hf.first (v := ((0, 1), 0)) z_mem_bandCap

lemma angular (hf : p.Shape f) : p.Var (Jac.da (pull f)) rawCost := by
  rw [da_pull]
  exact hf.da.raw

lemma hess (hf : p.Shape f) : p.Var (p.hess (pull f)) (fun _ => 1) :=
  (((hf.second t_mem_bandCap t_mem_bandCap).add
    ((Coef.two.mul p.cu).act (hf.second t_mem_bandCap z_mem_bandCap))).add
    (p.cu.sq.act (hf.second z_mem_bandCap z_mem_bandCap))).mono (by toll)

lemma mat (hf : p.Shape f) : p.Var (p.D (pull f)) matCost := by
  rw [p.D_one (dq_pull _)]
  exact (((hf.first t_mem_bandCap).add (p.cu.act hf.axial)).add
    (p.cv.act hf.angular)).mono (by toll)

lemma mat_mean (hf : p.Shape f) (ha : p.a = 0) :
    p.Var (p.D (pull f)) (fun _ => 1) := by
  simp only [p.D_one (dq_pull _), da_pull, p.da_zero ha hf.grade.pair, map_zero, mul_zero, add_zero]
  exact ((hf.first_mean ha t_mem_bandCap).add
    (p.cu.act (hf.first_mean ha z_mem_bandCap))).mono (by toll)

end Shape

/-! ### The Jacobi force bound -/

/-- Weak budget: squared ratio of spin to lower benchmark weight.
It will enter the bend term directly, offset by the mass factor h
(the scale hM). -/
abbrev weak := Real.exp 0.4202

lemma var_DD {f} (hf : p.Shape f) :
    p.Var (p.D (p.D (pull f))) (fun _ => weak) := by
  rw [p.D_two (dq_pull _), ang, da_pull]
  have h := ((Coef.two.mul p.cv).act hf.da.mat).add (p.cDv.act hf.da.raw)
  exact ((hf.hess.add (p.cDu.act hf.axial)).add
    (h.sub (p.cv.sq.act hf.da.angular))).mono (by toll)

lemma var_F : p.Var p.F (fun _ => premium) :=
  (p.var_pz.neg.sub (p.cr.act p.area.axial)).mono (by toll)

lemma var_I : p.Var p.I (fun _ => weak) := by
  have h := ((p.var_DD p.area).sub ((Coef.two.mul p.ch).act p.area.mat)).add
    ((Coef.two.mul p.ctref).act p.area.raw)
  exact ((h.sub (((Coef.two.mul p.cC).mul p.cv).act p.shear.mat)).add
    (p.cB.act p.var_F)).mono (by toll)

/-- In the shear calculation this expression vanishes except on the mean. -/
def defect := p.R + da p.S

lemma defect_nonmean (ha : p.a ≠ 0) : p.defect = 0 := by
  rw [defect, p.shear_cancel ha, add_neg_cancel]

lemma defect_mean (ha : p.a = 0) : p.defect = p.R := by
  rw [defect, p.shear_mean ha, map_zero, add_zero]

lemma da_defect : da p.defect = 0 := by
  by_cases ha : p.a = 0
  · rw [p.defect_mean ha, p.area_mean ha]
  · rw [p.defect_nonmean ha, map_zero]

lemma var_defect : p.Var (p.D p.defect) (fun _ => 1) := by
  by_cases ha : p.a = 0
  · rw [p.defect_mean ha]
    exact p.area.mat_mean ha
  · rw [p.defect_nonmean ha]
    have h : p.D 0 = 0 := by simp [D_def]
    rw [h]
    exact Var.zero.mono (by toll)

/-- In the angular force we seemingly pay weak-budget costs on
several terms. But in the sum there are cancellations of these
large terms, both with zero and with one derivative on radius.
Here is the identity making this precise. -/
lemma J_eq :
    p.J =
      -pull p.c.pa - (p.r + p.v ^ 2) * da p.R - p.D p.C * p.D p.S -
      (p.C - 1) * p.D (p.D p.S) - p.hess p.S - p.D p.u * dz p.S -
      2 * p.v * p.D p.defect - p.D p.v * (2 * p.R + da p.S) := by
  have dd := p.da_defect
  simp only [defect, map_add] at dd
  have h := p.D_two (show dq p.S = 0 from dq_pull _)
  simp only [ang] at h
  simp only [J, D_mul, defect, D_add]
  linear_combination p.v ^ 2 * dd - h

lemma var_J : p.Var p.J (fun _ => premium) := by
  rw [J_eq]
  have h := (p.var_pa.neg.sub (p.cr_sum.act p.area.angular)).sub (p.cDC.act p.shear.mat)
  have h := (h.sub (p.cC_sub.act (p.var_DD p.shear))).sub p.shear.hess
  have h := (h.sub (p.cDu.act p.shear.axial)).sub ((Coef.two.mul p.cv).act p.var_defect)
  exact (h.sub (p.cDv.act ((Coef.two.act p.area.raw).add p.shear.angular))).mono (by toll)

lemma var_force (i) : p.Var (p.force i) (fun _ => premium) := by
  cases i
  · exact (p.var_F.sub ((p.cB.mul p.c_ig).act p.var_I)).mono (by toll)
  · exact (p.c_ic.act p.var_J).mono (by toll)

/-! ### Chart system -/

def system : Chart.System where
  w i := p.pos i
  v i := p.vel i
  m i j := p.posCoef i j
  n i j := p.velCoef i j
  f i := p.force i

lemma gone_pos (i) : Gone (p.pos i) := by
  cases i
  · exact p.gone_η
  · exact p.gone_turn

lemma gone_vel (i) : Gone (p.vel i) := (p.gone_pos i).D _

lemma material (f : PhysQ) {x} (hx : x ∈ p.k.seen) :
    p.k.material f x = p.D f x := by
  obtain ⟨_, _, _, eq, u, v, w⟩ := p.chartOk.vel x hx
  rw [Chart.material, eq]
  exact (p.b.l.D_apply f (p.good.seen_sub hx) u v w).symm

lemma isJacobi : p.k.Jacobi p.a p.d p.system (premium * p.M) where
  pos := mul_pos (Real.exp_pos _) p.M_pos
  w i := (p.gone_pos i).wake
  v i := (p.gone_vel i).wake
  dw i _ hx := p.material (p.pos i) hx
  dv i x hx := (p.material (p.vel i) hx).trans
    (congrArg (fun v => v x) (p.jacobi_eq i))
  m i j := p.modest (p.c_posCoef i j)
  n i j := p.modest (p.c_velCoef i j)
  force := p.var_force

end Scene

/-!
## Jacobi moment estimates

We set up q-integrals on physical fields. Then, applying the bridge
theory to our Jacobi system, we estimate a variety of such moments.
In particular, for a displacement or velocity times a unit modest
coefficient, we get estimates at the grades required in the mass
and flux outputs.
-/

namespace Scene

variable (p : Scene)

/-! ### Moment -/

abbrev m : PhysQ := p.b.l.m

/-- Integrate against reference mass. -/
def mom (f : PhysQ) := sumQ (p.m * f)

lemma mom_add (f g) : p.mom (f + g) = p.mom f + p.mom g := by
  simp [mom, mul_add]

lemma mom_pull (g) : p.mom (pull g) = sumQ p.m * g :=
  qBand.integ_mul_fst ..

lemma sum_z (f) : sumQ (dz f) = dz (sumQ f) :=
  qBand.total_pd ..

lemma sum_a (f) : sumQ (da f) = PhysY.da (sumQ f) :=
  qBand.total_pd ..

lemma sum_boundary (f) : sumQ (dq (p.m * f)) = 0 := by
  refine (qBand.integ_vertical _ qBand.lo_mem qBand.hi_mem).trans ?_
  apply TrigonometricField.ext
  intro x hx
  have he : p.m (x, qBand.lo) = 0 ∧ p.m (x, qBand.hi) = 0 := p.refOk.boundary x hx
  rw [TrigonometricField.sub_apply, slice_apply _ qBand.hi_mem hx, slice_apply _ qBand.lo_mem hx,
    mul_apply, mul_apply, he.1, he.2, zero_mul, zero_mul, sub_self]
  rfl

lemma shift_mass :
    p.c.l.m + (dz (p.m * p.η) + da (p.m * p.τ) + dq (p.m * p.ξ 2)) = 0 := by
  have h := p.shiftOk.mass
  rw [Fin.sum_univ_three] at h
  exact h

lemma mass_eq :
    p.c.n = 0 - dz (p.mom p.η) - PhysY.da (p.mom p.τ) := by
  have h := congrArg sumQ p.shift_mass
  simp only [map_add, sum_boundary, add_zero, sum_z, sum_a, map_zero] at h
  unfold Change.n mom
  linear_combination h

/-- Weak variation formula in differential form. -/
lemma shift_formula (f g : PhysQ) :
    sumQ (p.c.l.m * f + p.m * g) =
      p.mom (g + p.grad f) - dz (p.mom (f * p.η)) - PhysY.da (p.mom (f * p.τ)) := by
  have h : p.c.l.m * f + p.m * g =
      p.m * (g + p.grad f) - dz (p.m * (f * p.η)) -
      da (p.m * (f * p.τ)) - dq (p.m * (f * p.ξ 2)) := by
    have eq := p.shift_mass
    rw [grad_def]
    simp only [dz, da, dq, pd_mul] at eq ⊢
    linear_combination f * eq
  simp only [h, map_sub, sum_boundary, sub_zero, sum_z, sum_a, mom]

lemma flux_eq :
    p.c.j p.b =
      p.mom (p.vel false) - dz (p.mom (p.u * p.η)) - PhysY.da (p.mom (p.u * p.τ)) := by
  rw [vel, pos, Dz]
  exact p.shift_formula _ _

lemma bend_eq :
    p.c.bend p.b =
      p.mom p.dotr - dz (p.mom (p.r * p.η)) - PhysY.da (p.mom (p.r * p.τ)) :=
  p.shift_formula _ _

lemma dens_eq {y q} (hy : y ∈ physY.dom) (hq : q ∈ uIcc qBand.lo qBand.hi) :
    p.k.dens (y, q) = p.m (y, q) :=
  p.chartOk.dens ⟨hy, qBand.ordConnected.uIcc_subset qBand.lo_mem qBand.hi_mem hq⟩

lemma mom_eq (f : PhysQ) : EqOn (p.k.moment f) (p.mom f) physY.dom := by
  intro y hy
  refine Eq.trans ?_ (qBand.total_apply _ hy).symm
  exact intervalIntegral_congr fun q hq => congrArg (· * f (y, q)) (p.dens_eq hy hq)

lemma mom_scalar (f : PhysQ) (W : BandPt → 𝓒) :
    EqOn (p.k.moment (fun x => W (drop x) * f x))
      (fun y : YPt => W y.surf * p.mom f y) physY.dom := by
  intro y hy
  let L := W y.surf • ContinuousLinearMap.id 𝓡 𝓒
  refine Eq.trans ?_ (congrArg L (qBand.total_apply (p.m * f) hy)).symm
  refine Eq.trans ?_ (intervalIntegral_clm (qBand.ni_interval _ hy qBand.lo_mem qBand.hi_mem) L)
  refine intervalIntegral_congr fun q hq => ?_
  change p.k.dens (y, q) * (W y.surf * f (y, q)) = W y.surf * (p.m (y, q) * f (y, q))
  rw [p.dens_eq hy hq, mul_left_comm]

/-! ### Grades on the output side -/

abbrev cut := discount * p.M
abbrev bill := premium * p.cut

lemma cut_pos : 0 < p.cut := mul_pos (Real.exp_pos _) p.M_pos
lemma cut_le : p.cut ≤ p.bill := by cost_le [p.M_pos]
lemma bill_pos : 0 < p.bill := p.cut_pos.trans_le p.cut_le

namespace Graded

variable {p} {f g : PhysY} {n : ℕ} {m : ℝ}

lemma mono (hf : p.Graded .minus n f m) {l} (h : m ≤ l) : p.Graded .minus n f l :=
  ⟨hf.pair, fun e => (hf.bound e).mono h⟩

lemma raise (hf : p.Graded .minus n f m) {k} (hk : n ≤ k) :
    p.Graded .minus k f m :=
  ⟨hf.pair, fun e => (hf.bound e).raise hk⟩

lemma zero (hm : 0 ≤ m) : p.Graded .minus n 0 m :=
  .of_pair .zero fun _ => Grade.zero.mono hm

lemma add (hf : p.Graded .minus n f m) (hg : p.Graded .minus n g m) :
    p.Graded .minus n (f + g) m :=
  .of_pair (hf.pair.hasPair.add hg.pair.hasPair) fun e => (hf.bound e).add (hg.bound e)

lemma sub (hf : p.Graded .minus n f m) (hg : p.Graded .minus n g m) :
    p.Graded .minus n (f - g) m :=
  .of_pair (hf.pair.hasPair.sub hg.pair.hasPair) fun e => (hf.bound e).sub (hg.bound e)

lemma dz (hf : p.Graded .minus (n + 1) f m) : p.Graded .minus n (dz f) m :=
  .of_pair (p.surf_pair (v := ((0, 1), 0)) hf.pair.hasPair z_mem_bandCap)
    fun e => (hf.bound e).cd z_mem_bandCap

end Graded

/-! ### Single-row probes -/

inductive Probe
 | pos (i : Bool)
 | vel (i : Bool)

def Probe.depth : Probe → ℕ
  | .pos _ => 2
  | .vel _ => 1

omit [Scale] in
lemma Probe.le_two (q : Probe) : q.depth ≤ 2 := by cases q <;> simp [depth]

def signal : Probe → PhysQ
  | .pos i => p.pos i
  | .vel i => p.vel i

lemma gone_signal : ∀ q, Gone (p.signal q)
  | .pos i => p.gone_pos i
  | .vel i => p.gone_vel i

abbrev base (x) := ‖HarmonicTransfer.B‖ * p.k.eff p.a x
abbrev fee (n j : ℕ) (x) := p.base x ^ (n - j)

lemma seen_base {x} (hx : x ∈ p.k.active) : p.seenW x ≤ p.base x := by
  apply (p.chartOk.compare p.a x hx).2.trans
  cost_le [(p.good.eff_bounds p.a hx).1]

def RowOK (n j : ℕ) (r : Bool → Raw) :=
  ∀ i, p.k.Modest (r i) (fun x => 1 * p.fee n j x)

lemma row_zero (n j) : p.RowOK n j (fun _ _ => 0) :=
  fun _ => Chart.Modest.zero.mono fun _ hx => by
    rw [one_mul]
    exact pow_nonneg ((norm_nonneg _).trans (p.seen_base hx)) _

def spike (i : Bool) (g : Raw) (k : Bool) : Raw :=
  if k = i then g else fun _ => 0

lemma row_spike {n j g} (hg : p.k.Modest g (p.fee n j)) (i) :
    p.RowOK n j (spike i g) := by
  intro k
  rw [spike]
  split
  · exact hg.mono fun _ _ => (one_mul _).ge
  · exact p.row_zero _ _ i

lemma probe_test (q) {j} (hj : j ≤ 2) {g} (hg : p.k.Modest g (p.fee q.depth j)) :
    p.k.Test p.a p.system (fun x => g x * p.signal q x) j 1 := by
  refine ⟨hj, zero_lt_one, ?_⟩
  cases q with
  | pos i =>
    refine ⟨_, _, p.row_spike hg i, p.row_zero 1 j, fun x _ => ?_⟩
    cases i <;> simp [Chart.dot, spike, signal, system]
  | vel i =>
    refine ⟨_, _, p.row_zero 2 j, p.row_spike hg i, fun x _ => ?_⟩
    cases i <;> simp [Chart.dot, spike, signal, system]

lemma direct {f : PhysQ} {m : ℝ} (hf : p.Var f (fun _ => m)) (hs : Gone f) (hm : 0 < m) :
    Pair p.a p.d (p.mom f) ∧
      ∀ e, Plus (p.row (p.mom f) e) (directRate * (m * p.M)) :=
  let ⟨hp, he⟩ := Bridge.direct p.good (mul_pos hm p.M_pos).le hs.wake hf.basic
  ⟨hp.congr (p.mom_eq f), fun e => (he e).congr (extract_congr _ _ _ (p.mom_eq f))⟩

/-! ### Grading via probe weights -/

lemma wake_weight (n : ℕ) {f : PhysQ} (hf : Gone f) :
    Bridge.Wake (fun x => p.wgt (drop x) ^ n * f x) := by
  constructor
  · have hd : Regular drop := by fun_prop
    exact ((p.regular_wgt.comp hd (fun _ _ => trivial)).pow _ |>.mono (subset_univ _)).mul f.reg
  · intro x hx h
    rw [hf x hx (mem_head h), mul_zero]

/-- Grade n provided the coefficient pays for (depth - n) missing derivatives.
For each derivative order j, insert (n - j) powers of the weight under the probe,
thus paying for (depth - j) missing derivatives in total. -/
lemma probe (q : Probe) {n} (hn : n ≤ q.depth) {f : PhysQ}
    (hf : p.k.Modest f (p.fee q.depth n)) :
    p.Graded .minus n (p.mom (f * p.signal q)) p.cut := by
  have hn' := hn.trans q.le_two
  have gone : Gone _ := (p.gone_signal q).mul_left f
  have hp := (Bridge.estimate p.good p.isJacobi gone.wake
    (p.probe_test q hn' hf)).1.congr (p.mom_eq _)
  refine ⟨hp, fun e => Grade.of_ins hn' (hp.hasPair.field e) ?_⟩
  intro vs hv hj
  let W := fun s => p.wgt s ^ (n - vs.length)
  have hm : p.k.Modest (fun x => W (drop x) * f x) (p.fee q.depth vs.length) := by
    refine ((p.wgt_modest _).mul hf).mono fun x hx => ?_
    unfold fee
    rw [show q.depth - vs.length = (n - vs.length) + (q.depth - n) by omega, pow_add]
    have h : 0 ≤ p.seenW x := norm_nonneg _
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h (p.seen_base hx) _)
      (pow_nonneg (h.trans (p.seen_base hx)) _)
  have ht : p.k.Test p.a p.system (fun x => W (drop x) * (f * p.signal q) x) vs.length 1 := by
    simp only [mul_apply, ← mul_assoc]
    exact p.probe_test q (hj.trans hn') hm
  have h := (Bridge.estimate p.good p.isJacobi (p.wake_weight _ gone) ht).2 e vs rfl hv
  have hr := extract_congr p.a p.d e (p.mom_scalar (f * p.signal q) W)
  rw [extract_mul] at hr
  exact (h.mono (by unfold Bridge.gain; cost_le [p.M_pos])).congr fun _ hx =>
    cds_congr_nhds (hr.eventuallyEq_of_mem (ySlab.isOpen.mem_nhds hx)) vs

lemma probe_depth (q : Probe) {f} (hf : p.Coef f (fun _ => 1)) :
    p.Graded .minus q.depth (p.mom (f * p.signal q)) p.cut :=
  p.probe q le_rfl ((p.modest hf).mono fun _ _ => by simp [fee])

lemma paid_direct (n) {f} (hf : p.Var f (fun _ => weak)) (hs : Gone f) :
    p.Graded .minus n (p.mom f) p.bill :=
  let ⟨hp, he⟩ := p.direct hf hs (Real.exp_pos _)
  ⟨hp, fun e => Grade.of_minus ((he e).minus.mono (by unfold directRate; cost_le [p.M_pos]))⟩

end Scene

/-! ### Mass and flux -/

namespace Scene
variable (p : Scene)

abbrev GoodMoment (f : PhysY) := p.Graded .minus (order p.a) f p.cut

lemma phase_eq : p.τ = p.pos true + p.S := (sub_add_cancel ..).symm

abbrev massCost := Real.exp (-0.2)

lemma mass_mul {f} (hf : p.Shape f) :
    p.GoodMoment (sumQ p.m * f) := by
  obtain ⟨m, hm⟩ := p.slow.total
  have hp := hf.grade.pair.hasPair
  have gap : Bs/4 < Bs := quarter_half.trans (half_lt_self (cpowN_pos _))
  let g := fun e x => m x * p.row f e x
  have h (e) : Grade .minus p.i p.a (order p.a) (g e) p.cut := by
    refine ((hf.grade.bound e).mul_slow (N := massCost) (by cost_le) hm.reg ?_).mono ?_
    · intro x hx
      rcases le_or_gt Bs x.1.2 with hz|hz
      · exact .inr (hm.jet _ ⟨hx, gap.trans_le hz⟩)
      · left
        filter_upwards [ySlab.isOpen.mem_nhds hx,
          continuous_fst.snd.continuousAt.eventually_lt continuousAt_const hz] with y hy hyz
        exact p.quiet_coeff hp hf.quiet e y hy (.inr hyz.le)
    · cost_le [p.M_pos]
  have pair : HasPair p.a p.d (sumQ p.m * f : PhysY) g := by
    refine ⟨fun e => (h e).field, ?_, ?_⟩
    · intro y hy
      have he : sumQ p.m y * f y = m y.surf * f y := by
        rcases cover y with h | h
        · rw [hf.quiet y hy h, mul_zero, mul_zero]
        · exact congrArg (· * f y) (hm.eq y hy h)
      rw [mul_apply, he, hp.eq hy]
      simp only [pairSum, g, row]
      ring
    · intro ha hd x hd'
      simp [g, row, hp.mono ha hd x hd']
  exact .of_pair pair h

lemma phase_pair {f} (hf : p.Coef f (fun _ => 1)) :
    Pair p.a p.d (p.mom (f * p.τ)) := by
  rw [p.phase_eq, mul_add, mom_add]
  have hs : p.Var (f * p.S) (fun _ => Real.exp 3) :=
    (hf.act p.shear.raw).mono (by toll)
  exact (p.probe_depth (.pos true) hf).pair.add (p.direct hs (p.gone_S.mul_left _) (Real.exp_pos _)).1

lemma phase_mean (ha : p.a = 0) {f} (hf : p.Coef f (fun _ => 1)) :
    PhysY.da (p.mom (f * p.τ)) = 0 :=
  p.da_zero ha (p.phase_pair hf)

lemma vel_cut : p.GoodMoment (p.mom (p.vel false)) := by
  rw [← one_mul (p.vel false)]
  exact (p.probe_depth (.vel false) .one).raise (order_pos _)

lemma pos_div {f} (hf : p.Coef f (fun _ => 1)) :
    p.GoodMoment (dz (p.mom (f * p.η))) :=
  (p.probe_depth (.pos false) hf).dz.raise (order_pos _)

lemma flux_pair : Pair p.a p.d (p.c.j p.b) := by
  rw [flux_eq]
  exact (p.vel_cut.sub (p.pos_div p.cu)).pair.sub
    (p.θ_pair (p.phase_pair p.cu).hasPair).pair

lemma flux_grade (ha : p.a = 0) : p.GoodMoment (p.c.j p.b) := by
  rw [flux_eq, p.phase_mean ha p.cu, sub_zero]
  exact p.vel_cut.sub (p.pos_div p.cu)

lemma phase_grade : p.GoodMoment (PhysY.da (p.mom p.τ)) := by
  by_cases ha : p.a = 0
  · rw [← one_mul p.τ, p.phase_mean ha .one]
    exact .zero p.cut_pos.le
  rw [p.phase_eq, mom_add, S, mom_pull, ← one_mul (p.pos true)]
  exact (((p.probe_depth (.pos true) .one).raise (order_eq ha).ge).add (p.mass_mul p.shear)).da

lemma mass_grade : p.GoodMoment p.c.n := by
  rw [mass_eq, ← one_mul p.η]
  exact ((Graded.zero p.cut_pos.le).sub (p.pos_div .one)).sub p.phase_grade

end Scene

/-! ### Bend -/

namespace Scene
variable (p : Scene)

def idx : ℕ := if p.a = 0 then 1 else 0

lemma idx_le : p.idx ≤ 1 := by unfold idx; split <;> decide

lemma gone_local : Gone (p.ig * p.I) := by
  have h := p.gone_dotr
  rw [dotr_eq] at h
  have z :=
    (((p.gone_pos false).mul_left p.forceZ).add ((p.gone_vel false).mul_left p.speedZ)).add
      ((p.gone_vel true).mul_left p.speedTurn)
  have := h.sub z
  simp only [pos, vel, add_sub_cancel_left] at this
  exact this

abbrev ask (n j : ℕ) (L : ℝ) :=
  (‖HarmonicTransfer.B‖ * if p.a = 0 then ‖sig‖ else L) ^ (n - j)

abbrev Paid (n : ℕ) (f : PhysY) := p.Graded .minus n f p.bill

lemma probe_ask {f c} (hf : p.Coef f c) (q : Probe) {j} (hj : j ≤ q.depth)
    (h : Cheaper c (p.ask q.depth j)) :
    p.Paid j (p.mom (f * p.signal q)) :=
  (p.probe q hj ((p.modest hf).mono (fun _ => cheaper_active h))).mono p.cut_le

lemma axial_paid : p.Paid p.idx (dz (p.mom (p.r * p.η))) := by
  refine (p.probe_ask p.cr (.pos false) (Nat.succ_le_succ p.idx_le) ?_).dz
  unfold ask idx Probe.depth
  split <;> toll

lemma dotr_paid : p.Paid p.idx (p.mom p.dotr) := by
  have hd := p.paid_direct p.idx ((p.c_ig.act p.var_I).mono (by toll)) p.gone_local
  have hj := p.idx_le.trans (by decide : 1 ≤ 2)
  rw [dotr_eq, mom_add, mom_add, mom_add]
  refine (((p.probe_ask p.c_forceZ (.pos false) hj ?_).add
    (p.probe_ask p.c_speedZ (.vel false) p.idx_le ?_)).add
    (p.probe_ask p.c_speedTurn (.vel true) p.idx_le ?_)).add hd
  all_goals
    unfold ask idx Probe.depth
    split <;> toll

lemma angular_paid : p.Paid p.idx (PhysY.da (p.mom (p.r * p.τ))) := by
  by_cases ha : p.a = 0
  · rw [p.phase_mean ha (p.cr.mono (by toll))]
    exact .zero p.bill_pos.le
  have hd := p.paid_direct p.idx ((p.cr.act p.shear.raw).mono (by toll)) (p.gone_S.mul_left _)
  rw [p.phase_eq, mul_add, mom_add]
  refine ((p.probe_ask p.cr (.pos true) (p.idx_le.trans (by decide)) ?_).add hd).da
  unfold ask idx Probe.depth
  simp only [ite_eq_right ha]
  toll

lemma bend_paid : p.Paid p.idx (p.c.bend p.b) := by
  rw [bend_eq]
  exact (p.dotr_paid.sub p.axial_paid).sub p.angular_paid

/-! ### Conclusion -/

lemma result : Response p.i p.a p.d p.b p.c p.cut where
  pairMass := p.mass_grade.pair
  pairFlux := p.flux_pair
  pairBend := p.bend_paid.pair
  mass := p.mass_grade.bound
  flux ha := (p.flux_grade ha).bound
  bend e := by
    unfold reduce
    split
    · rename_i ha
      exact (p.bend_paid.bound e).high [((0, 1), 0)] (by simp [z_mem_bandCap]) (by simp [idx, ha])
    · rename_i ha
      exact (p.bend_paid.bound e).high [] (by simp) (by simp [idx, ha])

end Scene

/-- The Jacobi moment law. -/
public theorem response
    {i a d} {b : Base} {c : Change} {ξ : Motion.Arrow}
    {k : Chart} {M : ℝ}
    (hb : b.OK) (hs : b.Slow) (hc : c.OK b) (hξ : Shift b c ξ)
    (hk : ChartOK i b.l k) (h : Forcing i a d c M) :
    Response i a d b c (discount * M) :=
  Scene.result ⟨⟨b, hb, hs⟩, i, a, d, c, ξ, k, M, hc, hξ, hk, h⟩

end HarmonicTransfer.BroadInversion.Jac

end

end OAI.MathematicalPhysics.NavierStokes
