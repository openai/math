module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Pilot.Sec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Compact-region calculations for the Cartesian exit chart

All calculations will use the **raw** connection `A`.
In particular we have negligible torsion errors, for use in a
comparison via first-order transport.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Pilot

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Filter Set Ultra
open scoped Topology ContDiff
open scoped FastInstances FastInstances.Normed

open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

open Cartan Sec Rate

/-! ### Some linear maps -/

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n m : ℕ} {e : Env} {r s : Rate}

def CL₂ [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (f : E →ₗ[ℝ] F →ₗ[ℝ] G) :
    E →L[ℝ] F →L[ℝ] G :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp f)

def ix (i : Fin n) : V n →L[ℝ] ℝ := ContinuousLinearMap.proj i

def mid : V 6 →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap
    ⟨⟨middle, middle_add⟩, middle_smul⟩

def liftMid : V 4 →L[ℝ] V 6 :=
  LinearMap.toContinuousLinearMap
    ⟨⟨ofMiddle, ofMiddle_add⟩, ofMiddle_smul⟩

def mv : Mat m n →L[ℝ] V n →L[ℝ] V m :=
  CL₂ (Matrix.mulVecBilin ..)

theorem mv_apply (M : Mat m n) (v : V n) : mv M v = M *ᵥ v := rfl

def pairCL : V 6 →L[ℝ] V 6 →L[ℝ] ℝ :=
  CL₂ (LinearMap.mk₂ ℝ pair pair_add_left pair_smul_left pair_add_right pair_smul_right)

def contract : Fiber →L[ℝ] V 4 →L[ℝ] Mat 6 6 :=
  CL₂ (LinearMap.mk₂ ℝ evalOne
    (by simp [evalOne, smul_add, Finset.sum_add_distrib])
    (by simp only [evalOne, Pi.smul_apply, Finset.smul_sum]; intros; congr; ext; rw [smul_comm])
    evalOne_add (fun a f => evalOne_smul f a))

def actCL : Fiber →L[ℝ] V 4 →L[ℝ] V 6 →L[ℝ] V 6 :=
  (ContinuousLinearMap.compL ℝ _ _ _ mv).comp contract

theorem actCL_apply (a : Fiber) (v : V 4) (w : V 6) :
    actCL a v w = along a v *ᵥ w := rfl

def solderCL : Fiber →L[ℝ] V 4 →L[ℝ] V 6 :=
  (ContinuousLinearMap.compL ℝ _ _ _ (mv.flip X)).comp contract

theorem solderCL_apply (a : Fiber) (v : V 4) :
    solderCL a v = along a v *ᵥ X := rfl

theorem solderCL_axis (a : Fiber) (i : Fin 4) :
    solderCL a (Pi.single i 1) = a i *ᵥ X := by
  change evalOne .. *ᵥ X = _
  rw [evalOne_single]

def cofCL : Fiber →L[ℝ] Mat 4 4 :=
  LinearMap.toContinuousLinearMap
    ⟨⟨coframe, by intros; ext; simp [coframe, Cartan.e, Matrix.add_mulVec, middle_add]⟩,
     by intros; ext; simp [coframe, Cartan.e, Matrix.smul_mulVec, middle_smul]⟩

def rawI : CEFE.Raw →L[ℝ] V 6 :=
  CEFE.Tcr.vecCL.comp (ContinuousLinearMap.fst ..)

open ContinuousLinearMap in
def rawConn : CEFE.Raw →L[ℝ] Fiber :=
  pi fun j => CEFE.TAlg.matCL.comp <| (ContinuousLinearMap.proj j).comp <| (fst ..).comp (snd ..)

def rawΩ : CEFE.Raw →L[ℝ] ℝ := (ix 0).comp rawI

def rawCof : CEFE.Raw →L[ℝ] Mat 4 4 := cofCL.comp rawConn
def rawSolder : CEFE.Raw →L[ℝ] V 4 →L[ℝ] V 6 := solderCL.comp rawConn

private def getCL {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] (i j : Fin 4) : CEFE.Two T →L[ℝ] T :=
  LinearMap.toContinuousLinearMap {
    toFun := fun r => r.get i j
    map_add' r s := by
      fin_cases i <;> fin_cases j
      all_goals first | rfl | exact (add_zero (0 : T)).symm | exact neg_add _ _
    map_smul' a r := by
      fin_cases i <;> fin_cases j
      all_goals first | rfl | exact (smul_zero a (A := T)).symm | exact (smul_neg a (_ : T)).symm
  }

private def errI (i : Fin 4) : CEFE.Res →L[ℝ] V 6 :=
  CEFE.Tcr.vecCL.comp <| (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ..)

private def errF (i j : Fin 4) : CEFE.Res →L[ℝ] V 6 :=
  (mv.flip X).comp <| CEFE.TAlg.matCL.comp <| (getCL i j).comp <|
    (ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.snd ..)

/-! ### Solder form and second derivative -/

def cof (f : Rig) (x : V 4) := coframe (f.A x)
def dualMap (f : Rig) (x : V 4) := mv (cof f x)⁻¹
def actAt (f : Rig) (x : V 4) := actCL (f.A x)
def solder (f : Rig) (x : V 4) := solderCL (f.A x)

/-- Second covariant derivative of the canonical ray vector. -/
def second (f : Rig) (x u v : V 4) :=
  fderiv ℝ (solder f) x u v + actAt f x u (solder f x v)

section

variable (f : Rig) (x u v : V 4) (i j : Fin 4)

theorem cof_eq : cof f x = (f.raw x).cof := CEFE.Raw.coframe_conn _

theorem cof_mulVec : cof f x *ᵥ u = middle (solder f x u) := by
  rw [cof, coframe_mulVec, evalOne_e]
  rfl

theorem pair_solder : pair (solder f x u) (solder f x v) = bil (f.g x) u v := by
  change pair (evalOne .. *ᵥ X) (evalOne .. *ᵥ X) = _
  rw [← evalOne_e, ← evalOne_e, pair_evalOne]
  change bil (Cartan.metric (f.raw x).conn) u v = _
  rw [CEFE.Raw.metric_conn]
  rfl

theorem pair_solder_eta :
    pair (solder f x u) (solder f x v) =
      bil (eta 4) (cof f x *ᵥ u) (cof f x *ᵥ v) := by
  rw [pair_solder, cof_eq]
  exact bil_pull ..

theorem skew_along : skew (along (f.A x) u) :=
  skew_evalOne _ (CEFE.Raw.skew_conn _) _

theorem act_axis : actAt f x (Pi.single i 1) = mv (f.A x i) := by
  change mv (evalOne ..) = _
  rw [evalOne_single]

theorem pair_X_solder : pair X (solder f x v) = 0 :=
  (skew_along ..).pair_self_right _

theorem pair_X_second (hd : DifferentiableAt ℝ (solder f) x) :
    pair X (second f x u v) = -pair (solder f x u) (solder f x v) := by
  let L := (pairCL X).comp (ContinuousLinearMap.apply ℝ _ v)
  have hd₀ := (L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [show L ∘ solder f = fun _ => 0 from funext fun _ => pair_X_solder ..,
    fderiv_fun_const] at hd₀
  have h : pair X (fderiv ℝ (solder f) x u v) = 0 :=
    DFunLike.congr_fun hd₀.symm u
  rw [second, pair_add_right, h, zero_add]
  exact (skew_along ..).pair_right ..

variable {f x}

private theorem identity_I (hd : DifferentiableAt ℝ f.raw x) :
    fderiv ℝ f.I x (Pi.single i 1) + actAt f x (Pi.single i 1) (f.I x) =
      errI i (CEFE.unsplitAt f.raw x 0) := by
  rw [act_axis]
  exact (CEFE.E_vec hd 0 i).symm

private theorem second_axis (hd : DifferentiableAt ℝ f.A x) :
    second f x (Pi.single i 1) (Pi.single j 1) =
      (pd i f.A x j + f.A x i * f.A x j) *ᵥ X := by
  have h : pd i (solder f) x = _ := pd_clm_comp solderCL hd
  unfold second
  unfold pd at h ⊢
  rw [h, act_axis, mv_apply, solder, solderCL_axis, solderCL_axis,
    Matrix.add_mulVec, Matrix.mulVec_mulVec]

private theorem identity_F (hd : DifferentiableAt ℝ f.raw x) :
    second f x (Pi.single i 1) (Pi.single j 1) - second f x (Pi.single j 1) (Pi.single i 1) =
      errF i j (CEFE.unsplitAt f.raw x 0) := by
  have hc : DifferentiableAt ℝ f.A x := rawConn.differentiableAt.comp x hd
  rw [second_axis _ _ hc, second_axis _ _ hc, ← Matrix.sub_mulVec]
  change _ = ((CEFE.unsplitAt f.raw x 0).F.get i j).mat *ᵥ X
  rw [CEFE.F_mat hd]
  conv_rhs => rw [Matrix.sub_mulVec, CEFE.insertJ_mulVec_X, sub_zero]
  congr 1
  change _ = Cartan.F f.A x i j
  unfold Cartan.F
  abel

theorem cof_eq_B {k} (h : f.Regular k x) :
    cof f x = coframe (f.B x) := by
  ext
  simp only [cof, coframe, Matrix.of_apply, Cartan.e, h.same_e]

end

/-! ### Compact fields -/

omit [NormedSpace ℝ E] in
theorem near_move {q : E} {x y : Hy E} (hx : Near (𝓝 q) x) (d : ‖y - x‖ ≺ 1) :
    Near (𝓝 q) y := by
  rw [near_nhds_iff] at hx ⊢
  simp only [dist_eq_norm] at hx ⊢
  have h : Ev (‖y - q‖ ≤ ‖y - x‖ + ‖x - q‖) :=
    Eventually.of_forall fun _ => norm_sub_le_norm_sub_add_norm_sub ..
  ugrow [h, hx, d]

theorem affords_jet {x : Hy E} {f : Hy (E → F)} {z : Depth} {k}
    (h : z.Affords k f x) (le : (n : ℕ∞ω) ≤ k) : JetAt z.cheap n 1 f x :=
  ⟨h.cd.mono fun hc => hc.of_le le, h.bound _ le⟩

namespace Env
variable (e : Env)

def Room := {q | q ∈ interior (e.m.Room e.ρ) ∧ e.m.f.Exact e.k q}

abbrev Field := Local e e.Room 4

theorem low {k : ℕ} (le : k ≤ e.n+16 := by omega) : (↑k : ℕ∞ω) ≤ e.k :=
  le_trans (by exact_mod_cast le) e.room

variable {x : Hy (V 4)}

theorem interior (hx : Close e.Room x) : Ev (x ∈ interior (e.m.Room e.ρ)) := by
  obtain ⟨q, ⟨hq, _⟩, hx⟩ := close_iff_near.mp hx
  exact hx.ev (isOpen_interior.mem_nhds hq)

theorem mem (hx : Close e.Room x) : Ev (x ∈ e.m.Room e.ρ) :=
  (e.interior hx).mono fun h => interior_subset h

theorem regular (hx : Close e.Room x) : Ev (e.f.Regular e.k x) :=
  (e.blend.regular _ (e.mem hx)).mono fun h => h.self_of_nhds

theorem cof_near (hx : Close e.Room x) :
    ∃ M : Mat 4 4, M.det ≠ 0 ∧ Near (𝓝 M) (cof e.f x) := by
  obtain ⟨q, ⟨_, hq⟩, h⟩ := close_iff_near.mp hx
  refine ⟨cof e.m.f q, ?_, ?_⟩
  · rw [cof_eq]
    exact hq.exact_.det
  · rw [cof_eq_B hq.toRegular]
    have b : Near (𝓝 (e.m.f.B q)) (e.f.B x) :=
      near_move (h.map hq.cd_B.continuousAt) (e.blend.near_B _ (e.mem hx))
    exact Tendsto.congr' ((e.regular hx).mono fun hr => (cof_eq_B hr).symm)
      (b.map cofCL.continuous.continuousAt)

theorem det (hx : Close e.Room x) : Ev ((cof e.f x).det ≠ 0) := by
  obtain ⟨M, hd, h⟩ := e.cof_near hx
  exact h.ev ((isOpen_ne_fun continuous_id.matrix_det continuous_const).mem_nhds hd)

def raw : e.Field CEFE.Raw :=
  ⟨e.f.raw, fun hx => affords_jet (e.blend.raw _ (e.mem hx)) e.low⟩

def A : e.Field (V 4 →L[ℝ] V 6 →L[ℝ] V 6) :=
  (e.raw.map rawConn).map actCL

def θ : e.Field (V 4 →L[ℝ] V 6) := e.raw.map rawSolder

def I : e.Field (V 6) := e.raw.map rawI

def Ω : e.Field ℝ := e.raw.map rawΩ

def co : e.Field (V 4 →L[ℝ] V 4) := (e.raw.map rawCof).map mv

def back : e.Field (V 4 →L[ℝ] V 4) where
  run := dualMap e.f
  jet hx := by
    obtain ⟨M, hd, h⟩ := e.cof_near hx
    exact (((e.raw.jet hx).map rawCof).comp_left
      (JetAt.of_near (contDiffAt_matrix_inv hd) h) (.const _)).map mv

theorem err (hx : Close e.Room x) (L : CEFE.Res →L[ℝ] E) :
    ‖L (CEFE.unsplitAt e.f.raw x 0)‖ ≺[e.z.large] 1 := by
  have h := e.blend.defect _ (e.mem hx)
  unfold Rig.defect at h
  have d : Ev (‖L (CEFE.unsplitAt e.f.raw x 0)‖ ≤ ‖L‖ * ‖CEFE.unsplitAt e.f.raw x 0‖) :=
    Eventually.of_forall fun _ => L.le_opNorm _
  ugrow [h, d]

end Env

abbrev Seat (e : Env) := Station e e.Room

/-! ### Section helpers -/

namespace Sec

def axis (i : Fin n) : Sec e (V n) := fixed (Pi.single i 1)

theorem axis_sum (x : Sec e (V n)) : ∑ i, (fixed (ix i) ◆ x) • axis i = x := by
  apply ext_run
  intro _ t
  funext i
  simp [axis, Pi.single_apply, ix]

theorem costs_axis (i : Fin n) : axis (e := e) i ◁ 1 := Costs.fixed _

theorem Matches.sub_zero {u v : Sec e E} (h : u ≗ v) : u - v ≗ 0 :=
  (h.sub (.refl _)).trans (.of_eq (sub_self v))

theorem Matches.of_sub {u v : Sec e E} (h : u - v ≗ 0) : u ≗ v := by
  simpa only [sub_add_cancel, zero_add] using h.add (.refl v)

section
variable (x y z : Sec e (V 6)) (a : Sec e ℝ)

def br (x y : Sec e (V 6)) : Sec e ℝ := fixed pairCL ◆ x ◆ y

scoped infix:72 " ⋈ " => SmoothBranching.ADS.Exit.Pilot.Sec.br

@[simp] theorem br_run [UIdx] (t : V 4) : (x ⋈ y).run t = pair (x.run t) (y.run t) := rfl

theorem br_comm : x ⋈ y = y ⋈ x := ext_run fun _ => pair_comm ..

theorem zero_br : 0 ⋈ x = 0 := ext_run fun _ => pair_zero_left ..
theorem br_zero : x ⋈ 0 = 0 := ext_run fun _ => pair_zero_right ..

theorem neg_br : (-x) ⋈ y = -(x ⋈ y) := ext_run fun _ => pair_neg_left ..
theorem br_neg : x ⋈ (-y) = -(x ⋈ y) := ext_run fun _ => pair_neg_right ..

theorem add_br : (x+y) ⋈ z = x ⋈ z + y ⋈ z := ext_run fun _ => pair_add_left ..
theorem br_add : x ⋈ (y+z) = x ⋈ y + x ⋈ z := ext_run fun _ => pair_add_right ..

theorem sub_br : (x-y) ⋈ z = x ⋈ z - y ⋈ z := ext_run fun _ => pair_sub_left ..
theorem br_sub : x ⋈ (y-z) = x ⋈ y - x ⋈ z := ext_run fun _ => pair_sub_right ..

theorem smul_br : (a • x) ⋈ y = a * (x ⋈ y) := ext_run fun _ => pair_smul_left ..
theorem br_smul : x ⋈ (a • y) = a * (x ⋈ y) := ext_run fun _ => pair_smul_right ..

variable {ι : Type*} (s : Finset ι) (f : ι → Sec e (V 6))

theorem sum_br : (∑ i ∈ s, f i) ⋈ x = ∑ i ∈ s, f i ⋈ x := by
  unfold br
  rw [act_sum, sum_act]

theorem br_sum : x ⋈ (∑ i ∈ s, f i) = ∑ i ∈ s, x ⋈ f i := act_sum ..

end

@[gcongr] theorem Matches.br {x y x' y' : Sec e (V 6)}
    (h : x ≗ x') (k : y ≗ y') : x ⋈ y ≗ x' ⋈ y' :=
  (h.map pairCL).act k

theorem Costs.br {x y : Sec e (V 6)}
    (h : x ◁ r) (k : y ◁ s) : x ⋈ y ◁ r*s := h.map₂ k pairCL

theorem br_diff (x y x' y' : Sec e (V 6)) :
    x ⋈ y - x' ⋈ y' = (x-x') ⋈ y + x' ⋈ (y-y') := by
  rw [sub_br, br_sub, sub_add_sub_cancel]

end Sec

def Env.X (e : Env) : Sec e (V 6) := fixed Cartan.X
theorem Env.cost_X (e : Env) : e.X ◁ 1 := Costs.fixed _

def Env.half (e : Env) : Sec e ℝ := Sec.half
theorem Env.cost_half (e : Env) : e.half ◁ 1 := half_costs

@[simp] theorem Env.X_run [UIdx] (t : V 4) : e.X.run t = Cartan.X := rfl
@[simp] theorem Env.half_run [UIdx] (t : V 4) : e.half.run t = 1 / 2 := rfl

namespace Sec

theorem br_XX : e.X ⋈ e.X = 0 := ext_run fun _ => pair_X_left X
theorem ix_X : fixed (ix 1) ◆ e.X = 1 := rfl
theorem mid_X : fixed mid ◆ e.X = 0 := ext_run fun _ => middle_X

private theorem slots (x : Sec e (V 6)) :
    (e.X ⋈ x) • fixed (e := e) Y₀ + (fixed (ix 1) ◆ x) • e.X +
      fixed liftMid ◆ (fixed mid ◆ x) = x := by
  apply ext_run
  intro _ t
  simp only [add_run, smul_run, act_run, br_run, Env.X_run, pair_X_left]
  exact slots_decomp _

theorem Matches.slots {x y : Sec e (V 6)} (h : e.X ⋈ x ≗ e.X ⋈ y)
    (k : fixed (ix 1) ◆ x ≗ fixed (ix 1) ◆ y) (l : fixed mid ◆ x ≗ fixed mid ◆ y) : x ≗ y := by
  rw [← Sec.slots x, ← Sec.slots y]
  gcongr

end Sec

/-! ### Compact fields evaluated at stations -/

namespace Station

variable (P : Seat e)

def A := e.A.eval P
def θ := e.θ.eval P
def I := e.I.eval P
def Ω := e.Ω.eval P
def co := e.co.eval P
def back := e.back.eval P
def dθ := e.θ.d.eval P
def dI := e.I.d.eval P
def dΩ := e.Ω.d.eval P

theorem cost_A : P.A ◁ 1 := e.A.costs P
theorem cost_θ : P.θ ◁ 1 := e.θ.costs P
theorem cost_I : P.I ◁ 1 := e.I.costs P
theorem cost_Ω : P.Ω ◁ 1 := e.Ω.costs P
theorem cost_co : P.co ◁ 1 := e.co.costs P
theorem cost_back : P.back ◁ 1 := e.back.costs P
theorem cost_dθ : P.dθ ◁ 1 := e.θ.d.costs P
theorem cost_dI : P.dI ◁ 1 := e.I.d.costs P
theorem cost_dΩ : P.dΩ ◁ 1 := e.Ω.d.costs P

section
variable (x y : Sec e (V 6)) (u v : Sec e (V 4))

theorem skew : P.A ◆ u ◆ x ⋈ y = -(x ⋈ (P.A ◆ u ◆ y)) :=
  ext_run fun t => (skew_along e.f (P.pos.run t) (u.run t)).pair_left ..

theorem act_X : P.A ◆ u ◆ e.X = P.θ ◆ u := rfl

theorem X_θ : e.X ⋈ (P.θ ◆ u) = 0 :=
  ext_run fun t => pair_X_solder e.f (P.pos.run t) (u.run t)

theorem θ_X : (P.θ ◆ u) ⋈ e.X = 0 := (br_comm ..).trans (P.X_θ u)

theorem X_I : e.X ⋈ P.I = P.Ω :=
  ext_run fun t => pair_X_left (P.I.run t)

theorem mid_θ : fixed mid ◆ (P.θ ◆ u) = P.co ◆ u :=
  ext_run fun t => (cof_mulVec e.f (P.pos.run t) (u.run t)).symm

theorem back_co : P.back ◆ (P.co ◆ u) ≗ u := by
  apply Matches.of_exact
  intro t ht
  filter_upwards [e.det (P.close ht)] with i h
  change (cof e.f (P.pos.run t))⁻¹ *ᵥ (cof e.f (P.pos.run t) *ᵥ _) = _
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mulVec]

theorem co_back : P.co ◆ (P.back ◆ u) ≗ u := by
  apply Matches.of_exact
  intro t ht
  filter_upwards [e.det (P.close ht)] with i h
  change cof e.f (P.pos.run t) *ᵥ ((cof e.f (P.pos.run t))⁻¹ *ᵥ _) = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mulVec]

/-- Solve in the solder form and canonical ray directions. -/
theorem split {x : Sec e (V 6)} (hx : e.X ⋈ x ≗ 0) :
    let u := P.back ◆ (fixed mid ◆ x)
    P.θ ◆ u + (fixed (ix 1) ◆ (x - P.θ ◆ u)) • e.X ≗ x := by
  dsimp only
  apply Matches.slots
  · rw [br_add, br_smul, X_θ, br_XX, mul_zero, add_zero]
    exact hx.symm
  · rw [act_add, act_smul, ix_X, smul_eq_mul, mul_one, act_sub, add_sub_cancel]
  · rw [act_add, act_smul, mid_X, smul_zero, add_zero, mid_θ]
    exact P.co_back _

theorem split_unique {u v : Sec e (V 4)} {a b : Sec e ℝ}
    (h : P.θ ◆ u + a • e.X ≗ P.θ ◆ v + b • e.X) : u ≗ v ∧ a ≗ b := by
  have hm := h.map mid
  simp only [act_add, act_smul, mid_θ, mid_X, smul_zero, add_zero] at hm
  have huv : u ≗ v := (P.back_co u).symm.trans
    (((Matches.refl P.back).act hm).trans (P.back_co v))
  have hb := h.sub ((Matches.refl P.θ).act huv)
  simp only [add_sub_cancel_left] at hb
  have hb' := hb.map (ix 1)
  simp only [act_smul, ix_X, smul_eq_mul, mul_one] at hb'
  exact ⟨huv, hb'⟩

/-- Second derivative. -/
def H (u v : Sec e (V 4)) : Sec e (V 6) :=
  P.dθ ◆ u ◆ v + P.A ◆ u ◆ (P.θ ◆ v)

theorem cost_H {u v : Sec e (V 4)} (hu : u ◁ r) (hv : v ◁ s) : P.H u v ◁ r*s := by
  have a := (P.cost_dθ.act hu).act hv
  have b := (P.cost_A.act hu).act (P.cost_θ.act hv)
  simp only [one_mul] at a b
  exact a.add b

theorem X_H : e.X ⋈ P.H u v ≗ -(P.θ ◆ u ⋈ (P.θ ◆ v)) :=
  .of_exact fun t ht => (e.θ.diff (P.close ht)).mono fun hd =>
    pair_X_second e.f (P.pos.run t) (u.run t) (v.run t) hd

@[gcongr] theorem H_congr {u v w z : Sec e (V 4)} (h : u ≗ w) (k : v ≗ z) :
    P.H u v ≗ P.H w z := by unfold H; gcongr

theorem H_smul_left (a : Sec e ℝ) : P.H (a • u) v = a • P.H u v := by
  simp only [H, act_smul, smul_act, smul_add]

theorem H_smul_right (a : Sec e ℝ) : P.H u (a • v) = a • P.H u v := by
  simp only [H, act_smul, smul_add]

theorem H_add_left (w : Sec e (V 4)) : P.H (u+v) w = P.H u w + P.H v w := by
  simp only [H, act_add, add_act]
  abel

theorem H_add_right (w : Sec e (V 4)) : P.H w (u+v) = P.H w u + P.H w v := by
  simp only [H, act_add]
  abel

variable {ι : Type*} (s : Finset ι) (f : ι → Sec e (V 4))

private theorem H_sum_left : P.H (∑ i ∈ s, f i) u = ∑ i ∈ s, P.H (f i) u := by
  simp only [H, act_sum, sum_act, Finset.sum_add_distrib]

private theorem H_sum_right : P.H u (∑ i ∈ s, f i) = ∑ i ∈ s, P.H u (f i) := by
  simp only [H, act_sum, Finset.sum_add_distrib]

end

/-! ### Defect estimates -/

theorem I_null : P.I ⋈ P.I ≗ 0 := by
  intro t ht
  let x : Hy (V 4) := P.pos.run t
  have h := e.blend.defect x (e.mem (P.close ht))
  unfold Rig.defect at h
  change ‖pair (e.f.raw x).I.vec (e.f.raw x).I.vec - 0‖ ≺[_] _
  simp only [CEFE.Tcr.pair_vec, sub_zero]
  ugrow [h]

private theorem err_match (L : CEFE.Res →L[ℝ] E) {x y : Sec e E}
    (h : ∀ [UIdx] (t : V 4), DifferentiableAt ℝ e.f.raw (P.pos.run t) →
      x.run t - y.run t = L (CEFE.unsplitAt e.f.raw (P.pos.run t) 0)) : x ≗ y := by
  intro t ht
  have b : Ev (‖x.run t - y.run t‖ = ‖L (CEFE.unsplitAt e.f.raw (P.pos.run t) 0)‖) :=
    (e.raw.diff (P.close ht)).mono fun hd => congrArg _ (h t hd)
  ugrow [b, e.err (P.close ht) L]

theorem H_comm (u v : Sec e (V 4)) : P.H u v ≗ P.H v u := by
  rw [← axis_sum u, H_sum_left, H_sum_right]
  refine Matches.sum fun i _ => ?_
  rw [H_smul_left, H_smul_right]
  refine (Matches.refl _).smul ?_
  rw [← axis_sum v, H_sum_right, H_sum_left]
  refine Matches.sum fun j _ => ?_
  rw [H_smul_right, H_smul_left]
  exact (Matches.refl _).smul (P.err_match (errF i j) (fun _ => identity_F i j))

theorem parallel (u : Sec e (V 4)) : P.dI ◆ u ≗ -(P.A ◆ u ◆ P.I) := by
  rw [← axis_sum u, act_sum, act_sum, sum_act, ← Finset.sum_neg_distrib]
  refine Matches.sum fun i _ => ?_
  rw [act_smul, act_smul, smul_act, ← smul_neg]
  refine (Matches.refl _).smul (P.err_match (errI i) ?_)
  intro _ t hd
  rw [neg_run, sub_neg_eq_add]
  exact identity_I i hd

theorem gradient (u : Sec e (V 4)) : P.dΩ ◆ u ≗ (P.θ ◆ u) ⋈ P.I := by
  have h : P.dΩ ◆ u ≗ e.X ⋈ (P.dI ◆ u) := by
    apply Matches.of_exact
    intro t ht
    filter_upwards [e.I.diff (P.close ht)] with i hd
    change _ = pair X _
    rw [pair_X_left]
    exact DFunLike.congr_fun (((ix 0).hasFDerivAt.comp _ hd.hasFDerivAt).fderiv) (u.run t)
  grw [h, P.parallel u]
  rw [br_neg, ← skew, act_X]

/-! ### Displacement and first-order transport -/

/-- Transport **back** from a small displacement, to first order. -/
def J (b : Sec e (V 4)) :=
  fixed (ContinuousLinearMap.id ℝ (V 6)) + P.A ◆ b

theorem J_act (b : Sec e (V 4)) (x : Sec e (V 6)) :
    P.J b ◆ x = x + P.A ◆ b ◆ x := rfl

theorem J_X (b : Sec e (V 4)) : P.J b ◆ e.X = e.X + P.θ ◆ b := rfl

variable {b : Sec e (V 4)} {x y : Sec e (V 6)}

theorem cost_J (hb : b ◁ Z) : P.J b ◁ 1 :=
  (Costs.fixed _).add ((P.cost_A.act hb).weaken)

/-- Boost a crude bound. -/
theorem unrotate (hb : b ◁ Z) (hx : x ◁ R) (h : P.J b ◆ x ◁ 1) : x ◁ 1 := by
  simpa only [J_act, add_sub_cancel_right] using h.sub ((P.cost_A.act hb).act hx)

/-- An isometry up to a second order error. -/
theorem J_br (hb : b ◁ Z) (hx : x ◁ r) (hy : y ◁ s) :
    (P.J b ◆ x) ⋈ (P.J b ◆ y) - x ⋈ y ◁ Z*r*(Z*s) := by
  rw [J_act, J_act, add_br, br_add, br_add, P.skew x y, add_assoc, ← add_assoc (_ ⋈ _) (-_),
    add_neg_cancel, zero_add, add_sub_cancel_left]
  have c := P.cost_A.act hb
  exact (c.act hx).br (c.act hy)

private theorem rotate_diff (x y d : Sec e (V 6)) (b : Sec e (V 4)) :
    P.J b ◆ y - (x + (d + P.A ◆ b ◆ x)) =
      (y - x - d) + P.A ◆ b ◆ (y - x) := by
  rw [J_act, act_sub]
  abel

theorem rotates_I (hb : b ◁ Z) :
    P.J b ◆ (P.shift hb.step).I - P.I ◁ Z*Z := by
  let Q := P.shift hb.step
  have h : P.J b ◆ Q.I - (P.I + (P.dI ◆ b + P.A ◆ b ◆ P.I)) ◁ Z*Z := by
    rw [P.rotate_diff]
    exact (e.I.increment_linear P _ hb).add ((P.cost_A.act hb).act (e.I.increment P _ hb))
  grw [P.parallel] at h
  simpa only [neg_add_cancel, add_zero] using h

theorem rotates_θ (hb : b ◁ Z) {v : Sec e (V 4)} (hv : v ◁ r) :
    P.J b ◆ ((P.shift hb.step).θ ◆ v) - (P.θ ◆ v + P.H b v) ◁ Z*Z*r := by
  rw [H, P.rotate_diff, ← sub_act, ← sub_act]
  refine ((e.θ.increment_linear P _ hb).act hv).add ?_
  rw [mul_assoc Z Z r]
  exact (P.cost_A.act hb).act ((e.θ.increment P _ hb).act hv)

private theorem gradient_shift (hb : b ◁ Z) {v : Sec e (V 4)} (hv : v ◁ Z) :
    (P.shift hb.step).dΩ ◆ v - (P.θ ◆ v + P.H b v) ⋈ P.I ◁ Z^3 := by
  let Q := P.shift hb.step
  grw [Q.gradient]
  refine (P.J_br hb (Q.cost_θ.act hv) Q.cost_I).symm.trans ?_
  rw [br_diff]
  have g : P.θ ◆ v + P.H b v ◁ Z :=
    (P.cost_θ.act hv).add (P.cost_H hb hv).weaken
  exact ((P.rotates_θ hb hv).br ((P.cost_J hb).act Q.cost_I)).add (g.br (P.rotates_I hb))

/-- Second order estimate. The coefficient is expressed directly
in terms of the second covariant derivative; we only needed order
one transport. -/
theorem taylor (hb : b ◁ Z) :
    (P.shift hb.step).Ω - P.Ω - ((P.θ ◆ b) ⋈ P.I + e.half * (P.H b b ⋈ P.I)) ◁ Z^3 := by
  refine e.Ω.integrate P hb.step _ _ ?_
  intro t ht h
  have g := P.gradient_shift (ht.smul hb) hb
  rw [H_smul_left, add_br, smul_br] at g
  exact g

end Station

/-! ### Covariant panel derivatives -/

variable {h : e.Extra} {K : Set (V 4)}

namespace Sec

variable (x y : Sec (e.up h) E) (a : Sec (e.up h) ℝ)

theorem lower_add : lower (x+y) = lower x + lower y := rfl
theorem lower_sub : lower (x-y) = lower x - lower y := rfl
theorem lower_smul : lower (a•x) = lower a • lower x := rfl

end Sec

namespace Station

def low (P : Station (e.up h) K) : Station e K :=
  ⟨lower P.pos, P.costs.lower, P.close⟩

variable (P : Seat (e.up h)) (i : Fin 4)

def D (i : Fin 4) (x : Sec (e.up h) (V 6)) : Sec e (V 6) :=
  del i x + P.low.A ◆ del i P.pos ◆ lower x

theorem cost_D {x : Sec (e.up h) (V 6)} (hx : x ◁ r) :
    P.D i x ◁ r := by
  have c : P.low.A ◆ del i P.pos ◁ 1 := P.low.cost_A.act (P.costs.del _)
  exact (hx.del _).add (by simpa only [one_mul] using c.act hx.lower)

section
variable (x y : Sec (e.up h) (V 6)) (a : Sec (e.up h) ℝ)

theorem D_add : P.D i (x+y) ≗ P.D i x + P.D i y := by
  unfold D
  grw [del_add]
  rw [lower_add, act_add, add_add_add_comm]

theorem D_sub : P.D i (x-y) ≗ P.D i x - P.D i y := by
  unfold D
  grw [del_sub]
  rw [lower_sub, act_sub, sub_add_sub_comm]

theorem D_smul : P.D i (a • x) ≗ del i a • lower x + lower a • P.D i x := by
  unfold D
  grw [del_smul]
  rw [lower_smul, act_smul, add_assoc, smul_add]

end

theorem cost_D_sub {x y : Sec (e.up h) (V 6)} (hx : x-y ◁ r) :
    P.D i x - P.D i y ◁ r :=
  (P.D_sub i x y).symm.transfer (P.cost_D i hx)

theorem D_X : P.D i (e.up h).X = P.low.θ ◆ del i P.pos := by
  rw [D, Env.X, del_fixed, zero_add]
  rfl

theorem D_solder (v : Sec (e.up h) (V 4)) :
    P.D i (P.θ ◆ v) ≗
      P.low.θ ◆ del i v + P.low.H (del i P.pos) (lower v) := by
  have hd : del i P.θ ≗ P.low.dθ ◆ del i P.pos := (e.up h).θ.chain P i
  rw [D]
  grw [del_act, hd]
  rw [add_comm (_ ◆ lower v), add_assoc]
  rfl

/-- Derivative of the canonical ray section scaled by χ. -/
def liftD (i : Fin 4) (χ : Sec (e.up h) ℝ) : Sec e (V 6) :=
  del i χ • e.X + lower χ • (P.low.θ ◆ del i P.pos)

theorem cost_liftD {χ : Sec (e.up h) ℝ} (hc : χ ◁ r) : P.liftD i χ ◁ r := by
  have a := (hc.del i).smul e.cost_X
  have b := hc.lower.smul (P.low.cost_θ.act (P.costs.del i))
  simp only [mul_one] at a b
  exact a.add b

set_option backward.isDefEq.respectTransparency.types false in
theorem liftD_I (χ : Sec (e.up h) ℝ) :
    (P.liftD i χ) ⋈ P.low.I ≗ del i (χ * P.Ω) := by
  have hd : del i P.Ω ≗ P.low.dΩ ◆ del i P.pos := (e.up h).Ω.chain P i
  rw [liftD, add_br, smul_br, smul_br, X_I]
  grw [del_mul, hd, gradient]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- Rotation comparison of scaled lift derivatives under displacement. -/
theorem rotates_liftD {b : Sec (e.up h) (V 4)} {χ : Sec (e.up h) ℝ}
    (hb : b ◁ Z) (hc : χ ◁ R*U) :
    P.low.J (lower b) ◆ (P.shift hb.step).liftD i χ -
      P.D i (χ • ((e.up h).X + P.θ ◆ b)) ◁ Z*U := by
  let Q := P.shift hb.step
  change _ ◆ Q.liftD i χ - _ ◁ _
  have ds : del i Q.pos ≗ del i P.pos + del i b := del_add i P.pos b
  have je := P.low.rotates_θ hb.lower (Q.costs.del i)
  change _ ◆ (Q.low.θ ◆ _) - _ ◁ _ at je

  have cmp :
      P.low.J (lower b) ◆ (Q.low.θ ◆ del i Q.pos) -
        P.D i ((e.up h).X + P.θ ◆ b) ◁ Z*Z := by
    refine je.trans ?_
    grw [ds, D_add, D_solder, H_comm _ (del i P.pos)]
    rw [act_add, H_add_right, D_X]
    exact (P.low.cost_H hb.lower (hb.del i)).congr (.of_eq (by abel))
  grw [P.D_smul]
  rw [liftD, act_add, act_smul, act_smul, J_X]
  change _ + _ - (del i χ • (e.X + P.low.θ ◆ lower b) + _) ◁ _
  rw [add_sub_add_left_eq_sub, ← smul_sub]
  exact hc.lower.smul cmp

/-! ### Pairing estimate for cone metrics -/

/-- Scaled and normalized solder column. -/
def basis (χ : Sec (e.up h) ℝ) (i : Fin 4) (a : Sec e ℝ) : Sec e (V 6) :=
  P.low.θ ◆ ((lower χ * a) • del i P.pos)

set_option backward.isDefEq.respectTransparency.types false in
theorem basis_metric (χ : Sec (e.up h) ℝ) (i j : Fin 4) (a a' : Sec e ℝ) :
    P.basis χ i a ⋈ P.basis χ j a' = (a • P.liftD i χ) ⋈ (a' • P.liftD j χ) := by
  simp only [basis, liftD, act_smul, smul_br, br_smul, add_br, br_add,
    θ_X, X_θ, br_XX]
  ring

/-- Incidence estimates relative to a model lift Y. -/
structure Photo (Y : Sec (e.up h) (V 6)) (b : Sec (e.up h) (V 4))
    (χ : Sec (e.up h) ℝ) : Prop where
  b_cost : b ◁ Z
  χ_cost : χ ◁ R*U
  match_ray : χ • ((e.up h).X + P.θ ◆ b) - Y ◁ Z*U
  area : χ * (P.shift b_cost.step).Ω - 1 ◁ Z^2*U

/-- Column of a split frame for lift Y. Derivative factor a, bounded
term w; d is a rate cap on derivative factors (either Z or S). -/
structure Column (Y : Sec (e.up h) (V 6)) (d : Rate)
    (i : Fin 4) (a : Sec e ℝ) (w : Sec e (V 6)) : Prop where
  factor : a ◁ d
  cost : w ◁ 1
  split : ∃ c : Sec e ℝ, c ◁ d*(R*U) ∧ a • P.D i Y ≗ w + c • P.low.I

variable {P i} {Y : Sec (e.up h) (V 6)} {b : Sec (e.up h) (V 4)}
  {χ : Sec (e.up h) ℝ} {d : Rate} {j : Fin 4} {a a' : Sec e ℝ} {w w' : Sec e (V 6)}

theorem Column.weaken (c : P.Column Y Z i a w) : P.Column Y S i a w := by
  obtain ⟨k, hk, he⟩ := c.split
  exact ⟨c.factor.weaken, c.cost, k, hk.weaken, he⟩

namespace Photo

set_option backward.isDefEq.respectTransparency.types false in
/-- Split the displaced lift derivative in turn, with estimates
for the bounded part `L`. In particular pairing the **full** derivative
with I gives a strong estimate via the area condition. -/
private theorem column (f : P.Photo Y b χ) (hd : d=Z ∨ d=S)
    (col : P.Column Y d i a w) :
    let Q := P.shift f.b_cost.step
    let J := P.low.J (lower b)
    ∃ (c : Sec e ℝ) (L : Sec e (V 6)), c ◁ R ∧ L ◁ 1 ∧
      a • Q.liftD i χ = L + c • Q.low.I ∧
      J ◆ L - w ◁ d*(Z*U) ∧ L ⋈ Q.low.I ◁ d*(Z^2*U) := by
  intro Q J
  obtain ⟨c, hc, split⟩ := col.split
  let L := a • Q.liftD i χ - c • Q.low.I
  have cmp : J ◆ Q.liftD i χ - P.D i Y ◁ Z*U :=
    (P.rotates_liftD i f.b_cost f.χ_cost).trans (P.cost_D_sub i f.match_ray)
  have rot : J ◆ Q.low.I - P.low.I ◁ Z*Z := P.low.rotates_I f.b_cost.lower

  have approx : J ◆ L - w ◁ d*(Z*U) := by
    unfold L
    rw [act_sub, act_smul, act_smul]
    have rot' : c • (J ◆ Q.low.I - P.low.I) ◁ d*(Z*U) := by
      simpa only [mul_assoc d] using! hc.smul rot
    have h₁ := col.factor.smul cmp
    rw [smul_sub] at h₁ rot'
    grw [split] at h₁
    exact (h₁.sub rot').congr (.of_eq (by abel))
  have coarse : d*(R*U) ≤ R := by rcases hd with rfl | rfl <;> decide
  have raw : L ◁ R := ((col.factor.smul (Q.cost_liftD i f.χ_cost)).weaken coarse).sub
    ((hc.weaken coarse).smul Q.low.cost_I)
  have unit : J ◆ L ◁ 1 :=
    (approx.weaken (by rcases hd with rfl | rfl <;> decide)).total col.cost
  refine ⟨c, L, hc.weaken coarse, P.low.unrotate f.b_cost.lower raw unit,
    (sub_add_cancel ..).symm, approx, ?_⟩
  have area := f.area.del_sub i
  rw [del_one, sub_zero] at area
  unfold L
  rw [sub_br, smul_br, smul_br]
  grw [I_null, liftD_I]
  rw [mul_zero, sub_zero]
  exact col.factor.mul area

set_option backward.isDefEq.respectTransparency.types false in
/-- The pairing comparison. -/
theorem metric (f : P.Photo Y b χ) (hd : d=Z ∨ d=S)
    (col : P.Column Y d i a w) (col' : P.Column Y d j a' w') :
    let Q := P.shift f.b_cost.step
    Q.basis χ i a ⋈ Q.basis χ j a' - w ⋈ w' ◁ d*(Z*U) := by
  intro Q
  obtain ⟨c, L, hc, hL, eq, approx, dot⟩ := f.column hd col
  obtain ⟨c', L', hc', hL', eq', approx', dot'⟩ := f.column hd col'
  let J := P.low.J (lower b)
  have h₁ : (J ◆ L) ⋈ (J ◆ L') - w ⋈ w' ◁ d*(Z*U) := by
    rw [br_diff]
    apply Costs.add
    · simpa only [mul_one] using approx.br ((P.low.cost_J f.b_cost.lower).act hL')
    · simpa only [one_mul] using col.cost.br approx'
  have h₂ : L ⋈ L' - w ⋈ w' ◁ d*(Z*U) :=
    ((P.low.J_br f.b_cost.lower hL hL').symm.weaken
      (by rcases hd with rfl | rfl <;> decide)).trans h₁
  rw [basis_metric, eq, eq']
  refine Costs.trans ?_ h₂
  rw [add_br, br_add, br_add, add_assoc, add_sub_cancel_left, br_smul, smul_br, smul_br,
    br_comm _ L', br_smul]
  grw [I_null]
  rw [mul_zero, mul_zero, add_zero]
  exact ((hc'.mul dot).add (hc.mul dot')).weaken (by rcases hd with rfl | rfl <;> decide)

end Photo

end Station

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Pilot
