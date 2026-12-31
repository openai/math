module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.Passage
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.Strong

open scoped Names

open_stabilization_methods

/-!
# Parallel transport, correction, and the basic power tests
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Optic

open SmoothBranching.Bichar Branching.Billing SmoothBranching.Billing SmoothBranching.Rig.Zoom Branching.Ultra SmoothBranching.Ultra Filter Set SmoothBranching.Cyl SmoothBranching.EAlg Topology
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "M" => Mat 4 4
local notation "T" => X →L[ℝ] M
local notation "End4" => X →L[ℝ] X

namespace Carry

open ContinuousLinearMap

def transpose : (End4) →L[ℝ] End4 :=
  (LinearMap.toContinuousLinearMap)
    { toFun := fun L => mv (LinearMap.toMatrix' L.toLinearMap)ᵀ
      map_add' := by intros; simp
      map_smul' := by intros; simp }

lemma transpose_dot (L : End4) (x y : X) : x ⬝ᵥ transpose L y = y ⬝ᵥ L x := by
  change x ⬝ᵥ (LinearMap.toMatrix' L.toLinearMap)ᵀ *ᵥ y = _
  rw [Matrix.mulVec_transpose,dotProduct_comm,←Matrix.dotProduct_mulVec,LinearMap.toMatrix'_mulVec]
  rfl

def formEdge : (T) →L[ℝ] X →L[ℝ] End4 :=
  ((compL ℝ X M X) ∘L mv.flip).flip

def formLow : (T) →L[ℝ] X →L[ℝ] End4 :=
  (- (2:ℝ)⁻¹) • (compL ℝ X M (End4) mv + formEdge -
    (compL ℝ X _ _ transpose) ∘L formEdge)

def lift : M →L[ℝ] (End4) →L[ℝ] End4 :=
  compL ℝ X X X ∘L mv

/-- Negative connection contracted with the ray velocity. -/
def connection (g : Met) (x v : X) : End4 :=
  lift (g x)⁻¹ (formLow (fderiv ℝ g x) v)

lemma low_formula (θ : T) (v : X) :
    formLow θ v = (- (2:ℝ)⁻¹) • (mv (θ v) + formEdge θ v - transpose (formEdge θ v)) := rfl

lemma edge_dot (θ : T) (v x y : X) : x ⬝ᵥ formEdge θ v y = bil (θ y) x v := rfl

lemma apply [CurvatureAPI] {g : Met} {x : X} (h : Coord.IsMetricAt 1 g x)
    (v w : X) :
    connection g x v w = -Coord.christApply g x v w := by
  have j (u : X) : u ⬝ᵥ formLow (fderiv ℝ g x) v w =
      u ⬝ᵥ -(g x *ᵥ Coord.christApply g x v w) := by
    rw [low_formula,dotProduct_neg,smul_apply,sub_apply,add_apply,dotProduct_smul,dotProduct_sub,
      dotProduct_add,transpose_dot,edge_dot,edge_dot]
    change (- (2:ℝ)⁻¹) * (bil (fderiv ℝ g x v) u w + _ - _) =
      -(bil (g x) u (Coord.christApply g x v w))
    have e : bil (fderiv ℝ g x u) w v = bil (fderiv ℝ g x u) v w := by
      rw [h.bil_fderiv,h.bil_fderiv,bil_comm h.isSymm _ v,bil_comm h.isSymm w,add_comm]
    rw [e,h.bil_christApply,neg_mul]
  have e : formLow (fderiv ℝ g x) v w = -(g x *ᵥ Coord.christApply g x v w) := by
    funext i
    simpa using j (Pi.single i 1)
  change (g x)⁻¹ *ᵥ formLow _ v w = _
  rw [e,Matrix.mulVec_neg,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul,Matrix.one_mulVec]
  exact isUnit_iff_ne_zero.mpr h.det_ne

end Carry

section

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma op_small {β : Budget} {L : Hy (E →L[ℝ] F)}
    (h : ∀ x : Hy E, ‖x‖ ≲[β] 1 → ‖L x‖ ≺[β] 1) :
    ‖L‖ ≺[β] 1 := by
  obtain ⟨C,i,p,j⟩ := β.uniform_little (fun x => ‖x‖ = 1) (fun x => ‖L x‖) (fun _ => 1)
    (fun x hx => by ugrow [h x (by ugrow [hx])])
  have m : Ev (‖L‖ ≤ C) :=
    filter_all _ => L.opNorm_le_of_unit_norm (¡p).le (fun x hx => by simpa using (¡j) x hx)
  ugrow [i,m]

omit [NormedSpace ℝ E] in
lemma tiny_eq {β : Budget} {x y : Hy E} (h : Ev (x = y)) (i : ‖y‖ ≺[β] 1) : ‖x‖ ≺[β] 1 := by
  have e : Ev (‖x‖ = ‖y‖) := h.mono (congrArg _)
  ugrow [i,e]

end

/-! ## Comparing parallel fields -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def LinearFlight (a b : ℝ) (C : ℝ → E →L[ℝ] E) (x : ℝ → E) :=
  ∀ t ∈ uIcc a b, HasDerivAt x (C t (x t)) t

lemma LinearFlight.bound {a b : ℝ} {C : ℝ → E →L[ℝ] E} {x : ℝ → E}
    (h : LinearFlight a b C x) (hc : ContinuousOn C (uIcc a b)) {t} (ht : t ∈ uIcc a b) :
    ‖x t‖ ≤ Real.exp (charge a b (fun u => ‖C u‖)) * ‖x a‖ := by
  have r := Rate.norm hc
  rw [← add_zero ‖x a‖, show (0:ℝ) = charge a t (fun _ => 0) by rw [charge_const,mul_zero]]
  have k : ContinuousOn (fun u => C u (x u)) (uIcc a b) :=
    hc.clm_apply (fun u hu => (h u hu).continuousAt.continuousWithinAt)
  have sub := uIcc_subset_uIcc left_mem_uIcc ht
  calc
    _ ≤ Real.exp (charge a t (fun u => ‖C u‖)) * (‖x a‖ + charge a t (fun _ => 0)) := by
      apply gronwall (h := fun u => ‖x u‖) (k.norm.mono sub) _
        (r.part left_mem_uIcc ht) (.const _ _ le_rfl)
      · intro u _
        rw [add_zero]
        exact ContinuousLinearMap.le_opNorm ..
      · intro u hu
        rw [add_comm]
        have p := uIcc_subset_uIcc left_mem_uIcc (sub hu)
        exact (norm_le_norm_sub_add ..).trans (add_le_add
          (norm_sub_le_charge (fun v hv => h v (p hv)) (k.mono p)) le_rfl)
    _ ≤ _ := by
      rw [charge_const,mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (r.part_le left_mem_uIcc ht))
        (norm_nonneg _)

lemma flight_difference {a b : ℝ} {C D : ℝ → E →L[ℝ] E} {x y : ℝ → E}
    (hx : LinearFlight a b C x) (hy : LinearFlight a b D y)
    (hc : ContinuousOn C (uIcc a b)) (hd : ContinuousOn D (uIcc a b))
    (i : x a = y a) :
    ‖x b - y b‖ ≤ Real.exp (charge a b (fun u => ‖C u‖)) *
      Real.exp (charge a b (fun u => ‖D u‖)) *
      charge a b (fun u => ‖C u - D u‖) * ‖x a‖ := by
  let M₀ := Real.exp (charge a b (fun u => ‖D u‖)) * ‖x a‖
  have k : ContinuousOn (fun u => C u (x u) - D u (y u)) (uIcc a b) :=
    (hc.clm_apply (fun u hu => (hx u hu).continuousAt.continuousWithinAt)).sub
    (hd.clm_apply (fun u hu => (hy u hu).continuousAt.continuousWithinAt))
  apply le_trans (gronwall (h := fun u => ‖x u - y u‖) (c := 0) k.norm _ (Rate.norm hc)
    ((Rate.const _ _ (show 0 ≤ M₀ by unfold M₀; positivity)).mul (Rate.norm (hc.sub hd))) _)
  · rw [zero_add,charge_mul]
    unfold M₀
    exact le_of_eq (by simp only [Pi.sub_apply]; ring)
  · intro t ht
    have p := uIcc_subset_uIcc left_mem_uIcc ht
    simpa [i] using norm_sub_le_charge (F := fun u => x u - y u)
      (fun v hv => (hx v (p hv)).sub (hy v (p hv))) (k.mono p)
  · intro t ht
    rw [mul_comm M₀]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (C t (y t)) _).trans (add_le_add ?_ ?_)
    · rw [←map_sub]
      exact ContinuousLinearMap.le_opNorm ..
    · rw [←sub_apply]
      exact (ContinuousLinearMap.le_opNorm ..).trans (mul_le_mul_of_nonneg_left
        (by unfold M₀; rw [i]; exact hy.bound hd ht) (norm_nonneg _))

end

open Carry

section

def velocity (g : Met) (a : ℝ) (e : Phase) (t : ℝ) :=
  tang (g (event g a e t)) (ray g a e t).2

def driftPar (g : Met) (a : ℝ) (e : Phase) (t : ℝ) :=
  connection g (event g a e t) (velocity g a e t)

variable {cap a t : Hy ℝ} {e : Hy Phase} {g : Hy Met}

lemma vel_size (h : Arena cap g) (j : Trip cap g a e t) :
    ‖velocity g a e t‖ ≲[mac] 1 :=
  tang_size (h j.finish).sound j.terminal.solid

lemma drift_cont (h : Arena cap g) (j : Trip cap g a e t) :
    Ev (ContinuousOn (driftPar g a e) (uIcc a t)) := by
  apply on_route
  intro u hu
  have k := j.sub hu
  have m := h k.finish
  filter_upwards [k.nz,k.deriv,m.sound.sliced,m.cd 1] with i n d s p
  have c : ContinuousAt (event g a e) u :=
    scene.continuous.continuousAt.comp (continuousAt_id.prodMk d.continuousAt)
  have G := p.continuousAt.comp c
  have inv := (contDiffAt_matrix_inv (k := 0) s.det_ne).continuousAt.comp (f := g ∘ event g a e) G
  have v : ContinuousAt (velocity g a e) u :=
    (cd_tang (n := 0) s n).continuousAt.comp
      (f := fun x => (g (event g a e x),(ray g a e x).2)) (G.prodMk d.continuousAt.snd)
  have θ := (p.fderiv_right (m := 0) (by simp)).continuousAt.comp c
  exact (lift.continuous.continuousAt.comp inv).clm_apply
    ((formLow.continuous.continuousAt.comp θ).clm_apply v)

lemma parallelODE [CurvatureAPI] (h : Arena cap g) (j : Trip cap g a e t) {v : Hy (ℝ → X)}
    (hv : Ev (carried g a e t v)) :
    Ev (LinearFlight a t (driftPar g a e) v) := by
  unfold LinearFlight
  apply around
  intro u hu
  filter_upwards [hu,hv,(h (j.stage hu)).metric] with i ustop f m
  rw [driftPar,Carry.apply (m.self_of_nhds.of_le (by decide))]
  exact f u ustop

lemma inv_size {G : Hy M} (h : Sound G) : ‖G⁻¹‖ ≲[mac] 1 :=
  (h.halo.allJetAt (fun _ s => contDiffAt_matrix_inv s.det_ne)).val

lemma bil_fee {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) (x : Hy E) (y : Hy F) :
    ‖B x y‖ ≲[mac] ‖x‖ * ‖y‖ := by vgrow []

lemma low_cost (θ : Hy (T)) (v : Hy X) : ‖formLow θ v‖ ≲[mac] ‖θ‖ * ‖v‖ := bil_fee formLow _ _
lemma lift_cost (G : Hy M) (A : Hy (End4)) : ‖lift G A‖ ≲[mac] ‖G‖ * ‖A‖ := bil_fee lift _ _

lemma drift_cost (h : Arena cap g) (j : Trip cap g a e t) :
    ‖driftPar g a e t‖ ≲[mac] ‖fderiv ℝ g (event g a e t)‖ := by
  unfold driftPar connection
  refine (lift_cost _ _).trans ?_
  ugrow [inv_size (h j.finish).sound,
      low_cost (fderiv ℝ g (event g a e t)) (velocity g a e t),vel_size h j]

lemma drift_station (h : Station cap g) (j : Trip cap g a e t) :
    ‖driftPar g a e t‖ ≲[mac] 1 :=
  (drift_cost h.arena j).trans (h.jet j.finish).fderiv.val

end

variable [Zoom] [Depth] [Early] [Slow] [Deep]

-- Fixed throughout

set_option linter.unusedSectionVars false

lemma bil_small {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) {x x' : Hy E} {y y' : Hy F}
    (a : ‖x-x'‖ ≺[poly] 1) (d : ‖y-y'‖ ≺[poly] 1)
    (h : ‖x‖ ≲[poly] 1) (k : ‖y'‖ ≲[poly] 1) :
    ‖B x y - B x' y'‖ ≺[poly] 1 := by
  refine Budget.StrictBound.vtrans (y := B x y') ?_ ?_
  · simp only [←map_sub]
    vgrow [d,h]
  · simp only [←sub_apply,←map_sub]
    vgrow [a,k]

variable {n : ℕ} {s : Hy Stock} {P : Hy Show}
    {a t : Hy ℝ} {x : Hy X} {p : Hy (V 3)} {e : Hy Phase}

/-- Grazing kills the lowered connection of the increment. -/
lemma Live.low_skim (h : Live n s P) (hx : Plain s P x) (hp : Solid p)
    (g : Skim poly r P.toCarton x p) :
    ‖formLow (fderiv ℝ P.diff x) (tang (P.bg x) p)‖ ≺[poly] 1 := by
  have fp : Footprint (P.D x) (P.e x) x x := by
    simp only [Footprint,sub_self,norm_zero]; tune [(h.size hx.stage.solid).tick]
  let v : Hy X := tang (P.bg x) p
  have k := (h.bg.arena hx.stage).sound
  have i : ‖fderiv ℝ P.diff x v‖ ≺[poly] 1 :=
    (g.transv ((tang_size k hp).mono (mac_subp.trans subp_poly))
      (filter_all _ => tang_null ¡k.sliced ¡hp.nz) fp).1
  have j : ‖formEdge (fderiv ℝ P.diff x) v‖ ≺[poly] 1 :=
    op_small fun _ hz => g.slot hz fp
  change ‖formLow (fderiv ℝ P.diff x) v‖ ≺[poly] 1
  simp only [low_formula]
  vgrow [i,j]

lemma Live.d_split (h : Live n s P) (hx : Stage s.d.cap x) :
    Ev (fderiv ℝ P.g x - fderiv ℝ P.bg x = fderiv ℝ P.diff x) := by
  filter_upwards [(h.arena hx).cd 1,(h.bg.arena hx).cd 1] with i m k
  exact (fderiv_sub (m.differentiableAt (by simp)) (k.differentiableAt (by simp))).symm

lemma Live.dg_day (h : Live n s P) (hx : Plain s P x)
    (m : Nominal s P x) :
    ‖fderiv ℝ P.g x‖ ≲[poly] 1 := by
  have e : Ev (‖fderiv ℝ P.g x‖ ≤ ‖fderiv ℝ P.diff x‖ + ‖fderiv ℝ P.bg x‖) :=
    (h.d_split hx.stage).mono fun i => i ▸ norm_le_norm_sub_add _ (fderiv ℝ P.bg x)
  tune [e,h.ddiff hx m,(h.bg.jet hx.stage).fderiv.val]

lemma Live.dg_night (h : Live n s P) (hx : Plain s P x)
    (m : ¬Nominal s P x) :
    ‖fderiv ℝ P.g x‖ ≲[far] r^(-0.001:ℝ) := by
  have e : Ev (‖fderiv ℝ P.g x‖ ≤ ‖fderiv ℝ P.diff x‖ + ‖fderiv ℝ P.bg x‖) :=
    (h.d_split hx.stage).mono fun i => i ▸ norm_le_norm_sub_add _ (fderiv ℝ P.bg x)
  tune [e,h.ddiff_rare hx m,(h.bg.jet hx.stage).fderiv.val]

variable [Geometry.Kernel.API]

lemma Live.par_near (h : Live n s P) (hx : Plain s P x) (hp : Solid p)
    (m : Nominal s P x) (k : Skim poly r P.toCarton x p)
    {y : Hy X} {q : Hy (V 3)}
    (dy : Nearby x y) (dq : ‖p-q‖ ≺[poly] 1) :
    ‖connection P.g x (tang (P.g x) p) -
      connection s.model y (tang (s.model y) q)‖ ≺[poly] 1 := by
  obtain ⟨I,f,j⟩ := h.patch hx
  have ax := (h.arena hx.stage).sound
  have hy := (j.move dy.vsymm).plain.stage
  have ay := (h.station.arena hy).sound
  have bg := j.bg_agree dy.vsymm
  have close := h.bg_near hx
  have mp := mac_subp.trans subp_poly
  have hq := hp.perturb (y := q) (by tune [dq.vsymm])
  have inv : ‖(P.g x)⁻¹ - (s.model y)⁻¹‖ ≺[poly] 1 :=
    halo_nudge (f := (·⁻¹)) mp ay.halo (close.vtrans bg.vsymm)
      (fun _ i => contDiffAt_matrix_inv i.det_ne)
  unfold connection
  refine bil_small _ inv ?_ ((inv_size ax).mono mp) ?_
  swap
  · tune [low_cost (fderiv ℝ s.model y) (tang (s.model y) q),
      (h.station.jet hy).fderiv.val,tang_size ay hq]
  have cost := h.dg_day hx m
  have cheap := (h.bg.jet hx.stage).fderiv.val
  refine Budget.StrictBound.vtrans
    (bil_small (x' := fderiv ℝ P.g x) _ (by simp; tune [])
      (tang_nudge mp j.bg hp close (by simp; tune [])) cost ((tang_size j.bg hp).mono mp)) ?_
  refine Budget.StrictBound.vtrans (y := formLow (fderiv ℝ P.bg x) (tang (P.bg x) p)) ?_ ?_
  · simp only [←sub_apply,←map_sub]
    exact tiny_eq ((h.d_split hx.stage).mono fun i => by rw [i]) (h.low_skim hx hp k)
  refine bil_small _ ?_ (tang_nudge mp ay hq bg.vsymm dq)
    (cheap.mono mp) ((tang_size ay hq).mono mp)
  refine Budget.StrictBound.vtrans (y := fderiv ℝ s.model x) ?_ ?_
  · have e : Ev (fderiv ℝ P.bg x - fderiv ℝ s.model x =
        fderiv ℝ (P.bg-s.model) x) := by
      filter_upwards [(h.bg.arena hx.stage).cd 1,(h.station.arena hx.stage).cd 1] with i m n
      exact (fderiv_sub (m.differentiableAt (by simp)) (n.differentiableAt (by simp))).symm
    exact tiny_eq e (by tune [(h.low hx.stage.solid).fderiv.val])
  · have l : ‖fderiv ℝ s.model y - fderiv ℝ s.model x‖ ≲[mac] 1 * ‖y-x‖ :=
      lip_bridge fun _ hz => (h.station.jet (j.chord dy.vsymm hz).plain.stage).fderiv
    refine Budget.StrictBound.vsymm ?_
    tune [l,dy.vsymm]

lemma Live.par_response (h : Live n s P)
    (fake : P.floor ≐[poly] 1) (j : Trip s.d.cap s.model a e t) :
    Responsive s P (event P.g a e t) (ray P.g a e t).2 1
      ‖driftPar P.g a e t - driftPar s.model a e t‖ := by
  have ⟨p,v⟩ := h.rawFake fake j
  have i := drift_cost h.arena p
  have k := drift_station h.station j
  have tri : Ev (‖driftPar P.g a e t - driftPar s.model a e t‖ ≤
      ‖driftPar P.g a e t‖ + ‖driftPar s.model a e t‖) :=
    .of_forall (norm_sub_le ..)
  have q : Plain s P (event P.g a e t) := ⟨p.finish,h.fake_size fake p.finish.solid⟩
  refine ⟨fun m => ?_,fun m => ?_,fun m g => ?_⟩
  · tune [tri,i,k,h.dg_day q m]
  · tune [tri,i,k,h.dg_night q m]
  have dy : Nearby (event P.g a e t) (event s.model a e t) := by
    simp only [Nearby,event,tx_dif]
    exact v.vfst
  exact h.par_near q p.terminal.solid m g dy v.vsnd

lemma Live.parallel [CurvatureAPI] (h : Live n s P)
    (fake : P.floor ≐[poly] 1) (j : Trip s.d.cap s.model a e t)
    {v w : Hy (ℝ → X)} (hv : Ev (carried P.g a e t v))
    (hw : Ev (carried s.model a e t w)) (i : Ev (v a = w a)) :
    Ev (dist (v t) (w t) ≤ b^1000000 * ‖v a‖) := by
  have p := (h.rawFake fake j).1
  have spray := h.spray p (fun _ u => ⟨p.stage u,h.fake_size fake (p.stage u).solid⟩)
  let c : Hy (ℝ → End4) := driftPar P.g a e
  let d : Hy (ℝ → End4) := driftPar s.model a e
  have cm : Ev (ContinuousOn c (uIcc a t)) := drift_cont h.arena p
  have dm : Ev (ContinuousOn d (uIcc a t)) := drift_cont h.station.arena j
  have df : Dust poly 1 a t (fun u => ‖c u - d u‖) :=
    spray.negligible (.of_forall one_pos)
      (filter_all _ => Rate.norm ((¡cm).sub ¡dm))
      (fun _ u => h.par_response fake (j.sub u))
  have dmBill : Bill mac 1 a t (fun u => ‖d u‖) :=
    Bill.of_const (dm.mono Rate.norm) (by simpa only [mul_one] using j.length)
      (fun _ u => drift_station h.station (j.sub u))
  have dfBill : Bill mac 1 a t (fun u => ‖c u - d u‖) :=
    ⟨df.rate,by tune [df.bound]⟩
  have cmBill : Bill mac 1 a t (fun u => ‖c u‖) := by
    refine (dfBill.add dmBill).of_bound (cm.mono Rate.norm) (fun u _ => ?_)
    have r : Ev (‖c u‖ ≤ ‖c u - d u‖ + ‖d u‖) := .of_forall (norm_le_norm_sub_add ..)
    ugrow [r]
  have z : Ev (Real.exp (charge a t (fun u => ‖c u‖)) *
        Real.exp (charge a t (fun u => ‖d u‖)) *
        charge a t (fun u => ‖c u - d u‖) ≤ b^1000000) := by
    tune [mac_exp cmBill.bound,mac_exp dmBill.bound,df.bound]
  simp only [dist_eq_norm]
  exact filter_all _ =>
    (flight_difference ¡(parallelODE h.arena p hv) ¡(parallelODE h.station.arena j hw)
      ¡cm ¡dm ¡i).trans (mul_le_mul_of_nonneg_right ¡z (norm_nonneg _))

/-! ## Echo and fiber bounds -/

section
omit [Zoom] [Depth] [Early] [Slow] [Deep] [Geometry.Kernel.API]
open ContinuousLinearMap SmoothBranching.Geometry.Kernel
variable {c : Corr} {z : X} {q : V 3}

lemma d_dir (h : c.Regular 1 z) (hq : q ≠ 0) :
    fderiv ℝ (c.fwd z) q = fderiv ℝ (c.fwd z) (dir q) := by
  let a := (rad q)⁻¹
  have i : 0 < a := inv_pos.mpr (rad_pos_iff.mpr hq)
  have j := ((h.d_vert (smul_ne_zero i.ne' hq)).hasFDerivAt).comp q
    ((hasFDerivAt_id q).const_smul a)
  rw [show c.fwd z ∘ (fun x => a • x) = fun x => a • c.fwd z x from
    funext (h.fiber.smul i.le)] at j
  apply DFunLike.ext; intro v
  have e := DFunLike.congr_fun (((h.d_vert hq).hasFDerivAt.const_smul a).unique j) v
  simpa [comp_apply,smul_apply,i.ne'] using! e

lemma d_bwd (h : c.Regular 1 z) (hq : q ≠ 0) :
    fderiv ℝ (c.bwd z) q - .id ℝ _ = vertical c (z,dir q) := by
  have p : dir q ≠ 0 := smul_ne_zero (inv_pos.mpr (rad_pos_iff.mpr hq)).ne' hq
  change fderiv ℝ (c.symm.fwd z) q - _ =
    fderiv ℝ (c.symm.fwd z - _root_.id) (dir q)
  rw [fderiv_sub (h.symm.d_vert p) differentiableAt_id,fderiv_id,d_dir h.symm hq]

lemma d_fwd (h : c.Regular 1 z) (hq : q ≠ 0) :
    ‖fderiv ℝ (c.fwd z) q - .id ℝ _‖ ≤
      ‖vertical c (z,dir (c.fwd z q))‖ * (‖fderiv ℝ (c.fwd z) q - .id ℝ _‖ + 1) := by
  have k := (h.symm.d_vert (h.fiber.ne hq)).hasFDerivAt.comp q (h.d_vert hq).hasFDerivAt
  rw [show c.symm.fwd z ∘ c.fwd z = _root_.id from funext h.fiber.left] at k
  rw [←d_bwd h (h.fiber.ne hq)]
  let L := fderiv ℝ (c.fwd z) q
  have i : (fderiv ℝ (c.bwd z) (c.fwd z q)) ∘L L = .id ℝ _ :=
    k.unique (hasFDerivAt_id q)
  calc
    _ = ‖(fderiv ℝ (c.bwd z) (c.fwd z q) - .id ℝ _) ∘L L‖ := by
      rw [sub_comp,i,id_comp]
      exact norm_sub_rev ..
    _ ≤ _ := (opNorm_comp_le ..).trans (mul_le_mul_of_nonneg_left
      ((norm_le_norm_sub_add L (.id ℝ _)).trans (add_le_add le_rfl norm_id_le)) (norm_nonneg _))

end

lemma Live.vert_bwd (h : Live n s P) (hx : Stage s.d.cap x) (hp : Ev (p ≠ 0)) :
    ‖fderiv ℝ (P.c.bwd x) p - .id ℝ _‖ ≲[subp] fall r b (P.D x) :=
  (Budget.Bound.of_ev_eq (filter_all _ =>
    congrArg norm (d_bwd ¡((h.seat hx).reg_one) ¡hp))).trans
    (h.vertical hx (Solid.direction hp))

lemma Live.vert_fwd (h : Live n s P) (hx : Stage s.d.cap x) (hp : Ev (p ≠ 0)) :
    ‖fderiv ℝ (P.c.fwd x) p - .id ℝ _‖ ≲[subp] fall r b (P.D x) := by
  have i := (h.seat hx).reg_one
  have q : Ev (P.c.fwd x p ≠ 0) := filter_all _ => (¡i).fiber.ne ¡hp
  have m := (i.and hp).mono fun ⟨i,p⟩ => d_fwd i p
  tune [m,h.vertical hx (Solid.direction q),fall_tick (h.size hx.solid)]

def Wins (c : Corr) (b : ℝ) (z : X) (p : V 3) :=
  dist (c.fwd z p) p ≤ b^1000000 * ‖p‖ ∧ dist (fderiv ℝ (c.fwd z) p) (.id ℝ _) ≤ b^1000000

lemma wins {c : Corr} {b : ℝ} {z : X} {p : V 3} (h : c.Regular 1 z) (hp : p ≠ 0)
    (m : ‖fderiv ℝ (c.fwd z) p - .id ℝ _‖ ≤ b^1000000) : Wins c b z p := by
  simp only [Wins,dist_eq_norm]
  refine ⟨?_,m⟩
  rw [←h.vert_radial hp]
  exact (fderiv ℝ (c.fwd z) p - ContinuousLinearMap.id ℝ _).le_of_opNorm_le m p

def FineFiber (c : Corr) (J : ℕ) (b : ℝ) (z : X) :=
  c.Regular J z ∧ ∀ p : V 3, p ≠ 0 → Wins c b z p

lemma Live.fiber (h : Live n s P) (fake : P.floor ≐[poly] 1) (hx : Stage s.d.cap x)
    (J : ℕ) : Ev (FineFiber P.c J b x) := by
  apply ((h.seat hx).reg J).and
  apply ev_forall.mpr; intro p
  apply ev_imp.mpr; intro hp
  have i := h.vert_fwd hx hp
  have m : Ev (‖fderiv ℝ (P.c.fwd x) p - .id ℝ _‖ ≤ b^1000000) := by
    tune [i,h.fakeFall fake hx.solid]
  exact filter_all _ => wins ¡((h.seat hx).reg_one) ¡hp ¡m

lemma FineFiber.echo {c : Corr} {J q : ℕ} {b : ℝ} {z : X} {j : ℤ}
    (h : FineFiber c J b (dy (j*q) z)) (e : Echo q c.fwd ∧ Echo q c.bwd) :
    FineFiber c J b z := by
  constructor
  · apply (h.1.over (.of_forall (fun _ => (contDiff_dy _).contDiffAt))).congr
    exact .of_forall fun _ => ⟨e.1.int_mul _ _,e.2.int_mul _ _⟩
  · have i := h.2
    simpa only [Wins,e.1.int_mul] using i

lemma Live.echo_fiber (h : Live n s P) (fake : P.floor ≐[poly] 1)
    (ec : Ev (Echo s.d.period P.c.fwd ∧ Echo s.d.period P.c.bwd))
    {B : Hy ℝ} (w : Width B) (hx : Ev (x ∈ Flight.work (s.d.cap - B⁻¹)))
    (J : ℕ) : Ev (FineFiber P.c J b x) := by
  obtain ⟨j,k⟩ := h.representative (hx.mono (·.1))
  have m : Ev (B⁻¹ ≤ s.d.cap - lat (dy (j*s.d.period) x)) :=
    hx.mono fun d => by rw [lat_dy]; exact le_sub_comm.mp d.2
  have i : Ev (0 < s.d.cap - lat (dy (j*s.d.period) x)) := by ugrow [m,w.one]
  exact filter_all _ =>
    (¡(h.fiber fake ⟨k,i.mono sub_pos.mp,by ugrow [m,w.one,w.size]⟩ J)).echo ¡ec

namespace Basis

variable (h : Basis n s)
include h

lemma fake_echo : Ev (Echo s.d.period s.fake) := by
  have i : Ev (Echo s.d.period s.F) := by
    filter_upwards [h.fake,h.sharp.echo,h.placed.echo,h.carve.echo] with i m k e c
    have p : Echo s.d.period (s.sharp + s.mask • (s.G-s.sharp)) := by
      intro x
      simp only [Pi.add_apply,Pi.smul_apply',Pi.sub_apply,k _,c _,e _]
    exact p.congr fun _ hx => (m hx).symm
  filter_upwards [i,h.perturb.echo] with i e k x
  simp only [Stock.fake,met,Pi.add_apply,e _,k _]

lemma correction_echo :
    Ev (Echo s.d.period (s.showFake r dial).c.fwd ∧ Echo s.d.period (s.showFake r dial).c.bwd) :=
  filter_all _ => carton_echo _ _ _ _ ((¡h.sharp.echo).post mat) ¡h.fake_echo

lemma floor_size : (s.showFake r dial).floor ≐[poly] 1 := h.carve.ord

lemma corrected {B : Hy ℝ} (w : Width B) (J : ℕ) :
    Ev (∃ c, Corrected J B b s.d (s.F + s.p) c) := by
  let P : Hy Show := s.showFake r dial
  have i : Ev (∀ z ∈ Flight.work (s.d.cap - B⁻¹), FineFiber P.c J b z) :=
    ev_forall.mpr (fun z => ev_imp.mpr (fun m =>
      h.doFake.echo_fiber h.floor_size h.correction_echo w m J))
  have g : Ev (∀ a e t, rad e.2 ∈ Icc B⁻¹ B →
      Through s.model (window s.d B) a e t →
      CLives P.g P.c a e t ∧
      dist (cRay P.g P.c a e t) (s.ref a e t) ≤ b ^ 1000000 ∧
      First (b ^ 1000000) (pcRay P.g P.c) (pRay s.model) a e t ∧
      ((∀ u ∈ uIcc a t, clear s.d B⁻¹ (event s.model a e u)) →
        First (b^(0.1:ℝ)) (cRay P.g P.c) s.ref a e t)) := by
    apply ev_forall.mpr; intro a
    apply ev_forall.mpr; intro e
    apply ev_forall.mpr; intro t
    apply ev_imp.mpr; intro he
    exact ev_imp.mpr (fun p => h.doFake.corrected h.floor_size (h.station.of_window w he p) w)
  exact filter_all _ => ⟨P.c,¡h.correction_echo,fun z hz => ((¡i) z hz).1,
    fun z hz => ((¡i) z hz).2,¡g⟩

lemma fake_metric :
    Ev (∀ z ∈ Cyl.X, dist (s.fake z) (s.model z) ≤ b ^ 1000000) := by
  apply ev_forall.mpr; intro z
  apply ev_imp.mpr; intro hz
  obtain ⟨j,hj⟩ := h.representative hz
  have i : Ev (dist ((s.showFake r dial).g (dy (j*s.d.period) z))
      (s.model (dy (j*s.d.period) z)) ≤ b ^ 1000000) := by
    simp only [dist_eq_norm]
    tune [h.doFake.metric hj,h.doFake.fakeFall h.floor_size hj]
  have e : Ev (Echo s.d.period s.model) := h.g.echo.mono (·.post mat)
  filter_upwards [h.fake_echo,e,i] with k f g i
  change dist (s.fake _) _ ≤ _ at i
  rwa [f.int_mul,g.int_mul] at i

lemma unpunctured_eq : Ev (EqOn (s.F+s.p) (s.G+s.p) (unpunctured n b s.d)) := by
  filter_upwards [h.fake,h.carve.outside] with i m k x hx
  simp [m hx.1,k x hx]

lemma power [CurvatureAPI] {B : Hy ℝ} (w : Width B) (J : ℕ)
    (edge : ∀ l : Hy Leg, Ev (l.Test B b r s.d s.H) →
      Ev (∃ E, l.Sol J B b r s.model s.actual E)) :
    Ev (Power J n B b r s.d (s.G+s.p) (s.F+s.p) s.H) := by
  have sol : Ev (∀ l : Leg, l.Test B b r s.d s.H →
      ∃ E, l.Sol J B b r s.model s.actual E) := ev_forall.mpr (fun l => ev_imp.mpr (edge l))
  have g : Ev (∀ a e t, rad e.2 ∈ Icc B⁻¹ B →
      Through s.model (window s.d B) a e t →
      (Through s.fake Cyl.X a e t ∧ dist (ray s.fake a e t) (s.ref a e t) ≤ b ^ 1000000) ∧
      (∀ v w, carried s.fake a e t v → carried s.model a e t w →
        v a = w a → dist (v t) (w t) ≤ b ^ 1000000 * ‖v a‖)) := by
    apply ev_forall.mpr; intro a
    apply ev_forall.mpr; intro e
    apply ev_forall.mpr; intro t
    apply ev_imp.mpr; intro he
    apply ev_imp.mpr; intro hj
    have j := h.station.of_window w he hj
    obtain ⟨p,k⟩ := h.doFake.rawFake h.floor_size j
    refine (p.through.and ?_).and ?_
    · change ‖ray s.fake a e t - _‖ ≺[poly] 1 at k
      simp only [dist_eq_norm]; tune [k]
    · apply ev_forall.mpr; intro v
      apply ev_forall.mpr; intro u
      apply ev_imp.mpr; intro hv
      exact ev_imp.mpr fun hw => ev_imp.mpr (h.doFake.parallel h.floor_size j hv hw)
  have u : Ev (∀ a e t, rad e.2 ∈ Icc B⁻¹ B →
      Through s.actual (window s.d B) a e t →
      ((∀ v ∈ uIcc a t, clear s.d (r / b ^ 90000000) (event s.actual a e v)) →
        Through s.model Cyl.X a e t ∧ dist (ray s.actual a e t) (s.ref a e t) ≤ b ^ 100000) ∧
      (|t-a| ≤ r / b^100000000 → dist (ray s.actual a e t) e ≤ b^(0.1:ℝ))) := by
    apply ev_forall.mpr; intro a
    apply ev_forall.mpr; intro e
    apply ev_forall.mpr; intro t
    apply ev_imp.mpr; intro he
    apply ev_imp.mpr; intro hj
    have j := Trail.of_window w hj
    exact Ev.and (ev_imp.mpr (h.doActual.outer j (w.solid he)))
      (ev_imp.mpr fun hl => h.doActual.short j (w.solid he) (by tune [hl]))
  exact filter_all _ => ⟨¡h.unpunctured_eq,¡h.fake_metric,fun x y z p q => ((¡g) x y z p q).1,
    fun x y z p q => ((¡g) x y z p q).2,¡(h.corrected w J),
    fun x y z p q => ((¡u) x y z p q).1,
    fun x y z p q => ((¡u) x y z p q).2,¡sol⟩

end Basis

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.Strong
