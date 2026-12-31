module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.CoreFare
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop

/-!
# Ray cone coordinates and mask

Use the exact ray construction on the cone, blending to the normal chart
near the center off the cone.
-/

set_option autoImplicit false

@[expose] public section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig
open SmoothBranching.Ultra SmoothBranching.Cyl SmoothBranching.Rig.Pulse Matrix Set Filter
open scoped Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

noncomputable section

open SmoothBranching.Rig.Zoom Bench SmoothBranching.Bichar Branching.Rig.Flight SmoothBranching.Rig.Flight

def route (k : Half) (z : V 4) : Ticket :=
  (s k z,bearing k z,ρ z)

def embark (k : Half) (t : Ticket) := put k t.1 t.2.2 t.2.1

variable (k : Half) {z : V 4}

lemma route_cd {n} (hz : 0 < ρ z) : ContDiffAt ℝ n (route k) z :=
  (smooth_s k hz).prodMk ((smooth_bearing k hz).prodMk (smooth_ρ hz))
lemma route_diff (hz : 0 < ρ z) : DifferentiableAt ℝ (route k) z :=
  (route_cd (n:=1) k hz).differentiableAt (by simp)

lemma route_lower (hz : 0 < ρ z) (u : V 4) (d : DifferentiableAt ℝ (embark k) (route k z)) :
    fderiv ℝ (embark k) (route k z) (fderiv ℝ (route k) z u) = u := by
  have e : (fun y => embark k (route k y)) = id := funext (put_s k)
  rw [← ((HasTan.of_diff (route_diff k hz)).comp (.of_diff d)).eq,e,fderiv_id]
  rfl

lemma route_s (hz : 0 < ρ z) (u : V 4) :
    (fderiv ℝ (route k) z u).1 = tx 1 (-bearing k z) ⬝ᵥ u :=
  ((HasTan.of_diff (route_diff k hz)).fst.eq.symm).trans (fderiv_s k hz u)

lemma route_tangent (hz : 0 < ρ z) (u : V 4) :
    bearing k z ⬝ᵥ (fderiv ℝ (route k) z u).2.1 = 0 := by
  have b : HasTan z u (bearing k) (fderiv ℝ (route k) z u).2.1 :=
    (HasTan.of_diff (route_diff k hz)).snd.fst
  have e : (fun y => bearing k y ⬝ᵥ bearing k y) =ᶠ[𝓝 z] fun _ => (1:ℝ) := by
    filter_upwards [continuous_ρ.continuousAt.eventually_const_lt hz] with _ n
    rw [← rad_sq,rad_bearing k n,one_pow]
  have f := (b.dot b).eq
  rw [e.fderiv_eq,fderiv_const_apply,_root_.zero_apply,dotProduct_comm _ (bearing k z)] at f
  linarith only [f]

lemma route_ray (hz : 0 < ρ z) :
    fderiv ℝ (route k) z (tx 1 (bearing k z)) = (0,0,k.sign) := by
  let w := bearing k z
  have u := rad_bearing k hz
  have e : ((route k) ∘ fun a => put k (s k z) a w) =ᶠ[𝓝 (ρ z)] fun a => (s k z,w,a) := by
    filter_upwards [lt_mem_nhds hz] with _ p
    rw [Function.comp_apply,route,s_put p.le u,bearing_put p u,ρ_put p.le u]
  have d : HasFDerivAt (route k) (fderiv ℝ (route k) z) (put k (s k z) (ρ z) w) := by
    rw [put_s]; exact (route_diff k hz).hasFDerivAt
  have g := d.comp_hasDerivAt (f:=fun a => put k (s k z) a w) _ (deriv_put_ρ ..)
  have i := g.unique (((hasDerivAt_const ..).prodMk ((hasDerivAt_const ..).prodMk
    (hasDerivAt_id' _))).congr_of_eventuallyEq e)
  cases k <;> simp [w,Half.sign] at i ⊢
  · rw [neg_eq_iff_eq_neg.mp i]
    simp
  · exact i

def points (r : ℝ) (k : Half) (z : V 4) :=
  k.sign * z 0 * ρ z / (R r z)^2

def mask (r : ℝ) (k : Half) (z : V 4) :=
  Real.smoothTransition (32 * points r k z - 1)

def eye (r : ℝ) (k : Half) (z : V 4) := 1/32 ≤ points r k z

namespace eye

variable {r : ℝ} {k} (p : 0 < r)
include p

lemma blind (e : ¬eye r k z) : mask r k =ᶠ[𝓝 z] fun _ => 0 := by
  have c : ContinuousAt (points r k) z :=
    ((continuousAt_const.mul (continuous_apply _).continuousAt).mul
      continuous_ρ.continuousAt).div
      (((continuous_soft _).comp continuous_rad).continuousAt.pow 2)
      (pow_ne_zero _ (R_pos p _).ne')
  filter_upwards [c.eventually_lt_const (lt_of_not_ge e)] with _ l
  exact Real.smoothTransition.zero_of_nonpos (by linarith only [l])

omit p in
lemma blind_zero : ¬eye r k 0 := by simp [eye,points]

lemma sees (e : eye r k z) :
    0 < k.sign * z 0 ∧ 0 < ρ z ∧ R r z ≤ 32 * ρ z := by
  have s := R_pos p z
  have b := (le_div_iff₀ (sq_pos_of_pos s)).mp e
  have n := ρ_nonneg z
  have u : k.sign * z 0 ≤ R r z :=
    (le_abs_self _).trans (by
      rw [abs_mul,sign_abs,one_mul]; exact (time_le_rad z).trans (rad_le_R ..))
  have t : R r z ≤ 32 * ρ z := by
    apply le_of_mul_le_mul_left _ s
    linarith only [b,mul_le_mul_of_nonneg_right u n]
  have g : 0 < ρ z := by linarith only [s,t]
  exact ⟨pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) b) n,g,t⟩

lemma op (e : eye r k z) : ¬eye r k.op z := by
  intro g
  have i := time_unique (e.sees p).1 (g.sees p).1.le
  cases k <;> nomatch i

lemma cone (c : OnCone k r z) : eye r k z ∧ mask r k z = 1 := by
  have s := R_pos p z
  have v : 3/4 * ρ z ≤ k.sign * z 0 := by
    have n := c.narrow
    cases k <;> simp only [Pulse.s,Half.sign] at n ⊢ <;> grind
  have x : 1/16 ≤ points r k z := by
    apply (le_div_iff₀ (sq_pos_of_pos s)).mpr
    nlinarith only [c.radial,s,c.pos,v]
  exact ⟨le_trans (by norm_num) x,Real.smoothTransition.one_of_one_le (by linarith only [x])⟩

end eye

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
def blend (r : ℝ) (f : Half → V 4 → E) (z : V 4) :=
  (mask r .past z) • f .past z + (mask r .future z) • f .future z

variable {k} {r : ℝ} (p : 0 < r)
include p

lemma blend_off (e : ∀ k, ¬eye r k z) :
    ∀ᶠ y in 𝓝 z, ∀ f : Half → V 4 → E, blend r f y = 0 := by
  filter_upwards [eye.blind p (e .past), eye.blind p (e .future)] with _ a b f
  rw [blend,a,b,zero_smul,zero_smul,add_zero]

lemma blend_on (e : eye r k z) :
    ∀ᶠ y in 𝓝 z, ∀ f : Half → V 4 → E, blend r f y = (mask r k y) • f k y := by
  filter_upwards [eye.blind p (e.op p)] with _ h f
  cases k <;> simp only [Half.op] at h <;> simp [blend,h]

lemma blend_cone (c : OnCone k r z) (f : Half → V 4 → E) :
    blend r f z = f k z := by
  obtain ⟨e,v⟩ := eye.cone p c
  rw [(blend_on p e).self_of_nhds f,v,one_smul]

lemma blend_bearing : rad (blend r bearing z) ≤ 1 := by
  by_cases h : ∃ k, eye r k z
  · obtain ⟨k,e⟩ := h
    rw [(blend_on p e).self_of_nhds _,rad_smul,rad_bearing k (e.sees p).2.1,
      mul_one,mask,abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · rw [(blend_off p (not_exists.mp h)).self_of_nhds _,rad_zero]
    exact zero_le_one
end

namespace Desk

variable (D : Desk)

def full (k : Half) (z : V 4) := D.eventOn k (route k z)

def ψ (z : V 4) := D.N z + blend D.r (fun k y => D.full k y - D.N y) z

lemma cone (p : 0 < D.r) {k} (c : OnCone k D.r z) : D.ψ z = D.full k z := by
  rw [ψ,blend_cone p c,add_sub_cancel]

lemma off_zero (p : 0 < D.r) : D.ψ =ᶠ[𝓝 0] D.N := by
  filter_upwards [blend_off (E:=V 4) p (fun _ => eye.blind_zero)] with _ e
  rw [ψ,e,add_zero]
end Desk

section
open scoped Vec
variable (b : Budget) {r : Hy ℝ} {k : Hy Half} {z : Hy (V 4)} (p : Ev (0 < r))
include p

lemma mask_reg (e : Ev (eye r k z)) :
    Pulse.Reg b r 1 (mask r k) z ∧ Pulse.Reg b r 1 (bearing k) z := by
  let T : Hy (V 4 → V 4) := (disk (R r z) z).go
  have t : Ev (T 0 = z) := .of_forall (by simp [T,disk])
  have s := t.mono fun h => congrArg (R r) h
  have a : AllJetAt b (R r z) T 0 := reg_id b p z
  have v : AllJetAt b (R r z) (fun y => R r (T y)) 0 := reg_R b p z
  have spj : AllJetAt b (R r z) (fun y => sp (T y)) 0 := by rijet [a]
  have u := (p.and e).mono fun g => g.2.sees g.1
  have l : Ev (0 < ρ (T 0)) ∧ ρ (T 0) ≐[b] R r z := by
    rigrow [u,t.mono (congrArg ρ),(show Ev (ρ z ≤ R r z) from .of_forall (ρ_le_R ..))]
  unfold ρ at l
  have d := jet_dir spj l.1 l.2.2
  have m : AllJetAt b 1 (fun y => 32*points r k (T y)-1) 0 := by
    unfold points Pulse.ρ
    rijet [jet_rad spj l.1 l.2.2,v,a,l,s,u,sign_unit k]
  exact ⟨m.comp_left (trans_jet _ _), (show AllJetAt b 1 (fun y => bearing k (T y)) 0 from
    by unfold bearing; rijet [d,sign_unit k])⟩

lemma blend_reg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Hy ℝ} {f : Hy (Half → V 4 → E)}
    (h : ∀ k : Hy Half, Ev (eye r k z) → Pulse.Reg b r A (f k) z) :
    Pulse.Reg b r A (blend r f) z := by
  have j (k : Hy Half) : Pulse.Reg b r A (fun y => mask r k y • f k y) z := by
    by_cases e : Ev (eye r k z)
    · unfold Pulse.Reg RoundAt Seen
      rijet [(mask_reg b p e).1.jet,(h k e).jet]
    · have g : Pulse.Reg b r A (fun _ => (0:E)) z := by unfold Pulse.Reg RoundAt Seen; rijet []
      refine g.congr ?_
      exact (p.and (ev_not.mpr e)).mono fun h =>
        (eye.blind h.1 h.2).mono fun _ q => by dsimp; rw [q,zero_smul]
  unfold blend Pulse.Reg RoundAt Seen
  rijet [(j .past).jet,(j .future).jet]

lemma axis_reg :
    Pulse.Reg b r 1 (blend r bearing) z :=
  blend_reg b p (fun _ e => (mask_reg b p e).2)

lemma route_reg (e : Ev (OnCone k r z)) (l : R r z ≲[b] 1) :
    Pulse.Reg b r 1 (route k) z := by
  unfold route Pulse.Reg RoundAt Seen
  rijet [(reg_s b p e).jet,(reg_bearing b p e).jet,(reg_ρ b p e).jet,l]

end

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop
