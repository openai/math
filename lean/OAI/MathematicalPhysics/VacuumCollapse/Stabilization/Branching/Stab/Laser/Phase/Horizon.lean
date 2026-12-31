module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Solver
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Engine.Pulse
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase

/-!
# Closing the phase-shift parametrix

Combine the low transport bounds with Pulse's angular gain, estimate
the defect of our oscillatory fixup and assemble `Theory`.
-/

set_option autoImplicit false

noncomputable section

section
namespace Engine
open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.TensorLinear
  SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
open Filter Set Branching.WJ SmoothBranching.WJ SmoothBranching.Ultra

sb_fix_matrix

variable {ι : Type} [Fintype ι]

variable {s : Scale} {z : Zone} {δ : ℝ} {d : Hy (Engine ι)} {x : Hy Vt}
variable {f Y : Hy Rf} {a : Hy ℝ}

/-! ## Returning the parametrix correction

Here we use the transport equation once more, now for the cancellation
of the potential. See `Stow.cancel`.
-/

def fringe (b : Fin 4 → Matrix ι ι ℝ) (v : ι → ℝ) :=
  Matrix.of fun i => b i *ᵥ v

lemma fringe_cost (b : Hy (Fin 4 → Matrix ι ι ℝ)) (v : Hy (ι → ℝ)) :
    ‖fringe b v‖ ≲ ‖b‖ * ‖v‖ := by
  refine pi_bound (w := fringe b v) fun i => ?_
  have e : Ev (‖b i‖ ≤ ‖b‖) := .of_forall (norm_le_pi_norm ..)
  change ‖b i *ᵥ v‖ ≲ _
  mgrow [e]

section
variable {Y : Rf} {P : Coeff ι} {V : Field ι} {x : Vt}

lemma box_jcomm (A : M) (e : Aᵀ = A) (Y : Rf) (V : Field ι) (x : Vt) :
    boxJet A (jcomm (j2 Y x) (j1 V x)).2 =
      (A ⋈ he Y x) • V x + (2 : ℝ) • ((Matrix.of (grad V x))ᵀ *ᵥ (A *ᵥ grad Y x)) := by
  funext k
  simp only [boxJet,jcomm,j2,j1,he,Finset.sum_apply,Pi.smul_apply,Pi.add_apply,
    smul_eq_mul,Matrix.mulVec,dotProduct,Matrix.transpose_apply,Matrix.of_apply]
  tensor_linear unfolding [cross] [e]

lemma wc_strip (e : (P x).aᵀ = (P x).a) (c : ContDiffAt ℝ 2 Y x)
    (i : ContDiffAt ℝ 2 V x) :
    wc P (Y • V) x =
      -((((P x).a ⋈ he Y x) • V x +
        (2 : ℝ) • ((Matrix.of (grad V x))ᵀ *ᵥ ((P x).a *ᵥ grad Y x))) +
        (fringe (P x).b (V x))ᵀ *ᵥ grad Y x) +
      Y x • wc P V x := by
  rw [wc_smul P c i,LC.resid,box_jcomm _ e]
  congr 3
  funext k
  simp only [LC.lower,jcomm,j1,j2,Matrix.mulVec_zero,add_zero,
    Matrix.mulVec_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)

lemma grad_strip (c : ContDiffAt ℝ 2 Y x) (i : ContDiffAt ℝ 2 V x) :
    Matrix.of (grad (Y • V) x) = Matrix.vecMulVec (grad Y x) (V x) +
      Y x • Matrix.of (grad V x) := by
  ext j k
  exact congrFun (pd_smul (c.differentiableAt (by decide))
    (i.differentiableAt (by decide))) k

lemma cold_strip (c : ContDiffAt ℝ 2 Y x) (i : ContDiffAt ℝ 2 V x)
    (a : Y x = 0) (b : grad Y x = 0) : j1 (Y • V) x = 0 := by
  refine Prod.ext (by simp [j1,a]) ?_
  change Matrix.of (grad (Y • V) x) = (0 : Matrix (Fin 4) ι ℝ)
  simp [grad_strip c i,b,a]

end

section

variable (d : Engine ι)

def fixup (Y : Rf) : Field ι := Y • d.g.B

def flaw (K : ℝ) (Y : Rf) := defect K d.P d.g d.u (d.fixup Y)

/-- The scalar to cancel. -/
def beat (Y : Rf) (x : Vt) :=
  2 * (d.p x ⬝ᵥ (d.A x *ᵥ grad Y x)) + d.g.μ x ⬝ᵥ d.u x

def fast (K : ℝ) (x : Vt) := K • Matrix.vecMulVec (d.p x) (d.g.D x)

def slow (K : ℝ) (x : Vt) := Matrix.of (grad d.g.B x) - d.fast K x

lemma vec_mul {κ : Type} [Fintype κ] (a : ι → ℝ) (b c : κ → ℝ) :
    Matrix.vecMulVec a b *ᵥ c = (b ⬝ᵥ c) • a := by
  rw [Matrix.vecMulVec_mulVec]
  funext i; exact mul_comm ..

lemma flaw_eq (K : ℝ) {Y : Rf} {x : Vt} (e : (d.P x).aᵀ = (d.P x).a)
    (m : d.A x = (d.P x).a) (c : ContDiffAt ℝ 2 Y x) (i : ContDiffAt ℝ 2 d.g.B x) :
    d.flaw K Y x =
      Y x • wc d.P d.g.B x - ((d.A x ⋈ he Y x) • d.g.B x +
        (2 : ℝ) • ((d.slow K x)ᵀ *ᵥ (d.A x *ᵥ grad Y x)) +
        (fringe (d.P x).b (d.g.B x))ᵀ *ᵥ grad Y x) -
        (K * d.beat Y x) • d.g.D x := by
  rw [flaw,defect,fixup,wc_strip e c i,← m,beat,Glass.spike,Matrix.smul_mulVec,
      vec_mul,slow,Matrix.transpose_sub,Matrix.sub_mulVec,fast,Matrix.transpose_smul,
      Matrix.smul_mulVec,Matrix.transpose_vecMulVec,vec_mul]
  funext k
  simp only [Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
  ring

end

variable {U : Hy (Field ι)}

lemma Stow.cancel (k : Stow s z δ d false (d.source U) Y x a)
    (p : Ev (d.g.r x ≤ 1)) (b : ‖U x - d.u x‖ ≲ s.K⁻¹ * a) :
    d.beat Y x ≲ H s ^ 134 * s.K⁻¹ * a := by
  have i : Deep d x := p.mono fun j => j.trans_lt (by norm_num)
  have l := k.live i
  have e : Ev (d.beat Y x =
      2 * (d.p x ⬝ᵥ ((d.A x - d.G x) *ᵥ grad Y x)) -
        d.g.μ x ⬝ᵥ (U x - d.u x)) := by
    filter_upwards [p,k.core i,l.p_mass,k.driven,k.burns U i] with _ p c m j r
    have v : d.p x ⬝ᵥ (d.G x *ᵥ grad Y x) =
        grad Y x ⬝ᵥ (d.G x *ᵥ d.p x) := by
      tensor_linear [show (d.G x)ᵀ = d.G x from tune_symm ..]
    have h := j.move
    rw [adv,c,stop_zero _ _ p,zero_mul,sub_zero] at h
    rw [beat,Matrix.sub_mulVec,dotProduct_sub,dotProduct_sub,v,m,
        dotProduct_smul,smul_eq_mul,grad_dot,h,← r]
    ring
  mgrow [e,l.p_bound,l.close,k.gradY,b,l.mu_size,hLarge s]

structure PriceTag (s : Scale) (d : Hy (Engine ι)) (Y : Hy Rf) (x : Hy Vt)
    (a : Hy ℝ) : Prop where
  fix : ‖d.fixup Y x‖ ≺₀ 1 * a
  jet : ‖j1 (d.fixup Y) x‖ ≲ s.K * a
  flaw : ‖d.flaw s.K Y x‖ ≺₀ 1 * a

lemma Stow.box_bound (k : Stow s z δ d false f Y x a)
    (p : Deep d x) (one : Ev (d.taper z x = 1))
    (g : d.taper z x * d.Z Y x ^ 2 ≲ (H s ^ 383 * a)^2) :
    d.A x ⋈ he Y x ≲ H s ^ 383 * a := by
  have e := k.driven.mono fun _ => sub_cross (d.A x) (d.G x) (he Y x)
  unfold Z at g
  mgrow [e,g,one,(k.live p).close,k.hessY,hLarge s]

namespace Stow

variable (k : Stow s z δ d false (d.source U) Y x a) (p : Power s d.P d.g x)

include p

lemma slow_cost : ‖d.slow s.K x‖ ≲ small s := p.error

include k

lemma fast_cost : ‖d.fast s.K x‖ ≲ s.K * H s * small s := by
  rcases cut (d.g.r x) 1 with i|i
  · have l := k.live (i.mono fun b => b.trans_lt (by norm_num))
    unfold fast
    mgrow [l.p_bound,p.D]
  · unfold fast
    mgrow [(ev_imp.mp p.support i).right]

lemma fix_value : ‖d.fixup Y x‖ ≺₀ 1 * a := by
  change ‖Y x • d.g.B x‖ ≺₀ _
  vgrow [k.valY,p.B,hFacts s]

lemma fix_jet : ‖j1 (d.fixup Y) x‖ ≲ s.K * a := by
  have g : ‖grad (d.fixup Y) x‖ ≲ s.K * a := by
    have e : Ev (Matrix.of (grad (d.fixup Y) x) =
        Matrix.vecMulVec (grad Y x) (d.g.B x) +
          Y x • (d.slow s.K x + d.fast s.K x)) := by
      filter_upwards [k.driven,p.cd] with _ q c
      rw [slow,sub_add_cancel,fixup,grad_strip q.smooth c]
    mgrow [e,k.gradY,k.valY,p.B,slow_cost p,k.fast_cost p,hFacts s]
  unfold j1
  vgrow [g,k.fix_value p,hFacts s]

lemma price
    (m : Ev (d.A x = (d.P x).a)) (b : Substrate d.P x)
    (t : Ev (d.g.r x ≤ 2) → Ev (d.taper z x = 1))
    (v : d.taper z x * d.Z Y x ^ 2 ≲ (H s ^ 383 * a)^2)
    (g : ‖U x - d.u x‖ ≲ s.K⁻¹ * a) : PriceTag s d Y x a := by
  have h : (d.A x ⋈ he Y x) * ‖d.g.B x‖ ≺₀ a ∧
      s.K * d.beat Y x * ‖d.g.D x‖ ≺₀ a := by
    rcases cut (d.g.r x) 1 with i|i
    · have z := k.box_bound (i.mono fun q => q.trans_lt (by norm_num))
        (t (i.mono fun q => q.trans (by norm_num))) v
      ugrow [z,k.cancel i g,p.B,p.D,hFacts s]
    · have h := ev_imp.mp p.support i
      vgrow [h.left,h.right]
  refine ⟨k.fix_value p,k.fix_jet p,?_⟩
  have e := (((b.sound.good.and m).and k.driven).and p.cd).mono fun h =>
    flaw_eq d s.K h.1.1.1.1.isSymm h.1.1.2 h.1.2.smooth h.2
  mgrow [h,e,k.gradY,k.valY,p.B,p.wave,b.b,slow_cost p,
    k.lip.val,fringe_cost (d.P x).b (d.g.B x),hFacts s]

end Stow

lemma Ready.target {P : Hy Vt → Hy ℝ → Prop} (r : Ready s z δ d)
    (g : Often z d (fun x A => Ev (x ∈ d.T) → P x A)) :
    Major (MeasureTheory.volume.restrict d.T) P := by
  rw [Major.restrict_iff (r.compact.mono fun k => k.measurableSet)]
  have h := (Major.restrict_iff (.of_forall z.compact.measurableSet)).mp g
  majorize [h] with x A i hx
  exact i (filter_all _ => (¡r.sub) ¡hx) hx

namespace Flight

lemma free (j : Flight s z δ d false f Y)
    (h : Ev (x ∈ interior (d.cell z))) (v : Ev (d.σ x < 0)) :
    PriceTag s d Y x a := by
  have hx : Ev (x ∈ d.here z) := h.mono fun h => z.box_sub _ _ (interior_subset h)
  have z : Ev (d.fixup Y x = 0 ∧ j1 (d.fixup Y) x = 0 ∧ d.flaw s.K Y x = 0) := by
    filter_upwards [h,v,hx,(j.track hx).rim.cd,j.shift,j.ready.cold] with _ m l h c b r
    have e : d.fixup Y =ᶠ[𝓝 x] 0 := by
      filter_upwards [mem_interior_iff_mem_nhds.mp m,c.continuousAt.eventually (gt_mem_nhds l)]
        with y m l
      change Y y • d.g.B y = 0
      rw [b.off _ (z.box_sub _ _ m) l,zero_smul]
    refine ⟨e.eq_of_nhds,(j1_congr e).trans j1_zero,?_⟩
    rw [flaw,defect,r.off x h l,Matrix.mulVec_zero,wc_congr rfl e,wc_zero,sub_zero]
  exact ⟨by vgrow [z.left], by vgrow [z.right.left], by vgrow [z.right.right]⟩

variable (j : Flight s z δ d false (d.source U) Y)
include j

theorem tag (u : Soft s z d U) :
    Major (MeasureTheory.volume.restrict d.T)
      (fun x A => PriceTag s d Y x (amplitude d.ε x A)) := by
  apply j.ready.target
  majorize [j.low,j.gains,u.close.point,Major.ae (.of_forall z.ae)] with x A k v g h hx
  rcases cut 0 (d.σ x) with i|i
  · obtain ⟨m,b,p⟩ := j.ready.powered _ (hx.and i)
    exact k.price p m b (j.ready.one hx) v g
  · exact j.free h i

lemma cold : Ev (d.Cold d.T (d.fixup Y)) := by
  have t : Ev (∀ x ∈ d.T, x 0 = d.a → Y x = 0 ∧ grad Y x = 0) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun h => ev_imp.mpr fun b =>
      (j.init (filter_all _ => z.box_sub _ _ ((¡j.ready.sub) ¡h)) b).mono
        fun k => ⟨k.1,k.2.1⟩
  filter_upwards [t,j.shift,j.ready.carrier,j.ready.sub] with _ t q c r
  exact ⟨fun x h b => cold_strip (q.cd.contDiffAt.of_le (by decide))
      (c x h) (t x h b).1 (t x h b).2,
    fun x h l => by
      change Y x • d.g.B x = 0
      rw [q.off x (z.box_sub _ _ (r h)) l,zero_smul]⟩

lemma output (u : Soft s z d U) : Output s z d (d.fixup Y) where
  cd := filter_all _ => fun _ h =>
    ((¡j.shift).cd.contDiffAt.of_le (by decide)).smul ((¡j.ready.carrier) _ h)
  per := filter_all _ => fun t a x k =>
    congrArg₂ (· • ·) ((¡j.shift).per t a x k) (((¡j.ready.repeats) t).g.B a x k)
  cold := j.cold
  off := .of_forall fun x _ e => by
    change Y x • d.g.B x = 0; rw [e,smul_zero]
  small := Tiny.of_point ((j.tag u).mono fun _ _ h => h.fix)
  bill := Pay.of_point ((j.tag u).mono fun _ _ h => h.jet)
  error := Tiny.of_point ((j.tag u).mono fun _ _ h => h.flaw)

end Flight

theorem works : Works := by
  intro _ _ _ _ _ _ r
  obtain ⟨U,u⟩ := r.soften
  obtain ⟨Y,j⟩ := r.launch false (r.fueled u)
  exact ⟨_,j.output u⟩

end Engine
end

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

public theorem theory [Micro.TorAPI] [Micro.PhaseAPI] [Gate.StressAPI] : Theory where
  thicken := lit_thicken
  local_parametrix _ _ _ _ := local_of_amend Engine.works.amend
  long := model_long Engine.works.amend
  repair := Engine.works.repair

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Phase.theory

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase
