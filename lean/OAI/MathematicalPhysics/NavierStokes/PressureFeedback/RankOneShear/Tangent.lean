module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.Base

/-!
# Evolution and real slit comparison for tangent unknowns
-/

open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.RankOneShear

open Analysis.AsymptoticField Set Function
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix

variable [Scale]

open MovingDomain
open scoped CostScope MatRules VectorCost

/-! ## Vector potential identities -/

section

variable {I : Set 𝓡} {R A : ℝ}

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {f : Sheet3 X}

lemma dt_op [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] {s}
    {T : (AsymptoticVector3 → X) → AsymptoticVector3 → Y} (h : NearlyInternal.COp s T)
    (hf : Smooth I f) (hc : CompactThrough I f) {t} (ht : t ∈ I) :
    dt (fun t => T (f t)) t = T (dt f t) := by
  obtain ⟨_, ho, hs, hr, _, k⟩ := hf.common hc
  funext x
  rw [dt_dirDerivWithin, show dt f t = _ from funext (dt_dirDerivWithin f t)]
  exact h.dirDerivWithin_param ho hr k.uniform (hs ht) 1 x

end

/-- Vector Newton potential. -/
def potMap (u : AsymptoticVector3 → AsymptoticVector3) (x : AsymptoticVector3) :
    AsymptoticVector3 := fun i => NearlyInternal.cNewton (fun y => u y i) x

def pot (f : Field3) : Field3 := potMap ∘ f

variable [NearlyInternal.ColKernelTheory] {f : Field3}

private lemma potOp : NearlyInternal.COp 2 potMap :=
    NearlyInternal.COp.pi (fun i => NearlyInternal.cNewton_op.proj i)

lemma Smooth.pot (hf : Smooth I f) (hc : CompactThrough I f) : Smooth I (pot f) :=
  hf.op hc potOp

lemma jac_pot (hf : Smooth I f) (hc : Home I R f) {t} (ht : t ∈ I) (x i j) :
    jac (pot f) t x i j = NearlyInternal.cPDNewton j (fun y => f t y i) x := by
  have h := hf.slice ht
  have k := hc.compact ht
  have r := (potOp.reg h k).regAt (x := x) Filter.univ_mem
  exact (congrFun (jacobianWithin_row r.diff i) j).trans
    (congrFun (NearlyInternal.dirDerivWithin_cNewton (h.apply i) (k.apply i) j) x)

lemma trace_pot (hf : Smooth I f) (hc : Home I R f) {t} (ht : t ∈ I) (x) :
    (jac (pot f) t x).trace = NearlyInternal.cNewtonDiv (f t) x :=
  Finset.sum_congr rfl fun i _ => jac_pot hf hc ht x i i

lemma rot_pot (hf : Smooth I f) (hc : Home I R f) {t} (ht : t ∈ I) :
    rot (pot f) t = selfVel f t := by
  funext x i
  rw [rot_eq, axial_apply, jac_pot hf hc ht, jac_pot hf hc ht]
  fin_cases i <;> rfl

lemma zero_trace_pot (hf : Smooth I f) (hc : Home I R f) (hd : Sol I f)
    {t} (ht : t ∈ I) (x) : (jac (pot f) t x).trace = 0 := by
  rw [trace_pot hf hc ht, ← NearlyInternal.cNewton_cdiv (hf.slice ht) (hc.compact ht), hd ht,
    NearlyInternal.cNewton_op.zero]
  rfl

lemma Small.pot (ha : Small I f A) (hf : Smooth I f) (hc : Home I R f) (hr : 0 < R) :
    Small I (pot f) (R ^ 2 * A) := by
  intro t ht x
  rw [← Real.rpow_two]
  exact potOp.norm (hf.slice ht) hr (hc.ball ht) (ha ht) x (.inl (by norm_num))

lemma Small.jac_pot (ha : Small I f A) (hf : Smooth I f) (hc : Home I R f) (hr : 0 < R) :
    Small I (RankOneShear.jac (RankOneShear.pot f)) (R * A) := by
  intro t ht x
  have hz : 0 ≤ A := (norm_nonneg _).trans (ha ht x)
  refine (Matrix.norm_le_iff (mul_nonneg hr.le hz)).mpr fun i j => ?_
  rw [RankOneShear.jac_pot hf hc ht]
  exact ha.op1 hf hc hr ((NearlyInternal.cPDNewton_op j).proj i) ht x

end

/-! ## Eulerian impulse identity -/

section

namespace Stage
variable (z : Stage) (μ : 𝓡)

/-- Vorticity flux in curl form. -/
def flux : Field3 :=
  (fun t x => z.u t x ⨯₃ z.ω t x) - μ • rot z.ω

/-- Vorticity flux for the tangent. Both fluxes are compact
(despite the velocity tails) and give curl equations including the diffusion. -/
def tanFlux : Field3 :=
  (fun t x => z.u t x ⨯₃ z.η t x + z.v t x ⨯₃ z.ω t x) - μ • rot z.η

/-- Self-induced tangent velocity. -/
def r := selfVel z.η

lemma v_eq : z.v = z.h + z.r := rfl

/-- Scalar for the pressure correction. -/
def pressure : Sheet3 𝓡 :=
  fun t => NearlyInternal.cNewtonDiv (z.tanFlux μ t)

def head : Sheet3 𝓡 :=
  z.pressure μ + (fun t x => z.u t x ⬝ᵥ z.r t x)

end Stage

variable {I : Set 𝓡} {R : ℝ} {μ : 𝓡} {z : Stage}

lemma grad_dot {u v : Field3} (hu : Smooth I u) (hv : Smooth I v) {t} (ht : t ∈ I) (x) :
    grad (fun t x => u t x ⬝ᵥ v t x) t x =
      (jac u t x)ᵀ *ᵥ v t x + (jac v t x)ᵀ *ᵥ u t x :=
  funext fun i => ((hu.sliceAt ht x).dirDerivWithin_dotProduct
    (hv.sliceAt ht x) (asymptoticUnitVec i)).trans
    (congrArg (_ + ·) (dotProduct_comm ..))

private theorem home_tanFlux (hf : Home I R z.ω) (hg : Home I R z.η) (μ : 𝓡) :
    Home I R (z.tanFlux μ) :=
  ((Bi.cross.swap.home hg _).add (Bi.cross.swap.home hf _)).sub (hg.rot.scale μ)

private theorem curl_heat {f g : Field3} (hf : Smooth I f) (hg : Smooth I g) (hd : Sol I g)
    (μ : 𝓡) {t} (ht : t ∈ I) :
    rot (f - μ • rot g) t = rot f t + μ • clap univ (g t) := by
  rw [rot_sub hf (hg.rot.scale μ) ht, rot_scale, hd.rot_rot hg ht, smul_neg,
    sub_neg_eq_add]

namespace Evolves
variable (h : Evolves I R μ z)
include h

lemma flux_home : Home I R (z.flux μ) :=
  (Bi.cross.swap.home h.ω_home _).sub (h.ω_home.rot.scale μ)

lemma tanFlux_home : Home I R (z.tanFlux μ) := home_tanFlux h.ω_home h.η_home μ

lemma tanFlux_compact : CompactThrough I (z.tanFlux μ) := by
  obtain ⟨_, ho, hs, _, hf⟩ := h.ω_compact
  obtain ⟨_, hp, ht, _, hg⟩ := h.η_compact
  exact ⟨_, ho.inter hp, subset_inter hs ht, _,
    home_tanFlux ((hf.shrink inter_subset_left).mono (le_max_left ..))
      ((hg.shrink inter_subset_right).mono (le_max_right ..)) μ⟩

variable [NearlyInternal.ColKernelTheory]

lemma r_smooth : Smooth I z.r := h.η.selfVel h.η_compact

lemma rot_r {t} (ht : t ∈ I) : rot z.r t = z.η t :=
  curl_selfVel h.η h.η_home h.η_sol ht

lemma rot_rot_r {t} (ht : t ∈ I) : rot (rot z.r) t = rot z.η t :=
  congrArg (ccurl univ) (h.rot_r ht)

lemma flux : Smooth I (z.flux μ) :=
  (Bi.cross.smooth h.velocity.smooth h.ω).sub (h.ω.rot.scale μ)

lemma tanFlux : Smooth I (z.tanFlux μ) :=
  ((Bi.cross.smooth h.velocity.smooth h.η).add (Bi.cross.smooth h.tanVel.smooth h.ω)).sub
    (h.η.rot.scale μ)

lemma dt_ω {t} (ht : t ∈ I) : dt z.ω t = rot (z.flux μ) t :=
  (h.eqn ht).trans
    (curl_heat (Bi.cross.smooth h.velocity.smooth h.ω) h.ω h.ω_sol μ ht).symm

lemma dt_η {t} (ht : t ∈ I) : dt z.η t = rot (z.tanFlux μ) t :=
  (h.tangent ht).trans
    (curl_heat ((Bi.cross.smooth h.velocity.smooth h.η).add
      (Bi.cross.smooth h.tanVel.smooth h.ω)) h.η h.η_sol μ ht).symm

lemma pressure : Smooth I (z.pressure μ) :=
  h.tanFlux.op h.tanFlux_compact NearlyInternal.cNewtonDiv_op

lemma head : Smooth I (z.head μ) :=
  h.pressure.add (Bi.dot.smooth h.velocity.smooth h.r_smooth)

lemma dt_r {t} (ht : t ∈ I) :
    dt z.r t = z.tanFlux μ t + grad (z.pressure μ) t := by
  refine (dt_op NearlyInternal.cBs_op h.η h.η_compact ht).trans ?_
  rw [h.dt_η ht]
  exact NearlyInternal.cBs_ccurl (h.tanFlux.slice ht) (h.tanFlux_home.compact ht)

lemma grad_head {t} (ht : t ∈ I) (x) :
    grad (z.head μ) t x = grad (z.pressure μ) t x +
      ((jac z.u t x)ᵀ *ᵥ z.r t x + (jac z.r t x)ᵀ *ᵥ z.u t x) := by
  rw [← grad_dot h.velocity.smooth h.r_smooth ht]
  exact (h.pressure.sliceAt ht x).cgrad_add
    ((h.velocity.smooth.sliceAt ht x).dot (h.r_smooth.sliceAt ht x))

/-- Impulse identity, to be pulled back by the motion. -/
lemma impulse {t} (ht : t ∈ I) (x) :
    (jac z.u t x)ᵀ *ᵥ z.r t x + (dt z.r t x + dx (z.u t x) z.r t x) =
      grad (z.head μ) t x +
      (z.v t x ⨯₃ z.ω t x - μ • rot (rot z.r) t x) := by
  have e : z.u t x ⨯₃ z.η t x =
      (jac z.r t x)ᵀ *ᵥ z.u t x - jac z.r t x *ᵥ z.u t x := by
    rw [← h.rot_r ht, rot_eq, ← cross_anticomm, cross_axial, Matrix.sub_mulVec, neg_sub]
  rw [h.dt_r ht, h.grad_head ht, Stage.tanFlux, ← jac_apply, h.rot_rot_r ht]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, e]
  abel

end Evolves

end

/-! ## Tangent system in labels -/

section

variable {w : Window} {z b : Stage} {μ : 𝓡}

section Primitive

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]

def prim (f : Sheet3 X) : Sheet3 X :=
  fun s x => intervalIntegral 0 s (f · x)

lemma Smooth.prim {f : Sheet3 X} (h : Smooth slit f) : Smooth slit (prim f) :=
  .of_regularOn isOpen_slit
    (h.joint.intervalIntegral_first isOpen_slit isOpen_univ ordConnected_slit zero_mem_slit)

lemma dt_prim {f : Sheet3 X} (h : Smooth slit f) {s} (hs : s ∈ slit) :
    dt (prim f) s = f s :=
  funext fun x =>
    ((hasDerivWithinAt_intervalIntegral ordConnected_slit
      (h.timeReg x).ni zero_mem_slit hs).hasDerivAt
      (isOpen_slit.mem_nhds hs)).deriv

lemma prim_start (f : Sheet3 X) : prim f 0 = 0 := by
  funext x
  simp [prim]

lemma grad_dt [FiniteDimensional 𝓡 X] {f : Sheet3 X} {I}
    (h : Smooth I f) {t} (ht : t ∈ I) (x) :
    grad (dt f) t x = dt (grad f) t x := by
  funext i
  change dx _ _ _ _ = _
  rw [← h.dt_dx _ ht, dt_dirDerivWithin]
  exact ((h.grad.cdt ht x).apply i).eqn

end Primitive

lemma cgrad_comp {f : AsymptoticVector3 → 𝓡} {g : AsymptoticVector3 → AsymptoticVector3}
    {x} (h : RegularAt f (g x)) (k : RegularAt g x) :
    cgrad univ (f ∘ g) x = (jacobianWithin univ g x)ᵀ *ᵥ cgrad univ f (g x) :=
  funext fun i => ((h.cdat _).comp (k.cdat (asymptoticUnitVec i))).eqn.trans
    (dotProduct_cgrad ..).symm

/-- Scalar and vector potential in labels; state covector. -/
structure Pulse where
  α : Sheet3 𝓡
  β : Field3
  q : Field3

/-- Scalar potential in labels. -/
def headPot (w : Window) (z : Stage) (μ : 𝓡) : Sheet3 𝓡 :=
  prim ((-w.j) • followAt w z (z.head μ))

/-- Tangent unknowns. In labels, α is a scalar potential absorbing a
pressure correction, and β is vector potential for the tangent self-induced
velocity r. That is, (with curls and derivative in position variables) β
has curl r and divergence zero; ∇α+r corresponds to the state covector
q. Its evolution uses the impulse identity and avoids the pressure altogether. -/
def pulse (w : Window) (z : Stage) (μ : 𝓡) : Pulse where
  α := headPot w z μ
  β := followAt w z (pot z.η)
  q := grad (headPot w z μ) + (fun s x => ((lab w z).F s x)ᵀ *ᵥ followAt w z z.r s x)

lemma q_eq (s x) :
    (pulse w z μ).q s x = grad (pulse w z μ).α s x + ((lab w z).F s x)ᵀ *ᵥ followAt w z z.r s x :=
  rfl

lemma α_start : (pulse w z μ).α 0 = 0 := prim_start _

namespace Trial
variable [NearlyInternal.ColKernelTheory] (h : Trial w z b μ)
include h

lemma primitive_smooth : Smooth slit ((-w.j) • followAt w z (z.head μ)) :=
  (h.ride_long h.head).scale _

lemma smooth_α : Smooth slit (pulse w z μ).α := h.primitive_smooth.prim

lemma smooth_β : Smooth slit (pulse w z μ).β :=
  h.ride_long (h.η.pot h.η_compact)

lemma smooth_q : Smooth slit (pulse w z μ).q :=
  h.smooth_α.grad.add
    (Bi.mulVec.smooth (Lin.tr.smooth h.moves.F) (h.ride_long h.r_smooth))

lemma dα {s} (hs : s ∈ slit) :
    dt (pulse w z μ).α s = (-w.j) • followAt w z (z.head μ) s :=
  dt_prim h.primitive_smooth hs

lemma q_start (x) : (pulse w z μ).q 0 x = z.r 0 x := by
  rw [q_eq, grad, α_start, show cgrad univ 0 x = 0 from cgrad_const univ 0 x, zero_add,
    h.moves.F_start, Matrix.transpose_one, Matrix.one_mulVec, at_labels, h.moves.start,
    w.run_zero, id_eq]

lemma β_jac {s} (hs : s ∈ slit) (x) :
    jac (pulse w z μ).β s x * (lab w z).B s x = jac (pot z.η) (w.run s) ((lab w z).Y s x) :=
  (h.ride_jac ((h.η.pot h.η_compact).mono w.short_sub) hs x).symm

lemma trace_β {s} (hs : s ∈ slit) (x) :
    (jac (pulse w z μ).β s x * (lab w z).B s x).trace = 0 := by
  rw [h.β_jac hs]
  exact zero_trace_pot h.η h.η_home h.η_sol (w.long_mem hs) _

lemma axial_β {s} (hs : s ∈ slit) (x) :
    axial (jac (pulse w z μ).β s x * (lab w z).B s x) = followAt w z z.r s x := by
  rw [h.β_jac hs, ← rot_eq, rot_pot h.η h.η_home (w.long_mem hs)]
  rfl

lemma dc {s} (hs : s ∈ slit) (x) :
    ((lab w z).B s x)ᵀ *ᵥ grad (pulse w z μ).α s x +
      axial (jac (pulse w z μ).β s x * (lab w z).B s x) =
      ((lab w z).B s x)ᵀ *ᵥ (pulse w z μ).q s x := by
  rw [q_eq, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, h.FB hs,
    Matrix.transpose_one, Matrix.one_mulVec, h.axial_β hs]

lemma dt_grad_α {s} (hs : s ∈ slit) (x) :
    dt (grad (pulse w z μ).α) s x =
      -(w.j • (((lab w z).F s x)ᵀ *ᵥ followAt w z (grad (z.head μ)) s x)) := by
  rw [← grad_dt h.smooth_α hs, grad, h.dα hs,
    show cgrad univ (-w.j • _) x = _ from cgrad_smul_post .., neg_smul]
  exact congrArg _ (congrArg _ (cgrad_comp (h.head.sliceAt (w.long_mem hs) _)
    (h.position.sliceAt hs x)))

/-- Tangent state evolution. No pressure. -/
lemma dq {s} (hs : s ∈ slit) (x) :
    dt (pulse w z μ).q s x = w.j • (((lab w z).F s x)ᵀ *ᵥ
      (followAt w z z.v s x ⨯₃ (lab w z).W s x - μ • followAt w z (rot (rot z.r)) s x)) := by
  have d := ((h.smooth_α.grad.cdt hs x).add ((h.moves.F.cdt hs x).transpose.mulVec
    ((h.ride_long h.r_smooth).cdt hs x))).eqn
  rw [dt_dirDerivWithin]
  refine d.trans ?_
  rw [h.dt_grad_α hs, h.moves.dF hs, h.dt_ride (h.r_smooth.mono w.short_sub) hs,
    Matrix.transpose_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, ← smul_add,
    h.gradient hs, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add,
    ← smul_neg, ← smul_add, ← Matrix.mulVec_neg, ← Matrix.mulVec_add]
  exact congrArg _ (congrArg _ (neg_add_eq_iff_eq_add.mpr
    (h.impulse (w.long_mem hs) ((lab w z).Y s x))))

end Trial

end

/-! ## Real slit estimates for tangent labels -/

section

open scoped DiffRules VectorDiff

variable {w : Window} {z b : Stage} {μ : 𝓡}
variable [NearlyInternal.ColKernelTheory]

namespace Trial
variable (h : Trial w z b μ)
include h

lemma r_size : Small w.short.I z.r (w.P ^ 2) := by
  rw [← sub_eq_iff_eq_add'.mpr z.v_eq]
  exact (h.v_size.sub (h.h_size.shrink w.short_sub)).mono (by trop [])

lemma r_smooth_short : Smooth w.short.I z.r := h.r_smooth.mono w.short_sub

lemma rider_v_error :
    Small slit (followAt w z z.v - followAt w b b.v) (w.P ^ 4 * w.E) :=
  (h.ride_error (h.nom.trial.tanVel.smooth.mono w.short_sub) (h.nom.v_band.shrink w.short_sub)
    h.nom.trial.v_size h.v_error).mono (by trop [])

lemma r_diffusion : Small w.short.I (μ • rot (rot z.r)) w.E :=
  h.diffuse h.r_smooth_short h.nom.trial.r_smooth_short h.rates.r h.nom.rates.r
    h.nom.trial.r_size h.η_error

lemma heat_r {s} (hs : s ∈ slit) (x) :
    ‖μ • followAt w z (rot (rot z.r)) s x‖ ≤ w.E :=
  h.r_diffusion (w.short_mem hs) ((lab w z).Y s x)

lemma q_size : Small slit (pulse w z μ).q (w.P ^ 2) := by
  refine small_of_dt h.smooth_q ?_ ?_
  · intro x
    rw [h.q_start x]
    exact h.r_size w.short_zero x
  · intro s hs x
    rw [h.dq hs]
    trop [small_at h.v_size z hs x, h.W_size hs x, h.heat_r hs x, h.F_size hs x]

lemma q_error : Small slit ((pulse w z μ).q - (pulse w b 0).q) (w.P ^ 4 * w.E) := by
  have k := h.nom.trial
  refine small_of_dt (h.smooth_q.sub k.smooth_q) ?_ ?_
  · intro x
    simp only [Pi.sub_apply, h.q_start, k.q_start]
    exact (h.η_error w.short_zero x).trans (by trop [])
  · intro s hs x
    rw [dt_sub h.smooth_q k.smooth_q hs, Pi.sub_apply, h.dq hs, k.dq hs,
      zero_smul, ← smul_sub]
    trop [small_at h.v_size z hs x, h.rider_v_error.diff hs x, h.heat_r hs x,
      h.near.F.diff hs x, h.near.W.diff hs x, h.F_size hs x, h.W_size hs x]

/-! To apply Morrey and bootstrap we also need crude global bounds
on potentials and their gradients; costs here are not critical. -/

lemma grad_α_size : Small slit (grad (pulse w z μ).α) (w.P ^ 2) := by
  intro s hs x
  rw [← sub_eq_iff_eq_add.mpr (q_eq s x)]
  trop [h.q_size hs x, h.F_size hs x, small_at h.r_size z hs x]

lemma η_coarse : Small w.short.I z.η (w.L ^ 2) := by
  refine ((h.r_size.rot h.r_smooth_short h.rates.r w.L_pos).mono ?_).congr
    (fun _ ht => (h.rot_r (w.short_sub ht)).symm)
  trop []

lemma β_size : Small slit (pulse w z μ).β (w.L ^ 3) :=
  small_at
    ((h.η_coarse.pot (h.η.mono w.short_sub) (h.η_home.shrink w.short_sub)
      w.R_pos).mono (by trop [])) z

lemma jac_β_size : Small slit (jac (pulse w z μ).β) (w.L ^ 3) := by
  have estimate := small_at (h.η_coarse.jac_pot (h.η.mono w.short_sub)
    (h.η_home.shrink w.short_sub) w.R_pos) z
  refine ((Bi.mat.small estimate h.F_size).mono (by trop [])).congr ?_
  exact fun _ hs => funext fun x =>
    h.jac_follow ((h.η.pot h.η_compact).mono w.short_sub) hs x

lemma tanFlux_size : Small w.short.I (z.tanFlux μ) (w.L ^ 2) := by
  have d : Small w.short.I (μ • rot z.η) w.E := by
    refine h.r_diffusion.congr ?_
    intro t ht
    simp only [Pi.smul_apply, h.rot_rot_r (w.short_sub ht)]
  exact (((Bi.cross.small (h.u_size.shrink w.short_sub) h.η_coarse).add
    (Bi.cross.small h.v_size (h.ω_size.shrink w.short_sub))).sub d).mono (by trop [])

lemma head_size : Small w.short.I (z.head μ) (w.L ^ 3) :=
  ((h.tanFlux_size.op1 (h.tanFlux.mono w.short_sub)
    (h.tanFlux_home.shrink w.short_sub) w.R_pos NearlyInternal.cNewtonDiv_op).add
    (Bi.dot.small (h.u_size.shrink w.short_sub) h.r_size)).mono (by trop [])

lemma α_size : Small slit (pulse w z μ).α (w.L ^ 3) := by
  refine small_of_dt h.smooth_α ?_ ?_
  · intro x
    rw [α_start, Pi.zero_apply]
    trop []
  · exact (((small_at h.head_size z).scale (-w.j)).mono (by trop [])).congr
      fun _ hs => h.dα hs

end Trial

end

end PressureFeedback.RankOneShear

end

end OAI.MathematicalPhysics.NavierStokes
