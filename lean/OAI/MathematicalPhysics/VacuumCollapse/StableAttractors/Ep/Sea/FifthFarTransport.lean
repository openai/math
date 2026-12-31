module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Sea.FifthFarGame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PathEst
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorJacExtra

/-! # Hamiltonian transport along a duct

Pointwise on a `Trip`, consider the residual to a target carrier
`w • d.cov` of the duct. Its covector in duct coordinates, `bias`,
should be almost conserved. We prove:

* `Scene.clock`: algebraic constraint on first component by nullity.
* `Trip.drift`: rate bound for other components, from the
  null Hamiltonian's expansion in powers of bias.
* Also rate bounds for keeping the label size (`Trip.labels_bd`) and
  rough bounds in world coordinates.

Current integrates these estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Sea

set_option autoImplicit false

open scoped EvRW VDom

open Purify FarGeo Filter Topology
open scoped Accelerate

/-! ## Elementary Hamilton calculus -/

section
open PathEst

lemma jac_exchange {W : X 4 → X 4} {x : X 4} (h : CAt 2 W x) (v w : X 4) :
    (fderiv ℝ (jac W) x v).mv w = (fderiv ℝ (jac W) x w).mv v := by
  have j : jac W = Mat.clmEquiv.symm ∘ fderiv ℝ W := rfl
  simpa [j, ContinuousLinearEquiv.comp_fderiv] using
    (h.isSymmSndFDerivAt (by norm_num)).eq v w

/-- Force under canonical coordinate change. `W` is the chart, `b` its
inverse, σ the covector in the chart and ξ its corresponding world
covector. Along a perturbed Hamiltonian trajectory, `σ'` is given by
the chart Hamiltonian (differentiated at fixed chart covector) plus
an error (symplectic pairing between the perturbation and chart
displacement at fixed chart covector). We give the short explicit proof since we need
precise control over which derivatives of the chart multiply which errors. -/
lemma change_force {x ξ σ : ℝ → X 4} {t : ℝ} {σ' : X 4} {E : X 4 → ℝ}
    {p : Ray.Phase 4 → ℝ} {W b : X 4 → X 4} {q : X 4}
    (hb : b q = x t) (db : DifferentiableAt ℝ b q)
    (dW : CAt 2 W (x t)) (inv : (jac W (x t)).mm (jac b q) = Mat.one 4)
    (dx : DifferentiableAt ℝ x t)
    (ds : HasDerivAt σ σ' t)
    (h : ξ =ᶠ[𝓝 t] fun u => (jac W (x u)).tp.mv (σ u))
    (he : E =ᶠ[𝓝 (x t)] fun y => p (y, (jac W y).tp.mv (σ t)))
    (dp : DifferentiableAt ℝ p (x t, ξ t)) (i : Fin 4) :
    let R : X 4 → X 4 := fun y => (jac W (b y)).tp.mv (σ t)
    let a := ((Ray.hamil p (x t, ξ t)).1 0)⁻¹
    let V := normalized p (x t, ξ t)
    σ' i = pd i b q ⬝ᵥ (deriv ξ t - V.2)
      - (deriv x t - V.1) ⬝ᵥ pd i R q - a * pd i (E ∘ b) q := by
  intro R a V
  have d := (jac_reg (k := 1) dW).diff1
  have bm : Moves b q (axis (X 4) i) (x t) (pd i b q) := ⟨db, hb, rfl⟩
  have mr := moves_mv (moves_tp (bm.trans (Moves.of_diff d))) (Moves.const _ _ (σ t))
  rw [Mat.mv_zero, zero_add] at mr
  have vel : pd i R q = _ := mr.velocity
  have rr : Moves R q (axis (X 4) i) (ξ t) (pd i R q) :=
    mr.change h.self_of_nhds.symm vel.symm
  -- Hamiltonian differentiated at fixed σ.
  have tends : Tendsto b (𝓝 q) (𝓝 (x t)) := by rw [← hb]; exact db.continuousAt
  have energy : pd i (E ∘ b) q = _ :=
    (((bm.pair rr).trans (Moves.of_diff dp)).congr (he.comp_tendsto tends)).velocity
  rw [← Ray.omega_hamil] at energy
  simp only [Ray.omega, Ray.taut] at energy
  -- Pullback differentiated on the trajectory.
  have xf := (Moves.of_deriv dx.hasDerivAt).trans (Moves.of_diff d)
  have ξ' := (((moves_mv (moves_tp xf) (Moves.of_deriv ds)).congr h).to_deriv).deriv
  have chain : pd i b q ⬝ᵥ deriv ξ t = σ' i + deriv x t ⬝ᵥ pd i R q := by
    have id : (jac W (x t)).mv (pd i b q) = axis (X 4) i := by
      rw [pd, ← jac_mv, ← Mat.mm_mv, inv, Mat.one_mv]
    rw [ξ', vel, dotProduct_add]
    simp only [Mat.dot_tp_mv, id]
    rw [jac_exchange dW, axis_pi, dotProduct_single_one]
  rw [energy, dotProduct_sub, sub_dotProduct, chain, dotProduct_comm (pd i R q),
    dotProduct_comm _ (pd i b q)]
  rw [show V = a • Ray.hamil p (x t, ξ t) from rfl]
  simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

variable {g : X 4 → Mat 4} {θ : X 4 → X 4} {x ξ : X 4}
    (dg : DifferentiableAt ℝ (fun y => (g y).inv) x)
    (dt : DifferentiableAt ℝ θ x)

include dg dt in
lemma qwave_vel (hs : (g x).inv.Symm) :
    DifferentiableAt ℝ (qwave g θ) (x, ξ) ∧
    (Ray.hamil (qwave g θ) (x, ξ)).1 = (2 : ℝ) • (g x).inv.mv (ξ + θ x) := by
  have m (i : Fin 4) : Moves (qwave g θ) (x, ξ) (0, axis (X 4) i) (qwave g θ (x, ξ))
      (2 * (g x).inv.mv (ξ + θ x) i) := by
    have z := Moves.id (x, ξ) (0, axis (X 4) i)
    have v := z.snd.add (z.fst.trans (Moves.zero dt))
    refine (moves_bil (z.fst.trans (Moves.zero dg)) v v).change rfl ?_
    dsimp only
    rw [Mat.zero_bil, add_zero, add_zero, hs.bil, Mat.bil_axis_left, two_mul]
  exact ⟨(m 0).diff, funext fun i => (m i).velocity⟩

include dg in
lemma qwave_freq (i : Fin 4) :
    (Ray.hamil (qwave g 0) (x, ξ)).2 i = -(pd i (fun y => (g y).inv) x).bil ξ ξ := by
  have z := Moves.id (x, ξ) (axis (X 4) i, 0)
  have v := z.snd.add (Moves.const _ _ 0)
  have m := moves_bil (z.fst.trans (Moves.of_diff dg)) v v
  refine congrArg Neg.neg (m.velocity.trans ?_)
  simp [pd]

end

/-! ## World-frame bounds

`amp` is the normalization factor for cylinder time,
`vel` and `force` the components of the normalized Hamilton field. -/

section
variable [Epoch] [Ladder] [Match]

namespace State

variable (s : State)

def amp : ℋ ℝ := (2 * (B s.x).mv s.F 0)⁻¹

def vel : Vec := s.amp • (2 : ℝ) • (B s.x).mv s.F

lemma amp_mag : K.Mag (-s.level) s.amp := by
  unfold amp
  apply Scale.Mag.inv
  have two : K.Mag 0 (2 : ℋ ℝ) := by vdom []
  simpa using two.mul s.along.raised

lemma vel_bd : K.Bd 0 s.vel := by
  unfold vel
  vdom [s.amp_mag, (inv_bd s.x).mv s.mag.1]

def force : Vec := fun i => s.amp * -(pd i B s.x).bil s.F s.F

lemma force_bd (slow : ∀ i, K.Bd 0 (pd i B s.x)) : K.Bd s.level s.force := by
  apply Scale.Bd.pi
  intro i
  unfold force
  vdom [(slow i).bil s.mag.1 s.mag.1, s.amp_mag]

lemma normalized_eq : Ev (normalized (qwave g 0) (s.x, s.F) = (s.vel, s.force)) := by
  evt [(inv s.x).uc.diff le_top, symm s.x] with d h
  change DifferentiableAt ℝ (fun x => (g x).inv) _ at d
  have v := (qwave_vel (ξ := s.F) (θ := 0) d (differentiableAt_const _) h).2
  rw [Pi.zero_apply, add_zero] at v
  dsimp only [normalized]
  rw [v]
  refine Prod.ext ?_ (funext fun i => ?_)
  · rw [Prod.smul_fst, v]; rfl
  · rw [Prod.smul_snd, Pi.smul_apply, qwave_freq d]; rfl

end State

namespace Trip

variable (L : Trip) {t : ℋ ℝ}

def F : ℋ (ℝ → X 4) := L.full carrier

lemma dx (h : L.In t) : Ev (DifferentiableAt ℝ L.x t) :=
  (L.free.valid t h).full.c_x.mono fun d => d.diff1

lemma dF (h : L.In t) : Ev (DifferentiableAt ℝ L.F t) :=
  (L.free.valid t h).full.c_ξ.mono fun d => d.diff1

lemma errors {ξ : ℋ (ℝ → X 4)} {v : ℋ (Ray.Phase 4)} {b : ℝ}
    (h : game.Controls mode t L.x ξ v) (bd : K.Bd b (ξ t)) :
    K.Bd (-mode.d) (deriv L.x t - v.1) ∧ K.Bd (b - mode.d) (deriv ξ t - v.2) := by
  have e : K.g.Dom (deriv ξ t - v.2) (K.val ^ (-mode.d) * ‖ξ t‖) := h.freq
  exact ⟨h.vel, by vdom [e, bd]⟩

lemma world_errors (h : L.In t) :
    K.Bd (-mode.d) (deriv L.x t - (L.here h).vel) ∧
    K.Bd ((L.here h).level - mode.d) (deriv L.F t - (L.here h).force) := by
  have e := L.errors (v := normalized (qwave g 0) ((L.here h).x, (L.here h).F))
    (L.free.valid t h).full (L.here h).mag.1
  evrw [(L.here h).normalized_eq] at e
  exact e

lemma dx_bd (h : L.In t) : K.Bd 0 (deriv L.x t) := by
  vdom [(L.world_errors h).1, (L.here h).vel_bd, d_lb]

/-- For use in gates. -/
lemma dF_bd (h : L.In t) (slow : ∀ i, K.Bd 0 (pd i B (L.x t))) :
    K.Bd (L.here h).level (deriv L.F t) := by
  vdom [(L.world_errors h).2, (L.here h).force_bd slow, d_lb]

end Trip

end

/-! ## Changing frames -/

/-- Read covector v in duct coordinates (at base point x). -/
def chart (d : Duct) (v x : X 4) :=
  (jac d.emb (d.back x)).tp.mv v

/-- Read covector v in world coordinates (at base point x). -/
def world (d : Duct) (v x : X 4) :=
  (jac d.back x).tp.mv v

def lastAxis := axis (X 4) 3

lemma world_last (d : Duct) (x : X 4) : world d lastAxis x = d.cov x := by
  funext i; exact Mat.mv_axis_apply _ 3 i

/-- Translate the bias, from a frame shifted by frequency w to a frame shifted by frequency
`shift`, both on the duct carrier. -/
def σ (w shift : ℝ) (e : X 4) := e + (w - shift) • lastAxis

lemma translate (w shift : ℝ) (e x : X 4) (d : Duct) :
    world d (σ w shift e) x + shift • d.cov x = world d e x + w • d.cov x := by
  rw [σ, ← world_last]
  unfold world
  rw [Mat.mv_add, Mat.mv_smul, sub_smul]
  abel

variable [Epoch]

/-- Dual metric in the duct coframe. -/
def cmet [Cur] (d : Duct) (x : X 4) :=
  (B x).pull (jac d.back x).tp

/-- Square of `world d e x + w • d.cov x` in a duct (see `Exact.energy`).
Shifting by the null carrier creates just one linear term: it picks up
only the clock component as duct labels are constant along the rays. -/
def energy [Cur] (d : Duct) (w : ℝ) (e x : X 4) :=
  (cmet d x).bil e e + (2 * w * e 0) * (cmet d x 0 3)

def ratioD [Cur] (d : Duct) (x : X 4) :=
  d.k g x 0 / d.speed (d.back x)

/-- Pointwise identities in a duct. -/
structure Exact [Cur] (d : Duct) (x : X 4) : Prop where
  left : (jac d.back x).mm (jac d.emb (d.back x)) = Mat.one 4
  symm : (cmet d x).Symm
  tangent : (jac d.back x).mv (d.k g x) = ratioD d x • axis (X 4) 0

namespace Exact

variable [Cur] {d : Duct} {x : X 4}

lemma last (h : Exact d x) : (cmet d x).mv lastAxis = ratioD d x • axis (X 4) 0 := by
  rw [cmet, Mat.pull, Mat.mm_mv, Mat.mm_mv, Mat.tp_tp, ← world, world_last]
  exact h.tangent

lemma coeff (h : Exact d x) (e : X 4) :
    (cmet d x).bil e lastAxis = ratioD d x * e 0 := by
  rw [Mat.bil_eq_dot, h.last, dotProduct_smul, axis_pi, dotProduct_single_one]; rfl

lemma coeff_eq (h : Exact d x) : (cmet d x) 0 3 = ratioD d x := by
  rw [← Mat.bil_axis_axis (cmet d x), ← lastAxis, h.coeff]
  change _ * 1 = _
  exact mul_one _

lemma energy (h : Exact d x) (e : X 4) (s : ℝ) :
    let v := world d e x + s • d.cov x
    (B x).bil v v = Sea.energy d s e x := by
  dsimp only [Sea.energy]
  rw [← world_last, world, world, ← Mat.mv_smul, ← Mat.mv_add, ← Mat.pull_bil, ← cmet]
  simp only [Mat.bil_add_left, Mat.bil_add_right, Mat.bil_smul_left, Mat.bil_smul_right]
  rw [h.symm.bil lastAxis e, h.coeff, h.coeff, h.coeff_eq, show lastAxis 0 = 0 by rfl]
  simp only [smul_eq_mul]; ring

lemma world_chart (h : Exact d x) (v : X 4) :
    world d (chart d v x) x = v := by
  rw [world, chart, ← Mat.mm_mv, ← Mat.tp_mm, Mat.mm_eq_one_swap h.left, Mat.tp_one, Mat.one_mv]

lemma chart_world (h : Exact d x) (v : X 4) :
    chart d (world d v x) x = v := by
  rw [world, chart, ← Mat.mm_mv, ← Mat.tp_mm, h.left, Mat.tp_one, Mat.one_mv]

end Exact

variable {d : ℋ Duct} {x q : Vec} {t c b : ℝ}

lemma exact_of (s : Duct.Sound d g q t c) : Ev (Exact d (d.emb q)) := by
  evt [s.emb.diff le_top, s.back.diff le_top, s.works] with de db w
  refine ⟨?_, w.temporal.lorentz.symm.inv.pull _, ?_⟩
  · rw [w.back_eq]; exact jac_left_inv db de w.back
  · rw [ratioD, w.back_eq]; exact w.k_back de db

lemma cmet_sym (s : Duct.Sound d g q t c) :
    K.g.Sym ⊤ (cmet d ∘ d.emb) q (Duct.cap t c) 1 := by
  simpa only [one_mul] using! s.metric_inv.pull s.jac_pull.tp

/-- `x` inside duct, with generic control at exponent `z`.
We'll inject stronger control at a single point in drift estimates. -/
structure Scene (d : ℋ Duct) (x : Vec) : Prop where
  inside : Duct.Inside d x
  clear : Duct.Clear d g z z

namespace Scene

variable (h : Scene d x)
include h

lemma eq : Ev (d.emb (d.back x) = x) := h.inside.eq

lemma sound : Duct.Sound d g (d.back x) z z := h.clear.sound h.inside.here

lemma back : UCAt ⊤ d.back x := by
  evrw [← h.eq]; exact h.sound.back

lemma jac_emb : K.Bd 0 (jac d.emb (d.back x)) :=
  Scale.Bd.zero_iff.mpr h.sound.jac_emb.val

lemma jac_back : K.Bd 0 (jac d.back x) := by
  evrw [← h.eq]; exact Scale.Bd.zero_iff.mpr h.sound.jac_back.val

lemma area : Ev (∀ᶠ y in 𝓝 x, Exact d y) := by
  have e : Ev (∀ᶠ q in 𝓝 (d.back x), Exact d (d.emb q)) :=
    h.inside.here.onnhds h.clear.pos (fun _ a => exact_of (h.clear.sound a))
  evt [e, h.back.diff le_top, h.clear.works_back h.inside] with e b c
  filter_upwards [b.continuousAt.eventually e, c] with y a i
  rwa [i.1] at a

lemma here : Ev (Exact d x) := h.area.mono fun h => h.self_of_nhds

lemma cmet_bd : K.Bd 0 (cmet d x) := by
  evrw [← h.eq]; exact Scale.Bd.zero_iff.mpr (cmet_sym h.sound).val

lemma coeff_mag : K.Mag 0 (cmet d x 0 3) := by
  have k := h.sound.k
  evrw [h.eq] at k
  evrw [h.here.mono Exact.coeff_eq]
  simpa [ratioD] using k.div h.sound.speed

lemma pd_emb (i : Fin 4) : K.Bd 0 (pd i d.emb (d.back x)) := by
  simp only [pd, ← jac_mv]
  exact h.jac_emb.mv₀ (by vdom [])

lemma world_chart (v : Vec) : Ev (world d (chart d v x) x = v) :=
  h.here.mono fun a => a.world_chart v

lemma world_cost (v : Vec) : K.g.Dom (world d v x) ‖v‖ ∧ K.g.Dom v ‖world d v x‖ := by
  refine ⟨h.jac_back.tp.dom_mv v, ?_⟩
  have a : K.g.Dom (chart d (world d v x) x) ‖world d v x‖ := h.jac_emb.tp.dom_mv _
  evrw [h.here.mono fun e => e.chart_world v] at a
  exact a

end Scene

lemma scenes [GoodDucts] {p : ℋ Port} {i : ℋ ℤ} (h : Strip b p i x) : Scene (duct p i) x :=
  ⟨h.inside, (GoodDucts.good i h.valid).clear⟩

omit [Epoch] in
lemma c_pd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℋ (X 4 → E)} {q : Vec}
    (s : K.g.Sym ⊤ F q (Duct.cap t c) (K.val ^ b)) {i : Fin 4} (hi : i ≠ 0) :
    K.Bd (b + c) (pd i F q) := by
  have a := (s.pd i (l := 0) le_top).val
  simp only [Duct.cap, ite_eq_right hi] at a
  vdom [a]

lemma world_pd {v : Vec} (sound : Duct.Sound d g q t c)
    (bd : K.Bd b v) {i : Fin 4} (hi : i ≠ 0) :
    K.Bd (b + c) (pd i (world d v ∘ d.emb) q) :=
  c_pd ((sound.jac_pull.tp.mv (.const bd.dom)).mono (by vdom [])) hi

/-! ## Bias around a track and its clock constraint -/

variable [Ladder] [Match]

/-- Duct-frame covector of the residual `F − w • d.cov`. -/
def State.bias (s : State) [Cur] (d : Duct) (w : ℝ) := chart d (s.off d w) s.x

def Trip.bias (L : Trip) [Cur] (d : Duct) (w : ℝ) (t : ℝ) :=
  chart d (L.F t - w • d.cov (L.x t)) (L.x t)

variable {s : State} {w : ℋ ℝ} {R j : ℝ}

namespace Scene

variable (h : Scene d s.x)
include h

lemma world_bias : Ev (world d (s.bias d w) s.x = s.off d w) := h.world_chart _

lemma bias_bd : K.Bd R (s.bias d w) ↔ K.Bd R (s.off d w) := by
  evrw [← h.world_bias (w := w)]
  constructor <;> intro a <;> vdom [h.world_cost (s.bias d w), a]

lemma bias_lo : K.Lo R (s.bias d w) ↔ K.Lo R (s.off d w) := by
  evrw [← h.world_bias (w := w)]
  constructor <;> intro a <;> vdom [h.world_cost (s.bias d w), a]

lemma linear (bd : K.Bd R (s.bias d w)) : K.Bd (2 * R) (2 * w * s.bias d w 0) := by
  have e : Ev (energy d w (s.bias d w) s.x = 0) := by
    evt [h.here, h.world_bias (w := w), s.along.null] with a b n
    rw [← a.energy, b, State.off, sub_add_cancel, n]
  unfold energy at e
  have solve (a b c : ℋ ℝ) (e : Ev (a + b * c = 0)) (u : K.Bd (0 + R + R) a)
      (l : K.Mag 0 c) : K.Bd (2 * R) b := by vdom [e, u, l]
  exact solve _ _ _ e (h.cmet_bd.bil bd bd) h.coeff_mag

lemma clock (size : K.Mag j w) (bd : K.Bd R (s.bias d w)) :
    K.Bd (2 * R - j) (s.bias d w 0) := by
  vdom [h.linear bd, size]

end Scene

-- Transverse (label) derivatives suffice, since the clock component
-- of bias is controlled algebraically.

lemma energy_pd (h : Scene d s.x) (bd : K.Bd R (s.bias d w))
    (sound : Duct.Sound d g q t c)
    {i : Fin 4} (hi : i ≠ 0) :
    K.Bd (2 * R + c) (pd i (energy d w (s.bias d w) ∘ d.emb) q) := by
  apply c_pd (t := t) _ hi
  have m := cmet_sym sound
  exact ((m.bil (.const bd.dom) (.const bd.dom)).mono (by vdom [])).add
    (((Gauge.Sym.const (h.linear bd).dom).mul ((m.apply 0).apply 3)).mono (by vdom []))

/-! ## Label drift -/

lemma Scene.label_speed (h : Scene d s.x) (u : K.Bd R (s.off d w)) :
    K.Bd (R - s.level) (X.tail ((jac d.back s.x).mv s.vel)) := by
  let z : Vec := s.amp • (2 : ℝ) • (B s.x).mv (s.off d w)
  have a : K.Bd (R - s.level) z := by
    unfold z; vdom [s.amp_mag, (inv_bd s.x).mv u]
  have b : Ev (X.tail ((jac d.back s.x).mv s.vel) = X.tail ((jac d.back s.x).mv z)) := by
    evt [h.here] with f
    have t := f.tangent
    change (jac d.back s.x).mv ((B s.x).mv (d.cov s.x)) = _ at t
    unfold z State.off State.vel
    simp only [Mat.mv_sub, Mat.mv_smul, t]
    funext i
    simp [X.tail]
  evrw [b]
  exact (h.jac_back.mv₀ a).tail

namespace Trip

variable (L : Trip) {u : ℋ ℝ}

lemma labels_bd (hu : L.In u) (h : Scene d (L.here hu).x)
    (off : K.Bd R ((L.here hu).off d w))
    (bound : max (R - (L.here hu).level) (-mode.d) ≤ b) :
    ∃ v : ℋ (X 3), Ev (HasDerivAt (d.labels ∘ L.x) v u) ∧ K.Bd b v := by
  refine ⟨X.tail ((jac d.back (L.here hu).x).mv (deriv L.x u)), ?_, ?_⟩
  · evt [L.dx hu, h.back.diff le_top] with f g
    rw [jac_mv]
    exact ((Moves.of_deriv f.hasDerivAt).trans (Moves.of_diff g)).tail.to_deriv
  · have a := (h.jac_back.mv₀ (L.world_errors hu).1).tail
    simp only [Mat.mv_sub, X.tail_sub] at a
    vdom [a, h.label_speed off, bound]

end Trip

/-! ## Bias drift

To use Hamiltonian control measured relative to the distinguished
residual `ξ`, we assume the distinguished shift is aligned to the same
duct: `grad = shift • cov` as germs. Thus in duct coordinates `ξ` becomes
a translation of bias, with the same derivative.
-/

namespace Trip
open scoped Price

variable (L : Trip) {u : ℋ ℝ}

lemma bias_diff (hu : L.In u) (h : Scene d (L.x u)) (w : ℋ ℝ) :
    Ev (DifferentiableAt ℝ (L.bias d w) u) := by
  evt [L.dx hu, L.dF hu, h.back 2 le_top, h.sound.jac_emb.uc.diff le_top] with x F b e
  have v := Moves.of_deriv x.hasDerivAt
  have z := (jac_reg (k := 1) b).diff1
  have k := v.trans (Moves.of_diff z)
  have j := (v.trans (Moves.of_diff (b.diff (by norm_num)))).trans (Moves.of_diff e)
  exact (PathEst.moves_mv (PathEst.moves_tp j)
    ((Moves.of_deriv F.hasDerivAt).sub ((Moves.const _ _ w).smul (k.apply 3)))).diff

variable (hu : L.In u) (h : Scene d (L.x u)) {shift : ℋ ℝ}
    (germ : Ev (carrier.grad L.q =ᶠ[𝓝 (L.x u)] fun y => shift • d.cov y))
include hu h germ

lemma coframe (w : ℋ ℝ) :
    Ev (L.ξ =ᶠ[𝓝 u] fun t => world d (σ w shift (L.bias d w t)) (L.x t)) := by
  evt [h.area, L.dx hu, germ] with a dx e
  filter_upwards [dx.continuousAt.eventually (a.and e)] with t ⟨m, eq⟩
  rw [← add_left_inj (shift • d.cov (L.x t)), translate, bias,
    m.world_chart, sub_add_cancel, ← eq]
  rfl

def V [Cur] (t : ℝ) := normalized (qwave g (carrier.grad L.q)) (L.x t, L.ξ t)

/-- Change-of-force formula specialized to a Trip along a duct.
At fixed σ the Hamiltonian is given by `energy` at fixed bias. -/
lemma force (w : ℋ ℝ) (i : Fin 4) :
    Ev (let q := d.back (L.x u)
        let e := L.bias d w u
        deriv (L.bias d w) u i =
          pd i d.emb q ⬝ᵥ (deriv L.ξ u - (L.V u).2)
          - (deriv L.x u - (L.V u).1) ⬝ᵥ pd i (world d (σ w shift e) ∘ d.emb) q
          - (L.here hu).amp * pd i (energy d w e ∘ d.emb) q) := by
  have smooth : Ev (DifferentiableAt ℝ (carrier.grad L.q) (L.x u)) :=
    (active_grad (live (L.here hu).openQ)).uc.diff le_top
  evt [germ, smooth, symm (L.x u), (inv (L.x u)).uc.diff le_top, h.area, h.eq,
    h.sound.emb.diff le_top, h.back 2 le_top,
    L.coframe hu h germ w, L.dx hu, L.bias_diff hu h w]
    with germ dt sy dg a eq emb back co dx db
  intro q e
  change DifferentiableAt ℝ (fun x => (g x).inv) _ at dg
  obtain ⟨dp, vel⟩ := qwave_vel (ξ := L.ξ u) dg dt sy
  have de : HasDerivAt (σ w shift ∘ L.bias d w) (deriv (L.bias d w) u) u :=
    db.hasDerivAt.add_const _
  have E : energy d w e =ᶠ[𝓝 (L.x u)] fun y =>
      qwave g (carrier.grad L.q) (y, world d (σ w shift e) y) := by
    filter_upwards [a, germ] with y ex gy
    dsimp only [qwave]
    rw [gy, translate]
    exact (ex.energy ..).symm
  have m := change_force eq emb back a.self_of_nhds.left dx de co E dp i
  dsimp only at m
  rw [vel] at m
  exact m

/-- Rate of label-frequency bias. Exponents: R for bias, b at
least as large for shift mismatch, c for cost of transverse
derivatives. The first term in the max is leg errors (velocity
and frequency); the second term uses quadratic cancellation. -/
lemma drift (s : Duct.Sound d g (d.back (L.x u)) t c) (c0 : 0 ≤ c)
    (bd : K.Bd R (L.bias d w u)) (rb : R ≤ b) (offset : K.Bd b (w - shift))
    {i : Fin 4} (hi : i ≠ 0) :
    K.Bd (max (b + c - mode.d) (2 * R + c - (L.here hu).level))
      (deriv (L.bias d w) u i) := by
  have bs : K.Bd b (σ w shift (L.bias d w u)) := by
    unfold σ; vdom [bd, rb, offset]
  have bx : K.Bd b (L.ξ u) := by
    evrw [(L.coframe hu h germ w).mono fun e => e.self_of_nhds]
    exact h.jac_back.tp.mv₀ bs
  obtain ⟨vel, freq⟩ := L.errors (v := L.V u) (L.free.valid u hu).residual bx
  have dx := vel.dot (world_pd s bs hi)
  have dξ := (h.pd_emb i).dot freq
  have dE : K.Bd (2 * R + c) (pd i (energy d w (L.bias d w u) ∘ d.emb) _) :=
    energy_pd (s := L.here hu) h bd s hi
  have e := L.force hu h germ w i
  dsimp only at e
  evrw [e]
  exact ((dξ.sub_max dx).sub_max ((L.here hu).amp_mag.bd.mul dE)).mono (by price only [c0])

end Trip

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Sea
