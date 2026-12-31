module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Fits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM

/-!
# Swivel variations for the ruling tests

Fix the entire polygon. Use the remaining knobs to steer the ruling poles.
Two angular motions free at each bend; can do this independently at two
bends (distinct modulo copies), even though consecutive poles share a knob.

Here variations are to first order in a power-small tangent step (`Move`).
Get these by prescribing on the *current* linearization, not just its limit.

* `Swung`: roll again preserving polygon data. This keeps positions and
  incoming/outgoing directions fixed exactly. Ruling direction given by
  a function of two knobs. Stationary pole (zero motion) preserves the
  fan to first order too.
* `Lit.spin`, `Lit.low`: motions of poles in terms of knobs; use limiting
  rank for two angular motions with ordinary inverse cost from each
  "mobile" knob.
* `Wish` (cf. `Play`): linear prescription on a pole.
  `Lit.two` encodes two variables in such a prescription.
  `tweak_two`: two simultaneous prescriptions by triangular solve.
  If a knob must be shared, cancel with the adjacent knob.

See Contests for the clearance applications (steer one pole while
preserving another).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit

open scoped Accelerate FastAdditive
set_option autoImplicit false

open scoped Dominance EvRW

open Filter Topology

/-! ## Lipschitz bounds and motions from jet convergence -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x y v : ℋ E} {x₀ : E} {f : ℋ (E → F)} {f₀ : E → F}

private theorem app {L : ℋ (E →L[ℝ] F)} (hL : L ≲ₒ 1)
    {G : Gauge} {r : ℋ ℝ} (h : G.Dom x r) : G.Dom (L x) r :=
  (hL.of_ordinary.clm_apply h).congr_right (Ev.all (one_mul _))

variable {ι : Type} [Axes E ι] [Fintype ι]

/-- Jet convergence for inputs tending to a given value. -/
def JetNear (k : ℕ∞) (f : ℋ (E → F)) (f₀ : E → F) (x₀ : E) :=
  ∀ z : ℋ E, Cv z x₀ → CvJet k f z f₀ x₀

namespace JetNear

theorem lip (hf : JetNear 1 f f₀ x₀) (hx : Cv x x₀) (hy : Cv y x₀) :
    f y - f x ≲ₒ ‖y - x‖ := by
  apply Gauge.dom_segment'
  intro z hz
  have h := hf z (cv_segment hx hy hz)
  exact ⟨h.uc.diff le_rfl, app (h.fderiv_cv le_rfl).dom .self_norm⟩

theorem taylor {s : Step} (hf : JetNear 2 f f₀ x₀) (hx : Cv x x₀) (dy : y - x ≲ₚ s.h) :
    f y - f x - fderiv ℝ f x (y - x) ≺ₚ s.h := by
  apply s.tiny.quadratic s.ne
  refine (deriv_dom (fun u => f (interp x y u)) (v := fderiv ℝ f x (y - x)) ?_).congr
    (Ev.all (by intro _; simp only [interp_one, interp_zero]))
  intro u hu
  have dz := interp_dom dy hu
  have cz := cv_offset hx (s.tiny.smaller dz)
  refine ⟨_, ((hf _ cz).uc.diff (by decide)).mono
    (fun d => d.hasFDerivAt.comp_hasDerivAt u (interp_deriv x y u)), ?_⟩
  have hd : JetNear 1 (fderiv ℝ f) (fderiv ℝ f₀) x₀ :=
    fun w hw => (hf w hw).fderivJet le_rfl
  simp only [← sub_apply]
  exact ((hd.lip hx cz).of_ordinary.trans dz.norm).clm_apply dy

theorem move {s : Step} (hf : JetNear 2 f f₀ x₀) (hx : Cv x x₀) (m : Move s x y v) :
    Move s (f x) (f y) (fderiv ℝ f x v) := by
  have d : fderiv ℝ f x ≲ₒ 1 := ((hf x hx).fderiv_cv (by decide)).dom
  refine ⟨app d m.bd, (hf.taylor hx m.bound).join ?_⟩
  simp only [← map_smul, ← map_sub]
  exact m.rem.norm.smaller (app d .self_norm)

end JetNear

end

theorem Step.same {E : Type} [NormedAddCommGroup E] (s : Step) (x : ℋ E) :
    x - x ≺ₚ s.h := Strict.of_eq (Ev.all rfl) s.ne

derive_ev Move

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {L : ℋ (E →ₗ[ℝ] F)}

theorem lo_by_unit
    (h : ∀ (w : ℋ E) (u : E), Cv w u → u ≠ 0 → (1 : ℋ ℝ) ≲ₒ ‖L w‖)
    (v : ℋ E) : v ≲ₒ ‖L v‖ := by
  by_cases z : Ev (v = 0)
  · evrw [z]
    exact Gauge.Dom.zero
  have n := Ev.not_iff.mpr z
  have r : Ev (‖v‖⁻¹ • v ∈ Metric.sphere 0 1) := n.mono fun a =>
    mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) a)
  obtain ⟨u, hu, c⟩ := exists_cv_mem (isCompact_sphere ..) r
  have low := h _ _ c (Metric.ne_of_mem_sphere hu one_ne_zero)
  simp only [LinearMap.map_smul, norm_smul] at low
  dominance only [n, low]

end

namespace Shop

/-! ## Swiveling with polygon fixed -/

open Ep Ray Transmit

abbrev Knobs := X 2 × X 2

variable [Epoch] [Material]

section

variable [Cur]

def knobs (d : Dice) (l : Lens) : Knobs :=
  (swivel d l.track l.index, swivel d l.track (l.index + 1))

def swivelMap (l : Lens) : Flex :=
  flex l.track (jig roll l.track) l.index

def jac (l : Lens) : Knobs →L[ℝ] X 3 :=
  fderiv ℝ (swivelMap l) (knobs roll l)

/-- Ruling direction at this choice of dice. -/
def pivot (d : Dice) (l : Lens) : X 3 :=
  face ((atLens d l).ruling stationI)

end

structure Swung (d : ℋ Dice) : Prop where
  fair : Fair d
  fixed : Ev (jig d = jig roll)

theorem swung : Swung roll := ⟨lucky.ball, Ev.all rfl⟩

variable {l k : ℋ Lens} {d : ℋ Dice}

omit [Material] in
theorem pivot_roll [Cur] (l : Lens) : pivot roll l = l.z.2 := by
  rw [pivot, roll_atLens]
  rfl

section

omit [Material]
variable [Cur]

-- The incoming direction too is a function of polygon data.

def feed (p : Port) (P : Polygon) : ℕ → X 3
  | 0 => (dflow stationI gateTime (P.t 0) (seatPose p)).2
  | i + 1 => bearing stationI (P.x i) (P.p i) (P.t (i + 1))

theorem feed_eq {p : Port} {w : Wire} {P : Polygon} {F : ℕ → Flex} {u : Seed}
    (D : Desk) (h : Tied p w) (a : w.Draws stationI P F u)
    (i : ℕ) (hi : i < w.n) :
    come (w.leg i) = feed p P i := by
  have e : P.t i = eye (w.leg i) 0 := congrArg (· 0) (a.event _ hi).symm
  cases i with
  | zero =>
    have c : len (come w.first) = 1 := len_face h.first_ok.live.before_ne
    change come w.first = _
    change _ = eye w.first 0 at e
    rw [feed, e, ← h.pre D, ← bearing, bearing_self, c, inv_one, one_smul]
  | succ i =>
    have lt : i < w.n := by omega
    rw [feed, e, ← a.event _ lt, ← a.out_dir _ lt]
    exact (D.across (h.ok.ok i lt) (h.follows i hi)).2.symm

end

namespace Swung
variable (hd : Swung d)
include hd

theorem fields (h : Lit l) :
    Ev (pivot d l = swivelMap l (knobs d l) ∧
      eye (atLens d l) = (jig roll l.track).x l.index + X.cons (mark l.epoch) 0 ∧
      come (atLens d l) = feed l.track (jig roll l.track) l.index ∧
      go (atLens d l) = (jig roll l.track).p l.index) := by
  have r := h.peg.cable.restored hd.fair
  evt [desk, tied (h.peg.cable.draft hd.fair), r.draws, h.peg.slot hd.fair, hd.fixed]
    with D t a i e
  obtain ⟨x, y, z, p⟩ := D.copy (t.ok.ok _ i).live l.epoch
  unfold pivot atLens
  rw [Wire.shift]
  dsimp only
  rw [p, x, come, go, y, z, swivelMap, ← e]
  exact ⟨a.ruling _ i, congrArg (· + _) (a.event _ i), feed_eq D t a _ i, a.out_dir _ i⟩

theorem unit (h : Lit l) : Aim (pivot d l) :=
  (h.runs hd.fair).ok.mono fun f => len_face f.live.ruling_ne

theorem pivot_eq (h : Lit l) :
    Ev (pivot d l = swivelMap l (knobs d l)) :=
  (hd.fields h).mono fun a => a.1

theorem lens (h : Lit l) :
    Ev (eye (atLens d l) = eye l.leg ∧ come (atLens d l) = come l.leg ∧
      go (atLens d l) = go l.leg) := by
  evt [(hd.fields h).mono (·.2), (swung.fields h).mono (·.2)] with f g
  rw [roll_atLens] at g
  exact ⟨f.1.trans g.1.symm, f.2.1.trans g.2.1.symm, f.2.2.trans g.2.2.symm⟩

theorem loc_eq {a : ℋ Knot} (h : Ripe a) : Ev (loc d a = a.pt) := by
  revert h
  rcases knot_cases a with ⟨_, _, e⟩ | ⟨_, e⟩ <;> evrw [e] <;> intro h
  · exact Ev.all rfl
  · exact (hd.lens h).mono fun g => g.1

end Swung

def dialFan (z : Mat 4 × X 3 × X 3 × X 3 × ℝ) :=
  swept z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2

def fanInputs [Cur] (l : Lens) (p : X 3) (θ : ℝ) :=
  (stationI (eye l.leg), come l.leg, go l.leg, p, θ)

section

variable {t t' : ℋ ℝ} {s : Step}

theorem Lit.fan_inputs (h : Lit l) (b : t ≲ₒ 1) :
    ∃ z, Cv (fanInputs l l.z.2 t) z ∧ ContDiffAt ℝ 1 dialFan z := by
  obtain ⟨j, L, g⟩ := h.placed.compact
  obtain ⟨θ, c⟩ := b.exists_cv
  have live := g.short.toOk.live
  have pole : Cv l.z.2 (face (L.ruling flatI)) :=
    face_cv g.ruling live.ruling_ne
  have m : Cv (stationI (eye l.leg)) (flatI (L.event flatI)) :=
    (TxPrep.metric.cv g.event).val.congr_ev ((TxPrep.periodic j).mono fun e => e _)
  exact ⟨_, m.prodMk_nhds (g.incoming.prodMk_nhds
    (g.outgoing.prodMk_nhds (pole.prodMk_nhds c))), live.swept_smooth θ 1⟩

theorem Swung.fan_eq (hd : Swung d) (h : Lit l) (t : ℋ ℝ) :
    Ev ((launch d (.fan l t)).2 = dialFan (fanInputs l (pivot d l) t)) := by
  evt [(h.runs hd.fair).ok, hd.lens h] with ok e
  rw [fanInputs, ← e.1, ← e.2.1, ← e.2.2]
  exact ok.live.dir_eq _

/-- Pole stationary to first order ⇒ fan stationary to first order,
even in a slightly displaced parameter if that too is stationary. -/
theorem Swung.fan_still (hd : Swung d) (h : Lit l) (b : t ≲ₒ 1)
    (p : pivot d l - l.z.2 ≺ₚ s.h) (dt : t' - t ≺ₚ s.h) :
    (launch d (.fan l t')).2 - (Cast.fan l t).z.2 ≺ₚ s.h := by
  obtain ⟨z, cv, diff⟩ := h.fan_inputs b
  have e : fanInputs l (pivot d l) t' - fanInputs l l.z.2 t ≺ₚ s.h :=
    (s.same (stationI (eye l.leg))).prod
      ((s.same (come l.leg)).prod ((s.same (go l.leg)).prod (p.prod dt)))
  have cv' := cv_offset cv (e.trans s.tiny.bound)
  have lip := post_lip cv cv' diff diff.continuousAt
  have eq := swung.fan_eq h t
  simp only [roll_launch, pivot_roll] at eq
  evrw [eq, hd.fan_eq h t']
  exact e.norm.smaller lip.of_ordinary

end

/-! ## Local pole parametrization -/

omit [Epoch] [Material] in
theorem flex_ortho {f : Flex} {z : Knobs}
    (df : DifferentiableAt ℝ f z) (u : ∀ᶠ y in 𝓝 z, len (f y) = 1) (v : Knobs) :
    f z ⬝ᵥ fderiv ℝ f z v = 0 := by
  have eq : (fun y => f y ⬝ᵥ f y) =ᶠ[𝓝 z] fun _ => (1 : ℝ) :=
    u.mono fun y hy => by simp only [← len_sq_dot, hy, one_pow]
  have d := fderiv_dot df df v
  rw [eq.fderiv_eq, fderiv_const_apply, zero_apply,
    dotProduct_comm (fderiv ℝ f z v)] at d
  exact add_self_eq_zero.mp d.symm

theorem knobs_cv (l : ℋ Lens) : Cv (knobs roll l) 0 :=
  (swivel_cv lucky.ball _ _).prodMk_nhds (swivel_cv lucky.ball _ _)

namespace Lit
open scoped VDom

variable (h : Lit l)
include h

theorem swivel_val : Ev (swivelMap l (knobs roll l) = l.z.2) := by
  simpa only [pivot_roll] using (swung.pivot_eq h).mono Eq.symm

theorem unit : Aim l.z.2 := by simpa only [pivot_roll] using swung.unit h

theorem regular : Flex.Regular (swivelMap l) l.index (N l.track) :=
  TxPrep.regular h.peg.cable (h.peg.cable.choice lucky.ball).toTxPolyOK h.peg.valid

theorem jet : ∃ F, JetNear 2 (swivelMap l) F 0 :=
  h.regular.imp fun _ f => f.1

theorem jbd : jac l ≲ₒ 1 := by
  obtain ⟨_, f⟩ := h.jet
  exact ((f _ (knobs_cv l)).fderiv_cv (by decide)).dom

theorem spin {s : Step} {v : ℋ Knobs} (hd : Swung d)
    (m : Move s (knobs roll l) (knobs d l) v) :
    Move s l.z.2 (pivot d l) (jac l v) := by
  obtain ⟨_, f⟩ := h.jet
  evrw [← h.swivel_val, hd.pivot_eq h]
  exact f.move (knobs_cv _) m

-- Tangency of the current linearization. The map takes values
-- in the sphere at least locally, by the restoration theorem.

theorem swivel_unit {z : ℋ Knobs} (cz : Cv z 0) :
    Ev (len (swivelMap l z) = 1) := by
  let u : ℋ Seed := fun i => if i = l.index then z.1 else z.2
  have t : Seed.Tiny u (N l.track) := by
    intro i _
    by_cases e : Ev (i = l.index)
    · exact (cz.post continuous_fst.continuousAt).congr_ev (e.mono fun p => by simp [u, p])
    · exact (cz.post continuous_snd.continuousAt).congr_ev
        ((Ev.not_iff.mpr e).mono fun p => by simp only [u, ite_eq_right p])
  have r := TxPrep.restored h.peg.cable
    ⟨(h.peg.cable.choice lucky.ball).toTxPolyOK, t⟩
  evt [r.draws, r.n, r.draft.ok, h.peg.valid] with draw count ok i
  rw [N, ← count] at i
  have eq : (u l.index, u (l.index + 1)) = z := by simp [u]
  rw [swivelMap, ← eq, ← draw.ruling _ i]
  exact len_face (ok.ok _ i).live.ruling_ne

theorem ortho : Ev (∀ v, l.z.2 ⬝ᵥ jac l v = 0) := by
  have cv := knobs_cv l
  have un : Ev (∀ z, dist z (knobs roll l) < cluster → len (swivelMap l z) = 1) := by
    refine Ev.forall_iff.mpr fun z => Ev.imp_iff.mpr fun d => ?_
    exact h.swivel_unit (cv_offset cv (show _ ≺ₒ 1 by vdom [d, cluster_tiny]))
  obtain ⟨_, f⟩ := h.jet
  evt [(f _ cv).uc.diff (by decide), h.swivel_val, un] with df e u
  rw [← e]
  exact flex_ortho df (Metric.eventually_nhds_iff.mpr ⟨cluster, cluster_pos, fun {z} => u z⟩)

end Lit

/-- Which of this leg's two knobs we use. -/
def input : Bool → X 2 →L[ℝ] Knobs
  | false => ContinuousLinearMap.inl ℝ _ _
  | true => ContinuousLinearMap.inr ℝ _ _

def wing (l : Lens) : Bool → Slot
  | false => (l.track, l.index)
  | true => (l.track, l.index + 1)

def halfJac [Cur] (l : Lens) (b : Bool) : X 2 →ₗ[ℝ] X 3 :=
  ((jac l).comp (input b)).toLinearMap

def Mobile [Cur] (l : Lens) : Bool → Prop
  | false => 0 < l.index
  | true => l.index + 1 < N l.track

theorem Lit.low (h : Lit l) {b : Bool} (m : Ev (Mobile l b)) :
    ∀ v : ℋ (X 2), v ≲ₒ ‖halfJac l b v‖ := by
  apply lo_by_unit
  intro w u c ne
  obtain ⟨F, f, i, j⟩ := h.regular
  have d : Cv (jac l) (fderiv ℝ F 0) :=
    (f _ (knobs_cv l)).fderiv_cv (by decide)
  have y := c.post (input b).continuous.continuousAt
  apply cv_lo (d.clm_apply y)
  intro e
  cases b
  · exact ne (i m _ e)
  · exact ne (j m _ e)

theorem Lit.mobile (h : Lit l) : ∃ b, Ev (Mobile l b) := by
  by_cases e : Ev (0 < l.index)
  · exact ⟨false, e⟩
  · refine ⟨true, ?_⟩
    evt [Ev.not_iff.mpr e, h.peg.cable.many] with a z
    simp only [Mobile]
    omega

/-! ## Prescribing two pole variations at two bends -/

variable {n : ℕ}

section

omit [Epoch] [Material]

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : ℋ (X n → E)} {a : ℋ (X n → F)}

theorem Play.minus (hf : Play f) (hg : Play g) : Play (fun v => f v - g v) where
  linear := by
    evt [hf.linear, hg.linear] with h i
    exact (h.mk' _ - i.mk' _).isLinear
  bound _ b := (hf.bound _ b).sub (hg.bound _ b)

theorem Play.prod (hf : Play f) (ha : Play a) : Play (fun v => (f v, a v)) where
  linear := by
    evt [hf.linear, ha.linear] with h i
    exact ((h.mk' _).prod (i.mk' _)).isLinear
  bound _ b := prod_dom (hf.bound _ b) (ha.bound _ b)

theorem Play.post (hf : Play f) {L : ℋ (E →L[ℝ] F)} (hL : L ≲ₒ 1) :
    Play (fun v => L (f v)) where
  linear := by
    evt [hf.linear] with h
    exact (L.toLinearMap.comp (h.mk' _)).isLinear
  bound v b := app hL (hf.bound v b)

end

def response [Cur] (l : Lens) (r : Score n (X 2)) : X n → X 3 :=
  fun v => jac l (r (wing l false) v, r (wing l true) v)

/-- A play in the tangent space at the current pole. -/
structure Wish (l : ℋ Lens) (f : ℋ (X n → X 3)) : Prop where
  play : Play f
  ortho : Ev (∀ v, l.z.2 ⬝ᵥ f v = 0)

omit [Material] in
theorem Wish.zero (l : ℋ Lens) : Wish l (fun _ : X n => 0) :=
  ⟨Play.zero, Ev.all (fun _ => dotProduct_zero _)⟩

theorem Lit.single (h : Lit l) (b : Bool)
    {f : ℋ (X n → X 2)} (hf : Play f) : Wish l (fun v => halfJac l b (f v)) where
  play := (hf.post (cv_const (a := input b)).dom).post h.jbd
  ortho := h.ortho.mono fun o _ => o _

/-- Can encode two variables, detected in residue. -/
theorem Lit.two (h : Lit l) {f : ℋ (X n → X 2)} (hf : Play f) :
    ∃ g, Wish l g ∧ ∀ v : ℋ (X n), g v ≺ₚ 1 → f v ≺ₚ 1 := by
  obtain ⟨b, m⟩ := h.mobile
  exact ⟨_, h.single b hf, fun v e => e.norm.smaller (h.low m _).of_ordinary⟩

variable {f g : ℋ (X n → X 3)} {r : ℋ (Score n (X 2))}

omit [Material] in
theorem Wish.sub (hf : Wish l f) (hg : Wish l g) : Wish l (fun v => f v - g v) where
  play := hf.play.minus hg.play
  ortho := by
    evt [hf.ortho, hg.ortho] with x y
    intro v
    rw [dotProduct_sub, x, y, sub_self]

omit [Epoch] [Material] in
/-- Lift a linear prescription tangent to the sphere along the
response to two effective movements. -/
theorem lift_wish {n : ℕ} {D : X 2 →ₗ[ℝ] X 3} {p : X 3} (unit : len p = 1)
    (ortho : ∀ v, p ⬝ᵥ D v = 0)
    (low : ∀ v, D v = 0 → v = 0)
    {f : X n → X 3} (lin : IsLinearMap ℝ f) (tan : ∀ v, p ⬝ᵥ f v = 0) :
    ∃ g : X n → X 2, IsLinearMap ℝ g ∧ ∀ v, D (g v) = f v := by
  let a : X 3 →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ p
  have ne : a ≠ 0 := by
    intro e
    have : p ⬝ᵥ p = 0 := LinearMap.congr_fun e p
    rw [← len_sq_dot, unit, one_pow] at this
    exact one_ne_zero this
  have inj := (injective_iff_map_eq_zero D).mpr low
  have exactness : D.range = a.ker := by
    refine Submodule.eq_of_le_of_finrank_le (by rintro _ ⟨v, rfl⟩; exact ortho v) ?_
    rw [LinearMap.finrank_range_of_inj inj, Module.finrank_fin_fun]
    apply Nat.le_of_succ_le_succ
    exact ((Module.Dual.finrank_ker_add_one_of_ne_zero ne).trans (Module.finrank_fin_fun ℝ)).le
  have sol (v) : f v ∈ D.range := by rw [exactness]; exact tan v
  choose g hg using sol
  refine ⟨g, ⟨?_, ?_⟩, hg⟩
  · intro u v; apply inj; rw [D.map_add, hg, hg, hg, lin.map_add]
  · intro c u; apply inj; rw [D.map_smul, hg, hg, lin.map_smul]

theorem Lit.lift (h : Lit l) {b : Bool} (m : Ev (Mobile l b)) (w : Wish l f) :
    ∃ g : ℋ (X n → X 2), Play g ∧ Ev (∀ v, halfJac l b (g v) = f v) := by
  have inj : Ev (∀ v, halfJac l b v = 0 → v = 0) := by
    refine Ev.forall_iff.mpr fun v => Ev.imp_iff.mpr fun e => ?_
    dominance only [h.low m v, e]
  have sol : Ev (∃ g : X n → X 2, IsLinearMap ℝ g ∧ ∀ v, halfJac l b (g v) = f v) := by
    evt [h.unit, h.ortho, inj, w.play.linear, w.ortho] with a t i p o
    exact lift_wish (D := halfJac l b) a (fun _ => t _) i p o
  simp only [Ev.exists_iff, Ev.and_iff] at sol
  obtain ⟨g, lin, e⟩ := sol
  refine ⟨g, ⟨lin, fun v hv => ?_⟩, e⟩
  have lo := h.low m (g v)
  evrw [e.mono (fun z => z v)] at lo
  exact lo.of_ordinary.trans (w.play.bound v hv).norm

/-- Edit one slot to realize the wish at its lens,
subtracting off the known contribution from the opposite wing. -/
theorem tweak (h : Lit l) (w : Wish l f) {b : Bool} (m : Ev (Mobile l b))
    (hr : Sparse r) :
    ∃ r' : ℋ (Score n (X 2)), Sparse r' ∧ Ev (response l r' = f) ∧
      Ev (∀ i, i ≠ wing l b → r' i = r i) := by
  let q : ℋ (X n → X 2) := r (wing l (!b))
  obtain ⟨j, hj, e⟩ := h.lift m (w.sub (h.single (!b) (f := q) (hr.point _)))
  let r' : ℋ (Score n (X 2)) := fun i v => if i = wing l b then j v else r i v
  refine ⟨r', hr.write (wing l b) hj, ?_,
    Ev.all (fun _ ne => funext fun _ => ite_eq_right ne)⟩
  evt [e]
  funext v
  have ee : (r' (wing l false) v, r' (wing l true) v) =
      input b (j v) + input (!b) (q v) := by
    cases b <;> apply Prod.ext <;> simp [r', q, wing, input]
  rw [response, ee, map_add]
  change halfJac l b (j v) + halfJac l (!b) (q v) = _
  rw [e, sub_add_cancel]

theorem tweak_one (h : Lit l) (w : Wish l f) :
    ∃ r : ℋ (Score n (X 2)), Sparse r ∧ Ev (response l r = f) := by
  obtain ⟨_, m⟩ := h.mobile
  obtain ⟨_, hr, e, _⟩ := tweak h w m Sparse.zero
  exact ⟨_, hr, e⟩

def Fresh (l k : Lens) := l.track = k.track → l.index ≠ k.index

-- An exterior knob: can move one pole without affecting the other.

private def Outside [Cur] (l k : Lens) (b : Bool) : Prop :=
  Mobile l b ∧ wing k false ≠ wing l b ∧ wing k true ≠ wing l b

private theorem outside (hl : Lit l) (hk : Lit k) (ne : Ev (Fresh l k)) :
    (∃ b, Ev (Outside l k b)) ∨ (∃ b, Ev (Outside k l b)) := by
  suffices Ev ((Outside l k false ∨ Outside l k true) ∨
      Outside k l false ∨ Outside k l true) by
    simpa only [Bool.exists_bool, Ev.or_iff] using this
  evt [ne, hl.peg.cable.many, hl.peg.valid, hk.peg.valid] with n many i j
  by_cases e : l.track = k.track
  · specialize n e
    rw [e] at many i
    simp only [Outside, Mobile, wing, ne_eq, true_and, Prod.mk.injEq, e]
    omega
  · left
    simp only [Outside, Mobile, wing, ne_eq, false_and, Prod.mk.injEq, Ne.symm e, not_false_eq_true,
      and_true]
    omega

private theorem tweak_after (hl : Lit l) (hk : Lit k) (wl : Wish l f) (wk : Wish k g)
    (m : ∃ b, Ev (Outside l k b)) :
    ∃ r : ℋ (Score n (X 2)), Sparse r ∧ Ev (response l r = f) ∧ Ev (response k r = g) := by
  obtain ⟨_, m⟩ := m
  obtain ⟨_, hr, ek⟩ := tweak_one hk wk
  obtain ⟨_, hr', el, keep⟩ := tweak hl wl (m.mono (·.1)) hr
  refine ⟨_, hr', el, ?_⟩
  evt [m, ek, keep]
  rw [← ek]
  funext v
  rw [response, response, keep _ m.2.1, keep _ m.2.2]

/-- At least one bend has an exterior knob (since each cable has
many bends). So tweak the *other* bend first, then this bend. -/
theorem tweak_two (hl : Lit l) (hk : Lit k) (ne : Ev (Fresh l k))
    (wl : Wish l f) (wk : Wish k g) :
    ∃ r : ℋ (Score n (X 2)), Sparse r ∧ Ev (response l r = f) ∧ Ev (response k r = g) := by
  rcases outside hl hk ne with m | m
  · exact tweak_after hl hk wl wk m
  · obtain ⟨_, hr, ek, el⟩ := tweak_after hk hl wk wl m
    exact ⟨_, hr, el, ek⟩

/-- Use a sparse score as variation strategy. Any designated bend
then rotates to first order with motion its response on that score. -/
theorem Sparse.spin (hr : Sparse r) :
    Can n (fun t => Swung t.d ∧
      ∀ {l : ℋ Lens} {f : ℋ (X n → X 3)}, Lit l → Ev (response l r = f) →
        Move t.s l.z.2 (pivot t.d l) (f t.v)) := by
  refine (play_swivel hr).mono ?_
  rintro t ⟨fix, act⟩
  have hd : Swung t.d := ⟨t.fair, fix⟩
  refine ⟨hd, fun {k} {_} g e => ?_⟩
  evrw [← e]
  have right : Ev ((k.track, k.index + 1) ∈ slots) := by
    evt [g.peg.cable, g.peg.valid] with w v
    exact slot_mem w v
  exact g.spin hd ((act _ _ g.peg.slot_mem).prod (act _ _ right))

end Shop

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit
