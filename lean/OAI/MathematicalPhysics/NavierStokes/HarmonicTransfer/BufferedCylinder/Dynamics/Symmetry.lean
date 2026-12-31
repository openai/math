module

public import OAI.Analysis.AsymptoticField.PlanarIsometry.Symmetry
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Dynamics.Push

import OAI.Analysis.AsymptoticField.Stress.Direction


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.AsymptoticField.Stress
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BufferedCylinder.Dynamics
open Analysis.AsymptoticField Set Voxel Filter
open scoped FastCol Matrix Matrix.Norms.Elementwise Topology

variable [Scale]

section

variable (g : O2) {x : AsymptoticVector3}

variable {T : Tube}

def turn (g : O2) (p : Pair) : Pair := (p.1, g.act p.2)

lemma dom_turn : MapsTo (turn g) T.dom T.dom := fun _ h =>
  ⟨h.1, (space_act g).mpr h.2⟩

lemma marked_act : g.act x ∈ T.marked ↔ x ∈ T.marked := by
  simp [Tube.marked, Tube.support, Tube.annulus, radSq_act, space_act, Tube.radius]

lemma stage_act (σ : Stage) (p) :
    (σ.orient g).Y (turn g p) = g.act (σ.Y p) := by
  simp [Stage.orient, turn]

lemma state_turn (X : State) (p) :
    X.orient g (turn g p) = orient g (X p) := by
  simp [State.orient, turn]

lemma orient_one (v : Voxel) : orient 1 v = v := by
  simp [orient_apply]; rfl

lemma orient_shift (v : Voxel) : shift (orient g v) = g.act2 (shift v) := rfl
lemma orient_disp (v : Voxel) : disp (orient g v) = g.act (disp v) := rfl
lemma orient_vort (v : Voxel) : vort (orient g v) = g.sign • g.act (vort v) := rfl
lemma orient_tangent (v : Voxel) : tangent (orient g v) = g.sign • g.act (tangent v) := rfl
lemma orient_weight (v : Voxel) : weight (orient g v) = weight v := rfl

end

/-!
## Horizontal symmetry of probes and stage hypotheses
-/

section

lemma regular_turn (g : O2) : Regular (turn g) :=
  RegularOn.id.fst.prod (RegularOn.id.snd.clm g.act)

variable [Params] {T : Tube}

/-- Carry a probe by an orthogonal map. -/
lemma turn_probe (r : T.Ready) (g : O2) (P : Probe) :
    ∃ (R : Probe) (a : 𝓡), ‖a‖ ≤ 1 ∧ ∀ p ∈ T.dom, ∀ z : 𝓡, ‖z‖ < 1 →
      turn g (P.act T z p) = R.act T (z*a) (turn g p) := by
  cases P with
  | tiny v hv =>
    have hb : ‖turn g v‖ ≤ dn (-300) := by
      change max ‖v.1‖ ‖g.act v.2‖ ≤ _
      rw [O2.norm_act]; exact hv
    refine ⟨.tiny _ hb, 1, norm_one.le, fun p _ z _ => ?_⟩
    simp [turn, Probe.act, Probe.move, Probe.turn]
  | phase =>
    refine ⟨.phase, 1, norm_one.le, fun _ _ _ _ => ?_⟩
    rw [mul_one]; rfl
  | rotate =>
    refine ⟨.rotate, g.sign, g.norm_sign.le, fun p _ z _ => Prod.ext rfl ?_⟩
    change g.act ((O2.proper z).act p.2) = (O2.proper _).act (g.act p.2)
    rw [← O2.mul_act, O2.mul_proper, mul_comm _ z, O2.mul_act]
  | dilate =>
    refine ⟨.dilate, 1, norm_one.le, fun p _ z _ => ?_⟩
    simp [turn, Probe.act, Probe.move, Probe.turn]
  | twist =>
    refine ⟨.twist, 1, norm_one.le, fun p hp z hz => ?_⟩
    rw [mul_one]
    exact Prod.ext rfl (r.around_sym g hz hp.2).symm

omit [Params] in
private lemma scale_small {a z : 𝓡} (ha : ‖a‖ ≤ 1) (hz : ‖z‖ < 1) : ‖z*a‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ha).trans_lt hz

/-- Probe tameness survives the symmetry, including action by a
constant linear map on the target. -/
lemma tame_turn (r : T.Ready) {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    [IsUltrametricDist E] {f : Pair → E} (h : T.Tame f) (g : O2) (L : E →L[𝓡] E) :
    T.Tame (fun p => L (f (turn g p))) := by
  intro P p hp
  obtain ⟨R, a, ha, e⟩ := turn_probe r g P
  refine Disc.map ?_ L
  exact ((h R _ (dom_turn g hp)).compose_open (.mul .id (.const a))
    (fun _ => scale_small ha)).congr fun z hz => congrArg f (e p hp z hz).symm

section
omit [Params]

private lemma jet_turn (g : O2) (x) :
    PositiveOrderJetBound (Stage.dirs T x) g.act x (Stage.dirs T (g.act x)) := by
  have z : 0 ∈ Stage.dirs T x := by
    simp [Stage.dirs, sq_nonneg]
  exact (PositiveOrderJetBound.id z Subset.rfl).clm _ fun v hv =>
    ⟨by rw [O2.hor_act, O2.norm_act2]; exact hv.1, hv.2⟩

private lemma act_asymptoticUnitVec_two (g : O2) :
    g.act (asymptoticUnitVec 2) = asymptoticUnitVec 2 := by
  rw [asymptoticUnitVec_two, O2.act_mk3, map_zero]

variable (σ : Stage) (g : O2)

private lemma column_turn (i : Fin 3) (p : Pair) :
    (σ.orient g).column i p =
    g.act (dirDerivWithin univ (g⁻¹.act (asymptoticUnitVec i))
      (fun y => σ.Y (p.1, y)) (g⁻¹.act p.2)) := by
  rw [← O2.dirDerivWithin_cov (h := fun y => (σ.orient g).Y (p.1, y)) g
    (Eventually.of_forall (fun y => stage_act g σ (p.1, y))),
    O2.act_inv_cancel, O2.act_inv_cancel]
  rfl

private lemma stretch_turn (p) :
    (σ.orient g).stretch p = σ.stretch (turn g⁻¹ p) := by
  rw [Stage.stretch, column_turn, act_asymptoticUnitVec_two, O2.norm_act]
  rfl

end

variable {σ : Stage}

/-- Directional derivative jet estimate of horizontal column size. -/
private lemma horiz_jet (h : σ.Good T) {p : Pair} (hp : p ∈ T.dom)
    {v : AsymptoticVector3} (hv : ‖v‖ ≤ 1) (e : v 2 = 0) :
    JetBound (Stage.dirs T p.2)
      (dirDerivWithin univ v (fun y => σ.Y (p.1, y))) p.2 (σ.width p)⁻¹ := by
  have part (i : Fin 3) (hi : i ≠ 2) :
      JetBound (Stage.dirs T p.2) (fun y => v i • σ.column i (p.1, y)) p.2 (σ.width p)⁻¹ := by
    have j := h.column_jet i hp
    rw [ite_eq_right hi] at j
    simpa only [one_mul] using
      ((JetBound.const _).mono ((norm_le_pi_norm v i).trans hv)).smul j
  rw [← max_self (σ.width p)⁻¹]
  refine ((part 0 (by decide)).add (part 1 (by decide))).congr ?_
  refine Eventually.of_forall fun y => ?_
  have a : v = v 0 • asymptoticUnitVec 0 + v 1 • asymptoticUnitVec 1 := by
    ext i; fin_cases i <;> simp [asymptoticUnitVec, e]
  nth_rw 1 [a]
  rw [dirDerivWithin_add_dir, dirDerivWithin_smul_dir, dirDerivWithin_smul_dir]
  rfl

private lemma turned_jet (h : σ.Good T) (g : O2) {p : Pair} (hp : p ∈ T.dom) (i : Fin 3) :
    JetBound (Stage.dirs T p.2) (fun y => (σ.orient g).column i (p.1, y)) p.2
      (if i = 2 then (σ.orient g).stretch p else ((σ.orient g).width p)⁻¹) := by
  simp_rw [column_turn, Stage.width, stretch_turn]
  refine CJet.act (JetBound.comp ?_ (jet_turn g⁻¹ p.2)) g
  by_cases e : i = 2
  · subst i
    rw [act_asymptoticUnitVec_two]
    exact h.column_jet 2 (dom_turn g⁻¹ hp)
  · rw [ite_eq_right e]
    exact horiz_jet h (dom_turn g⁻¹ hp) (by simp [norm_asymptoticUnitVec])
      (by simp [asymptoticUnitVec, Ne.symm e])

omit [Params] in
private lemma pair_turn (σ : Stage) (g : O2) (p q : Pair) :
    ‖(σ.orient g).Y p - (σ.orient g).Y q‖ =
      ‖σ.Y (turn g⁻¹ p) - σ.Y (turn g⁻¹ q)‖ := by
  rw [← O2.norm_act g (σ.Y _ - _), map_sub]; rfl

/-- Stability of stage hypotheses. -/
lemma orient_stage_aux (r : T.Ready) (h : σ.Good T) (g : O2) :
    (σ.orient g).Good T where
  stress_le := h.stress_le
  reg := (h.reg.comp ((regular_turn g⁻¹).mono (subset_univ _)) (dom_turn g⁻¹)).clm g.act
  tame := tame_turn r h.tame g⁻¹ g.act
  det {δ x} hd hx := by
    obtain ⟨x, rfl⟩ := g.surjective_act x
    rw [space_act] at hx
    rw [O2.jacobianWithin_cov (f := fun y => σ.Y (δ, y)) g
          (Eventually.of_forall fun y => stage_act g σ (δ, y)), O2.conjugate_det]
    exact h.det hd hx
  sep {δ x y} hd hx hy := by
    rw [← O2.norm_act g⁻¹ (x - _), map_sub, pair_turn]
    exact h.sep hd ((space_act g⁻¹).mpr hx) ((space_act g⁻¹).mpr hy)
  stretch_lb hp := by rw [stretch_turn]; exact h.stretch_lb (dom_turn g⁻¹ hp)
  stretch_le hp := by rw [stretch_turn]; exact h.stretch_le (dom_turn g⁻¹ hp)
  jet {x} hp := CJet.act ((h.jet (dom_turn g⁻¹ hp)).comp (x := x.2)
    (f := g⁻¹.act) (jet_turn g⁻¹ _)) g
  column_jet i {_} hp := turned_jet h g hp i
  pair P {z δ x y} hz hd hx hy := by
    obtain ⟨R, a, ha, e⟩ := turn_probe r g⁻¹ P
    rw [pair_turn, pair_turn, e _ ⟨hd, hx⟩ z hz, e _ ⟨hd, hy⟩ z hz]
    exact h.pair R (scale_small ha hz) hd ((space_act g⁻¹).mpr hx) ((space_act g⁻¹).mpr hy)
  translate {δ x y v w} hd hx hy hv hw e := by
    rw [pair_turn, pair_turn]
    simp only [turn, map_add, O2.act_inj2]
    apply h.translate hd ((space_act g⁻¹).mpr hx) ((space_act g⁻¹).mpr hy)
    · simpa using hv
    · simpa using hw
    · simpa [← map_sub] using e

/-- The proper rotation probe also sweeps out an analytic plot of stages. -/
lemma plot_turn_aux (_ : T.Ready) (h : σ.Good T) :
    Stage.Plot T (fun z => σ.orient (.proper z)) where
  stress := Disc.const _
  pos {x} hx := by
    apply Disc.rotate Disc.id _ (fun z hz => by simpa using hz.le)
    simp_rw [← O2.proper_neg]
    exact (h.tame .rotate x hx).compose_open (.neg .id) (fun z hz => by simpa using hz)
  pair {z δ x y} hz hd hx hy := by
    rw [pair_turn, pair_turn, ← O2.proper_neg, O2.proper_zero, inv_one]
    simp only [turn, O2.one_act]
    exact h.pair .rotate (show ‖-z‖ < 1 by simpa) hd hx hy

end

/-!
## Symmetry of initial data and box
-/

section

private lemma integral_turn {T : Tube} {f f' : AsymptoticVector3 → 𝓡} (g : O2)
    (n : RegularOn f T.space) (k : Function.support f ⊆ T.support)
    (e : ∀ y, f' (g.act y) = f y) :
    spaceIntegral f' = spaceIntegral f := by
  have h : IsChange univ g.act :=
    ⟨OpenRep.univ, RegularOn.id.clm g.act, g.injective_act.injOn, fun x _ => by
      rw [O2.jacobianWithin_act, O2.det_mat]; exact g.sign_ne_zero⟩
  have eqn : f' = chartPush univ g.act f := by
    funext y
    obtain ⟨y, rfl⟩ := g.surjective_act y
    rw [e, h.chartPush_apply (mem_univ _)]
  have r := IsChange.regular_of_support T.openRep_space T.kSet_support T.support_subset n k
  rw [eqn, h.spaceIntegral_chartPush T.kSet_support (subset_univ _) r.ni
    (inter_subset_right.trans k)]
  have a : |g.sign| = 1 := by rcases g.sign_cases with e' | e' <;> simp [e']
  simp [O2.jacobianWithin_act, O2.det_mat, a]

open Metric

variable [Params] {T : Tube}

/-- Carry test integrals through an orthogonal map. Use pseudovector
transformation on both the field and test. -/
private lemma weak_turn [FarApart]
    {w w' : AsymptoticVector3 → AsymptoticVector3} {a} (g : O2) (h : Weak T a w)
    (n : RegularOn w T.space)
    (k : ∀ y ∈ T.space, y ∉ T.support → w y = 0)
    (e : ∀ y, w' (g.act y) = g.sign • g.act (w y)) :
    Weak T a w' := by
  intro x hx r hr rs φ reg supp jet
  obtain ⟨x, rfl⟩ := g.surjective_act x
  rw [space_act] at hx
  let ψ y := g.sign • g⁻¹.act (φ (g.act y))
  have reg' : Regular ψ := (RegularOn.const _).smul ((reg.after (.clm .id g.act)).clm _)
  have s' : Function.support ψ ⊆ closedBall x r := by
    intro y hy
    have z : φ (g.act y) ≠ 0 := fun c => hy (by simp [ψ, c])
    simpa only [mem_closedBall, O2.dist_act] using supp z
  let B := closedBall (0 : AsymptoticVector3) (r * dn (-1e-5))
  have z : 0 ∈ B := mem_closedBall_self (mul_nonneg hr.le (Real.exp_pos _).le)
  have j' (y) : JetBound B ψ y 1 := by
    have m : PositiveOrderJetBound B g.act y B :=
      (PositiveOrderJetBound.id z Subset.rfl).clm _ (fun v hv => by
      simpa [B] using hv)
    apply (((JetBound.const _).smul (CJet.act ((jet _).comp m) g⁻¹))).mono
    rw [O2.norm_sign, mul_one]
  have k' : Function.support (fun y => ψ y ⬝ᵥ w y) ⊆ T.support := by
    intro y hy
    change ψ y ⬝ᵥ w y ≠ 0 at hy
    have ψne : ψ y ≠ 0 := fun c => hy (by simp [c])
    have yx : ‖y - x‖ < 1 := (show ‖y - x‖ ≤ r by
      rw [← dist_eq_norm]; exact s' ψne).trans_lt (by trop [rs])
    by_contra yn
    rw [k y (Tube.space_near hx yx) yn, dotProduct_zero] at hy
    exact hy rfl
  have cov (y) : φ (g.act y) ⬝ᵥ w' (g.act y) = ψ y ⬝ᵥ w y := by
    unfold ψ
    rw [e, dotProduct_smul, smul_dotProduct, O2.act_dotProduct, inv_inv]
  rw [integral_turn g ((reg'.mono (subset_univ _)).dot n) k' cov]
  exact h x hx r hr rs ψ reg' s' j'

section
variable [FarApart]

private lemma ray_act (r : T.Ready) (g : O2) {x} (hx : x ∈ T.space) :
    T.ray (g.act x) = g.act (T.ray x) := by
  have d : HasDerivAt (fun z => T.around z x) (T.ray x) 0 :=
    move_hasDeriv r .twist hx
  unfold Tube.ray
  exact ((g.act.hasFDerivAt.comp_hasDerivAt _ d).congr_of_eventuallyEq (by
    filter_upwards [ball_mem_nhds (0 : 𝓡) zero_lt_one] with z hz
    exact r.around_sym g (by simpa using hz) hx)).deriv

private lemma normal_act (r : T.Ready) (g : O2) {x} (hx : x ∈ T.space) (v) :
    normal T (g.act x) (g.act v) = normal T x v := by
  unfold normal Tube.tilt
  rw [ray_act r g hx, O2.act_two, O2.act_two, ← map_smul g.act, ← map_smul g.act, ← map_sub,
    O2.hor_act, O2.hor_act, O2.dotProduct_act2, radSq_act]

/-- Narrowness of a transformed pseudovector, at a fixed target. -/
private lemma narrow_turn (r : T.Ready) (g : O2) {x v} (hx : x ∈ T.space)
    (h : Narrow T (g⁻¹.act x) v) :
    Narrow T x (g.sign • g.act v) := by
  constructor
  · rw [norm_smul, O2.norm_sign, O2.norm_act, one_mul]
    exact h.size
  · rw [Pi.smul_apply, norm_smul, O2.norm_sign, one_mul]
    exact h.vert
  · rw [normal_smul, norm_smul, O2.norm_sign, one_mul, ← normal_act r g⁻¹ hx, O2.inv_act_cancel]
    exact h.normal

end

variable {s : Straight} {X : State}

/-- Symmetry of the initial data. -/
lemma orient_initial_aux (s₀ : s.Good T) (g : O2) :
    s.initial.orient g = s.initial := by
  funext ⟨δ, x⟩
  obtain ⟨x, rfl⟩ := g.surjective_act x
  rw [State.orient]
  dsimp only [Straight.initial]
  rw [O2.inv_act_cancel, s₀.b.sym, s₀.g.sym, s₀.a.sym, O2.spin_act]
  have b (c : 𝓡) (v : AsymptoticVector3) :
      c • (g.sign • g.act v) = g.sign • g.act (c • v) := by rw [map_smul, smul_comm]
  rw [b, b]
  refine Prod.ext ?_ rfl
  change (g.act2 0, g.act 0) = (0, 0)
  simp

omit [Params] in
private lemma orient_support (g : O2) (v : Voxel) (z : v.2 = 0) : (orient g v).2 = 0 := by
  change (g.sign • g.act v.2.1, g.sign • g.act v.2.2.1, v.2.2.2) = _
  simp [z]

omit [Params] in
private lemma turn_div (g : O2) {f h : AsymptoticVector3 → AsymptoticVector3}
    (e : ∀ y, h y = g.sign • g.act (f (g⁻¹.act y))) {x}
    (d : cdiv univ f (g⁻¹.act x) = 0) : cdiv univ h x = 0 := by
  rw [← g.act_inv_cancel x, O2.cdiv_cov (f := f) g, d, mul_zero]
  exact Eventually.of_forall fun y => by rw [e, O2.inv_act_cancel]

private lemma turn_adm (r : T.Ready) (s₀ : s.Good T) (h : Admissible T s X) (g : O2) :
    Admissible T s (X.orient g) where
  reg := (h.reg.comp ((regular_turn _).mono (subset_univ _)) (dom_turn g⁻¹)).clm (orient g)
  tame := tame_turn r h.tame _ _
  axis hd hx hy e := by
    rw [State.orient, orient_shift, State.orient, orient_shift]
    exact congrArg g.act2 (h.axis hd ((space_act g⁻¹).mpr hx) ((space_act g⁻¹).mpr hy) e)
  support hp k := orient_support g _ (h.support (dom_turn g⁻¹ hp)
    (fun he => k ((marked_act g⁻¹).mp he)))
  guard hp ne := by
    rw [← s₀.g.sym g⁻¹]
    exact h.guard (dom_turn g⁻¹ hp) ne
  div_vort {δ} _ hd hx := turn_div (f := fun y => vort (X (δ, y))) g
    (fun _ => rfl) (h.div_vort hd ((space_act g⁻¹).mpr hx))
  div_tangent {δ} _ hd hx := turn_div (f := fun y => tangent (X (δ, y))) g
    (fun _ => rfl) (h.div_tangent hd ((space_act g⁻¹).mpr hx))

/-- Symmetry of the box. -/
lemma orient_box_aux [FarApart] (r : T.Ready) (s₀ : s.Good T)
    (h : Box T s X) (g : O2) : Box T s (X.orient g) where
  toAdmissible := turn_adm r s₀ h.toAdmissible g
  shift hp := by
    rw [State.orient, orient_shift, O2.norm_act2]
    exact h.shift (dom_turn g⁻¹ hp)
  disp hp := by
    rw [State.orient, orient_disp, O2.norm_act]
    exact h.disp (dom_turn g⁻¹ hp)
  weight hp := h.weight (dom_turn g⁻¹ hp)
  vort hp := narrow_turn r g hp.2 (h.vort (dom_turn g⁻¹ hp))
  tangent hp := narrow_turn r g hp.2 (h.tangent (dom_turn g⁻¹ hp))
  weak {δ} hd := by
    refine weak_turn g (h.weak hd) ((reg_slice h.reg hd).clm vort) ?_ ?_
    · intro y hy ky
      exact congrArg Prod.fst (h.support (x := (δ, y)) ⟨hd, hy⟩ (fun he => ky he.1))
    · intro y
      rw [State.orient, orient_vort]
      dsimp only
      rw [O2.inv_act_cancel]

end

/-!
## Equivariance of the equations

Includes locality in the input fields. In the symmetry law only one
side is assumed good, and we don't need separate congruence proofs.
-/

section

/-- `f'` agrees, on-domain, with `f` turned by `g`. Assume enough good
properties of `f` to ensure the source chart push used by `f'` also agrees. -/
structure TurnOf (g : O2) (f f' : Frame) : Prop where
  space : f'.tube.space = f.tube.space
  pos {x} : x ∈ f.tube.space →
    f'.stage.Y (f'.phase, g.act x) = g.act (f.stage.Y (f.phase, x))
  stress : f'.stage.stress = f.stage.stress
  state {x} : x ∈ f.tube.space →
    f'.state (f'.phase, g.act x) = orient g (f.state (f.phase, x))
  shiftX : MapsTo f.shiftX f.tube.space f.tube.space
  inj : InjOn f.S f.tube.space
  reg : Regular f.raw.ω
  bounded : BoundedSupport f.raw.ω

namespace TurnOf
variable {g : O2} {f f' : Frame} (h : TurnOf g f f')
include h
variable {x : AsymptoticVector3}

lemma m (hx : x ∈ f.tube.space) :
    f'.m (g.act x) = g.sign • g.act (f.m x) := by
  rw [Frame.m, h.state hx, orient_tangent]; rfl

lemma w (hx : x ∈ f.tube.space) :
    f'.w (g.act x) = g.sign • g.act (f.w x) := by
  rw [Frame.w, h.state hx, orient_vort]; rfl

lemma a (hx : x ∈ f.tube.space) :
    f'.a (g.act x) = f.a x := by
  rw [Frame.a, h.state hx, orient_weight]; rfl

lemma label (hx : x ∈ f.tube.space) :
    f'.label (g.act x) = g.act (f.label x) := by
  rw [Frame.label, h.state hx, orient_disp, Frame.label, map_add]

lemma S (hx : x ∈ f.tube.space) :
    f'.S (g.act x) = g.act (f.S x) := by
  have e : f'.shiftX (g.act x) = g.act (f.shiftX x) := by
    unfold Frame.shiftX Frame.C
    rw [h.state hx, orient_shift, map_add, O2.act_inj2]
  rw [Frame.S, e, h.pos (h.shiftX hx)]; rfl

lemma J (hx : x ∈ f.tube.space) :
    f'.J (g.act x) = O2.conjugate g (f.J x) := by
  apply O2.jacobianWithin_cov
  filter_upwards [f.tube.isOpen_space.mem_nhds hx] with y hy using h.S hy

lemma payload (hx : x ∈ f.tube.space) :
    f'.payload (g.act x) =
      (g.sign • g.act (f.payload x).1, g.sign • g.act (f.payload x).2.1, (f.payload x).2.2) := by
  rw [Frame.payload, h.w hx, h.m hx, h.a hx, h.J hx, Matrix.mulVec_smul,
    Matrix.mulVec_smul, O2.conjugate_mulVec, O2.conjugate_mulVec]; rfl

lemma inj' : InjOn f'.S f'.tube.space := by
  rw [h.space]
  intro x hx y hy e
  obtain ⟨x, rfl⟩ := g.surjective_act x
  obtain ⟨y, rfl⟩ := g.surjective_act y
  rw [space_act] at hx hy
  rw [h.S hx, h.S hy] at e
  rw [h.inj hx hy (g.injective_act e)]

omit h in
lemma straight (inj : InjOn f.S f.tube.space) (hx : x ∈ f.tube.space) :
    f.raw (f.S x) = f.payload x := by
  rw [Frame.raw, indicator_of_mem (mem_image_of_mem _ hx), Function.comp_apply,
    inj.leftInvOn_invFunOn hx]

lemma raw (y) :
    f'.raw (g.act y) = (g.sign • g.act (f.raw.ω y), g.sign • g.act (f.raw.W y), f.raw.a y) := by
  unfold Raw.ω Raw.W Raw.a
  by_cases hy : y ∈ f.S '' f.tube.space
  · obtain ⟨x, hx, rfl⟩ := hy
    have hx' : g.act x ∈ f'.tube.space := by rwa [h.space, space_act]
    rw [← h.S hx, straight h.inj' hx', straight h.inj hx, h.payload hx]
  · have hy' : g.act y ∉ f'.S '' f'.tube.space := by
      rintro ⟨x, hx, e⟩
      obtain ⟨x, rfl⟩ := g.surjective_act x
      rw [h.space, space_act] at hx
      rw [h.S hx] at e
      exact hy ⟨x, hx, g.injective_act e⟩
    unfold Frame.raw
    rw [indicator_of_notMem hy, indicator_of_notMem hy']
    simp; rfl

lemma direction (hx : x ∈ f.tube.space) :
    Raw.dir (f'.payload.W (g.act x)) = g.sign • g.act (Raw.dir (f.payload.W x)) := by
  have e : f'.payload.W (g.act x) = g.sign • g.act (f.payload.W x) := by
    rw [Raw.W, h.payload hx]; rfl
  rw [e, Raw.dir_sign_act]

lemma force (hx : x ∈ f.tube.space) :
    f'.force (g.act x) = g.act (f.force x) := by
  have e := O2.dirDerivWithin_cov_smul (f := fun y => Raw.dir (f.payload.W y))
    (h := fun y => Raw.dir (f'.payload.W y)) (x := x) g g.sign
    (by filter_upwards [f.tube.isOpen_space.mem_nhds hx] with y hy using h.direction hy)
  rw [Frame.force, h.m hx, dirDerivWithin_smul_dir, e, O2.sign_smul_sign, h.a hx, h.J hx,
    O2.conjugate_transpose, ← map_smul, O2.conjugate_mulVec]
  rfl

omit h in
lemma b_aux [NearlyInternal.ColKernelTheory] {u v : AsymptoticVector3 → AsymptoticVector3}
    (r : Regular u) (b : BoundedSupport u) (e : ∀ y, v (g.act y) = g.sign • g.act (u y)) (y) :
    NearlyInternal.cBs v (g.act y) = g.act (NearlyInternal.cBs u y) := by
  have rv : Regular v := by
    have eqn : v = fun x => g.sign • g.act (u (g⁻¹.act x)) := by
      funext x
      rw [← e, O2.act_inv_cancel]
    rw [eqn]
    exact (RegularOn.const _).smul ((r.comp (.clm .id g⁻¹.act) (mapsTo_univ ..)).clm _)
  have bv : BoundedSupport v := by
    obtain ⟨C, b⟩ := b
    refine ⟨C, ?_⟩
    intro x hx
    obtain ⟨x, rfl⟩ := g.surjective_act x
    rw [O2.norm_act] at hx
    rw [e, b _ hx, map_zero, smul_zero]
  have h := NearlyInternal.cBs_rigid g.transpose_mat_mul 0 g.sign r b rv bv
    (by simpa [O2.mulVec_mat]) y
  simpa [O2.det_mat, O2.mulVec_mat] using h

variable [NearlyInternal.ColKernelTheory]

lemma b (y) : f'.raw.b (g.act y) = g.act (f.raw.b y) :=
  b_aux h.reg h.bounded (fun x => congrArg Prod.fst (h.raw x)) y

lemma U (hx : x ∈ f.tube.space) :
    f'.U (g.act x) = g.act (f.U x) := by
  rw [Frame.U, h.J hx, O2.conjugate_inv, h.S hx, h.b, O2.conjugate_mulVec]; rfl

lemma drift (hx : x ∈ f.tube.space) :
    f'.drift (g.act x) = g.act2 (f.drift x) := by
  rw [Frame.drift, Frame.drift, O2.act_two, ← O2.hor_act,
    ← h.U (Tube.axis_mem hx), O2.act_mk3, map_zero]

lemma u (hx : x ∈ f.tube.space) :
    f'.u (g.act x) = g.act (f.u x) := by
  rw [Frame.u, Frame.u, h.U hx, h.drift hx, map_sub, O2.act_inj2]

omit h [NearlyInternal.ColKernelTheory] in
lemma orient_parts (g : O2) (a b c d e) :
    orient g ((a, b), c, d, e) =
      ((g.act2 a, g.act b), g.sign • g.act c, g.sign • g.act d, e) := rfl

/-- Turning respects the entire RHS. -/
lemma rhs (hx : x ∈ f.tube.space) :
    f'.rhs (g.act x) = orient g (f.rhs x) := by
  have N := f.tube.isOpen_space.mem_nhds hx
  rw [Frame.rhs, Frame.rhs, orient_parts]
  refine Prod.ext (Prod.ext (h.drift hx) ?_) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · dsimp only
    rw [h.u hx, map_neg]
    apply congrArg Neg.neg
    apply O2.dirDerivWithin_cov
    filter_upwards [N] with y hy using h.label hy
  · apply O2.ccurl_cov
    filter_upwards [N] with y hy
    rw [h.u hy, h.w hy, O2.cross_cov, h.stress, h.force hy, map_add, map_smul]
  · apply O2.ccurl_cov
    filter_upwards [N] with y hy
    rw [h.u hy, h.m hy, O2.cross_cov]
  · dsimp only
    rw [h.u hx]
    apply congrArg Neg.neg
    apply O2.dirDerivWithin_cov_scalar
    filter_upwards [N] with y hy using h.a hy

end TurnOf

variable [Params] [FarApart] {f : Frame} {s : Straight}

lemma FG.turnOf (h : FG f s) (g : O2) : TurnOf g f (f.orient g) :=
  ⟨rfl, fun {_} _ => stage_act g _ (_, _), rfl, fun {_} _ => state_turn g _ (_, _),
   h.bij_shiftX.1, h.inj_S, h.regular_ω, h.bounded⟩

variable [NearlyInternal.ColKernelTheory] {T : Tube} {σ σ' : Stage} {X X' : State}

lemma orient_rhs_aux (h : State.Good T s X) (r : σ.Good T) (g : O2) :
    EqOn (rhs T (σ.orient g) (X.orient g)) ((rhs T σ X).orient g) T.dom := by
  rintro ⟨δ, x⟩ ⟨hd, hx⟩
  have v : FG ⟨T, σ, X, δ⟩ s := ⟨h, r, hd⟩
  have e := (v.turnOf g).rhs ((space_act g⁻¹).mpr hx)
  rw [O2.act_inv_cancel] at e
  exact e

/-- Congruence for on-domain equality: the turn-by-identity case. -/
lemma congr_rhs_aux (h : State.Good T s X) (r : σ.Good T)
    (e : EqOn X X' T.dom) (q : EqOn σ.Y σ'.Y T.dom) (a : σ.stress = σ'.stress) :
    EqOn (rhs T σ X) (rhs T σ' X') T.dom := by
  rintro ⟨δ, x⟩ ⟨hd, hx⟩
  have v : FG ⟨T, σ, X, δ⟩ s := ⟨h, r, hd⟩
  have t : TurnOf 1 ⟨T, σ, X, δ⟩ ⟨T, σ', X', δ⟩ := by
    refine ⟨rfl, ?_, a.symm, ?_, v.bij_shiftX.1, v.inj_S, v.regular_ω, v.bounded⟩
    · intro y hy
      rw [O2.one_act, O2.one_act]
      exact (q (show (δ, y) ∈ T.dom from ⟨hd, hy⟩)).symm
    · intro y hy
      rw [O2.one_act, orient_one]
      exact (e (show (δ, y) ∈ T.dom from ⟨hd, hy⟩)).symm
  have eqn := t.rhs hx
  rw [O2.one_act, orient_one] at eqn
  exact eqn.symm

end

end HarmonicTransfer.BufferedCylinder.Dynamics

end

end OAI.MathematicalPhysics.NavierStokes
