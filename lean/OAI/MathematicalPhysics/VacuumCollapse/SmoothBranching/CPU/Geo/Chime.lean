module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.Carriage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUPathsLensBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.LocalTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Aperture relay at marked junctions

Cj/Vd prices; stationarity at the final cut (Cj3).

* Projection: express momentum in the outgoing spatial
  chart. Accuracy on the incoming side determines it via
  derivatives of mismatch, in the same units and through
  the same accuracy. Applicable at arbitrary cuts.
* Two-sided tone estimates thus give small transverse
  gradient and pitch ratio near longitudinal gear.
* At marked cuts, we also have a lens model: radial
  coercivity, flat remainder and shape bounds. We show
  that small transverse gradient lets a phase window
  transfer either direction. Inside that window,
  get sharp hardness and good longitudinal gear.
* Hence across marked joints (a `Bell`), window transfers;
  in the window we pay side estimates and keep pitch to
  a mild common accuracy.
* `Whistle.relay`, `Whistle.peal`: propagation through
  an entire marked train.
* Thus `WireAPI`: for a wire travel with integral slip,
  identify schedule; with sharpness (fast kicks of
  exponent .32) and initial aperture, derive the narrow
  estimates.
* For later partial-passage analysis: at a cut with
  incoming traced (`Arcade.turn`), clean mismatch has
  sprocket control. `Stage.stationary` is the projection
  estimate fit for the partial passage.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow Ultra.LocalTactic
  Ultra.LocalTools Ultra.UPar
open Ultra Param Code _root_.Set _root_.Filter Geometry Bichar Pass
open Hb hiding Phase
open Stab (Venue Bench Stock Scope Display generic factory)
open scoped Topology

local notation "ly" => Budget.level YY

open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

attribute [local instance] makeBadges
open scoped CabinActual Marquee Orrery

open scoped _root_.Matrix

/-! ## Projection -/

def cam (Ψ : V 3 → ℝ) (z : V 3) :=
  tx (gear Ψ z) (gradY Ψ z)

lemma cam_apply (Ψ : V 3 → ℝ) (z : V 3) (i : Fin 3) :
    cam Ψ z i = pd i Ψ z + if 0=i then 1 else 0 := by
  cases i using Fin.cases <;> simp [cam, gear, gradY, add_comm]
  exact Ne.symm (Fin.succ_ne_zero _)

lemma flat_loc (β : Face) (z : V 3) :
    β.loc (tx 0 z) = tx (β.center 0) (β.pos 0 z) := by
  simp [Face.loc]

lemma cam_chart {α β : Face} (z : V 3)
    (D : DifferentiableAt ℝ β.loc (tx 0 z))
    (h : DifferentiableAt ℝ α.phase (β.loc (tx 0 z))) :
    cam (β.diff α) z =
      shaft α (β.loc (tx 0 z)) ᵥ* jacmat (β.pos 0) z := by
  rw [flat_loc] at h ⊢
  have dt (s : ℝ) (u : V 3) : DifferentiableAt ℝ (tx s) u :=
    (differentiableAt_const s).tx differentiableAt_id
  have p : DifferentiableAt ℝ (β.pos 0) z := by
    simpa only [Face.sp_loc, sp_tx, tx_zero, Function.comp_def] using!
      (differentiable_sp _).comp z (D.comp z (dt _ _))
  have q := h.comp _ (dt _ _)
  funext i
  rw [cam_apply]
  have rev : β.diff α = fun x => ((α.phase ∘ tx (β.center 0)) ∘ β.pos 0) x - x 0 :=
    funext fun _ => by rw [Face.diff, flat_loc]; rfl
  rw [rev]
  rw [pd_fun_sub (q.comp z p) (by fun_prop), pd_proj,
    sub_add_cancel, pd_comp q p, fderiv_apply_eq_sum_pd]
  unfold Matrix.vecMul dotProduct
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [Function.comp_def]
  rw [pd_tx_right h, jacmat_apply, smul_eq_mul, mul_comm]
  rfl

variable {a d u v : Hy ℝ} {α β : Hy Face} {b : Hy Beam}

structure Stage (b : Hy Beam) (β : Hy Face) : Prop where
  sharp : SharpFace β
  near : Close .fine b.x β.center
  time : Ev (b.time = β.center 0)

def row (β : Face) (b : Beam) := sp b.k ᵥ* panelJac β b.x

namespace Stage
variable (h : Stage b β)
include h

lemma chart : Ev (β.chart b.x = tx 0 (β.uv b.x)) := by
  filter_upwards [h.time] with _ e
  change b.x 0 = _ at e
  simp [Face.chart,e]

lemma chart_dim : Dim (β.chart b.x) := Dim.of_norm (h.sharp.chart_small h.near)

lemma dim : Dim (β.uv b.x) := by
  simpa only [Face.sp_chart] using h.chart_dim.sp

lemma loc : Ev (β.loc (tx 0 (β.uv b.x)) = b.x) :=
  filter_all _ => ¡(h.chart) ▸ ¡(h.sharp.left.halo h.near)

lemma relay (α : Hy Face) :
    Ev (α.phase b.x = β.phase b.x + β.diff α (β.uv b.x)) :=
  h.loc.mono fun l => by rw [Face.diff, l, Face.fst_uv, add_sub_cancel]

variable [Scale]

lemma quote (k : Tone a b α u) :
    Close k.tier.dust (u⁻¹ • row β b) (shaft α b.x ᵥ* panelJac β b.x) := by
  simpa only [Matrix.smul_vecMul] using! k.spatio.mul_row (Shaft.panel_lim h.sharp h.near)

lemma cam_eq (k : Tone a b α u) :
    Ev (shaft α b.x ᵥ* panelJac β b.x = cam (β.diff α) (β.uv b.x)) := by
  have hd := h.sharp.loc_diff.halo_zero h.chart_dim.norm
  have w := ((k.sharp.phase.halo k.near).of_le FacePatch.one_le_J).cd
  filter_upwards [hd, w, h.loc, h.chart, h.time] with _ hd w l c t
  change b.x 0 = _ at t
  rw [c] at hd
  rw [cam_chart _ hd (by rw [l]; exact w.differentiableAt (by simp)), l, panelJac, t, sub_self]

lemma income (k : Tone a b α u) :
    Close k.tier.dust (u⁻¹ • row β b) (cam (β.diff α) (β.uv b.x)) :=
  (h.quote k).trans (.of_eq (h.cam_eq k))

lemma outgoing (k : Tone a b β v) :
    Close k.tier.dust (v⁻¹ • row β b) arm :=
  (h.quote k).trans (.of_eq (Shaft.panel h.sharp h.near))

end Stage

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x y : Hy E} {δ : Dust}

lemma Close.scale (h : Close δ x y) (k : Lim u) : Close δ (u • x) (u • y) := by
  unfold Close
  simp only [← smul_sub, norm_smul, Real.norm_eq_abs]
  exact (h.val.mul k.abs).congr (.of_forall (mul_comm ..))

lemma Close.weight (h : Close δ u v) (k : Lim ‖x‖) : Close δ (u • x) (v • x) := by
  unfold Close
  simp only [← sub_smul, norm_smul]
  exact h.val.mul k

end

variable {Ψ : Hy (V 3 → ℝ)} {z : Hy (V 3)}

section
variable [Scale]

def Residue (a : Hy ℝ) (Ψ : Hy (V 3 → ℝ)) (z : Hy (V 3)) (c : Hy ℝ) :=
  Charge a ‖gradY Ψ z‖ ∧ Charge a (gear Ψ z - c)

lemma Residue.of (t : Tier a) (k : Close t.dust (cam Ψ z) (u • arm)) :
    Residue a Ψ z u := by
  have e : Ev (u • arm = tx u 0) := .of_forall (by
    intro; funext i
    cases i using Fin.cases <;> simp [arm])
  have j := k.trans (.of_eq e)
  have h := j.time.real
  have g := j.sp
  simp only [cam, sp_tx, tx_zero] at h g
  exact ⟨g.zero,h⟩

lemma Stage.residue (h : Stage b β) (k : Tone a b α u) (q : Tone a b β v) :
    Residue a (β.diff α) (β.uv b.x) (u⁻¹ * v) := by
  have m : Lim (u⁻¹ * v) := by unfold Lim; ugrow [k.amp, q.amp]
  refine Residue.of k.tier ((h.income k).symm.trans ((Close.of_eq ?_).trans
    ((h.outgoing q).scale m)))
  exact q.pos.mono fun p => by rw [mul_smul, smul_inv_smul₀ p.ne']

end

/-! ### Partial-cut stationarity -/

lemma Close.like {δ : Dust} (h : Close δ u v) (k : 1 ≲[ly] u) : Like δ u v :=
  Like.of_close (by simp only [Real.norm_eq_abs]; ugrow [k]) h

lemma Like.real {δ : Dust} (h : Like δ u v) : u ≐[ly] v := by
  have k := h.mag
  simp only [Real.norm_eq_abs] at k
  ugrow [k]

section
variable [Scale]

lemma tooth (h : Sprocket Ψ) (k : Dim z) : gear Ψ z ≐[ly] 1 := by
  have jet (x : Hy (V 3)) (d : Dim x) : JetAt ly 1 1 (gear Ψ) x :=
    (JetAt.const (by simp; exact .refl _)).add
      (((h.jet _ d.norm).of_le (by upar)).pd 0)
  have c : Close .fine (gear Ψ z) (gear Ψ 0) :=
    (Close.val k).down (halo_lipschitz jet k (Close.refl (d := .fine) _))
  have s := (jet z k).val
  simp only [Real.norm_eq_abs] at s
  ugrow [(c.symm.like h.gear).real, s, h.gear]

def leanRow (r : V 3) := (r 0)⁻¹ • sp r

variable {y : Hy (V 2)} {r : Hy (V 3)}

lemma lean_error (t : Tier a) (k : Dim z) (g : Sprocket Ψ)
    (c : Close t.dust (u⁻¹ • r) (cam Ψ z)) (e : Close t.dust (leanRow r) y)
    (w : Lim ‖y‖) :
    Charge a ‖gradY Ψ z - gear Ψ z • y‖ := by
  let s : Hy ℝ := u⁻¹ * r 0
  have p : Close t.dust s (gear Ψ z) := c.time
  have m := tooth g k
  have q := p.symm.like m.2
  have eq : Ev (sp (u⁻¹ • r) = s • leanRow r) := by
    filter_upwards [q.ne] with _ n
    have n : r 0 ≠ 0 := (mul_ne_zero_iff.mp n).2
    rw [leanRow, show s = u⁻¹ * r 0 from rfl, mul_smul, smul_inv_smul₀ n]
    rfl
  have j := c.sp.symm.trans (.of_eq eq)
  simp only [cam, sp_tx] at j
  exact j.trans ((e.scale (q.real.2.trans m.1)).trans (p.weight w))

variable {m : Hy Met} {s : Hy Sash} {f : Hy Track}

omit [Scale] in
lemma cut_lean (m : Met) (s : Sash) (f : Track) :
    leanRow (row s.face (f.beam m s.time)) = s.angle f := by
  simp only [row, panelJac, beam_k, sp_cov]
  rw [show (f.beam m s.time).x 0 = s.face.center 0 by rfl, sub_self]
  rfl

lemma Stage.stationary (h : Stage (f.beam m s.time) s.face)
    (k : Tone a (f.beam m s.time) α u) (g : Sprocket (s.face.diff α))
    (w : Lim ‖y‖) (e : Charge a ‖s.angle f - y‖) :
    Dim (s.window f) ∧
      Charge a ‖gradY (s.face.diff α) (s.window f) - gear (s.face.diff α) (s.window f) • y‖ :=
  ⟨h.dim, lean_error k.tier h.dim g (h.income k) ((Close.of_eq
    (.of_forall (cut_lean ..))).trans e) w⟩

end

/-! ## Coercivity in a phase window

At point z with transverse gradient costing a (the toll),
write u = first coordinate.

* `Toll.bite`: hard liabilities if the high-order power
  of u is covered.
* `Toll.price`: both mismatch and its first (u) partial are
  paid if the square of u, shift budget and toll are
  covered. (For the partial we exploit even the large
  exponent on u in the lens model.)
* Thus in a phase window (either direction), we win the
  liabilities and first partial. In the reverse transfer,
  absorb the square of u.
-/

/- Relay between u and u + Ψ. Absorb high powers of u
by working modulo an arbitrary dust cut enlarged
to include everything strictly below |u|. -/

def Dust.slack (δ : Dust) (u : Hy ℝ) (p : u ≺[ly] 1) : Dust where
  Has x := δ.Has x ∨ x ≺[ly] u
  zero := .inl δ.zero
  small h := h.elim (δ.small ·) (fun k => by ugrow [k,p])
  lesser h e := h.imp (δ.lesser · e) (fun k => by ugrow [k,e])

lemma Dust.slack_sq (δ : Dust) (p : u ≺[ly] 1) :
    (δ.slack u p).Has (|u| ^ 2) := by
  by_cases g : Ev (u = 0)
  · exact .of_eq_zero (g.mono fun e => by simp [e])
  right
  ugrow [p, ev_not.mpr g]

lemma Dust.relay (δ : Dust) (p : u ≺[ly] 1)
    (k : ∀ ε : Dust, (∀ x : Hy ℝ, δ.Has x → ε.Has x) → ε.Has (|u|^2) → ε.Has v) :
    δ.Has (u+v) ↔ δ.Has u := by
  constructor
  · intro h
    have j := k _ (fun _ => Or.inl) (δ.slack_sq p)
    have m : (δ.slack u p).Has (u+v) := Or.inl h
    have z : (δ.slack u p).Has u := by simpa using m.sub j
    exact z.resolve_right fun e => e (.refl _)
  · intro h
    refine h.add (k _ (fun _ => id) ?_)
    simp only [sq]
    exact h.abs.mul h.abs.lim

private lemma abs_add_le_of_abs_le {x y u v : ℝ} (h : |x| ≤ u) (g : |y| ≤ v) :
    |x+y| ≤ u+v := (abs_add_le ..).trans (add_le_add h g)

lemma base_le (n : ℕ) (y : V 2) : |focusBase n y| ≤ 4 * ‖y‖ ^ n := by
  have a : |y 0| ≤ ‖y‖ := norm_le_pi_norm y 0
  have b : |y 1| ≤ ‖y‖ := norm_le_pi_norm y 1
  have q (x : ℝ) (k : |x| ≤ ‖y‖) : |x ^ n| ≤ ‖y‖ ^ n := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) k n
  unfold focusBase
  rw [show 4 * ‖y‖ ^ n = ‖y‖ ^ n + ‖y‖ ^ n + ‖y‖ ^ n + ‖y‖ ^ n by ring]
  refine abs_add_le_of_abs_le (abs_add_le_of_abs_le (abs_add_le_of_abs_le
    (q _ a) (q _ b)) (q _ ?_)) (q _ ?_) <;>
      rw [abs_le] <;> constructor <;> linarith only [abs_le.mp a, abs_le.mp b]

lemma rad2_le (y : V 2) : |rad2 y| ≤ 2 * ‖y‖ ^ 2 := by
  have q (i) : |y i ^ 2| ≤ ‖y‖ ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm y i) 2
  rw [two_mul]
  exact abs_add_le_of_abs_le (q _) (q _)

lemma facet (f : Focus) (z : V 3) :
    f.poly z = focusBase f.D (sp z)
      + (((z 0 ^ (2*f.m) + f.defocus) + f.quad) * rad2 (sp z) + f.lin * (sp z) 0)
      + (f.shift + f.dil * z 0) := rfl

lemma pd_poly (f : Focus) (z : V 3) :
    pd 0 f.poly z = (↑(2*f.m) : ℝ) * (z 0 ^ (2*f.m-1)) * rad2 (sp z) + f.dil := by
  rw [← tx_sp z, sp_tx, tx_zero]
  apply (hasDerivAt_tx_left (LensBounds.poly_diff ..)).unique
  have h : HasDerivAt (fun t => f.dil * t) f.dil (z 0) := by
    simpa using (hasDerivAt_id' (z 0)).const_mul f.dil
  simp only [facet, sp_tx, tx_zero]
  have d := ((hasDerivAt_pow (2*f.m) (z 0)).add_const f.defocus).add_const f.quad
  exact ((((d.mul_const _).add_const _).const_add _).fun_add (h.const_add _))

variable {ε : Dust} {F : Hy Focus}

lemma Dust.Has.tail {m n : Hy ℕ} (h : ε.Has (u ^ m))
    (k : Ev (|u| ≤ 1)) (e : Ev (m ≤ n)) : ε.Has (u ^ n) :=
  h.down (.of_abs_le (filter_all _ => by
    rw [abs_pow, abs_pow]
    exact pow_le_pow_of_le_one (abs_nonneg _) ¡k ¡e))

lemma pow_pair (n : ℕ) (z : V 3) : ‖z‖ ^ n ≤ ‖sp z‖ ^ n + |z 0| ^ n := by
  rw [← tx_sp z, norm_tx, sp_tx, tx_zero, Real.norm_eq_abs]
  rcases max_choice |z 0| ‖sp z‖ with e | e <;> rw [e] <;> simp

lemma split_hard (F : Focus) (z : V 3) (d : 2 ≤ F.D) (k : 0 ≤ F.defocus) :
    ‖sp z‖^F.D ≤ F.hard z * ‖sp z‖^2 ∧
      F.defocus * ‖sp z‖^2 ≤ F.hard z * ‖sp z‖^2 := by
  have p : ‖sp z‖^F.D = ‖sp z‖^(F.D-2) * ‖sp z‖^2 := by
    rw [← pow_add, Nat.sub_add_cancel d]
  rw [p, Focus.hard]
  constructor
  · gcongr
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right k)
  · gcongr
    exact le_add_of_nonneg_left (by positivity)

lemma rad_bound (y : Hy (V 2)) : rad2 y ≲[ly] ‖y‖^2 := by
  have k : Ev (|rad2 y| ≤ 2 * ‖y‖^2) := .of_forall (rad2_le _)
  ugrow [k]

lemma base_bound (n : Hy ℕ) (y : Hy (V 2)) : focusBase n y ≲[ly] ‖y‖^n := by
  have k : Ev (|focusBase n y| ≤ 4 * ‖y‖^n) := .of_forall (base_le ..)
  ugrow [k]

lemma Dust.Has.scale (h : ε.Has v) (k : Lim u) : ε.Has (u*v) :=
  (h.mul k).congr (.of_forall (mul_comm ..))

lemma pd_gap (f g : V 3 → ℝ) (z : V 3) :
    |pd 0 f z - pd 0 g z| ≤ ‖fderiv ℝ f z - fderiv ℝ g z‖ := by
  simpa [pd,Pi.norm_single] using (fderiv ℝ f z - fderiv ℝ g z).le_opNorm (Pi.single 0 1)

section
variable [Scale]

/-- Marked shape, also used on clean plate. -/
structure Wheel (F : Hy Focus) (Ψ : Hy (V 3 → ℝ)) : Prop where
  ok : Scale.Ok
  shape : ShapeOK F
  like : LensLike F Ψ
  index : Ev (giant 1000 ≤ F.m)
  shift : Charge σR F.shift
  dil : Charge 0.8 F.dil

/-- Stationary through cost a. -/
structure Toll (a : Hy ℝ) (F : Hy Focus) (Ψ : Hy (V 3 → ℝ)) (z : Hy (V 3)) : Prop where
  cost : Flash a
  wheel : Wheel F Ψ
  dim : Dim z
  grad : Charge a ‖gradY Ψ z‖

/-- Hardness liabilities from radial coercivity. -/
def Bite (ε : Dust) (F : Hy Focus) (z : Hy (V 3)) :=
  ε.Has (‖sp z‖^D) ∧ ε.Has (F.defocus * ‖sp z‖^2)

namespace Wheel
variable (h : Wheel F Ψ)
include h

lemma patch (k : Dim z) : ∃ r : Hy ℝ, LensPatch F Ψ r ∧ Ev (‖z‖ < r) := by
  obtain ⟨r,s,p,w⟩ := h.like.patch h.shape h.ok
  refine ⟨r,w,?_⟩
  simpa using! (Close.norm k).lt s p

lemma deriv (k : Dim z) (p : ε.Has (‖z‖^(J-1))) :
    ε.Has (pd 0 Ψ z - pd 0 F.poly z) :=
  have ⟨_,w,m⟩ := h.patch k
  ((p.down (w.mismatch_deriv m)).of_le (.of_forall (abs_nonneg _))
    (.of_forall (pd_gap ..))).of_abs

lemma turn : Sprocket Ψ := by
  refine ⟨fun z k => ?_, ?_, .inl ⟨_, h.shape, h.index, h.like⟩⟩
  · obtain ⟨_,w,m⟩ := h.patch (Dim.of_norm k)
    exact (w.jets z m).of_le (by upar)
  · have d : Dust.fine.Has (‖(0:V 3)‖^(J-1)) :=
      Dust.Has.of_eq_zero ((show Ev (J-1 ≠ 0) by upar).mono fun e => by simp [e])
    have c := h.deriv (Close.refl _) d
    have g : Ev (pd 0 F.poly 0 = F.dil) := .of_forall (by
      intro; simp [pd_poly,rad2])
    unfold gear
    ugrow [c.tiny, g, h.shape.dil]

end Wheel

namespace Toll
variable (h : Toll a F Ψ z)
include h

lemma small : Ev (|‖sp z‖| ≤ 1) ∧ Ev (|z 0| ≤ 1) := by
  constructor
  · simpa using h.dim.sp.le (.const 1) (.of_forall one_pos)
  · exact h.dim.time.le (.const 1) (.of_forall one_pos)

/-- Wider than the cost cut. -/
def Tolerates (ε : Dust) (d : Hy ℝ) :=
  ∀ x : Hy ℝ, Charge d x → ε.Has x

lemma bite (k : Tolerates ε a) (p : ε.Has (|z 0|^(J-1))) : Bite ε F z := by
  have pays (d : Hy ℝ) (v : Ev (0.32 ≤ d)) : ε.Has (hh ^ d) :=
    k _ (Charge.mono (Budget.Bound.refl _) h.cost.ok (ev_chain h.cost.high v))
  obtain ⟨_,w,m⟩ := h.wheel.patch h.dim
  have g := w.radial (u := z 0) (x := sp z) (by simpa only [tx_sp] using m)
  simp only [tx_sp] at g
  have j := h.dim.sp.norm.bound
  have y := ((((k _ h.grad).add ((pays _ (by upar)).add p)).add
    ((pays _ (by upar)).mul j)).down g).mul j
  have y' : ε.Has (F.hard z * ‖sp z‖^2) := by simpa only [sq, ← mul_assoc] using y
  have s := h.wheel.shape
  constructor
  · refine y'.of_le (.of_forall (by intro; positivity)) ?_
    filter_upwards [s.degree, s.defocus_nonneg, show Ev (2 ≤ D) by upar] with _ e k d
    rw [← e] at d ⊢
    exact (split_hard _ _ d k).1
  · refine y'.of_le (s.defocus_nonneg.mono fun k => mul_nonneg k (sq_nonneg _)) ?_
    filter_upwards [s.degree, s.defocus_nonneg, show Ev (2 ≤ D) by upar] with _ e k d
    exact (split_hard _ _ (e.symm ▸ d) k).2

lemma rad_lim : Lim (rad2 (sp z)) := by
  unfold Lim
  ugrow [rad_bound (sp z), h.dim.sp.norm]

lemma also (k : Tolerates ε σR) : Tolerates ε a :=
  fun _ c => k _ (c.mono h.cost.ok (by upar [h.cost.low]))

lemma dilation (k : Tolerates ε σR) : ε.Has F.dil :=
  k _ (h.wheel.dil.mono h.cost.ok (by upar))

lemma poly (k : Tolerates ε σR) (p : ε.Has ((z 0)^2)) (b : Bite ε F z) :
    ε.Has (F.poly z) := by
  have s := h.wheel.shape
  have x := p.tail h.small.2 (s.two_le.mono fun g => show 2 ≤ 2*F.m by omega)
  have l := k _ (Charge.mono (s.lin.mono level_le_sub) h.cost.ok (by upar))
  have q := k _ (Charge.mono (s.quad.mono level_le_sub) h.cost.ok (by upar))
  have base : ε.Has (focusBase F.D (sp z)) :=
    (b.1.congr (s.degree.mono fun e => by rw [e])).down (base_bound ..)
  have col := (x.mul h.rad_lim).add
    (b.2.down ((Budget.Bound.refl _).mul (rad_bound _)))
  have j := col.add (q.mul h.rad_lim)
  simp only [facet, add_mul]
  exact (base.add (j.add (l.mul h.dim.sp.time.real.bound))).add
    ((k _ h.wheel.shift).add ((h.dilation k).mul h.dim.time.real.bound))

lemma pd (k : Tolerates ε σR) (p : ε.Has ((z 0)^2)) : ε.Has (SmoothBranching.pd 0 F.poly z) := by
  have s := h.wheel.shape
  have x := p.tail h.small.2 (s.two_le.mono fun g => show 2 ≤ 2*F.m-1 by omega)
  have c := (s.stdM.map (fun j => (↑(2*j) : ℝ))).level_bound
  exact (((x.scale c).mul h.rad_lim).add (h.dilation k)).congr (.of_forall (pd_poly ..).symm)

lemma price (k : Tolerates ε σR) (q : ε.Has (|z 0|^2)) :
    ε.Has (Ψ z) ∧ ε.Has (SmoothBranching.pd 0 Ψ z) := by
  have p := q.congr (.of_forall (sq_abs _))
  have r : ε.Has (|z 0|^(J-1)) :=
    q.tail (by simpa using h.small.2) (by upar)
  have b := h.bite (h.also k) r
  have d : ε.Has (‖z‖^(J-1)) :=
    ((b.1.tail h.small.1 (by upar)).add r).of_le
      (.of_forall (by intro; positivity)) (.of_forall (pow_pair ..))
  have d' : ε.Has (‖z‖^J) :=
    d.tail (by simpa using h.dim.le (.const 1) (.of_forall one_pos)) (.of_forall (Nat.sub_le ..))
  constructor
  · obtain ⟨_,w,m⟩ := h.wheel.patch h.dim
    simpa using (d'.down (w.mismatch m)).add (h.poly k p b)
  · simpa using (h.wheel.deriv h.dim d).add (h.pd k p)

end Toll
end

/-! ### Phase-window levels -/

structure Shutter (d : Hy ℝ) : Prop where
  std : Std YY d
  low : Ev (0.4 * σ0 ≤ d)
  high : Ev (d ≤ σR)

section
variable [Scale]

lemma Shutter.tier (k : Shutter d) (ok : Scale.Ok) : Tier d :=
  Tier.make ok k.std (by upar [k.low])

lemma Shutter.allows (k : Shutter d) (m : Flash a) : Ev (d ≤ a) := by
  upar [k.high, m.low]

lemma Charge.power {c : Hy ℝ} (h : Charge d u) (ok : Scale.Ok)
    (s : Std YY c) (p : Ev (0 ≤ c)) :
    Charge (d*c) (u ^ c) :=
  Budget.Bound.trans
    (Budget.Bound.rpow h sub_powers s p ((ok.rpow_pos d).mono (·.le)))
    (.of_ev_eq (ok.pos.mono fun e => (Real.rpow_mul e.le _ _).symm))

lemma Charge.root (h : Charge a (u ^ D)) (ok : Scale.Ok) (p : Ev (0 ≤ u)) :
    Charge (a*ι) u := by
  have k : Ev (u = (u ^ D) ^ ι) :=
    filter_all _ => (Real.pow_rpow_inv_natCast ¡p ¡(show Ev (D ≠ 0) by upar)).symm
  exact Budget.Bound.trans (.of_ev_eq k) (h.power ok (by upar) (by upar))

lemma Charge.amplify (h : Charge d u) (k : Shutter d) (m : Flash a) :
    Charge a (|u| ^ (J-1)) := by
  have g := Charge.power (Budget.Bound.abs h) m.ok
    (show Std YY (↑(J-1 : ℕ) : Hy ℝ) by upar) (by upar)
  have e : Ev (0.32 ≤ 0.4*σ0 * ↑(J-1 : ℕ)) := by upar
  have f : Ev (a ≤ d * ↑(J-1 : ℕ)) :=
    filter_all _ => ((¡(m.high)).trans ¡e).trans
      (mul_le_mul_of_nonneg_right ¡(k.low) (Nat.cast_nonneg _))
  simpa only [Real.rpow_natCast] using g.mono m.ok f

namespace Toll
variable (h : Toll a F Ψ z) (k : Shutter d)
include h k

lemma shutter : Tolerates (k.tier h.cost.ok).dust σR :=
  fun _ c => c.mono h.cost.ok k.high

lemma relay :
    Charge d (z 0 + Ψ z) ↔ Charge d (z 0) :=
  (k.tier h.cost.ok).dust.relay h.dim.time.real
    (fun _ m p => (h.price (fun _ c => m _ (h.shutter k _ c)) p).1)

lemma gear_one (p : Charge d (z 0)) :
    Charge d (gear Ψ z - 1) := by
  have t := ((k.tier h.cost.ok).pay p).abs
  have g := (h.price (h.shutter k) (by simpa [sq] using t.mul t.lim)).2
  simpa only [gear, add_sub_cancel_left] using! g

lemma liable (p : Charge d (z 0)) : Bite h.cost.tier.dust F z :=
  h.bite (fun _ c => c) (p.amplify k h.cost)

end Toll
end

/-! ## In the station -/

variable {τ : Hy Trial} {e : Hy Link}

lemma m_lower : Ev (∀ a, giant 1000 ≤ apM a) := by
  have hw : Ev (giant 1000 ≤ mW) := by upar
  have hi : Ev (giant 1000 ≤ mI) := by upar
  have hr : Ev (giant 1000 ≤ mR) := by upar
  have hs : Ev (giant 1000 ≤ mS) := by upar
  have hf : Ev (giant 1000 ≤ mF) := by upar
  have he : Ev (giant 1000 ≤ mE) := by upar
  filter_upwards [hw, hi, hr, hs, hf, he] with _ _ _ _ _ _ _ a
  cases a <;> assumption

lemma wheel [Cal.Device] [Cal.Program] [Built] [Scale] (h : Trial.Live τ)
    (k : Ev (e ∈ circuit.links)) (w : LensLike (τ.focus e) Ψ) :
    Wheel (τ.focus e) Ψ :=
  ⟨h.ok, h.shapeOK k, w, filter_all _ => by rw [(¡(h.lens k)).m]; exact (¡m_lower) _,
    (h.shift k).mono level_le_sub, (h.dil k).mono level_le_sub⟩

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Orrery] [Scale]

lemma Arcade.turn {c : Hy Arc} (h : Arcade τ c) (k : Trial.Live τ)
    (p : Ev c.Fired) :
    Sprocket (c.r.clean.diff c.l.clean) := by
  by_cases m : Ev c.marked
  · have g := h.marked m
    uswap (wheel k h.valid ((ColorsOK.focused k c.spark.echo).lens h.valid)).turn
    exact filter_all _ => congrArg₂ Face.diff
      (¡(g.2.mint.face)).symm (¡(g.1.mint.face)).symm
  exact (h.unmarked m).turn p

end

/-! ### Bell estimates -/

section
variable [Scale]

lemma Stage.pitch (h : Stage b β) (k : Tone d b α u) (q : Tone d b β v)
    (e : Charge d (gear (β.diff α) (β.uv b.x) - 1)) :
    Tone d b β u := by
  have j := Close.of_real (k.tier.pay (h.residue k q).2)
  have l := (Close.of_real (k.tier.pay e)).symm.trans j
  have g := (l.like (.refl _)).smul_same (k.pos.mono (·.ne'))
  simp only [smul_eq_mul, mul_one] at g
  exact q.pitch (g.trans (.of_eq g.ne (k.pos.mono fun p =>
    mul_inv_cancel_left₀ p.ne' v))).symm k.pos

omit [Scale] in
lemma Dust.Has.close_real (k : ε.Has u) : Close ε u 0 := Close.of_zero k.abs

lemma Tone.central (q : Tone d b β v) (c : Close q.tier.dust b.x β.center) :
    Glint q.tier.dust b β.stamp :=
  have s := Like.of_close q.size.2 (Slope.close q.sharp q.near c)
  have i := (q.like.trans s).dirErr
  .mk c (Dust.Has.axisErr (i.congr
    (q.pos.mono fun p => dirErr_smul (inv_pos.mpr p) ..)))

lemma Stage.centered (h : Stage b β) (k : Rings d b β)
    (c : Ev (β.phase β.center = 0))
    (p : Window d b β) (y : Charge d ‖β.side (sp b.x)‖) :
    Charge d (b.gap β.stamp) := by
  obtain ⟨v, q⟩ := k
  refine q.central ((Close.val ?_).down (h.sharp.chart_gap h.near
    (Close.refl (d := .fine) _)).2)
  simp only [Face.chart, Face.uv, sub_self]
  exact Close.tx
    (.of_eq (h.time.mono sub_eq_zero.mpr))
    (((q.tier.pay p).close_real.trans (.of_eq (eq_ev_symm c))).tx
      ((Close.of_zero (q.tier.pay y)).trans (.of_eq (eq_ev_symm h.sharp.side_center))))

lemma Rings.mono (k : Rings a b α) (t : Tier d) (e : Ev (d ≤ a)) :
    Rings d b α :=
  have ⟨_, q⟩ := k
  ⟨_, q.mono t e⟩

end

variable {f : Hy Track} {P : Hy Spark}

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Orrery] [Scale]

abbrev beacon [UIdx] (P : Spark) := actual (cal.label P.echo)

namespace Bell
variable (h : Bell τ a f P)
include h

lemma native : NearTime P.time (cal.time P.echo) :=
  h.valid.anchors.symm.near h.cost.ok

lemma calendar : AliveCycle P.echo := h.era.cycle h.native

omit [Cal.Program] [Bench] [Stock] [Venue] [Scope] [Stone] [Colors] [Orrery] in
lemma stage : Stage (f.beam g₀ P.time) P.face :=
  have ⟨_, q⟩ := h.right
  ⟨q.sharp, q.near, .of_forall rfl⟩

lemma toll :
    Toll a ((beacon P).focus P.link) (P.face.diff (farFace P)) (P.face.uv (f.x P.time)) :=
  have ⟨_, k⟩ := h.left
  have ⟨_, q⟩ := h.right
  ⟨h.cost, wheel h.calendar.live h.valid ((RibbonsOK.focused h.calendar).lens h.valid),
    h.stage.dim, (h.stage.residue k q).1⟩

lemma relay (s : Shutter d) :
    Window d (f.beam g₀ P.time) (farFace P) ↔ Window d (f.beam g₀ P.time) P.face := by
  unfold Window
  have e := h.stage.relay (farFace P)
  exact Iff.trans ⟨fun k => Budget.Bound.trans (.of_ev_eq (eq_ev_symm e)) k,
    fun k => Budget.Bound.trans (.of_ev_eq e) k⟩ (h.toll.relay s)

variable (s : Shutter d) (p : Window d (f.beam g₀ P.time) P.face)
include s p

lemma pitch (k : Tone d (f.beam g₀ P.time) (farFace P) u) :
    Tone d (f.beam g₀ P.time) P.face u :=
  have ⟨_, q⟩ := h.right.mono k.tier (s.allows h.cost)
  h.stage.pitch k q (h.toll.gear_one s p)

lemma liabilities :
    Charge a (‖P.face.side (sp (f.x P.time))‖ ^ D) ∧
      Charge a (τ.Q P.link.src.bank * ‖P.face.side (sp (f.x P.time))‖ ^ 2) := by
  let b : Hy Bool := P.link.src.bank
  have q := h.cost.ok.negl_iff.mp ((h.era.close h.native).Q b) 0.32 (.const _)
  have e : Ev (((beacon P).focus P.link).defocus = (beacon P).Q b) :=
    (h.calendar.live.lens h.valid).mono Trial.Lens.defocus
  have x := h.toll.liable s p
  have l := h.toll.dim.sp.norm.bound
  simp only [Bite, Face.uv, sp_tx] at x l
  have i := (h.cost.tier.pay (Charge.mono q h.cost.ok h.cost.high)).mul
    (by simpa using l.pow 2)
  refine ⟨x.1, (x.2.sub i).congr ?_⟩
  exact e.mono fun g => by rw [g, sub_mul, sub_sub_cancel]

lemma centered : Charge (0.60 * σpin * ι) (P.gap f) := by
  have ok := h.cost.ok
  have t : Tier (0.60 * σpin * ι) := Tier.make ok (by upar) (by upar)
  have e : Ev (0.60 * σpin * ι ≤ a * ι) :=
    have e : Ev (0.60 * σpin ≤ a) := by upar [h.cost.low]
    filter_all _ => mul_le_mul_of_nonneg_right ¡e ¡(show Ev (0 ≤ ι) by upar)
  refine h.stage.centered (h.right.mono t (by upar [h.cost.low]))
    ?_ (p.mono ok (by upar [s.low]))
    (((h.liabilities s p).1.root ok (.of_forall (norm_nonneg _))).mono ok e)
  exact filter_all _ => (¡((RibbonsOK.sharp h.calendar).phase_stable)) _ ¡(h.valid)

end Bell
end

/-! ## Relay all along a fast coach -/

section
variable [Scale]

/-- Window and pitch. -/
def Peal (d : Hy ℝ) (b : Hy Beam) (α : Hy Face) (u : Hy ℝ) :=
  Window d b α ∧ Tone d b α u

@[local_rule] lemma locPeal : local_pred% YY Peal := by show_local

lemma Rings.opening (k : Rings a b α) (g : Shutter d) (m : Flash a) :
    Window d b α ↔ ∃ u : Hy ℝ, Peal d b α u :=
  have ⟨_,q⟩ := k.mono (g.tier m.ok) (g.allows m)
  ⟨fun h => ⟨_,h,q⟩, fun ⟨_,h⟩ => h.1⟩

variable {c : Hy Beam}

lemma peal_iff (p : Window d b α ↔ Window d c β)
    (l : Rings d b α)
    (q : Window d c β → ∀ v : Hy ℝ, Tone d b α v → Tone d c β v) :
    Peal d b α u ↔ Peal d c β u :=
  have ⟨_,k⟩ := l
  ⟨fun h => ⟨p.mp h.1, q (p.mp h.1) _ h.2⟩,
    fun h => ⟨p.mpr h.1, k.pitch ((q h.1 _ k).unison h.2) h.2.pos⟩⟩

lemma Invoice.peal (h : Invoice a b α c β) (g : Shutter d) (m : Flash a) :
    Peal d b α u ↔ Peal d c β u :=
  have ⟨_, k, _⟩ := h.1
  peal_iff (h.window m.ok (g.allows m))
    ⟨_, k.mono (g.tier m.ok) (g.allows m)⟩ (fun _ _ => h.carry (g.allows m))

lemma peal_ev (e : Ev (b=c)) (j : Ev (α=β)) :
    Peal d b α u ↔ Peal d c β u := by
  constructor
  · intro g
    uswap g; exact filter_all _ => by rw [¡e, ¡j]
  · intro g
    uswap g; exact filter_all _ => by rw [¡e, ¡j]

end

variable {l r : Hy ℝ} {x y : Hy Coupon} {s : Hy Train} {k : Hy ℕ}

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Orrery] [Scale]

lemma Bell.peal (h : Bell τ a f P) (g : Shutter d) :
    Peal d (f.beam g₀ P.time) (farFace P) u ↔ Peal d (f.beam g₀ P.time) P.face u :=
  peal_iff (h.relay g) (h.left.mono (g.tier h.cost.ok) (g.allows h.cost))
    (fun p _ => h.pitch g p)

namespace Whistle
variable (h : Whistle τ a l r f x y s)
include h

lemma on_left (j : Ev (k < s.n)) :
    Peal d (f.beam g₀ (s.seam (k+1))) (s.rc y k).face u ↔
      Peal d (f.beam g₀ (s.spark k).time) (farFace (s.spark k)) u :=
  peal_ev ((h.coach.time j).mono (congrArg _)) ((Train.prior y j).mono (congrArg _))

lemma on_right (j : Ev (k < s.n)) :
    Peal d (f.beam g₀ (s.seam (k+1))) (s.lc x (k+1)).face u ↔
      Peal d (f.beam g₀ (s.spark k).time) (s.spark k).face u :=
  peal_ev ((h.coach.time j).mono (congrArg _)) (eq_ev _)

variable (g : Shutter d)
include g

lemma depart (j : Ev (k ≤ s.n)) :
    Peal d (f.beam g₀ l) x.face u ↔ Peal d (f.beam g₀ (s.seam k)) (s.lc x k).face u :=
  scan_up h.coach.run.path.std
    (fun k => Peal d (f.beam g₀ l) x.face u ↔ Peal d (f.beam g₀ (s.seam k)) (s.lc x k).face u)
    (by show_local)
    (peal_ev ((eq_ev_symm h.coach.run.path.left).mono (congrArg _)) (eq_ev _))
    (fun _ e ih => ih.trans (((h.invoice (ev_lt_le e)).peal g h.cost).trans
      ((h.on_left e).trans (((h.bell e).peal g).trans (h.on_right e).symm))))
    j

lemma peal :
    Peal d (f.beam g₀ l) x.face u ↔ Peal d (f.beam g₀ r) y.face u :=
  have e := ev_refl s.n
  (h.depart g e).trans (((h.invoice e).peal g h.cost).trans
    (peal_ev (h.coach.run.path.right.mono (congrArg _)) ((Train.final ..).mono (congrArg _))))

lemma relay :
    Window d (f.beam g₀ l) x.face ↔ Window d (f.beam g₀ r) y.face :=
  (h.left.opening g h.cost).trans
    ((exists_congr fun _ => h.peal g).trans (h.right.opening g h.cost).symm)

lemma joint (j : Ev (k < s.n)) :
    Peal d (f.beam g₀ l) x.face u ↔ Peal d (f.beam g₀ (s.spark k).time) (s.spark k).face u :=
  (h.depart g j).trans (h.on_right j)

end Whistle
end

/-! ## Narrow wires -/

@[upar_def] abbrev slit : Hy ℝ := 0.65 * σ0

lemma shutter_slit : Shutter slit := ⟨by upar, by upar, by upar⟩

section
variable [Scale]

lemma Rings.lock (h : Rings 0.32 b α) (k : Peal slit b α u) : Locked b α u :=
  have ⟨_, q⟩ := h
  have t : Tier (0.4 * σ0) := Tier.make q.tier.ok (by upar) (by upar)
  ⟨k.2.pos, k.1, (k.2.mono t (by upar)).cov, q.dir⟩

lemma Rings.aim (h : Rings 0.32 b α) (p : Charge slit ‖b.x-α.center‖)
    (c : Ev (α.phase α.center = 0)) :
    ∃ u, Peal slit b α u := by
  obtain ⟨_, q⟩ := h
  have t := shutter_slit.tier q.tier.ok
  have k : Close t.dust b.x α.center := t.pay p
  refine ⟨_, ?_, q.mono t (by upar)⟩
  have i := (k.image q.near α.phase (eq_ev _) c
    (q.sharp.phase.mono fun _ j => j.of_le FacePatch.one_le_J)).real
  simpa only [sub_zero] using! i

end

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Orrery] [Scale]

lemma Bell.narrow (h : Bell τ 0.32 f P)
    (k : Peal slit (f.beam g₀ P.time) P.face u) :
    NarrowAt f P u (τ.Q P.link.src.bank) :=
  ⟨h.right.lock k, h.left.lock ((h.peal shutter_slit).mpr k),
    h.liabilities shutter_slit k.1⟩

variable {G : Hy Gate} {T : Hy Terminal} {i j : Hy ℤ} {N : Hy ℕ} {R : Hy Route}

lemma out_zero (p : StampOn .logic G i) :
    Ev ((output G i).face.phase (output G i).face.center = 0) :=
  filter_all _ => (¡((RibbonsOK.sharp p.alive).phase_arm)) _
    (circuit.arm_mem_sockets.mp ¡((gates_out p).use))

lemma Coach.thread (h : Coach τ l r f x y s) (p : Ev (k < s.n)) :
    Ev ((s.spark k).link.src.bank = (s.node 0).bank) :=
  filter_all _ => (congrArg Node.bank ¡(h.run.src p)).trans
    ¡(h.run.path.bank (ev_lt_le p))

lemma WireTrain.routed (h : WireTrain τ l r f G T i j N s R)
    (p : StampOn .logic G i) :
    Routed τ l r f G T i j N R := by
  refine ⟨h.path, h.visit, ?_⟩
  intro fast aim
  have m := flash h.coach.run.journey.left.ok 0.32 (by norm_num) le_rfl
  have w : Whistle _ _ _ _ _ _ _ _ := ⟨h.coach,m,fast⟩
  obtain ⟨u,c⟩ := w.left.aim aim (out_zero p)
  refine ⟨u, w.left.lock c, w.right.lock ((w.peal shutter_slit).mp c), ?_⟩
  intro k i
  obtain ⟨g,e⟩ := h.cut i
  uswap (w.bell g).narrow ((w.joint shutter_slit g).mp c)
  exact filter_all _ => Prod.ext ¡e
    (congrArg τ.Q ((¡(h.coach.thread g)).trans ¡(h.bank)))

lemma Plug.connected (h : Plug τ l r f G T i j) : Connected τ l r f G T i j :=
  ⟨h.bank, h.long, h.left, h.right, fun _ q =>
    have ⟨_, _, w⟩ := h.wireTrain q
    ⟨_, w.routed h.source⟩⟩

omit [Scale] in
theorem makeWireAPI : WireAPI where
  badge h a c := Valid.badge h ⟨a,c⟩
  apart := apart
  hit_bank := hit_bank
  connect x y r c a b := (plug x y r c a b).connected

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Geo.makeWireAPI
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo
