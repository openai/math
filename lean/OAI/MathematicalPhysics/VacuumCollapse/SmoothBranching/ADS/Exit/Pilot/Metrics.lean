module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Pilot.Outer
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Lane metric through the panels

Read back the Cartesian metric from frame columns.
First run the same frame method with centered inversion, including overlap.
See Exit/Pilot, especially "Metric precision".
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Pilot

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open _root_.Filter Ultra
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix
open Sec Rate

variable {e : Env}

/-!
## Quiet bulk: agreement with centered inversion

Companion to `Outer`, same approach at a fixed quiet tip anchor (`star`).
Agreement uses angular alignment at zero tick even for the second
null direction, via slot `N`.
-/

section Center

def ray (neg : Bool) (i : Fin 3) : V 3 :=
  if neg then -(Pi.single i 1) else Pi.single i 1

def rod (neg : Bool) (i : Fin 3) := tx 0 (ray neg i)

lemma ray_ne (neg : Bool) (i : Fin 3) : ray neg i ≠ 0 := by
  intro h
  have := congrFun h i
  cases neg <;> simp [ray] at this

lemma tendsto_alignment {ι : Type*} {f : ι → Lace} {g : Lace} {t : Filter ι}
    (h : ∀ neg i, Tendsto (fun j => (f j).state (rod neg i)) t (𝓝 (g.state (rod neg i)))) :
    Tendsto (fun j => (f j).alignment) t (𝓝 g.alignment) := by
  have v neg i := ((mid.continuous.comp (continuous_snd.comp continuous_snd)).tendsto _).comp (h neg i)
  rw [tendsto_matrix]
  intro i j
  cases j using Fin.cases with
  | zero =>
    exact tendsto_pi_nhds.mp (((v false 0).add (v true 0)).const_smul (-(1 / 2 : ℝ))) i
  | succ j =>
    exact tendsto_pi_nhds.mp (((v false j).sub (v true j)).const_smul (1 / 2 : ℝ)) i

/-! ### Pole seat -/

namespace Body
variable [CoastAPI] (b : Body e)
include b

lemma mem_rod (neg : Bool) (i) : rod neg i ∈ e.arcs := by
  have c := CoastAPI.coast e.blend.valid
  unfold Env.arcs Model.Arcs rod
  rw [Set.mem_ofPred, sp_tx, (c.edge_zero (ray_ne _ _)).mpr b.quiet, tx_zero]
  exact ⟨ray_ne _ _, by linarith [e.pad.pos], by linarith [e.pad.pos]⟩

lemma close_rod (neg i) : Close e.arcs (rod neg i) :=
  close_iff_near.mpr ⟨_, b.mem_rod neg i, tendsto_const_nhds⟩

def pole : Anchor e :=
  ⟨fixed Lace.pole, Costs.fixed _, fun _ => b.close_rod false 0⟩

variable [CurveAPI]

def star := b.pole.seat

def lam := b.pole.lam

lemma scale_lam : Scale b.lam 1 := b.pole.scale_lam
lemma cost_lam : b.lam ◁ 1 := b.scale_lam.costs

lemma I_star : b.star.I ≗ b.lam • e.X := by
  have h := b.pole.xi
  rw [show b.pole.tick = 0 from rfl, zero_smul, add_zero] at h
  exact h.symm

lemma omega_star : b.star.Ω ≗ 0 := b.pole.omega_zero

lemma near_alignment : Near (𝓝 e.m.line.alignment) e.cal.alignment :=
  tendsto_alignment fun neg i => e.near (b.mem_rod neg i) tendsto_const_nhds

lemma align_bound : ‖e.cal.alignment‖ ≲[e.z.cheap] e.amount 1 := by
  have a : Near (𝓝 ‖e.m.line.alignment‖) ‖e.cal.alignment‖ := b.near_alignment.tendsto.norm
  have a := a.ev (gt_mem_nhds (lt_add_one _))
  simp only [Env.amount_one]
  ugrow [a]

def Λ := fixed mv ◆ Sec.constant b.align_bound

lemma cost_Λ : b.Λ ◁ 1 := (costs_constant _).map mv

def M := b.scale_lam.inv •
    (fixed (ContinuousLinearMap.compL ℝ (V 4) (V 4) (V 4)) ◆ b.star.back ◆ b.Λ)

lemma cost_M : b.M ◁ 1 :=
  b.scale_lam.costs_inv.smul (b.star.cost_back.map₂ b.cost_Λ _)

lemma lam_M (x : Sec e (V 4)) : b.lam • (b.M ◆ x) ≗ b.star.back ◆ (b.Λ ◆ x) := by
  rw [M, smul_act, smul_smul]
  grw [b.scale_lam.mul_inv, one_smul]
  rfl

section

variable [ScriAPI]

omit [CoastAPI] [CurveAPI] in
private lemma pull_close : ‖pull (eta 4) e.cal.alignment - eta 4‖ ≺[e.z.large] 1 := by
  have hp := norm_pos_iff.mpr (ray_ne false 0)
  obtain ⟨ε, sm, h⟩ := ScriAPI.tip (ray false 0) e.blend b.quiet (by ugrow []) (by ugrow [hp])
  have h : Ev (‖pull (eta 4) e.cal.alignment - eta 4‖ ≤ ε) := h.mono fun hx => hx.lor
  ugrow [sm, h]

private lemma Λ_preserves (x y : Sec e (V 4)) :
    fixed lor ◆ (b.Λ ◆ x) ◆ (b.Λ ◆ y) ≗ fixed lor ◆ x ◆ y := by
  let err : Hy (Mat 4 4) := pull (eta 4) e.cal.alignment - eta 4
  have h : ‖err‖ ≺[e.z.large] 1 := b.pull_close
  have c : ‖err‖ ≲[e.z.cheap] e.amount 1 := by simp only [Env.amount_one]; ugrow [h]
  let form := Sec.constant c + fixed (eta 4)
  have q : form ≗ fixed (eta 4) := by
    intro t _
    simp only [form, add_run, add_sub_cancel_right]
    exact h
  have eq : fixed dotCL ◆ x ◆ (fixed mv ◆ form ◆ y) =
      fixed lor ◆ (b.Λ ◆ x) ◆ (b.Λ ◆ y) := by
    apply ext_run; intro _ t
    change bil (pull (eta 4) e.cal.alignment - eta 4 + eta 4) (x.run t) (y.run t) = _
    rw [sub_add_cancel, bil_pull]
    rfl
  grw [← eq, q]
  rfl

lemma pairing (x y : Sec e (V 4)) :
    (b.star.θ ◆ (b.lam • (b.M ◆ x))) ⋈ (b.star.θ ◆ (b.lam • (b.M ◆ y))) ≗
      fixed lor ◆ x ◆ y := by
  have eq (u v) : b.star.θ ◆ u ⋈ (b.star.θ ◆ v) =
      fixed lor ◆ (b.star.co ◆ u) ◆ (b.star.co ◆ v) :=
    ext_run fun t => pair_solder_eta _ _ _ _
  grw [eq, b.lam_M, b.lam_M, b.star.co_back, b.star.co_back]
  exact b.Λ_preserves x y

end
end Body

/-! ### From tip alignment to first-order displacement -/

variable [CurveAPI]

open Cartan in
lemma Station.ray_velocity (c : Anchor e) :
    c.lam • (e.point.d.eval c ◆ axis 0) ≗ c.seat.back ◆ (fixed mid ◆ c.vel) := by
  have dv : c.vel ≗ (e.lam.d.eval c ◆ axis 0) • e.X +
      c.lam • (c.seat.θ ◆ (e.point.d.eval c ◆ axis 0)) := by
    apply Matches.of_exact
    intro t ht
    obtain ⟨_, _, h⟩ := (e.curve (c.close ht)).traces
    filter_upwards [h, e.lam.diff (c.close ht)] with i hi hd
    change DifferentiableAt ℝ e.cal.lam _ at hd
    have v := hi.dξ.symm.trans (D_ξ _ hd _)
    rw [evalOne_e] at v
    exact v
  grw [dv, act_add, act_smul, mid_X, smul_zero, zero_add, act_smul, c.seat.mid_θ,
    act_smul, c.seat.back_co]

namespace Body

variable [CoastAPI] [ScriAPI] (b : Body e) (l : Light e)

def zero := l.zeroTick b.long

lemma point_zero : (b.zero l).seat.pos ≗ b.star.pos :=
  l.by_tip b.long fun _ _ h _ => h.pos

lemma lam_zero : (b.zero l).lam ≗ b.lam :=
  l.by_tip b.long fun _ _ h _ => h.lam

lemma vel_zero : fixed mid ◆ (b.zero l).vel ≗ b.Λ ◆ box (-1) l.ω :=
  l.by_tip b.long fun _ _ h unit => by
    have v := h.vel
    rw [unit] at v
    exact v

lemma N_zero : fixed mid ◆ (b.zero l).N ≗ b.Λ ◆ box 0 l.ω :=
  l.by_tip b.long fun _ _ h unit => by
    have v := h.N
    rw [unit] at v
    exact v

omit [ScriAPI] [CurveAPI] [CoastAPI] in
lemma tick_eq : l.c.pos - (b.zero l).pos = l.s • axis 0 :=
  sub_eq_iff_eq_add'.mpr (congrArg Station.pos (l.tick_back b.long)).symm

omit [ScriAPI] [CurveAPI] [CoastAPI] in
lemma tick_cost : l.c.pos - (b.zero l).pos ◁ Z := by
  rw [tick_eq]
  exact b.cost_s l.tick_cost

lemma point_cost : l.seat.pos - b.star.pos ◁ Z :=
  (e.point.change (b.tick_cost l)).trans (b.point_zero l).diff

lemma lam_cost : l.lam - b.lam ◁ Z :=
  (e.lam.change (b.tick_cost l)).trans (b.lam_zero l).diff

private lemma point_deriv :
    (e.point.d.eval (b.zero l) ◆ axis 0) - (b.M ◆ box (-1) l.ω) ◁ Z := by
  apply b.scale_lam.pay
  rw [smul_sub]
  grw [b.lam_M, ← b.lam_zero l, (b.zero l).ray_velocity, b.vel_zero]
  rw [← sub_act]
  have a : (b.zero l).seat.back - b.star.back ◁ Z := e.back.change (b.point_zero l).diff
  exact a.act (b.cost_Λ.act (Costs.one.neg.box l.cost_ω))

lemma point_shift :
    (l.seat.pos - b.star.pos) - l.s • (b.M ◆ box (-1) l.ω) ◁ Z ^ 2 := by
  grw [← b.point_zero l]
  have d := e.point.change_linear (b.tick_cost l)
  rw [tick_eq, act_smul] at d
  refine d.trans ?_
  rw [← smul_sub]
  exact (b.cost_s l.cost_s).smul (b.point_deriv l)

private lemma mid_K :
    fixed mid ◆ l.K - (b.Λ ◆ (e.half • box (-1) (-l.ω))) ◁ Z := by
  have h : e.half • box (-1) (-l.ω) = e.half • box (-1) l.ω - box 0 l.ω := by
    rw [← box_smul, ← box_smul, ← box_sub, sub_zero]
    congr 1
    apply ext_run; intro _ t
    simp only [smul_run, neg_run, Env.half_run, sub_run]
    module
  grw [h, act_sub, act_smul, ← b.vel_zero, ← b.N_zero]
  rw [← act_smul, ← act_sub, ← act_sub]
  apply Costs.map
  have v : l.vel - (b.zero l).vel ◁ Z := e.vel.change (b.tick_cost l)
  have n : l.N - (b.zero l).N ◁ Z := e.N.change (b.tick_cost l)
  apply ((((b.cost_s l.cost_s).smul l.cost_L).add (e.cost_half.smul v)).sub n).congr
  rw [Light.K, smul_sub]
  apply Matches.of_eq; abel

lemma dir :
    l.dir - b.lam • (b.M ◆ (e.half • box (-1) (-l.ω))) ◁ Z := by
  grw [b.lam_M]
  refine Costs.trans (v := b.star.back ◆ (fixed mid ◆ l.K)) ?_ ?_
  · rw [Light.dir, ← sub_act]
    exact (e.back.change (b.point_cost l)).act (l.cost_K.map mid)
  rw [← act_sub]
  exact b.star.cost_back.act (b.mid_K l)

lemma ratio : l.k * b.lam - l.k₀ ◁ Z ^ 2 := by
  apply l.scale_length.pay
  change l.length * _ ◁ _
  have a : l.length * l.k₀ ≗ 1 := l.scale_length.mul_inv
  grw [mul_sub, a, ← l.k_mul, Light.den]
  exact (l.cost_k.mul ((((b.lam_cost l).symm).mul l.scale_length.costs).sub l.cost_alpha)).congr
    (.of_eq (by ring))

lemma patch :
    l.patch - l.k₀ • (b.M ◆ (e.half • box (-1) (-l.ω))) ◁ Z ^ 2 := by
  refine l.patch_diff.trans ?_
  let w := b.M ◆ (e.half • box (-1) (-l.ω))
  refine Costs.trans (v := l.k • b.lam • w) ?_ ?_
  · rw [← smul_sub]
    exact l.cost_k.smul (b.dir l)
  change _ - l.k₀ • w ◁ _
  rw [smul_smul, ← sub_smul]
  exact (b.ratio l).smul
    (b.cost_M.act (e.cost_half.smul (Costs.one.neg.box l.cost_ω.neg)))

lemma overlap_leading :
    (l.result.pos - b.star.pos) - (b.M ◆ b.image) ◁ Z ^ 2 := by
  grw [l.result_pos, b.overlap_image l, act_add, act_smul]
  rw [act_smul _ (_ • _) l.k₀]
  exact ((b.point_shift l).add (b.patch l)).congr (.of_eq (by abel))

/-! ### Center displacement -/

def ideal := b.M ◆ b.image

omit [ScriAPI] in
lemma cost_ideal : b.ideal ◁ Z := b.cost_M.act b.cost_image

omit [ScriAPI] in
lemma ideal_run [UIdx] (t) :
    (b.star.pos + b.ideal).run t = Place.center e.l e.f (e.p t) := rfl

private lemma light_run [UIdx] (t) :
    chart e.m e.a e.f (e.p t) =
      (l.result.pos + b.gate • ((b.star.pos + b.ideal) - l.result.pos)).run t := by
  rw [add_run, smul_run, sub_run, ideal_run, l.result_run]
  rfl

omit [ScriAPI] in
private lemma center_run (c : Center e) {y : Hy (V 4)} (hy : e.Nbh y) :
    Ev (chart e.m e.a e.f (e.p y) = (b.star.pos + b.ideal).run y) :=
  (c y hy).mono fun h => chart_center h.le .. |>.trans (b.ideal_run _).symm

def pos : Sec e (V 4) where
  run := chart e.m e.a e.f ∘ e.p
  good hy := by
    rcases b.dichotomy with c | l
    · exact ((b.star.pos + b.ideal).good hy).congr
        (e.through (fun _ => b.center_run c) hy)
    · exact ((l.result.pos + b.gate • ((b.star.pos + b.ideal) - l.result.pos)).good hy).congr
        (Eventually.of_forall fun _ => Eventually.of_forall (b.light_run l))

def delta := b.pos - b.star.pos

lemma leading : b.delta - b.ideal ◁ Z ^ 2 := by
  rw [delta, sub_sub]
  rcases b.dichotomy with c | l
  · exact (Matches.of_exact (fun _ => b.center_run c)).diff
  · have a := b.overlap_leading l
    rw [sub_sub] at a
    refine Costs.trans ?_ a
    have eq : b.pos = _ := ext_run (b.light_run l)
    rw [eq, add_sub_cancel_left]
    exact b.cost_gate.smul a.symm

lemma cost_delta : b.delta ◁ Z := b.leading.weaken.total b.cost_ideal

def result := b.star.shift b.cost_delta.step

lemma result_pos : b.result.pos = b.star.pos + b.delta := rfl

lemma result_eq : b.result.pos = b.pos :=
  add_sub_cancel ..

lemma result_run [UIdx] (t) :
    b.result.pos.run t = chart e.m e.a e.f (e.p t) := by rw [b.result_eq]; rfl

def χ := b.lam * (e.half * b.D)

omit [ScriAPI] in
lemma scale_χ : Scale b.χ (R * R) :=
  b.scale_lam.mul (e.scale_half.mul b.scale_D)

/-! ### Scale expansion -/

private lemma taylor :
    b.result.Ω -
      e.half * (b.lam * -(b.star.θ ◆ b.delta ⋈ (b.star.θ ◆ b.delta))) ◁ Z ^ 3 := by
  have h := b.star.taylor b.cost_delta
  grw [b.omega_star, b.I_star, sub_zero, br_smul, b.star.θ_X, mul_zero, zero_add,
    br_smul, br_comm, b.star.X_H] at h
  exact h

private lemma taylor_ideal :
    b.result.Ω -
      e.half * (b.lam * -(b.star.θ ◆ b.ideal ⋈ (b.star.θ ◆ b.ideal))) ◁ Z ^ 3 := by
  refine b.taylor.trans ?_
  rw [← mul_sub, ← mul_sub, neg_sub_neg, ← neg_sub, br_diff, ← act_sub]
  exact e.cost_half.mul (b.cost_lam.mul
    (((b.star.cost_θ.act b.leading).br (b.star.cost_θ.act b.cost_delta)).add
      ((b.star.cost_θ.act b.cost_ideal).br (b.star.cost_θ.act b.leading))).neg)

lemma area : b.χ * b.result.Ω - 1 ◁ Z := by
  have h := b.scale_χ.costs.mul b.taylor_ideal
  rw [mul_sub] at h
  refine h.trans (Matches.diff ?_)
  have a := (b.pairing b.image b.image).trans b.image_pair
  rw [act_smul, smul_br, br_smul] at a
  have d : b.D * b.invD ≗ 1 := b.scale_D.mul_inv
  rw [χ, ideal]
  generalize (b.star.θ ◆ _ ⋈ _) = q at a ⊢
  rw [mul_comm b.lam (e.half * _), mul_assoc, mul_left_comm b.lam e.half]
  grw [mul_neg b.lam, mul_neg b.lam, a, neg_neg]
  refine Matches.trans (.of_eq ?_) d
  apply ext_run; intro _ t
  simp only [mul_run, ofNat_run, Env.half_run]
  ring

/-! ### Basis expansion -/

variable (h : e.Extra) (i j : Fin 4)

omit [ScriAPI] in
private lemma star_del : del i (b.up h).star.pos = 0 :=
  ext_run fun t => pd_const (i := i) (x := t) ((b.up h).star.pos.run 0)

omit [ScriAPI] in
private lemma M_del : del i (b.up h).M = 0 :=
  ext_run fun t => pd_const (i := i) (x := t) ((b.up h).M.run 0)

private lemma del_pos :
    del i (b.up h).result.pos - b.M ◆ del i (b.up h).image ◁ Z ^ 2 := by
  have q := ((b.up h).leading).del_sub i
  grw [ideal, del_act, b.M_del, zero_act, zero_add] at q
  grw [(b.up h).result_pos, del_add, b.star_del, zero_add]
  exact q

def tangent := b.lam • (b.M ◆ b.column h i)

omit [ScriAPI] in
private lemma cost_tangent : b.tangent h i ◁ 1 :=
  b.cost_lam.smul (b.cost_M.act (b.cost_column h i))

private lemma shift :
    (b.χ * e.ds) • del i (b.up h).result.pos - b.tangent h i ◁ Z := by
  rw [tangent, column, act_smul, act_smul, smul_smul b.lam, smul_smul]
  change _ - (b.χ * _) • _ ◁ _
  rw [← smul_sub]
  exact (b.scale_χ.costs.mul e.cost_ds).smul (b.del_pos h i)

def basis := (b.up h).result.basis (b.up h).χ i e.ds

private lemma θ_diff : b.result.θ - b.star.θ ◁ Z :=
  e.θ.increment b.star b.cost_delta.step b.cost_delta

private lemma basis_diff :
    b.basis h i - b.star.θ ◆ b.tangent h i ◁ Z := by
  refine Costs.trans (v := b.result.θ ◆ b.tangent h i) ?_ ?_
  · exact (b.result.cost_θ.act (b.shift h i)).congr (.of_eq (by rw [act_sub]; rfl))
  rw [← sub_act]
  exact b.θ_diff.act (b.cost_tangent h i)

lemma cost_basis : b.basis h i ◁ 1 :=
  (b.basis_diff h i).weaken.total (b.star.cost_θ.act (b.cost_tangent h i))

lemma metric : b.basis h i ⋈ b.basis h j - fixed (eta 4 i j) ◁ Z := by
  have p : b.star.θ ◆ b.tangent h i ⋈ (b.star.θ ◆ b.tangent h j) ≗
      fixed (eta 4 i j) :=
    (b.pairing _ _).trans (b.column_pair h i j)
  grw [← p, br_diff]
  exact ((b.basis_diff h i).br (b.cost_basis h j)).add
    ((b.star.cost_θ.act (b.cost_tangent h i)).br (b.basis_diff h j))

end Body
end Center

/-! ## Reading Cartesian metric -/

variable {y : Hy (V 4)} {r : Rate}

def Env.Xmap (e : Env) : Hy (V 4 → V 4) := chart e.m e.a e.f
def Env.g (e : Env) : Hy (V 4 → Mat 4 4) := Coord.pullback e.Xmap e.f.phys

/-- The spatial placement of a panel or isotropic plot, with scale control. -/
structure Plot (e : Env) where
  Q : Seat e
  χ : Sec e ℝ
  pos {y : Hy (V 4)} : e.Nbh y → Ev (0 < χ.run y)
  cost : χ ◁ R ^ 2
  area : χ * Q.Ω - 1 ◁ Z
  read {y : Hy (V 4)} : e.Nbh y → Ev (e.Xmap (e.p y) = Q.pos.run y)

namespace Plot
variable (D : Plot e)
include D

lemma read_germ (hy : e.Nbh y) :
    Ev (e.Xmap ∘ e.p =ᶠ[𝓝 y] D.Q.pos.run) :=
  e.through (fun _ => D.read) hy

lemma cd (hy : e.Nbh y) :
    Ev (ContDiffAt ℝ (e.n + 1 : ℕ) (e.Xmap ∘ e.p) y) := by
  filter_upwards [D.read_germ hy, (D.Q.pos.good hy).cd] with i h cd
  exact cd.congr_of_eventuallyEq h

def den := D.χ * D.Q.Ω
lemma scale : Scale D.den 1 := Scale.one.perturb D.area

lemma inside (hy : e.Nbh y) :
    Ev (e.Xmap (e.p y) ∈ interior (e.m.Room e.ρ)) := by
  filter_upwards [D.read hy, e.interior (D.Q.close hy)] with i h hi
  rwa [h]

lemma floor (hy : e.Nbh y) :
    Ev (e.z.R⁻¹ ^ 3 ≤ e.f.Ω (e.Xmap (e.p y))) := by
  have a : D.den.run y ≐ 1 := by simpa only [Env.amount_one] using D.scale.size hy
  have c : ‖D.χ.run y‖ ≲[e.z.cheap] e.amount (R * R) := D.cost.val hy
  have h : Ev (D.χ.run y * e.z.R⁻¹ ^ 3 ≤ D.den.run y) := by
    ugrow [a, c, D.scale.pos hy, depth_gap e.z, e.amount_r, e.amount_mul R R]
  filter_upwards [D.read hy, h, D.pos hy] with i eq le pos
  rw [eq]
  exact le_of_mul_le_mul_left le pos

structure Column where
  vec : Sec e (V 4)
  tractor : Sec e (V 6)
  rep {y : Hy (V 4)} : e.Nbh y →
    Ev (tractor.run y = solder e.f (D.Q.pos.run y)
      (D.χ.run y • fderiv ℝ e.Xmap (e.p y) (vec.run y)))

variable {D}
namespace Column

variable (u v w : D.Column)

def flat := fixed lor ◆ u.vec ◆ v.vec
def paired := u.tractor ⋈ v.tractor

def err := D.scale.inv ^ 2 * u.paired v - u.flat v

lemma symm : u.err v = v.err u := by
  have h : u.flat v = v.flat u :=
    ext_run fun _ => bil_comm (isSymm_eta 4) _ _
  unfold err paired
  rw [br_comm, h]

def correct (a : Sec e ℝ) : D.Column where
  vec := u.vec - a • v.vec
  tractor := u.tractor - a • v.tractor
  rep {y} hy := by
    filter_upwards [u.rep hy, v.rep hy] with i h k
    simp only [sub_run, smul_run, h, k, map_smul, map_sub, smul_sub]
    rw [smul_comm (a.run y)]

lemma correct_cost {a : Sec e ℝ} (ha : a ◁ 1) (h : u.err w ◁ Z) (k : v.err w ◁ Z) :
    (u.correct v a).err w ◁ Z := by
  apply (h.sub (ha.mul k)).congr
  apply Matches.of_eq
  simp only [err, paired, flat, correct, sub_br, smul_br, act_sub, act_smul, sub_act, smul_act,
    smul_eq_mul]
  ring

lemma eval (hy : e.Nbh y) :
    Ev (bil (Panel.offset e.g (e.p y)) (u.vec.run y) (v.vec.run y) = (u.err v).run y) := by
  filter_upwards [D.read hy, u.rep hy, v.rep hy, D.pos hy] with i eq h k pos
  rw [Panel.offset, sub_bil, Env.g, Coord.pullback, bil_pull, jacmat_mulVec, jacmat_mulVec,
    eq, err, sub_run]
  congr 1
  rw [Rig.phys, Cartan.Cap.physical, smul_bil]
  rw [mul_run, pow_run, paired, br_run, h, k, pair_solder, bil_smul_left, bil_smul_right]
  change _ = ((D.χ.run y * e.f.cap.Ω (D.Q.pos.run y))⁻¹) ^ 2 *
    (_ * (_ * bil (e.f.cap.g _) _ _))
  rw [mul_inv]
  field_simp

lemma pays {target : Sec e ℝ}
    (area : D.den - 1 ◁ r) (target_cost : target ◁ 1)
    (h : u.paired v - target ◁ r) :
    u.err v - (target - u.flat v) ◁ r := by
  rw [err, sub_sub_sub_cancel_right]
  have ar : D.den ^ 2 - 1 ◁ r := by
    simpa only [sq, sub_mul, one_mul, sub_add_sub_cancel, mul_one] using
      (show (D.den - 1) * D.den + (D.den - 1) ◁ r from
        Costs.add (by simpa using area.mul D.scale.costs) area)
  have k : (D.den ^ 2 - 1) * target ◁ r := by simpa using ar.mul target_cost
  have g := h.sub k
  rw [sub_mul, one_mul, sub_sub_sub_cancel_right] at g
  have q := (D.scale.costs_inv.pow 2).mul g
  grw [mul_sub, ← mul_assoc, ← mul_pow, D.scale.inv_mul, one_pow, one_mul] at q
  simpa using q

lemma basic {target : Sec e ℝ}
    (target_cost : target ◁ 1) (h : u.paired v - target ◁ Z)
    (k : target - u.flat v ◁ Z) :
    u.err v ◁ Z :=
  (u.pays v D.area target_cost h).total k

end Column
end Plot

private lemma jet_matrix {n : ℕ} {A : Hy ℝ} {g : Hy (V 4 → Mat n n)}
    (h : ∀ i j, JetAt e.z.cheap e.n A (fun t => g t i j) e.x) :
    JetAt e.z.cheap e.n A g e.x :=
  JetAt.pi (fun i => JetAt.pi (h i))

lemma Plot.offset {D : Plot e} (u : Fin 4 → D.Column)
    (basis : ∀ i, (u i).vec = axis i) (cost : ∀ i j, (u i).err (u j) ◁ Z) :
    JetAt e.z.cheap e.n e.z.R⁻¹ (Panel.offset e.g ∘ e.p) e.x := by
  refine jet_matrix fun i j => ?_
  have h := (cost i j).jet e.here
  simp only [Z, Env.amount_inv] at h
  refine (h.mono (by ugrow [e.amount_r])).congr (e.through ?_ e.here)
  intro y hy
  filter_upwards [(u i).eval (u j) hy] with k eq
  rw [← eq, basis, basis]
  exact (bil_single ..).symm

/-! ### Body (isotropic) -/

private lemma iso_cd {a : ℝ} (ha : a ≠ 0) {X : V 4 → V 4} {t : V 4} {j : ℕ∞ω}
    (h : ContDiffAt ℝ j (X ∘ fun t => a • t) t) : ContDiffAt ℝ j X (a • t) := by
  have c : ContDiffAt ℝ j (fun x : V 4 => a⁻¹ • x) (a • t) :=
    contDiffAt_const.fun_smul contDiffAt_id
  have d : ContDiffAt ℝ j (X ∘ fun t => a • t) (a⁻¹ • a • t) := by
    rwa [inv_smul_smul₀ ha]
  simpa only [Function.comp_def, smul_inv_smul₀ ha] using d.comp _ c

variable [CurveAPI] [ScriAPI]

namespace Body

variable [CoastAPI] (b : Body e)

def plot : Plot e :=
  ⟨b.result, b.χ, b.scale_χ.pos, b.scale_χ.costs, b.area,
    fun _ => Eventually.of_forall (fun _ => (b.result_run _).symm)⟩

include b

lemma cd (hy : e.Nbh y) : Ev (ContDiffAt ℝ (e.n + 1 : ℕ) e.Xmap (e.p y)) := by
  filter_upwards [b.iso, b.plot.cd hy, e.z.positive] with k he c pos
  rw [he] at c ⊢
  exact iso_cd pos.ne' c

lemma diff (hy : e.Nbh y) : Ev (DifferentiableAt ℝ e.Xmap (e.p y)) :=
  (b.cd hy).mono fun h => h.differentiableAt (by simp)

variable (h : e.Extra)

def col (i : Fin 4) : b.plot.Column where
  vec := axis i
  tractor := b.basis h i
  rep {y} hy := by
    filter_upwards [b.plot.read_germ hy, b.iso, b.diff hy, e.z.positive] with k eq he d pos
    change solder _ (b.plot.Q.pos.run y)
        ((b.plot.χ.run y * e.z.R⁻¹) • pd i b.plot.Q.pos.run y) = _
    rw [mul_smul, ← eq.pd_eq, he]
    rw [he] at d
    rw [pd_iso pos.ne' d]
    rfl

include h in
lemma offset : JetAt e.z.cheap e.n e.z.R⁻¹ (Panel.offset e.g ∘ e.p) e.x := by
  refine Plot.offset (b.col h) (fun _ => rfl) fun i j => ?_
  refine Plot.Column.basic _ _ (Costs.fixed _) (b.metric h i j) ?_
  have eq : (b.col h i).flat (b.col h j) = fixed (eta 4 i j) :=
    ext_run fun _ => bil_single (eta 4) i j
  rw [eq, sub_self]
  exact Costs.zero

end Body

/-! ### Near cone -/

namespace Conic
variable (l : Conic e)
include l

def plot : Plot e where
  Q := l.result
  χ := l.χ
  pos := l.scale_χ.pos
  cost := l.scale_χ.costs.weaken
  area := l.area.weaken
  read hy := (l.chart_eq hy).mono fun h => h.trans (l.result_run _).symm

lemma cd (hy : e.Nbh y) : Ev (ContDiffAt ℝ (e.n + 1 : ℕ) e.Xmap (e.p y)) := by
  filter_upwards [l.panel, l.plot.cd hy, l.clear hy] with k he c hc
  rw [he] at c ⊢
  exact Panel.cd_of_into e.l hc c

lemma diff (hy : e.Nbh y) : Ev (DifferentiableAt ℝ e.Xmap (e.p y)) :=
  (l.cd hy).mono fun h => h.differentiableAt (by simp)

variable (h : e.Extra)

def timeCol : l.plot.Column where
  vec := axis 0
  tractor := (l.up h).result.basis (l.up h).χ 0 e.dt
  rep {y} hy := by
    filter_upwards [l.plot.read_germ hy, l.panel, l.diff hy, l.clear hy] with k eq he d hc
    change solder _ (l.plot.Q.pos.run y)
        ((l.plot.χ.run y * e.u⁻¹) • pd 0 l.plot.Q.pos.run y) = _
    rw [mul_smul, ← eq.pd_eq, he]
    rw [he] at d
    rw [hc.pd_zero_comp _ d, inv_smul_smul₀ hc.U_pos.ne']
    rfl

def rollCol (i : Fin 3) : l.plot.Column where
  vec := box (l.w i) (axis i)
  tractor := (l.up h).result.basis (l.up h).χ i.succ e.ds
  rep {y} hy := by
    filter_upwards [l.plot.read_germ hy, l.panel, l.diff hy, l.clear hy] with k eq he d hc
    change solder _ (l.plot.Q.pos.run y)
        ((l.plot.χ.run y * e.z.R⁻¹) • pd i.succ l.plot.Q.pos.run y) =
      solder _ _ (_ • fderiv ℝ _ (e.p y) (Panel.roll (e.p y) i))
    rw [mul_smul, ← eq.pd_eq, he]
    rw [he] at d
    rw [hc.pd_succ_comp _ d, inv_smul_smul₀ hc.R_pos.ne']

lemma time_err :
    (l.timeCol h).err (l.timeCol h) ◁ Z := by
  refine Plot.Column.basic _ _ (l.cost_Wt.br l.cost_Wt) ?_ ?_
  · exact (l.up h).photo.metric (.inr rfl) (l.column_t h) (l.column_t h)
  · have eq : (l.timeCol h).flat (l.timeCol h) = -1 :=
      ext_run fun _ => bil_single (eta 4) 0 0
    rw [eq]
    exact l.tt.diff

private lemma mixed_flat (i) :
    (l.rollCol h i).flat (l.timeCol h) = -l.w i := by
  apply ext_run
  intro _ t
  change bil (eta 4) (tx ((l.w i).run t) (Pi.single i 1)) (Pi.single 0 1) = -_
  rw [← tx_single_zero, bil_eta_tx]
  simp

private lemma roll_flat (i j) :
    (l.rollCol h i).flat (l.rollCol h j) = l.proj i j := by
  apply ext_run
  intro _ t
  change bil (eta 4) (tx ((l.w i).run t) (Pi.single i 1))
      (tx ((l.w j).run t) (Pi.single j 1)) =
    (1 : Mat 3 3) i j - (l.w i).run t * (l.w j).run t
  rw [bil_eta_tx, single_dotProduct, Pi.single_apply, one_mul, Matrix.one_apply]
  ring

variable [AngularAPI]

lemma mixed_err (i) :
    (l.rollCol h i).err (l.timeCol h) ◁ Z := by
  refine Plot.Column.basic _ _ ((l.cost_Ws i).br l.cost_Wt) ?_ ?_
  · exact (l.up h).photo.metric (.inr rfl) (l.column_s h i).weaken (l.column_t h)
  rw [l.mixed_flat]
  exact l.mixed i

/-- Shear expansion. -/
lemma good_err (i j) :
    (l.rollCol h i).err (l.rollCol h j) - 2 * l.z * l.shear i j ◁ Z ^ 2 * U := by
  refine Costs.trans (Plot.Column.pays _ _ ?_ ((l.cost_Ws i).br (l.cost_Ws j)) ?_) ?_
  · exact l.area
  · exact (l.up h).photo.metric (.inl rfl) (l.column_s h i) (l.column_s h j)
  rw [l.roll_flat]
  exact (l.pair i j).weaken

lemma roll_err (i j) : (l.rollCol h i).err (l.rollCol h j) ◁ Z :=
  (l.good_err h i j).weaken.total (((show (2 : Sec e ℝ) ◁ 1 from Costs.fixed _).mul l.cost_z).mul
    (l.cost_shear i j))

def col (i : Fin 4) : l.plot.Column :=
  Fin.cases (l.timeCol h)
    (fun i => (l.rollCol h i).correct (l.timeCol h) (l.w i)) i

omit [AngularAPI] in
lemma col_vec (i) : (l.col h i).vec = axis i := by
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change (l.rollCol h i).vec - l.w i • axis 0 = _
    apply sub_eq_iff_eq_add.mpr
    apply ext_run
    intro _ t
    exact Panel.roll_eq (e.p t) i

lemma time_col_err (i) : (l.timeCol h).err (l.col h i) ◁ Z := by
  rw [Plot.Column.symm]
  cases i using Fin.cases with
  | zero => exact l.time_err h
  | succ i =>
    exact Plot.Column.correct_cost _ _ _ (l.cost_w i) (l.mixed_err h i) (l.time_err h)

lemma roll_col_err (i j) : (l.rollCol h i).err (l.col h j) ◁ Z := by
  cases j using Fin.cases with
  | zero => exact l.mixed_err h i
  | succ j =>
    rw [Plot.Column.symm]
    exact Plot.Column.correct_cost _ _ _ (l.cost_w j) (l.roll_err h j i)
      (by rw [Plot.Column.symm]; exact l.mixed_err h i)

include h

lemma offset : JetAt e.z.cheap e.n e.z.R⁻¹ (Panel.offset e.g ∘ e.p) e.x := by
  refine Plot.offset (l.col h) (l.col_vec h) fun i j => ?_
  cases i using Fin.cases with
  | zero => exact l.time_col_err h j
  | succ i =>
    exact Plot.Column.correct_cost _ _ _ (l.cost_w i) (l.roll_col_err h i j)
      (l.time_col_err h j)

lemma remainder : JetAt e.z.cheap e.n (e.u / e.z.R ^ 2)
    (Panel.remainder e.l e.f e.g ∘ e.p) e.x := by
  refine jet_matrix fun i j => ?_
  have a : e.amount Z ≐ e.z.R⁻¹ := by
    simp only [Z, Env.amount_inv]
    ugrow [e.amount_r]
  have b : e.amount U ≐ e.u := by simp only [Env.amount_u]; exact .rfl
  have m : e.amount (Z ^ 2 * U) ≲[e.z.cheap] e.u / e.z.R ^ 2 := by
    rw [sq]
    ugrow [a, b, e.amount_mul Z Z, e.amount_mul (Z * Z) U]
  refine (((l.good_err h i j).jet e.here).mono m).congr (e.through ?_ e.here)
  intro y hy
  filter_upwards [(l.rollCol h i).eval (l.rollCol h j) hy] with k eq
  rw [sub_run, ← eq, mul_run, mul_run, ofNat_run, Light.shear_run]
  rw [Function.comp_apply, Panel.remainder, Matrix.sub_apply, Matrix.smul_apply,
    div_eq_mul_inv]
  rfl

end Conic

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Pilot
