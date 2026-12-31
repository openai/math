module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Pilot.Light
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIPrimerBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIHits
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# Calibrated frame and displacement on a panel

* Evaluate calibrated data at sections taking values on a lace
  chart (`Anchor`), then particularly at lace coordinates
  `(s, ω)` from spacetime positions.
* Derive frame laws in this section algebra, and estimates
  including size of the shear (even approaching the tip).
* Derivatives of the model lift Y (the one we aim for in
  the displacement) in time and good directions, and splitting
  those columns into an I multiple and a bounded part. We can
  pair the bounded parts precisely.
* Solve the incidence problem for Y, set up the key
  estimates for displacing toward that lift.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Pilot

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Filter Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix
open Sec Rate

variable {e : Env}

section

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Sec.Scale

variable {r s : Rate} {a : Sec e ℝ}

lemma cancel (ha : Scale a r) {x y : Sec e E}
    (h : a • x ≗ a • y) : x ≗ y := by
  have k := (Matches.refl ha.inv).smul h
  rw [smul_smul, smul_smul] at k
  grw [ha.inv_mul] at k
  simpa only [one_smul] using k

lemma unit_mul (ha : Scale a r) {b : Sec e ℝ} (h : a * b ≗ 0) : b ≗ 0 :=
  ha.cancel (by rw [smul_zero]; exact h)

lemma pay (ha : Scale a r) {x : Sec e E} (h : a • x ◁ r * s) :
    x ◁ s := by
  have k := ha.costs_inv.smul h
  rw [smul_smul, inv_mul_cancel_left] at k
  grw [ha.inv_mul] at k
  simpa only [one_smul] using k

end Sec.Scale

variable {K : Set (V 4)} {n : ℕ}

def Local.fst (f : Local e K n (E × F)) :=
  f.map (ContinuousLinearMap.fst ..)

def Local.snd (f : Local e K n (E × F)) :=
  f.map (ContinuousLinearMap.snd ..)

end

/-! ### Fields on the lace -/

abbrev Anchor (e : Env) := Station e e.arcs

variable {c y : Hy (V 4)} [CurveAPI]

namespace Env

variable (e : Env)

lemma curve (hc : Close e.arcs c) :
    CurveGood e.m e.k e.ρ e.z e.f c :=
  CurveAPI.curve e.blend e.pad hc

abbrev LaceField := Local e e.arcs 4

def cal : Hy Lace := e.f.cal e.l

def state : e.LaceField State where
  run := e.cal.state
  jet hc := affords_jet (e.curve hc).cost e.low

def frame : e.LaceField (V 6 × (Fin 3 → V 6) × V 6 × V 6 × Mat 3 3 × Mat 3 3) := by
  refine ⟨e.cal.frame e.f, ?_⟩
  intro c hc
  exact affords_jet ((e.curve hc).cost_frame _
    (by exact_mod_cast e.low (k := e.n + 1 + 4 + 2))) le_rfl

def point := e.state.fst
def lam := e.state.snd.fst
def vel := e.state.snd.snd

def N := e.frame.snd.snd.fst
def L := e.frame.snd.snd.snd.fst

def angular (i : Fin 3) :=
  e.frame.snd.fst.map (ContinuousLinearMap.proj i)

def entry (i j : Fin 3) : Mat 3 3 →L[ℝ] ℝ :=
  Matrix.entryLinearMap ℝ ℝ i j |>.toContinuousLinearMap

def P (i j : Fin 3) := e.frame.snd.snd.snd.snd.fst.map (entry i j)
def Q (i j : Fin 3) := e.frame.snd.snd.snd.snd.snd.map (entry i j)

lemma near {d} (hd : d ∈ e.arcs) (hc : Near (𝓝 d) c) :
    Near (𝓝 (e.m.line.state d)) (e.cal.state c) :=
  near_move (hc.map (e.pad.margin hd).cd.continuousAt)
    (e.curve (close_iff_near.mpr ⟨_, hd, hc⟩)).near

end Env

namespace Station
variable (c : Anchor e)

def tick := fixed (ix 0) ◆ c.pos
def lam := e.lam.eval c
def vel := e.vel.eval c
def N := e.N.eval c

def seat : Seat e where
  pos := e.point.eval c
  costs := e.point.costs c
  close hy := by
    obtain ⟨d, hd, hc⟩ := close_iff_near.mp (c.close hy)
    exact close_iff_near.mpr
      ⟨_, ⟨e.pad.mem hd, (e.pad.margin hd).field⟩, (e.near hd hc).map continuousAt_fst⟩

lemma scale_lam : Scale c.lam 1 := by
  refine .of_near (e.lam.costs _) ?_
  intro y hy
  obtain ⟨d, hd, hc⟩ := close_iff_near.mp (c.close hy)
  exact ⟨_, (e.pad.margin hd).lam, (e.near hd hc).map continuousAt_snd.fst⟩

lemma xi : c.lam • e.X ≗ c.seat.I + c.tick • c.vel := by
  intro y hy
  obtain ⟨ε, tiny, tr⟩ := (e.curve (c.close hy)).traces
  suffices Ev (‖(c.lam • e.X).run y -
      (c.seat.I + c.tick • c.vel).run y‖ ≤ ε) by ugrow [this, tiny]
  exact tr.mono fun h => h.ξ

lemma omega_zero : c.seat.Ω ≗ 0 := by
  have orth : e.X ⋈ c.vel ≗ 0 := by
    apply Matches.of_exact
    intro y hy
    obtain ⟨_, _, tr⟩ := (e.curve (c.close hy)).traces
    exact tr.mono fun h => h.orthogonal
  have hv := (Matches.refl e.X).br c.xi.symm
  rw [br_add, br_smul, br_smul, br_XX, mul_zero, X_I] at hv
  grw [orth] at hv
  rwa [mul_zero, add_zero] at hv

end Station

/-! ### Frame on light panels -/

namespace Light
variable (l : Light e)

def seat := l.c.seat
def lam := l.c.lam
def vel := l.c.vel
def N := l.c.N
def L := e.L.eval l.c
def E (i : Fin 3) := (e.angular i).eval l.c
def P (i j : Fin 3) := (e.P i j).eval l.c
def Q (i j : Fin 3) := (e.Q i j).eval l.c

lemma scale_lam : Scale l.lam 1 := l.c.scale_lam
lemma cost_lam : l.lam ◁ 1 := l.scale_lam.costs
lemma cost_vel : l.vel ◁ 1 := e.vel.costs _
lemma cost_N : l.N ◁ 1 := e.N.costs _
lemma cost_L : l.L ◁ 1 := e.L.costs _
lemma cost_E (i : Fin 3) : l.E i ◁ 1 := (e.angular i).costs _
lemma cost_P (i j : Fin 3) : l.P i j ◁ 1 := (e.P i j).costs _
lemma cost_Q (i j : Fin 3) : l.Q i j ◁ 1 := (e.Q i j).costs _

lemma xi : l.lam • e.X ≗ l.seat.I + l.s • l.vel := l.c.xi
lemma omega_zero : l.seat.Ω ≗ 0 := l.c.omega_zero

/-- Half shear. -/
def shear (i j : Fin 3) := l.v * l.P i j - l.Q i j

lemma shear_run (i j : Fin 3) [UIdx] (t) :
    (l.shear i j).run t = e.cal.sigma e.f (e.l.view (e.p t)) i j := by
  unfold Lace.sigma
  have h : (e.l.view (e.p t) 0)⁻¹ = l.v.run t := inv_inv _
  rw [h]
  rfl

section
variable (F : e.LaceField (V 6))

/-- Covariant derivative already on lace coordinates, evaluated
on a lace vector section. -/
def CD (x : Sec e (V 4)) :=
  F.d.eval l.c ◆ x +
    l.seat.A ◆ (e.point.d.eval l.c ◆ x) ◆ (F.eval l.c)

lemma CD_axis (i : Fin 4) [UIdx] (t) : (l.CD F (axis i)).run t =
    Cartan.D (e.cal.A e.f) F.run (l.c.pos.run t) i := rfl

lemma CD_smul (a : Sec e ℝ) (x : Sec e (V 4)) :
    l.CD F (a • x) = a • l.CD F x := by
  simp only [CD, act_smul, smul_act, smul_add]

lemma CD_sub (x y : Sec e (V 4)) :
    l.CD F (x - y) = l.CD F x - l.CD F y := by
  simp only [CD, act_sub, sub_act]
  abel

@[gcongr] lemma CD_congr {x y : Sec e (V 4)} (h : x ≗ y) :
    l.CD F x ≗ l.CD F y := by unfold CD; gcongr

lemma cost_CD (i : Fin 4) : l.CD F (axis i) ◁ 1 :=
  ((F.d.costs _).act (costs_axis _)).add
    ((l.seat.cost_A.act ((e.point.d.costs _).act (costs_axis _))).act (F.costs _))

end

def ζ (i : Fin 3) := l.CD e.L (axis i.succ) ⋈ l.N

lemma cost_ζ (i : Fin 3) : l.ζ i ◁ 1 := (l.cost_CD _ _).br l.cost_N

def proj (i j : Fin 3) : Sec e ℝ :=
  fixed ((1 : Mat 3 3) i j) - l.w i * l.w j

omit [CurveAPI] in
lemma unit_c (hy : e.Nbh y) :
    Ev (rad (sp (l.c.pos.run y)) = 1) := l.unit hy

omit [CurveAPI] in
lemma proj_run [UIdx] {t} (hu : rad (sp (l.c.pos.run t)) = 1) (i j : Fin 3) :
    (l.proj i j).run t = screen (sp (l.c.pos.run t)) i j := by
  rw [screen, dir, hu, inv_one, one_smul]
  rfl

section Laws
variable [ScriAPI]

omit [CurveAPI] in
private lemma by_law {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : Sec e E}
    (h : ∀ [UIdx] t ε, e.cal.Laws e.f (l.c.pos.run t) ε →
      rad (sp (l.c.pos.run t)) = 1 → Match ε (x.run t) (y.run t)) :
    x ≗ y := by
  intro t ht
  obtain ⟨ε, tiny, laws⟩ := ScriAPI.frame e.blend e.pad (l.c.close ht)
  have bound : Ev (‖x.run t - y.run t‖ ≤ ε) := by
    filter_upwards [laws, l.unit_c ht] with i law hu using h _ _ law hu
  ugrow [bound, tiny]

lemma radial_E : ∑ i : Fin 3, l.w i • l.E i ≗ 0 := by
  apply l.by_law
  intro _ t ε h _
  rw [sum_run]
  exact h.gram.radial

lemma ee (i j : Fin 3) : l.E i ⋈ l.E j ≗ l.proj i j := by
  apply l.by_law
  intro _ t ε h hu
  rw [l.proj_run hu]
  have k := h.gram.ee i j
  rw [hu, one_pow, div_one] at k
  exact k

lemma ev (i : Fin 3) : l.E i ⋈ l.vel ≗ 0 :=
  l.by_law (fun _ _ h _ => h.gram.ev i)

lemma en (i : Fin 3) : l.E i ⋈ l.N ≗ 0 :=
  l.by_law (fun _ _ h _ => h.gram.en i)

lemma iv : l.seat.I ⋈ l.vel ≗ 0 :=
  l.by_law (fun _ _ h _ => h.gram.iv)

lemma iN : l.seat.I ⋈ l.N ≗ 0 :=
  l.by_law (fun _ _ h _ => h.gram.iN)

lemma il : l.seat.I ⋈ l.L ≗ 1 :=
  l.by_law (fun _ _ h _ => h.gram.il)

lemma vv : l.vel ⋈ l.vel ≗ 0 :=
  l.by_law (fun _ _ h _ => h.gram.vv)

lemma vn : l.vel ⋈ l.N ≗ 1 :=
  l.by_law (fun _ _ h _ => h.gram.vn)

lemma vl : l.vel ⋈ l.L ≗ 0 :=
  l.by_law (fun _ _ h _ => h.gram.vl)

lemma nn : l.N ⋈ l.N ≗ 1 :=
  l.by_law (fun _ _ h _ => h.gram.nn)

lemma nl : l.N ⋈ l.L ≗ 0 :=
  l.by_law (fun _ _ h _ => h.gram.nl)

lemma ll : l.L ⋈ l.L ≗ 0 :=
  l.by_law (fun _ _ h _ => h.gram.ll)

lemma dvel : l.CD e.vel (axis 0) ≗ 0 :=
  l.by_law (fun _ _ h _ => by rw [CD_axis]; exact h.dV)

lemma dN : l.CD e.N (axis 0) ≗ 0 :=
  l.by_law (fun _ _ h _ => by rw [CD_axis]; exact h.dN)

lemma dL : l.CD e.L (axis 0) ≗ 0 :=
  l.by_law (fun _ _ h _ => by rw [CD_axis]; exact h.dL)

lemma angular_L (i : Fin 3) :
    l.CD e.L (axis i.succ) ≗
      l.ζ i • l.vel - ∑ j : Fin 3, l.Q i j • l.E j := by
  apply l.by_law
  intro _ t ε h _
  rw [sub_run, sum_run, smul_run, ζ, br_run, CD_axis]
  exact h.angular i

end Laws

section

omit [CurveAPI]

private lemma entry_px {A B : Mat 3 3} {ε : ℝ} (h : Match ε A B) (i j : Fin 3) :
    Match ε (A i j) (B i j) :=
  ((A - B).norm_entry_le_entrywise_sup_norm (i := i) (j := j)).trans h

private lemma vec_px {A B : V 3} {ε : ℝ} (h : Match ε A B) (i : Fin 3) :
    Match ε (A i) (B i) :=
  (norm_le_pi_norm (A - B) i).trans h

/-- Extrinsic projection. -/
lemma project {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Fin 3 → Sec e E) (h : ∑ i, l.w i • f i ≗ 0) (i : Fin 3) :
    ∑ j, l.proj i j • f j ≗ f i := by
  have first : ∑ j, fixed (e := e) ((1 : Mat 3 3) i j) • f j = f i := by
    apply ext_run
    intro _ t
    simp [Matrix.one_apply]
  simp only [proj, sub_smul, Finset.sum_sub_distrib, first, mul_smul, ← Finset.smul_sum]
  grw [h]
  rw [smul_zero, sub_zero]

end

lemma shear_sym [ScriAPI] (i j : Fin 3) :
    l.shear i j ≗ l.shear j i := by
  have p : l.P i j ≗ l.P j i :=
    l.by_law fun _ _ h _ => entry_px h.stfP.symm j i
  have q : l.Q i j ≗ l.Q j i :=
    l.by_law fun _ _ h _ => entry_px h.stfQ.symm j i
  unfold shear
  gcongr

lemma shear_radial [ScriAPI] (i : Fin 3) :
    ∑ j, l.w j * l.shear i j ≗ 0 := by
  have p : ∑ j, l.P i j * l.w j ≗ 0 := by
    apply l.by_law
    intro _ t ε h _
    rw [sum_run]
    exact vec_px h.stfP.radial i
  have q : ∑ j, l.Q i j * l.w j ≗ 0 := by
    apply l.by_law
    intro _ t ε h _
    rw [sum_run]
    exact vec_px h.stfQ.radial i
  simp only [mul_comm (l.w _) (l.shear _ _)]
  simp only [shear, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  grw [p, q]
  rw [mul_zero, sub_self]

private lemma angular_N_raw [AngularAPI] (i : Fin 3) :
    l.CD e.N (axis i.succ) ≗
      (∑ j, (l.proj i j - l.P i j) • l.E j) - l.ζ i • l.seat.I := by
  intro y hy
  have law := AngularAPI.angular e.blend e.pad (l.c.close hy) i
  have change {a b : Hy ℝ} (h : a ≺[e.z.large] 1) (he : Ev (a = b)) :
      b ≺[e.z.large] 1 := by ugrow [h, he]
  apply change law
  filter_upwards [l.unit_c hy] with k hu
  simp only [sub_run, sum_run, smul_run, l.proj_run hu]
  rfl

lemma angular_N [ScriAPI] [AngularAPI] (i : Fin 3) :
    l.CD e.N (axis i.succ) ≗
      (l.E i - ∑ j, l.P i j • l.E j) - l.ζ i • l.seat.I := by
  grw [l.angular_N_raw i]
  simp only [sub_smul, Finset.sum_sub_distrib]
  grw [l.project l.E l.radial_E i]

lemma angular_vel (i : Fin 3) : l.CD e.vel (axis i.succ) = l.E i := ext_run fun _ => l.CD_axis _ _ _

end Light

/-! ### Cost of half shear

In the late case, P is negligible at the tip at every angle. Use
increment in tick time. -/

namespace Light
variable (l : Light e)

omit [CurveAPI] in
lemma tick_cost : l.s • axis (e := e) (0 : Fin 4) ◁ S :=
  l.cost_s.smul (costs_axis _)

variable (long : 1 ≺ e.u)
include long

section
omit [CurveAPI]

lemma tick_step : Step (l.s • axis (e := e) (0 : Fin 4)) := by
  refine ⟨l.tick_cost.weaken, fun hy => ?_⟩
  simp only [smul_run, axis, fixed_run, norm_smul]
  ugrow [l.small_s long hy]

omit long in
private lemma zero_diff :
    box 0 l.ω + l.s • axis (e := e) (0 : Fin 4) = l.c.pos := by
  apply ext_run
  intro _ t
  change tx 0 _ + _ • Pi.single 0 1 = tx _ _
  rw [← tx_single_zero, ← tx_smul, ← tx_add, smul_zero, add_zero, mul_one, zero_add]
  rfl

def zeroTick : Anchor e where
  pos := box 0 l.ω
  costs := Costs.zero.box l.cost_ω
  close hy := (l.c.close hy).move (by
    rw [← l.zero_diff]
    simp only [add_run, sub_add_cancel_left, norm_neg]
    exact (l.tick_step long).small hy)

lemma tick_back : (l.zeroTick long).shift (l.tick_step long) = l.c :=
  Station.ext l.zero_diff

end

variable [ScriAPI]

omit [CurveAPI] in
lemma by_tip {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : Sec e E}
    (h : ∀ [UIdx] t ε, e.cal.AtTip e.f (l.ω.run t) ε →
      dir (l.ω.run t) = l.ω.run t → Match ε (x.run t) (y.run t)) :
    x ≗ y := by
  intro t ht
  obtain ⟨d, hd, near⟩ := l.arc_near
  have hb : ‖l.ω.run t‖ ≐ 1 := by
    have hn : Near (𝓝 ‖sp d‖) ‖l.ω.run t‖ :=
      (near t ht).map continuous_sp.norm.continuousAt
    rw [near_nhds_iff] at hn
    simp only [Real.dist_eq] at hn
    ugrow [hn, norm_pos_iff.mpr hd.1]
  obtain ⟨ε, tiny, tip⟩ := ScriAPI.tip _ e.blend (l.quiet long) hb.1 hb.2
  have bound : Ev (‖x.run t - y.run t‖ ≤ ε) := by
    filter_upwards [tip, l.unit ht] with i law hu
    exact h _ _ law (by rw [dir, hu, inv_one, one_smul])
  ugrow [bound, tiny]

lemma better_P (i j : Fin 3) : l.P i j ◁ S := by
  have zero : (e.P i j).eval (l.zeroTick long) ≗ 0 :=
    l.by_tip long fun _ _ law _ => entry_px law.P i j
  have h := (e.P i j).increment (l.zeroTick long) (l.tick_step long) l.tick_cost
  rw [l.tick_back long] at h
  exact h.total zero.costs

omit long in
lemma cost_shear (i j : Fin 3) : l.shear i j ◁ 1 := by
  refine Costs.sub ?_ (l.cost_Q _ _)
  by_cases short : e.u ≲ 1
  · have c : l.v ◁ 1 :=
      l.cost_v.adapt (by simp only [Env.amount_u, Env.amount_one]; ugrow [short])
    exact c.mul (l.cost_P _ _)
  · exact l.cost_v.mul (l.better_P short i j)

end Light

/-! ### Radial derivatives and panel columns -/

omit [CurveAPI] in
private lemma radial_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} {q : V 4}
    (d : DifferentiableAt ℝ f q)
    (h : ∀ r : ℝ, 0 < r → f (stretch r q) = f q) :
    fderiv ℝ f q (tx 0 (sp q)) = 0 := by
  let v := tx 0 (sp q)
  have der : HasDerivAt (fun t : ℝ => q + t • v) v 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add q
  have d₂ : HasDerivAt (fun t : ℝ => f (q + t • v)) (fderiv ℝ f q v) 0 := by
    apply HasFDerivAt.comp_hasDerivAt _ _ der
    simpa using d.hasFDerivAt
  refine d₂.unique ((hasDerivAt_const _ (f q)).congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
  have eq : stretch (1 + t) q = q + t • v := by
    unfold stretch v
    rw [add_smul, one_smul, ← tx_smul, mul_zero]
    exact (show tx (q 0) (sp q + t • sp q) = tx (q 0) (sp q) + tx 0 (t • sp q) by
      rw [← tx_add, add_zero]).trans (by rw [tx_sp])
  exact eq ▸ h (1 + t) (by linarith)

omit [CurveAPI] in
private lemma Light.radial_local (l : Light e)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : e.LaceField E)
    (hom : ∀ [UIdx] (r : ℝ), 0 < r → ∀ q, F.run (stretch r q) = F.run q) :
    F.d.eval l.c ◆ l.radial ≗ 0 := by
  apply Matches.of_exact
  intro y hy
  exact (F.diff (l.c.close hy)).mono fun d => radial_zero d fun _ hr => hom _ hr _

private lemma Light.radial_CD (l : Light e) (F : e.LaceField (V 6))
    (hom : ∀ [UIdx] (r : ℝ), 0 < r → ∀ q, F.run (stretch r q) = F.run q) :
    l.CD F l.radial ≗ 0 := by
  unfold Light.CD
  grw [l.radial_local F hom, l.radial_local e.point (fun r => e.f.pos_stretch e.l)]
  rw [act_zero, zero_act, add_zero]

namespace Conic

variable (l : Conic e) (h : e.Extra)

private def down (F : (e.up h).LaceField (V 6)) : e.LaceField (V 6) :=
  ⟨F.run, fun hx => (F.jet hx).of_le (Eventually.of_forall fun _ => Nat.le_succ _)⟩

section
variable (F : (e.up h).LaceField (V 6))

private lemma chain (a : Sec e ℝ) (i : Fin 4) :
    a • (l.up h).seat.D i (F.eval (l.up h).c) ≗
      l.CD (down h F) (a • del i (l.up h).c.pos) := by
  rw [Light.CD_smul, Station.D]
  have point :
      del i (l.up h).seat.pos ≗
      e.point.d.eval l.c ◆ del i (l.up h).c.pos :=
    (e.up h).point.chain (l.up h).c i
  grw [point, F.chain (l.up h).c i]
  rfl

private lemma dt_zero
    (zero : l.CD (down h F) (axis 0) ≗ 0) :
    e.dt • (l.up h).seat.D 0 (F.eval (l.up h).c) ≗ 0 := by
  grw [l.chain h F, l.dt_c h]
  rw [Light.CD_smul]
  grw [zero]
  rw [smul_zero]

private lemma ds_field
    (hom : ∀ [UIdx] (r : ℝ), 0 < r → ∀ q, F.run (stretch r q) = F.run q)
    (i : Fin 3) :
    e.ds • (l.up h).seat.D i.succ (F.eval (l.up h).c) ≗
      l.z • l.CD (down h F) (axis i.succ) := by
  grw [l.chain h F, l.ds_c h]
  rw [Light.CD_smul, Light.CD_sub, Light.CD_smul]
  grw [l.radial_CD _ hom]
  rw [smul_zero, sub_zero]

end

lemma dt_vel [ScriAPI] :
    e.dt • (l.up h).seat.D 0 (l.up h).vel ≗ 0 :=
  l.dt_zero h (e.up h).vel l.dvel

lemma ds_vel (i : Fin 3) :
    e.ds • (l.up h).seat.D i.succ (l.up h).vel ≗
      l.z • l.CD e.vel (axis i.succ) :=
  l.ds_field h (e.up h).vel (fun _ => e.f.vel_stretch e.l) i

lemma dt_L [ScriAPI] :
    e.dt • (l.up h).seat.D 0 (l.up h).L ≗ 0 :=
  l.dt_zero h (e.up h).L l.dL

lemma ds_L (i : Fin 3) :
    e.ds • (l.up h).seat.D i.succ (l.up h).L ≗
      l.z • l.CD e.L (axis i.succ) :=
  l.ds_field h (e.up h).L (fun _ => e.f.L_stretch e.l) i

lemma dt_N [ScriAPI] :
    e.dt • (l.up h).seat.D 0 (l.up h).N ≗ 0 :=
  l.dt_zero h (e.up h).N l.dN

lemma ds_N (i : Fin 3) :
    e.ds • (l.up h).seat.D i.succ (l.up h).N ≗
      l.z • l.CD e.N (axis i.succ) :=
  l.ds_field h (e.up h).N (fun _ => e.f.N_stretch e.l) i

end Conic

omit [CurveAPI] in
lemma Station.D_I {h : e.Extra} (P : Seat (e.up h)) (i : Fin 4) :
    P.D i P.I ≗ 0 := by
  have d : del i P.I ≗ P.low.dI ◆ del i P.pos := (e.up h).I.chain P i
  rw [Station.D]
  grw [d, P.low.parallel]
  exact .of_eq (neg_add_cancel _)

/-! ### Model lift and its bounded columns -/

namespace Light
variable (l : Light e)

/-- The desired lift: radial multiple of the scaled canonical
tractor at scri plus a calibrated transverse vector. Here we
already put in the incidence ξ ≗ I + s V. -/
def Y :=
  (l.r + l.v) • l.vel + l.L - l.v • l.N + (l.v * l.length) • l.seat.I

def Wt := l.vel - l.N

/-- First correction in a spatial column. -/
def first (i : Fin 3) :=
  l.ζ i • l.vel + ∑ j, l.shear i j • l.E j

def main (i : Fin 3) := l.w i • l.vel + l.E i
def Ws (i : Fin 3) := l.main i + l.z • l.first i

lemma cost_Wt : l.Wt ◁ 1 := l.cost_vel.sub l.cost_N
lemma cost_main (i) : l.main i ◁ 1 :=
  ((l.cost_w i).smul l.cost_vel).add (l.cost_E i)

variable [ScriAPI]

lemma cost_first (i) : l.first i ◁ 1 :=
  ((l.cost_ζ i).smul l.cost_vel).add
    (Costs.sum fun j _ => (l.cost_shear i j).smul (l.cost_E j))

lemma cost_Ws (i) : l.Ws i ◁ 1 :=
  (l.cost_main i).add (l.cost_z.smul (l.cost_first i)).weaken

lemma tt : l.Wt ⋈ l.Wt ≗ -1 := by
  rw [Wt, sub_br, br_sub, br_sub, br_comm l.N l.vel]
  grw [l.vv, l.vn, l.nn]
  rw [sub_self, sub_zero, zero_sub]

private lemma main_time (i) : l.main i ⋈ l.Wt ≗ -l.w i := by
  rw [main, Wt, add_br, smul_br, br_sub, br_sub]
  grw [l.vv, l.vn, l.ev i, l.en i]
  rw [sub_self, add_zero, zero_sub, mul_neg, mul_one]

private lemma main_vel (i) : l.main i ⋈ l.vel ≗ 0 := by
  rw [main, add_br, smul_br]
  grw [l.vv, l.ev i]
  rw [mul_zero, add_zero]

private lemma main_E (i j) : l.main i ⋈ l.E j ≗ l.proj i j := by
  rw [main, add_br, smul_br, br_comm l.vel]
  grw [l.ev j, l.ee i j]
  rw [mul_zero, zero_add]

private lemma main_pair (i j) : l.main i ⋈ l.main j ≗ l.proj i j := by
  rw [show l.main j = l.w j • l.vel + l.E j from rfl, br_add, br_smul]
  grw [l.main_vel i, l.main_E i j]
  rw [mul_zero, zero_add]

private lemma main_first (i j) : l.main i ⋈ l.first j ≗ l.shear i j := by
  rw [first, br_add, br_smul, br_sum]
  grw [l.main_vel i]
  rw [mul_zero, zero_add]
  refine Matches.trans ?_ ((l.project (l.shear j) (l.shear_radial j) i).trans (l.shear_sym j i))
  apply Matches.sum
  intro k _
  rw [br_smul, smul_eq_mul, mul_comm (l.shear _ _)]
  grw [l.main_E i k]

/-- Minkowski pair on mixed columns up to O(1/R). -/
lemma mixed (i) : l.Ws i ⋈ l.Wt - -l.w i ◁ Z := by
  rw [Ws, add_br]
  grw [l.main_time i]
  rw [add_sub_cancel_left]
  exact (l.cost_z.smul (l.cost_first i)).br l.cost_Wt

/-- Minkowski plus twice the shear term, up to O(1/R²). -/
lemma pair (i j) :
    l.Ws i ⋈ l.Ws j - l.proj i j - (2 * l.z) * l.shear i j ◁ Z ^ 2 := by
  rw [Ws, Ws, add_br, br_add, br_add, br_smul, smul_br, br_comm (l.first i) (l.main j)]
  grw [l.main_pair i j, l.main_first i j, l.main_first j i, l.shear_sym j i]
  exact ((l.cost_z.smul (l.cost_first i)).br (l.cost_z.smul (l.cost_first j))).congr
    (.of_eq (by ring))

end Light

namespace Conic

variable (l : Conic e) (h : e.Extra)

omit [CurveAPI] in
private lemma dIcoeff (i : Fin 4) :
    del i ((l.up h).v * (l.up h).length) ≗
      l.v * del i (l.up h).r + (l.r + l.v) * del i (l.up h).v := by
  rw [Light.length]
  grw [del_mul, del_add, del_mul]
  rw [Env.half, half, del_fixed, zero_mul, zero_add]
  change del i _ * (l.r + e.half * l.v) +
    l.v * (_ + e.half * _) ≗ _
  apply Matches.of_eq
  apply ext_run
  intro _ t
  simp only [mul_run, add_run, Env.half_run]
  ring

/-- Model-lift derivative formula with column normalizer a. -/
private lemma derivative (a : Sec e ℝ) (i : Fin 4) :
    let u := l.up h
    a • u.seat.D i u.Y ≗
      (a * del i u.r + a * del i u.v) • l.vel +
        (l.r + l.v) • a • u.seat.D i u.vel + a • u.seat.D i u.L -
      ((a * del i u.v) • l.N + l.v • a • u.seat.D i u.N) +
      (l.v * (a * del i u.r) + (l.r + l.v) * (a * del i u.v)) • l.seat.I := by
  intro u
  rw [Light.Y]
  grw [Station.D_add, Station.D_sub, Station.D_add,
    Station.D_smul, Station.D_smul, Station.D_smul,
    Station.D_I, del_add, l.dIcoeff h]
  rw [smul_zero, add_zero]
  apply Matches.of_eq
  rw [← mul_add a, mul_left_comm l.v a, mul_left_comm (l.r + l.v) a, ← mul_add a,
    smul_comm (l.r + l.v) a, smul_comm l.v a]
  simp only [smul_add, smul_sub, smul_smul]
  rfl

lemma column_t [ScriAPI] :
    (l.up h).seat.Column (l.up h).Y S 0 e.dt l.Wt := by
  refine ⟨e.cost_dt, l.cost_Wt, l.r + l.v, l.cost_r.add l.cost_v.weaken, ?_⟩
  refine Matches.trans (l.derivative h _ _) ?_
  grw [l.dt_vel h, l.dt_N h, l.dt_L h, l.dt_r h, l.dt_v h]
  simp only [smul_zero, zero_add, add_zero, one_smul, mul_zero, mul_one]
  rfl

lemma column_s [ScriAPI] [AngularAPI] (i : Fin 3) :
    (l.up h).seat.Column (l.up h).Y Z i.succ e.ds (l.Ws i) := by
  refine ⟨e.cost_ds, l.cost_Ws i, l.v * (l.w i + l.z * l.ζ i),
    l.cost_v.mul ((l.cost_w i).add (l.cost_z.mul (l.cost_ζ i)).weaken), ?_⟩
  refine Matches.trans (l.derivative h _ _) ?_
  grw [l.ds_vel h, l.ds_N h, l.ds_L h, l.ds_r h, l.ds_v h]
  rw [l.angular_vel]
  grw [l.angular_N, l.angular_L]
  simp only [zero_smul, zero_add, add_zero, mul_zero]
  rw [add_smul, smul_smul l.r]
  grw [l.r_z]
  rw [one_smul, Light.Ws, Light.main, Light.first]
  simp only [Light.shear, sub_smul, mul_smul l.v, Finset.sum_sub_distrib,
    ← Finset.smul_sum]
  rw [show (l.up h).seat.low.I = l.seat.I from rfl]
  apply Matches.of_eq
  module

end Conic

/-!
### The incidence calculation and displacement estimates

Working near the cone and also in overlap. Aim for the lift Y;
solving for a solder term and a multiple of X gives the
vector and scalar used in our placement.

Prove two key estimates for displacement b:

* That Y is attained, to an error O(U/R).
* Area: the scalar normalization `χ Ω` matches 1, to
  O(U/R²). This uses a correction in the displacement.

These hold even where we interpolate to match the sleeve.
-/

namespace Light
variable (l : Light e)

def K := l.s • l.L + e.half • l.vel - l.N
def dir := l.seat.back ◆ (fixed mid ◆ l.K)
def alpha := fixed (ix 1) ◆ (l.K - l.seat.θ ◆ l.dir)

def beta := -(e.half * (l.seat.H l.dir l.dir ⋈ l.vel))
def den := l.lam * l.length + l.alpha

def χ := l.den * l.v

lemma cost_K : l.K ◁ 1 :=
  ((l.cost_s.weaken (s := 1) |>.smul l.cost_L).add (e.cost_half.smul l.cost_vel)).sub l.cost_N
lemma cost_dir : l.dir ◁ 1 := l.seat.cost_back.act (l.cost_K.map _)
lemma cost_alpha : l.alpha ◁ 1 := (l.cost_K.sub (l.seat.cost_θ.act l.cost_dir)).map _
lemma cost_beta : l.beta ◁ 1 :=
  (e.cost_half.mul ((l.seat.cost_H l.cost_dir l.cost_dir).br l.cost_vel)).neg

lemma scale_den : Scale l.den R :=
  (l.scale_lam.mul l.scale_length).perturb (by
    rw [den, add_sub_cancel_left]
    exact l.cost_alpha)

lemma scale_χ : Scale l.χ (R * U) := l.scale_den.mul l.scale_v

def k := l.scale_den.inv
def step := (l.k * (1 - l.k * l.beta)) • l.dir

lemma cost_k : l.k ◁ Z := l.scale_den.costs_inv

lemma k_mul : l.k * l.den ≗ 1 := l.scale_den.inv_mul

lemma χ_k : l.χ * l.k ≗ l.v := by
  rw [χ, k, mul_right_comm]
  grw [l.scale_den.mul_inv]
  rw [one_mul]

lemma step_diff : l.step - l.k • l.dir ◁ Z ^ 2 := by
  rw [step, mul_sub, mul_one, sub_smul, sub_right_comm, sub_self, zero_sub]
  exact ((l.cost_k.mul (l.cost_k.mul l.cost_beta)).smul l.cost_dir).neg

lemma cost_step : l.step ◁ Z :=
  l.step_diff.weaken.total (l.cost_k.smul l.cost_dir)

lemma den_run [UIdx] (t) : l.den.run t = Place.den e.l e.f (e.p t) := rfl
lemma step_run [UIdx] (t) : l.step.run t = Place.step e.l e.f (e.p t) := by
  have d : l.dir.run t = Place.dir e.l e.f (e.p t) := rfl
  have k : l.k.run t = (Place.den e.l e.f (e.p t))⁻¹ :=
    congrArg Inv.inv (l.den_run t)
  have b : l.beta.run t = Place.beta e.l e.f (e.p t) := by
    rw [Place.beta, ← d]; rfl
  rw [step, Place.step, smul_run, mul_run, sub_run, mul_run, b, d, k, one_run]

/-! ### Solving the incidence -/

section
variable [ScriAPI]

lemma I_K : l.seat.I ⋈ l.K ≗ l.s := by
  rw [K, br_sub, br_add, br_smul, br_smul]
  grw [l.iN, l.iv, l.il]
  rw [sub_zero, mul_zero, mul_one, add_zero]

lemma vel_K : l.vel ⋈ l.K ≗ -1 := by
  rw [K, br_sub, br_add, br_smul, br_smul]
  grw [l.vl, l.vv, l.vn]
  rw [mul_zero, mul_zero, add_zero, zero_sub]

lemma K_K : l.K ⋈ l.K ≗ 0 := by
  have hk : l.L ⋈ l.K ≗ 0 := by
    rw [K, br_sub, br_add, br_smul, br_smul, br_comm _ l.vel, br_comm _ l.N]
    grw [l.ll, l.vl, l.nl]
    rw [mul_zero, mul_zero, add_zero, sub_zero]
  have hn : l.N ⋈ l.K ≗ e.half - 1 := by
    rw [K, br_sub, br_add, br_smul, br_smul, br_comm _ l.vel]
    grw [l.nl, l.vn, l.nn]
    rw [mul_zero, zero_add, mul_one]
  change (l.s • l.L + e.half • l.vel - l.N) ⋈ l.K ≗ _
  rw [sub_br, add_br, smul_br, smul_br]
  grw [hk, hn, l.vel_K]
  apply Matches.of_eq
  have h : e.half + e.half = 1 := half_add
  linear_combination -h

lemma X_K : e.X ⋈ l.K ≗ 0 := by
  apply l.scale_lam.unit_mul
  rw [← smul_br]
  grw [l.xi]
  rw [add_br, smul_br]
  grw [l.I_K, l.vel_K]
  rw [mul_neg_one, add_neg_cancel]

lemma split : l.seat.θ ◆ l.dir + l.alpha • e.X ≗ l.K :=
  l.seat.split l.X_K

lemma θ_dir : l.seat.θ ◆ l.dir ≗ l.K - l.alpha • e.X := by
  grw [← l.split]
  rw [add_sub_cancel_right]

lemma null_dir : (l.seat.θ ◆ l.dir) ⋈ (l.seat.θ ◆ l.dir) ≗ 0 := by
  grw [l.θ_dir]
  rw [br_sub, sub_br, sub_br, smul_br, smul_br, br_smul, br_smul, br_XX,
    br_comm l.K e.X]
  grw [l.K_K, l.X_K]
  simp only [mul_zero, sub_self]
  rfl

lemma slope : (l.seat.θ ◆ l.dir) ⋈ l.seat.I ≗ l.s := by
  grw [l.θ_dir]
  rw [sub_br, smul_br, Station.X_I, br_comm]
  grw [l.I_K, l.omega_zero]
  rw [mul_zero, sub_zero]

lemma curve :
    e.half * (l.seat.H l.dir l.dir ⋈ l.seat.I) ≗ l.s * l.beta := by
  have i : l.seat.I ≗ l.lam • e.X - l.s • l.vel := by
    grw [l.xi]; rw [add_sub_cancel_right]
  grw [i]
  rw [br_sub, br_smul, br_smul, br_comm _ e.X]
  grw [Station.X_H, l.null_dir]
  unfold beta
  exact .of_eq (by ring)

end

private def extra := l.alpha + e.half * l.v * l.lam
private def across :=
  l.L + l.v • (l.vel - l.N) + (e.half * l.v ^ 2) • l.seat.I

private lemma den_eq : l.den = l.r * l.lam + l.extra := by
  unfold den length extra; ring

private lemma across_run [UIdx] (t) :
    l.across.run t = e.cal.T e.f (l.c.pos.run t) := by
  have h : (l.c.pos.run t 0)⁻¹ = l.v.run t := inv_inv _
  rw [Lace.T, h, mul_inv, ← inv_pow, h, ← one_div]
  rfl

private lemma ray :
    (l.v * l.lam) • e.X ≗ l.v • l.seat.I + l.vel := by
  rw [mul_smul]
  grw [l.xi]
  rw [smul_add, smul_smul]
  grw [l.v_s]
  rw [one_smul]

section
variable [ScriAPI]

private lemma transverse :
    l.across ≗ l.v • (l.seat.θ ◆ l.dir) + (l.v * l.extra) • e.X := by
  grw [l.θ_dir]
  rw [K, smul_sub, smul_sub, smul_add, smul_smul]
  grw [l.v_s]
  have eq : l.v * l.extra = l.v * l.alpha + (e.half * l.v) * (l.v * l.lam) := by
    unfold extra; ring
  rw [eq, add_smul, mul_smul (e.half * l.v)]
  grw [l.ray]
  apply Matches.of_eq
  unfold across
  apply ext_run
  intro _ t
  simp only [smul_run, mul_run, Env.half_run, sub_run, add_run, one_run, pow_run]
  module

lemma incidence :
    l.Y ≗ l.χ • e.X + l.v • (l.seat.θ ◆ l.dir) := by
  have y : l.Y = l.r • (l.v • l.seat.I + l.vel) + l.across := by
    unfold Y length across
    module
  rw [y]
  grw [← l.ray, l.transverse]
  rw [χ, l.den_eq]
  exact .of_eq (by module)

/-! ### Step correction -/

private lemma step_area :
    l.χ * (l.seat.shift l.cost_step.step).Ω - 1 ◁ Z ^ 2 * U := by
  have h := l.scale_χ.costs.mul (l.seat.taylor l.cost_step)
  grw [l.omega_zero] at h
  rw [sub_zero, mul_sub] at h
  refine h.trans ?_
  rw [step, act_smul, Station.H_smul_left, Station.H_smul_right,
    smul_br, smul_br, smul_br, mul_left_comm e.half, mul_left_comm e.half]
  grw [l.slope, l.curve]
  rw [show _ - 1 = (l.χ * l.k * l.s) *
    (1 - (l.k * l.beta) ^ 2 * (1 + (1 - l.k * l.beta))) - 1 by ring]
  grw [l.χ_k, l.v_s]
  rw [one_mul, sub_right_comm, sub_self, zero_sub]
  have c : l.k * l.beta ◁ Z := l.cost_k.mul l.cost_beta
  exact (((c.pow 2).mul (Costs.one.add (Costs.one.sub c.weaken))).neg).weaken

end

/-! ### Sleeve correction -/

namespace NearStart

variable {l} (h : l.NearStart)
include h

private lemma kick (hy : e.Nbh y) : Ev (e.l.Hits e.f (l.c.pos.run y)) := by
  have lt : e.δ / 2 < e.ρ := by linarith [e.pad.pos, e.pad.lt]
  filter_upwards [CurveAPI.lit e.blend, l.unit_c hy,
    l.scale_s.pos hy, h.gap hy] with i start unit pos gap
  have nz : sp (l.c.pos.run y) ≠ 0 := rad_pos_iff.mp (unit.symm ▸ zero_lt_one)
  exact (CurveAPI.hits (start _ nz pos (lt_trans gap lt)) e.blend.low).self_of_nhds

omit [CurveAPI] in
private lemma kickoff (hy : e.Nbh y) :
    Ev (e.l.atScri (l.c.pos.run y) = h.start.pos.run y) := by
  filter_upwards [l.unit_c hy] with i u
  rw [Sleeve.atScri, plot_zero, SmoothBranching.dir, u, inv_one, one_smul]
  exact (l.q_ret y).symm

private lemma same_position (hy : e.Nbh y) :
    Ev (e.l.map (h.start.pos.run y) = l.seat.pos.run y) := by
  filter_upwards [h.kick hy, h.kickoff hy] with i hit eq
  rw [← eq, ← hit.pos]
  rfl

private lemma same_factor : e.factor.eval h.start ≗ l.v * l.lam := by
  have eq : l.lam ≗ l.s * e.factor.eval h.start := by
    apply Matches.of_exact
    intro y hy
    filter_upwards [h.kick hy, h.kickoff hy] with i hit eq
    simpa only [eq] using! hit.lam
  grw [eq]
  rw [← mul_assoc]
  grw [l.v_s]
  rw [one_mul]

private def map' := e.map.d.eval h.start ◆ l.radial
private def fac' := e.factor.d.eval h.start ◆ l.radial

private lemma side_run (hy : e.Nbh y) :
    Ev (e.l.side e.f (l.c.pos.run y) =
      (h.fac' • e.X + e.factor.eval h.start • (l.seat.θ ◆ h.map')).run y) := by
  filter_upwards [h.kickoff hy, h.same_position hy] with i eq pos
  simp only [Sleeve.side, eq, pos]
  rfl

variable [ScriAPI]

private lemma side :
    l.across ≗ h.fac' • e.X + e.factor.eval h.start • (l.seat.θ ◆ h.map') := by
  intro y hy
  have near := ScriAPI.side e.blend e.pad (l.c.close hy)
    ((l.scale_s.pos hy).and (h.gap hy))
  have ch {u v : Hy ℝ} (hu : u ≺[e.z.large] 1) (eq : Ev (u = v)) :
      v ≺[e.z.large] 1 := by ugrow [hu, eq]
  apply ch near
  filter_upwards [h.side_run hy] with i eq
  rw [l.across_run, ← eq]
  rfl

private lemma coefficients :
    l.lam • h.map' ≗ l.dir ∧ h.fac' ≗ l.v * l.extra := by
  have side := h.side
  grw [l.transverse, h.same_factor] at side
  rw [add_comm (h.fac' • _), mul_smul l.v l.lam, ← act_smul,
    ← act_smul, ← act_smul] at side
  obtain ⟨m, f⟩ := l.seat.split_unique side.symm
  exact ⟨l.scale_v.cancel m, f⟩

omit [ScriAPI] in
private lemma mismatch : l.z - l.k * l.lam ◁ Z ^ 2 := by
  have cheap : l.extra ◁ 1 :=
    l.cost_alpha.add ((e.cost_half.mul h.cost_v).mul l.cost_lam)
  have eq : l.z - l.k * l.lam ≗ l.z * l.k * l.extra := by
    rw [show l.extra = l.den - l.r * l.lam by rw [l.den_eq, add_sub_cancel_left]]
    rw [mul_sub, show l.z * l.k * (l.r * l.lam) = (l.z * l.r) * (l.k * l.lam) by ring, mul_assoc]
    grw [l.z_r, l.k_mul]
    rw [mul_one, one_mul]
  exact eq.transfer ((l.cost_z.mul l.cost_k).mul cheap)

private lemma compared :
    (e.place h.finish).pos - (l.seat.pos + l.step) ◁ Z ^ 2 := by
  have cmp :
      (e.place h.finish).pos - e.map.eval h.start -
        e.map.d.eval h.start ◆ (l.z • l.radial) ◁ Z ^ 2 :=
    e.map.increment_linear h.start _ (l.cost_z.smul l.cost_radial)
  have same : e.map.eval h.start ≗ l.seat.pos :=
    .of_exact fun _ => h.same_position
  grw [same] at cmp
  rw [act_smul] at cmp
  rw [← sub_sub]
  refine cmp.trans (Costs.trans ?_ l.step_diff.symm)
  grw [← h.coefficients.1]
  rw [smul_smul, map', ← sub_smul]
  exact h.mismatch.smul ((e.map.d.costs h.start).act l.cost_radial)

private lemma prefactor :
    e.factor.eval h.finish - l.z * l.χ ◁ Z ^ 2 := by
  have cmp :=
    e.factor.increment_linear h.start
      (l.cost_z.smul l.cost_radial).step (l.cost_z.smul l.cost_radial)
  rw [act_smul, smul_eq_mul] at cmp
  change e.factor.eval h.finish - _ - l.z * h.fac' ◁ _ at cmp
  grw [h.same_factor, h.coefficients.2] at cmp
  rw [χ, l.den_eq, show l.z * ((l.r * l.lam + l.extra) * l.v) =
      l.z * l.r * (l.v * l.lam) + l.z * (l.v * l.extra) by ring]
  grw [l.z_r]
  rw [one_mul, ← sub_sub]
  exact cmp

private lemma area :
    l.χ * (e.place h.finish).Ω - 1 ◁ Z ^ 2 := by
  have scale : e.factor.eval h.finish * (e.place h.finish).Ω ≗ l.z := by
    apply Matches.of_exact
    intro y hy
    filter_upwards [e.place_gauge h.finish hy, h.finish_z hy] with i e₁ e₂
    exact e₁.trans e₂
  apply (e.scale_factor h.finish).pay
  rw [smul_eq_mul, mul_sub, mul_one, mul_left_comm]
  grw [scale]
  rw [mul_comm]
  exact h.prefactor.symm

end NearStart

end Light

/-! ### Interpolating -/

omit [CurveAPI] in
private lemma interpolate (P Q T : Seat e) {a χ : Sec e ℝ}
    (close : Q.pos - P.pos ◁ Z ^ 2)
    (ha : a ◁ 1)
    (path : T.pos - P.pos ≗ a • (Q.pos - P.pos))
    (hc : χ ◁ R * U)
    (base : χ * P.Ω - 1 ◁ Z ^ 2 * U)
    (target : χ * Q.Ω - 1 ◁ Z ^ 2 * U) :
    χ * T.Ω - 1 ◁ Z ^ 2 * U := by
  have near : T.pos - P.pos ◁ Z ^ 2 := path.transfer (ha.smul close)
  have p₁ : Q.Ω - P.Ω - P.dΩ ◆ (Q.pos - P.pos) ◁ Z ^ 4 :=
    e.Ω.change_linear close
  have p₂ : T.Ω - P.Ω - P.dΩ ◆ (T.pos - P.pos) ◁ Z ^ 4 :=
    e.Ω.change_linear near
  grw [path] at p₂
  rw [act_smul, smul_eq_mul] at p₂
  have d : χ * P.dΩ ◆ (Q.pos - P.pos) ◁ Z ^ 2 * U :=
    ((target.sub base).sub (hc.mul p₁).weaken).congr (.of_eq (by ring))
  exact ((base.add (ha.mul d)).add (hc.mul p₂).weaken).congr (.of_eq (by ring))

namespace Light
variable (l : Light e)

private lemma NearStart.formula {l : Light e} (h : l.NearStart) [UIdx] (t) :
    Place.patch e.l e.a e.f (e.p t) =
      (l.step + l.gate • ((e.place h.finish).pos - (l.seat.pos + l.step))).run t := by
  rw [Place.patch, ← l.step_run, ← h.finish_place, ← sub_add_eq_sub_sub]
  rfl

private lemma Away.formula {l : Light e} (a : l.Away) (hy : e.Nbh y) :
    Ev (Place.patch e.l e.a e.f (e.p y) = l.step.run y) := by
  simp only [step_run]
  exact a.patch hy

/-- The actual displacement, as a section. -/
def patch : Sec e (V 4) where
  run := Place.patch e.l e.a e.f ∘ e.p
  good hy := by
    rcases l.dichotomy with n | a
    · exact ((l.step + l.gate • ((e.place n.finish).pos -
        (l.seat.pos + l.step))).good hy).congr
        (Eventually.of_forall fun _ => Eventually.of_forall n.formula)
    · exact (l.step.good hy).congr (e.through (fun _ => a.formula) hy)

private lemma NearStart.eq_patch {l : Light e} (h : l.NearStart) :
    l.patch - l.step = l.gate • ((e.place h.finish).pos - (l.seat.pos + l.step)) :=
  (sub_eq_iff_eq_add'.mpr (ext_run h.formula))

private lemma Away.eq_patch {l : Light e} (a : l.Away) : l.patch ≗ l.step :=
  .of_exact fun _ => a.formula

variable [ScriAPI]

lemma patch_close : l.patch - l.step ◁ Z ^ 2 := by
  rcases l.dichotomy with n | a
  · rw [n.eq_patch]
    exact l.cost_gate.smul n.compared
  · exact a.eq_patch.diff

lemma cost_patch : l.patch ◁ Z := l.patch_close.weaken.total l.cost_step

lemma patch_diff : l.patch - l.k • l.dir ◁ Z ^ 2 := l.patch_close.trans l.step_diff

def result := l.seat.shift l.cost_patch.step

lemma result_pos : l.result.pos = l.seat.pos + l.patch := rfl
lemma result_run [UIdx] (t) :
    l.result.pos.run t = Place.cone e.l e.a e.f (e.p t) := rfl

lemma area :
    l.χ * l.result.Ω - 1 ◁ Z ^ 2 * U := by
  let P := l.seat.shift l.cost_step.step
  have eq : l.result.pos - P.pos = l.patch - l.step :=
    add_sub_add_left_eq_sub _ _ _
  rcases l.dichotomy with n | a
  · refine interpolate P (e.place n.finish) _ n.compared l.cost_gate ?_
      l.scale_χ.costs l.step_area n.area.weaken
    rw [eq, n.eq_patch]
    rfl
  · refine interpolate P P _ (by rw [sub_self]; exact .zero) Costs.one ?_
      l.scale_χ.costs l.step_area l.step_area
    rw [eq, sub_self, smul_zero]
    exact a.eq_patch.sub_zero

private lemma match_ray :
    l.χ • (e.X + l.seat.θ ◆ l.patch) - l.Y ◁ Z * U := by
  have h := l.scale_χ.costs.smul (l.seat.cost_θ.act l.patch_diff)
  grw [l.incidence]
  rw [smul_add, add_sub_add_left_eq_sub]
  rw [act_sub, act_smul, smul_sub, smul_smul] at h
  grw [l.χ_k] at h
  exact h

lemma photo {h : e.Extra} (light : Light (e.up h)) :
    light.seat.Photo light.Y light.patch light.χ :=
  ⟨light.cost_patch, light.scale_χ.costs, light.match_ray, light.area⟩

end Light

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Pilot
