module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Optic.View.Reading
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.MacroStar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStableKeel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineDegreeSensor

/-!
# Prismless phase rigidity

Use prism loops to telescope the displacement on cuts, perturbing
the angles as needed. The leading accuracy comes after boosting the
reference cut difference with its own angular norm.

For velocity, moved cuts compare different phases via shifted graphs;
this allows appeal to the prism loop rigidity statement.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Optic.View

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open Set Matrix ZoomCalc Wave Wave.Lab Screen
open Echo hiding band
open Screen.Channel (Cool Color)
open Echo.Rays (Dir)
open Glass (band)

-- We work internally with the full toolbox as indicated throughout.

set_option linter.unusedSectionVars false
variable [Request] [Design] [Block] [Loom]
variable [ArcTheory] [GenericTheory] [IntegrationTheory] [KmanTheory] [KBridgeTheory]
variable [Channel.Theory] [Channel.Transfer]
variable [ElemTheory] [PhasePaletteTheory] [PaletteTheory]

variable [Box.StepTheory]
open Sensor

open scoped Extensions.Matrix

open Ray Filter
open scoped Real ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable [FlowTheory] [Ray.GaugeTheory]

open Ultra
variable [FilterTheory] [TransferTheory]

variable [SecMetric] [OptNorm]
variable [CutTheory] [LoopTheory]
open Wave.WStable

abbrev power := (s 600 : ℝ)
abbrev rate := 1.39 * power
abbrev close := 0.47 * power
abbrev cost := -0.004 * power

structure SceneFit (σ : Speed) (g : LabTen) (p : Hy Prism) : Prop where
  good : Sensor.Good σ g
  ready : Ev p.Ready
  fits (i : Fin 3) : ∃ θ, Fits rate p.image (i.val * π) (stamp σ.ν g θ)

theorem rate_pos : 0 < rate := by price []

theorem power_step [UIdx] (a : ℝ) : M ^ a = stepR (a*power) := by
  rw [stepR_eq, mul_comm, M, ← Real.rpow_mul d_pos.le]
  rfl

theorem reads_power : Reads (mon power) M :=
  (Reads.mon power).congr (.of_forall (stepR_eq power))

theorem reads_step (a : ℝ) : Reads (mon (a*power)) (M ^ a) :=
  (Reads.mon _).congr (.of_forall (power_step a).symm)

section

variable {X Y : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
variable [Reps Y X] [NormedAddCommGroup X] [NormedSpace ℝ X] [RepsCart Y X]
variable {x : Hy X} {y : Y} {a : ℝ}

theorem cost_power (h : Ev (‖x‖ ≤ M ^ a)) : ‖x‖ ≲[thin] stepR (a*power) := by
  simp only [power_step] at h
  exact .of_le (.of_forall (norm_nonneg _)) h

theorem read_cost (r : Reads y x) (h : Ev (‖x‖ ≤ M ^ a)) : Price (a*power) y :=
  r.price_norm_iff.mpr (cost_power h)

theorem read_power (h : Ev (‖x‖ ≤ M ^ a)) :
    ∃ y : Y, Reads y x ∧ Price (a*power) y := by
  obtain ⟨y,r⟩ := Moderate.exists_norm_value (A := Y) (Moderate.of_thin (cost_power h))
  exact ⟨y,r,read_cost r h⟩

end

abbrev qt : K := K.real qOpt

theorem qt_cost : ExactPrice 0 qt := .real OptNorm.pos.ne'

abbrev amp : K := mon power / (2*qt)

theorem amp_cost : ExactPrice power amp := by zprice [qt_cost]

variable {σ : Speed} {g : LabTen} {p : Hy Prism}

namespace SceneFit

variable (h : SceneFit σ g p)
include h

theorem loop : Ev p.Loop :=
  (LoopTheory.loop.and h.ready).mono fun i => i.1 _ i.2

theorem amp_eq : Reads amp (p.a ^ 2) := by
  refine (reads_power.div ((Reads.ofNat 2).mul (Reads.real qOpt))
    (by zprice [qt_cost])).congr (h.ready.mono fun i => ?_)
  rw [i.a,glow,Real.sq_sqrt (div_nonneg M_pos.le (mul_pos zero_lt_two OptNorm.pos).le)]

theorem soft : Soft p.image :=
  ⟨_,_,h.loop.mono (fun i => i.mild), reads_step _, by zprice []⟩

end SceneFit

/-! ## Telescoping -/

variable {v : ℝ} {n : Hy S2} {x y : KS2}

theorem delta_even (h : Sensor.Good σ g) (x) : deltaCut σ.ν g (-x) = deltaCut σ.ν g x := by
  obtain ⟨_,_,v⟩ := h
  simp [deltaCut,(nice v).cut_even]

theorem delta_reg (h : Sensor.Good σ g) : RegularZ fee (deltaCut σ.ν g) univ := by
  have w := (adjusted h).toClose
  have e d : RegularZ fee ((glass σ.ν g).cut d) univ := by
    rw [funext (cut w d 0)]
    exact ((w.regular d 0).right fun _ _ => ⟨finish,trivial⟩).add (.const _)
  exact (e _).sub (e _)

def Holds (σ : Speed) (g : LabTen) (v : ℝ) :=
  ∀ x, Price v (deltaCut σ.ν g x)

theorem delta_start (h : Sensor.Good σ g) : Holds σ g strength := by
  intro x
  have w := (adjusted h).toClose
  have a := (w.price .plus 0 _ x finish).sub (w.price .minus 0 _ x finish)
  rw [endpt,w.plus,w.minus,Dir.val,Dir.val] at a
  convert a using 1
  simp only [deltaCut, Pi.sub_apply]
  ring

theorem delta_change (h : Sensor.Good σ g) (j : Holds σ g v)
    (t : Price close (y.val - x.val)) :
    Price (v + close - fee) (deltaCut σ.ν g y - deltaCut σ.ν g x) := by
  have u := tightZ_toSph 2
  have a := ((delta_reg h).comp (u.regularZ fee0) (fun _ _ => trivial)
    (u.mapsTo fee0)).hol x.val (KSph.exactPrice_val x)
  have e := a.price_sub_disc (fun _ _ => j _) (t.high (by price [])) mem_kBall t
  simpa only [Function.comp_apply,KSph.toSph_val_self] using e

/-- Improved mismatch estimate. -/
abbrev boost (v : ℝ) := min (v + close - fee) (1.36 * power)

namespace SceneFit

variable (h : SceneFit σ g p) (j : Holds σ g v)
variable {s : Hy ℝ} (rs : Reads (glass σ.ν g).vertex s)

include h rs in
theorem sees (rn : Reads x n) (b : Fin 2) :
    Sees (rate-1) (p.gap (s + b.val * π) n) (deltaCut σ.ν g x) := by
  apply sees_gap rate_pos h.soft (h.fits b.castSucc) _ h.good _ rn
  · simpa only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul] using h.fits b.succ
  · simpa using rs

include h j rs in
theorem weighted (rn : Reads x n) (b : Fin 2) {m : Hy S2} {u : Hy ℝ}
    (d : Ev (dist m n ≤ M ^ (0.47:ℝ)))
    (w : Ev (|u-1| ≤ M ^ (0.47:ℝ))) :
    Sees (boost v) (u * p.gap (s + b.val * π) m) (deltaCut σ.ν g x) := by
  have rm := KSph.reads_of m
  have t := read_cost (a := 0.47) (rm.ksph_val.sub rn.ksph_val)
    (d.mono fun i => by rw [← dist_eq_norm]; exact i)
  obtain ⟨U,r,k⟩ := read_power (Y := K) (x := u-1) w
  obtain ⟨q,f,e⟩ := h.sees rs rm b
  refine ⟨_,((r.add .one).congr (.of_forall (sub_add_cancel u 1))).mul f,?_⟩
  have c := delta_change h.good j t
  rw [show _ - (U + 1)*q = (U + 1)*(deltaCut σ.ν g (KSph.of m)-q) -
    U * deltaCut σ.ν g (KSph.of m) - (deltaCut σ.ν g (KSph.of m)-deltaCut σ.ν g x) by ring]
  zprice [c,k,j (KSph.of m),e]

include h j rs in
theorem telescope (rn : Reads x n) :
    Sees (boost v) (p.a^2 * p.action s (1,n.val)) (2 * deltaCut σ.ν g x) := by
  obtain ⟨y,a⟩ := ev_exists.mp (h.loop.mono fun i => i.telescope s n)
  obtain ⟨z,a⟩ := ev_exists.mp a
  obtain ⟨u,a⟩ := ev_exists.mp a
  obtain ⟨w,a⟩ := ev_exists.mp a
  simp only [ev_and] at a
  obtain ⟨b,c,d,e,f⟩ := a
  have l := h.weighted j rs rn 0 b d
  have r := h.weighted j rs rn.ksph_neg 1 c e
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero,
    zero_mul, add_zero, Nat.cast_one, one_mul, delta_even h.good] at l r
  have w := l.add r
  rw [← two_mul] at w
  obtain ⟨q,j,k⟩ := w
  obtain ⟨t,m,s⟩ := read_power (Y := K) f
  refine ⟨_,(j.sub m).congr (.of_forall (sub_sub_cancel ..)),?_⟩
  rw [sub_sub_eq_add_sub, add_sub_right_comm]
  exact k.add (s.mono (min_le_right ..))

omit h j rs in
theorem annulus (n : S2) : rad (((1,n.val) : Point)).2 ∈ Icc 0.01 100 := by
  simp [rad,n.2]
  norm_num

include h j rs in
theorem promote (x : KS2) : Price (min (boost v) (power + cost)) (deltaCut σ.ν g x) := by
  obtain ⟨n,rn⟩ := exists_reads x
  obtain ⟨q,r,k⟩ := h.telescope j rs rn
  obtain ⟨A,a,b⟩ := read_power (Y := K) (h.loop.mono fun i => i.scalar.norm s (annulus n))
  rw [r.uniq (h.amp_eq.mul a)] at k
  convert show Price _ ((2 * deltaCut σ.ν g x - amp * A + amp * A) / 2) from ?_
  · ring
  zprice [k,b,amp_cost]

include h rs in
theorem holds : Holds σ g (0.95 * power) :=
  fun x => (h.promote (delta_start h.good) rs x).mono (by price [])

include h rs in
theorem action_shift {A : K} (r : Reads A (p.action 0 (1,n.val))) :
    Sees (0.48 * power) (p.action s (1,n.val)) A := by
  obtain ⟨B,b,_⟩ := read_power (Y := K) (h.loop.mono fun i => i.scalar.norm s (annulus n))
  refine ⟨_,b,?_⟩
  have e := (r.sub b).abs.le ((reads_step (-0.004)).mul rs.abs) (h.loop.mono fun i => by
    simpa using i.scalar.lip 0 s (annulus n) (annulus n))
  exact Price.of_abs_le (by zprice [vertex_price h.good]) (e.trans (le_abs_self _))

include h in
theorem pulse {F : K} (rn : Reads x n)
    (r : Reads F (p.action 0 (1,n.val) / (4*qOpt))) :
    Price (0.27 * power) (sensor σ.ν g x - F) := by
  have a : Reads (F * (4*qt)) (p.action 0 (1,n.val)) :=
    (r.mul ((Reads.ofNat 4).mul (Reads.real qOpt))).congr (.of_forall
      (div_mul_cancel₀ _ (mul_ne_zero (by norm_num) OptNorm.pos.ne')))
  obtain ⟨s,rs⟩ := exists_reads (glass σ.ν g).vertex
  obtain ⟨A,m,k⟩ := h.action_shift rs a
  obtain ⟨q,f,j⟩ := h.telescope (h.holds rs) rs rn
  rw [f.uniq (h.amp_eq.mul m)] at j
  have nq : qt ≠ 0 := by zprice [qt_cost]
  have nm : mon power ≠ 0 := by zprice []
  change Price _ (deltaCut σ.ν g x / mon power - F)
  rw [show _ - F = ((2 * deltaCut σ.ν g x - amp*A) - amp*(F*(4*qt)-A))/(2*mon power) by
    unfold amp
    field_simp
    ring]
  zprice [k,j,amp_cost]

/-! ## Rigidity -/

variable {q : Hy Prism} (h' : SceneFit σ g q)

include h h'

theorem moved_near {u : Hy ℝ} {v : Hy (V 3)}
    (i : Fin 3) (e : Ev (u = i.val * π)) (t : Ev (rad v ≤ M ^ (0.04:ℝ)))
    (n : Hy S2) (d : Dir) :
    Ev (|p.cut (sense d) u (S3.exp v) n - q.cut (sense d) u (S3.exp v) n| ≤ M ^ (1.35:ℝ)) := by
  obtain ⟨y,a,x,r,b⟩ := exp_offset
    ((cost_power (a := 0.04) (t.mono fun k => (norm_le_rad v).trans k)).trans
      (stepR_thin_iff.mpr (by price [])))
  have z : Reads (0:K) (u - i.val * π) :=
    Reads.zero.congr (e.mono fun k => by rw [k,sub_self])
  obtain ⟨_,hp⟩ := h.fits i
  obtain ⟨_,hq⟩ := h'.fits i
  have w := (sees_moved rate_pos h.soft hp h.good z Price.zero r b (KSph.reads_of n) d).sub
    (sees_moved rate_pos h'.soft hq h'.good z Price.zero r b (KSph.reads_of n) d)
  simp only [sub_self, sub_sub_sub_cancel_right] at w
  obtain ⟨k,m,j⟩ := w
  rw [zero_sub] at j
  by_contra g
  have l := (reads_step 1.35).le m.abs (((ev_not.mpr g).and x).mono fun i => by
    rw [i.2]
    exact le_of_not_ge i.1)
  have p : Price (rate-1) (mon (1.35*power)) :=
    Price.of_abs_le j (by rw [abs_neg,abs_of_pos (mon_pos _)]; exact l)
  zprice [p]

theorem like : Ev (p.Like q 0) := by
  simp only [Prism.Like, ev_forall, ev_imp, mem_insert_iff, mem_singleton_iff, ev_or, ev_and]
  intro u hu v t n
  obtain ⟨i,e⟩ : ∃ i : Fin 2, Ev (u = i.val * π) := by
    rcases hu with e | e
    · exact ⟨0, by simpa⟩
    · exact ⟨1, by simpa using e⟩
  exact ⟨h.moved_near h' i.castSucc e t n .plus, h.moved_near h' i.succ
    (e.mono fun j => by rw [Fin.val_succ,j,Nat.cast_add,Nat.cast_one,add_mul,one_mul]) t n .minus⟩

theorem velocity {P Q : KV 4 × KV 3} (r : Reads P (p.velocity 0 (1,n.val)))
    (s : Reads Q (q.velocity 0 (1,n.val))) :
    Price (0.22 * power) (P - Q) := by
  have t := read_cost ((h.amp_eq.smul r).sub (h'.amp_eq.smul s)) (a := 1.22) (by
    filter_upwards [LoopTheory.rigid,h.ready,h'.ready,h.like h'] with i l p q k
    exact l _ _ p q 0 k n)
  rw [← smul_sub] at t
  rw [← inv_smul_smul₀ (show amp ≠ 0 by zprice [amp_cost]) (P-Q)]
  zprice [t,amp_cost]

def bearing (a : ℝ) (n : S2) (p : Prism) :=
  (a / (4 * qOpt)) • ((p.velocity 0 (1,n.val)).2 - cross3 (imQ (p.velocity 0 (1,n.val)).1) n.val)

omit h h' in
theorem cross_diff (a b : KV 4) (c : KV 3) :
    cross3 (imQ a) c - cross3 (imQ b) c = cross3 (imQ (a-b)) c := by
  ext i
  fin_cases i <;> simp [cross3,imQ] <;> ring

omit h h' in
theorem cross_cost {a b : KV 3} (e : Price v a) (f : Price 0 b) :
    Price v (cross3 a b) := by
  intro i
  fin_cases i <;> simp [cross3] <;> zprice [e,f]

theorem wind {a : Hy ℝ} {b : K} (r : Reads b a) (k : Price (-0.05 * power) b)
    {F G : KV 3} (f : Reads F (bearing a n p)) (g : Reads G (bearing a n q)) :
    Price (0.17 * power) (F - G) := by
  obtain ⟨P,s,_⟩ := read_power (Y := KV 4 × KV 3)
    (h.loop.mono fun i => i.speed.norm 0 (annulus n))
  obtain ⟨Q,t,_⟩ := read_power (Y := KV 4 × KV 3)
    (h'.loop.mono fun i => i.speed.norm 0 (annulus n))
  have e := KSph.reads_val_of n
  have d : Reads (b / (4*qt)) (a / (4*qOpt)) :=
    r.div ((Reads.ofNat 4).mul (Reads.real _)) (by zprice [qt_cost])
  rw [f.uniq (d.smul (s.snd.sub (s.fst.imQ.cross3 e))),
    g.uniq (d.smul (t.snd.sub (t.fst.imQ.cross3 e))),
    ← smul_sub,sub_sub_sub_comm,cross_diff]
  have c := h.velocity h' s t
  have p := c.snd.sub (cross_cost c.fst.imQ (KSph.exactPrice_val (KSph.of n)).1)
  exact ((show Price (-0.05 * power) (b / (4*qt)) by zprice [k,qt_cost]).smul p).mono (by price [])

end SceneFit
/-! ## A prism at each phase -/

variable [Tidy] [LensTheory] [KeelTheory] [SleeveTheory] [StarTheory]
variable {v : Boat} {plate : Tray} {k : ℝ}

/-- Reading the frozen metric with the sleeves. -/
theorem scene (h : v.Port plate false k) (θ : Phase) :
    ∃ p : Hy Prism, SceneFit v.actual v.reg p ∧ v.fabric.View θ p := by
  obtain ⟨p,w,l⟩ := SleeveTheory.cover (KeelTheory.good h) θ
  have g := h.chord
  have a : Price (power - c 113) v.actual := by
    have m : Price power (mon power / K.pi) := by zprice []
    exact (m.smul h.speed_price).mono (by price [])
  refine ⟨p,⟨g.good,w.ready,fun i => fits_period g.good θ ?_ ?_⟩,w⟩
  · refine ⟨i.val, ⟨i.val,?_⟩,(Reads.natCast i.val).mul (Reads.real π)⟩
    simpa using Reads.natCast i.val
  · intro b y t d r z m n
    have u : Price 0 r := by
      have e := m.abs.le (Reads.real (|i.val*π|+3))
        (t.mono fun i => (abs_add_le ..).trans (add_le_add_right i _))
      exact Price.of_abs_le (Price.real _) (e.trans (le_abs_self _))
    have c : Price (power - c 113) ((θ + r • v.actual.ν) - θ) := by
      rw [add_sub_cancel_left]
      exact (u.smul a.2.2).mono (by rw [zero_add])
    have q : ktx r z ∈ kTube := by
      show ksp _ ⬝ᵥ ksp _ ≤ 1
      rw [ksp_ktx]; exact k_mem d n
    obtain ⟨M,e,r⟩ := l _ (tube_shell q)
    rw [KeelTheory.metric] at e
    refine ⟨_, r _ (m.ktx n) (d.mono fun j => ?_), ?_⟩
    · rw [defZ,sp_tx,sph.factor,sub_nonneg,le_div_iff₀,one_mul]
      · exact (add_le_add_right j 1).trans (by norm_num)
      · exact add_pos_of_pos_of_nonneg one_pos (by rw [← rad_sq]; positivity)
    rw [stamp,ktx_zero]
    exact (((radiant g).phase_diff c q).mono (by price [])).sub_trans
      (e.sub_symm.mono (by price []))

theorem sceneRead : SceneRead where
  pulse h θ x := by
    obtain ⟨p,e,w⟩ := scene h θ
    obtain ⟨n,r⟩ := exists_reads x
    exact e.pulse r (StarTheory.read h θ w.ready w.d0 w.omega w.wave
      (.of_forall (by intro; simp [rad,n.2])) r.ksph_val).1
  wind {v _ _} h θ θ' x := by
    obtain ⟨p,e,w⟩ := scene h θ
    obtain ⟨q,e',w'⟩ := scene h θ'
    obtain ⟨n,r⟩ := exists_reads x
    obtain ⟨a,b⟩ := exists_reads (v.grid.u 0)
    have i : Ev (rad n.val = 1) := .of_forall (by intro; simp [rad,n.2])
    exact e.wind e' b ((h.reg.small 0).mono (by price []))
      ((StarTheory.read h θ w.ready w.d0 w.omega w.wave i r.ksph_val).2 a b)
      ((StarTheory.read h θ' w'.ready w'.d0 w'.omega w'.wave i r.ksph_val).2 a b)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.Optic.View.sceneRead

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Optic.View
