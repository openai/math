module
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Event.Engine
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.FrameMasks
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParamInv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorJacExtra

/-!
# Clocking and requesting the aperture chart

On the pre-chart with physical time in slot 1, use the chosen clock to
reset the slot of the optical chart. The characteristic construction
gives the straightness identities exactly, by contact transport. We can
feed this chart into the through-ribbon process, obtaining geometry and
estimates both on the host and in the actual fields.

* `Loom.Wound`: pointwise (internal) facts giving a change of
  coordinates (`lift`/`reset`) and the chart `q`. The exact geometry.
* `Weave`: a loom as in Engine and estimates for clocking it, in
  particular variation slow enough to do the resetting **even on a
  rectangular domain** with the required margins (`plate`). We get low
  and high estimates on the change of coordinates, and verify the
  properties required by the office; see `request` and `honors`.
* `Stretch`: an active loom with a clock originally only designed to
  read out along a *reference* ruling in a compact regime. The loom
  gets to use the same clock: get the required slope condition by
  interpolation.
* `Brief`: short crossing; the clock is simply physical time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Event

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Dominance Est Price VDom VPrice

open scoped Accelerate EstAuto
open Ep (K shutter)
open Front Gauge Ray Set Filter Topology

/-- A coercive matrix has determinant magnitude bounded below (in the same gauge). -/
lemma det_lower {n : ℕ} {G : Gauge} {L : ℋ (Mat n)}
    (h : ∀ v : ℋ (X n), G.Dom v ‖L.mv v‖) : G.Dom (1 : ℋ ℝ) L.det := by
  have ker : Ev (∀ v, L.mv v = 0 → v = 0) :=
    Ev.forall_iff.mpr fun v => Ev.imp_iff.mpr fun e => by dominance only [h v, e]
  have ne : Ev (L.det ≠ 0) := ker.mono Mat.det_ne_of_ker
  have col (j) : G.Dom (L.inv.mv (axis _ j)) 1 := by
    apply (h _).trans
    exact ((Dom.const (axis (X n) j)).congr (ne.mono fun a => (Mat.mv_inv_mv a _).symm)).norm
  have b : G.Dom L.inv 1 := Dom.tuple fun i => Dom.tuple fun j => by
    simpa only [Mat.mv_axis_apply] using (col j).coord i
  have d : G.Dom L.det⁻¹ 1 := by simpa only [Mat.det_inv, one_pow] using b.det
  dominance only [d, ne]

/-! ## Exact geometry

This part of the construction works internally. -/

lemma separation (x y : X 4) :
    ‖x-y‖ = max |U x-U y| (max |slot x-slot y| ‖Y x-Y y‖) := by
  rw [norm_slots, map_sub, map_sub, map_sub]

lemma U_axis {i : Fin 4} (h : i ≠ 0) : U (axis _ i) = 0 :=
  (axis_apply ..).trans (ite_eq_right h.symm)

abbrev tick := axis (X 4) 1

namespace Loom

lemma U_tick : U tick = 0 := rfl
lemma slot_tick : slot tick = 1 := rfl
lemma Y_tick : Y tick = 0 := by ext i; fin_cases i <;> rfl

def edit : X 4 × ℝ →L[ℝ] X 4 :=
  let x := ContinuousLinearMap.fst ℝ (X 4) ℝ
  let t := ContinuousLinearMap.snd ℝ (X 4) ℝ
  let cons (n : ℕ) := (X.consEquiv n).toContinuousLinearEquiv.toContinuousLinearMap
  (cons 3).comp ((U.comp x).prod ((cons 2).comp (t.prod (Y.comp x))))

lemma read {x y t} (e : withTime x t = y) :
    U x = U y ∧ Y x = Y y ∧ t = slot y := by subst y; simp [withTime]

lemma line_has (x : X 4) (t : ℝ) : HasDerivAt (withTime x) tick t := by
  rw [show tick = edit (0, 1) by ext i; fin_cases i <;> rfl]
  exact edit.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const _ x).prodMk (hasDerivAt_id _))

variable (l : Loom)

/-- Our model open domain, with aperture multiplier c. -/
def plate (c : ℝ) : Set (X 4) :=
  {y | |U y| < c * l.ρ ∧ ‖Y y‖ < c * l.ρ ∧ slot y ∈ Ioo (-(c*l.ρ)) (l.span + c*l.ρ)}

lemma plate_open (c) : IsOpen (l.plate c) :=
  (isOpen_lt U.continuous.abs continuous_const).inter
    ((isOpen_lt Y.continuous.norm continuous_const).inter (isOpen_Ioo.preimage slot.continuous))

lemma plate_mono {c d} (h : 0 < l.ρ) (m : c ≤ d) : l.plate c ⊆ l.plate d := by
  rintro y ⟨a, b, C, D⟩
  have k := mul_le_mul_of_nonneg_right m h.le
  exact ⟨a.trans_le k, b.trans_le k, (neg_le_neg k).trans_lt C, D.trans_le (by gcongr)⟩

lemma convex (l : Loom) (c : ℝ) : Convex ℝ (l.plate c) := by
  have a : Convex ℝ {z : ℝ | |z| < c*l.ρ} := by simp only [abs_lt]; exact convex_Ioo ..
  have b : Convex ℝ {z : X 2 | ‖z‖ < c*l.ρ} := by
    simpa [Metric.ball] using convex_ball (0 : X 2) (c*l.ρ)
  exact (a.linear_preimage U.toLinearMap).inter ((b.linear_preimage Y.toLinearMap).inter
    ((convex_Ioo _ _).linear_preimage slot.toLinearMap))

variable [Epoch] [Cur] (R : Region)

def theta (x : X 4) := l.clock (l.pre R x) - l.lag
def lift (x : X 4) := withTime x (l.theta R x)
def slope := pd 1 (l.theta R)

/-- Reset the optical clock. -/
def reset := Function.invFunOn (l.lift R) l.runway

/-- Optical chart with the chosen clock in slot 1. -/
def q := l.pre R ∘ l.reset R

def shape : Front.Shape where
  q := l.q R
  dom := l.plate 3
  target := l.plate 1
  start := -(2*l.ρ)
  mid := 0
  mark := l.s
  lag := l.lag

lemma lift_cat {x} (h : CAt ⊤ (l.theta R) x) : CAt ⊤ (l.lift R) x :=
  edit.contDiff.contDiffAt.comp _ (contDiffAt_id.prodMk h)

lemma lift_fd {x} (h : CAt ⊤ (l.theta R) x) (v : X 4) :
    fderiv ℝ (l.lift R) x v = withTime v (fderiv ℝ (l.theta R) x v) := by
  have k := (hasFDerivAt_id x).prodMk (h.diff le_top).hasFDerivAt
  exact DFunLike.congr_fun (edit.hasFDerivAt.comp _ k).fderiv v

lemma lift_det {x} (h : CAt ⊤ (l.theta R) x) :
    (fderiv ℝ (l.lift R) x).det = l.slope R x := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := 1
  let row := fun i : Fin 4 => pd i (l.theta R) x
  have e : jac (l.lift R) x = M.updateRow 1 row := by
    ext i j
    change fderiv ℝ (l.lift R) x (StableAttractors.axis _ j) i = _
    rw [l.lift_fd R h]
    fin_cases i <;> fin_cases j <;> rfl
  have a : ∑ k, row k • M k = row := by
    ext i; simp [M, Matrix.one_apply]
  rw [fderiv_det_eq, e, ← a]
  exact (M.det_updateRow_sum 1 row).trans (by simp [M, row, slope])

/-- Pointwise clocking data furnishes resetting. -/
structure Wound : Prop where
  radius : 0 < l.ρ
  interval : l.s - l.pad ≤ l.e + l.pad
  cat (x) : x ∈ l.runway → CAt ⊤ (l.theta R) x
  slope (x) : x ∈ l.runway → 0 < l.slope R x
  left (x) : x ∈ l.band → l.theta R (withTime x (l.s-l.pad)) ≤ -(5*l.ρ)
  right (x) : x ∈ l.band → l.span + 5*l.ρ ≤ l.theta R (withTime x (l.e+l.pad))

namespace Wound

variable {l : Loom} {R : Region} (h : l.Wound R) {x y : X 4}
include h

lemma line_fd (b : x ∈ l.band) (t) (m : t ∈ l.J) :
    HasDerivAt (fun u => l.theta R (withTime x u)) (l.slope R (withTime x t)) t :=
  ((h.cat _ (on b m)).diff le_top).hasFDerivAt.comp_hasDerivAt _ (line_has x t)

lemma line_cont (b : x ∈ l.band) :
    ContinuousOn (fun u => l.theta R (withTime x u)) l.J :=
  fun t m => (h.line_fd b t m).continuousAt.continuousWithinAt

lemma line_mono (b : x ∈ l.band) :
    StrictMonoOn (fun u => l.theta R (withTime x u)) l.J := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) (h.line_cont b)
  intro t m
  rw [(h.line_fd b t (interior_subset m)).deriv]
  exact h.slope _ (on b (interior_subset m))

lemma inj : InjOn (l.lift R) l.runway := by
  intro x mx y my e
  have a := congrArg U e
  have b := congrArg Y e
  have c := congrArg slot e
  simp only [lift, withTime, U_put, Y_put, slot_put] at a b c
  refine slots_ext a ((h.line_mono mx.1).injOn mx.2 my.2 ?_) b
  show l.theta R (withTime x _) = _
  unfold withTime
  rw [put_self, a, b, put_self, c]

lemma undo (mx : x ∈ l.runway) : l.reset R (l.lift R x) = x :=
  h.inj.leftInvOn_invFunOn mx

lemma set (m : y ∈ l.plate 5) :
    l.reset R y ∈ interior l.runway ∧ l.lift R (l.reset R y) = y := by
  rcases m with ⟨a, b, c, d⟩
  have f : 5*l.ρ ≤ 10*l.ρ := by price [h.radius]
  have j : y ∈ l.band := ⟨a.le.trans f, b.le.trans f⟩
  obtain ⟨t, n, e⟩ := intermediate_value_Ioo h.interval (h.line_cont j)
    ⟨(h.left _ j).trans_lt c, d.trans_le (h.right _ j)⟩
  have k : l.lift R (withTime y t) = y := by
    change l.theta R (withTime y t) = _ at e
    rw [lift, e]
    simp [withTime]
  rw [show l.reset R y = withTime y t from k ▸ h.undo (on j (Ioo_subset_Icc_self n))]
  refine ⟨mem_interior_iff_mem_nhds.mpr ?_, k⟩
  have a' := U.continuous.abs.continuousAt (x := withTime y t)
  have b' := Y.continuous.norm.continuousAt (x := withTime y t)
  have c' := slot.continuous.continuousAt (x := withTime y t)
  have A : |U (withTime y t)| < 10*l.ρ := a.trans_le f
  have B : ‖Y (withTime y t)‖ < 10*l.ρ := by simpa [withTime] using b.trans_le f
  have C : slot (withTime y t) ∈ Ioo (l.s-l.pad) (l.e+l.pad) := n
  filter_upwards [a'.eventually (gt_mem_nhds A), b'.eventually (gt_mem_nhds B),
    c'.eventually (isOpen_Ioo.mem_nhds C)] with z x y t
  exact ⟨⟨x.le, y.le⟩, Ioo_subset_Icc_self t⟩

lemma lands (m : y ∈ l.plate 5) : l.reset R y ∈ l.runway := interior_subset (h.set m).1

lemma reset_cat (m : y ∈ l.plate 5) : CAt ⊤ (l.reset R) y := by
  have x := h.lands m
  have a := h.cat _ x
  rw [← (h.set m).2]
  have d := (l.lift_det R a).trans_ne (h.slope _ x).ne'
  have inj := ((fderiv ℝ (l.lift R) _).toLinearMap.equivOfDetNeZero d).injective
  refine ((l.lift_cat R a).inverse_facts le_top inj).2.1 _ ?_
  filter_upwards [mem_interior_iff_mem_nhds.mp (h.set m).1]
  exact fun _ => h.undo

lemma germ (m : y ∈ l.plate 5) : (l.lift R ∘ l.reset R) =ᶠ[𝓝 y] id := by
  filter_upwards [(l.plate_open _).mem_nhds m] with z mz
  exact (h.set mz).2

lemma slots (m : y ∈ l.plate 5) :
    U (l.reset R y) = U y ∧ Y (l.reset R y) = Y y ∧
    l.theta R (l.reset R y) = slot y :=
  read (h.set m).2

lemma product (m : y ∈ l.plate 5) (v : X 4) :
    fderiv ℝ (l.lift R) (l.reset R y) (fderiv ℝ (l.reset R) y v) = v := by
  have i := (l.lift_cat R (h.cat _ (h.lands m))).diff le_top
  have e := (h.germ m).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ i ((h.reset_cat m).diff le_top), fderiv_id] at e
  exact DFunLike.congr_fun e v

lemma slots_fd (m : y ∈ l.plate 5) (v : X 4) :
    U (fderiv ℝ (l.reset R) y v) = U v ∧ Y (fderiv ℝ (l.reset R) y v) = Y v ∧
    fderiv ℝ (l.theta R) (l.reset R y) (fderiv ℝ (l.reset R) y v) = slot v := by
  have e := h.product m v
  rw [l.lift_fd R (h.cat _ (h.lands m))] at e
  exact read e

lemma tick_fd (m : y ∈ l.plate 5) :
    fderiv ℝ (l.reset R) y tick = (l.slope R (l.reset R y))⁻¹ • tick := by
  let w := fderiv ℝ (l.reset R) y tick
  obtain ⟨a, b, c⟩ := h.slots_fd m tick
  have d : w = slot w • tick := by
    apply slots_ext
    · rw [map_smul, U_tick, smul_zero]; exact a.trans U_tick
    · rw [map_smul, slot_tick, smul_eq_mul, mul_one]
    · rw [map_smul, Y_tick, smul_zero]; exact b.trans Y_tick
  change fderiv ℝ _ _ w = _ at c
  rw [d, map_smul, slot_tick] at c
  exact d.trans (congrArg (· • tick) (eq_inv_of_mul_eq_one_left c))

variable (m : y ∈ l.plate 5) (p : l.Launch R (l.reset R y))
include m p

lemma q_cat : CAt ⊤ (l.q R) y :=
  p.pre_cat.chain (h.reset_cat m)

lemma q_fd (v : X 4) :
    fderiv ℝ (l.q R) y v =
      fderiv ℝ (l.pre R) (l.reset R y) (fderiv ℝ (l.reset R) y v) :=
  DFunLike.congr_fun (fderiv_comp _ (p.pre_cat.diff le_top) ((h.reset_cat m).diff le_top)) v

lemma beam :
    pd 1 (l.q R) y = (l.slope R (l.reset R y))⁻¹ • event 1 (l.velocity R (l.reset R y)) := by
  rw [pd, h.q_fd m p, h.tick_fd m, map_smul, p.pre_fd, p.motion tick U_tick Y_tick,
    slot_tick, one_smul]; rfl

lemma future :
    jac (l.q R) y 0 1 = (l.slope R (l.reset R y))⁻¹ := by
  change pd 1 (l.q R) y 0 = _
  rw [h.beam m p]
  simp [event]

/-- Spacetime form of contact transport. -/
lemma steering (v : X 4) :
    let x := l.reset R y
    let w := fderiv ℝ (l.q R) y v
    (l.ray R x).2 ⬝ᵥ (X.tail w - w 0 • (l.velocity R x).1) =
      (-l.μ + l.recoil x) * U v := by
  dsimp only
  rw [h.q_fd m p, p.pre_fd, X.tail_cons, X.cons_zero]
  exact (p.transport _).trans (by rw [(h.slots_fd m v).1])

lemma lowering :
    let x := l.reset R y
    ∃ b > (0 : ℝ), (host R (l.q R y)).mv (pd 1 (l.q R) y) =
      b • Ray.momentum (host R) 0 (slot x) (l.ray R x) := by
  intro x
  have g : Good (host R) 0 (slot x) (l.ray R x) := p.flows.good
  refine ⟨_, mul_pos (inv_pos.mpr (h.slope _ (h.lands m))) g.tick_pos, ?_⟩
  rw [h.beam m p, mul_smul]
  change (host R (event _ _)).mv (_ • event _ (rhs _ _ _ _)) = _
  rw [g.base, Mat.mv_smul, Mat.mv_smul, g.mv_velocity]

/-- Exact optical identities, by lowering the slot column and using contact transport. -/
lemma flat (small : l.recoil (l.reset R y) < l.μ) :
    let g := pullMetric (l.q R) (host R) y
    g 0 1 < 0 ∧ ∀ i : Fin 3, g 1 i.succ = 0 := by
  let x := l.reset R y
  let z := l.ray R x
  obtain ⟨b, d, e⟩ := h.lowering m p
  have g : Good (host R) 0 (slot x) z := p.flows.good
  have s : (host R (l.q R y)).Symm := g.metric.eventually_temporal.self_of_nhds.lorentz.symm
  have a : Ray.momentum (host R) 0 (slot x) z =
      X.cons (-(z.2 ⬝ᵥ (l.velocity R x).1)) z.2 :=
    congrArg (fun k => X.cons (-k) z.2) g.taut_rhs.symm
  have f (i : Fin 4) :
      (host R (l.q R y)).bil (pd i (l.q R) y) (pd 1 (l.q R) y)
        = b * ((-l.μ + l.recoil x) * U (StableAttractors.axis _ i)) := by
    rw [Mat.bil_eq_dot, e, a, dotProduct_smul, smul_eq_mul, dotProduct_comm,
      X.dot_tail, X.tail_cons, X.cons_zero, pd, ← h.steering m p]
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    unfold z x; ring
  constructor
  · rw [pullMetric_apply, f]
    change _ * (_ * 1) < 0
    apply mul_neg_of_pos_of_neg d
    unfold x; price
  · intro i
    rw [pullMetric_apply, s.bil, f, U_axis i.succ_ne_zero, mul_zero, mul_zero]

end Wound
end Loom

/-! ## Clocking with estimates -/

lemma evOn {X : Type} [Nonempty X] {S : ℋ (Set X)} {p : ℋ (X → Prop)}
    (h : ∀ x : ℋ X, Ev (x ∈ S) → Ev (p x)) :
    Ev (∀ x ∈ S, p x) :=
  Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr (h x)

lemma sample {l : ℋ Loom} {x : ℋ (X 4)} {t : ℋ ℝ}
    (mx : Ev (x ∈ l.band)) (mt : Ev (t ∈ l.J)) : Sample l (Loom.withTime x t) := by
  unfold Sample; evt [mx, mt]; exact Loom.on mx mt

/-- Mean value theorem at a chosen stride. -/
lemma stride {a b s e p : ℋ ℝ} {F F' : ℋ (ℝ → ℝ)} (ma : Ev (a ∈ Icc s e)) (mb : Ev (b ∈ Icc s e))
    (hp : Ev (0 < p)) (gap : Ev (b-a = p))
    (h : ∀ t : ℋ ℝ, Ev (t ∈ Icc s e) → Ev (HasDerivAt F (F' t) t)) :
    ∃ t : ℋ ℝ, Ev (t ∈ Icc s e) ∧ ordinary.Dom (t-a) p ∧ Ev (F' t * p = F b - F a) := by
  have q : Ev (∃ t ∈ Icc s e, |t-a| ≤ |p| ∧ F' t * p = F b - F a) := by
    have d : Ev (∀ t ∈ Icc s e, HasDerivAt F (F' t) t) := evOn h
    evt [ma, mb, hp, gap, d] with i j hp g D
    have ab := sub_pos.mp (g.trans_gt hp)
    have f t (k : t ∈ Icc a b) := D t (ordConnected_Icc.out i j k)
    obtain ⟨t, k, d⟩ := exists_hasDerivAt_eq_slope F F' ab
      (fun t k => (f t k).continuousAt.continuousWithinAt)
      (fun t k => f t (Ioo_subset_Icc_self k))
    rw [g] at d
    exact ⟨t, ordConnected_Icc.out i j (Ioo_subset_Icc_self k), by price [k.1, k.2],
      (eq_div_iff hp.ne').mp d⟩
  obtain ⟨t, m⟩ := Ev.exists_iff.mp q
  exact ⟨t, m.mono And.left, Dom.of_le (m.mono fun x => x.2.1), m.mono fun x => x.2.2⟩

variable [Epoch] {R : Region} {j : Front.Task}

/-- Conditions on the clock, in particular

* its reading advances along the pre-chart generators;
* along the sections at s and e, its readings match the desired
  clock span to order ρ (much smaller than the padding).
-/
structure Tilt (G : Gauge) (l : ℋ Loom) (o : Office R j) : Prop where
  span : K.Bd 0 l.span
  forward : Ev (0 ≤ l.span)
  left (x : ℋ (X 4)) : Ev (x ∈ l.band) → G.Dom (l.theta R (Loom.withTime x l.s)) l.ρ
  right (x : ℋ (X 4)) : Ev (x ∈ l.band) → G.Dom (l.theta R (Loom.withTime x l.e) - l.span) l.ρ
  physical : j ≠ .sweep → Ev (l.clock = fun q => q 0)
  smooth (x : ℋ (X 4)) : Sample l x → Ev (CAt ⊤ l.clock (l.pre R x))
  slope (x : ℋ (X 4)) : Sample l x →
    Ev (0 < l.slope R x) ∧ G.Dom (1 : ℋ ℝ) (l.slope R x)
  low_clock (x : ℋ (X 4)) : Sample l x →
    G.Drift 32 l.clock (l.pre R x) (fun _ => 1) 1
  high_clock (x : ℋ (X 4)) : Sample l x → ∀ τ,
    K.g.Drift (rank o τ) l.clock (l.pre R x) (fun _ => fee o τ) (fee o τ)⁻¹

/-- All we need to enter the office: a screen-immersed pre-chart
(`Clear`), landing in a venue (`Pass`), with clock (`Tilt`),
honoring a ribbon axis when active. -/
structure Weave (G : Gauge) (l : ℋ Loom) (o : Office R j)
    (v : ℋ Site) (V : ℋ (Set (X 4))) : Prop
    extends Clear G R l, Pass G l o v V, Tilt G l o where
  desired : Gives G j.gauge
  aligns : Ev (v.active = true) → Matched l R v

variable [Ladder] [Engine] {G : Gauge} {l : ℋ Loom} {o : Office R j}
  {v : ℋ Site} {V : ℋ (Set (X 4))}

omit [Epoch] [Ladder] [Engine] in
lemma bd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℋ (X 4 → F)}
    {x : ℋ (X 4)} (h : G.Drift 1 f x (fun _ => 1) 1) (i : Fin 4) : G.Dom (pd i f x) 1 := by
  simpa only [mul_one] using h.p1 le_rfl i

namespace Weave

variable (h : Weave G l o v V) {x y : ℋ (X 4)}
include h

lemma theta_cat (m : Sample l x) : Ev (CAt ⊤ (l.theta R) x) := by
  evt [h.smooth x m, h.launch m] with a b
  exact (a.chain b.pre_cat).sub (CAt.const _)

lemma theta_low (m : Sample l x) :
    G.Drift 32 (l.theta R) x (fun _ => 1) 1 Frame.oneU :=
  ((h.low_clock x m).comp ((h.pre_low m).lower (by decide)).fits_one).sub (.const _)

lemma theta_high (m : Sample l x) (τ : Tier) :
    K.g.Drift (rank o τ) (l.theta R) x (fun _ => fee o τ) (fee o τ)⁻¹ :=
  ((h.high_clock x m τ).comp ((h.pre_high m τ).fits fun _ => by dominance)).sub (.const _)

lemma crease {a b : ℋ ℝ} (mx : Ev (x ∈ l.band)) (ma : Ev (a ∈ l.J)) (mb : Ev (b ∈ l.J))
    (gap : Ev (b-a = l.pad)) :
    let rise : ℋ ℝ := l.theta R (Loom.withTime x b) - l.theta R (Loom.withTime x a)
    Ev (0 < rise) ∧ ¬ G.Dom rise l.ρ := by
  obtain ⟨t, m, -, d⟩ := stride (F := fun t => l.theta R (Loom.withTime x t))
    (F' := fun t => l.slope R (Loom.withTime x t)) ma mb h.pad_pos gap (fun t mt => by
      evt [h.theta_cat (sample mx mt)] with k
      exact (k.diff le_top).hasFDerivAt.comp_hasDerivAt _ (Loom.line_has x t))
  obtain ⟨p, q⟩ := h.slope _ (sample mx m)
  dsimp only
  constructor
  · dominance only [d, p, h.pad_pos]
  · dominance only [d, q, h.thin_radius]

/-- We do get clock margins at the ends of the padded interval, since
the padding makes for a clock increment much larger than ρ. -/
lemma wound : Ev (l.Wound R) := by
  have d : Ev (l.s - l.pad ≤ l.e + l.pad) := by vdom [h.order, h.pad_pos]
  have c : Ev (∀ x ∈ l.runway, CAt ⊤ (l.theta R) x) := evOn fun _ => h.theta_cat
  have p : Ev (∀ x ∈ l.runway, 0 < l.slope R x) :=
    evOn fun x m => (h.slope x m).1
  have a : Ev (∀ x ∈ l.band, l.theta R (Loom.withTime x (l.s-l.pad)) ≤ -(5*l.ρ)) := by
    refine evOn fun x m => ?_
    vdom [h.crease m (d.mono left_mem_Icc.mpr) h.first_time (.all (by intro; abel)), h.left x m]
  have b : Ev (∀ x ∈ l.band,
      l.span + 5*l.ρ ≤ l.theta R (Loom.withTime x (l.e+l.pad))) := by
    refine evOn fun x m => ?_
    vdom [h.crease m (h.endpoints.mono And.right) (d.mono right_mem_Icc.mpr)
      (.all (by intro; abel)), h.right x m]
  evt [h.room.2, d, c, p, a, b] with r d c p a b
  exact ⟨r, d, c, p, a, b⟩

/-! ### Estimates through the clock change

The U-component is preserved, so we have mask compatibility (`Tied`)
for composition and inversion in the low regime.
-/

omit [Ladder] [Engine] h in
lemma lift_drift {k : ℕ∞} {c s : ℋ ℝ} {m}
    (u : G.Dom (1 : ℋ ℝ) (s*c))
    (a : G.Drift k (l.theta R) x (fun _ => c) s m) :
    G.Drift k (l.lift R) x (fun _ => c) s m := by
  have b : G.Drift k (fun y => y) x (fun _ => c) s m :=
    .of_linear (.id ..) (fun i => (Dom.const _).trans u)
  exact (b.prodMk a).clm Loom.edit

lemma lift_low (m : Sample l x) :
    G.Drift 32 (l.lift R) x (fun _ => 1) 1 Frame.oneU :=
  lift_drift (by dominance) (h.theta_low m)

lemma lift_det (m : Sample l x) :
    G.Dom (1 : ℋ ℝ) (fderiv ℝ (l.lift R) x).det :=
  (h.slope _ m).2.congr_right ((h.theta_cat m).mono fun a => (l.lift_det R a).symm)

section
variable (m : Ev (y ∈ l.plate 5))
include m

lemma land : Sample l (l.reset R y) := by
  unfold Sample; evt [m, h.wound] with m a; exact a.lands m

lemma reset_cat : Ev (CAt ⊤ (l.reset R) y) := by
  evt [m, h.wound] with m a; exact a.reset_cat m

lemma germ : Ev ((l.lift R ∘ l.reset R) =ᶠ[𝓝 y] id) := by
  evt [m, h.wound] with m a; exact a.germ m

lemma tied : Tied tags tags (l.reset R) y := by
  intro i k a b
  have q : k = 0 := by simpa [tags] using a
  subst k
  have ui := U_axis (fun e => b (congrArg tags e))
  evt [m, h.wound] with m w
  filter_upwards [(l.plate_open _).mem_nhds m] with z p
  exact (w.slots_fd p _).1.trans ui

lemma reset_low : G.Fits 32 (l.reset R) y (fun _ => 1) (fun _ => 1) Frame.oneU := by
  have a := (h.lift_low (h.land m)).fits_one
  refine a.undo_mask (p := Mask.limit 1)
    ((UCAt.of_ev (h.reset_cat m)).lower le_top)
    (h.tied m) (Gauge.Fits.id.congr (h.germ m)) ?_
  intro k v s b
  exact Gauge.Box.of_det (.all (fun _ => one_ne_zero))
    (fun i => a.fderiv_axis k i (oneU_short le_rfl))
    (by simpa using h.lift_det (h.land m)) b

lemma q_low : G.Drift 32 (l.q R) y (fun _ => 1) 1 Frame.oneU :=
  ((h.pre_low (h.land m)).lower (by decide)).comp_mask (p := Mask.limit 1)
    (h.reset_low m) (h.tied m)

lemma q_high (τ : Tier) : K.g.Drift (rank o τ) (l.q R) y
    (fun _ => fee o τ) (fee o τ)⁻¹ := by
  apply (h.pre_high (h.land m) τ).comp
  have p := paid o τ
  have d := (lift_drift (by dominance) (h.theta_high (h.land m) τ))
  exact (d.fits fun _ => by dominance).inverse_det
    (Ev.forall_iff.mpr fun _ => by dominance)
    ((UCAt.of_ev (h.reset_cat m)).lower le_top)
    (h.germ m) (h.weaken (h.lift_det (h.land m)))

lemma q_cat : Ev (CAt ⊤ (l.q R) y) := by
  evt [m, h.wound, h.launch (h.land m)] with m w p
  exact w.q_cat m p

/-- Jacobian lower bound, transferring the differential lower bound
from the pre-chart by the low upper bound on the lifting differential. -/
lemma q_det : G.Dom (1 : ℋ ℝ) (jac (l.q R) y).det := by
  apply det_lower
  intro v
  simp only [jac_mv]
  let z : ℋ (X 4) := fderiv ℝ (l.reset R) y v
  have d := (first (h.lift_low (h.land m))).d1_one le_rfl
  have a : G.Dom (fderiv ℝ (l.lift R) (l.reset R y) z) ‖z‖ := by
    est [Dom.self_norm (x := z) (G := G)]
  have b := a.trans (h.fd_lo (h.land m) z).norm
  refine (b.congr ?_).congr_right ?_
  · evt [m, h.wound] with m w; exact w.product m v
  · evt [m, h.wound, h.launch (h.land m)] with m w p
    exact congrArg norm (w.q_fd m p v).symm

lemma lower_q (nx : Ev (x ∈ l.plate 5)) :
    G.Dom (y-x) ‖l.q R y - l.q R x‖ := by
  have a := chord (y := l.reset R y) (x := l.reset R x)
    (fun _ p => first (h.lift_low ((h.land nx).seg (h.land m) p)))
  refine (a.trans (h.lower (h.land m) (h.land nx)).norm).congr ?_
  evt [h.wound, m, nx] with w m n
  rw [(w.set m).2, (w.set n).2]

lemma future :
    Ev (0 < jac (l.q R) y 0 1) ∧ G.Dom (1 : ℋ ℝ) (jac (l.q R) y 0 1) := by
  have a : Ev (jac (l.q R) y 0 1 = (l.slope R (l.reset R y))⁻¹) := by
    evt [m, h.wound, h.launch (h.land m)] with m w p; exact w.future m p
  have b : G.Dom (l.slope R (l.reset R y)) 1 := bd (first (h.theta_low (h.land m))) 1
  have c := (h.slope _ (h.land m)).1
  exact ⟨by dominance, by dominance⟩

lemma flat :
    let g : ℋ (Mat 4) := pullMetric (l.q R) (j.metric v.a R) y
    Ev (g 0 1 < 0 ∧ ∀ i : Fin 3, g 1 i.succ = 0) := by
  have n := h.land m
  have s : Ev (l.recoil (l.reset R y) < l.μ) := by
    vdom [h.recoil n.band, h.charge, h.positive, h.tiny_radius]
  dsimp
  evt [m, h.wound, h.launch n, s] with m w p s
  rw [h.plain.metric]; exact w.flat m p s

lemma clock : Ev (l.clock (l.q R y) = slot y + l.lag) := by
  evt [m, h.wound] with m w
  exact sub_eq_iff_eq_add.mp (w.slots m).2.2

lemma clock_actual (ne : j ≠ .sweep) : Ev (l.q R y 0 = l.lag + slot y) := by
  evt [h.clock m, h.physical ne] with c e
  rw [e] at c
  exact c.trans (add_comm ..)

lemma q_visit : Ev (l.q R y ∈ V) := h.visits _ (h.land m)

end

lemma diff_q (mx : Ev (x ∈ l.plate 5)) (my : Ev (y ∈ l.plate 5)) :
    G.Dom (l.q R x - l.q R y) ‖x-y‖ := by
  refine chord fun z m => first (h.q_low ?_)
  evt [mx, my, m]
  exact (l.convex 5).segment_subset my mx m

/-! ### Entering the office -/

omit [Ladder] [Engine] in
lemma inDom (m : Ev (x ∈ (l.shape R).dom)) : Ev (x ∈ l.plate 5) := by
  evt [h.room.2, m] with p m
  exact l.plate_mono p (by norm_num : (3 : ℝ) ≤ 5) m

lemma straight : Ev (Straight R j v.a (l.shape R)) := by
  have inj : Ev (InjOn (l.q R) (l.shape R).dom) := by
    unfold InjOn
    refine evOn (fun x m => evOn (fun y n => Ev.imp_iff.mpr fun e => ?_))
    vdom [e, h.lower_q (h.inDom m) (h.inDom n)]
  have p : Ev (∀ x ∈ (l.shape R).dom,
      CAt ⊤ (l.q R) x ∧ (j ≠ .sweep → l.q R x 0 = l.lag + slot x) ∧
      0 < jac (l.q R) x 0 1 ∧
      let g := pullMetric (l.q R) (j.metric v.a R) x
      g 0 1 < 0 ∧ ∀ i : Fin 3, g 1 i.succ = 0) := by
    refine evOn fun x m => ?_
    have n := h.inDom m
    exact (h.q_cat n).and ((Ev.imp_iff.mpr fun k => h.clock_actual n (Ev.const_iff.mp k)).and
      ((h.future n).1.and (h.flat n)))
  evt [inj, p]
  exact ⟨l.plate_open _, fun x m => (p x m).1, inj, fun x m => (p x m).2.1,
    fun x m => (p x m).2.2.1, fun x m => (p x m).2.2.2⟩

end Weave

omit [Ladder] [Engine] in
lemma write_stroke {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : ℋ (X 4)} {f : ℋ (X 4 → F)}
    (h : ∀ τ, K.g.Drift (rank o τ) f x (fun _ => fee o τ) (fee o τ)⁻¹) :
    o.B.Stroke 37 500 f x 1 1 := by
  intro τ
  simp only [mul_one, Pi.one_apply]
  have g : K.g.Dom (fee o τ) (o.B.loss τ 500) := o.B.growth τ (by decide)
  refine (((h τ).lower (o.B.order_mono _ (by decide))).cost (fun _ => g)).mono ?_
  dominance! only [paid o τ, g]

omit [Ladder] [Engine] in
lemma Plain.side [Cur] (h : Plain j) (v : Site) (l : Loom) :
    side j v (l.shape R) = fun x => Y x := by
  funext x
  rw [Front.side, h.χ, one_mul]
  exact sub_zero _

namespace Weave
variable (h : Weave G l o v V) {x : ℋ (X 4)} (m : Ev (x ∈ l.plate 5))
include h m

lemma jac_low : G.Sym 26 (jac (l.q R)) x (fun _ => 1) 1 tang := by
  apply Sym.pi; intro i; apply Sym.pi; intro j
  simpa only [mul_one] using!
    ((h.q_low m).pd_mask j (l := 26) (by decide) (Frame.oneU.afterTang j)).apply i

lemma jac_high : o.B.Ink 35 500 (jac (l.q R)) x 1 1 := by
  intro τ
  simp only [mul_one, Pi.one_apply]
  apply Sym.pi; intro i; apply Sym.pi; intro j
  have q : o.B.order τ 35 + 1 ≤ rank o τ :=
    (o.B.order_succ τ 35).ge.trans (o.B.order_mono τ (by decide))
  have g : K.g.Dom (fee o τ) (o.B.loss τ 500) := o.B.growth τ (by decide)
  refine ((((h.q_high m τ).pd j q).apply i).cost fun _ => g).mono ?_
  dominance! only [paid o τ, g]

lemma build : Builds j v.a (l.shape R) o.B x where
  low := by
    simp only [Plain.basis, Plain.uc, h.plain]
    exact Gives.sym h.desired (h.jac_low m)
  more i k := by
    simp only [Plain.basis, Plain.uc, h.plain]
    exact Gives.sym h.desired ((col (h.q_low m) k.succ_ne_zero (by decide)).apply i)
  tight := by
    simp only [Plain.basis, h.plain]
    exact h.desired (h.q_det m)
  future := h.desired (h.future m).2
  basis := by
    simp only [Plain.basis, h.plain]
    exact h.jac_high m
  path i := by
    simp only [Plain.cap, h.plain, Pi.one_apply, inv_one]
    exact (write_stroke (fun τ => (h.q_high m τ).apply i)).lower (by decide)
  growth := by
    obtain ⟨_, c⟩ := (h.time (h.land m).time).exists_cv
    have b : K.g.Dom (1 : ℋ ℝ) j.heavy := (o.B.paid _ _).congr_right h.valid.coarse
    exact (Gives.std (Cv.dom c.abs.rexp)).trans b
  quick e := by rcases h.plain with a | a <;> simp [e] at a

lemma sewn : Sewn j v (l.shape R) o.B x := by
  have p := first (h.q_low m)
  have e [Cur] : error j v (l.shape R) = fun y => Y (l.q R y) - Y y := by
    funext y
    rw [error, h.plain.side]; rfl
  have g : K.g.Dom (1 : ℋ ℝ) (o.B.loss .sharp 500) := o.B.paid _ _
  refine ⟨h.weaken (h.jac_low m).val, fun i => ?_, fun i k => ?_,
    write_stroke (h.q_high m), ?_, fun i => ?_⟩
  · simp only [Plain.χ, h.plain, Pi.one_apply]
    exact h.weaken (bd p (screen i))
  · simp only [Plain.χ, h.plain, Pi.one_apply, mul_one]
    have a := first (col (p := 1) (h.q_low m) (screen.ne_zero k) (by decide)).drift
    exact (h.weaken (bd a (screen i))).trans g
  · simp only [e, Plain.d_at, h.plain, Real.one_rpow]
    apply write_stroke; intro τ
    exact ((h.q_high m τ).clm Y).sub (.of_linear Y fun i =>
      (Dom.const _).trans (by dominance only [paid o τ]))
  · simp only [e, Plain.d_at, Plain.χ, h.plain, Real.one_rpow, Pi.one_apply, mul_one]
    have b := (p.clm Y).sub (Drift.id.clm Y)
    exact (h.weaken (bd b (screen i))).trans g

end Weave

/-! ### Active alignment

For the venue's axis, read back contact alignment (through variation)
and a spacing bound. Compare with runs in the pre-chart at equal
physical time, using its matching and lower secant estimates.
-/

omit [Epoch] [Ladder] [Engine] in
lemma contact_close (v : ℋ Site) (u t μ : ℋ ℝ) (w : ℋ (X 4)) (p b : ℋ (X 3))
    (charge : K.g.Dom (1 : ℋ ℝ) μ)
    (hw : K.g.Dom w 1) (hp : K.g.Dom p 1) (hb : K.g.Dom b 1)
    (orthog : Ev (p ⬝ᵥ (X.tail w - w 0 • b) = 0))
    (ep : K.Negl (p - μ • (v.ray u t).2))
    (eb : K.Negl (b - (deriv (v.ray u) t).1)) :
    K.Negl (contact v u t w) := by
  let P : ℋ (X 3) := μ • (v.ray u t).2
  let B : ℋ (X 3) := (deriv (v.ray u) t).1
  change K.Negl (p-P) at ep
  change K.Negl (b-B) at eb
  have a : K.g.Dom P 1 := by dominance only [ep, hp]
  have e : Ev (μ * contact v u t w =
      w 0 * (P ⬝ᵥ (b-B)) - (p-P) ⬝ᵥ (X.tail w - w 0 • b)) := by
    evt [orthog]
    rw [sub_dotProduct, orthog]
    simp only [P, B, smul_dotProduct, contact, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    ring
  have r : K.g.Dom (μ * contact v u t w) (‖b-B‖ + ‖p-P‖) := by
    refine Dom.congr ?_ (e.mono fun m => m.symm)
    est [Dom.self_norm (G := K.g) (x := b-B), Dom.self_norm (G := K.g) (x := p-P)]
  dominance only [ep, eb, r, charge]

namespace Weave
variable (h : Weave G l o v V)
include h

lemma middle (align : Matched l R v) (y : ℋ (X 4)) (m : Ev (y ∈ l.plate 5))
    (e : Ev (Y y = 0 ∧ innerRange (v.ν * U y))) :
    K.Negl (X.tail (l.q R y) - (v.ray (v.ν * U y) (l.q R y 0)).1) ∧
    ∀ i, K.Negl (contact v (v.ν * U y) (l.q R y 0) (pd (screen i) (l.q R) y)) := by
  let x : ℋ (X 4) := l.reset R y
  have a : Ev (v.ν * U y = U x) := by
    evt [h.wound, m, align.unit] with w k p
    rw [p, one_mul]; exact (w.slots k).1.symm
  have n := h.land m
  obtain ⟨r, s⟩ := align.motion x n
    (by evt [a, e]; exact a ▸ e.2)
    (by evt [h.wound, m, e] with w k d; exact (w.slots k).2.1.trans d.1)
  have t : K.Negl ((l.ray R x).1 - (v.ray (U x) (slot x)).1) := fun b => (r b).fst
  refine ⟨t.congr ?_, fun i => ?_⟩
  · evt [a]
    rw [a, Loom.q, Function.comp_apply, Loom.pre, event, X.cons_zero, X.tail_cons]
  · refine (contact_close v (U x) (slot x) l.μ (pd (screen i) (l.q R) y)
      (l.ray R x).2 (l.velocity R x).1 (h.weaken h.charge) ?_
      (h.ray_tune n).snd.of_ordinary (h.motion_bd n).fst.of_ordinary ?_
      (fun b => (r b).snd) (fun b => (s b).fst)).congr ?_
    · exact h.weaken (bd (first (h.q_low m)) (screen i))
    · evt [m, h.wound, h.launch n] with k w p
      exact (w.steering k p _).trans (by rw [U_axis (screen.ne_zero i), mul_zero])
    · evt [a]; rw [a]; rfl

lemma compare (align : Matched l R v) (y : ℋ (X 4)) (u : ℋ ℝ) (m : Ev (y ∈ l.plate 5))
    (un : Ev (innerRange u)) :
    K.g.Dom (X.cons (v.ν * U y - u) (Y y))
        (dist (X.tail (l.q R y)) (v.ray u (l.q R y 0)).1 + v.ℓ ^ 3) := by
  let x : ℋ (X 4) := l.reset R y
  let t : ℋ ℝ := slot x
  have n : Sample l x := h.land m
  let z : ℋ (X 4) := put u t 0
  have b : Sample l z := by
    unfold innerRange at un
    have a : Ev (|u| ≤ 10*l.ρ) := by vdom [un, h.room.1, h.room.2, shutter_tiny]
    unfold Sample z
    evt [a, n.time, h.room.2] with a c p
    exact ⟨⟨a, by rw [Y_put, norm_zero]; positivity⟩, c⟩
  have near : K.Negl ((l.ray R z).1 - (v.ray u t).1) :=
    fun p => ((align.motion z b un (.all (Y_put ..))).1 p).fst
  have lo : K.g.Dom (x-z) ‖(l.ray R x).1 - (l.ray R z).1‖ := by
    simpa only [z, t, Loom.pre, event, slot_put, ← X.cons_sub, X.norm_cons,
      sub_self, norm_zero, max_eq_right (norm_nonneg _)] using! h.weaken (h.lower n b)
  have hi : K.g.Dom (X.cons (v.ν * U y - u) (Y y)) ‖x-z‖ := by
    refine .of_le ?_
    unfold x z
    evt [h.wound, m, align.unit] with w k p
    rw [p, one_mul, separation, X.norm_cons, (w.slots k).1,
      (w.slots k).2.1, U_put, Y_put, sub_zero, Real.norm_eq_abs]
    price
  simp only [Loom.q, Function.comp_apply, Loom.pre, event, X.tail_cons, X.cons_zero]
  change K.g.Dom _ (dist (l.ray R x).1 (v.ray u t).1 + v.ℓ ^ 3)
  have el : K.g.Dom ((l.ray R z).1 - (v.ray u t).1) (v.ℓ ^ 3) := by
    rcases Ev.or_iff.mp h.venue.scale with p | p <;> dominance only [p, near]
  have pos : Ev (0 ≤ v.ℓ ^ 3) := by
    evt [h.venue.scale] with c
    rcases c with c | c <;> rw [c] <;> exact pow_nonneg (Real.rpow_nonneg Ep.H.pos.le _) _
  exact hi.trans (lo.norm.trans (by vdom [el, pos]))

-- Price preprocessing expects Ladder here.

set_option linter.unusedSectionVars false in
omit [Engine] in
lemma inHem {y : ℋ (X 4)} (m : Ev (y ∈ hem R j v (l.shape R))) :
    Ev (y ∈ l.plate 5) := by
  have b : Ev ((Real.sqrt (light R))⁻¹ ≤ l.ρ) := by
    unfold light; split <;> dominance only [h.room.1, h.room.2]
  evt [m, b, h.room.2] with m b p
  obtain ⟨z, c, u, t, y⟩ := m
  obtain ⟨a, f, g, k⟩ := c
  rw [h.plain.side] at y
  change dist (U _) (U _) ≤ _ at u
  change dist (slot _) (slot _) ≤ _ at t
  exact ⟨by vprice, by vprice, by vprice, by vprice⟩

lemma hemmed (a : Ev (v.active = true)) : Hemmed o v V (l.shape R) where
  venue := evOn fun _ m => h.q_visit (h.inHem m)
  clock ne := evOn fun _ m => h.clock_actual (h.inHem m) ne
  sewn _ m := h.sewn (h.inHem m)
  middle _ m := h.middle (h.aligns a) _ (h.inHem m)
  compare x u m := by
    simp only [Plain.side, h.plain]
    exact h.compare (h.aligns a) x u (h.inDom m)

/-! ### The request -/

section
omit [Ladder] [Engine]

lemma target {x : ℋ (X 4)} (m : Ev (x ∈ (l.shape R).target)) : Ev (x ∈ l.plate 5) := by
  evt [h.room.2, m] with p m; exact l.plate_mono p (by norm_num : (1 : ℝ) ≤ 5) m

lemma zero : Ev (0 ∈ (l.shape R).target) := by
  evt [h.room.2, h.forward] with p d
  change |(0 : ℝ)| < 1*_ ∧ ‖(0 : X 2)‖ < 1*_ ∧ 0 ∈ Ioo _ _
  rw [abs_zero, norm_zero]
  exact ⟨by price, by price, by price, by price⟩

lemma extended : Extended (o.panel v (l.shape R)) where
  nonempty := by
    evt [h.zero, h.room.2] with z p
    exact ⟨_, l.plate_mono p (by norm_num : (1 : ℝ) ≤ 3) z⟩
  open_target := .all (l.plate_open 1)
  convex := .all (by intro _; exact l.convex 1)
  start := by
    evt [h.room.2] with p
    rintro x ⟨-, -, m, -⟩
    change -(2*l.ρ) < slot x
    price
  fits := by
    have b : Ev ((o.B.loss .sharp 980)⁻¹ ≤ l.ρ) := by
      dominance only [h.room.1, h.room.2, h.valid.large .sharp 980]
    evt [b, h.room.2] with b p
    rintro x ⟨m, n, f, g⟩ y ⟨⟨i, k⟩, s, t⟩
    change -(2*l.ρ) ≤ slot y at i
    change slot y ≤ slot x at k
    change dist (U y) (U x) ≤ (o.B.loss .sharp 980)⁻¹ at s
    change dist (Y y) (Y x) ≤ (o.B.loss .sharp 980)⁻¹ at t
    exact ⟨by vprice, by vprice, by price, by price⟩
  duration x q := by
    change K.Bd 0 (slot x - -(2*l.ρ))
    vdom [q.mono fun m => And.intro m.2.2.1 m.2.2.2, h.room.1, h.span]

end

/-- The loom works: we can now call the office and get the required
optical front. -/
lemma request : Request o v V (l.shape R) where
  toExtended := h.extended
  shape := h.straight
  venue := evOn fun _ m => h.q_visit (h.inDom m)
  builds _ m := h.build (h.inDom m)
  active := h.hemmed

lemma honors : Honors o v (l.shape R) :=
  h.venue.honors _ h.request

end Weave

/-! ## Through a compact sweep

Assume ordinary control of the reference ruling through two derivatives,
through the padded time interval, besides the tilting conditions on the
desired segment. The chart generators are uniformly close to the ruling
throughout. Thus the clock readout along the generators is close **through
one time derivative**, by interpolation along short intervals of padding
length. In particular its speed remains positive with a lower bound:
no assumption of exact nullness in the host is needed on the reference
ruling.

This gets us from `Lit`, plus immersion and reference estimates, all the
way to a loft.
-/

structure Stretch (l : ℋ Loom) (o : Office R .sweep)
    (i : ℋ Kit.Lens) (w : ℋ Ruling) (δ r : ℋ ℝ) (v : ℋ Site) : Prop
    extends Lit ordinary l o i w δ r v where
  dial : Bad.Dial R w l.s l.e δ l.clock
  room_δ : Ev (0 < δ)
  thin_δ : ¬ ordinary.Dom δ l.pad
  ruling (t : ℋ ℝ) : Ev (t ∈ l.J) →
    ordinary.Drift 2 w.pt t (fun _ => 1) 1
  heights : Ev (l.lag = l.clock (w.pt l.s) ∧ l.span = l.clock (w.pt l.e) - l.lag)

omit [Epoch] [Ladder] [Engine] in
lemma Loom.clip {l : Loom} (h : l.s ≤ l.e) {t} (m : t ∈ l.J) :
    ∃ k ∈ Icc l.s l.e, |t-k| ≤ l.pad := by
  rcases m with ⟨a, b⟩
  have p : 0 ≤ l.pad := Real.sqrt_nonneg _
  exact ⟨max l.s (min t l.e), ⟨by price, by price⟩, by price⟩

omit [Epoch] [Ladder] [Engine] in
lemma Loom.in_J (l : Loom) : Icc l.s l.e ⊆ l.J := by
  have p : 0 ≤ l.pad := Real.sqrt_nonneg _
  exact Icc_subset_Icc (by price) (by price)

abbrev Loom.reading (l : Loom) (w : Ruling) := l.clock ∘ w.pt

def Loom.segment (l : Loom) (w : Ruling) : Front.Segment :=
  ⟨w, l.clock, l.s, l.e, put 0 l.lag 0⟩

omit [Epoch] [Ladder] [Engine] in
lemma Loom.center (l : Loom) (w : Ruling) (t : ℝ) :
    (l.segment w).center t = put 0 (l.reading w t-l.lag) 0 := by
  unfold Front.Segment.center segment
  ext i; fin_cases i <;> rfl

omit [Epoch] [Ladder] [Engine] in
lemma between {s t u : ℋ ℝ} (hs : Ev (s ∈ l.J)) (ht : Ev (t ∈ l.J))
    (m : Ev (u ∈ segment ℝ s t)) : Ev (u ∈ l.J) := by
  evt [hs, ht, m]; exact (convex_Icc ..).segment_subset hs ht m

namespace Stretch
variable {o : Office R .sweep} {i : ℋ Kit.Lens} {w : ℋ Ruling} {δ r : ℋ ℝ}
  (h : Stretch l o i w δ r v) {t : ℋ ℝ}
include h

section
omit [Ladder] [Engine]

lemma tilt : Bad.Tilt w l.s l.e δ l.clock := by
  rcases h.dial with e | ⟨-, b⟩
  · change Ev (l.clock = fun x => U x) at e
    have d (x : ℋ (X 4)) : ordinary.Drift ⊤ l.clock x (fun _ => 1) 1 :=
      (Drift.id.clm U).congr (e.mono fun k => k.eventuallyEq)
    refine ⟨?_, fun x _ => (d x).lower le_top, fun x _ =>
      (d x).cost fun _ => ?_, 1, by norm_num, evOn fun t m => ?_⟩
    · evt [e]
      rw [e]; exact fun _ _ => U.contDiff.contDiffAt
    · dominance
    · evt [e, (h.ruling t (m.mono fun n => l.in_J n)).uc.diff (by decide)] with e b
      have f := (U.hasFDerivAt.comp_hasDerivAt _ b.hasDerivAt).deriv
      change deriv (fun t => t) t = U (deriv w.pt t) at f
      rw [e, U.fderiv, ← f, deriv_id'']
  · exact b

lemma clip (mt : Ev (t ∈ l.J)) :
    ∃ k : ℋ ℝ, Ev (k ∈ Icc l.s l.e) ∧ ordinary.Dom (t-k) l.pad := by
  obtain ⟨k, n⟩ := Ev.exists_iff.mp ((h.order.and mt).mono fun m => Loom.clip m.1 m.2)
  exact ⟨k, n.mono (fun p => p.1), by vdom [n.mono fun p => p.2]⟩

lemma tube (mt : Ev (t ∈ l.J)) (z : ℋ (X 4))
    (p : ordinary.Dom (z - w.pt t) l.pad) :
    Ev (z ∈ Bad.tube w l.s l.e δ) := by
  obtain ⟨k, j, b⟩ := h.clip mt
  have n := j.mono fun i => l.in_J i
  have a := chord fun u m => (h.ruling u (between n mt m)).lower (by decide)
  have d : Ev (dist z (w.pt k) ≤ δ) := by vdom [a, b, p, h.thin_δ, h.room_δ]
  evt [d, j]; exact ⟨_, j, d⟩

lemma clock_diff (mt : Ev (t ∈ l.J)) {z : ℋ (X 4)}
    (p : ordinary.Dom (z - w.pt t) l.pad) :
    ordinary.Dom (l.clock z - l.clock (w.pt t)) ‖z - w.pt t‖ := by
  refine chord fun x m => (h.tilt.low _ (h.tube mt _ ?_)).lower (by decide)
  refine Dom.trans ?_ p.norm
  apply Dom.of_le
  evt [m]
  vprice [Metric.mem_closedBall.mp (segment_subset_closedBall_left _ _ m)]

lemma dial_low (mt : Ev (t ∈ l.J)) :
    ordinary.Drift 50 l.clock (w.pt t) (fun _ => 1) 1 :=
  h.tilt.low _ (h.tube mt _ (by simp only [sub_self]; exact .zero))

lemma reading_low (mt : Ev (t ∈ l.J)) :
    ordinary.Drift 2 (l.reading w) t (fun _ => 1) 1 :=
  ((h.dial_low mt).lower (by decide)).comp (h.ruling _ mt).fits_one

lemma span : ordinary.Dom l.span 1 := by
  have a := chord fun t m => (h.reading_low
    (between h.first_time (h.endpoints.mono And.right) m)).lower (by decide)
  refine (a.trans h.compact.norm).congr ?_
  evt [h.heights] with b; rw [b.2, b.1]; rfl

lemma rising : ∃ c : ℝ, 0 < c ∧ Ev (∀ t ∈ Icc l.s l.e,
    DifferentiableAt ℝ (l.reading w) t ∧ c ≤ deriv (l.reading w) t) := by
  obtain ⟨c, p, b⟩ := h.tilt.forward
  refine ⟨c, p, evOn fun t m => ?_⟩
  have n := m.mono fun i => l.in_J i
  have d := h.dial_low n
  evt [(h.ruling t n).uc.diff (by decide), d.uc.diff (by decide), m, b] with a d m b
  have e := d.hasFDerivAt.comp_hasDerivAt _ a.hasDerivAt
  exact ⟨e.differentiableAt, (b _ m).trans e.deriv.ge⟩

lemma mono : Ev (ContinuousOn (l.reading w) (Icc l.s l.e) ∧
    MonotoneOn (l.reading w) (Icc l.s l.e)) := by
  obtain ⟨c, p, b⟩ := h.rising
  evt [b]
  have a : ContinuousOn (l.reading w) (Icc l.s l.e) :=
    fun t m => (b t m).1.continuousAt.continuousWithinAt
  exact ⟨a, (strictMonoOn_of_deriv_pos (convex_Icc ..) a
    (fun x m => p.trans_le (b _ (interior_subset m)).2)).monotoneOn⟩

lemma reading_diff (mt : Ev (t ∈ l.J)) {u : ℋ ℝ} (mu : Ev (u ∈ l.J)) :
    ordinary.Dom (deriv (l.reading w) t - deriv (l.reading w) u) ‖t-u‖ := by
  change ordinary.Dom (pd () (l.reading w) t - pd () (l.reading w) u) _
  refine chord fun z m => ?_
  simpa using! ((h.reading_low (between mu mt m)).pd () (l := 1) le_rfl).drift

lemma buffer : Ev (∀ t ∈ Icc l.s l.e,
    Metric.closedBall ((l.segment w).center t) (l.ρ/2) ⊆ l.plate 1) := by
  evt [h.room.2, h.mono, h.order, h.heights] with p b q e
  intro t m x n
  have i : 0 ≤ l.reading w t-l.lag :=
    sub_nonneg.mpr (e.1.trans_le (b.2 (left_mem_Icc.mpr q) m m.1))
  have k : l.reading w t-l.lag ≤ l.span := (sub_le_sub_right
    (b.2 m (right_mem_Icc.mpr q) m.2) _).trans_eq e.2.symm
  rw [Loom.center, Metric.mem_closedBall, dist_eq_norm, separation,
    U_put, slot_put, Y_put, sub_zero, sub_zero] at n
  exact ⟨by price, by price, by price, by price⟩

end

variable {x : ℋ (X 4)}

lemma follows_pad (m : Sample l x) :
    ordinary.Dom (l.pre R x - w.pt (slot x)) l.pad := by
  dominance only [h.follows m, h.hearth.thin_radius]

lemma seat (m : Sample l x) : Ev (l.pre R x ∈ Bad.tube w l.s l.e δ) :=
  h.tube m.time _ (h.follows_pad m)

lemma near (m : Sample l x) :
    ordinary.Dom (l.theta R x - (l.reading w (slot x) - l.lag)) l.ρ := by
  simp only [Loom.theta, sub_sub_sub_cancel_right]
  exact (h.clock_diff m.time (h.follows_pad m)).trans (h.follows m).norm

lemma theta (m : Sample l x) :
    ordinary.Drift 2 (l.theta R) x (fun _ => 1) 1 Frame.oneU :=
  (((h.tilt.low _ (h.seat m)).lower (by decide)).comp
    ((h.hearth.pre_low m).lower (by decide)).fits_one).sub (.const _)

lemma slope_diff (m : Sample l x) {y : ℋ (X 4)} (n : Sample l y) :
    ordinary.Dom (l.slope R x - l.slope R y) ‖x-y‖ :=
  chord fun z p =>
    first (col (p := 1) (h.theta (n.seg m p)) (by decide : (1 : Fin 4) ≠ 0) le_rfl).drift

/-- Compare slopes along a pre-chart and the ruling, using
interpolation along `[a, a+pad]`. -/
lemma compare (m : Sample l x) {a : ℋ ℝ} (ca : Ev (a ∈ Icc l.s l.e))
    (da : ordinary.Dom (slot x-a) l.pad) :
    ¬ ordinary.Dom (1 : ℋ ℝ) (l.slope R x - deriv (l.reading w) a) := by
  let b : ℋ ℝ := a + l.pad
  have A := ca.mono fun p => l.in_J p
  have p := h.hearth.pad_pos
  have B : Ev (b ∈ l.J) := by
    unfold b; evt [ca, p]; exact ⟨by price [ca.1], by price [ca.2]⟩
  let X : ℋ (ℝ → X 4) := Loom.withTime x
  have mx (t : ℋ ℝ) (n : Ev (t ∈ l.J)) : Sample l (X t) := sample m.band n
  let F : ℋ (ℝ → ℝ) := fun t => l.theta R (X t) - (l.reading w t - l.lag)
  let F' : ℋ (ℝ → ℝ) := fun t => l.slope R (X t) - deriv (l.reading w) t
  have D (t : ℋ ℝ) (n : Ev (t ∈ l.J)) : Ev (HasDerivAt F (F' t) t) := by
    evt [(h.theta (mx t n)).uc.diff (by decide), (h.reading_low n).uc.diff (by decide)] with i j
    exact (i.hasFDerivAt.comp_hasDerivAt _ (Loom.line_has x t)).sub
      (j.hasDerivAt.sub_const _)
  obtain ⟨t, T, ta, q⟩ := stride A B p (.all (add_sub_cancel_left ..)) D
  have f (u : ℋ ℝ) (n : Ev (u ∈ l.J)) : ordinary.Dom (F u) l.ρ :=
    h.near (mx _ n)
  have e : ¬ ordinary.Dom (1 : ℋ ℝ) (F' t) := by
    dominance only [q, h.hearth.thin_radius, f a A, f b B]
  have dx : ordinary.Dom ‖X t-x‖ l.pad := by
    simp only [separation, X, Loom.withTime, U_put, slot_put, Y_put]
    vdom [ta, da]
  unfold F' at e
  vdom [e, (h.slope_diff (mx _ T) m).trans dx, (h.reading_diff T A).trans ta.norm, h.thin]

lemma slope (m : Sample l x) :
    Ev (0 < l.slope R x) ∧ ordinary.Dom (1 : ℋ ℝ) (l.slope R x) := by
  obtain ⟨a, ca, da⟩ := h.clip m.time
  obtain ⟨c, cp, j⟩ := h.rising
  have g : Ev (c ≤ deriv (l.reading w) a) := by evt [ca, j]; exact (j a ca).2
  have near := h.compare m ca da
  exact ⟨by vdom [near, g, cp], by vdom [near, g, cp]⟩

lemma clock_high (m : Sample l x) (τ : Tier) :
    K.g.Drift (rank o τ) l.clock (l.pre R x) (fun _ => fee o τ) (fee o τ)⁻¹ := by
  refine sharpen ?_ (Gives.std.drift ((h.tilt.low _ (h.seat m)).lower (by decide)))
    (paid100 o τ) (cushion o τ)
  cases τ with
  | sharp =>
    have q : rank o .sharp ≤ 50 := by
      unfold rank Ledger.order
      rw [h.valid.full]
      decide
    exact ((Gives.std.drift ((h.tilt.low _ (h.seat m)).lower q)).cost
      (fun _ => paid100 o .sharp)).mono (paid100 o .sharp)
  | coarse =>
    have e : K.g.Dom (Ep.H.val ^ (1e-8 : ℝ)) (o.B.loss .coarse 100) := by
      refine Dom.trans ?_ (o.B.growth _ (by decide : 0 ≤ 100))
      have d : K.g.Dom (Ep.H.val ^ (1e-8 : ℝ)) Task.sweep.heavy := by
        change K.g.Dom _ (Ep.H.val ^ (100 : ℝ)); dominance
      dominance! only [d, h.valid.coarse]
    exact ((Gives.std.drift ((h.tilt.high _ (h.seat m)).lower le_top)).cost
      (fun _ => e)).mono (paid100 o .coarse)

variable (clear : Clear ordinary R l)
include clear

lemma weave : Weave ordinary l o v (Regular.space R w δ r) where
  toClear := clear
  plain := h.pass.plain
  valid := h.pass.valid
  venue := h.pass.venue
  visits := h.pass.visits
  aligns _ := h.matched
  desired := Gives.std
  span := by dominance only [h.span]
  forward := by
    evt [h.heights, h.mono, h.order] with a b p
    rw [a.2, a.1]
    exact sub_nonneg.mpr (b.2 (left_mem_Icc.mpr p) (right_mem_Icc.mpr p) p)
  left _ m := (h.near (sample m h.first_time)).congr (by
    evt [h.heights] with e
    simp [Loom.withTime, e.1])
  right _ m := (h.near (sample m (h.endpoints.mono And.right))).congr (by
    evt [h.heights] with e
    rw [e.2]; rfl)
  physical n := (n rfl).elim
  smooth x m := by evt [h.tilt.smooth, h.seat m] with a b; exact a _ b
  slope _ := h.slope
  low_clock _ m := (h.tilt.low _ (h.seat m)).lower (by decide)
  high_clock _ := h.clock_high

/-- The loft's center tracks the ruling at matching clock readings. -/
lemma track (t : ℋ ℝ) (m : Ev (t ∈ Icc l.s l.e)) :
    K.g.Dom (l.q R ((l.segment w).center t) - w.pt t) shutter := by
  have j := m.mono fun b => l.in_J b
  let x : ℋ (X 4) := put 0 t 0
  let y : ℋ (X 4) := (l.segment w).center t
  have n : Sample l x := clear.center j
  have p : K.g.Dom (l.pre R x - w.pt t) shutter := h.crest j
  have a : K.g.Dom (l.theta R x - (l.reading w t - l.lag)) shutter := by
    simp only [Loom.theta, sub_sub_sub_cancel_right]
    exact (h.clock_diff j (z := l.pre R x) (h.follows_pad n)).of_ordinary.trans p.norm
  have b : K.g.Dom ‖l.lift R x - y‖ shutter := by
    refine a.norm.congr (.all ?_)
    intro
    rw [separation]
    simp [x, y, Loom.center, Loom.lift, Loom.withTime]
  have g := h.weave clear
  have lives {z : ℋ (X 4)} (d : Ev (dist z y ≤ l.ρ/2)) : Ev (z ∈ l.plate 5) := by
    refine g.target ?_
    evt [h.buffer, m, d] with k m d; exact k _ m d
  have vy := lives (z := y) (by vdom [h.room.2])
  have vx := lives (z := l.lift R x) (by vdom [b, h.room.1, h.room.2, shutter_tiny])
  have u : K.g.Dom (l.pre R x - l.q R y) shutter := by
    refine (((g.diff_q vx vy).of_ordinary).trans b).congr ?_
    evt [g.wound, n] with k n
    rw [Loom.q, Function.comp_apply, k.undo n]
  change K.g.Dom (l.q R y - w.pt t) _
  vdom [p, u]

lemma runs : Runs (o.panel v (l.shape R)) (l.segment w) where
  time := by
    obtain ⟨_, c⟩ := h.span.exists_cv
    have d : Cv (l.span / Real.log Ep.H.val) 0 :=
      c.div_atTop (Real.tendsto_log_atTop.comp (tendsto_atTop.2 Ep.H.large))
    refine Cv.congr_ev d (y := (l.clock (w.pt l.e)-l.clock (w.pt l.s))/Real.log Ep.H.val) ?_
    evt [h.heights] with b; rw [b.2, b.1]
  clock := by
    have g := h.weave clear
    have e : Ev (∀ y ∈ (l.shape R).dom, l.clock (l.q R y) = slot y + l.lag) :=
      evOn fun _ m => g.clock (g.inDom m)
    evt [h.mono, e] with a b
    exact ⟨a.1, a.2, b⟩
  room := ⟨l.ρ/2, by dominance only [h.room.1],
    (h.room.2.mono fun p => half_pos p).and h.buffer⟩
  track := h.track clear
  depth _ _ := by
    change K.Mag 0 (1 : ℋ ℝ)
    dominance

lemma single (ps : List Rough.Probe) (N : ℕ) :
    Sweep.Single R w l.clock l.s l.e ps N :=
  (h.weave clear).honors.loft (.inl rfl) (h.live.site.mono fun m => m.2.1)
    (l.segment w) (h.runs clear) ps N

end Stretch

/-! ## Screen propagation and short looms -/

lemma Hearth.screen_flow (h : Hearth R G l) (t : ℋ ℝ) (m : Ev (t ∈ l.J))
    (y : ℋ (X 2)) :
    Ev (l.spanAt R (put 0 t 0) y =
      X.cons 0 (fderiv ℝ (flow R l.s t) (l.axis 0) (l.bend (l.axis 0).2 y)).1) := by
  evt [h.launch (h.center m)] with p
  rw [Loom.spanAt, ContinuousLinearMap.comp_apply, p.pre_fd, p.ray_fd,
    wing_eq, p.bent _ (U_put ..), Y_put, slot_put, slot_put,
    zero_smul, zero_add, l.seed_center]

/-- Short crossing data. Use physical time, and only need a screen
condition at launch. -/
structure Snip (G : Gauge) (l : ℋ Loom) : Prop where
  short : Ev (l.e = l.s)
  no_span : Ev (l.span = 0)
  lag : Ev (l.lag = l.s)
  clock : Ev (l.clock = fun x => U x)
  start (y : ℋ (X 2)) : G.Dom y ‖(l.bend (l.axis 0).2 y).1‖

/-- Cleared venue with short crossing data; hence also clocking
estimates (`Tilt`) and immersion (`Clear`). -/
structure Brief (G : Gauge) (l : ℋ Loom) (o : Office R .crossing)
    (v : ℋ Site) (V : ℋ (Set (X 4))) : Prop extends Snip G l, Pass G l o v V where
  aligns : Ev (v.active = true) → Matched l R v

namespace Brief
variable {o : Office R .crossing} (h : Brief G l o v V)
include h

lemma start_pos (y : ℋ (X 2)) : G.Dom y ‖l.spanAt R (put 0 l.s 0) y‖ := by
  refine (h.start y).congr_right ?_
  evt [h.screen_flow _ h.first_time y] with e
  rw [e, show flow R l.s l.s = id from funext (fun _ => flow_self), fderiv_id]
  rw [X.norm_cons, norm_zero, max_eq_right (norm_nonneg _)]
  rfl

lemma clear : Clear G R l where
  toHearth := h.toHearth
  immersion t m y := by
    have a : G.Dom (l.spanAt R (put 0 t 0) - l.spanAt R (put 0 l.s 0)) l.pad := by
      refine (h.span_diff (h.center m) (h.center h.first_time)).trans
        (Dom.of_le ?_)
      evt [m, h.short] with m e
      rw [separation, U_put, U_put, slot_put, slot_put, Y_put, Y_put]
      vprice [m.1, m.2]
    have b : G.Dom (l.spanAt R (put 0 t 0) y - l.spanAt R (put 0 l.s 0) y) (l.pad * ‖y‖) := by
      simp only [← sub_apply]
      est [Dom.self_norm (G := G) (x := y)]
    vdom [h.start_pos y, b, h.thin]

section
open scoped PD
omit [Ladder] [Engine]

lemma theta : Ev (l.theta R = fun x => slot x - l.s) := by
  evt [h.lag, h.clock] with a b
  funext x
  rw [Loom.theta, a, b]; rfl

lemma slope : Ev (∀ x, l.slope R x = 1) := by
  evt [h.theta] with k
  intro x; rw [Loom.slope, k]; pdiff; rw [sub_zero]; rfl

lemma tilt : Tilt G l o where
  span := by dominance only [h.no_span]
  forward := by vdom [h.no_span]
  left _ _ := Dom.zero.congr (by evt [h.theta] with e; simp [e, Loom.withTime])
  right _ _ := Dom.zero.congr (by
    evt [h.theta, h.short, h.no_span] with e a b; simp [e, a, b, Loom.withTime])
  physical _ := h.clock
  smooth _ _ := by evt [h.clock] with k; rw [k]; exact U.contDiff.contDiffAt
  slope x _ :=
    ⟨h.slope.mono (fun m => (m x).symm ▸ one_pos),
      Dom.refl.congr_right (h.slope.mono fun m => (m x).symm)⟩
  low_clock _ _ := (Drift.id.clm U).congr (h.clock.mono fun e => e.eventuallyEq)
  high_clock _ _ τ :=
    (Drift.of_linear U (fun i => (Dom.const _).trans (by dominance only [paid o τ]))).congr
      (h.clock.mono fun e => e.eventuallyEq)

end

lemma weave : Weave G l o v V where
  toClear := h.clear
  plain := h.plain
  valid := h.valid
  venue := h.venue
  visits := h.visits
  toTilt := h.tilt
  desired := h.weaken
  aligns := h.aligns

lemma reset_zero : Ev (l.reset R 0 = put 0 l.s 0) := by
  evt [h.weave.wound, h.theta, h.center h.first_time] with w e m
  have i : l.lift R (put 0 l.s 0) = 0 := by
    simp only [Loom.lift, Loom.withTime, e, U_put, slot_put, Y_put, sub_self]
    simp [put]
  exact i ▸ (w.undo m)

lemma ray_zero : Ev (l.ray R (l.reset R 0) = l.axis 0) := by
  evt [h.reset_zero] with e
  rw [e, Loom.ray, slot_put, l.seed_center, flow, flow_self]

lemma q_zero : Ev (l.q R 0 = event l.s (l.axis 0)) := by
  evt [h.ray_zero, h.reset_zero] with a b
  rw [Loom.q, Function.comp_apply, Loom.pre, a, b, slot_put]

omit [Ladder] [Engine] in
lemma ball : Ev ((l.shape R).target = Metric.ball 0 l.ρ) := by
  evt [h.no_span] with e
  ext x
  rw [Metric.mem_ball, dist_zero_right, norm_slots]
  change x ∈ l.plate 1 ↔ _
  rw [Loom.plate, mem_ofPred_eq, e, zero_add, one_mul]
  simp only [max_lt_iff, mem_Ioo, abs_lt]; tauto

end Brief

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Event
