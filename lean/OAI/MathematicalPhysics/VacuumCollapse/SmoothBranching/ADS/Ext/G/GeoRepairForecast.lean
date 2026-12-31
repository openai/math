module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Repair.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Foundry.GeoArch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Ann
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoPorchDawn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pilot.ExteriorEllPilotGood
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.DrawsAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ExteriorEllAFTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Archive.Aperture
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Archive.Layout
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tune.GeoSeat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Foundry.LaunchMinted

/-!
# Air and envelopes

AdS iteration. Transferring the initial-geometric estimates
to the real and stage level.

* `Dry` (at model zoom): absolute controls on the seed geometry,
  with margin.
* Representative estimates: real flags, air comparison.
* Stage estimates from flags.
* Inlet: launch achieves Dry.
* Assembly for daily use.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

/-!
# Dry run at the initial zoom

Packaging the estimates we transfer between model, representative and stage.
-/

section
namespace Forecast
open scoped Extensions.Matrix ZoomCalc.KGrow

open ZoomCalc Ultra Screen AxK Set
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise
open scoped FastAdd
sb_fix_matrix

section

variable [Zoom]

variable {α : Type}

/-- Clock smallness conditions (to survive as non-strict inequalities). -/
def tight [Field α] [LinearOrder α] (b : Ticks α) : Prop :=
  |b.mass - 1| < b.slack ^ 10 ∧
  b.pitch < b.slack ^ 10 ∧
  b.scale < b.slack ^ 10 ∧
  b.m < b.pitch * b.slack ^ 10 ∧
  b.gap < b.scale * b.slack ^ 10 ∧
  b.halo < b.slack ^ 10 ∧
  |b.yaw| < b.slack ^ 10 ∧
  |b.spin| < b.slack ^ 10 ∧
  |b.lam - 1| < b.slack ^ 10 ∧
  |b.rate - 1| < b.slack ^ 10

structure Dry (s : Seed K) : Prop where
  good : s.toTicks.Good
  tight : tight s.toTicks
  slack : High 0 s.slack
  poised : Poised s.toBooth s.g (-1) (s.slack ^ 10)
  fair : Fair s.toBooth s.pen (-1) (s.slack ^ 10)
  score : ScoreP s.toBooth s.g s.pen (-1) (· = 0) (· = 0)
  angular (i : Bool) : ∀ ξ ∈ s.Dom (-1), s.Close (-1) (ξ 0) →
    ∀ v, v ⬝ᵥ sdir ξ = 0 → Price 0 v →
    AbsV (s.slack ^ 10) (s.pen.angular i ξ v - s.turn ξ v)
  pilot : ∃ P : Pilot, P.Good ∧
    (∀ x, 3 ≤ srad x → AnnBound (s.slack / srad x ^ 2) 2 (P.g - Ann.black s.mass) x) ∧
    ∃ C : ℕ, ∀ x ∈ s.Dom (-1), AnnBound (C * srad x ^ 2) 2
      (fun y => s.g y - P.g (s.m⁻¹ • y)) x

end

/-!
# Pilot atmosphere

Stationary realized smoothly through the AF extent.
-/

section
open SmoothBranching.Extensions
open scoped KArith.Vector

open Porch
variable [Zoom] {s : Seed K} {x : KV 4}

lemma Dry.slack_lt (h : Dry s) {ε : ℝ} (p : 0 < ε) : s.slack < K.real ε := by
  kgrow [h.slack, p]

lemma Dry.red (h : Dry s) (hx : 3 ≤ srad x) :
    Ann.lapse s.mass x ∈ Icc 0.3 1 := by
  have p : 0 < srad x := by karith [hx]
  have l : 2*s.mass/srad x ≤ 0.7 :=
    (div_le_iff₀ p).mpr (by karith [hx, h.good.mass_mem.2])
  exact ⟨by rw [Ann.lapse]; karith [l], sub_le_self _
    (div_nonneg (by karith [h.good.mass_mem.1]) p.le)⟩

lemma Dry.det [AxK.Theory] (h : Dry s) (hx : 3 ≤ srad x) {g : KV 4 → Sq 4 K}
    (hg : AnnBound (s.slack / srad x ^ 2) 2 (g - Ann.black s.mass) x) :
    (g x).det ≠ 0 := by
  have r : Radial (dr x) := { time := rfl, dot := dr_dot_self (by karith [hx]) }
  have e : Ann.black s.mass x =
      plate (dr x) (-(Ann.lapse s.mass x)) (Ann.lapse s.mass x)⁻¹ 1 := by
    unfold Ann.black Ann.tan Ann.tt Ann.rr plate
    kmodule K
  have a := h.red hx
  have b := Bank.span a
  have cap : Cap 8 (Ann.black s.mass x) := by
    rw [e]
    exact r.cap (.both (by karith [a.2]) (by karith [a.1])) (.both (by karith) (by karith))
      (.both (by karith [b.1]) (by karith [b.2]))

  have sub : Cap s.slack (g x - Ann.black s.mass x) := by
    refine Cap.mono (show Cap (s.slack / srad x ^ 2) _ from ?_) ?_
    · have m := hg 0 (by decide) Fin.elim0
      rw [iterZ_zero] at m
      exact m
    · exact div_le_self h.good.slack_pos.le (one_le_pow₀ (by karith [hx]))
  have c : Cap 9 (g x) := (sub.plus cap).mono (by karith [h.good.slack_le])
  have d := c.det4 (cap.mono (by karith)) sub
  rw [e, r.det _ _ _ one_ne_zero, one_pow, mul_one, neg_mul, mul_inv_cancel₀ (by karith [a.1])] at d
  have i : s.slack < 0.000001 := by kgrow [h.slack]
  karith [d.hi, i]

omit [Zoom] in
lemma smooth_even : ContDiff ℝ ∞ (evenM : Sq 4 ℝ → Sq 4 ℝ) :=
  (contDiff_id.add
    (LinearMap.toContinuousLinearMap
      (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℝ ℝ).toLinearMap).contDiff).const_smul _

omit [Zoom] in
lemma even_symm (m : Sq 4 ℝ) : (evenM m).IsSymm := by
  rw [Matrix.IsSymm, evenM, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_transpose, add_comm]

structure Wind (P : Pilot) (g : Hy (V 4 → Sq 4 ℝ)) : Prop where
  smooth : ∀ [UIdx], ContDiff ℝ ∞ g
  sta : ∀ [UIdx] x, Ax.StationaryAt g x
  symm : ∀ [UIdx] x, (g x).IsSymm
  draws : ∀ x ∈ extAF P.width, DrawsAt P.g g x

lemma get_wind [FilterTheory] [AFTheory] {P : Pilot} (p : P.Good) :
    ∃ g : Hy (V 4 → Sq 4 ℝ), Wind P g := by
  obtain ⟨g, model, tame, smooth⟩ := p.reg.lifts.exists_smooth
    (r := P.width) fun y hy =>
      have d : disc P.width y ⊆ discAF P.width y := by
        obtain ⟨_, l, e⟩ := exists_cost p.width hy
        rw [discAF_eq e]
        exact disc_anti (sub_le_self _ l)
      ⟨d.trans (discAF_subset p.width hy), (p.reg.hol y hy).mono d⟩
  refine ⟨fun y => evenM (g (tx 0 (sp y))), ?_, ?_, ?_, ?_⟩
  · exact fun [_] => smooth_even.comp (smooth.1.comp (contDiff_const.tx contDiff_sp))
  · intro _ x t
    simp only [Ax.sp_shiftT]
  · exact fun [_] _ => even_symm _
  intro x hx
  have t : ktx 0 (ksp x) ∈ extAF P.width := by
    simpa only [extAF, mem_ofPred_eq, srad, ksp_ktx]
  have a : DrawsAt P.g g (ktx 0 (ksp x)) :=
    ⟨_, mem_nhdsZ.mp (extAF_mem p.width t), model, tame⟩
  have b := DrawsAt.comp (f := fun y => ktx 0 (ksp y)) (a := x) a
    (show DrawsAt (fun y => ktx 0 (ksp y)) (fun y => tx 0 (sp y)) x from
      .pi (Fin.cases .zero fun i => by
        simp only [ktx, tx, Fin.cons_succ]
        exact DrawsAt.id.apply _))
  have z : Reads (2:K) 2 := .ofNat 2
  apply (DrawsAt.smul (.const (z.inv (by karith))) (b.add b.transpose)).congr
  filter_upwards [extAF_mem p.width hx] with y hy
  have e := (p.toric y hy).time (-(y 0))
  rw [shiftT, add_neg_cancel] at e
  rw [e, (p.symm y hy).eq]
  kmodule K

end

/-!
# Signs in the real envelope
-/

section

def castoff {α : Type} [Field α] (u v : Fin 3 → α) :=
  v - (v ⬝ᵥ u) • u

def capR {n : ℕ} (b : ℝ) (v : V n) : Prop := ∀ j, |v j| ≤ b

namespace Watch

variable (s : Seed ℝ)

def sign (i : Bool) : ℝ := bif i then 1 else -1

def lapse (x : V 4) := 1 - 2*s.m/Ax.srad x
def turn (x : V 4) (v : V 3) := Ax.rot (s.yaw * x 0 / s.lam) (tx 0 v)
def angular (i : Bool) (x : V 4) (v : V 3) :=
  fderiv ℝ (s.pen.P i) x (tx 0 v)

def qErr (i : Bool) (x : V 4) :=
  s.pen.qR i x - (x 0 - sign i * (Ax.srad x - Real.pi/2))

def dqErr (i : Bool) (x : V 4) :=
  s.pen.dqR i x - (Ax.dt - (sign i / lapse s x) • Ax.dr x)

def radErr (i : Bool) (x : V 4) :=
  Ax.dr (s.pen.P i x) - turn s x (dir (sp x))

def angErr (i : Bool) (x : V 4) (v : V 3) :=
  angular s i x (castoff (dir (sp x)) v) - turn s x (castoff (dir (sp x)) v)

/-- Pencil control, through angular readings with arbitrary tangent input.
Real representatives needn't satisfy exact orthogonality. -/
def yard (x : V 4) (i : Bool) : Prop :=
  2*s.m ≤ Ax.srad (s.pen.P i x) ∧
  |qErr s i x| ≤ s.slack ^ 8 ∧
  (s.CloseR (-1/4) (s.pen.qR i x) → capR (s.slack ^ 8) (dqErr s i x)) ∧
  (s.CloseR (-1/4) (x 0) →
    capR (s.slack ^ 8) (radErr s i x) ∧
    ∀ v, capR 2 v → capR (s.slack ^ 8) (angErr s i x v))

def signal (x : V 4) : Prop :=
  AnnBoundR (s.slack ^ 8) 2 (s.g - s.schR) x ∧
  capR (s.slack ^ 8) (s.T x - Ax.dt) ∧
  ∀ i, yard s x i

def flags : Prop :=
  tight s.toTicks ∧ ∀ x ∈ s.DomR (-1/4), signal s x

end Watch

open Filter

variable [Zoom] {x : KV 4} {y : Hy (V 4)}
variable {a b : K} {B : Hy ℝ} {n : ℕ} {v : KV n} {V' : Hy (V n)}

lemma raw_le (h : a < b) (r : Reads b B) {w : K} {Y : Hy ℝ} (rw : Reads w Y) (l : w ≤ a) :
    Ev (Y ≤ B) := (rw.ev_lt r (l.trans_lt h)).mono le_of_lt

lemma raw_cap (h : a < b) (r : Reads b B) (rv : Reads v V') (l : AbsV a v) :
    Ev (capR B V') :=
  eventually_all.mpr fun i => raw_le h r (rv.apply i).abs (l i)

lemma here_cap (r : Reads b B) (rv : Reads v V') (l : Ev (capR B V')) : AbsV b v :=
  fun i => (rv.apply i).abs.le r (l.mono fun z => z i)

def AnnFocus (x : KV 4) (y : Hy (V 4)) (f : KV 4 → Sq 4 K)
    (g : Hy (V 4 → Sq 4 ℝ)) : Prop :=
  ∀ n (v : Fin n → Fin 4), Reads (iterZ n f x (probe x ∘ v))
    (iteratedFDeriv ℝ n g y (probeR y ∘ v))

namespace AnnFocus
variable {f : KV 4 → Sq 4 K} {g : Hy (V 4 → Sq 4 ℝ)}

lemma raw (p : AnnFocus x y f g) (h : a < b) (r : Reads b B) (l : AnnBound a n f x) :
    Ev (AnnBoundR B n g y) :=
  (eventually_all_finite (finite_Iic n)).mpr fun _ m =>
    eventually_all.mpr fun v => eventually_all.mpr fun i => eventually_all.mpr fun j =>
      raw_le h r ((p _ v).entry i j).abs (l _ m v i j)

lemma here (p : AnnFocus x y f g) (r : Reads b B) (l : Ev (AnnBoundR B n g y)) :
    AnnBound b n f x :=
  fun _ m v i j => ((p _ v).entry i j).abs.le r (l.mono fun h => h _ m v i j)

end AnnFocus

variable {s : Seed K}

lemma Dry.small_pow (h : Dry s) : s.slack ^ 10 < s.slack ^ 8 :=
  pow_lt_pow_right_of_lt_one₀ h.good.slack_pos
    (by karith [h.good.slack_le]) (by decide)

lemma Dry.rain (h : Dry s) {ε : ℝ} (hp : 0 < ε) :
    |s.mass - 1| < K.real ε ∧ s.slack ^ 10 < K.real ε ∧
      s.m < K.real ε ∧ s.gap < K.real ε := by
  have p := h.slack_lt hp
  obtain ⟨m, _, _, x, y, _⟩ := h.tight
  have t : s.slack ^ 10 < K.real ε :=
    (pow_le_of_le_one h.good.slack_pos.le (by karith [h.good.slack_le]) (by decide)).trans_lt p
  have v := pow_pos h.good.slack_pos 10
  exact ⟨m.trans t, t, by karith [h.good.pitch_le * v, x, t, v],
    by karith [h.good.scale_le * v, y, t, v]⟩

lemma sweep [AxK.Theory] (t : K) (x : KV 4) : srad (t • x) = |t| * srad x :=
  (model_srad trivial ((Reads.rep t).smul (Reads.rep x))).eq
    ((Reads.rep t).abs.mul (model_srad trivial (Reads.rep x)))
    (.of_forall (rad_smul _ (sp _)))

/-- Basic admissibility for pointwise metric comparison. -/
structure Range (s : Seed K) (x : KV 4) : Prop where
  mass : 0 < s.m
  bot : 3*s.m ≤ srad x

namespace Range

lemma dom {e : K} (h : x ∈ s.Dom e) (he : -1 ≤ e) (g : s.toTicks.Good) :
    Range s x := by
  have p : 0 ≤ 8 + e/2 := by karith [he]
  exact ⟨g.m_pos, by karith [h.1, g.m_pos * mul_nonneg p g.gap_pos.le]⟩

lemma pos (h : Range s x) : 0 < srad x := by karith [h.mass, h.bot]

lemma sill [AxK.Theory] (h : Range s x) : 3 ≤ srad (s.m⁻¹ • x) := by
  rw [sweep, abs_of_pos (inv_pos.mpr h.mass), inv_mul_eq_div]
  exact (le_div_iff₀ h.mass).mpr h.bot

lemma lapse (h : Range s x) : s.lapse x ≠ 0 := by
  have p : 2*s.m/srad x < 1 := (div_lt_iff₀ h.pos).mpr (by karith [h.bot, h.mass])
  unfold Ticks.lapse
  karith [p]

end Range

lemma castoff_ok [AxK.Theory] (hx : 0 < srad x) {v : KV 3} (hp : Price 0 v) :
    castoff (sdir x) v ⬝ᵥ sdir x = 0 ∧ Price 0 (castoff (sdir x) v) := by
  have d : sdir x ⬝ᵥ sdir x = 1 := by
    have t := dr_dot_self hx
    rw [dotProduct, Fin.sum_univ_succ] at t
    simp only [dr, ktx, Fin.cons_succ, Fin.cons_zero, mul_zero, zero_add] at t
    exact t
  have c := Porch.Cap.of_unit d
  have q : Price 0 (sdir x) := fun i => by kgrow [(c i).abs]
  have p : Price 0 (v ⬝ᵥ sdir x) :=
    .sum fun i _ => ((hp i).mul (q i)).mono (by karith)
  exact ⟨by rw [castoff, sub_dotProduct, smul_dotProduct, d, smul_eq_mul, mul_one, sub_self],
    hp.sub ((p.smul q).mono (by karith))⟩

lemma ann_ricci [AFTheory] {P : Pilot} (p : P.Good) (hx : x ∈ extAF P.width) :
    AnnBound 0 1 (EE.Spot.ricci P.g) x := by
  intro n _ v
  have e : EE.Spot.ricci P.g =ᶠ[nhdsZ x] fun _ => 0 :=
    mem_of_superset (extAF_mem p.width hx) fun y => p.ricci y
  rw [iterZ_congr e, iterZ_const_zero]
  exact fun _ _ => (abs_zero (α := K)).le

end

/-!
# The signs at the Plate

Using archive focus through time offsets, for all-time estimates.
-/

section

open Archive hiding dt
open Filter

variable [Zoom] {s : Seed K} {u : Hy (Seed ℝ)} {x : KV 4} {y : Hy (V 4)} {t : Hy ℝ}

local notation "δt" => Archive.dt

lemma iter_focus [TransferTheory] {A B R S : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R] [RepsCart A R]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [Reps B S] [RepsCart B S]
    {f : A → B} {g : Hy (R → S)} {a : A} {b d : Hy R}
    (h : Focus a d f g) (hb : Reads a (b - d))
    {n : ℕ} {v : Fin n → A} {w : Hy (Fin n → R)} (r : Reads v w) :
    Reads (iterZ n f a v) (iteratedFDeriv ℝ n g b w) := by
  obtain ⟨_, p, m, t⟩ := h.draw
  simpa only [iteratedFDeriv_comp_add_right, sub_add_cancel] using m.reads_iterZ t p hb r

lemma ann_focus [TransferTheory] {f : KV 4 → Sq 4 K} {g : Hy (V 4 → Sq 4 ℝ)}
    (h : Focus x (δt t) f g) (l : Spot x t y) : AnnFocus x y f g := by
  intro _ v
  refine iter_focus h l.reads ?_
  intro i j
  simp only [Function.comp_apply, probe, probeR, Pi.single_apply]
  split
  · cases (v i == 0)
    · exact l.radius
    · exact .one
  · exact .zero

lemma reads_dt : Reads dt Ax.dt := by
  intro i; fin_cases i
  · exact .one
  all_goals exact .zero

lemma tt_focus : Focus x (δt t) (fun _ => Ann.tt) (fun _ => Matrix.vecMulVec Ax.dt Ax.dt) :=
  (Focus.const reads_dt).outer (.const reads_dt)

lemma rr_focus (p : 0 < srad x) :
    Focus x (δt t) Ann.rr (fun y => Matrix.vecMulVec (Ax.dr y) (Ax.dr y)) :=
  (drFocus p).outer (drFocus p)

lemma lapse_focus (d : Printed s u) (p : 0 < srad x) :
    Focus x (δt t) s.lapse (Watch.lapse u) :=
  .sub .one ((Focus.two.mul (.const d.dial.m)).div (radiusFocus p) p.ne')

lemma black_focus (d : Printed s u) (p : 0 < srad x) (e : Ann.lapse s.mass x ≠ 0) :
    Focus x (δt t) (Ann.black s.mass) (schwarzR u.mass) :=
  let l := Focus.one.sub ((Focus.two.mul (.const d.dial.mass)).div
    (radiusFocus (t:=t) p) p.ne')
  let r := rr_focus (t:=t) p
  (l.neg.smul tt_focus).add ((l.inv e).smul r)
    |>.add ((Focus.one.sub tt_focus).sub r)

lemma sch_focus (d : Printed s u) (r : Range s x) :
    Focus x (δt t) s.sch u.schR :=
  let l := lapse_focus (t:=t) d r.pos
  let v := rr_focus (t:=t) r.pos
  let a := radiusFocus (t:=t) r.pos
  (l.neg.smul tt_focus).add ((l.inv r.lapse).smul v)
    |>.add (((a.sin.div a r.pos.ne').pow 2).smul ((Focus.one.sub tt_focus).sub v))

structure Shot (s : Seed K) (u : Hy (Seed ℝ)) (x : KV 4) (y : Hy (V 4)) where
  turn : Hy ℝ
  plate : Plate s u turn
  spot : Spot x turn y
  range : Range s x

lemma sign (i : Bool) : Reads (legSign i) (Watch.sign i) := by
  cases i
  · exact Reads.one.neg
  · exact .one

namespace Shot

variable (w : Shot s u x y)
include w

lemma ann [TransferTheory] : AnnFocus x y (s.g - s.sch) (u.g - u.schR) :=
  ann_focus (w.plate.gFocus.sub (sch_focus w.plate.toPrinted w.range)) w.spot

lemma T : Reads (s.T x - dt) (u.T y - Ax.dt) :=
  (w.plate.TFocus.reads w.spot.reads).sub reads_dt

variable (i : Bool)

lemma rad : Reads (srad (s.pen.P i x)) (Ax.srad (u.pen.P i y)) :=
  (w.plate.sendSpot i w.spot).radius

lemma now : Reads (x 0) (y 0 - w.turn) := timeCoord.reads w.spot.reads

lemma q : Reads (s.pen.q i x - (x 0 - legSign i * (srad x - K.pi/2))) (Watch.qErr u i y) :=
  ((w.plate.penTime i w.spot).sub
    (w.now.sub ((sign i).mul (w.spot.radius.sub pi2)))).congr
      (.of_forall (by intro; unfold Watch.qErr; karith))

lemma dq [TransferTheory] :
    Reads (s.pen.dq i x - (dt - (legSign i / s.lapse x) • dr x)) (Watch.dqErr u i y) :=
  let a := (lapse_focus w.plate.toPrinted w.range.pos).reads w.spot.reads
  ((w.plate.dq i).reads w.spot.reads).sub
    (reads_dt.sub (((sign i).div a w.range.lapse).smul ((drFocus w.range.pos).reads w.spot.reads)))

lemma dir : Reads (sdir x) (SmoothBranching.dir (sp y)) :=
  (dirFocus w.range.pos).reads w.spot.reads

lemma cast {v : KV 3} {h : Hy (V 3)} (r : Reads v h) :
    Reads (castoff (sdir x) v) (castoff (SmoothBranching.dir (sp y)) h) :=
  let d := dirFocus (t := w.turn) w.range.pos
  r.sub ((((Focus.const r).dot d).reads w.spot.reads).smul w.dir)

lemma turn_v {v : KV 3} {h : Hy (V 3)} (r : Reads v h) :
    Reads (s.turn x v) (Watch.turn u y h) :=
  Fin.cases (show Reads (s.turn x v 0) (Watch.turn u y h 0) from .zero)
    fun j => ((w.plate.yawAngle.turnVec (.const r)).reads w.spot.reads).apply j

lemma radial (p : 0 < srad (s.pen.P i x)) :
    Reads (dr (s.pen.P i x) - s.turn x (sdir x)) (Watch.radErr u i y) :=
  ((drFocus p).reads (w.plate.sendSpot i w.spot).reads).sub (w.turn_v w.dir)

lemma angular [TransferTheory] {v : KV 3} {h : Hy (V 3)} (r : Reads v h) :
    Reads (s.pen.angular i x (castoff (sdir x) v) - s.turn x (castoff (sdir x) v))
      (Watch.angErr u i y h) := by
  have p := w.cast r
  have e := ((w.plate.pFocus i).deriv (.finCons .zero (.const p))).reads w.spot.reads
  simp only [fderiv_sub_const] at e
  exact e.sub (w.turn_v p)

end Shot

/-! ## Windows, including at the coordinate time

As in `Aperture` for the label time.
-/

lemma lip : Reads (-1/4 : K) (-1/4) :=
  Reads.one.neg.div (.ofNat 4) (by karith)

lemma lens (g : Printed s u) : Archive.Lens s u (-1/4) (-1/4) := ⟨g, lip⟩

omit [Zoom] in
private lemma nearR (u : Seed ℝ) (q : ℝ) :
    u.CloseR (-1/4) q ↔ nearLat u.step ((1.5-(-1/4)/2)*u.pitch) (q-u.start) := by
  simp only [Ticks.CloseR, IsIntegralR, nearLat, Ticks.center, sub_add_eq_sub_sub]
  exact ⟨by rintro ⟨_, ⟨i, rfl⟩, h⟩; exact ⟨i, h⟩,
    by rintro ⟨i, h⟩; exact ⟨_, ⟨i, rfl⟩, h⟩⟩

lemma near (s : Seed K) (e q : K) :
    s.Close e q ↔ NearLat s.step ((1.5-e/2)*s.pitch) (q-s.start) := by
  simp only [Ticks.Close, NearLat, Ticks.center, sub_add_eq_sub_sub]

namespace Shot

variable (w : Shot s u x y)
include w

lemma width : Reads ((1.5-(-1/4)/2)*s.pitch) ((1.5-(-1/4)/2)*u.pitch) :=
  ((dec ..).sub (lip.div (.ofNat 2) (by karith : (2:K) ≠ 0))).mul w.plate.dial.pitch

lemma elapsed : Reads (x 0 - s.start) (y 0 - u.start - w.turn) :=
  (w.now.sub w.plate.dial.start).congr (.of_forall (sub_right_comm ..))

lemma back (h : Ev (u.CloseR (-1/4) (y 0))) : s.Close (-1) (x 0) :=
  let g := w.plate.dial
  (near ..).mpr (lat_back g.step_pos g.step w.width w.elapsed (g.slide w.plate.slide)
    (by karith [g.good.pitch_pos]) (h.mono fun z => (nearR ..).mp z))

lemma forth (h : s.Close (-1/8) (x 0)) : Ev (u.CloseR (-1/4) (y 0)) :=
  let g := w.plate.dial
  (lat_ev g.step w.width w.elapsed (g.slide w.plate.slide)
    (by karith [g.good.pitch_pos]) ((near ..).mp h)).mono fun z => (nearR ..).mpr z

end Shot

/-! ## Air -/

lemma focus_dm [TransferTheory] {f : KV 4 → Sq 4 K} {g : Hy (V 4 → Sq 4 ℝ)}
    (h : Focus x (δt t) f g) :
    Focus x (δt t) (EE.Spot.dm f) (EE.Spot.dm g) :=
  .pi fun i => .mat fun j k => (h.entry j k).deriv (.basis i)

lemma ricci_focus [TransferTheory] {f : KV 4 → Sq 4 K} {g : Hy (V 4 → Sq 4 ℝ)}
    (h : Focus x (δt t) f g) (d : (f x).det ≠ 0) :
    Focus x (δt t) (EE.Spot.ricci f) (EE.Spot.ricci g) :=
  (h.matrix_inv d).ricci (focus_dm h)
    (.pi fun i => .pi fun j => (focus_dm ((focus_dm h).apply j)).apply i)

variable {P : Pilot} {g : Hy (V 4 → Sq 4 ℝ)}

lemma Wind.focus (h : Wind P g) (e : x ∈ extAF P.width) :
    Focus x (δt t) P.g g :=
  ⟨(h.draws x e).congr_raw fun _ _ => .of_forall (by
    intro _
    refine Eq.trans ?_ (h.sta _ t)
    congr 1
    ext i; fin_cases i
    · rfl
    all_goals exact add_zero _)⟩

omit [Zoom] in
lemma dt_smul (t c : ℝ) : δt (c*t) = c • δt t := by
  ext i; fin_cases i
  · rfl
  all_goals exact (mul_zero _).symm

lemma Shot.gap [TransferTheory] [AxK.Theory] (w : Shot s u x y) (h : Wind P g) :
    AnnFocus x y (fun x => s.g x - P.g (s.m⁻¹ • x)) (fun y => u.g y - g (u.m⁻¹ • y)) := by
  have l := h.focus (t:=u.m⁻¹ * w.turn) (.inl w.range.sill)
  refine ann_focus (w.plate.gFocus.sub
    (l.over (f := fun x => s.m⁻¹ • x) (g := fun y => u.m⁻¹ • y) ?_)) w.spot
  exact ((Focus.const (w.plate.dial.m.inv w.range.mass.ne')).smul Focus.ident).congr
    fun _ _ => .of_forall (by intro _; rw [dt_smul, smul_sub])

end

/-!
# Production: enforcing signs on real representatives
-/

section

open Archive hiding dt
open Filter

variable [Zoom] {s : Seed K} {u : Hy (Seed ℝ)} {x : KV 4} {y : Hy (V 4)} {t : Hy ℝ}

lemma raw_tight (d : Printed s u) (h : Dry s) : Ev (tight u.toTicks) := by
  obtain ⟨a, b, c, m, g, l, y, r, k, t⟩ := h.tight
  let p := d.dial
  have w := p.slack.pow 10
  simp only [tight, ev_and]
  exact ⟨(p.mass.sub .one).abs.ev_lt w a, p.pitch.ev_lt w b, p.scale.ev_lt w c,
    p.m.ev_lt (p.pitch.mul w) m, p.gap.ev_lt (p.scale.mul w) g, p.halo.ev_lt w l,
    p.yaw.abs.ev_lt w y, p.spin.abs.ev_lt w r, (p.lam.sub .one).abs.ev_lt w k,
    (p.rate.sub .one).abs.ev_lt w t⟩

lemma shadow {v : Hy (V 3)} (h : Ev (capR 2 v)) :
    ∃ w : KV 3, Reads w v ∧ Price 0 w := by
  have m (i) : Moderate (v i) := mod_of_abs (.const 2) (h.mono fun b => b i)
  let w : KV 3 := fun i => K.of (v i)
  have r : Reads w v := fun i => (m i).reads
  have q : Reads (2:K) 2 := .ofNat 2
  refine ⟨w, r, fun i => ?_⟩
  have z : |w i| ≤ 2 := here_cap q r h i
  kgrow [z]

lemma on_spot (d : Printed s u) (l : Ev (y ∈ u.DomR (-1/4))) :
    ∃ x ∈ s.Dom (-1), Nonempty (Shot s u x y) := by
  obtain ⟨t, x, p, r, h⟩ := (lens d).back_dom (e := -1) (by karith) l
  exact ⟨x, h, ⟨⟨t, p, r, .dom h le_rfl d.good⟩⟩⟩

variable [TransferTheory] [AxK.Theory]

lemma Dry.flags (h : Dry s) (d : Printed s u) : Ev (Watch.flags u) := by
  refine (raw_tight d h).and (ev_forall.mpr fun y => ev_imp.mpr fun l => ?_)
  obtain ⟨x, b, ⟨w⟩⟩ := on_spot d l
  have lo := h.small_pow
  have z := d.dial.slack.pow 8
  refine (w.ann.raw lo z (h.poised.ann x b)).and
    ((raw_cap lo z w.T (h.poised.T x b)).and (eventually_all.mpr fun i => ?_))
  have r := sub_eq_zero.mp (h.score.p_rad i x b)
  have p : 0 < srad (s.pen.P i x) := r.symm ▸ w.range.pos
  change Ev (Watch.yard u y i)
  simp only [Watch.yard, ev_and, ev_imp]
  refine ⟨evLE ((Reads.ofNat 2).mul d.dial.m) (w.rad i) ?_,
    raw_le lo z (w.q i).abs (h.fair.q i x b),
    fun c => raw_cap lo z (w.dq i) (h.fair.dq i x b
      (w.plate.close_back w.spot lip (by karith) c)), fun c => ?_⟩
  · rw [r]
    change 2*s.m < srad x
    karith [w.range.bot, h.good.m_pos]
  have k := w.back c
  refine ⟨raw_cap lo z (w.radial i p) (h.fair.radial i x b k),
    ev_forall.mpr fun v => ev_imp.mpr fun m => ?_⟩
  obtain ⟨_, g, a⟩ := shadow m
  have f := castoff_ok w.range.pos a
  exact raw_cap lo z (w.angular i g) (h.angular i x b k _ f.1 f.2)

/-! ## Pilot comparisons -/

variable [FilterTheory] [AFTheory]

lemma Dry.air (h : Dry s) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → ∀ u : Hy (Seed ℝ), Printed s u →
      Ev (u.air C η ∧ u.m ≤ η ∧ u.gap ≤ η) := by
  obtain ⟨P, p, close, n, gap⟩ := h.pilot
  obtain ⟨g, w⟩ := get_wind p
  refine ⟨n+1, add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) one_pos, fun η hp u d => ?_⟩
  have i := d.dial
  have r := Reads.real η
  obtain ⟨b, k, m, j⟩ := h.rain hp
  refine Ev.and ?_ ((evLE i.m r m).and (evLE i.gap r j))
  have mass := evLE (i.mass.sub .one).abs r b
  have a : Ev (∀ x ∈ u.DomR (-1/4),
      AnnBoundR ((n+1 : ℝ) * Ax.srad x ^ 2) 2
        (fun y => u.g y - g (u.m⁻¹ • y)) x ∧
      AnnBoundR η 2 (u.g - u.schR) x) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun l => ?_
    obtain ⟨x, e, ⟨f⟩⟩ := on_spot d l
    refine Ev.and ?_ (f.ann.raw k r (h.poised.ann x e))
    exact (f.gap w).raw (mul_lt_mul_of_pos_right (lt_add_one _) (pow_pos f.range.pos 2))
      (((Reads.natCast n).add .one).mul (f.spot.radius.pow 2)) (gap x e)
  have air : Ev (∀ x : V 4, Ax.srad x ∈ Icc 3 (2/u.m) →
      AnnBoundR (η / Ax.srad x ^ 2) 2 (g - schwarzR u.mass) x ∧
      AnnBoundR (u.m ^ 100) 1 (EE.Spot.ricci g) x) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun l => ?_
    have m := (Reads.ofNat 2).div i.m i.good.m_pos.ne'
    obtain ⟨t, x, _, z⟩ := d.find m.moderate (l.mono (·.2))
    have e : 3 ≤ srad x := (Reads.ofNat 3).le z.radius (l.mono (·.1))
    have v : 0 < srad x := by karith [e]
    have det := h.det e (close x e)
    have red : Ann.lapse s.mass x ≠ 0 := by karith [(h.red e).1]
    have f := w.focus (t:=t) (.inl e)
    refine Ev.and ((ann_focus (f.sub (black_focus d v red)) z).raw ?_
      (r.div (z.radius.pow 2) (pow_pos v _).ne') (close x e))
      ((ann_focus (ricci_focus f det) z).raw (pow_pos h.good.m_pos 100)
        (i.m.pow 100) (ann_ricci p (.inl e)))
    exact div_lt_div_of_pos_right (h.slack_lt hp) (pow_pos v _)
  filter_upwards [mass, a, air] with _ b c f
  exact ⟨g, w.smooth, w.sta, w.symm, b, fun x l => (f x l).1, fun x l => (f x l).2,
    fun x l => (c x l).1, fun x l => (c x l).2⟩

end

/-!
# Recovery: daily zoom inherits geometric signs
-/

section

open Archive hiding dt
open Filter

variable [Zoom] {s : Seed K} {u : Hy (Seed ℝ)} {x : KV 4} {y : Hy (V 4)} {t : Hy ℝ}

lemma tiny (d : Printed s u) (h : Ev (tight u.toTicks)) : s.Tiny := by
  let p := d.dial
  have w := p.slack.pow 10
  simp only [tight, ev_and] at h
  have of_lt {x y : K} {a b : Hy ℝ} (r : Reads x a) (r' : Reads y b) (l : Ev (a < b)) :
      x ≤ y := r.le r' (l.mono le_of_lt)
  obtain ⟨a, b, c, m, g, l, y, r, k, t⟩ := h
  exact ⟨of_lt (p.mass.sub .one).abs w a, of_lt p.pitch w b, of_lt p.scale w c,
    of_lt p.m (p.pitch.mul w) m, of_lt p.gap (p.scale.mul w) g, of_lt p.halo w l,
    of_lt p.yaw.abs w y, of_lt p.spin.abs w r, of_lt (p.lam.sub .one).abs w k,
    of_lt (p.rate.sub .one).abs w t⟩

variable [TransferTheory]

lemma likely_here (d : Printed s u) (h : Ev (Watch.flags u)) :
    s.Tiny ∧ Poised s.toBooth s.g (-1/8) (s.slack ^ 8) ∧
      Fair s.toBooth s.pen (-1/8) (s.slack ^ 8) := by
  have get x (l : x ∈ s.Dom (-1/8)) :
      ∃ y : Hy (V 4), Nonempty (Shot s u x y) ∧ Ev (Watch.signal u y) := by
    obtain ⟨y, r, m⟩ := (lens d).lift_dom (by karith : (-1/4 : K) < -1/8) l
    refine ⟨y, ⟨⟨0, d.plate, .zero r, .dom l (by karith) d.good⟩⟩, ?_⟩
    filter_upwards [h, m] with _ f z using f.2 _ z
  have pen x (l : x ∈ s.Dom (-1/8)) i : ∃ y : Hy (V 4), Nonempty (Shot s u x y) ∧ Ev (Watch.yard u y i) :=
    let ⟨y, r, f⟩ := get x l; ⟨y, r, f.mono fun a => a.2.2 i⟩
  have z := d.dial.slack.pow 8
  refine ⟨tiny d (h.mono (·.1)), ⟨fun x l => ?_, fun x l => ?_⟩,
    ⟨fun i x l => ?_, fun i x l c => ?_, fun i x l c => ?_, fun i x l c v o b => ?_⟩⟩
  · obtain ⟨y, ⟨w⟩, f⟩ := get x l
    exact w.ann.here z (f.mono (·.1))
  · obtain ⟨y, ⟨w⟩, f⟩ := get x l
    exact here_cap z w.T (f.mono (·.2.1))
  · obtain ⟨y, ⟨w⟩, f⟩ := pen x l i
    exact (w.q i).abs.le z (f.mono (·.2.1))
  · obtain ⟨y, ⟨w⟩, f⟩ := pen x l i
    refine here_cap z (w.dq i) ?_
    filter_upwards [f, w.plate.close_ev w.spot lip (by karith) c] with _ a t using a.2.2.1 t
  · obtain ⟨y, ⟨w⟩, f⟩ := pen x l i
    have r : 2*s.m ≤ srad (s.pen.P i x) :=
      ((Reads.ofNat 2).mul d.dial.m).le (w.rad i) (f.mono (·.1))
    refine here_cap z (w.radial i (by karith [r, d.good.m_pos])) ?_
    filter_upwards [f, w.forth c] with _ a t using (a.2.2.2 t).1
  · obtain ⟨y, ⟨w⟩, f⟩ := pen x l i
    have v' := Reads.rep v
    have a := w.angular i v'
    rw [castoff, o, zero_smul, sub_zero] at a
    refine here_cap z a ?_
    filter_upwards [f, w.forth c, raw_cap (by karith : (1:K) < 2) (.ofNat 2) v' b] with _ r t v
    exact (r.2.2.2 t).2 _ v

namespace Dry

variable {m : Model}

omit [TransferTheory] in
lemma small (h : Dry m.seed) (ε : ℝ) (hp : 0 < ε) :
    Established m (fun s => s.seed.slack ≤ K.real ε) := by
  have e : Envelope m {u | u.slack ≤ ε} :=
    fun _ g => evLE (Printed.dial ⟨g.toTraces, h.good⟩).slack (Reads.real ε) (h.slack_lt hp)
  exact (Established.entry e).mp fun _ g a =>
    (Printed.dial ⟨g.traces, g.ticks⟩).slack.le (Reads.real ε) a

lemma likely [AxK.Theory] (h : Dry m.seed) : Established m (fun s => s.Likely) := by
  have e : Envelope m {u | Watch.flags u} :=
    fun _ g => h.flags ⟨g.toTraces, h.good⟩
  refine ((Established.entry e).and
    (h.small ((1/10)^1000) (pow_pos (by norm_num) _))).mp ?_
  intro _ s g a
  obtain ⟨t, p, f⟩ := likely_here ⟨g.traces, g.ticks⟩ a.1
  exact ⟨t, by simpa [map_ofNat] using a.2, p, f⟩

end Dry

end

end Forecast
end

/-!
# The launch calibration achieves the estimates with margin
-/

section
namespace Tune

open ZoomCalc AxK Wave Wave.Pr Screen Weave Launch G.Forecast
open scoped Matrix FastAdd

variable [Request] [Design] [Block]

-- Shared context for the construction.

set_option linter.unusedSectionVars false
variable [AxK.Theory] [ArcTheory] [ElemTheory] [IntegrationTheory]
  [Aurora] [Beacon] [Voice] [Loom] [Dress] [Seat]
  [Tide.GaugeTheory] [Aurora.Sound] [Aurora.OK] [Voice.OK]
  [Lens] [DressBasic] [Wire] [WireCore]

variable [Shade] [Spoke] [GenericAPI.SizeTheory] [TransferTheory] [FilterTheory]
attribute [local instance] aria

variable [Tor.Actual] [Orb.Chart] [Tor.Actual.OK]

attribute [local instance] nest

lemma clocks_tight : tight clocks :=
  have t {p} {x : K} (h : Price p x) (l : 100 < p) : |x| < cushion^10 :=
    ((h.high l).abs_lt cushion_pow.low).trans_le (abs_of_pos (pow_pos (mon_pos _) _)).le
  have v {p} {x : K} (h : Price p x) (l : 100 < p) : x < cushion^10 :=
    (le_abs_self x).trans_lt (t h l)
  have w {p q} {x y : K} (h : Price p x) (f : ExactPrice q y) (yp : 0 < y) (l : q + 100 < p) :
      x < y * cushion^10 :=
    (le_abs_self x).trans_lt (((h.high l).abs_lt (f.mul cushion_pow).low).trans_le
      (abs_of_pos (mul_pos yp (pow_pos (mon_pos _) _))).le)
  ⟨t mass_price (by eprice []),
   v pitch_ex.price (by eprice []),
   v sZ_ex.price (by eprice []),
   w size_ex.price pitch_ex pitch_pos (by eprice []),
   w gap_ex.price sZ_ex sZ_pos (by eprice []),
   v (Price.mon hall) (by eprice []),
   t Voice.OK.chart_and_metric.yaw pre_big,
   t Voice.OK.chart_and_metric.spin pre_big,
   t Voice.OK.chart_and_metric.lam pre_big,
   t Voice.OK.chart_and_metric.rate pre_big⟩

namespace Nominal

lemma dry : Dry seed where
  good := clocks_good
  tight := clocks_tight
  slack := (Price.mon 10).high (by karith)
  poised := poised
  fair := fair
  score := score
  angular i a h g v o m j := by
    rw [Pencil.angular, difZ_congr (out_germ i h)]
    exact tiny_abs (((platform h).boarding g i).angular m ((dotProduct_comm ..).trans o) j)
      loud_smaller
  pilot := by
    obtain ⟨C, c⟩ := tempo_gap
    refine ⟨_, Aurora.OK.pilot, fun x h => ?_, C, fun x h => ?_⟩
    · have p : mon (s 245) ≤ cushion := (le_abs_self _).trans
        (abs_small (Price.mon (s 245)) (ExactPrice.mon 10) (mon_pos _).le (by eprice []))
      exact ((Hold.air h).mono (div_le_div_of_nonneg_right p (sq_nonneg _))).ann
    · exact ((c x (platform h)).congr
        ((suit_germ h).symm.sub (.refl _ Voice.station))).ann

lemma dry_cast (charge ink pot) : Dry (Nest.stoke charge ink pot).seed :=
  ⟨dry.good, dry.tight, dry.slack, dry.poised, dry.fair, dry.score, dry.angular, dry.pilot⟩

lemma dry_minted [Foundry] [Foundry.Minted] : Dry Foundry.model.seed := by
  rw [Foundry.Minted.eq_stoke]
  exact dry_cast ..

end Nominal

/-! ## Envelope delivery -/

variable [Foundry] [Foundry.Minted] [GenericTheory] [SpoolTheory] [AFTheory]

theorem archSea : Foundry.ArchSea where
  likely := Nominal.dry_minted.likely
  repair := Repair.established Nominal.dry_minted.likely
  small := Nominal.dry_minted.small
  air :=
    let ⟨C, h, f⟩ := Nominal.dry_minted.air
    ⟨C, h, fun η hp _ g => f η hp _ ⟨g.toTraces, Nominal.dry_minted.good⟩⟩

end Tune
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Tune.archSea

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
