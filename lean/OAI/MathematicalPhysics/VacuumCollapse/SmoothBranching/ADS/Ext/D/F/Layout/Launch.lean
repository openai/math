module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Layout.Bench
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Layout.Pencil
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

/-!
# Aiming a D beam

Solve the null eikonal equation near a parabolic ray from
a polynomial initial phase at meeting angle. Do this by
finding, point by point, a plane-wave launch (Bench) for
which momenta already agree at initial depth.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Layout

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped DPrice

open ZoomCalc T.Glide Set RoadRates
open scoped Matrix

variable [Zoom] {n : ℕ}

namespace Pencil

def force (B : Poly n) (x : K) : K :=
  ∑ i, B i * (i.val * x ^ (i.val - 1))

theorem force_zero (x : K) : force (0 : Poly n) x = 0 := by simp [force]

theorem force_price {p} {B : Poly n} {x} (b : Price p B) (h : Price 0 x) :
    Price p (force B x) :=
  Price.sum fun i _ =>
    ((b i).mul ((Price.natCast i.val).mul (h.pow _))).mono (by simp)

theorem dif_val {A : Type} [Add A] [SMul K A] {B : A → Poly n} {x a v dx dB}
    (hb : HasDifZ B a v dB) (hx : HasDifZ x a v dx) :
    HasDifZ (fun z => val (B z) (x z)) a v
      (val dB (x a) + force (B a) (x a) * dx) := by
  rw [val, force, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine .sum fun i _ => ((hb.apply i).mul (hx.pow _)).congr_value ?_
  ring

theorem hol_force {A : Type} [Arcs A] {S} {B : A → Poly n} {x}
    (b : Hol B S) (h : Hol x S) :
    Hol (fun z => force (B z) (x z)) S :=
  Hol.sum fun i _ => (b.apply i).mul ((Hol.const _).mul (h.pow _))

theorem lift_force {A R : Type} [Reps A R] {S} {B : A → Poly n} {x}
    (b : LiftsOn B S) (h : LiftsOn x S) :
    LiftsOn (fun z => force (B z) (x z)) S :=
  LiftsOn.sum fun i _ => (b.apply i).mul ((LiftsOn.const _).mul (h.pow _))

end Pencil

theorem hol_slice {A B C : Type} [Arcs A] [Arcs B] [Arcs C]
    (f : A → B → C) {S T} (h : Hol (fun z => f z.1 z.2) (S ×ˢ T))
    {x} (hx : x ∈ S) : Hol (f x) T :=
  h.comp ((Hol.const x).pair Hol.id) (fun _ hy => ⟨hx,hy⟩)

variable [Request] [Design] [Forecast]
open Geo (MeridianTheory Short)
open Pencil

/-- Aiming template. -/
structure Launch (c : Chance) where
  d : Bench c
  u : K

variable {c : Chance}
local notation "δ" => c.dSlope

theorem rate (c : Chance) : 0 < c.ω := by eprice [c.y.pos]

abbrev travel (c : Chance) := 0.134 * c.ω
abbrev drift (c : Chance) := 0.401 * c.ω
abbrev deep (c : Chance) := 2 * c.dWidth
abbrev chirp (c : Chance) := 0.19 * c.ω
abbrev correction (c : Chance) := 0.385 * c.ω

abbrev normDepth (c : Chance) (x : K) := x * (c.dSlope^2)⁻¹

def tweak (c : Chance) (B : Poly n) (r : K) :=
  c.dSlope * force B (normDepth c r)

open Bench (cost)

local macro "fee" : tactic => `(tactic| eprice [c.y.pos])

theorem travel_gt : cost c < travel c := by fee

theorem normDepth_price {r} (h : Price (deep c) r) :
    Price 0 (normDepth c r) := by
  dprice c.y.pos [h]

theorem tweak_price {B : Poly n} {r} (b : Price (chirp c) B) (hr : Price (deep c) r) :
    Price (c.dWidth + chirp c) (tweak c B r) :=
  (by dprice c.y.pos [] : Price c.dWidth δ).mul (force_price b (normDepth_price hr))

theorem tweak_high {B : Poly n} {r} (b : Price (chirp c) B) (hr : Price (deep c) r) :
    High (correction c) (tweak c B r) :=
  (tweak_price b hr).high (by fee)

namespace Launch

variable (l : Launch c)

structure Good : Prop extends l.d.Tangent where
  curve : |l.d.k - 1| ≤ 0.01
  price_u : Price 0 l.u

/-- Turning-angle offset. -/
def turn (y : K) := δ*l.u + y

/-- Turning depth, relative to seat. -/
def top := l.d.k*(δ*l.u)^2/2

/-- Depth discrepancy from the parabola. -/
def E (z : Plane) := z.1 + (l.d.k * (δ*l.u*z.2 + z.2^2 * 2⁻¹))

/-- Initial plane-wave tilt. -/
def q := -(δ*l.u*l.d.k) / l.d.A

def arg (z : Plane) (e : K) : Bench.Arg := ((l.q+e,z.1),z.2)

def Zone (z : Plane) : Prop := Price (travel c) z.2 ∧ Price (deep c) (l.E z)

abbrev Job (n) := Poly n × Plane
abbrev jobs (n) : Set (Job n) :=
  {B | Price (chirp c) B} ×ˢ {z | l.Zone z}

def next (job : Job n) (e : K) : K := tweak c job.1 (l.d.R (l.arg job.2 e))

def fix (job : Job n) : K := fixedZ (l.next job) (pool (correction c))
def aim (job : Job n) := l.arg job.2 (l.fix job)
def R (job : Job n) := l.d.R (l.aim job)
def P (job : Job n) := l.d.P (l.aim job)

/-- Phase with the linear time term omitted. -/
def G (job : Job n) :=
  l.d.G (l.aim job) - l.fix job * l.R job +
  δ^3 * val job.1 (normDepth c (l.R job))

def X (job : Job n) :=
  l.d.X (l.arg job.2 (tweak c job.1 job.2.1))

def slope (l : Launch c) (j : Job n) :=
  l.d.n (l.aim j) 2 / l.d.n (l.aim j) 3

theorem E_top (z) : l.E z = z.1-l.top+l.d.k*(l.turn z.2)^2/2 := by
  unfold E top turn; ring

theorem E_hol {S} : Hol l.E S :=
  Hol.id.fst.add ((Hol.const _).mul
    (((Hol.const _).mul Hol.id.snd).add ((Hol.id.snd.pow 2).mul (.const _))))

theorem hol_arg {A : Type} [Arcs A] {S : Set A} {z e} (hz : Hol z S) (he : Hol e S) :
    Hol (fun a => l.arg (z a) (e a)) S :=
  (((Hol.const _).add he).pair hz.fst).pair hz.snd

namespace Good
variable {l} (h : l.Good)
include h

theorem k : ExactPrice 0 l.d.k := by
  have s := abs_le.mp h.curve
  refine ⟨Price.of_abs_le (b := 2) (by zprice []) ?_,
    Low.of_abs_le (a := 1/2) (by zprice []) ?_⟩
  all_goals
    rw [abs_of_pos (by linarith only [s]),abs_of_pos (by linarith only [s])]
    linarith only [s]

theorem turn_price {y} (hy : Price (travel c) y) : Price (travel c) (l.turn y) := by
  unfold turn; dprice c.y.pos [hy,h.price_u]

theorem top_price : Price (deep c) l.top := by
  unfold top; dprice c.y.pos [h.k,h.price_u]

theorem zone_depth {z} (hz : l.Zone z) : Price (2*travel c) z.1 := by
  dprice c.y.pos [hz.2, l.E_top z, h.top_price, h.k, h.turn_price hz.1]

theorem stability {z z'} (hz : l.Zone z) (e : Price (deep c) (z'-z)) : l.Zone z' := by
  have f : Price (deep c) (z'.2-z.2) := e.2
  refine ⟨by dprice c.y.pos [hz.1,f], ?_⟩
  have a : Price (deep c) (l.E z'-l.E z) := by
    unfold E
    dprice c.y.pos [show Price (deep c) (z'.1-z.1) from e.1,hz.1,f,h.k,h.price_u]
  simpa only [sub_add_cancel] using a.add hz.2

theorem jobs_disc {j} (hj : j ∈ l.jobs n) :
    disc (deep c) j ⊆ l.jobs n := by
  intro j' hj'
  have e := (mem_disc.mp hj').price
  refine ⟨?_, h.stability hj.2 e.2⟩
  rw [mem_ofPred, ← sub_add_cancel j'.1 j.1]
  exact (e.1.mono (by fee)).add hj.1

theorem at_job {A : Type} [Arcs A] {f : Job n → A} (hf : Hol f (l.jobs n)) {j} (hj : j ∈ l.jobs n) :
    HolAt f j := ⟨_, hf.mono (h.jobs_disc hj)⟩

variable [MeridianTheory]

theorem q_price : Price c.dWidth l.q := by
  unfold q
  dprice c.y.pos [h.price_u,h.k,h.A_exact]

theorem rotate : l.d.A*l.q = -(δ*l.u*l.d.k) :=
  mul_div_cancel₀ _ h.A_exact.low.ne_zero

variable {e : K} (he : High (correction c) e)
include he

theorem tilt : Price (travel c) (l.q+e) := by
  dprice c.y.pos [h.q_price,he]

theorem arg_price {z} (hz : l.Zone z) : Price (travel c) (l.arg z e) :=
  ((h.tilt he).pair ((h.zone_depth hz).mono (by fee))).pair hz.1

theorem target {z} (hy : Price (travel c) z.2) :
    Price (drift c) (z.1 - l.d.deltaX (l.q+e) z.2 - l.E z) := by
  rw [Bench.deltaX,mul_add,h.rotate]
  convert show Price (drift c) (-(l.d.A*e*z.2)) by dprice c.y.pos [he,h.A_exact,hy] using 1
  unfold E; ring

variable [ArcTheory] [Short]

theorem residual {z} (hz : l.Zone z) :
    Price (drift c) (l.d.R (l.arg z e) - l.E z) :=
  .sub_trans ((h.R_error travel_gt (h.tilt he) hz.1
    ((h.zone_depth hz).mono (by fee))).mono (by fee)) (h.target he hz.1)

theorem cost_R {z} (hz : l.Zone z) : Price (deep c) (l.d.R (l.arg z e)) := by
  dprice c.y.pos [h.residual he hz,hz.2]

omit he

theorem hol_next :
    Hol (fun z => l.next z.1 z.2) (l.jobs n ×ˢ pool (correction c)) :=
  (Hol.const _).mul (hol_force Hol.id.fst.fst
    ((h.R_hol.comp (l.hol_arg Hol.id.fst.snd Hol.id.snd) (fun _ hz =>
      (h.arg_price hz.2 hz.1.2).high travel_gt)).mul (.const _)))

variable {j : Job n} (hj : j ∈ l.jobs n)
include hj

theorem basin : BasinZ (l.next j) (pool (correction c)) := by
  rw [pool_eq]
  refine .of_hol ?_ ?_ (show correction c < c.dWidth + chirp c by fee)
  · rw [← pool_eq]
    exact hol_slice l.next h.hol_next hj
  · rw [← pool_eq]
    exact fun e he => by rw [sub_zero]; exact tweak_price hj.1 (h.cost_R he hj.2)

theorem fix_mem : High (correction c) (l.fix j) := (h.basin hj).mem

theorem fixed : tweak c j.1 (l.R j) = l.fix j := (h.basin hj).fixed

theorem aim_price : Price (travel c) (l.aim j) :=
  h.arg_price (h.fix_mem hj) hj.2

theorem firing : High (cost c) (l.aim j) :=
  (h.aim_price hj).high travel_gt

theorem discrepancy : Price (drift c) (l.R j - l.E j.2) :=
  h.residual (h.fix_mem hj) hj.2

theorem intercept : Price (deep c) (l.R j) :=
  h.cost_R (h.fix_mem hj) hj.2

omit hj

theorem hol_fix : Hol l.fix (l.jobs n) :=
  hol_fixedZ_prod (fun _ => h.basin) h.hol_next

theorem hol_aim : Hol l.aim (l.jobs n) :=
  l.hol_arg Hol.id.snd h.hol_fix

theorem hol_P : Hol l.P (l.jobs n) :=
  h.P_hol.comp h.hol_aim (fun _ => h.firing)

theorem hol_R : Hol l.R (l.jobs n) :=
  h.R_hol.comp h.hol_aim (fun _ => h.firing)

theorem hol_G : Hol l.G (l.jobs n) :=
  ((h.G_hol.comp h.hol_aim (fun _ => h.firing)).sub
    (h.hol_fix.mul h.hol_R)).add
    ((Hol.const _).mul (hol_val Hol.id.fst (h.hol_R.mul (.const _))))

include hj

theorem jet (v) :
    HasDifZ l.G j v
      (l.P j 2 * v.2.1 + l.P j 3 * v.2.2 + δ^3 * val v.1 (normDepth c (l.R j))) := by
  have pr := HasDifZ.id (x := j) (v := v)
  have dr := (h.at_job h.hol_R hj).hasDifZ v
  have dc := (h.at_job h.hol_fix hj).hasDifZ v
  have da : HasDifZ l.aim j v ((difZ l.fix j v,v.2.1),v.2.2) :=
    ((((HasDifZ.const _).add dc).congr_value (zero_add _)).pair pr.snd.fst).pair pr.snd.snd
  have g := da.comp (pool_at h.G_hol (h.firing hj))
  rw [h.dG (h.firing hj)] at g
  refine ((g.sub (dc.mul dr)).add ((HasDifZ.const _).mul
    (dif_val pr.fst (dr.mul (.const _))))).congr_value ?_
  rw [← h.fixed hj]
  unfold tweak normDepth P R
  have : δ ≠ 0 := (mon_pos _).ne'
  dsimp only
  field_simp
  ring

/-- Despite nonlinear aiming, the momentum derivatives (Hessian
in position variables) are cheap. -/
theorem hessian {v} (hv : Price 0 v) :
    Price (-0.02 * c.ω) (difZ l.P j v) := by
  have dj := ((h.at_job h.hol_P hj).hasDifZ v).sub (.const (l.P j))
  rw [sub_zero] at dj
  rw [← dj.difZ]
  suffices ∀ j' ∈ disc (deep c) j,
      Price (0+correction c-cost c) (l.P j' - l.P j) from
    ((((h.hol_P.mono (h.jobs_disc hj)).sub (.const _)).price_difZ_disc
      this mem_disc_self hv)).mono (by fee)
  intro j' he
  have hj' := h.jobs_disc hj he
  have z : Price (correction c) (l.aim j' - l.aim j) := by
    have gap := (mem_disc.mp he).price
    exact ⟨⟨by
      change Price _ (l.q+l.fix j' - (l.q+l.fix j))
      rw [add_sub_add_left_eq_sub]
      exact (h.fix_mem hj').price.sub (h.fix_mem hj).price,
      gap.2.1.mono (by fee)⟩,gap.2.2.mono (by fee)⟩
  unfold P
  exact pool_gap h.P_hol (fun _ => h.P_price) (h.firing hj') (h.firing hj) z

theorem X_R : l.X (j.1,l.R j,j.2.2) = j.2.1 := by
  rw [X]; dsimp only; rw [h.fixed hj]
  exact h.X_shot (h.firing hj)

theorem X_vel :
    HasDifZ (fun y => l.X (j.1,l.R j,y)) j.2.2 1
      (slope l j) := by
  simp only [X,h.fixed hj]
  have a := h.X_diff (h.shot_high (h.firing hj))
  exact a

theorem paraxial :
    Price (0.26 * c.ω) (slope l j + l.d.k * l.turn j.2.2) := by
  have err : Price (0.26 * c.ω)
      (slope l j - (l.d.A * (l.q+l.fix j) - l.d.k*j.2.2)) :=
    (h.V_error (by fee) (h.tilt (h.fix_mem hj)) ((h.intercept hj).mono (by fee)) hj.2.1).mono
      (by fee)
  rw [mul_add,h.rotate] at err
  have d : Price (0.26 * c.ω) (l.d.A*l.fix j) := by
    dprice c.y.pos [h.A_exact,h.fix_mem hj]
  convert err.add d using 1
  unfold turn; ring

omit hj

theorem G_base {z} (hz : l.Zone z) :
    l.G ((0 : Poly n),z) = l.d.G ((l.q,z.1),z.2) := by
  have e := h.fixed (show ((0 : Poly n),z) ∈ l.jobs n from ⟨show Price _ (0:Poly n) from Price.zero,hz⟩)
  simp only [tweak,force_zero,mul_zero] at e
  simp [G,aim,arg,← e,val_zero]

end Good

abbrev shots (c : Chance) (n) : Set (Job n) :=
  {B | Price (chirp c) B} ×ˢ {r | Price (deep c) r} ×ˢ {y | Price (travel c) y}

namespace Good
variable {l} (h : l.Good) [MeridianTheory] [ArcTheory] [Short]
    {j} (hj : j ∈ shots c n)
include h hj

theorem shot_err : Price (drift c) (l.E (l.X j,j.2.2) - j.2.1) := by
  have hr : Price (deep c) j.2.1 := hj.2.1
  have he := tweak_high hj.1 hr
  have a := h.X_error travel_gt (h.tilt he) hj.2.2 (hr.mono (by fee))
  have b := h.target he (z := (l.X j,j.2.2)) hj.2.2
  convert Price.sub (a.mono (by fee)) b using 1
  unfold X arg; dsimp only; ring

theorem shot_job : (j.1,l.X j,j.2.2) ∈ l.jobs n := by
  refine ⟨hj.1,hj.2.2,?_⟩
  dsimp only
  dprice c.y.pos [h.shot_err hj,show Price (deep c) j.2.1 from hj.2.1]

theorem R_X : l.R (j.1,l.X j,j.2.2) = j.2.1 := by
  have hr : Price (deep c) j.2.1 := hj.2.1
  have he := tweak_high hj.1 hr
  have m := h.shot_job hj
  have u := h.R_eq ((h.arg_price he m.2).high travel_gt) (hr.high (by fee)) rfl
  have f : l.fix (j.1,l.X j,j.2.2) = tweak c j.1 j.2.1 :=
    (h.basin m).eq he (by rw [next,u])
  rw [R,aim,f,u]

omit [ArcTheory] [Short] in
theorem shot_arg : High (Bench.b c) (l.arg j.2 (tweak c j.1 j.2.1)) :=
  let hr : Price (deep c) j.2.1 := hj.2.1
  (((h.tilt (tweak_high hj.1 hr)).pair (hr.mono (by fee))).pair hj.2.2).high (by fee)

omit hj

theorem hol_X : Hol l.X (shots c n) := by
  have g := h.X_hol.comp
    (l.hol_arg Hol.id.snd ((Hol.const δ).mul (hol_force Hol.id.fst
      (Hol.id.snd.fst.mul (.const ((δ^2)⁻¹))))))
    (fun _ => h.shot_arg (n := n))
  exact g

end Good

/-! ## Liftable families -/

variable {I T J V : Type} [Reps I T] [Reps J V]

structure Family (S : Set I) (L : I → Launch c) : Prop where
  frame : Bench.Family S (fun i => (L i).d)
  good : ∀ i ∈ S, (L i).Good
  u : LiftsOn (fun i => (L i).u) S

namespace Family
variable {S : Set I} {L : I → Launch c} (F : Family S L)
include F

theorem reindex {S' : Set J} {p} (hp : LiftsOn p S') (m : MapsTo p S' S) :
    Family S' (L ∘ p) :=
  ⟨F.frame.reindex hp m,fun _ h => F.good _ (m h),F.u.comp hp m⟩

theorem turn {y} (hy : LiftsOn y S) :
    LiftsOn (fun i => (L i).turn (y i)) S :=
  ((LiftsOn.const δ).mul F.u).add hy

variable [MeridianTheory] [Short] [ArcTheory] [GenericTheory] [TransferTheory] [FilterTheory]

theorem top : LiftsOn (fun i => (L i).top) S :=
  (F.frame.k.mul (((LiftsOn.const δ).mul F.u).pow 2)).div (.const _) (fun _ _ => by norm_num)

theorem E {z} (hz : LiftsOn z S) :
    LiftsOn (fun i => (L i).E (z i)) S :=
  hz.fst.add (F.frame.k.mul ((((LiftsOn.const δ).mul F.u).mul hz.snd).add
    ((hz.snd.pow 2).mul (.const _))))

theorem q : LiftsOn (fun i => (L i).q) S :=
  (((LiftsOn.const δ).mul F.u).mul F.frame.k).neg.div F.frame.A
    (fun i hi => (F.good i hi).A_exact.low.ne_zero)

theorem arg {z e} (hz : LiftsOn z S) (he : LiftsOn e S) :
    LiftsOn (fun i => (L i).arg (z i) (e i)) S :=
  ((F.q.add he).pair hz.fst).pair hz.snd

theorem X {j} (l : LiftsOn j S) (m : MapsTo j S (shots c n)) :
    LiftsOn (fun i => (L i).X (j i)) S :=
  F.frame.X (F.arg l.snd
    ((LiftsOn.const δ).mul (lift_force l.fst (l.snd.fst.mul (.const _)))))
    (fun i hi => (F.good i hi).shot_arg (m hi))

variable {j} (lj : LiftsOn j S) (m : ∀ i ∈ S, j i ∈ (L i).jobs n)
include lj m

theorem next {e} (le : LiftsOn e S) (me : MapsTo e S (pool (correction c))) :
    LiftsOn (fun i => (L i).next (j i) (e i)) S :=
  (LiftsOn.const δ).mul (lift_force lj.fst
    ((F.frame.R (F.arg lj.snd le)
      (fun i hi => ((F.good i hi).arg_price (me hi) (m i hi).2).high travel_gt)).mul (.const _)))

theorem fix : LiftsOn (fun i => (L i).fix (j i)) S := by
  have b := fun i hi => (F.good i hi).basin (m i hi)
  unfold Launch.fix
  rw [pool_eq] at b ⊢
  refine BasinZ.lifts_fixedZ b (.const _) ?_
  rw [← pool_eq]
  exact (F.reindex LiftsOn.id.fst (fun _ h => h.1)).next
    (lj.comp LiftsOn.id.fst (fun _ h => h.1)) (fun _ h => m _ h.1)
    LiftsOn.id.snd (fun _ h => h.2)

theorem aim : LiftsOn (fun i => (L i).aim (j i)) S :=
  F.arg lj.snd (F.fix lj m)

theorem R : LiftsOn (fun i => (L i).R (j i)) S :=
  F.frame.R (F.aim lj m) (fun i hi => (F.good i hi).firing (m i hi))

theorem G : LiftsOn (fun i => (L i).G (j i)) S :=
  ((F.frame.G (F.aim lj m) (fun i hi => (F.good i hi).firing (m i hi))).sub
    ((F.fix lj m).mul (F.R lj m))).add
    ((LiftsOn.const _).mul (lift_val lj.fst ((F.R lj m).mul (.const _))))

end Family
end Launch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Layout
