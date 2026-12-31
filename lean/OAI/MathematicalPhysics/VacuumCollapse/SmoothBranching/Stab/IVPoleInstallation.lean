module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.LaserDualCommerce
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.SeamLoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Rough
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Projector
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabLaserFootlights
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Light
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.GlobalK.IVPoleFeed
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.StabLaserSolverDual
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Installing the actuator route at the corrected station

See Hm5. We obtain rough solve from the active theater; in particular,
the dark capability on the bordered part of the pinning region lets us
construct vouchers there. This is after `FixM` correction; we extract
sharp estimates from its certificates to recover regularity.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped RealArith Ultra.Grow Ultra.UPar

/-!
## Enforcing an approximate laser answer

Use with gain putting the test on pin. Strictly, we use the
`Notice`-form of the answer and a `Deal` for the intended controls.
We make the seam and increment equations exact at a slightly changed
venue; the dual test for this is an input, ultimately also obtained
from laser answers. We preserve comparisons through the wedge.

* The seam fault for an approximate hit is negligible through the
  wedge, as in the voucher argument.
* The exterior replay inverse therefore brings it down to negligible
  everywhere, leaving our data intact through the wedge.
* On this much smaller fault we can use the rough solver.
-/

section
namespace Laser.Dual.Theater
open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Laser
  Stabilization.Branching.Stab.Laser.Dual Stabilization.Branching.Stab.Laser.Dual.Theater

open SmoothBranching.Ultra Stabilization.Branching.Ultra Stabilization.Branching.Stab.Laser.Solving SmoothBranching.Ground Stabilization.Branching.Ground Set
open scoped FastInstances Weyl.Fast

variable {e : Cal.Env} {N : Theater e}
local notation "pp" => pulse.poly

open SmoothBranching.Wedge Stabilization.Branching.Wedge Stabilization.Branching.Stab.Life

local notation "venue" => Solving.hall

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Solving.pitch_accel
    {P : ℝ} {z} {q : SignalPair} (h : Cx.Twist P z q) :
    Solving.Pitch P z (Cx.map Drive.accel q) := by
  intro n
  apply Cx.ext
  intro w
  change Drive.shift P n (Drive.accel (q w)) = Drive.accel (q (w * z^n))
  rw [Drive.shift_accel, ← zsmul_eq_mul]
  exact congrArg _ (funext (h.zsmul n w))

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.GlobalK.Request.Spun.price [RegAPI]
    {P : ℝ} {z} {q : Hy SignalPair} (h : GlobalK.Request.Spun P z q)
    (pos : 0 < P) {θ : Turf} {j R : ℝ} :
    Cx.map Drive.accel q ≲g[pp, (venue θ P j R).cx] 1 := by
  have test (w : Hy ℂ) (hw : ‖w‖ ≲ 1) :
      Drive.accel (q w) ≲g[pp, venue θ P j R] 1 :=
    (h.drum hw (show -P < 2*P by rarith [pos])).map (.of_forall fun _ => volume_accel)
  exact cx_bound volume_valid (test _ (.const _)) (test _ (.const _))

lemma den_px : ‖(denomination : ℂ)‖ ≐[pp] 1 := by
  simp only [Complex.norm_real, Real.norm_eq_abs, denomination]
  ugrow [pulse.a_poly]

variable [Cusp.Engine] [Tracks]

lemma fr (g : N.Backstage) : N.poly = pp :=
  congrArg (fun f => f.poly) g.freq

structure Loan (N : Theater e) (S : Hy (Cx (Song e.θ)))
    (F : Hy (Cx Drive)) (Y : Hy (Booth e.θ)) : Prop where
  note (w : Hy ℂ) (hw : ‖w‖ ≲ 1) : N.Note (F w) (Y w) (Y (w * N.z)) 0
  writ (w : Hy ℂ) (hw : ‖w‖ ≲ 1) : N.Writ (S w) (F w) (Y w) (Y (w * N.z)) 0
  pitch : Ev (Solving.Pitch N.P N.z F)
  price : F ≲g[pp, (venue e.θ N.P e.θ.high N.venue).cx] 1

variable {S : Hy (Cx (Song e.θ))} {F : Hy (Cx Drive)} {Y : Hy (Booth e.θ)}

variable [MoldAPI] [LifeAPI] [LicenseStackAPI] [LawAPI] [StateAPI]

lemma Loan.restore (h : N.Loan S F Y) (g : N.Backstage) (e' : N.Reimbursement) :
    ∃ x : Hy (Booth e.θ), x ≲g[pp, stall e.θ e.θ.high] 1 ∧
      Ev (∀ w, Life.Blank N.wedge 0 (Y w - x w)) ∧
      N.τ.fault N.z x F ≺₀g[pp, stall e.θ e.θ.high] 1 := by
  have hi : e.θ.high < wage e.θ := by unfold wage Turf.high; rarith
  have large : 100 ≤ e.θ.high := by unfold Turf.high; upar at g.valid.tower
  let f : Hy (Booth e.θ) := N.τ.fault N.z Y F
  have tr (w : Hy ℂ) (hw : ‖w‖ ≲ 1) :
      ∃ n : Hy (State e.θ), Ev (Life.Blank N.wedge 0 (f w - n)) ∧
        N.High (f w - n) (wage e.θ) ∧ n ≺₀g[N.poly, stGauge e.θ e.θ.high] 1 := by
    obtain ⟨a, k⟩ := (h.note w hw).leaked g
    obtain ⟨n, b, c, d⟩ := g.trim_wedge large hi a
      (Hush.at_mark (n := 1) g.toStage (by simpa [mark]))
    exact ⟨n, b, a.sub c, d⟩
  obtain ⟨a, ba, ha, da⟩ := tr 1 (.const _)
  obtain ⟨b, bb, hb, db⟩ := tr (-Complex.I) (.const _)
  let z : Hy (Booth e.θ) := Cx.pair (f.re - a) (f.im - b)
  have hz : N.Tall z (wage e.θ) := stV.cx_pair ha hb
  have blank : Ev (∀ w, Life.Blank N.wedge 0 (z w)) := by
    filter_upwards [ba, bb] with i ba bb w
    rw [show z = Cx.pair _ _ from rfl, Cx.pair_apply, sub_eq_add_neg, ← neg_smul]
    exact (ba.smul _).add (bb.smul _)
  obtain ⟨y, hy, bl, eqn⟩ := e' hz blank
  have top : N.Tall Y (wage e.θ) :=
    cx_bound st_valid (h.note _ (.const (‖(1 : ℂ)‖))).initial (h.note (-Complex.I) (.const _)).initial
  rw [← fr g]
  refine ⟨Y-y, stallV.sub (top.down hi.le) hy, ?_, ?_⟩
  · simpa only [Cx.sub_apply, sub_sub_cancel]
  refine (stV.cx_pair da db).congr ?_
  filter_upwards [eqn] with i e
  have k : N.τ.fault N.z (Y-y) F = f-z := by
    unfold f Take.fault
    rw [← e, smul_sub, map_sub]; abel
  rw [k]
  apply Cx.ext
  intro w
  rw [Cx.pair_apply, Cx.sub_apply, show z = Cx.pair _ _ from rfl, Cx.pair_apply,
    Cx.formula f, smul_sub, smul_sub]
  abel

omit [MoldAPI] [LifeAPI] [LicenseStackAPI] [LawAPI] [StateAPI] in
lemma Whisper.move {s u v : Hy (Song e.θ)} (g : N.Backstage) (h : N.Whisper (s-u))
    (k : v.body - u.body ≺₀g[pp, Body.volume e.θ N.interval] 1) :
    N.Whisper (s-v) := by
  obtain ⟨a, ha, ka⟩ := k
  constructor
  · intro x hx ht
    have c := h.value x hx ht
    rw [fr g] at c ⊢
    refine strict (GRel.pre (.of_le (.of_forall (norm_nonneg _)) ?_) (GRel.add c.little ka))
    filter_upwards [ha, ht] with i h ht
    rw [← sub_sub_sub_cancel_right s v u]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (Iso_eval h.1 ht _))
  · intro t ht
    have c := h.slot t ht
    rw [fr g] at c ⊢
    refine strict (GRel.pre (.of_le (.of_forall (norm_nonneg _)) ?_) (GRel.add c.little ka))
    filter_upwards [ha, ht] with i h ht
    rw [← sub_sub_sub_cancel_right s v u]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (Gauge.cube_apply h.2 ht))

variable {t : Hy (Take e.θ)}
local notation "web" => venue e.θ N.P e.θ.mid N.venue

omit [LifeAPI] in
lemma Loan.compare (h : N.Loan S F Y) (g : N.Backstage)
    (k : Matinee N.P N.venue N.τ t)
    {w : Hy ℂ} (hw : ‖w‖ ≲ 1)
    {x : Hy (State e.θ)} (hx : x ≲g[pp, stGauge e.θ e.θ.mid] 1)
    (blank : Ev (Life.Blank N.wedge 0 (Y w - x)))
    {v : Hy (Song e.θ)} (hv : Ev (t.Plays v))
    (hd' : v.drive - F w ≺₀g[pp, web] 1)
    (hx' : t.slice 0 v - x ≺₀g[pp, stGauge e.θ e.θ.mid] 1) :
    N.Whisper (S w - v) := by
  have j := (range k.new.valid).mid
  have mw : e.θ.mid ≤ wage e.θ := by unfold Turf.mid wage; rarith
  obtain ⟨u, hu, d, y⟩ := g.priced.ivp (fb := true) g.pos (.of_forall .zero)
    j ((h.note _ hw).cost.down mw) (x := x) (by rw [← fr g] at hx; exact hx)
  have hush := Hush.of_blank blank
  refine ((h.writ w hw).compare g hu d (hush.congr (y.mono fun y => by rw [y]))).2.move g ?_
  have hd := hall_down h.price (show e.θ.mid ≤ e.θ.high by unfold Turf.mid Turf.high; rarith)
  obtain ⟨a, ha, ca⟩ := common hallV stV (cx_test hd w (pulse.poly.of_bound hw)) hx
  obtain ⟨b, hb, cb⟩ := common hallV stV hd' hx'

  have hr := add_pos k.pos zero_lt_one
  obtain ⟨M, hM, hm⟩ := k.new.desk (fb := true) g.pos (.of_forall .zero) j hr
  obtain ⟨ε, hε, he⟩ := k.close.rub (fb := true) g.pos (.of_forall .zero) (.of_forall .zero) j hr
  refine ⟨M*b + ε*a, ?_, ?_⟩
  · have le : N.P ≤ 2*N.P := by rarith [g.pos]
    filter_upwards [k.new.venue, k.old.period, k.new.period, hm, he, hu.flow, hv, d, y, ha, hb]
      with i ht es et hm he hu hv d y ha hb
    rw [← d, ← y] at ha hb
    exact pair_rub ht es et g.pos le hm he j k.pos hu
      (ht.restrict hv.1 (subset_univ _) .univ .zero) ha.1 ha.2 hb.1 hb.2
  · simpa only [one_mul] using GRel.add (GRel.mul_right hM cb) (GRel.mul_left hε.little ca)

variable [ThawAPI] [Solving.EmitAPI]
variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  {K : Hy (Route U)}

lemma Loan.enforce (h : N.Loan S F Y) (g : N.Backstage) (r : N.Reimbursement)
    (k : Deal N.P N.venue N.τ t N.z K) :
    ∃ (u : Hy (Cx U)) (v : Hy (Cx (Song e.θ))),
      u ≺₀g[pp, harp] 1 ∧ Ev (Rhythm t N.z v) ∧
      Ev (Cx.map Song.drive v = F + K u) ∧
      Cx.map (t.slice 0) v ≲g[pp, stall e.θ e.θ.mid] 1 ∧
      ∀ w : Hy ℂ, ‖w‖ ≲ 1 → N.Whisper (S w - v w) := by
  obtain ⟨x, hx, b, a⟩ := h.restore g r
  have v := range g.valid
  have gap : e.θ.mid+1 ≤ e.θ.high - 10 := by unfold Turf.high Turf.mid; rarith
  have hi := gap.trans (sub_le_self _ (by norm_num))
  have lo := le_add_of_nonneg_right (a := e.θ.mid) zero_le_one
  have j : Melts e.θ N.P N.z (e.θ.mid+1) :=
    ⟨⟨v.mid.1.trans lo, hi.trans v.high.2⟩, by rw [add_sub_cancel_right]; exact v.mid,
      .inl ⟨lo, e.θ.S + 50 + 1, by simp [Turf.mid]⟩⟩

  have mid := stall_down hx (lo.trans hi)
  have fault := moved_fault (d' := F) k.mat j.ok v.high gap hx h.price
    (by simp only [sub_self]; exact hallV.cx.zero) (stall_down a hi)
  obtain ⟨u, y, _, hy, d, hu, i⟩ := k.strike j h.pitch (by simpa) (hall_down h.price hi) fault
  rw [add_sub_cancel_right] at hy i
  refine ⟨u, y, hu, hy le_rfl, d,
    (stallV.add i.bound mid).congr (.of_forall (sub_add_cancel ..)), fun w hw => ?_⟩
  have c : Cx.map Song.drive y - F ≺₀g[pp, (web).cx] 1 :=
    (k.route v.mid.2 hu).congr (d.mono fun d => by rw [d, add_sub_cancel_left])
  have pw := pulse.poly.of_bound hw
  refine h.compare g k.mat hw (cx_test mid w pw) (b.mono fun b => b w)
    ((hy le_rfl).mono fun h => h.1 w) ?_ ?_
  · simpa only [one_mul] using! c.cx_apply pw
  · simpa only [one_mul] using! i.cx_apply pw

variable [Cusp.EmitAPI] [RegAPI] [Ha.StateAPI] [Ha.PanelAPI] [Cusp.LocatorAPI]
  {q : Hy SignalPair} {b : Hy (Band e.θ)} {d : Hy (Cx (Band e.θ))}

theorem Notice.enforce (h : N.Notice q 0 b d) (hp : N.pin)
    (g : N.Backstage) (r : N.Reimbursement) (k : Deal N.P N.venue N.τ t N.z K) :
    ∃ (u : Hy (Cx U)) (v : Hy (Cx (Song e.θ))),
      u ≺₀g[pp, harp] 1 ∧ Ev (Rhythm t N.z v) ∧
      Ev (Cx.map Song.drive v = (denomination : ℂ) • Cx.map Drive.accel q + K u) ∧
      Cx.map (t.slice 0) v ≲g[pp, stall e.θ e.θ.mid] 1 ∧
      ∀ w : Hy ℂ, ‖w‖ ≲ 1 → N.Whisper (N.chorus q d w - v w) := by
  have vanish : Ev (bill (N.poster (pages d)) q =
      (denomination : ℂ) • Cx.map Drive.accel q) :=
    (h.play.1 hp).mono fun e => by beta_reduce at e; rw [bill, e, zero_add]
  have m : N.Loan (N.chorus q d) (bill (N.poster (pages d)) q) (Notice.purse N q d) := by
    constructor
    · intro w hw; simpa [adjust] using h.voucher g w hw
    · intro w hw; simpa [adjust] using h.writ g hw
    · filter_upwards [vanish, h.force.twist] with i e ht
      rw [e, ← map_smul]
      exact Solving.pitch_accel (ht.smul _)
    · refine GBound.congr ?_ (vanish.mono Eq.symm)
      simpa only [one_mul] using hallV.cx_smul den_px.1 (h.force.price g.pos)
  obtain ⟨u, v, hu, hv, e, c⟩ := m.enforce g r k
  refine ⟨u, v, hu, hv, ?_, c⟩
  filter_upwards [e, vanish] with i e v
  rw [e, v]

end Laser.Dual.Theater
end

/-!
## Keeping the comparison

For the new (exact) station we have high Eulerian estimates. Use
with regularity of the low-cost response (IC and forcing levels) to
recover the target regularity.

The through-the-wedge comparison already obtained against the laser
answer on the first period is extended to all standard bounded
times. With regularity on both sides, this will allow taking
derivatives there too.
-/

section
namespace Pole
open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Pole

open SmoothBranching.Ultra Stabilization.Branching.Ultra Set SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Stab.Laser Stabilization.Branching.Stab.Laser SmoothBranching.Stab.Laser.GlobalK Stabilization.Branching.Stab.Laser.GlobalK Stabilization.Branching.Stab.Laser.Solving
open SmoothBranching.Stab.Laser.Dual Stabilization.Branching.Stab.Laser.Dual SmoothBranching.Stab.Laser.Dual.Theater Stabilization.Branching.Stab.Laser.Dual.Theater
open scoped FastInstances Weyl.Fast

variable {e : Cal.Env} {N : Theater e}
local notation "pp" => pulse.poly

/-! ### Twisted translation utilities -/

lemma to_period {t : Hy ℝ} (p : 0 < N.P) (h : t ≲ 1) :
    ∃ n : ℤ, Ev (t + n*N.P ∈ N.interval) := by
  obtain ⟨_, ht⟩ := bound_one_iff.mp h
  obtain ⟨a, ha⟩ := exists_near_of_norm_le (x := t) ht
  obtain ⟨n, ⟨b, c⟩, _⟩ := existsUnique_add_zsmul_mem_Ico p a 0
  rw [zsmul_eq_mul] at b c
  have g : Ev (t+n*N.P ∈ Ioo (-N.P) N.P) :=
    (ha.add (.const _)).open isOpen_Ioo ⟨by rarith [p,b], by simpa using c⟩
  have k : Ev (0 ≤ t+n*N.P ∨ t+n*N.P ≤ 0) := .of_forall (le_total ..)
  rcases ev_or.mp k with s|s
  · exact ⟨n, (g.and s).mono fun h => ⟨h.2, h.1.2.le⟩⟩
  · refine ⟨n+1, ?_⟩
    filter_upwards [g,s] with i h s
    push_cast; rw [add_mul, one_mul, ← add_assoc]
    constructor <;> rarith [h.1,s]

section

variable {θ : Turf} {P : ℝ} {z : ℂ}

def Spirals (P : ℝ) (z : ℂ) (s : Cx (Song θ)) : Prop :=
  Cx.Twist P z (Cx.map mainLine s) ∧
  Cx.Twist P z (Cx.map (Body.slots.comp Song.body) s)

lemma spirals {s : Cx (Song θ)} (e : Cx.map (Song.shift P 1) s = z • s) :
    Spirals P z s := by
  constructor <;> intro w t
  · have f : (s w).u (t + (↑(1:ℤ) : ℝ)*P) = (s (w*z)).u t :=
      congrArg (fun s => (s w).u t) e
    rw [Int.cast_one, one_mul] at f; exact f
  · have f : (s w).slots (t + (↑(1:ℤ) : ℝ)*P) = (s (w*z)).slots t :=
      congrArg (fun s => (s w).slots t) e
    rw [Int.cast_one, one_mul] at f; exact f

lemma Spirals.walk {s : Cx (Song θ)} (h : Spirals P z s) (ne : z ≠ 0)
    (n : ℤ) (w : ℂ) (t : ℝ) :
    (s (w / z^n)).u (t+n*P) = (s w).u t ∧
    (s (w / z^n)).slots (t+n*P) = (s w).slots t := by
  have f := And.intro (h.1.zsmul n (w / z^n) t) (h.2.zsmul n (w / z^n) t)
  rw [div_mul_cancel₀ _ (zpow_ne_zero _ ne), zsmul_eq_mul] at f
  exact f

end

variable [Cusp.Engine] [Tracks]
variable {s v : Hy (Cx (Song e.θ))} {w : Hy ℂ}

lemma turn (g : N.Stage) (hw : ‖w‖ ≲ 1) (n : ℤ) : ‖w / N.z^n‖ ≲ 1 := by
  simp only [norm_div, norm_zpow]
  simp only [div_eq_mul_inv, ← zpow_neg]
  suffices ∀ l : ℤ, ‖N.z‖ ^ l ≲ 1 by simpa only [one_mul] using hw.mul (this _)
  rintro (l|l)
  · simpa using g.z_upper.pow l
  · have h : 1 ≲ ‖N.z‖ ^ (l+1) := by simpa using g.z_ge.pow (l+1)
    simp only [zpow_negSucc]
    ugrow [h]

lemma walked (g : N.Stage)
    (sp : Ev (Spirals N.P N.z s)) (h : ∀ w : Hy ℂ, ‖w‖ ≲ 1 → N.Whisper (s w))
    (hw : ‖w‖ ≲ 1) :
    (∀ x : Hy (V 4), Ev (x ∈ N.wedge) → x 0 ≲ 1 → ‖(s w).u.uncurry x‖ ≺[N.poly] 1) ∧
    (∀ t : Hy ℝ, t ≲ 1 → ‖(s w).slots t‖ ≺[N.poly] 1) := by
  constructor
  · intro x hx ht
    obtain ⟨n, hn⟩ := to_period g.pos ht
    have e := (h _ (turn g hw n)).value (x + tx (n*N.P) 0)
      ((hx.and g.wedge_shift).mono fun h => (h.2 _ _).mpr h.1) hn
    have eq : Ev ((s (w / N.z^n)).u.uncurry (x + tx (n*N.P) 0) = (s w).u.uncurry x) := by
      filter_upwards [sp,g.z_ne] with i h ne
      unfold uncurry
      rw [sp_add, sp_tx, add_zero]
      exact congrFun (h.walk ne n w (x 0)).1 _
    ugrow [eq.mono (congrArg norm), e]

  · intro t ht
    obtain ⟨n, hn⟩ := to_period g.pos ht
    have e := (h _ (turn g hw n)).slot _ hn
    have eq := (sp.and g.z_ne).mono fun h => congrArg norm (h.1.walk h.2 n w t).2
    ugrow [eq, e]

/-- Kept here as a predicate to separate the regularity requirement. -/
def Crisp {θ : Turf} (t : Hy (Take θ)) :=
  ∀ T : ℝ, 0 < T → ∃ M : Hy ℝ, M ≲[pp] 1 ∧ Ev (t.SharpEuler 0 T 0 1 M)

variable {t : Hy (Take e.θ)} {f : Hy SignalPair}

omit [Cusp.Engine] in
lemma slab [RegAPI] [StateAPI] (p : Take.Priced pp N.P t e.θ.roof)
    (k : Crisp t) (hf : Request.Spun N.P N.z f)
    (hy : Ev (t.Fly N.z f v))
    (hx : Cx.map (t.slice 0) v ≲g[pp, stall e.θ e.θ.mid] 1)
    (hw : ‖w‖ ≲ 1) {T : ℝ} (hT : 0 < T) :
    (v w).u ≲g[pp, Iso e.θ.sound (Icc 0 T)] 1 ∧
    (v w).slots ≲g[pp, Gauge.ofNorm.cube e.θ.pitch (Icc 0 T)] 1 := by
  obtain ⟨M, m, k⟩ := k T hT
  have b := (drum_valid.evValid.both_iff Iso_valid.evValid).mpr
    ⟨hf.drum (θ := e.θ) (j := e.θ.mid) hw hT, hf.iso hw hT (e.θ.S - 200 - 0)⟩
  obtain ⟨a, ha, ka⟩ := common stV (drum_valid.both Iso_valid).evValid
    (cx_test hx w (pulse.poly.of_bound hw)) b

  have pay : M*a ≲[pp] 1 := by simpa using m.mul ka
  have claim : Ev (Iso e.θ.sound (Icc 0 T) (v w).u (M*a) ∧
      Gauge.ofNorm.cube e.θ.pitch (Icc 0 T) (v w).slots (M*a)) := by
    filter_upwards [p.venue, k, hy, ha] with i r k h ha
    have d : (v w).drive = Drive.accel (f w) := DFunLike.congr_fun h.1 w
    have eq : (v w).force = f w := congrArg Drive.force d
    have vol : volume e.θ t.P e.θ.mid (Icc 0 T) 1 ((max (0:ℕ) 1 : ℕ) * t.rates.κ) (v w).drive a := by
      rw [d]; exact volume_accel ha.2.1
    obtain ⟨u, s⟩ := k.bound (r.restrict (h.2.2 w).1 (subset_univ _) .univ .zero)
      ha.1 vol.2.1 vol.2.2 vol.1.1 (by rw [eq]; exact ha.2.2)
    exact ⟨Iso_of_le u (by unfold Turf.sound; upar at r.valid.tower), s⟩
  exact ⟨⟨_, claim.mono And.left, pay⟩, ⟨_, claim.mono And.right, pay⟩⟩

variable [RegAPI] [StateAPI]
  (g : N.Backstage)
  (p : Take.Priced pp N.P t e.θ.roof)
  (k : Crisp t) (hf : Request.Spun N.P N.z f)
  (hy : Ev (t.Fly N.z f v))
  (hx : Cx.map (t.slice 0) v ≲g[pp, stall e.θ e.θ.mid] 1)
include g p k hf hy hx

lemma kept (hw : ‖w‖ ≲ 1) (M : ℝ) :
    (v w).u ≲g[pp, Iso e.θ.sound (Icc (-M) M)] 1 ∧
    (v w).slots ≲g[pp, Gauge.ofNorm.cube e.θ.pitch (Icc (-M) M)] 1 := by
  obtain ⟨n, h⟩ := exists_int_gt (|M| / N.P)
  rw [div_lt_iff₀ g.pos] at h
  have tpos : 0 < 2 * (↑n * N.P) := mul_pos zero_lt_two ((abs_nonneg M).trans_lt h)
  have sub : MapsTo (· + n * N.P) (Icc (-M) M) (Icc 0 (2 * (↑n * N.P))) := by
    rintro x ⟨l,r⟩
    constructor <;> rarith [l,r, (le_abs_self M).trans h.le]
  have spin : Ev (Spirals N.P N.z v) := by
    filter_upwards [hy,p.period] with i y e
    rw [← e]
    exact spirals y.2.1
  obtain ⟨a,b⟩ := slab p k hf hy hx (turn g.toStage hw n) tpos
  constructor

  · refine a.map ?_
    filter_upwards [spin,g.z_ne] with i spin ne r a
    rw [← IsoOn_univ, IsoOn_iff] at a ⊢
    refine Gauge.cube_congr (Gauge.cube_translate (a := (n*N.P, 0)) a
      (fun _ h => ⟨sub h.1,trivial⟩)) ?_
    rintro ⟨t,x⟩ _
    change (v _).u (t+n*N.P) (x+0) = _
    rw [add_zero, (spin.walk ne n w t).1]; rfl
  · refine b.map ?_
    filter_upwards [spin,g.z_ne] with i spin ne r b
    exact Gauge.cube_congr (Gauge.cube_translate b sub) (fun t _ => (spin.walk ne n w t).2)

lemma afterimage {y : Hy (Cx (Song e.θ))}
    {q : Hy SignalPair} {d : Hy (Cx (Laser.Band e.θ))}
    (tw : Ev (Laser.Band.Twist N.τ.P N.z d))
    (ty : Ev (Rhythm t N.z y))
    (eq : Ev (y = denomination • v))
    (h : ∀ w : Hy ℂ, ‖w‖ ≲ 1 → N.Whisper (N.chorus q d w - y w)) (hw : ‖w‖ ≲ 1) :
    Reflected N.wedge denomination (v w).u (v w).slots (d w) := by
  have sp : Ev (Spirals N.P N.z (N.chorus q d - y)) := by
    filter_upwards [tw,ty,g.period,p.period] with i tw ty es et
    have a : Spirals N.P N.z (N.chorus q d) := by
      rw [es] at tw
      exact ⟨tw.u, tw.slots⟩
    have b : Spirals N.P N.z y := et ▸ spirals ty.2
    unfold Spirals
    rw [map_sub,map_sub]
    exact ⟨a.1.sub b.1, a.2.sub b.2⟩
  have hi := kept g p k hf hy hx hw
  obtain ⟨u, slot⟩ := walked g.toStage sp h hw
  have freq : N.poly = pp := by unfold poly; rw [g.freq]
  rw [freq] at u slot
  refine ⟨fun M => (hi M).1, fun M => (hi M).2, fun x hx ht => ?_, fun t ht => ?_⟩

  · refine small_congr (u _ hx ht).little ?_
    filter_upwards [eq] with i e
    rw [Cx.sub_apply, e, Cx.real_smul_apply]
    exact norm_sub_rev _ _
  · refine small_congr (slot _ ht).little ?_
    filter_upwards [eq] with i e
    rw [Cx.sub_apply, e, Cx.real_smul_apply]
    exact norm_sub_rev _ _

end Pole
end

/-!
## Using the actuator route

The same duality as for stabilization, but in the bordered case.
We can test by voucher because the laser solver supplies smooth
columns as the only controls, even in the soft bids used in the
price argument. There is no cost of approximating the controls
by a route here.

-/

section
namespace Pole
open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Pole

open SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Wedge Stabilization.Branching.Wedge Stabilization.Branching.Stab.Life
open SmoothBranching.Stab.Laser Stabilization.Branching.Stab.Laser SmoothBranching.Stab.Laser.GlobalK Stabilization.Branching.Stab.Laser.GlobalK Stabilization.Branching.Stab.Laser.Solving
open SmoothBranching.Stab.Laser.Dual Stabilization.Branching.Stab.Laser.Dual SmoothBranching.Stab.Laser.Dual.Theater Stabilization.Branching.Stab.Laser.Dual.Theater
open scoped FastInstances Weyl.Fast Cx

variable {e : Cal.Env}
local notation "pp" => pulse.poly

section
variable [Cusp.Engine] [Tracks]
  (N : Theater e) (t : Hy (Take e.θ)) (a : Hy (Emitter e.n))

structure Equipped : Prop where
  stage : N.Backstage
  pin : N.pin
  warm : Ev (Real.exp (1.5*N.P) ≤ ‖N.z‖)
  mat : Matinee N.P N.venue N.τ t
  crisp : Crisp t
  reimbursement : N.Reimbursement
  send {c : Hy (Cx (V e.n))} (hc : ‖c‖ ≲[pulse.sub] 1) :
    Request.Spun N.P N.z (a.send N.P N.z c)
  test {allowed} : N.Vouchers allowed → Defy N.τ N.z allowed
  soft {q : Hy SignalPair} {m : Hy ActPair} {s : Hy (Song e.θ)} (hq : N.Soft q) (hm : N.Replies s m) :
    ∃ (c : Hy (Cx (V e.n))), ‖c‖ ≲[pulse.sub] 1 ∧
      ∃ b d, N.Notice (q + a.send N.P N.z c) m b d

end

namespace Equipped

variable {N : Theater e} {t : Hy (Take e.θ)} {a : Hy (Emitter e.n)}

def chord (N : Theater e) (a : Hy (Emitter e.n)) : Hy (Route (V e.n)) :=
  (Cx.map Drive.accel).comp (a.send N.P N.z)

lemma cost {b : Budget} {R} [GRel R b] {d} {c : Hy (Cx (V d))} :
    GBound R harp c 1 ↔ R (‖c‖) 1 := by
  unfold harp; rw [Cx.ofNorm_cx]; exact gbound_ofNorm_iff

local notation "coin" => (denomination : ℂ)
local notation "K" => chord N a

variable {q : Hy SignalPair} {m : Hy ActPair} {c : Hy (Cx (V e.n))}
variable [Cusp.Engine] [Tracks]

/-- Spending the augmenting column as a control instead. -/
lemma tender {d : Hy (Cx Drive)} {Y} (h : N.Voucher (q + a.send N.P N.z c) m d Y)
    (blank : Ev (d = 0)) (hc : ‖c‖ ≲[pulse.sub] 1) :
    ∃ p, NearRoute e.θ N.P N.venue K p ∧ N.Voucher q m p Y := by
  refine ⟨d + K (coin • c), ⟨coin • c, cost.mpr ?_, ?_⟩, ?_⟩
  · simp only [norm_smul]
    simpa using den_px.1.mul (hc.mono pulse.sub_le)
  · refine hallV.cx.zero.congr ?_
    filter_upwards [blank] with i e
    rw [add_sub_cancel_right]; exact e.symm
  · intro w hw
    have eq : (bill (d + K (coin • c)) q w : Hy Drive) =
        (bill d (q + a.send N.P N.z c) w : Hy Drive) := by
      funext i
      rw [bill, bill, map_add, smul_add, map_smul, add_assoc, add_comm (coin • K _)]
      rfl
    rw [eq]; exact h w hw

variable [MoldAPI] [LawAPI] [Cusp.EmitAPI] [RegAPI] [Cusp.LocatorAPI]
  [Ha.StateAPI] [Ha.PanelAPI]
variable (i : Equipped N t a)
include i

lemma vouchers : N.Vouchers (NearRoute e.θ N.P N.venue K) := by
  intro q m s hq hm
  obtain ⟨c,hc,b,d,h⟩ := i.soft hq hm
  obtain ⟨_,p,v⟩ := tender (h.voucher i.stage) (h.play.1 i.pin) hc
  exact ⟨_,_,p,v⟩

lemma deal : Deal N.P N.venue N.τ t N.z K := by
  refine ⟨i.mat, ⟨1.5, ?_, i.warm⟩, pulse.poly.of_bound i.stage.z_upper, ?_, ?_,
    i.test i.vouchers⟩
  · apply ev_const.mp
    filter_upwards [i.mat.old.venue] with _ v
    exact v.frost_gamma.trans ((neg_lt_zero.mpr v.gamma).trans (by norm_num))
  · exact i.stage.z_ne.mono fun ne c =>
      Solving.pitch_accel (a.send_twist i.stage.pos ne c)
  · refine harpV.op_of_unit hallV.cx (.of_forall fun _ _ _ => (K).map_smul_of_tower _ _) ?_
    intro c hc
    exact (i.send (cost.mp (.of_ball hc))).price i.stage.pos

variable [StateAPI] [ThawAPI]

lemma border : Ev (t.Border N.z a) := by
  filter_upwards [i.deal.any, i.mat.new.period] with _ h ep
  unfold Take.Border
  rw [ep]
  exact h

variable [Solving.EmitAPI]

lemma subsidy : Subsidy N.P t N.z a := by
  intro f hf h
  have j : Melts e.θ N.P N.z e.θ.tropical := by
    refine ⟨?_, ?_, .inr ⟨rfl, i.warm⟩⟩ <;> unfold Turf.Level <;> upar at i.stage.valid.tower
  let F : Hy (Cx Drive) := Cx.map Drive.accel f
  have hp : Ev (Solving.Pitch N.P N.z F) := hf.mono fun b => Solving.pitch_accel b
  have hd : F ≺₀g[pp, (Solving.hall e.θ N.P e.θ.tropical N.venue).cx] 1 :=
    h.map (.of_forall fun _ b => ⟨b.1, fun _ _ hw => volume_accel (b.2 hw)⟩)
  have fault : t.fault N.z 0 F ≺₀g[pp, stall e.θ e.θ.tropical] 1 := by
    simp only [Take.fault, smul_zero, map_zero, zero_add, zero_sub]
    exact stallV.neg (kick_cost i.mat.new i.mat.pos j.ok hd)
  obtain ⟨u,v,hv,_,d,hu,_⟩ := i.deal.strike j hp stallV.zero hd.bound fault
  refine ⟨u,v,cost.mp hu, ?_⟩
  filter_upwards [hv,d] with _ hv d
  exact ⟨by rw [d,map_add]; rfl, hv.2, hv.1⟩

theorem decode [LicenseStackAPI] [LifeAPI] {c : Hy (Cx (V e.n))} {q : Hy SignalPair} {b d}
    (hc : ‖c‖ ≲[pulse.sub] 1)
    (spin : Request.Spun N.P N.z q)
    (n : N.Notice (q + a.send N.P N.z c) 0 b d) :
    ∃ (c' : Hy (Cx (V e.n))) (v : Hy (Cx (Song e.θ))),
      ‖c' - c‖ ≺₀[pp] 1 ∧ Ev (t.Fly N.z (q + a.send N.P N.z c') v) ∧
      ∀ w : Hy ℂ, ‖w‖ ≲ 1 →
        Reflected N.wedge denomination (v w).u (v w).slots (d w) := by
  obtain ⟨u,y,hu,hy,dr,x,w⟩ := n.enforce i.pin i.stage i.reimbursement i.deal
  have inv : ‖coin⁻¹‖ ≲[pp] 1 := by simp only [norm_inv]; ugrow [den_px.2]
  have ne : Ev (coin ≠ 0) :=
    (den_px.2.nz (.of_forall one_ne_zero)).mono norm_ne_zero_iff.mp
  let c' : Hy (Cx (V e.n)) := c + coin⁻¹ • u
  let v : Hy (Cx (Song e.θ)) := coin⁻¹ • y
  have err : coin⁻¹ • u ≺₀g[pp, harp] 1 := by
    simpa using Gauge.ofNorm_valid.evValid.cx_smul inv hu
  have few : ‖c'‖ ≲[pulse.sub] 1 :=
    cost.mp (harpV.add (cost.mpr hc) (err.little_mono pulse.sub_le).bound)
  have eq : Ev (y = denomination • v) := by
    filter_upwards [ne] with _ h
    rw [← algebraMap_smul ℂ, Complex.coe_algebraMap]
    exact (smul_inv_smul₀ h _).symm

  have fly : Ev (t.Fly N.z (q + a.send N.P N.z c') v) := by
    filter_upwards [hy,dr,ne] with _ h dr ne
    unfold c' v
    refine ⟨?_, by rw [map_smul, h.2, smul_comm], fun _ => h.1 _⟩
    rw [map_smul, dr, smul_add, inv_smul_smul₀ ne, map_add (a.send ..), ← add_assoc,
      map_add _ (q+_), map_smul, map_smul]
    rfl
  refine ⟨c',v, ?_, fly, fun _ => afterimage i.stage i.mat.new i.crisp (spin.append (i.send few))
    fly ?_ n.twist hy eq w⟩
  · simpa only [c', add_sub_cancel_left] using cost.mp err
  · simpa only [v, map_smul, one_mul] using stV.cx_smul inv x

end Equipped

end Pole
end

/-! ## Installation -/

section
namespace Pole
open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Pole

open SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ground Stabilization.Branching.Ground Set SmoothBranching.Wedge Stabilization.Branching.Wedge Stabilization.Branching.Stab.Life
open SmoothBranching.Stab.Laser Stabilization.Branching.Stab.Laser SmoothBranching.Stab.Laser.GlobalK Stabilization.Branching.Stab.Laser.GlobalK Stabilization.Branching.Stab.Laser.Footlights SmoothBranching.Stab.Laser.Dual Stabilization.Branching.Stab.Laser.Dual SmoothBranching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control
open scoped FastInstances Weyl.Fast Cx

variable {θ : Turf} {e : Cal.Env}

variable [Cusp.Engine]

/-- Background comparison through the wedge is via the uncorrected trial. -/
lemma background {t : Take θ} {r : Gear.Rack} {R : ℝ} {s : Hy Props} {b c d : Hy (Laser.Band θ)}
    (f : Laser.Band.Fare t r R s c b)
    (w : Laser.Band.Swipe t r R c b)
    {U : Hy (Set (V 4))}
    (same : Ev (Same (c.take t) d (closure U))) :
    Reflected U 1 b.u b.slots d := by
  refine ⟨fun _ => f.u.iso_mono (.of_forall fun _ => trivial), fun _ => f.slots.map
    (.of_forall (fun _ h => Gauge.cube_mono h (subset_univ _))), ?_, ?_⟩
  · intro x hx _
    obtain ⟨_, h, tiny⟩ := w.u
    refine GRel.pre (.of_le (.of_forall (norm_nonneg _)) ?_) tiny
    filter_upwards [same, hx, h] with i same hx h
    rw [one_smul, ← same.u (subset_closure hx)]
    exact Iso_eval h (mem_univ (x 0)) (sp x)
  · intro l _
    obtain ⟨_, h, tiny⟩ := w.slots
    refine GRel.pre (.of_le (.of_forall (norm_nonneg _)) ?_) tiny
    filter_upwards [same, h] with i same h
    rw [one_smul, ← same.slots]
    exact Gauge.cube_apply h (mem_univ l)

variable [Keys] [Base] [Requested] [Album.Base] [Plan] [Aperture.Data] [Fill.Rim]
  [Tracks] [Piano] [Optics.Booth] [Next.West] [Fill.Data] [Fill.Aux] [Lamp] [Laser.Ray.Layout]

local notation "s₀" => Base.show0 e
local notation "a₁" => Lamp.source e

variable [Cal.SiteCore] [Cal.SiteData] [Stabilization.Branching.Stab.Stage] [StoryAPI] [RenderBaseAPI]
  [Cal.HeaderFace] [Frame.ReadingAPI] [Booking] [Roster] [StageAPI] [RevenueAPI]
  [Piano.LockerAPI] [CompareAPI] [Fill.API] [Aperture.API] [Lamp.API] [DarkAPI]
  [StateAPI] [MoldAPI] [LifeAPI] [LawAPI] [Ha.RunAPI] [MoldStencilAPI]

lemma equipped {p : Hy (Cue e)} {z : Hy ℂ} (t : Ticket p z True true)
    {v : Hy (Take e.θ)} (k : Crisp v)
    (mat : Matinee (s₀).P (width e) (trial p) v) :
    Equipped (hall p z True) v a₁ := by
  have h := t.active
  have g := h.backstage
  have hz := t.pin trivial
  have sz : ‖z‖ ≐ 1 := ⟨g.z_upper, g.z_ge⟩
  refine ⟨g, trivial, ?_, mat, k, h.reimbursement g.toStage,
    fun hc => (Request.TargetOK.send h.valid sz hc).force,
    RevenueAPI.defy h g, ?_⟩
  · exact hz.mono fun h => (Window.norm_higher h.2.2.2.2.2.2 g.one).le
  · intro q m s hq hm
    have ht := h.target hq hm
    obtain ⟨c, d, hc, hd⟩ := (DarkAPI.dark h.valid).border h.six hz ht
    exact ⟨c, hc, _, d, h.notice g (fun _ => rfl) (ht.append (.send h.valid sz hc)) hd⟩

variable [LicenseStackAPI] [Cusp.LocatorAPI] [Cusp.EmitAPI] [RegAPI]
  [Ha.StateAPI] [Ha.PanelAPI] [Solving.ThawAPI] [Solving.EmitAPI]
  [Take.Loom] [ResidueAPI] [CutD] [FixM] [Certified] [CutD.API]

local notation "test" => Take.Pinning (home e) (Album.Base.R e)

lemma install (he : Requested.valid e) {p : Hy (Cue e)} (hp : Ev (‖p‖ < 4.5)) :
    Rough e p := by
  replace hp := widen hp
  obtain ⟨_, _, b⟩ := Certified.bill he
  have on := b.on hp
  have f := (b.point p hp).fare
  have crisp : Crisp (FixM.now e p) :=
    fun _ ht => Take.Loom.sharp f.single.stack (f.bright on) f.slots
      (Nat.zero_le _) zero_lt_one ht (.of_forall .zero)

  let x : Hy (Cue e) := (CutD.tilt e).fn p
  have cut := CutD.good he
  have hx := cut.map.lt p hp
  have tune := cut.tune p hp
  have power : Ev (x.1 = p.1) := by
    filter_upwards [hp, cut.map.power] with _ hp h using h p (mem_ball_zero_iff.mpr hp)
  have t {z : Hy ℂ} (hz : Ev (test p.1 z true)) : Ticket x z True true := by
    refine ⟨he, hx, tune, fun _ => ?_, fun h => (h trivial).elim⟩
    filter_upwards [hz, power] with _ hz h
    rwa [h]

  have r {z : Hy ℂ} (hz : Ev (test p.1 z true)) :=
    equipped (t hz) crisp (b.point p hp).matinee
  have u : Active x 1 False := ⟨he, hx, tune, False.elim, fun _ => .of_forall (by simp)⟩
  refine ⟨on, u.six, power, background f (b.step hp) u.compare.aperture,
    fun hz => (r hz).border, fun hz => (r hz).subsidy, ?_⟩
  · intro z q c d hz ht hc hd
    have h := (t hz).active
    have g := h.backstage
    have sz : ‖z‖ ≐ 1 := ⟨g.z_upper, g.z_ge⟩
    exact (r hz).decode hc ht.force
      (h.notice g (fun _ => rfl) (ht.append (.send he sz hc)) hd)

public theorem mkRoughAPI : RoughAPI where
  rough he _ hp := install he hp

end Pole
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.Stab.Pole.mkRoughAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
