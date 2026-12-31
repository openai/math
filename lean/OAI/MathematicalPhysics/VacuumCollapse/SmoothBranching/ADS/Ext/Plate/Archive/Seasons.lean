module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.GalleryFoundation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Venue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderBook
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive.Storage
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloTick
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Year guarantees for the archive

Provider for `Plate.Foundation`. We combine the arena margins and
scale logistics with the patch licenses from the different kinds of
station. All the numerical inequalities are used inside the symbol
field of a step — in particular we need the arena smallness itself
even at a late step, not just its price.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

section
open ZoomCalc Ultra

open Stage Silo Stage.Scenario
open Calendar (slip)

variable [Request] [Design] [Forecast] [Block]

section
omit [Forecast]

variable [Zoom]

omit [Request] [Design] [Block] in
private lemma gain {x : K} (h : 0 < x) (one : x ≤ 1) {n m : ℕ} (e : n < m) :
    x ^ m ≤ x * x ^ n :=
  (pow_succ' x n) ▸ pow_le_pow_of_le_one h.le one e

private theorem choose_exp (a : Hall K) :
    ∃ e : ℕ, tight a = a.d ^ e ∧ 2 + s 400 ≤ e ∧ s 500 < e := by
  unfold tight
  split <;> refine ⟨_, rfl, ?_, ?_⟩ <;> price []

private theorem tune_of (a : Hall K) (d : 0 < a.d) (eta : a.d ≤ a.aperture)
    (tiny : a.aperture ≤ 1/10^9) (low : a.d ^ s 400 ≤ a.s) (hi : a.s ≤ 1) :
    Tune a := by
  obtain ⟨n, e, i, j⟩ := choose_exp a
  have small := eta.trans tiny
  have one := small.trans (show _ ≤ 1 by norm_num)
  have g (n) {C : K} (b : C ≤ 10^9) : C * (a.d * a.d ^ n) ≤ a.d ^ n := by
    rw [← mul_assoc]
    apply mul_le_of_le_one_left (pow_nonneg d.le _)
    exact ((mul_le_mul_of_nonneg_right b d.le).trans
      (mul_le_mul_of_nonneg_left small (by norm_num))).trans (by norm_num)
  refine ⟨(pow_pos d _).trans_le low, hi, d, tiny, ?_, ?_, ?_⟩
  · rw [e]
    have k := gain d one (show s 400 + 1 < n by omega)
    refine (mul_le_mul_of_nonneg_left k (by norm_num)).trans ((g _ (by norm_num)).trans ?_)
    rw [pow_succ']
    exact mul_le_mul eta low (pow_nonneg d.le _) (d.le.trans eta)
  · rw [mul_one_div, le_div_iff₀ (by norm_num), mul_comm]
    exact (mul_le_mul_of_nonneg_left (gain d one (show s 350 < s 400 by price []))
      (by norm_num)).trans (g _ (by norm_num))
  · rw [e]; exact (mul_le_mul_of_nonneg_left (gain d one j) (by norm_num)).trans (g _ (by norm_num))

private theorem seed {a : Hall K} (small : a.d ≤ 1/10^9) (d : 0 < a.d) :
    a.d ^ s 350 ≤ 1/2 := by
  have one := small.trans (show _ ≤ 1 by norm_num)
  have e := gain d one (show 0 < s 350 by price [])
  rw [pow_zero, mul_one] at e
  exact (e.trans small).trans (by norm_num)

private theorem tight_low {a : Hall K} {w x : ℝ} (hx : 0 < x)
    (e : ExactPrice w a.d) (hw : 0 ≤ w)
    (xw : w * a.lane.startWt ≤ x) :
    Low (x/2) (tight a) := by
  unfold tight
  cases h : a.lane <;> rw [h] at xw <;> simp only [reduceCtorEq, ↓reduceIte]
  · exact (e.pow (s 770)).low.mono (by simp only [Lane.startWt] at xw; price [xw, hw, hx])
  · exact (e.pow (s 560)).low.mono (by simp only [Lane.startWt] at xw; price [xw, hw, hx])

end

section
open T.Glide
variable [Zoom]

omit [Request] [Design] [Forecast] [Block] in
private lemma quiet_loc {a : Ann K} {x : ℝ} (h : a.Regular x)
    {p} (small : High (2*x) (a.x p)) : a.Quiet p := by
  have lpos {z : K} (p : Pos x z) : Low x z := by
    simpa using p.inv.inv (inv_ne_zero p.pos.ne')
  have hp : High x (p-a.pdag) := by
    have e := small.div (lpos h.a)
    rw [Ann.x, mul_div_cancel_left₀ _ h.a.pos.ne', show 2*x-x=x by ring] at e
    exact e
  have l : Low x (a.quiet/2) := by
    simpa using (lpos h.quiet).div (Price.ofNat 2) (by norm_num)
  have b := hp.abs_lt l
  rw [abs_of_pos (half_pos h.quiet.pos), abs_lt] at b
  rw [Spine.Quiet, abs_lt]
  constructor <;> linarith only [b.1, b.2, (abs_le.mp h.pdag).1, (abs_le.mp h.pdag).2, h.quiet.pos]

omit [Block] in
private lemma hol_level {a : Hall K} {y : Slip} (h : a.ann.Regular y.x)
    (X : ExactPrice (-y.x) y.X)
    {z} (p : Price 0 (a.level z / hem y.X)) :
    Hol a.level (disc (gauge y) z) := by
  have v := (X.pow 10).inv
  have e := p.mul v.price
  rw [hem, div_mul_cancel₀ _ v.ne_zero] at e
  have hz : a.ann.Quiet (a.ann.pitch z) :=
    quiet_loc h (e.high (by price [y.pos]))
  have hp := h.pitch_reg.hol z (h.near_wide (h.quiet_near hz))
  exact ((Hol.const a.ann.a).mul (hp.sub (Hol.const a.ann.pdag))).mono
    (disc_anti (by unfold gauge width; price [y.pos]))

end

/-! ## Licenses -/

section
variable [Zoom]

omit [Request] [Design] [Forecast] [Block] in
private theorem frame_congr {p : Frame K} {f g : Hy (Frame ℝ)}
    (h : p.Link f) (e : Ev (f = g)) : p.Link g :=
  ⟨h.lo.congr (e.mono (congrArg _)), h.hi.congr (e.mono (congrArg _)),
    h.q.congr (e.mono (congrArg _)), h.freq.congr (e.mono (congrArg _)),
    h.m.congr (e.mono (congrArg _))⟩

omit [Request] [Design] [Forecast] [Block] in
private theorem inscribed_congr {w : ℝ} {g : Graft K} {r s : Hy Stamp}
    (h : Inscribed r w g) (e : Ev (r = s)) : Inscribed s w g := by
  intro d hd t x he hr
  obtain ⟨c, j, y⟩ := h d hd t x he hr
  constructor <;> intro z hz Z hZ
  · exact (c hz hZ).congr (e.mono fun i => by simp only [i])
  · exact (j hz hZ).congr (e.mono fun i => by simp only [i])
  · exact (y hz hZ).congr (e.mono fun i => by simp only [i])

variable [Aperture] [Vista] [GraftTheory] [J.Ray.Rule] [J.Ray.IslandTheory] [T.Ray.Rule]
  [Rules] [Spec]

private theorem combine {r : Hy Stage.Site} {a : Hall K} {y : Slip} {μ c : K}
    (hc : c ≤ 1/2) (reg : a.ann.Regular y.x) (link : a.ann.Link r.hall.ann)
    (reef : ∀ x, a.ann.Quiet (a.ann.pitch x) → Reef a x)
    (v : Sound T.Ray.Rule.rule r (gauge y) (width y 80) a μ c) :
    Sound allowed r (gauge y) (width y 80) a μ c := by
  intro t sane allowed p plink cost hf hm hi
  simp only [Archive.allowed, Spec.island, Spec.vortex] at allowed
  rcases ev_or.mp allowed with vortex | island
  · exact v t sane vortex p plink cost hf hm hi
  obtain ⟨s, es⟩ := ev_exists.mp island
  have e := es.mono fun v => v.2.2.2
  have ef : Ev (t.frame = s.frame) := e.mono fun v => by rw [v]; rfl
  have ss : Ev s.frame.Sane := (ef.and sane).mono fun ⟨eq, i⟩ => eq ▸ i
  have fl := frame_congr plink ef
  let w := gauge y / 1000
  have ew : y.x ≤ w := by unfold w gauge width; price [y.pos]
  obtain ⟨_, g, i⟩ := J.Ray.IslandTheory.sound w (y.pos.le.trans ew) _ _ a.ann
    link.a link.pdag s ss (es.mono And.left) p fl
    (cost.mono (by unfold w gauge width; price [y.pos])) hf hm hi
  have bound := (link.a.mul link.quiet).div (Reads.ofNat 2) (by norm_num)
  have h := mount_graft (a := a) (reg.mono ew) link
    (Reads.one.le fl.q (ss.mono (fun v => v.q)))
    (Reads.zero.le fl.lo (es.mono (fun v => v.2.1)))
    (fl.hi.le bound (es.mono (fun v => v.2.2.1))) reef g i
  rw [show 1000*w = gauge y by unfold w; ring] at h
  exact ⟨_, h.1 μ c hc, inscribed_congr h.2 (e.mono Eq.symm)⟩

end

/-! ## Applying in years -/

variable [Forecast.Ready] [Bell] [AlmanacTables] [Aperture] [Vista]
  [T.Glide.Early] [Script] [FrontTheory] [T.Fill.Entry]
  [T.Ray.Rule] [Cast] [T.Ray.Sound]
  [J.Ray.Rule] [J.Ray.IslandTheory] [GraftTheory] [Rules] [Spec]
  [FilterTheory] [TransferTheory] [ArcTheory] [ElemTheory]

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

-- Internal pieces of the application take a uniform context.

set_option linter.unusedSectionVars false

attribute [local instance] Scenario.calendar

private theorem power_h : hall.h = hall.d ^ s 400 := by
  apply FrontTheory.link.h.uniq
  refine ((FrontTheory.link.d).pow (s 400)).congr (.of_forall ?_)
  intro i
  symm; exact Real.rpow_natCast ..

private theorem tune : Tune hall :=
  tune_of hall FrontTheory.conditions.coins.d.pos FrontTheory.conditions.d_le_eta
    ((FrontTheory.conditions.margin Calendar.today).eta_tiny.trans (by norm_num))
    (power_h ▸ FrontTheory.conditions.h_le_s) FrontTheory.conditions.s_le_one

private theorem mz : Ev (Integral point.hall.mz) := by
  refine .of_forall ?_
  unfold Stage.Site.hall Silo.arena
  dsimp only
  intro i
  split
  · exact ⟨1, by simp⟩
  · unfold T.mz
    exact ⟨_, (Int.cast_natCast _).symm⟩

variable {i : ℤ} (run : Calendar.Run i)
local notation "y" => slip i

private theorem seed_now : hall.d ^ s 350 ≤ 1/2 :=
  seed (FrontTheory.conditions.d_le_eta.trans tune.eta) tune.d_pos

include run

private theorem funded : Funded hall y where
  small := tune.tight_bound.trans (by norm_num)
  seed := seed_now.trans (by norm_num)
  margin := by
    have lo := tight_low (y).pos FrontTheory.conditions.coins.d.exactPrice
      Calendar.dw_nonneg (Calendar.x_ge run)
    have v := (Price.ofNat 2).mul (FrontTheory.conditions.margin run).X_exact.inv.price
    have h := (v.high (by linarith only [(y).pos])).abs_lt lo
    rw [abs_of_pos tune.tight_pos] at h
    exact (le_abs_self _).trans h.le

private theorem annular : hall.ann.Regular (y).x :=
  T.Fill.Entry.holds.regular.mono ((T.Fill.Entry.budget i run).trans (by
    unfold T.Glide.fee
    eprice [(slip i).pos]))

local notation "day" => Date.mk point.toSite point.hall (Calendar.raw i)

local notation "link" => FrontTheory.link
local notation "budget" => FrontTheory.conditions.margin run
local notation "coins" => FrontTheory.conditions.coins

private theorem weather : Weather day hall y where
  X := (Calendar.link i).X
  nu := (Calendar.link i).time.inherited
  mz := (link).mz
  d_read := (link).d
  lane := (link).lane
  pos := (budget).X_pos
  exact := (budget).X_exact
  time_pos := (Calendar.train run).inherited_pos
  mz_pos := (coins).mz.pos
  mz_int := (coins).mz_int
  level _ _ _ r := (link).ann.a.mul (((link).ann.pitch (Set.mem_univ _) r).sub (link).ann.pdag)
  rot_level _ _ := (budget).level_rot ..
  shift_level z t := by
    rw [show (shift t z).1 = AxK.shiftT t z.1 by
      ext j
      cases j using Fin.cases <;> simp [shift, AxK.shiftT, ksp, ktx]]
    exact (budget).level_time ..
  lip := by
    intro z u e
    have h := (budget).level_lip (p := gauge y)
      (by unfold gauge width; price [(y).pos]) (mem_disc.mp e).price
    exact h.high (by unfold gauge width; price [(y).pos])
  sound := by
    refine combine seed_now (annular run) (link).ann ?_ (T.Ray.Sound.sound _ (y).pos)
    intro x hx
    obtain ⟨l, h⟩ := abs_le.mp (T.Fill.Entry.holds.reef x ((annular run).quiet_near hx))
    constructor <;> linarith only [l, h]
  s_read := (link).s
  s_pos := tune.s_pos
  s_low := (budget).s_low
  level_hol := hol_level (annular run) (budget).X_exact

private theorem launch : Guarantee day hall y where
  weather := weather run
  funded := funded run
  store := (weather run).toSeason.store mz

omit run

private theorem today_raw :
    @Calendar.raw _ _ _ _ _ _ _ _ _ 0 = (fun [UIdx] => point.almanac) := by
  funext u
  change (point.shift 0).almanac = point.almanac
  rw [Input.shift, Mark.shift_zero]

private theorem today : Guarantee day0 hall (slip 0) := by
  have h := launch Calendar.today
  rw [today_raw] at h
  exact h

private theorem tomorrow : Guarantee day1 hall (slip 1) :=
  launch Calendar.today.next

private theorem upgrade : Upgrade day0 day1 hall (slip 0) (slip 1) := by
  have e : (slip 0).f = (slip 1).x := Calendar.f_eq 0
  exact {
    first := today.weather.toSeason
    second := tomorrow.weather.toSeason
    step := by rw [← e]; eprice [(slip 0).pos]
    site := .of_forall rfl
    hall := .of_forall rfl
    inheritance := by
      have a := Calendar.train_raw Calendar.today
      have b := Calendar.roll_raw Calendar.today
      rw [today_raw] at a b
      exact (a.and b).mono fun ⟨t, p⟩ => t.trans_div t.merged_pos t.inherited_merged p
    wide := by rw [← e]; unfold W width; eprice [(slip 0).pos]
    next := e }

end

theorem foundation : Foundation where
  today := today
  tomorrow := tomorrow
  tune := tune
  upgrade := upgrade

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Plate.Archive.foundation

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive
