module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Shop.Feature
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Interpolate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.TravelAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Local
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll

/-!
# Walks through the show

We analyze phase-space walks for the engine, for both the sketch
and its wide chart.

* Radius confinement from `Recess` via kicks.
* Discount in frequencies and horizontal cutoff on listening time.
* Sharp product hypothesis via clean transport.
* Closure of the sketch contracts `SketchAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Shop

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open Bichar EAlg Param Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Set
local notation "sm" => Budget.level YY

/-! ## Backward radius barrier -/

def reach (x : V 3) : ℝ := min 0.13265 (max 0.12 (rad x))

structure Inside (d : Hy ℝ) (x : Hy (V 3)) : Prop where
  std : Std YY d
  le : Ev (d ≤ 0.13265)
  inside : ∃ a : Hy ℝ, Std YY a ∧ Ev (reach x ≤ a ∧ a < d)

namespace Inside

variable {d : Hy ℝ} {x y : Hy (V 3)}

lemma of {a : Hy ℝ} (ha : Std YY a) (hd : Std YY d)
    (h : Ev (0.12 < d ∧ d ≤ 0.13265)) (had : Ev (a < d)) (hx : Ev (rad x ≤ a)) :
    Inside d x where
  std := hd
  le := h.right
  inside := ⟨max 0.12 a, ha.map _, filter_all _ =>
    ⟨min_le_of_right_le (max_le_max_left _ ¡hx), max_lt (¡h).1 ¡had⟩⟩

lemma lt (h : Inside d x) : Ev (rad x < d) := by
  obtain ⟨a,_,ha⟩ := h.inside
  filter_upwards [ha,h.le] with _ ha hd
  have hh := ha.1.trans_lt ha.2
  rw [reach, min_lt_iff] at hh
  exact lt_of_le_of_lt (le_max_right ..) (hh.resolve_left hd.not_gt)

lemma change (h : Inside d x) (e : max (reach y - reach x) 0 ≺[sm] 1) :
    Inside d y := by
  obtain ⟨a,ha,ax⟩ := h.inside
  refine ⟨h.std,h.le,⟨(a+d)/2,ha.map₂ h.std (fun a d => (a+d)/2),?_⟩⟩
  have hp : Ev (0 < (d-a)/2) := ax.mono fun ax => half_pos (sub_pos.mpr ax.2)
  have el : Ev (max (reach y - reach x) 0 ≤ (d-a)/2) := by
    ugrow [e,hp,(ha.map₂ h.std (fun a d => ((d-a)/2)⁻¹)).level_bound]
  filter_upwards [el,ax] with _ el ax
  have := (max_le_iff.mp el).1
  constructor <;> linarith only [this,ax]

private lemma reach_gap (x y : V 3) :
    reach y - reach x ≤ √↑(3:ℕ) * ‖x - y‖ := by
  have en := rad_sub_rad_le y x
  rw [rad_sub_comm] at en
  apply le_trans _ (rad_le _)
  rw [reach, reach, sub_le_iff_le_add, add_min, add_max]
  have p := rad_nonneg (x-y)
  exact min_le_min (le_add_of_nonneg_left p)
    (max_le_max (le_add_of_nonneg_left p) (sub_le_iff_le_add.mp en))

lemma nearby (h : Inside d x) (e : ‖x - y‖ ≺[sm] 1) : Inside d y := by
  have he : Ev (reach y - reach x ≤ √↑(3:ℕ) * ‖x-y‖) := .of_forall (reach_gap ..)
  apply h.change
  apply (Budget.Bound.of_le (.of_forall (le_max_right ..))
    (he.mono fun he => max_le he (by positivity))).trans_strict
  ugrow [e,(Std.const (k:=YY) (√↑(3:ℕ))).level_bound]

end Inside

private lemma choose_step (R : ℝ → ℝ) (s t : ℝ) (h : s ≤ t) :
    ∃ u v, s ≤ u ∧ u ≤ v ∧ v ≤ t ∧ v-u ≤ 1 ∧
      R s - R t ≤ (t-s+1) * max (R u - R v) 0 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (t-s)
  induction n generalizing s with
  | zero => rw [Nat.cast_zero] at hn; linarith
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    by_cases st : t-s ≤ 1
    · exact ⟨s,t,le_rfl,h,le_rfl,st,(le_max_left _ 0).trans
        (le_mul_of_one_le_left (le_max_right ..) (by linarith))⟩
    have p : s+1 ≤ t := by linarith only [st]
    obtain ⟨u,v,l,m,k,e,b⟩ := ih (s+1) p (by linarith only [hn])
    rcases le_total (R s - R (s+1)) (max (R u - R v) 0) with le|le
    · refine ⟨u,v,by linarith only [l],m,k,e,?_⟩
      linarith only [b,le]
    · refine ⟨s,s+1,le_rfl,by linarith,p,by linarith,?_⟩
      have a := le_max_left (R s - R (s+1)) 0
      have c := b.trans (mul_le_mul_of_nonneg_left (le.trans a) (by linarith only [p]))
      linarith only [a,c]

section Walks
open scoped Ultra.UPar
variable [Scale]

private lemma creep (R : Hy (ℝ → ℝ)) {s t : Hy ℝ} (ok : Scale.Ok)
    (h : Ev (s ≤ t)) (hs : NearTime s t)
    (kick : ∀ u v : Hy ℝ, Ev (s ≤ u) → Ev (u ≤ v) → Ev (v ≤ t) → Lim (u-v) →
      max (R u - R v) 0 ≺[sub] 1) :
    max (R s - R t) 0 ≺[sm] 1 := by
  obtain ⟨u,hu⟩ := ev_exists.mp (h.mono fun h => choose_step R s t h)
  obtain ⟨v,hv⟩ := ev_exists.mp hu
  have lim : Lim (u-v) := by
    unfold Lim
    apply Budget.Bound.of_abs_le
    filter_upwards [hv] with _ hv
    rw [abs_of_nonpos (sub_nonpos.mpr hv.2.1), neg_sub, abs_one]
    exact hv.2.2.2.1
  have k := kick u v hv.left hv.right.left hv.right.right.left lim
  have p : Ev (0 ≤ t-s+1) := h.mono fun h => add_nonneg (sub_nonneg.mpr h) zero_le_one
  apply Budget.StrictBound.antitone _ level_le_sub
  apply (Budget.Bound.of_le (.of_forall (le_max_right ..))
    (filter_all _ => max_le (¡hv).2.2.2.2 (mul_nonneg ¡p (le_max_right ..)))).trans_strict
  ugrow [k, hs.bound ok]

/-! ## Clearance at the margin -/

def ticketPrice (x : ℝ) : ℝ := x ^ (-0.45 : ℝ)

private lemma price_same {x y : Hy ℝ} (hx : Ev (0 < x)) (hy : Ev (0 < y))
    (h : x ≐[sm] y) : ticketPrice x ≲[sub] ticketPrice y :=
  ((h.mono level_le_sub).rpow sub_powers (.const _) hx hy).1

lemma price_tiny {C : Hy Studio} {x e : Hy ℝ} (ok : Scale.Ok) (r : Studio.Range C x e) :
    x ^ (-0.45 : ℝ) ≺[sub] 1 := by
  have a := ((r.scale ok).rpow sub_powers (.const (-0.45)) r.pos (ok.rpow_pos _)).1
  apply a.trans_strict
  have eq : Ev ((hh ^ (-e)) ^ (-0.45 : ℝ) = hh ^ (-e * -0.45)) :=
    ok.pos.mono fun p => (Real.rpow_mul p.le _ _).symm
  refine (Budget.Bound.of_ev_eq eq).trans_strict ?_
  apply ok.strict_rpow (r.std.map (fun e => -e * -0.45))
  exact r.epos.mono fun p => mul_pos_of_neg_of_neg (neg_neg_of_pos p) (by norm_num)

omit [Scale] in
private lemma err_nn (k : ℝ) (hk : 0 ≤ k) (a b : Phase) : 0 ≤ phaseErr k a b := by
  unfold phaseErr; positivity

private lemma err_triangle {k : Hy ℝ} (hk : Ev (0 < k)) {a b c : Hy Phase}
    (h : phaseErr k b a ≺[sub] 1) (h' : phaseErr k b c ≺[sub] 1) :
    phaseErr k a c ≺[sub] 1 := by
  refine (Budget.Bound.of_le (hk.mono fun p => err_nn _ p.le _ _) ?_).trans_strict (h.add h')
  filter_upwards [hk] with i p
  unfold phaseErr
  rw [add_add_add_comm _ (_ / _), ← add_div]
  apply add_le_add _ (div_le_div_of_nonneg_right _ p.le)
  · rw [norm_sub_rev b.1 a.1]
    exact norm_sub_le_norm_sub_add_norm_sub ..
  · rw [norm_sub_rev b.2 a.2]
    exact norm_sub_le_norm_sub_add_norm_sub ..

variable [Clock] [Drum]

/-- Vanishing limited-duration error against actual. -/
def Cloak (o : Hy ℝ) (g : Hy Met) : Prop :=
  ∀ ⦃s t : Hy ℝ⦄ ⦃e : Hy Phase⦄, NearTime o s → Lim (t - s) → Ev (e.2 ≠ 0) →
    phaseErr ‖e.2‖ (ray g s e t) (ray g₀ s e t) ≺[sub] 1

/-- Walk reaching the interior aperture. -/
structure Admission (C : Hy Studio) (g : Hy Met) (F : Hy Sym)
    (G : Hy Grid) (w : Hy Walk) (d : Hy ℝ) : Prop where
  engine : Engine C g F
  cloak : Cloak C.lo g
  alive : Alive C.lo
  recess : Recess C.lo g₀
  good : Grid.Good G C
  walk : ∃ imp : Hy Bool, Ev (WalkOK g F 1 imp G w)
  endpt : Inside d (w.last g G).1

namespace Admission

variable {C : Hy Studio} {g : Hy Met} {F : Hy Sym}
    {G : Hy Grid} {w : Hy Walk} {d : Hy ℝ} (h : Admission C g F G w d)
    {i : Hy ℕ} {t s : Hy ℝ}
include h

local notation "f" => w.track g G

lemma ok : Scale.Ok := h.engine.ok

lemma band (hi : Ev (i ∈ G.steps)) : ∃ e : Hy ℝ, Studio.Range C ‖(w i).2‖ e := by
  obtain ⟨_,hw⟩ := h.walk
  exact h.engine.walk_band hw hi

lemma trip : Walk.Trip sub ticketPrice C g G w where
  valid := h.engine.valid
  medium := h.engine.medium
  good := h.good
  level := level_le_sub
  price_ok _ _ := price_same
  nonzero i hi := (h.band hi).choose_spec.pos.mono fun p => norm_pos_iff.mp p
  tiny _ hi := price_tiny h.ok (h.band hi).choose_spec
  jump _ hi j := by
    obtain ⟨_,hw⟩ := h.walk
    exact .of_le (.of_forall (err_nn _ (norm_nonneg _) _ _))
      (filter_all _ => (¡hw).gap _ ¡hi ¡j)

lemma band_time (ht : Ev (t ∈ G.window)) : ∃ e : Hy ℝ, Studio.Range C ((f).freq t) e := by
  have i := h.trip.index_mem ht
  obtain ⟨e,r⟩ := h.band i
  exact ⟨e, r.of_same h.ok (h.trip.track_pos ht)
    ((h.trip.over_freq i (h.trip.index_lim ht)).mono level_le_sub)⟩

lemma first_mem (hi : Ev (i ∈ G.steps)) : Ev (G.time i ∈ G.window) := by
  filter_upwards [h.good.fits,hi] with _ hf hi
  rw [Grid.mem_steps] at hi
  exact Walk.Trip.time_mem hf hi.1 hi.2.le

lemma last_mem (hi : Ev (i ∈ G.steps)) : Ev (G.time (i+1) ∈ G.window) := by
  filter_upwards [h.good.fits,hi] with _ hf hi
  rw [Grid.mem_steps] at hi
  exact Walk.Trip.time_mem hf (hi.1.trans (Nat.le_succ _)) hi.2

lemma input (hi : Ev (i ∈ G.steps)) :
    PhaseGap sub (ticketPrice ((f).freq (G.time i))) (w i) (f (G.time i)) := by
  have g := h.trip.input hi
  exact g.mono (price_same g.left_pos g.symm.left_pos g.ratio)

lemma arrival (hi : Ev (i ∈ G.steps)) :
    PhaseGap sub (ticketPrice ((f).freq (G.time (i+1))))
      (w.arrival g G i) (f (G.time (i+1))) := by
  have g := h.trip.arrival hi
  have e := h.trip.over_freq hi (h.engine.valid.short (h.good.slot hi))
  exact g.mono (price_same (h.trip.pos hi) g.symm.left_pos (e.symm.trans g.ratio))

lemma stop_mem : Ev (G.stop ∈ G.window) := h.good.fits.mono fun a => ⟨a.start_le_stop,le_rfl⟩

lemma last : PhaseGap sub (ticketPrice ((f).freq G.stop)) (w.last g G) (f G.stop) := by
  have e : Ev (G.time (G.hi-1+1) = G.stop) := h.good.lt.mono fun p =>
    congrArg _ (by omega)
  refine ((h.arrival (h.good.fits.mono Grid.Fits.last_mem)).congr
    (.of_forall rfl) (filter_all _ => congrArg _ ¡e)).mono ?_
  exact .of_ev_eq (filter_all _ => congrArg (fun t => ticketPrice ((f).freq t)) ¡e)

lemma kick (hs : Ev (s ∈ G.window)) (ht : Ev (t ∈ G.window)) (lim : Lim (t-s)) :
    (f).err g₀ s t ≺[sub] 1 :=
  err_triangle (h.trip.track_pos hs) (h.cloak (h.trip.near hs) lim (h.trip.track_nonzero hs))
    ((h.trip.err hs ht lim).trans_strict (h.trip.track_tiny hs))

private lemma step (hs : Ev (s ∈ G.window)) (ht : Ev (t ∈ G.window)) (lim : Lim (t-s))
    (le : Ev (t ≤ s)) :
    max (reach (f t).1 - reach (f s).1) 0 ≺[sub] 1 := by
  have bw : Ev (reach (ray g₀ s (f s) t).1 ≤ reach (f s).1) := by
    by_cases p : Ev (rad (f s).1 ≤ 0.13265)
    · exact (h.recess (h.trip.near hs) (h.trip.near ht) le (h.trip.track_nonzero hs) p).mono
        fun h => min_le_min le_rfl (max_le (le_max_left ..) h)
    · filter_upwards [ev_not.mpr p] with _ p
      exact min_le_of_left_le (le_min le_rfl (le_max_of_le_right (not_le.mp p).le))
  have he : Ev (max (reach (f t).1 - reach (f s).1) 0 ≤ √↑(3:ℕ) * (f).err g₀ s t) := by
    filter_upwards [bw,h.trip.track_pos hs] with _ bw p
    apply max_le _ (mul_nonneg (by positivity) (err_nn _ p.le _ _))
    apply (sub_le_sub_left bw _).trans
    apply (Inside.reach_gap ..).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_add_of_nonneg_right (div_nonneg (norm_nonneg _) p.le)
  apply (Budget.Bound.of_le (.of_forall (le_max_right ..)) he).trans_strict
  ugrow [((Std.const (k:=YY) (√↑(3:ℕ))).level_bound.mono level_le_sub), h.kick hs ht lim]

lemma inside (ht : Ev (t ∈ G.window)) : Inside d (f t).1 := by
  apply (h.endpt.nearby
    ((h.last.xgap.trans_strict (h.trip.track_tiny h.stop_mem)).antitone level_le_sub)).change
  apply creep (fun u => reach (f u).1) h.ok ht.right
    ((h.trip.near ht).symm.trans (h.trip.near h.stop_mem))
  intro u v hu uv hv lim
  apply h.step _ _ lim uv
  · exact filter_all _ => ⟨(¡ht).1.trans ((¡hu).trans ¡uv),¡hv⟩
  · exact filter_all _ => ⟨(¡ht).1.trans ¡hu,(¡uv).trans ¡hv⟩

lemma inside_arrival (hi : Ev (i ∈ G.steps)) : Inside d (w.arrival g G i).1 :=
  (h.inside (h.last_mem hi)).nearby (((h.arrival hi).symm.xgap.trans_strict
    (h.trip.track_tiny (h.last_mem hi))).antitone level_le_sub)
lemma travels : Travels g₀ G.start G.stop f := by
  refine ⟨?_,h.good.span_bound h.engine.valid,fun _ _ hs ht l =>
    (h.kick hs ht l).antitone h.ok.huge.poly_log_le⟩
  refine Ev.and (h.good.fits.mono Grid.Fits.start_le_stop) ?_
  apply ev_forall.mpr
  intro t
  apply ev_imp.mpr
  intro ht
  exact filter_all _ => ⟨¡(h.trip.track_nonzero ht),
    (¡(h.inside ht).lt).le.trans ¡h.endpt.le⟩

omit h in
lemma interpolates {w : Hy Walk} (h : Admission C g₀ F G w 0.13261)
    (top : Ev (C.top ≤ 1.6)) :
    ∃ f' : Hy Track, Interpolates g₀ G w f' := by
  refine ⟨_, h.travels, fun ht => (h.inside ht).lt.mono (·.le), ?_,
    fun hs ht => h.trip.err hs ht, ?_, ?_⟩
  · intro _ ht
    obtain ⟨e,r⟩ := h.band_time ht
    exact ⟨e,r.freq,r.lo.and (filter_all _ => (¡r.hi).trans ¡top)⟩
  · intro _ hi
    exact (h.input hi).bound_at ((h.input hi).ratio.1.mono level_le_sub)
  · intro _ hi
    exact (h.arrival hi).bound_at ((h.arrival hi).ratio.1.mono level_le_sub)

end Admission

/-! ## Discount -/

omit [Scale] [Clock] [Drum] in
lemma plan_std : Std YY Splan := by upar
omit [Scale] [Clock] [Drum] in
lemma plan_big : Ev (2 ≤ Splan) := by upar

@[instance_reducible] def makeLatency [Built] : Latency := ⟨2*Splan*(Geo.penalty + 2)+1⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Ch.Shop.makeLatency
attribute [local instance] makeLatency

section
variable [Built]

omit [Scale] [Clock] [Drum] in
lemma latency_std [BuiltOK] : Std YY wait :=
  plan_std.map₂ BuiltOK.std_layout
    (fun s l => 2*s*((↑l.toCircuit.nodes.card+10)+2)+1)

omit [Scale] [Clock] [Drum] in
lemma latency_ge : Ev (1 ≤ wait) := by
  change Ev (1 ≤ 2*Splan*(Geo.penalty + 2)+1)
  filter_upwards [plan_big] with _ h
  have : 0 < Splan := by linarith
  unfold Geo.penalty
  exact le_add_of_nonneg_left (by positivity)

end

/-- Admission with specified endpoint exponents. -/
structure Passage (C : Hy Studio) (g : Hy Met) (F : Hy Sym)
    (G : Hy Grid) (w : Hy Walk) (d α β : Hy ℝ) : Prop extends Admission C g F G w d where
  first : Studio.Range C ‖(w.first G).2‖ α
  last_freq : Studio.Range C ‖(w.last g G).2‖ β

namespace Passage

variable {C : Hy Studio} {g : Hy Met} {F : Hy Sym} {G : Hy Grid} {w : Hy Walk}
  {d α β : Hy ℝ} (h : Passage C g F G w d α β)
include h
local notation "f" => w.track g G

lemma first_inside {y : Hy (V 3)}
    (hy : Ev (‖(w.first G).1 - y‖ ≤ ‖(w.first G).2‖ ^ (-0.45 : ℝ))) :
    Inside d y := by
  have e := h.inside h.travels.left
  refine e.nearby (((Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans_strict
    (price_tiny h.ok h.first)).antitone level_le_sub)
  simpa only [Walk.first, Walk.track_start] using hy

lemma start : Studio.Range C ((f).freq G.start) α := by
  simp only [Track.freq, Walk.track_start]
  exact h.first

lemma stop : Studio.Range C ((f).freq G.stop) β :=
  h.last_freq.of_same h.ok h.last.symm.left_pos (h.last.ratio.symm.mono level_le_sub)

variable [ClockOK] [Built] [Geo.TravelAPI]

lemma discount {t : Hy ℝ} (ht : Ev (t ∈ G.window)) :
    Geo.Discount G.start t f :=
  Geo.TravelAPI.discount ((h.trip.near h.travels.left).alive h.alive)
    (h.travels.mono (.of_forall le_rfl) ht.left ht.right)

lemma ceiling {t e : Hy ℝ} (ht : Ev (t ∈ G.window))
    (r : Studio.Range C ((f).freq t) e) : Ev (e ≤ α) := by
  have s := (h.discount ht).slow.mono h.ok.huge.poly_log_le
  have e := ((r.scale h.ok).2.trans s).trans (h.start.scale h.ok).1
  simpa only [neg_le_neg_iff] using
    (h.ok.rpow_le_rpow (r.std.map (-·)) (h.first.std.map (-·))).mp e

lemma dec : Ev (β ≤ α) := h.ceiling h.travels.right h.stop

lemma step {i : Hy ℕ} (hi : Ev (i ∈ G.steps)) :
    ∃ e : Hy ℝ, Studio.Range C ‖(w i).2‖ e ∧ Ev (e ≤ α) := by
  obtain ⟨e,r⟩ := h.band hi
  have g := (h.input hi).symm
  exact ⟨e, r, h.ceiling (h.first_mem hi)
    (r.of_same h.ok g.left_pos (g.ratio.mono level_le_sub))⟩

lemma brief (ha : Ev (α ≤ 1.1)) : Ev (G.span < (wait - 1)*L) := by
  by_contra hh'
  have b : Ev ((wait-1)*L ≤ G.stop - G.start) := (ev_not.mpr hh').mono le_of_not_gt
  have gap : Ev (hh ^ (-Geo.penalty) * Real.exp (-(G.stop-G.start)/(2*Splan))
      ≤ hh ^ (2 : ℝ)) := by
    filter_upwards [h.ok.pos,b,plan_big] with i p b s
    change (2*Splan*(Geo.penalty + 2)+1-1)*Real.log hh⁻¹ ≤ _ at b
    rw [add_sub_cancel_right, Real.log_inv] at b
    rw [Real.rpow_def_of_pos p, Real.rpow_def_of_pos p, ← Real.exp_add, Real.exp_le_exp,
      ← le_sub_iff_add_le', div_le_iff₀ (by linarith only [s])]
    linarith only [b]
  apply h.stop.huge h.ok
  refine (h.discount h.travels.right).decay.trans ?_
  have le : hh ^ (-Geo.penalty) * Real.exp (-(G.stop-G.start)/(2*Splan)) ≲[sub] hh ^ (2 : ℝ) :=
    .of_le (filter_all _ => mul_nonneg (¡(h.ok.rpow_pos _)).le (Real.exp_pos _).le) gap
  refine ((h.start.scale h.ok).1.mul le).trans ?_
  refine .of_le (filter_all _ => mul_nonneg (¡(h.ok.rpow_pos _)).le (¡(h.ok.rpow_pos _)).le) ?_
  filter_upwards [ha,h.ok.pos,h.ok.lt_one] with i a p e
  rw [← Real.rpow_add p]
  exact Real.rpow_le_one p.le e.le (by linarith)

end Passage

open WKB
attribute [local instance] makeGait makeMaster makeSoundstage

namespace Negative

variable [Attic] [Green] [VaultOK] [ClockOK] [DrumOK] [CbLow] [ActualLease]
variable {q : Hy Roll} {G : Hy Grid} {imp : Hy Bool} {w : Hy Walk} {M : Hy Masks}
  (h : Negative q)
include h

lemma admit_wide {d : Hy ℝ} (good : Grid.Good G q.big)
    (walk : Ev (WalkOK q.g q.wide M imp G w))
    (last : Inside d (w.last q.g G).1) :
    Admission q.big q.g q.wide G w d := by
  have e : NearTime q.l q.big.lo := by
    apply NearTime.of_lim h.ok
    simpa only [Roll.big, sub_right_comm _ (1:ℝ), sub_self] using
      (Std.const (k:=YY) (0-1:ℝ)).level_bound
  have a := e.alive h.showing.left
  refine ⟨h.engine_wide,?_,a,recess_g₀ a,good,⟨imp,walk.mono (·.one)⟩,last⟩
  intro _ _ _ hs ht he
  have p := h.near.medium.ray (e.trans hs) ht he
  unfold metric at p
  unfold g₀ metric
  exact p.trans_strict (h.ok.strict_rpow n_rate.std n_rate.pos)

lemma admit (good : Grid.Good G q.small)
    (walk : Ev (WalkOK g₀ q.narrow M imp G w)) :
    Admission q.small g₀ q.narrow G w 0.13261 := by
  refine ⟨h.engine,?_,h.showing.left,recess_g₀ h.showing.left,good,⟨imp,walk.mono (·.one)⟩,?_⟩
  · intro s t e _ _ _
    simp [phaseErr]
    ugrow []
  refine .of (.const Rcpu) (.const _) (.of_forall (by norm_num))
    (.of_forall (by norm_num [Rcpu])) ?_
  filter_upwards [walk,good.fits,h.cut] with _ walk hf cut
  have a := (walk.gate _ hf.last_mem).aperture
  rw [Roll.narrow] at a
  exact ((cut _).1 a).2.le

end Negative
end Walks

/-! ## Products matching to leading order -/

open WKB WJ WJ.LC

/-- At standard parts the complex matrix is the target with
a possible fade factor. -/
def Dim (x : Hy Mtx) (y : Hy RealM) : Prop :=
  Warm (fun z => ∃ r ∈ Fade, z.1 = r • castM z.2) (x,y)

namespace Dim
open scoped Ultra.LocalTactic

variable {x x' : Hy Mtx} {y y' : Hy RealM} {r : Hy ℝ}

lemma of (hr : Ev (r ∈ Fade)) (hy : Lim ‖y‖) (hx : ‖x - r • castM y‖ ≺[sm] 1) :
    Dim x y := by
  have c : Continuous castM := castM.toLinearMap.continuous_of_finiteDimensional
  unfold Dim
  have a := Warm.of_compact (.const Fade) (.of_forall (by intro; exact isCompact_Icc)) hr
  have f : Continuous (fun z : ℝ × RealM => (z.1 • castM z.2,z.2)) :=
    (continuous_fst.smul (c.comp continuous_snd)).prodMk continuous_snd
  refine (warm_map (fun z => (z.1 • castM z.2,z.2)) (a.prodMk (Warm.of_lim hy))
    (.of_forall fun z h => ⟨⟨_,h.1,rfl⟩, f.continuousAt⟩)).perturb ?_
  simpa only [Prod.mk_sub_mk,sub_self,Prod.norm_mk,norm_zero,
    max_eq_left (norm_nonneg _)] using hx

lemma change (h : Dim x y) (e : ‖y - y'‖ ≺[sm] 1) : Dim x y' := by
  unfold Dim at *
  apply h.perturb
  simpa only [Prod.mk_sub_mk,sub_self,Prod.norm_mk,norm_zero,
    max_eq_right (norm_nonneg _)] using e.norm_gap_symm

lemma one : Dim 1 1 :=
  Warm.of_std (.const _) (.of_forall ⟨1,⟨zero_le_one,le_rfl⟩,by rw [one_smul,map_one]⟩)

lemma congr (h : Dim x y) (ex : Ev (x = x')) (ey : Ev (y = y')) : Dim x' y' :=
  Warm.congr h (filter_all _ => Prod.ext ¡ex ¡ey)

lemma mul (h : Dim x y) (h' : Dim x' y') : Dim (x * x') (y * y') := by
  unfold Dim at *
  refine warm_map (fun z => (z.1.1 * z.2.1, z.1.2 * z.2.2)) (h.prodMk h')
    (.of_forall ?_)
  rintro _ ⟨⟨x,y⟩,x',y'⟩
  dsimp only
  rintro ⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩
  exact ⟨⟨a*b,⟨mul_nonneg ha.1 hb.1,(mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩,
    by rw [map_mul,mul_smul,smul_mul_assoc,mul_smul_comm]⟩,by fun_prop⟩

lemma bound (h : Dim x y) : Ev (‖x‖ < ‖castM y‖ + 1) := by
  have c : Continuous castM := castM.toLinearMap.continuous_of_finiteDimensional
  unfold Dim at h
  refine h.ev (Q := fun z => ‖z.1‖ < ‖castM z.2‖ + 1) (.const _) (.of_forall ?_)
  rintro _ ⟨x,y⟩
  dsimp only
  rintro ⟨a,ha,rfl⟩
  refine (isOpen_lt continuous_fst.norm
    (((c.comp continuous_snd).norm).add continuous_const)).mem_nhds ?_
  change ‖a • castM y‖ < ‖castM y‖ + 1
  rw [norm_smul, Real.norm_of_nonneg ha.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ha.2).trans_lt (lt_add_one _)

lemma lift {A : Hy (ℕ → Mtx)} {Y : Hy (ℕ → RealM)} {a b : Hy ℕ}
    (ab : Ev (a ≤ b)) (len : Lim ↑(b-a))
    (base : Ev (Y a = 1))
    (step : ∀ i : Hy ℕ, Ev (a ≤ i ∧ i < b) →
      ∃ y : Hy RealM, Dim (A i) y ∧ Ev (Y (i+1) = y * Y i)) :
    Dim (liftProd A a b) (Y b) := by
  have loc : Local YY (fun n : Hy ℕ =>
      Ev (a+n ≤ b) → Dim (liftProd A a (a+n)) (Y (a+n))) := by
    show_local
  have eq : Ev (a+(b-a) = b) := ab.mono (Nat.add_sub_cancel' ·)
  refine Dim.congr (loc.induction ?_ ?_ (b-a) (Budget.natCast_level_iff.mp len)
    (eq.mono (·.le))) (eq.mono (fun e => congrArg _ e)) (eq.mono (fun e => congrArg _ e))
  · exact fun _ => one.congr (.of_forall (liftProd_self _ _).symm) (base.mono (·.symm))
  · intro n _ ih hn
    obtain ⟨y,k,e⟩ := step (a+n) (hn.mono fun h => ⟨Nat.le_add_right ..,h⟩)
    refine (k.mul (ih (hn.mono (Nat.le_of_succ_le ·)))).congr ?_ (e.mono (·.symm))
    exact .of_forall (liftProd_last _ (Nat.le_add_right ..)).symm

end Dim

section
variable {s t : Hy ℝ} {e f : Hy Phase} {l : Hy Coeff}

private lemma Deck.unit_amp (h : Deck l s) (u : Soon s t) (he : ‖e.2‖ ≐[sm] 1)
    (m : ‖e-f‖ ≺[sm] 1) :
    ‖transport0 l s e t - transport0 l s f t‖ ≺[sm] 1 := by
  refine (mini_lip (f := fun e => transport0 l s e t) ?_ m).trans_strict m
  intro z hz
  have p : ‖z.2‖ ≐[sm] 1 :=
    (Budget.SameOrder.norm_of_close ((vbTiny hz).2.trans_bound he.2)).trans he
  apply low_derivative
  intro _ _
  exact (((h.cast (θ := (0 : Hy ℝ))).amp_edge (e := z) u p).lower
    (.of_forall (by intro; decide))).pull
      (f := fun q => (0,s,t,q)) (.prod .const (.prod .const (.prod .const .id)))

lemma Deck.amp_gap (h : Deck l s) (u : Soon s t) (he : Ev (e.2 ≠ 0))
    (m : phaseErr ‖e.2‖ e f ≺[sm] 1) :
    ‖transport0 l s e t - transport0 l s f t‖ ≺[sm] 1 := by
  obtain ⟨c,pos,v,w⟩ := normalize he
  have d := h.unit_amp (e := rescale c e) (f := rescale c f) u v
    ((Deck.phaseErr_same (he.mono fun p => norm_pos_iff.mpr p) w).2.trans_strict m)
  refine (Budget.Bound.of_ev_eq ?_).trans_strict d
  exact pos.mono fun p => by rw [transport0_rescale p, transport0_rescale p]

variable [Scale] [Fact Scale.Ok] [Gait] {l' : Hy Coeff} {a : Hy ℝ} {C : Hy Pool}

private lemma still_amp (u : Soon s t) (v : ‖e.2‖ ≐[sm] 1) :
    Still s (s,t,e) (fun l z => transport0 l z.1 z.2.2 z.2.1) := by
  intro E _ _ _ L p h
  exact ((h.amp_edge (e := e) u v).hue
    ((h.deck.transport0_lim (norm_ne v) u).mono level_le_sub)).lower Parade.margin_paper

lemma Dew.amp_gap (h : Dew C l s) (g : Gate C) (r : Rate a)
    (i : Dye (l'-l) s a) (u : Soon s t) (he : Ev (e.2 ≠ 0)) :
    ‖transport0 l' s e t - transport0 l s e t‖ ≺[sm] 1 := by
  obtain ⟨c,pos,v,_⟩ := normalize he
  have b := ((still_amp (e := rescale c e) u v).difference g h r i).val
  change ‖transport0 l' s (rescale c e) t - transport0 l s (rescale c e) t‖ ≲[sub] hh ^ a at b
  refine ((Budget.Bound.of_ev_eq ?_).trans_strict
    (b.trans_strict (scaleOk.strict_rpow r.std r.pos))).antitone level_le_sub
  exact pos.mono fun p => by rw [transport0_rescale p, transport0_rescale p]

end

attribute [local instance] makeGait makeMaster makeMasterSym makeGraphite

section Projector
variable [Scale] [Attic] [Clock] [Drum] [Green]
variable {q : Hy Roll}

omit [Green] in
lemma Roll.screen : Ev (q.narrow.S = front (lc 0)) := by
  unfold narrow; exact .of_forall rfl

variable [VaultOK] [ClockOK] [DrumOK] [CbLow] [ActualLease]

omit [Green] in
lemma base_deck {s : Hy ℝ} (a : Alive s) : Deck refC s :=
  letI := Fact.mk a.ok
  (shell_base a).plain.deck

namespace Negative

variable (h : Negative q)
include h

lemma factor {s t e : Hy ℝ} {p : Hy Phase} {x : Hy (V 3)}
    (slot : Ev (q.small.Slot s t)) (r : Studio.Range q.small ‖p.2‖ e)
    (hx : Ev (‖x‖ ≤ 1))
    (pos : Ev (p.1 = q.narrow.S.y s t x p.2)) (imp : Hy Bool) :
    Dim (q.narrow.factor imp s t x p.2) (transport0 refC s p t) := by
  let := Fact.mk h.ok
  let K : Hy ℝ := ‖p.2‖
  let k : Hy (V 3) := K⁻¹ • p.2
  have kp : Ev (0 < K) := r.pos
  have eq : Ev (K • k = p.2) := kp.mono fun hp => smul_inv_smul₀ hp.ne' _
  have kn : ‖k‖ ≐[sm] 1 := .of_ev_eq (kp.mono fun hp => by
    dsimp [k,K] at *
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne'])
  have test : Studio.Test q.small K e s t x k := ⟨r,slot,hx,kn⟩
  have j := (h.engine.test test).jac
  have rd := Closeup.render (imp := imp) ⟨h,r,slot,test.asking⟩
  let A₀ : Hy Mtx := aScale K q.narrow.a imp (s,t,x,k)
  let J : Hy ℝ := q.narrow.S.J s t x p.2
  have jac : J ≐[sm] 1 :=
    (Budget.SameOrder.of_ev_eq (eq.mono fun e => congrArg _ e.symm)).trans j
  have ne : Ev (J ≠ 0) := by ugrow [jac]
  have ps : Ev (p.2 ≠ 0) := r.pos.mono fun p => norm_pos_iff.mp p
  have a := (h.engine.valid.near_start slot).alive h.showing.left
  have lim := (base_deck a).transport0_lim ps (h.engine.valid.short slot)
  by_cases pulse : Ev (imp = true)
  · refine Dim.of (.of_forall (show (0:ℝ) ∈ Fade from ⟨le_rfl,zero_le_one⟩)) lim ?_
    simp only [zero_smul, sub_zero]
    have e : Ev (K * ‖q.narrow.factor imp s t x p.2‖ = |J⁻¹| * ‖A₀‖) := by
      filter_upwards [eq,pulse,kp] with _ eq i kp
      simp only [Sym.factor,norm_smul,A₀,aScale,i,ite_true,onScale,eq,
        Real.norm_eq_abs,abs_of_pos kp]
      exact mul_left_comm ..
    have b : ‖A₀‖ ≲[sm] 1 := rd.lim kn
    have l : 1 ≺[sm] K := (r.huge h.ok).antitone level_le_sub
    ugrow [e,jac,b,l]
  obtain ⟨c,hc,b⟩ := rd.tinted.value
  refine Dim.of hc lim ?_
  have m := b.trans_strict (h.ok.strict_rpow (r.std.map (fun e => 0.9 * e))
    (r.epos.mono fun e => mul_pos (by norm_num) e))
  let T₀ : Hy Mtx := lead (lc 0) imp (s,t,x,k)
  have m' : ‖A₀ - c • T₀‖ ≺[sm] 1 := m.antitone level_le_sub
  have v : Ev (T₀ = J • castM (transport0 refC s p t)) := by
    filter_upwards [kp,eq,ev_not.mpr pulse,pos,Roll.screen (q:=q)] with _ kp eq i pos screen
    have a : lead (lc 0) imp (s,t,x,p.2) = T₀ := by
      rw [← eq,lead_smul kp,ite_eq_right i,one_smul]
    rw [←a]
    simp only [lead,ite_eq_right i,one_smul,←screen,←pos]
    rfl
  have d : Ev (‖q.narrow.factor imp s t x p.2 - c • castM (transport0 refC s p t)‖ =
      |J⁻¹| * ‖A₀ - c • T₀‖) := by
    filter_upwards [ne,v,eq,ev_not.mpr pulse] with _ ne v eq i
    rw [v,←Real.norm_eq_abs,←norm_smul,smul_sub,smul_comm _ c,inv_smul_smul₀ ne]
    simp only [A₀,aScale,ite_eq_right i,one_smul,onScale,eq]
    rfl
  ugrow [d,m',jac]

/-- On a limited block, leading product follows a single exact ray up to a fade. -/
lemma run {G : Hy Grid} {w : Hy Walk} {imp : Hy Bool}
    (good : Grid.Good G q.small) (len : Lim G.span)
    (walk : Ev (WalkOK g₀ q.narrow 1 imp G w)) :
    ∃ e : Hy Phase, Ev (e.2 ≠ 0) ∧
      (∀ t : Hy ℝ, Ev (t ∈ G.window) → Inside 0.13261 (ray g₀ G.start e t).1) ∧
      Dim (w.prod g₀ q.narrow imp G) (transport0 refC G.start e G.stop) := by
  have p := h.admit good walk
  let f : Hy Track := w.track g₀ G
  let e : Hy Phase := f G.start
  have es : Ev (e.2 ≠ 0) := p.trip.track_nonzero p.travels.left
  have start := p.trip.near p.travels.left
  have tiny := p.trip.track_tiny p.travels.left
  have kick {t : Hy ℝ} (ht : Ev (t ∈ G.window)) :=
    p.trip.kick p.travels.left ht (between len (ht.mono (fun ht => Icc_subset_uIcc ht)))
  refine ⟨e,es,fun t ht => (p.inside ht).nearby
    (((kick ht).symm.xgap.trans_strict tiny).antitone level_le_sub),?_⟩
  have art := art_base h.showing.left
  have al {t : Hy ℝ} (ht : Ev (t ∈ G.window)) := art.along start (p.trip.near ht) es
  refine Dim.lift (Y := fun i => transport0 refC G.start e (G.time i))
    (good.lt.mono (·.le)) ((good.short_iff h.engine.valid).mp len)
    ((al p.travels.left).mono fun a => transport0_self a.lives.start) ?_
  intro i hi
  have im : Ev (i ∈ G.steps) := by simpa only [Grid.mem_steps] using hi
  have ti := p.first_mem im
  have tj := p.last_mem im
  obtain ⟨_,r⟩ := p.band im
  have hx : Ev (‖(w.arrival g₀ G i).1‖ ≤ 1) :=
    (p.inside_arrival im).lt.mono fun i => (norm_le_rad _).trans (i.le.trans (by norm_num))
  have di := h.factor (good.slot im) r hx
    (filter_all _ => (¡walk).pos _ ¡im) (G.pulse imp i)
  have u := h.engine.valid.short (good.slot im)
  have d := base_deck ((p.trip.near ti).alive h.showing.left)
  have a := p.input im
  have b := (kick ti).symm
  have dj := di.change (d.amp_gap u a.left ((a.bound.trans_strict
    (p.trip.track_tiny ti)).antitone level_le_sub))
  refine ⟨_,dj.change (d.amp_gap u b.left
    ((b.bound.trans_strict tiny).antitone level_le_sub)),?_⟩
  change Ev (_ = transport0 _ _ (ray g₀ G.start e _) _ * _)
  unfold g₀ metric
  exact filter_all _ => ((¡(al ti)).cocycle0 ¡(al tj)).symm

end Negative
end Projector

/-! ## Uniform budget by comparison with a clean station

Angle gives uniform control at all durations for exact clean ray segments
staying in the interior. Its frequency-ratio hypothesis follows from
`TravelAPI`: the exact clean ray is itself a track for the actual medium
since it suffices to compare flow over limited durations. On each
limited block we can replace actual transport by clean transport
along the clean ray — the constant for this replacement need **not**
be uniform over blocks, as we only need matching standard parts.
Uniformize the clean budget **first** and obtain the sharp
block hypothesis.
-/

def targetRate : Hy ℝ := 1 + 1 / Splan

lemma rate_pos : Ev (0 < targetRate) := by
  filter_upwards [plan_big] with _ p
  have : 0 < Splan := by linarith
  unfold targetRate; positivity

lemma cast_bound (y : Hy RealM) : ‖castM y‖ ≲[sm] ‖y‖ := by
  let f := castM.toLinearMap.toContinuousLinearMap
  have h : Ev (‖castM y‖ ≤ ‖f‖ * ‖y‖) := .of_forall (f.le_opNorm _)
  apply (Budget.Bound.of_le (.of_forall (norm_nonneg _)) h).trans
  ugrow [(Std.const (k:=YY) ‖f‖).level_bound]

private lemma target_amp {d r : Hy ℝ} {y : Hy RealM}
    (m : Lim ‖Real.exp (-d) • y‖)
    (w : r ≲[sm] Real.exp ((1.2 / Splan)*d)) (p : Ev (0 ≤ d)) :
    ‖castM (√r • y)‖ ≲[sm] Real.exp (targetRate*d) := by
  apply (cast_bound _).trans
  simp only [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have b : ‖y‖ ≲[sm] Real.exp d := by
    simp only [Lim,norm_smul,Real.norm_eq_abs, Real.exp_neg] at m
    ugrow [m, show Ev (0 < Real.exp d) from .of_forall (Real.exp_pos _)]
  have a : √r ≲[sm] Real.exp ((1.2/Splan)*d / 2) := by
    have h : Ev (√r * √r ≤ |r|) :=
      .of_forall (by
        intro; rw [←pow_two, Real.sq_sqrt']; exact max_le (le_abs_self _) (abs_nonneg _))
    have e : Ev (Real.exp ((1.2/Splan)*d / 2) * Real.exp ((1.2/Splan)*d / 2) =
        Real.exp ((1.2/Splan)*d)) := .of_forall (by intro; rw [←Real.exp_add, add_halves])
    ugrow [w,h,e]
  refine (a.mul b).trans (.of_le (.of_forall (by intro; positivity)) ?_)
  filter_upwards [plan_big,p] with _ s p
  rw [← Real.exp_add, Real.exp_le_exp]
  have e : (1.2/Splan)/2 ≤ 1/Splan := by
    have : 0 < Splan := by linarith
    field_simp; norm_num
  unfold targetRate
  linarith only [mul_le_mul_of_nonneg_right e p]

private lemma mild_le {u v : Hy ℝ} (h : Ev (u ≤ v)) :
    Real.exp ((1.2/Splan)*(v-u)) ≲[sm] Real.exp |v-u| := by
  apply Budget.Bound.of_le (.of_forall (Real.exp_pos _).le)
  filter_upwards [plan_big,h] with _ s p
  rw [Real.exp_le_exp, abs_of_nonneg (sub_nonneg.mpr p)]
  exact mul_le_of_le_one_left (sub_nonneg.mpr p)
    ((div_le_one (by linarith)).mpr (by linarith))

private lemma ratio_discount [Built] [Scale] {s t : Hy ℝ} {g : Hy Met} {e : Hy Phase}
    (le : Ev (s ≤ t))
    (discount : ∀ u v : Hy ℝ, Ev (u ∈ Icc s t) → Ev (v ∈ Icc s t) → Ev (u ≤ v) →
      Geo.Discount u v (ray g s e)) :
    Ratio g s e t := by
  intro u v hu hv
  have iu : Ev (u ∈ Icc s t) := filter_all _ => uIcc_of_le ¡le ▸ ¡hu
  have iv : Ev (v ∈ Icc s t) := filter_all _ => uIcc_of_le ¡le ▸ ¡hv
  by_cases h : Ev (u ≤ v)
  · exact (discount u v iu iv h).forward.trans (.mul .rfl (mild_le h))
  · have h' := (ev_not.mpr h).mono le_of_not_ge
    exact (discount v u iv iu h').backward.trans (.mul .rfl
      ((mild_le h').trans (.of_ev_eq (.of_forall (by intro; rw [abs_sub_comm])))))

/-- Segment in the window and in the chamber. -/
structure Stays (C : Studio) (g : Met) (s : ℝ) (e : Phase) (t : ℝ) : Prop where
  lo : C.lo ≤ s
  le : s ≤ t
  hi : t ≤ C.hi
  mom : e.2 ≠ 0
  radius (u : ℝ) : u ∈ Icc s t → rad (ray g s e u).1 ≤ 0.13265

attribute [local instance] makeCartoonClose

open Stab
variable [Attic] [Bench] [Stock] [Scope] [Cal.Device] [Cal.DeviceOK] [Annual]
  [Cal.Program] [Built] [AnnualOK] [Drum] [DrumOK] [CbLow] [DrumClean] [VaultOK]
  [ActualLease] [CleanLease] [DrumForecast]

section
variable [Scale] {C : Hy Studio} {τ : Hy Trial} {s t : Hy ℝ} {e : Hy Phase}
local notation "g" => metric (clean τ)
variable (valid : Studio.Valid C) (ticket : Airing τ C.lo)
  (h : Ev (Stays C (metric (clean τ)) s e t))
include valid ticket h

lemma stays_travels : Travels g₀ s t (ray g s e) := by
  let := Fact.mk valid.ok
  have m := ((airing_seed ticket).makes C.lo).medium
  have near {u : Hy ℝ} (hu : Ev (u ∈ Icc s t)) : NearTime C.lo u :=
    valid.near_of (filter_all _ => ⟨(¡h).lo.trans (¡hu).1,(¡hu).2.trans (¡h).hi⟩)
  have ns := near (h.mono fun h => left_mem_Icc.mpr h.le)
  have nt := near (h.mono fun h => right_mem_Icc.mpr h.le)
  have ne := h.mono (·.mom)
  refine ⟨Ev.and (h.mono (·.le)) ?_,ns.symm.trans nt,?_⟩
  · refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
    exact (m.ray_nonzero ns (near hu) ne).and (filter_all _ => (¡h).radius _ ¡hu)
  intro u v hu hv lim
  have b := ticket.art_near.medium.ray (near hu) lim (m.ray_nonzero ns (near hu) ne)
  refine Budget.StrictBound.antitone ?_ valid.ok.huge.poly_log_le
  refine (Budget.Bound.of_ev_eq ?_).trans_strict (b.trans_strict
    (valid.ok.strict_rpow close_rate.std close_rate.pos))
  exact (m.ray_comp ns (near hu) (near hv) ne).mono fun e => by rw [e]; rfl

variable [AngleAPI] [Geo.TravelAPI]

lemma stays_bound :
    ‖castM (transport0 (clip (clean τ)) s e t)‖ ≲[sm] Real.exp (targetRate*(t-s)) := by
  let := Fact.mk valid.ok
  have a := (airing_seed ticket).makes C.lo
  have tr := stays_travels valid ticket h
  have ne := h.mono (·.mom)
  have ns := valid.near_of (h.mono fun h => ⟨h.lo,h.le.trans h.hi⟩)
  have nt := valid.near_of (h.mono fun h => ⟨h.lo.trans h.le,h.hi⟩)
  have r : Ratio g s e t := by
    refine ratio_discount tr.le (fun _ _ hu hv huv => ?_)
    exact Geo.TravelAPI.discount ((ns.trans (tr.dur tr.left hu)).alive ticket.alive)
      (tr.mono hu.left huv hv.right)
  have thro : Ev (Through g Ch.strip s e t) := by
    filter_upwards [h,a.medium.lives ns nt ne] with _ h l
    refine ⟨l,fun u hu => ?_⟩
    rw [uIcc_of_le h.le] at hu
    simp only [Ch.strip, mem_ofPred, sp_tx]
    exact lt_of_le_of_lt (h.radius u hu) (by norm_num)
  unfold transport0
  refine target_amp ((angle (airing_seed ticket) thro r).lim_spark tr.le) ?_
    (tr.le.mono sub_nonneg.mpr)
  have b := (Geo.TravelAPI.discount (ns.alive ticket.alive) tr).backward
  simp only [Track.freq, ray_self] at b
  have se := a.speed ns ne
  have st := a.speed nt (a.medium.ray_nonzero ns nt ne)
  unfold metric at st b
  ugrow [se,st,b]

omit h in
lemma max_budget :
    ∃ B : Hy ℝ, Lim B ∧ Ev (0 < B) ∧
      ∀ s t : Hy ℝ, ∀ e : Hy Phase, Ev (Stays C g s e t) →
        Ev (‖castM (transport0 (clip (clean τ)) s e t)‖ ≤
          B * Real.exp (targetRate*(t-s))) := by
  obtain ⟨B,b,p,v⟩ := (sm).uniform (fun z : ℝ × Phase × ℝ => Stays C g z.1 z.2.1 z.2.2)
    (fun z => ‖castM (transport0 (clip (clean τ)) z.1 z.2.1 z.2.2)‖)
    (fun z => Real.exp (targetRate*(z.2.2-z.1))) (fun _ h => stays_bound valid ticket h)
  simp only [abs_norm, Real.abs_exp] at v
  exact ⟨B,by unfold Lim; rwa [Budget.bound_one],p,fun s t e h => filter_all _ => (¡v) (s,e,t) ¡h⟩

end

variable [Green]

namespace Negative
variable [Scale] {q : Hy Roll} (h : Negative q)
include h

lemma run_clean {τ : Hy Trial} (take : Airing τ q.small.lo)
    {G : Hy Grid} {w : Hy Walk} {imp : Hy Bool}
    (good : Grid.Good G q.small) (len : Lim G.span)
    (walk : Ev (WalkOK g₀ q.narrow 1 imp G w)) :
    ∃ e : Hy Phase, Ev (Stays q.small (metric (clean τ)) G.start e G.stop) ∧
      Dim (w.prod g₀ q.narrow imp G) (transport0 (clip (clean τ)) G.start e G.stop) := by
  obtain ⟨e,ne,inside,d⟩ := h.run good len walk
  let := Fact.mk h.ok
  have ns : NearTime q.small.lo G.start :=
    h.engine.valid.near_of (good.fits.mono fun i => ⟨i.lo_le,i.start_le_stop.trans i.le_hi⟩)
  refine ⟨e,?_,d.change
    ((airing_seed take).dew.amp_gap gate close_rate (dye_against take ns) len ne)⟩
  have radius : Ev (∀ u ∈ G.window, rad (ray (metric (clean τ)) G.start e u).1 ≤ 0.13265) := by
    refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
    have b := take.art_near.medium.ray ns (between len (hu.mono (Icc_subset_uIcc ·))) ne
    have x := ((phaseErr_bound_iff (ne.mono fun h => norm_pos_iff.mpr h)).mp b).1
    have a := (inside u hu).nearby
      ((x.trans_strict (h.ok.strict_rpow close_rate.std close_rate.pos)).antitone level_le_sub)
    exact a.lt.mono fun e => e.le.trans (by norm_num)
  exact filter_all _ => ⟨(¡good.fits).lo_le,(¡good.fits).start_le_stop,
    (¡good.fits).le_hi,¡ne,¡radius⟩

lemma sharp [AngleAPI] [Geo.TravelAPI] :
    Sharp q.small g₀ q.narrow targetRate where
  std := plan_std.map (fun s => 1+1/s)
  pos := rate_pos
  bound _ good := by
    let τ : Hy Trial := actual (cal.label (cal.cycle q.small.lo))
    have take : Airing τ q.small.lo := ⟨h.showing.left,.of_forall rfl⟩
    obtain ⟨B,b,p,v⟩ := max_budget h.engine.valid take
    refine ⟨B+1,(show B ≲[sm] 1 from b).add .rfl,p.mono (by intro _ p; positivity),?_⟩
    intro i j ij len imp w walk
    obtain ⟨e,t,d⟩ := h.run_clean take (good.sub ij) len walk
    filter_upwards [v _ _ _ t,d.bound,t,rate_pos] with _ a d t r
    rw [add_mul, one_mul]
    exact d.le.trans (add_le_add a (Real.one_le_exp
      (mul_nonneg r.le (sub_nonneg.mpr t.le))))

end Negative

theorem makeSketch [AngleAPI] [Geo.TravelAPI] [Volume] [Act2] : SketchAPI where
  exists_sketch h b := sketch_exists h b
  showing := by intro; apply every_sketch; exact fun _ h => h.showing
  border := by intro; apply every_sketch; exact fun _ h => h.border
  engine := by intro; apply every_sketch; exact fun _ h => h.engine
  sharp := by intro; apply every_sketch; exact fun _ h => h.sharp
  S := by intro; apply every_sketch; exact fun _ _ => Roll.screen
  χ := by
    intro
    apply every_sketch
    intro _ _
    unfold Roll.narrow
    exact .of_forall rfl
  render := by
    intro
    apply every_sketch
    intro _ h _ _ _ _ _ _ r slot ask _
    let := Fact.mk h.ok
    exact Closeup.render ⟨h,r,slot,ask⟩
  interpolates := by
    intro
    apply every_sketch
    intro _ h _ _ _ _ good walk
    exact (h.admit good walk).interpolates (.of_forall le_rfl)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Ch.Shop.makeSketch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Shop
