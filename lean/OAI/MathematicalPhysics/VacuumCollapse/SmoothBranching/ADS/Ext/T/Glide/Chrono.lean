module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Binnacle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.Scenario
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Aim
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Observe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Swift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Station recursion

ADS placement along the infinite iteration; anticipating the
choices for main before even having the schedule. Each issue
uses an annulus made on a finalization. Station zero is always the
one already chosen with the naked glider.

* `Draft`: station recursion in **real** data. After picking a station,
  offset for target depth; this gives the center near which to pick
  the next. Strips for the eventual origin nest. We can do this forever,
  using the unconditional bound from `Slope.Theory` (even if we don't
  know success of the arithmetic selection).
* In an appropriate zoom: `found_pass` uses the guarantee of success,
  `resolve` thus verifies all placement conditions in that zoom.
* `Issue`: scheduling at the block. Warm run for the seed (even before
  choosing origin), then draft gives the actual run. Anticipation uses
  agreement through standard indices, with widths beating every price.
* `dawn` before schedule; `noon` and `privateIssue` for writing.
* `Checks` and `Cache`: raw and extra conditions for the compact step.
* `solved`, `station` and guarantees in scenarios of the iteration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Chrono

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra ZoomCalc.Cart Stage Filter
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Swift

set_option genSizeOf false
set_option genInjectivity false

private theorem reset_eq [Zoom] (r : Hy (Ann ℝ)) (p q : Hy ℝ)
    (e : (Ann.shadow (Binnacle.set r p)).pdag = (Ann.shadow (Binnacle.set r q)).pdag) :
    Ann.shadow (Binnacle.set r p) = Ann.shadow (Binnacle.set r q) := by
  unfold Ann.shadow Binnacle.set at *
  dsimp only at *
  rw [e]

section
variable [Request] [Design] [Forecast]

/-- Target junction depth as a function of the new frequency. -/
def target (m : Menu) (F : ℝ) := F ^ (-Spot.w m)

/-- Accuracy of junction depth. -/
def Depth (b : Ann ℝ) (z : Spot ℝ) (m : Menu) (F : ℝ) : Prop :=
  |b.x z.pJ - target m F| ≤ F⁻¹

section
variable [Slope.Theory]

/-- Evidence for a non-initial placement. -/
def Found (b : Ann ℝ) (z : Spot ℝ) (m : Menu) (X : ℝ) : Prop :=
  ∃ y, |b.pdag - y| ≤ X⁻¹ / b.a ∧ z = Slope.Theory.pick b.toSpine m X y

/-- Raw invariant. -/
structure At (b : Ann ℝ) (z : Spot ℝ) (m : Menu) (X F : ℝ) (i : ℤ) : Prop where
  depth : Depth b z m F
  found : 0 < i → Found b z m X

omit [Slope.Theory] in
theorem target_le (m : Menu) {X : ℝ} (h : 1 ≤ X) :
    target m (X ^ m.ratio) ≤ (X ^ 2)⁻¹ := by
  unfold target
  have xpos := zero_lt_one.trans_le h
  rw [←Real.rpow_natCast_mul xpos.le]
  rw [←Real.rpow_natCast X 2, ←Real.rpow_neg xpos.le]
  exact Real.rpow_le_rpow_of_exponent_le h (by eprice [])

/-- Frequencies for one schedule. -/
structure Trail where
  page : ℕ → Menu
  X : ℕ → ℝ
  shift (n) : X (n+1) = X n ^ (page n).ratio

/-- Data for the recursion. -/
structure Draft extends Trail where
  r : Ann ℝ
  z : Spot ℝ

namespace Draft
variable (d : Draft)

structure Valid : Prop where
  start : 10 ≤ d.X 0
  pos : 0 < d.r.a
  le : d.r.a ≤ 2
  near : |d.z.pJ - d.r.p₀| ≤ 1 / (8 * d.X 0)

def pick (n : ℕ) (c : ℝ) :=
  if n = 0 then d.z else Slope.Theory.pick d.r.toSpine (d.page n) (d.X n) c

def aim (n) := target (d.page n) (d.X (n+1))

def center : ℕ → ℝ
  | 0 => d.r.p₀
  | n+1 => (d.pick n (center n)).pJ - d.aim n / d.r.a

def choose (n) := d.pick n (d.center n)
def spots (i : ℤ) := d.choose i.toNat

def radius (n) := (d.X n)⁻¹ / d.r.a
def strip (n) := Metric.closedBall (d.center n) (d.radius n)

theorem mem (p n) : p ∈ d.strip n ↔ |p - d.center n| ≤ d.radius n := by
  rw [strip,Metric.mem_closedBall,Real.dist_eq]

open Classical in
def origin : ℝ :=
  if h : ∃ p, ∀ n, p ∈ d.strip n then h.choose else d.r.p₀

def write : Ann ℝ := { d.r with pdag := d.origin }

variable {d}
namespace Valid

omit [Slope.Theory] in
theorem ten (h : d.Valid) (n) : 10 ≤ d.X n := by
  induction n with
  | zero => exact h.start
  | succ n ih =>
    rw [d.shift]
    exact ih.trans (le_self_pow₀ (by linarith) (by have := (d.page n).one_lt_ratio; omega))

omit [Slope.Theory] in
theorem one (h : d.Valid) (n) : 1 < d.X n := (by norm_num : (1:ℝ) < 10).trans_le (h.ten n)

omit [Slope.Theory] in
theorem xp (h : d.Valid) (n) : 0 < d.X n := zero_lt_one.trans (h.one n)

omit [Slope.Theory] in
theorem radius (h : d.Valid) (n) : 0 < d.radius n := div_pos (inv_pos.mpr (h.xp n)) h.pos

theorem pick (h : d.Valid) (n) :
    |(d.choose n).pJ - d.center n| ≤ 1 / (8 * d.X n) := by
  cases n with
  | zero => exact h.near
  | succ n => exact Slope.Theory.bound _ _ _ (h.one _)

omit [Slope.Theory] in
theorem gain (h : d.Valid) (n) : (d.X n ^ 2)⁻¹ ≤ (d.X n)⁻¹ / 4 := by
  have p := h.xp n
  field_simp
  exact (by norm_num : (4:ℝ) ≤ 10).trans (h.ten n)

theorem strip (h : d.Valid) (n) : d.strip (n+1) ⊆ d.strip n := by
  have gain := div_le_div_of_nonneg_right (h.gain n) h.pos.le
  have v : d.radius (n+1) ≤ (d.X n)⁻¹ / 4 / d.r.a := by
    apply le_trans _ gain
    apply div_le_div_of_nonneg_right _ h.pos.le
    rw [d.shift]
    exact inv_anti₀ (sq_pos_of_pos (h.xp n))
      (pow_le_pow_right₀ (h.one n).le (d.page n).one_lt_ratio)
  have a : 0 < d.aim n := Real.rpow_pos_of_pos (h.xp _) _
  have t : d.aim n ≤ (d.X n ^ 2)⁻¹ := by
    rw [aim,d.shift]
    exact target_le _ (h.one n).le
  have s : dist (d.center (n+1)) (d.choose n).pJ ≤ (d.X n)⁻¹ / 4 / d.r.a := by
    rw [center,choose,Real.dist_eq,sub_sub_cancel_left,abs_neg,abs_of_pos (div_pos a h.pos)]
    exact div_le_div_of_nonneg_right (t.trans (h.gain n)) h.pos.le
  have r : dist (d.choose n).pJ (d.center n) ≤ (d.X n)⁻¹ / 2 / d.r.a := by
    rw [Real.dist_eq]
    apply le_trans (h.pick n)
    have x := h.xp n
    have p := h.pos
    field_simp
    linarith only [h.le]
  apply Metric.closedBall_subset_closedBall'
  refine (add_le_add v ((dist_triangle _ _ _).trans (add_le_add s r))).trans ?_
  unfold Draft.radius
  exact le_of_eq (by ring)

theorem bound (h : d.Valid) (n) : |d.origin - d.center n| ≤ d.radius n := by
  have e : ∃ p, ∀ n, p ∈ d.strip n := by
    obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      _ h.strip (fun i => ⟨_,Metric.mem_closedBall_self (h.radius i).le⟩)
      (isCompact_closedBall ..) (fun _ => Metric.isClosed_closedBall)
    exact ⟨p,Set.mem_iInter.mp hp⟩
  rw [Draft.origin, dite_eq_left e]
  exact (d.mem _ n).mp (e.choose_spec n)

theorem fill (h : d.Valid) (n) :
    At d.write (d.choose n) (d.page n) (d.X n) (d.X (n+1)) n where
  found hn := ⟨d.center n,h.bound n,by cases n <;> first | rfl | omega⟩
  depth := by
    have t := h.bound (n+1)
    rw [abs_sub_comm, Draft.radius, le_div_iff₀ h.pos] at t
    change |d.r.a * ((d.choose n).pJ - d.origin) - d.aim n| ≤ (d.X (n+1))⁻¹
    have e : d.r.a * ((d.choose n).pJ - d.origin) - d.aim n =
        (d.center (n+1) - d.origin) * d.r.a := by
      have p := h.pos
      rw [choose,center]
      field_simp
      ring
    rw [e,abs_mul,abs_of_pos h.pos]
    exact t

end Valid
end Draft

/-! ## Resolving a station -/

section

variable [Zoom] {w x : ℝ}

section
omit [Request] [Design] [Forecast] [Slope.Theory]

private theorem low {a} (p : Pos w a) : Low w a := by
  simpa only [neg_neg,inv_inv] using p.inv.inv (inv_ne_zero p.pos.ne')

/-- Strip radius in the zoom, vs the quiet band. -/
theorem narrow {a q : K} (wp : w ≤ x/1000) (hx : 0 < x)
    (pa : Pos w a) (pq : Pos w q) :
    mon x / a < q / 100 := by
  have p : Low w (q / 100) := by
    simpa only [sub_zero] using (low pq).div (Price.ofNat 100) (by norm_num)
  have e := ((Price.mon x).mul pa.inv).high (show w < x + -w by linarith)
  have h := e.abs_lt p
  rw [abs_of_pos (div_pos pq.pos (by norm_num)), ← div_eq_mul_inv] at h
  exact (le_abs_self _).trans_lt h

theorem radius_reads {a : K} {a' : Hy ℝ} (pa : 0 < a) (ra : Reads a a') (x : ℝ) :
    Reads (mon x / a) ((stepR (-x))⁻¹ / a') :=
  ((Reads.mon _).div ra pa.ne').congr (.of_forall (by intro i; rw [stepR_neg,inv_inv]))

private theorem read_close {p t : K} {p' t' y : Hy ℝ}
    (hp : Reads p p') (ht : Reads t t') (e : Ev (|p' - y| ≤ t')) :
    Reads (K.of y) y := by
  have m : Moderate (p' - y) :=
    ht.moderate.of_bound (.of_abs_le (e.mono fun h => h.trans (le_abs_self _)))
  have v := hp.moderate.sub m
  simp only [sub_sub_cancel] at v
  exact v.reads

theorem spot_transport {p : Spot K} {z z' : Hy (Spot ℝ)}
    (h : p.Link z) (e : Ev (z = z')) : p.Link z' := by
  refine ⟨h.pJ.congr ?_, ⟨h.j.p.congr ?_, h.j.q.congr ?_⟩, ⟨h.e.p.congr ?_, h.e.q.congr ?_⟩⟩
  all_goals exact e.mono (by intro i p; rw [p])

end

omit [Slope.Theory] in
theorem target_reads (m : Menu) (f : ℝ) :
    Reads (mon (f * Spot.w m)) (target m (stepR (-f))) :=
  (Reads.mon _).congr (.of_forall (by
    intro i
    rw [target,stepR_eq,stepR_eq,←Real.rpow_mul Zoom.pos.le,neg_mul_neg]))

/-- Good reading and certificate, before using depth. -/
def Pass (b : Ann K) (z : Hy (Spot ℝ)) (m : Menu) (f : ℝ) : Prop :=
  (Spot.shadow z).Link z ∧ Slope.Cert b.toSpine (Spot.shadow z) m f

variable {b : Ann K} {r : Hy (Ann ℝ)} {z : Hy (Spot ℝ)} {m : Menu} {f : ℝ}

omit [Slope.Theory] in
theorem Pass.transport {z' : Hy (Spot ℝ)} (h : Pass b z m f) (e : Ev (z = z')) :
    Pass b z' m f := by
  rw [Pass, ← Spot.shadow_congr e]
  exact ⟨spot_transport h.1 e,h.2⟩

theorem found_pass
    (hx : 0 < x) (hw : w ≤ x/1000) (sound : Slope.Sound b.toSpine w)
    (reg : b.Regular w) (link : b.Link r)
    (found : Ev (Found r z m (stepR (-x)))) :
    Pass b z m (x * m.ratio) := by
  unfold Found at found
  obtain ⟨y,h⟩ := ev_exists.mp found
  have k := ev_and.mp h
  have radius := radius_reads reg.a.pos link.a x
  have cy := read_close link.pdag radius k.1
  have q : b.toSpine.Quiet (K.of y) := by
    unfold Spine.Quiet
    apply (abs_sub_le _ b.pdag _).trans_lt
    rw [abs_sub_comm (K.of y)]
    have t := (link.pdag.sub cy).abs.le radius k.1
    linarith only [t,narrow hw hx reg.a reg.quiet, reg.quiet.pos, reg.pdag]
  exact Pass.transport
    (Slope.Theory.works m hx hw sound.toReady link.toLink q (sound.rank q) cy)
    (k.2.mono Eq.symm)

/-- Final specification of placement. -/
def Fixed (b : Ann K) (z : Hy (Spot ℝ)) (m : Menu) (f : ℝ) : Prop :=
  (Spot.shadow z).Link z ∧ (Spot.shadow z).Placed b m f

/-- Resolve a station in a zoom. Need certificate separately at index zero. -/
theorem resolve
    {i : Hy ℤ} (hi : Ev (0 ≤ i))
    (hx : 0 < x) (hf : f = x * m.ratio) (hw : w ≤ x/1000)
    (sound : Slope.Sound b.toSpine w) (reg : b.Regular w) (link : b.Link r)
    (at' : Ev (At r z m (stepR (-x)) (stepR (-f)) i))
    (initial : Ev (i = 0) → Pass b z m f) :
    Fixed b z m f := by
  have p : Pass b z m f := by
    by_cases h : Ev (i = 0)
    · exact initial h
    subst f
    apply found_pass hx hw sound reg link
    filter_upwards [hi,ev_not.mpr h,at'] with _ j k a using a.found (lt_of_le_of_ne j (Ne.symm k))
  refine ⟨p.1,Slope.Theory.placed hx hf hw sound reg.pdag p.2 ?_⟩
  apply (Price.mon f).of_abs_le
  rw [abs_of_pos (mon_pos _)]
  refine (((link.a.mul (p.1.pJ.sub link.pdag)).sub (target_reads _ _)).abs.le ?_
    (at'.mono (·.depth)))
  exact (Reads.mon _).congr (.of_forall (by simp [stepR_neg]))

end
end

/-! ## Standard paths -/

theorem fee_span (m : Menu) {x : ℝ} (h : 0 < x) : 0 ≤ fee x m ∧ fee x m ≤ x/1000 :=
  ⟨by eprice [h],by eprice [h]⟩

variable [Block] {l : Lane}

theorem width_fee [Forecast.Ready] {x : ℝ} (h : l.startWt ≤ x) :
    annWidth l ≤ fee x firstMenu := by
  apply le_trans _ (show fee l.startWt firstMenu ≤ _ from div_le_div_of_nonneg_right h (by positivity))
  cases l <;> simp only [annWidth,Lane.startWt] <;> eprice []

theorem width_room [Forecast.Ready] {x : ℝ} (h : l.startWt ≤ x) :
    annWidth l ≤ x/1000 :=
  (width_fee h).trans (fee_span _ (l.startWt_pos.trans_le h)).2

def weight (l : Lane) (n : ℕ) :=
  l.startWt * (firstMenu.ratio : ℝ) ^ n

theorem weight_zero : weight l 0 = l.startWt := by rw [weight,pow_zero,mul_one]

theorem weight_start (n) : l.startWt ≤ weight l n :=
  le_mul_of_one_le_right l.startWt_pos.le
    (one_le_pow₀ (Nat.one_lt_cast.mpr firstMenu.one_lt_ratio).le)

theorem weight_pos (n) : 0 < weight l n :=
  l.startWt_pos.trans_le (weight_start n)

theorem weight_succ (n) : weight l (n+1) = weight l n * firstMenu.ratio := by
  rw [weight,weight,pow_succ,mul_assoc]

theorem weight_one : weight l 1 = firstF l := by rw [weight,pow_one]

theorem weight_large (l : Lane) (q : ℝ) : ∃ n, q < weight l n := by
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (q/l.startWt)
    (Nat.one_lt_cast.mpr firstMenu.one_lt_ratio)
  exact ⟨n,(div_lt_iff₀' l.startWt_pos).mp h⟩

theorem frequency [UIdx] (n) :
    stepR (-weight l (n+1)) = stepR (-weight l n) ^ firstMenu.ratio := by
  rw [stepR_eq,stepR_eq,weight_succ,← neg_mul,Real.rpow_mul_natCast Zoom.pos.le]

/-- An admissible schedule of frequencies. -/
structure Path (l : Lane) where
  t : Hy Trail
  page (n) : Ev (t.page n = firstMenu)
  start : Ev (t.X 0 = stepR (-l.startWt))

def fixed (l : Lane) : Path l where
  t := {
    page := fun _ => firstMenu
    X := fun n => stepR (-weight l n)
    shift := frequency }
  page _ := .of_forall rfl
  start := .of_forall (by intro i; rw [←weight_zero])

def planned [Play] (l : Lane) : Path l where
  t := {
    page := fun n => Play.sched.page n
    X := fun n => (Play.album l).X n
    shift := by
      intro n
      rw [Nat.cast_add,Nat.cast_one,Album.X_add_one]
      rfl }
  start := .of_forall (by
    intro i
    change (Play.album l).X (0:ℕ) = _
    rw [Nat.cast_zero,Album.X_zero]
    exact l.start_eq)
  page n := by
    filter_upwards [Play.rich n] with i h
    exact (Play.sched.frozen n
      (Int.ofNat_le.mpr (h.trans (Play.sched.ready_mono (by omega))))).trans Play.first

theorem Path.freq (p : Path l) (n) : Ev (p.t.X n = stepR (-weight l n)) := by
  induction n with
  | zero => rw [weight_zero]; exact p.start
  | succ n ih =>
    filter_upwards [p.page n,ih] with i h e
    rw [Trail.shift,h,e,frequency]

/-! ## The writing procedure -/

variable [Loop] [Ridge] [Fleet] [Cap] [Binnacle]

/-- One issue of station data: chosen path, station zero written from the
fleet, annulus from finalization; recursion writes the stations. -/
structure Issue (l : Lane) (g : Hy MetricR) extends Path l where
  spec : FinalSpec l g

def initial (l : Lane) : Hy (Spot ℝ) :=
  let z := (Fleet.naked l).spot
  ⟨rep z.pJ,⟨rep z.j.p,rep z.j.q⟩,⟨rep z.e.p,rep z.e.q⟩⟩

omit [Cap] [Binnacle] in
theorem initial_link (l : Lane) : (Fleet.naked l).spot.Link (initial l) :=
  ⟨.rep _, ⟨.rep _, .rep _⟩, ⟨.rep _, .rep _⟩⟩

variable {g : Hy MetricR}

namespace Issue
variable (u : Issue l g)

def draft : Hy Draft := ⟨u.t,Binnacle.proto l g,initial l⟩

def seed : Hy (Ann ℝ) := Binnacle.set u.draft.r u.draft.r.p₀

theorem seed_warm : Binnacle.Warm l u.seed :=
  (Binnacle.warm _ u.spec (.of_forall (.inl rfl))).1

theorem valid : Ev u.draft.Valid := by
  have h := u.seed_warm
  have pos := l.startWt_pos
  have link := h.echo.link
  have reg := h.echo.regular
  have low : Low l.startWt (mon l.startWt / 8) := by
    simpa only [sub_zero] using (ExactPrice.mon l.startWt).low.div (Price.ofNat 8) (by norm_num)
  have t := h.high.abs_lt low
  rw [abs_of_pos (div_pos (mon_pos _) (by norm_num))] at t
  have near := ((initial_link l).pJ.sub link.p₀).abs.ev_lt
    ((Reads.mon _).div (.ofNat 8) (by norm_num)) t
  have top := link.a.ev_lt (.ofNat _) (reg.a_le.trans_lt (by norm_num : (1:K) < 2))
  have large : (10:K) < mon (-l.startWt) := by
    have e := ((Price.ofNat (A := K) 10).high (neg_lt_zero.mpr pos)).abs_lt (ExactPrice.mon _).low
    rwa [abs_of_pos (by norm_num : (0:K)<10), abs_of_pos (mon_pos _)] at e
  filter_upwards [u.start,near,link.a.ev_pos reg.a.pos,top,
    (Reads.ofNat _).ev_lt (.mon _) large] with i e n a b c
  refine ⟨c.le.trans_eq e.symm,a,b.le,?_⟩
  change |(initial l).pJ - u.seed.p₀| ≤ 1 / (8 * u.t.X 0)
  rw [e,stepR_neg,one_div,mul_inv_rev,inv_inv,←div_eq_mul_inv]
  exact n.le

variable [Slope.Theory]

def ann : Hy (Ann ℝ) := u.draft.write
def spots : Hy (ℤ → Spot ℝ) := u.draft.spots

theorem spots_zero [UIdx] : u.spots 0 = initial l := rfl

theorem metric [UIdx] : u.ann.gCart = g := Binnacle.metric l g

theorem fills (n : ℕ) :
    Ev (At u.ann (u.spots n) firstMenu (stepR (-weight l n)) (stepR (-weight l (n+1))) n) := by
  filter_upwards [u.valid,u.page n,u.freq n,u.freq (n+1)] with _ v a b c
  rw [←a,←b,←c,spots,Draft.spots,Int.toNat_natCast]
  exact v.fill n

variable [Forecast.Ready]

theorem centered : Ev (Binnacle.Centered (Binnacle.proto l g) u.draft.origin) := by
  have h := u.seed_warm.echo
  have r := h.regular
  have q := narrow (width_room (l := l) le_rfl) l.startWt_pos r.a r.quiet
  have e := (radius_reads r.a.pos h.link.a l.startWt).ev_lt
    (h.link.quiet.div (.ofNat _) (by norm_num)) q
  filter_upwards [u.valid,u.start,e] with i v t k
  right
  rw [← t] at k
  exact (v.bound 0).trans k.le

theorem warm : Binnacle.Warm l u.ann :=
  (Binnacle.warm _ u.spec u.centered).1

theorem test : Ev (fun [i : UIdx] => Binnacle.test l i u.ann) :=
  (Binnacle.warm _ u.spec u.centered).2

theorem initial_pass :
    Pass (Ann.shadow u.ann) (u.spots 0) firstMenu (firstF l) := by
  change Pass _ (initial l) _ _
  rw [Pass,(initial_link l).shadow_eq]
  exact ⟨initial_link l,u.warm.cert⟩

theorem place (n : ℕ) :
    Fixed (Ann.shadow u.ann) (u.spots n) firstMenu (weight l (n+1)) := by
  have h := u.warm
  apply resolve (.of_forall (Int.natCast_nonneg n)) (weight_pos n) (weight_succ n)
    (width_room (weight_start n)) h.sound h.echo.regular h.echo.link (u.fills n)
  intro i
  have z := Int.ofNat_eq_zero.mp (ev_const.mp i)
  subst n
  rw [Nat.zero_add,weight_one,Nat.cast_zero]
  exact u.initial_pass

/-! ## Changing schedule -/

variable (v : Issue l g)

omit [Forecast.Ready] in
theorem pick_agree (n) :
    Ev (u.draft.pick n = v.draft.pick n) := by
  have mx : Ev (u.draft.page n = v.draft.page n) := by
    filter_upwards [u.page n,v.page n] with _ a b using a.trans b.symm
  have xx : Ev (u.draft.X n = v.draft.X n) := by
    filter_upwards [u.freq n,v.freq n] with _ a b using a.trans b.symm
  filter_upwards [mx,xx] with _ m x
  funext c
  unfold Draft.pick
  rw [m,x]
  rfl

omit [Forecast.Ready] [Slope.Theory] in
theorem aim_agree (n) :
    Ev (u.draft.aim n = v.draft.aim n) := by
  filter_upwards [u.page n,v.page n,u.freq (n+1),v.freq (n+1)] with _ a b c d
  exact congrArg₂ target (a.trans b.symm) (c.trans d.symm)

omit [Forecast.Ready] in
theorem center_agree (n) :
    Ev (u.draft.center n = v.draft.center n) := by
  induction n with
  | zero => exact .of_forall rfl
  | succ n ih =>
    filter_upwards [u.pick_agree v n,u.aim_agree v n,ih] with _ p a e
    rw [Draft.center,Draft.center,p,a,e]
    rfl

omit [Forecast.Ready] in
theorem spots_agree (i : ℤ) :
    Ev (u.spots i = v.spots i) := by
  unfold spots Draft.spots Draft.choose
  filter_upwards [u.pick_agree v i.toNat,u.center_agree v i.toNat] with _ p c
  rw [p,c]

omit [Forecast.Ready] in
theorem origin_near (n) :
    Ev (|u.ann.pdag - u.draft.center n| ≤ (stepR (-weight l n))⁻¹ / u.ann.a) := by
  filter_upwards [u.valid,u.freq n] with _ h f
  rw [← f]; exact h.bound n

theorem origin_agree :
    (Ann.shadow u.ann).pdag = (Ann.shadow v.ann).pdag := by
  apply eq_of_price
  intro q
  obtain ⟨n,k⟩ := weight_large l (q + annWidth l)
  have r := u.warm.echo.regular.a
  have e := u.warm.echo.link
  have s := radius_reads r.pos e.a (weight l n)
  have p := (Price.mon (weight l n)).div (low r)
  apply Price.mono _ (show q ≤ weight l n - annWidth l from (le_sub_iff_add_le.mpr k.le))
  apply (p.add p).of_abs_le
  apply le_trans _ (le_abs_self _)
  apply (e.pdag.sub v.warm.echo.link.pdag).abs.le (s.add s)
  filter_upwards [u.origin_near n,v.origin_near n,u.center_agree v n] with _ a b c
  rw [← c,abs_sub_comm] at b
  exact (abs_sub_le _ _ _).trans (add_le_add a b)

/-- Only the raw origin can change. -/
theorem same_issue : Ann.shadow u.ann = Ann.shadow v.ann :=
  reset_eq (Binnacle.proto l g) u.draft.origin v.draft.origin (u.origin_agree v)

theorem related :
    Related l (Ann.shadow u.ann) (Spot.shadow (u.spots 0)) := by
  change Related _ _ (Spot.shadow (initial l))
  rw [(initial_link _).shadow_eq]
  exact u.warm.related

theorem given : Writer.Given l g u.ann u.spots := by
  have t := u.place 0
  rw [Nat.zero_add,weight_one,Nat.cast_zero] at t
  exact ⟨u.metric,u.warm.echo,u.related,t.2,t.1⟩

end Issue

end

/-! ## Writing for the main and private schedules -/

theorem ratio_standard [Zoom] {x y : K} {r : ℝ} (h : x / y = K.real r) : BothLimited x y := by
  unfold BothLimited
  rw [←inv_div x y,h,←map_inv₀]
  exact ⟨.real _,.real _⟩

theorem ratio_between [Zoom] {C x y : K} (h : Between C (x/y))
    (p : 1 ≤ C) (c : Limited C) : BothLimited x y := by
  have pc := zero_lt_one.trans_le p
  have px := (one_div_pos.mpr pc).trans_le h.1
  unfold BothLimited
  rw [←inv_div x y]
  constructor
  · exact c.of_abs_le ((abs_of_pos px).le.trans (h.2.trans (le_abs_self _)))
  · have z := inv_anti₀ (one_div_pos.mpr pc) h.1
    rw [one_div,inv_inv] at z
    exact c.of_abs_le ((abs_of_pos (inv_pos.mpr px)).le.trans (z.trans (le_abs_self _)))

section
variable [Request] [Design] [Forecast] [Block] [Ridge] [Loop] [Fleet] [Cap]

section
variable [FinalMain]

/-- Main issue before schedule. -/
def dawn : Issue .main FinalMain.metric := ⟨fixed _,FinalMain.spec⟩

/-- Main issue with schedule. -/
def noon [Play] : Issue .main FinalMain.metric := ⟨planned _,FinalMain.spec⟩

variable [Slope.Theory] [Binnacle]

@[instance_reducible] def makeEarly : Early := ⟨dawn.ann,dawn.spots⟩
attribute [local instance] makeEarly

variable [Forecast.Ready]

theorem early_echo : Early.Echo := ⟨dawn.warm.echo⟩
theorem early_observe : Early.Observe := ⟨dawn.warm.chart⟩
theorem early_inner : Early.Inner := ⟨dawn.metric, dawn.related⟩

theorem early_positions : Early.Positions where
  placed n := (dawn.place n).2
  link n := (dawn.place n).1

theorem early_more : Early.More := by
  let c := dawn.warm
  let h : Echoed (.base .main) Early.annK Early.ann _ := c.echo
  obtain ⟨r,l⟩ := h.off_main rfl
  exact {
    half := h.half
    short := h.short rfl
    bow := c.bow rfl
    len := ratio_standard (r := Loop.L .main) (by
      rw [h.position.len,Belt.len]
      exact mul_div_cancel_left₀ _ (mon_pos _).ne')
    offR := ratio_between r h.slim.constant (.real _)
    offL := ratio_between l h.slim.constant (.real _)
    a := h.position.depth.trans (ite_eq_left rfl)
    near := h.position.near
    quiet := h.quiet
    door := h.door
  }

variable [Play]

@[instance_reducible] def writeMain : Writer.Main where
  ann := noon.ann
  spot := noon.spots
  good := noon.given
  raw := rfl
  anticipated := noon.same_issue dawn
  placement i _ := noon.spots_agree dawn i

end

omit [Fleet] in
theorem early_safe [Early] [Early.Echo] : Early.Safe := by
  have le : annWidth .main ≤ (s 582 : ℝ) := by rw [annWidth]; price []
  have e := Early.Echo.dawn
  exact ⟨e.regular.mono le,e.flown.mono le,e.position.orient.trans (ite_eq_left rfl),e.link⟩

section
variable [FinalDisk] [Play]

def privateIssue (i : DiskID) : Issue (.disk i) (FinalDisk.metric i) :=
  ⟨planned _,FinalDisk.spec i⟩

variable [Binnacle] [Slope.Theory] [Forecast.Ready]

@[instance_reducible] def writeDisk : Writer.Disk where
  ann i := (privateIssue i).ann
  spot i := (privateIssue i).spots
  good i := (privateIssue i).given

attribute [local instance] writeDisk in
theorem disk_observe : Writer.Disk.Observe := ⟨fun i => (privateIssue i).warm.chart⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.T.Glide.Chrono.makeEarly
  SmoothBranching.ADS.Ext.T.Glide.Chrono.early_echo
  SmoothBranching.ADS.Ext.T.Glide.Chrono.early_observe
  SmoothBranching.ADS.Ext.T.Glide.Chrono.early_inner
  SmoothBranching.ADS.Ext.T.Glide.Chrono.early_positions
  SmoothBranching.ADS.Ext.T.Glide.Chrono.early_safe
  SmoothBranching.ADS.Ext.T.Glide.Chrono.early_more
  SmoothBranching.ADS.Ext.T.Glide.Chrono.writeMain
  SmoothBranching.ADS.Ext.T.Glide.Chrono.writeDisk
  SmoothBranching.ADS.Ext.T.Glide.Chrono.disk_observe

/-! ## Contributions to step environment -/

variable [Binnacle] [Slope.Theory]

section
variable [Early]

/-- Raw requirements. Annulus test to allow bootstrapping;
also invariant available at every step. -/
structure Checks (l : Lane) (i : UIdx) (a : Album) (r r₀ : Ann ℝ) (z : ℤ → Spot ℝ) : Prop where
  test : Binnacle.test l i r
  disk : l ≠ .main → r₀ = r
  fill (n : ℤ) (hn : 0 ≤ n) :
    At r (z n) (a.sched.page n) (a.X n) (a.X (n+1)) n

def checks : EnvTest :=
  fun p => Checks p.lane p.world p.mark.book p.env.ann p.env.ann0 p.env.spot

stage_ok checks

/-- Extra claims (only needed at non-late steps). -/
structure Cache (l : Lane) (r r₀ : Hy (Ann ℝ)) (z : Hy (ℤ → Spot ℝ)) : Prop where
  warm : Binnacle.Warm l r
  related : Related l (Ann.shadow r) (Spot.shadow (z 0))
  pass : Pass (Ann.shadow r) (z 0) firstMenu (firstF l)
  shadow0 : Ann.shadow r = Ann.shadow r₀
  link0 : (Ann.shadow r).Link r₀
  forecast : l = .main → Ev (r₀ = Early.ann)
  spots : l = .main → ∀ i, Ev (z i = Early.spot i)

def cache : ExtraTest :=
  fun l e => Cache l e.ann e.ann0 e.spot

stage_extra cache

end

section
variable [Play] [Forecast.Ready]

theorem checks_issue {l : Lane} {g : Hy MetricR} (u : Issue l g)
    (p : u.toPath = planned l)
    (r : Hy (Ann ℝ)) (d : l ≠ .main → Ev (r = u.ann)) :
    Ev (fun [i : UIdx] => Checks l i (Play.album l) u.ann r u.spots) := by
  have h : Ev (l ≠ .main → r = u.ann) := ev_imp.mpr (fun e => d (ev_const.mp e))
  filter_upwards [u.test,u.valid,h] with i t v k
  refine ⟨t,k,?_⟩
  intro n hn
  lift n to ℕ using hn
  have f := v.fill n
  change At _ _ (u.t.page n) (u.t.X n) (u.t.X (n+1)) _ at f
  rw [p] at f
  rw [Issue.spots,Draft.spots,Int.toNat_natCast,
      ←Nat.cast_one (R := ℤ), ←Nat.cast_add]
  exact f

end

section
variable [Play] [Forecast.Ready] [Script]

section
variable [FinalMain]
attribute [local instance] makeEarly writeMain

variable [MainEnv] [Writer.Main.ann.Packed] [Writer.Main.spot.Packed] [Writer.Main.ann0.Packed]

theorem check_main : checks.Main := by
  constructor
  change Ev (fun [i : UIdx] => ∀ n : ℤ, 0 ≤ n →
    Checks .main i (Play.album .main) MainEnv.env.ann MainEnv.env.ann0 MainEnv.env.spot)
  apply (checks_issue noon rfl dawn.ann (fun h => (h rfl).elim)).mono
  intro i c _ _
  rw [Writer.main_ann,Writer.main_ann0,Writer.main_spot]
  exact c

theorem cache_main : cache.Main := by
  constructor
  intro _ _
  change Cache .main MainEnv.env.ann MainEnv.env.ann0 MainEnv.env.spot
  suffices h : Cache .main noon.ann dawn.ann noon.spots by
    convert h using 1
    · exact funext fun _ => Writer.main_ann
    · exact funext fun _ => Writer.main_ann0
    · exact funext fun _ => Writer.main_spot
  have e := noon.same_issue dawn
  exact ⟨noon.warm,noon.related,noon.initial_pass,e,e.symm ▸ dawn.warm.echo.link,
    fun _ => .of_forall rfl, fun _ => noon.spots_agree dawn⟩

end

variable [FinalDisk]
attribute [local instance] writeDisk

variable [DiskEnv] [Writer.Disk.ann.Packed] [Writer.Disk.spot.Packed] [Writer.Disk.ann0.Packed]

theorem check_disk : checks.Disk := by
  constructor
  intro j
  change Ev (fun [i : UIdx] => ∀ n : ℤ, 0 ≤ n →
    Checks (.disk j) i (Play.album (.disk j))
      (DiskEnv.env j).ann (DiskEnv.env j).ann0 (DiskEnv.env j).spot)
  apply (checks_issue (privateIssue j) rfl (privateIssue j).ann (fun _ => .of_forall rfl)).mono
  intro i c _ _
  rw [Writer.disk_ann,Writer.disk_ann0,Writer.disk_spot]
  exact c

theorem cache_disk [Early] : cache.Disk := by
  constructor
  intro j _ _
  change Cache (.disk j) (DiskEnv.env j).ann (DiskEnv.env j).ann0 (DiskEnv.env j).spot
  let u := privateIssue j
  suffices h : Cache (.disk j) u.ann u.ann u.spots by
    convert h using 1
    · exact funext fun _ => Writer.disk_ann _
    · exact funext fun _ => Writer.disk_ann0 _
    · exact funext fun _ => Writer.disk_spot _
  exact ⟨u.warm,u.related,u.initial_pass,rfl,u.warm.echo.link,by simp, by simp⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.T.Glide.Chrono.check_main
  SmoothBranching.ADS.Ext.T.Glide.Chrono.check_disk
  SmoothBranching.ADS.Ext.T.Glide.Chrono.cache_main
  SmoothBranching.ADS.Ext.T.Glide.Chrono.cache_disk

end

/-! ## Reading at steps -/

open Desk Stage.Scenario

variable [Request] [Design] [Forecast] [Block] [Script]

section
variable [z : Zoom] [Desk] [Compact] [Scenario] {i : ℤ}

-- As in Calendar.xw_start.

theorem startup (h : Ev (here.i + i = 0)) :
    ¬ Late ∧ menu i = firstMenu ∧ xw i = lane.startWt := by
  have hl : ¬ Late := by
    intro l
    obtain ⟨u,a,b⟩ := (h.and (l (1-i))).exists_point
    omega
  have e := Scenario.zoom hl
  subst z
  have := Scenario.initial hl
  refine ⟨hl,Initial.all_first _,xw_of ?_⟩
  filter_upwards [clock,h] with u a b
  have v : here.book.start = @Lane.start _ _ _ lane world := a.start
  change here.book.X (here.i + i) = _
  rw [b,Album.X_zero,v,actual hl]
  exact Lane.start_eq _

theorem affordable [Forecast.Ready] (hi : Ev (0 ≤ here.i + i)) :
    spineWidth ≤ fee (xw i) (menu i) := by
  by_cases h : Late
  · rw [spineWidth, ite_eq_left h]; exact (fee_span _ (xw_pos _)).1
  obtain ⟨n,e⟩ := Scenario.early h
  have := Scenario.initial h
  rw [spineWidth, ite_eq_right h, Initial.all_first]
  have v : Ev (here.i + -(n:ℤ) = 0) := e.mono (by intro u a; omega)
  obtain ⟨u,a,b⟩ := (hi.and v).exists_point
  exact width_fee ((startup v).2.2 ▸ xw_strictMono.monotone (by omega))

end

variable [Ridge] [Loop] [Fleet] [Cap]

section
variable [z : Zoom] [Desk] [Compact] [Scenario]

theorem recall [Early] [cache.Read] (h : ¬Late) :
    Cache lane point.env.ann point.env.ann0 point.env.spot :=
  cache.Read.get _ _ (Scenario.extra h)

variable [Binnacle] [Slope.Theory] [checks.Read]

theorem read_checks :
    Ev (Checks lane world here.book point.env.ann point.env.ann0 point.env.spot) :=
  point_good.mono fun h => checks.Read.get _ h

variable [Early] [cache.Read] [Kick]

theorem solved :
    Binnacle.Clear belt point.env.ann spineWidth := by
  by_cases h : Late
  · rw [spineWidth, ite_eq_left h]
    exact Binnacle.boot h (Kick.start h) (read_checks.mono (·.test))
  have e := Scenario.zoom h
  subst z
  rw [spineWidth, ite_eq_right h,belt,mag_eq h]
  exact (recall h).warm.toClear

theorem station [Forecast.Ready] {i : ℤ} (hi : Ev (0 ≤ here.i + i)) :
    Fixed ann (point.env.spot (here.i + i)) (menu i) (fw i) := by
  have s := solved
  have f : fw i = xw i * (menu i).ratio := by rw [fw_eq, stride, Compact.compact]
  have w := (affordable hi).trans (fee_span _ (xw_pos i)).2
  apply resolve hi (xw_pos i) f w s.sound s.echo.regular s.echo.link
  · filter_upwards [read_checks,hi,page_shift i,X_shift i,F_shift i] with _ c h a b d
    rw [← a,← b,← d]
    exact c.fill _ h
  · intro h
    obtain ⟨hl,m,x⟩ := startup h
    have e := Scenario.zoom hl
    subst z
    rw [f,m,x]
    exact (recall hl).pass.transport (h.mono (by intro u a; rw [a]))

end

omit [Fleet] in
theorem more [Echo] : More where
  half := Echo.holds.half
  short := Echo.holds.short

variable [Early] [cache.Read]

theorem inner : Inner where
  related h := (recall h).related

theorem safe [Echo] [Forecast.Ready] : Safe := by
  constructor
  intro z _ _ _
  have t := Echo.holds
  exact {
    regular _ hi := t.regular.mono (affordable hi)
    flown _ hi := t.flown.mono (affordable hi)
    orient := t.position.orient
    link := t.link
    link0 h := by have e := Scenario.zoom h; subst z; exact (recall h).link0
    shadow0 h := by have e := Scenario.zoom h; subst z; exact (recall h).shadow0
  }

variable [Binnacle] [Slope.Theory] [checks.Read]

theorem anticipation : Anticipation := by
  constructor
  intro z _ _ _
  exact {
    ann_main h m := by
      have e := Scenario.zoom h
      subst z
      exact (recall h).shadow0.trans (Ann.shadow_congr ((recall h).forecast m))
    spot_main h m i _ := (recall h).spots m i
    ann0_main h m := (recall h).forecast m
    ann0_disk k := read_checks.mono (fun h => h.disk k)
  }

variable [Kick]

theorem echo : Echo where
  holds := solved.echo

theorem observe : Observe where
  chart := by intro _ _ _ _; exact solved.chart

theorem aim : Aim where
  bow := solved.bow

theorem positions [Forecast.Ready] : Positions where
  holds := {
    placed _ hi := (station hi).2
    link _ hi := (station hi).1
  }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.T.Glide.Chrono.more
  SmoothBranching.ADS.Ext.T.Glide.Chrono.inner
  SmoothBranching.ADS.Ext.T.Glide.Chrono.safe
  SmoothBranching.ADS.Ext.T.Glide.Chrono.anticipation
  SmoothBranching.ADS.Ext.T.Glide.Chrono.echo
  SmoothBranching.ADS.Ext.T.Glide.Chrono.observe
  SmoothBranching.ADS.Ext.T.Glide.Chrono.aim
  SmoothBranching.ADS.Ext.T.Glide.Chrono.positions

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Chrono
