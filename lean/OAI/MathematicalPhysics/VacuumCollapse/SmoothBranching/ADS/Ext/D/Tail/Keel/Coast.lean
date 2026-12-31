module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Wing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Keel.Register
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Weathercheck

/-!
# Passing the sleeve check

Using the macroscopic token and the geometric and calendar
guarantees, we are set up for both directions. On ingress we
also use periodicities of all the relevant fields.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Keel

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

section
open Stage Silo T.Glide Stage.Scenario
open J.Anchor J.Trainer

variable [Request] [Design] [Forecast]

section

variable [Zoom] {b : Ann K} {s : Slip} {x : Fin 4 → K}

/-- We stay well within reach of the token comparison. -/
theorem Out.reached (hx : Out b s x) : x ∈ reach b (outWidth s.year.junction) := by
  apply (Scope.level hx).high
  change (s.x * (s.page.v 240 : ℝ)) * (s.page.v 241 : ℝ)⁻¹ < _
  rw [mul_assoc]
  refine mul_lt_mul_of_pos_left ?_ s.pos
  suffices (s.page.v 240 : ℝ) * (s.page.v 241 : ℝ)⁻¹ ≤ 1 from
    this.trans_lt (by norm_num)
  rw [← div_eq_mul_inv]
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (s.page.lt (by decide +kernel) (by decide +kernel) (by decide +kernel)).le

end

variable [Zoom]

theorem shift {s : Slip} {l : Lane} (h : s.Timing l) (h0 : s.age ≠ 0) (r : K) :
    ∃ t, |r + t| ≤ 8 / s.time.inherited ∧ Round s.time.inherited s.time.slow 0 t := by
  obtain ⟨_,a,⟨p,_⟩,_,u⟩ := Round.reduce h.inherited_pos s.time.slow 0 (-r)
  refine ⟨-r - a, ?_, p, ?_⟩
  · rw [← add_sub_assoc, add_neg_cancel, zero_sub, abs_neg]
    refine u.trans (div_le_div_of_nonneg_right ?_ h.inherited_pos.le)
    rw [← map_ofNat K.real]
    exact K.real_strictMono.monotone (Real.pi_le_four.trans (by norm_num))
  · rw [h.slow_zero (fun e => h0 e.2), zero_mul, add_zero, zero_div]
    exact IntK.zero

variable [Block] [Aperture] [Vista] [Bell] [AlmanacTables]
variable [Plate.Gallery] [Warden.Home] [Bowl.Glaze]

/-- The raw effective fields couple. -/
structure Quay (d : Hy Input) (a : Hy Bus) (g : Cloth K) (p : Prize K KC) (q : Plate K) : Prop where
  metric : Models g (Warden.Home.bed d a)
  prize : p.Link (Bowl.Glaze.read d a)
  plate : ModelsOn q.target (Plate.Gallery.target d.hall d.almanac a) Plate.band

variable [Weathercheck] [Script] [Cast] [Desk] [Desk.Compact] [Scenario] [Hand]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0
local notation "y'" => Calendar.slip 1

theorem sure_check [sleeveCheck.Read] (h : (y).age ≠ 0) :
    Ev (sleeveCheck point Cast.token Hand.old) := by
  have p : Ev (0 ≤ Desk.here.i + (0-1)) := Calendar.today.prev h
  filter_upwards [Hand.checkpoint,p] with _ f hp
  exact sleeveCheck.Read.get _ _ _ (f (by omega))

variable [Safe] [Forecast.Ready] [Oracle] [Lease] {g : Cloth K} {p : Prize K KC} {q : Plate K}

/-- Ingress. -/
theorem Quay.read [sleeveCheck.Read] (hq : Quay point Hand.old g p q)
    (k : Compass) (h : (y).age ≠ 0)
    (hg : ∀ t, Round (y).time.inherited (y).time.slow 0 t → ∀ x, g (AxK.shiftT t x) = g x)
    (hp : ∀ t, Round (y).time.inherited (y).time.slow 0 t →
      (∀ x, p.E (x + Pi.single 0 t) = p.E x) ∧
      (∀ z ∈ Plate.band, p.graph (Plate.shift t z) = p.graph z))
    (ht : ∀ t, Round (y).time.inherited (y).time.slow 0 t → ∀ z ∈ Plate.band, q.target (Plate.shift t z) = q.target z) :
    Sure Scenario.ann y g Lease.now p q := by
  have f := facility_here
  have l : Scope Scenario.ann y (y).x := ⟨f.regular, le_rfl⟩
  intro x hx
  obtain ⟨t,u,r⟩ := shift (Calendar.timing Calendar.today) h (x 0)
  refine Exchange.round ?_ l (sure_check h) hx t u (hg t r x)
    ((Lease.now_charged.toric x (f.toClock.out hx).reached).time t)
    ((hp t r).1 x) (hp t r).2 (ht t r)
  refine ⟨f.toClock, Weathercheck.screen l f.toClock, k, hq.metric, ?_, hq.prize, hq.plate⟩
  intro a _ ha e
  exact ⟨_, Lease.now_raw a ha.reached e, by rw [sub_self]; exact .zero⟩

/-- Egress. -/
theorem Quay.write [Written] (hq : Quay point.next Written.new g p q)
    (k : Compass) (h : Extra Scenario.ann y' g Lease.incoming p q) :
    Ev (sleeveCheck point.next Hand.incoming Written.new) := by
  have f := facility_next
  have l : Scope Scenario.ann y' (y').x := ⟨f.regular, le_rfl⟩
  refine Exchange.down ?_ h
  exact ⟨f.toClock, Weathercheck.screen l f.toClock, k, hq.metric,
    fun ha => Lease.incoming_raw _ ha.reached, hq.prize, hq.plate⟩

end

/-!
## Widths at ingress

After the first year, the metric in a working range is exactly the
sleeve. We can borrow its sharp widths on a slightly smaller strip.
-/

open Stage Silo T.Glide Stage.Scenario

variable [Request] [Design] [Forecast] [Zoom]

def Strip (s : Slip) (l : K) : Prop :=
  0.12e-6 * Hall.collar s.X ≤ l ∧ l ≤ 400 * s.dial.a

def Rim (s : Slip) (l : K) : Prop :=
  1e-7 * Hall.collar s.X ≤ l ∧ l ≤ 500 * (s.X ^ 10)⁻¹

def fieldRate (d : ℝ) : Fin 4 → ℝ := ![0.695*d, 0.695*d, 1.11*d, 0.705*d]

open scoped Matrix

structure Sharp (b : Ann K) (s : Slip) (G : K → Cloth K) : Prop where
  axial (v z x) : Strip s (b.level x) →
    G v (AxK.rot z x) = AxK.rotM z * G v x * (AxK.rotM z)ᵀ
  wx (v q d) : q ∈ b.pocketBand → Strip s (q 2) → ExactPrice d (q 2) →
    Hol (fun p : K × Grid.Q K => G p.1 (b.pocketChart p.2))
      (disc (s.x * c 93) v ×ˢ box (fieldRate d) q)

variable {b : Ann K} {s : Slip} {r : Hy (Ann ℝ)} {a : Hy (Almanac ℝ)}
  {l : K} {d : ℝ}

namespace Facility

variable (f : Facility b s r a)
include f

theorem hem : (s.X ^ 10)⁻¹ = s.dial.a := by
  have h (n : ℕ) : mon s.x ^ n = mon (s.x * n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, mon_add]
  rw [f.toClock.X_eq, mon_neg, inv_pow, inv_inv, h, Nat.cast_ofNat]
  rfl

theorem rim (h : Strip s l) : Rim s l := by
  rw [Rim, f.hem]
  exact ⟨(mul_le_mul_of_nonneg_right (by norm_num) f.toClock.collar_pos.le).trans h.1,
    h.2.trans (mul_le_mul_of_nonneg_right (by norm_num) (Clock.lip_pos _).le)⟩

theorem window (h : Rim s l) : Window s l :=
  ⟨(mul_le_mul_of_nonneg_right (by norm_num) f.toClock.collar_pos.le).trans h.1,
   h.2.trans (mul_le_mul_of_nonneg_right (by norm_num)
    (inv_pos.mpr (pow_pos f.toClock.X_pos _)).le)⟩

theorem low (h : Strip s l) (d' : ExactPrice d l) : 8*s.x ≤ d := by
  obtain ⟨_,e,u,_⟩ := f.span (f.window (f.rim h))
  rw [d'.uniq e]; linarith only [u,s.pos]

theorem rim_of_high (h : Strip s l) (d' : ExactPrice d l)
    {u : K} (hu : High d (u - l)) : Rim s u := by
  have n : High d (10 * (u-l)) := by simpa using (Price.ofNat 10).mul_high hu

  have p := n.abs_lt d'.low
  rw [abs_of_pos (f.window_pos (f.window (f.rim h)))] at p
  obtain ⟨j,k⟩ := abs_lt.mp p
  rw [Rim, f.hem]
  constructor <;> linarith only [j,k,h.1,h.2]

omit f [Request] [Design] [Forecast] [Zoom] in
theorem rate (d0 : 0 ≤ d) : Grid.rate d ≤ fieldRate d := by
  intro i
  fin_cases i <;> refine mul_le_mul_of_nonneg_right ?_ d0 <;> unfold Grid.slope
  all_goals first | rw [ite_eq_right (by decide)] | rw [ite_eq_left (by decide)]
  all_goals norm_num

/-- Borrow sharp rates through agreement. -/
theorem sharp (G : K → Cloth K) (g : Cloth K)
    (ax : ∀ z x, g (AxK.rot z x) = AxK.rotM z * g x * (AxK.rotM z)ᵀ)
    (wx : ∀ (q : Grid.Q K) (d), 8*s.x ≤ d → ExactPrice d (q 2) →
      Hol (g ∘ b.pocketChart) (box (Grid.rate d) q))
    (e : ∀ v x, Rim s (b.level x) → G v x = g x) : Sharp b s G := by
  constructor
  · intro v z x h
    rw [e v x (f.rim h), e, ax]
    unfold Ann.level
    rw [f.regular.pitch_rot]
    exact f.rim h
  · intro v q d _ h d'
    have l := f.low h d'
    have d0 : 0 ≤ d := by linarith only [l,s.pos]
    have i : box (fieldRate d) q ⊆ box (Grid.rate d) q :=
      fun _ t => mem_box.mpr fun j => (mem_box.mp t j).mono (rate d0 j)
    refine ((wx q d l d').comp Hol.id.snd (fun _ t => i t.2)).congr ?_
    intro p t
    refine (e _ _ ?_).symm
    rw [Door.level_chart f.regular (f.box_inside l d' (by linarith only [d0]) (i t.2))]
    exact f.rim_of_high h d' ((mem_box.mp (i t.2) 2).mono
      (by change _ ≤ 1.095*d; linarith only [d0]))

end Facility

variable [Block] [Aperture] [Vista] [Bell] [AlmanacTables] [Script] [Cast]
variable [Desk] [Desk.Compact] [Scenario] [Hand] [Safe] [Forecast.Ready]
variable [TrayBed] [PBFeeds] [Awning] [ArcticSleeve] [Arctic] [ArcticWax] [Warden.Wing]

attribute [local instance] Scenario.calendar

theorem sharp_here (h : (Calendar.slip 0).age ≠ 0) :
    Sharp Scenario.ann (Calendar.slip 0) TrayBed.g :=
  facility_here.sharp _ _ (Arctic.read h).axial ArcticWax.wx
    (fun v x e => Warden.Wing.arctic h v x e.1 e.2)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Keel
