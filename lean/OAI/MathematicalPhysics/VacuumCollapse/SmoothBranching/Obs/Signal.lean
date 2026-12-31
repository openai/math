module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ObsLens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ObsCalendarDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.CalendarScales
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear

/-!
# First-light readings

The two measurements (arrival time to deadline; frequency ratio) on
one listening line form a trace. Here we define the traces and record
some properties needed to have genuine readings: in particular the
first arrival exists and there are light rays realizing it.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs

set_option autoImplicit false
@[expose] public section

open Filter Set Topology

noncomputable section

variable {N : Mfd 4}

namespace Listener

variable (L : Listener N) (h : Lor N) (M B : Set N)

/-- Good readout from emission with given tangent, including existence of
the earliest arrival and of first rays. -/
structure Read (p : Tangent N) : Prop where
  least : IsLeast (L.heard h B p.base) (L.first h B p.base)
  inside : L.first h B p.base ∈ interior L.window
  reads : Reads h M p (L.event h B p.base)
  gap_pos : 0 < L.gap h B p.base

/-- Record the remaining time to deadline, and the frequencies (ratios)
on all first rays; for emission with parameter `s` left on either emitter.
The traces are used asymptotically on the positive side of zero, where the
`Read` conditions will hold. -/
def trace (γ : Bool → ℝ → Tangent N) : Trace where
  gap i s := L.gap h B (γ i (-s)).base
  freq i s := freqs h M (γ i (-s)) (L.event h B (γ i (-s)).base)

end Listener

def skyTrace (h : Lor N) (M B : Set N) (γ : Bool → ℝ → Tangent N)
    (sky : sph 2 → Listener N) (θ : sph 2) : Trace :=
  (sky θ).trace h M B γ

variable (g : Lor N) (M : Set N) (h : Lor N) (B : Set N) (c : Cylinder N)
  (sky : sph 2 → Listener N) (γ : Bool → ℝ → Tangent N)

/-- All traces measured by freely falling receivers assigned this angular
label (see `watch`). -/
def observers (θ : sph 2) : Set Trace :=
  (fun L : Listener N => L.trace h M B γ) '' watch g M c sky θ

/-- Good readouts for the two emitters, for late emissions.
Uniform threshold across the sky. Includes coverage of physical rays by
our conformal ray convention. -/
structure Listening : Prop where
  sky_reads (i : Bool) : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ θ, (sky θ).Read h M B (γ i (-s))
  watch_reads : ∀ θ, ∀ L ∈ watch g M c sky θ, ∀ i : Bool,
    ∀ᶠ s in 𝓝[>] (0 : ℝ), L.Read h M B (γ i (-s))
  covers : Covers h g M B
  surveyable (i : Bool) : ∀ᶠ s in 𝓝[>] (0 : ℝ),
    Surveyable h M (γ i (-s)) (fun θ => (sky θ).event h B (γ i (-s)).base)

end

/-! ## Changing affine units

The readings use fixed units for each emitter; we give the laws for
*any* choice. The verification of this invariance works not by the
final laws but by transforming to the new units already at the input
to the statistical analysis: at the level of flight estimates (for
frequency ratio in terms of actual clock, and for gap derivative), and of
twin clock estimates. -/

noncomputable section

/-- Choice of new units for affine parameters: `c i` in the
old units for emitter `i`. -/
structure UnitsChange where
  c : Bool → ℝ
  pos : ∀ i, 0 < c i

namespace UnitsChange

variable (u : UnitsChange)

def clock (a : Bool → ℝ → ℝ) (i : Bool) (s : ℝ) : ℝ :=
  a i (u.c i * s)

def trace (t : Trace) : Trace where
  gap := u.clock t.gap
  freq i s := (· / u.c i) '' t.freq i (u.c i * s)

def sky {Θ : Type} (y : Θ → Trace) (θ : Θ) : Trace := u.trace (y θ)

def watchers {Θ : Type} (o : Θ → Set Trace) (θ : Θ) : Set Trace := u.trace '' o θ

instance : One UnitsChange := ⟨⟨fun _ => 1, fun _ => one_pos⟩⟩

lemma one_clock : (1 : UnitsChange).clock = id := by
  funext _ _ _
  exact congrArg _ (one_mul _)

lemma one_trace : (1 : UnitsChange).trace = id := by
  funext t
  have e : (1 : UnitsChange).c = fun _ => 1 := rfl
  simp [trace, e, one_clock]

lemma one_sky {Θ : Type} (y : Θ → Trace) : (1 : UnitsChange).sky y = y := by
  ext
  simp [sky, one_trace]

lemma one_watchers {Θ : Type} (o : Θ → Set Trace) : (1 : UnitsChange).watchers o = o := by
  funext _
  simp [watchers, one_trace]
variable {N : Mfd 4}

def emit (γ : Bool → ℝ → Tangent N) (i : Bool) (t : ℝ) : Tangent N :=
  u.c i • γ i (u.c i * t)

lemma gain_smul (h : Lor N) (c : ℝ) (p q : Tangent N) (r) :
    gain h (c • p) q r = gain h p q r / c := by
  rw [gain, gain]
  change _ / -bil _ _ (c • p.vec) = _
  rw [bil_smul_right, ← mul_neg]
  exact div_mul_eq_div_div_swap ..

/-- Indeed `trace` selects exactly the data for the new units. -/
lemma recv (L : Listener N) (h : Lor N) (M B : Set N) (γ) :
    L.trace h M B (u.emit γ) = u.trace (L.trace h M B γ) := by
  unfold Listener.trace trace clock emit
  simp_rw [mul_neg]
  congr 1
  funext i s
  ext f
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [gain_smul]
    exact ⟨_, ⟨r, hr, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨r, hr, gain_smul ..⟩

open Real Asymptotics

local notation "soon" => 𝓝[>] (0 : ℝ)

lemma cont (i : Bool) : Continuous (fun s => u.c i * s) :=
  continuous_const.mul continuous_id

lemma soon_mul (i : Bool) : Tendsto (fun s => u.c i * s) soon soon :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa using ((u.cont i).continuousWithinAt (x := 0) (s := Ioi 0)).tendsto)
    (eventually_mem_nhdsWithin.mono fun _ h => mul_pos (u.pos i) h)

/-- Bounded increments show that changing units alters a chamber
clock (as a function of remaining parameter) by a bounded amount,
and the increment bounds themselves are invariant. This lets us
change units independently in a pair. -/
lemma twin {a d} (h : Twin d a) : Twin d (u.clock a) := by
  have offset i : (u.clock a i - a i) =O[soon] (fun _ => (1 : ℝ)) := by
    obtain ⟨c, hc, C, inc⟩ := (h.each i).increments
    apply O_one (C * |log (u.c i)|)
    filter_upwards [self_mem_nhdsWithin, tendsto_speed.eventually inc,
      (u.soon_mul i).eventually (tendsto_speed.eventually inc)] with s hs h1 h2
    have aux {x y : ℝ} (lx : 0 < x) (ly : 0 < y) (q : speed x ≤ speed y)
        (hz : a i (exp (-speed y)) - a i (exp (-speed x)) ∈
          Icc (c * (speed y - speed x)) (C * (speed y - speed x))) :
        |a i y - a i x| ≤ C * |speed y - speed x| := by
      have r z (hz : 0 < z) : exp (-speed z) = z := by rw [speed, neg_neg, exp_log hz]
      rw [r x lx, r y ly] at hz
      have w := sub_nonneg.mpr q
      rw [abs_of_nonneg ((mul_nonneg hc.le w).trans hz.1), abs_of_nonneg w]
      exact hz.2
    change 0 < s at hs
    have e : |log (u.c i)| = |speed (u.c i * s) - speed s| := by
      rw [speed, speed, log_mul (u.pos i).ne' hs.ne']
      ring_nf; rw [abs_neg]
    rw [Pi.sub_apply, clock, e]
    have hm := mul_pos (u.pos i) hs
    rcases le_total (speed s) (speed (u.c i * s)) with l|l
    · exact aux hs hm l (h1 _ l)
    · rw [abs_sub_comm, abs_sub_comm (speed _)]
      exact aux hm hs l (h2 _ l)
  refine ⟨fun i => ⟨(h.each i).tends.comp (u.soon_mul i), ?_, ?_⟩, ?_⟩
  · exact (((offset i).trans (o_const coarse_top _).isBigO).add
      (h.each i).sharp).congr_left fun _ => sub_add_sub_cancel ..
  · obtain ⟨c, hc, C, inc⟩ := (h.each i).increments
    refine ⟨c, hc, C, ?_⟩
    filter_upwards [(tendsto_atTop_add_const_right atTop (-log (u.c i)) tendsto_id).eventually inc]
      with t hit r hr
    have e (x) : exp (-(x + -log (u.c i))) = u.c i * exp (-x) := by
      rw [neg_add_rev, neg_neg, exp_add, exp_log (u.pos i)]
    simpa only [id_eq, add_sub_add_right_eq_sub, e, clock] using
      hit (r + -log (u.c i)) (by simpa using hr)
  · exact (((offset true).add h.agree).sub (offset false)).congr_left fun _ =>
      (congrArg (· - _) (sub_add_sub_cancel ..)).trans (sub_sub_sub_cancel_right ..)

lemma ends {t : Trace} (h : t.Ends) : (u.trace t).Ends :=
  fun i => (h i).comp (u.soon_mul i)

variable {T : ℝ} {a : Bool → ℝ → ℝ} {U W : ℕ → ℝ} {depth : ℕ∞} {C s : ℝ}

lemma flightAt {t : Trace} (h : ∀ i, t.FlightAt T a U W depth C (u.c i * s)) :
    (u.trace t).FlightAt T (u.clock a) U W depth C s where
  gap_pos i := (h i).gap_pos i
  nonempty i := ((h i).nonempty i).image _
  freq_pos := by
    rintro i _ ⟨f, hf, rfl⟩
    exact div_pos ((h i).freq_pos i f hf) (u.pos i)
  cont i := ((h i).cont i).comp (u.cont i).continuousAt
  bound := by
    rintro i _ ⟨f, hf, rfl⟩
    rw [div_div]
    exact (h i).bound i f hf
  dini := by
    rintro i _ ⟨f, hf, rfl⟩ ε hε
    filter_upwards [(u.cont i).continuousAt.eventually
      ((h i).dini i f hf _ (div_pos hε (u.pos i)))] with r hr
    rw [← mul_sub, abs_mul, abs_of_pos (u.pos i), ← mul_assoc,
      div_mul_cancel₀ _ (u.pos i).ne'] at hr
    rw [div_div_eq_mul_div, mul_comm _ (u.c i)]
    exact hr

lemma flightData {Θ : Type} [MeasurableSpace Θ] {d y o}
    (h : FlightData (Θ := Θ) T a U W d y o) :
    FlightData T (u.clock a) U W d (u.sky y) (u.watchers o) where
  ends _ := u.ends (h.ends _)
  uniform := by
    obtain ⟨C, ev⟩ := h.uniform
    exact ⟨C, (eventually_all.mpr fun i => (u.soon_mul i).eventually ev).mono fun _ hs θ =>
      u.flightAt (fun i => hs i θ)⟩
  measured i := by
    filter_upwards [(u.soon_mul i).eventually (h.measured i)] with s hs
    obtain ⟨gap, _, hf, hf'⟩ := hs
    exact ⟨gap, _, hf.div_const (u.c i), fun θ => ⟨_, hf' θ, rfl⟩⟩
  watch := by
    rintro θ _ ⟨t, ht, rfl⟩
    obtain ⟨ends, C, ev⟩ := h.watch _ _ ht
    exact ⟨u.ends ends, C, (eventually_all.mpr fun i => (u.soon_mul i).eventually ev).mono
      (fun _ hs => u.flightAt hs)⟩

end UnitsChange
end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs
