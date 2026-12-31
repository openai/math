module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Placement
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.CorePole
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.CoreExit
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop

/-!
# Preparing for pulse construction

Besides the cone charts, we need the choice of pole (strong or weak),
compactness and profile estimates, and the margin scales. Here we carry
out this preparation and set up the task for constructing the cone charts.
See Xh and Xj for the constructions.
-/

set_option autoImplicit false
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Ultra SmoothBranching.Cyl Placement SmoothBranching.Rig.Zoom Bench Set Filter
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise Topology
open scoped SmoothBranching.Render.ModuleShortcut ContDiff
sb_fix_matrix

@[expose] public section

/-! ## Scales

Geometry near the vertex will cost `low` bounds. Use `γ` as a smaller
transition scale; this introduces `light` costs, still much less than
inverse margin δ⁻¹.
-/

def margin (g : ℝ) := Real.exp (-Real.exp g)

section Scale

variable [Bench]

def grand : Hy ℝ := budget + cabin⁻¹
abbrev low := Budget.poly 0 grand
def γ : Hy ℝ := Real.exp (-grand)
abbrev light := Budget.poly 0 (Real.exp grand)

class Kind : Prop where
  cap0 : Std 1 Bench.cap0
  cap : Std 1 Bench.cap
  margin : Ev (δ = margin grand)

section
omit [Bench]

lemma rich {B θ : Hy ℝ} (b : Ev (1 ≤ B)) (p : Ev (0 < θ)) (t : θ ≺[spare] 1) :
    Huge 1 (B + θ⁻¹) := by
  intro x hx
  ugrow [hx.level_bound,b,p,t]

lemma margin_lt {g : Hy ℝ} (h : Huge 1 g) :
    Ev (margin g < 0.00001) := by
  unfold margin
  simp only [Real.exp_neg]
  ugrow [h.exp.exp.one_strict]

lemma layer {x : Hy ℝ} (h : Huge 0 x) :
    Budget.poly 0 x ≤ Budget.poly 0 (Real.exp x) ∧ Real.exp (-x) ≺[Budget.poly 0 x] 1 := by
  have le := h.exp.poly_log_le
  simp only [Real.log_exp] at le
  simp only [Real.exp_neg]
  exact ⟨le.trans (Budget.subpow_le_poly ..), by ugrow [le,h.exp.one_strict]⟩

end

variable [Brief]

lemma grand_huge : Huge 1 grand := rich budget_one cabin_pos cabin_small

lemma grand_huge0 : Huge 0 grand := grand_huge.of_level (by decide)

lemma spare_low : spare ≤ low := by
  rintro x ⟨c,s,g⟩
  refine grand_huge0.poly_ok_iff.mpr ⟨1,.const _,?_⟩
  filter_upwards [g,grand_huge _ s] with _ g h
  rw [Real.rpow_one]
  exact g.trans h.le

lemma low_light : low ≤ light := (layer grand_huge0).1

lemma light_mac : light ≤ mac := by
  intro x h
  obtain ⟨d,s,g⟩ := grand_huge0.exp.poly_ok_iff.mp h
  exact ⟨_,by unfold grand; ustd [budget_std,cabin_std,s.mono (show 0 ≤ 2 by decide)],g⟩

lemma B_tick : Ev (1 ≤ budget) ∧ budget ≐[low] 1 := by
  have h : Ev (budget ≤ grand) := by unfold grand; ugrow [cabin_pos]
  ugrow [budget_one,h,grand_huge0.same_poly]

lemma γ_tick : Ev (0 < γ) ∧ γ ≺[low] 1 ∧ γ ≐[light] 1 := by
  refine ⟨.of_forall (Real.exp_pos _), (layer grand_huge0).2, ?_⟩
  simp only [γ,Real.exp_neg]
  ugrow [grand_huge0.exp.same_poly]

variable [Kind]

lemma margin_tick : Ev (0 < δ) ∧ δ ≺[light] 1 ∧ δ ≐[mac] 1 := by
  have h : margin grand ≺[light] 1 := (layer grand_huge0.exp).2
  ugrow [Kind.margin,h,δ_pos,light_mac,(δ_std.map (·⁻¹)).level_bound]

lemma latitude_tick : Ev (0 < cap0-cap) ∧ cap0-cap ≐[low] 1 := by
  have s : Std 1 (cap0-cap) := by ustd [Kind.cap,Kind.cap0]
  ugrow [caps,s.level_bound,(s.map (·⁻¹)).level_bound,spare_low]

end Scale

/-! ## Requirements for chart construction -/

section Chairs

variable [Zoom] [Depth] [Bench]

structure Seat (d : Hy Kit) : Prop extends Post d where
  bank : Bank d
  aligned : Ev (∀ i, d.has i → pole d (d.vertex i).x = poleVec (d.vertex i))
  germ : weak = true → Ev (∀ i, d.has i →
    pole d =ᶠ[𝓝 (d.vertex i).x] fun z =>
      normalized (met d.g z) (parallel (met d.f) (d.vertex i) z))

structure Chairs (a : Hy Lot) : Prop where
  seat {t : Hy Param} : Ev (t ∈ a.K) → Seat (a.d t)
  steady (j : ℕ) : Ev (a.Steady j)
  poles (j : ℕ) : Ev (Tracks j a.K (fun t => pole (a.d t)))

end Chairs

abbrev Blueprint := ℝ → ℝ → ℝ → (V 4 → V 4) → Kit → Lift → ConePatch

def Fits (make : Blueprint) : Prop :=
  ∀ [Zoom] [Early] [Depth] [Slow] [Bench] [Brief] [Kind],
    (∀ [UIdx] d, chart d = make roof r γ (pole d) d) →
      (∀ d : Hy Kit, Seat d → Spot d) ∧ (∀ a : Hy Lot, Chairs a → Prism.Thread a)

def ChartPlan : Prop := ∃ make : Blueprint, Fits make

/-! ## Echoes and vertices -/

lemma vertex_good {d : Kit} {i : Lift} {f : Fabric}
    (e : Echo d.period f) (h : (d.v i.1).Good (met f)) :
    (d.vertex i).Good (met f) := by
  have eq : met f (d.vertex i).x = met f (d.v i.1).x := (e.post _).int_mul _ _
  exact ⟨(dy_eq_zero _).not.mpr h.mem, mul_pos (by positivity) h.pos, by rw [eq]; exact h.pull, h.future⟩

lemma around_dy {x y : V 4} {a} (h : Around a x y) (k : ℤ) :
    Around a (dy k x) (dy k y) := by
  rw [Around,dy,dy,← smul_sub,norm_smul,rad_smul,Real.norm_eq_abs,mul_left_comm a]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

lemma vertex_agree {d : Kit} {i : Lift} {B}
    (g : Echo d.period d.g) (f : Echo d.period d.f) (h : d.Agree B (d.v i.1).x) :
    d.Agree B (d.vertex i).x := by
  intro y hy
  rw [← f.int_mul (-i.2) y,← g.int_mul (-i.2) y]
  apply h
  have eq : dy (-i.2 * d.period) (d.vertex i).x = (d.v i.1).x := by
    change dy _ (dy _ _) = _
    rw [← dy_add,neg_mul,neg_add_cancel,dy_zero]
  exact eq ▸ around_dy hy (-i.2 * d.period)

lemma vertex_tick [Bench] [Brief] {d : Hy Kit} {i : Hy Lift}
    (h : Ev (Ready cap budget d.g (d.v i.1))) :
    ‖(d.vertex i).E‖ ≲[low] 1 ∧ (d.vertex i).L ≐[low] rad (d.vertex i).x := by
  have g : Ev (‖(d.vertex i).E‖ ≤ budget ∧ budget⁻¹ ≤ (d.v i.1).L ∧
      (d.v i.1).L ≤ budget ∧ budget⁻¹ ≤ rad (d.v i.1).x ∧ rad (d.v i.1).x ≤ budget) :=
    h.mono fun h => ⟨h.frame,h.length.1,h.length.2,h.rad⟩
  constructor
  · ugrow [B_tick,g]
  · simp only [Kit.vertex, Vertex.scale, rad_smul]
    ugrow [B_tick,g]

end

/-! ## Spectra -/

lemma profile_bound {p : Param → Profile} {K : Set Param}
    (h : Profile.Family p K) (c : IsCompact K) (j : ℕ) :
    ∃ C, ∀ t ∈ K, ∀ ξ, jnorm j (p t) ξ ≤ C := by
  obtain ⟨B,_,band⟩ := h.band
  have ct : ContinuousOn (fun u => jnorm j (p u.1) u.2) (K ×ˢ {ξ | rad ξ ≤ B}) := by
    rintro ⟨t,x⟩ ⟨ht,_⟩
    rw [ContinuousWithinAt,nhdsWithin_prod_eq]
    exact ((h.tends _ ht _).tendsto_jnorm (WithTop.coe_le_coe.mpr (ENat.natCast_lt_top _).le)).mono_left
      (Filter.prod_mono le_rfl nhdsWithin_le_nhds)
  obtain ⟨C,hC⟩ := ((c.prod (isCompact_rad_le B)).image_of_continuousOn ct).bddAbove
  refine ⟨max 0 C, fun t ht ξ => ?_⟩
  rcases le_or_gt (rad ξ) B with l|l
  · exact le_max_of_le_right (hC ⟨(t,ξ),⟨ht,l⟩,rfl⟩)
  · have e : p t =ᶠ[𝓝 ξ] 0 := (continuous_rad.continuousAt.eventually_const_lt l).mono
      fun _ g => not_ne_iff.mp fun ne => g.not_ge (band _ ht _ ne).2
    rw [jnorm_congr e]
    exact le_max_of_le_left (by simp [jnorm_le_iff])

lemma spectrum {p : Hy (Param → Profile)} {K : Hy (Set Param)}
    (s : Std 2 p) (k : Std 2 K) (h : Ev (Profile.Family p K)) (c : Ev (IsCompact K))
    {q : Hy Profile} (m : Ev (q ∈ p '' K)) :
    Spectrum q where
  good := by
    filter_upwards [h,m] with _ h m
    obtain ⟨_,ht,e⟩ := m
    exact e ▸ h.good _ ht
  band := by
    obtain ⟨B,b,g⟩ := (Std.ev_exists (k:=2) (by ustd [s,k])).mp (h.mono Profile.Family.band)
    refine ⟨B,b,?_⟩
    filter_upwards [m,g] with _ m g
    obtain ⟨_,ht,e⟩ := m
    exact ⟨g.1,e ▸ g.2 _ ht⟩
  jets ξ j := by
    obtain ⟨C,b,g⟩ := (Std.ev_exists (k:=2) (by ustd [s,k])).mp
      ((h.and c).mono fun h => profile_bound h.1 h.2 j)
    refine JetAt.of_bound b.level_bound ?_
    filter_upwards [m,g,h] with _ m g h
    obtain ⟨_,ht,e⟩ := m
    rw [← e]
    exact ⟨((h.good _ ht).cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_lt_top _).le)),g _ ht _⟩

lemma flash {f : Hy (Param → Flash)} {K : Hy (Set Param)} {t : Hy Param}
    (s : Std 2 f) (k : Std 2 K) (h : Ev (ContinuousOn f K))
    (c : Ev (IsCompact K)) (g : Ev (∀ t ∈ K, (f t).Good)) (m : Ev (t ∈ K)) :
    MacroFlash (f t) where
  freq := compact_band k c (s.map fun f t => rad (f t).ξ) (h.mono fun h =>
    (continuous_rad.comp Flash.continuous_freq).comp_continuousOn h)
    (g.mono fun g _ ht => rad_eq_zero.not.mpr (g _ ht).freq) m
  re := compact_le k c (s.map fun f t => ‖(f t).re‖)
    (h.mono fun h => Flash.continuous_re.norm.comp_continuousOn h) m
  im := compact_le k c (s.map fun f t => ‖(f t).im‖)
    (h.mono fun h => Flash.continuous_im.norm.comp_continuousOn h) m

/-! ## Common estimates -/

section Common

variable [Zoom] [Bench] {d : Hy Kit} (h : Bank d) (hd : Ev (Inside hall d))
include h

lemma Bank.ric [EAlg.GeometryAPI] : Ev (Optic.RicFlat cap0 d.g) :=
  h.reg.mono Optic.ricFlat_of_reg

lemma Bank.block : Ev (Echo period (panelField d) ∧ panelField d 0 = 0 ∧
    (panelField d).Pos ∧ (panelField d).Adapted d.g) := by
  filter_upwards [h.reg,h.axis] with _ r a using a.block r.echo r.good

lemma Bank.poleSpec (hc : weak = false →
    Ev (∀ z ∈ X, ∃ a : ℝ, 0 < a ∧ d.Y z = a • pole d z)) :
    PoleSpec d where
  zero := h.axis.mono PoleField.zero
  echo := h.axis.mono PoleField.echo
  jet := h.pole_mild.raw
  unit := h.axis.mono fun h _ hz => (h.unit _ hz).1
  future := h.axis.mono fun h _ hz => (h.unit _ hz).2
  clock := hc

include hd

lemma Bank.fakeBase : Optic.Background d.period d.f := by
  apply h.model.background
  filter_upwards [h.fake,hd] with _ f hd
  rw [hd.period]
  exact f.echo

lemma Bank.foundation [EAlg.GeometryAPI] [Brief]
    (ready : Ev (∀ i ∈ d.slots, Ready cap budget d.g (d.v i))) :
    Optic.Foundation d := by
  have e : Ev (Echo d.period d.g) := by
    filter_upwards [h.reg,hd] with _ r hd
    rw [hd.period]
    exact r.echo
  have ticks (i : Hy Lift) (hi : Ev (d.has i)) :=
    vertex_tick (d:=d) (i:=i) ((ready.and hi).mono fun h => h.1 _ h.2)
  refine ⟨?_,?_,h.old.background e,?_,?_,?_,?_⟩
  · filter_upwards [hd,period_pos] with _ hd p
    rw [hd.period]; exact p
  · have g : Ev ((2:ℝ)^d.period = 2^period ∧ 1 ≤ (2:ℝ)^period) :=
      hd.mono fun h => ⟨by rw [h.period]; rfl, one_le_pow₀ (by norm_num)⟩
    ugrow [g,(period_std.map ((2:ℝ)^·)).level_bound]
  · filter_upwards [h.ric,hd,caps] with _ r hd c
    rw [hd.cap]
    exact fun _ hz lt => r _ hz (lt.trans c.2.1)
  · filter_upwards [ready,e] with _ r e i hi using vertex_good e (r _ hi).toGood
  · intro i hi
    ugrow [ticks i hi, low_light, light_mac]
  · intro i hi
    ugrow [ticks i hi, low_light, light_mac]

omit h hd

variable [Depth]

structure Studio (a : Hy Lot) : Prop extends Chairs a where
  profile : Ev (∀ i ∈ a.slots, Profile.Family (fun t => (a.d t).profile i) a.K)
  strong : weak = false → ∃ p : Hy Profile, Std 2 p ∧ Ev (StrongProfile p ∧
    ∀ t ∈ a.K, Strong S budget b r cabin charge p (a.d t))
  grove : Grove a

lemma Studio.blocks {a : Hy Lot} (h : Studio a) (j : ℕ) :
    Ev (Tracks j a.K (fun t => panelField (a.d t))) := by
  have g : Ev (∀ t ∈ a.K, Good (a.d t).g ∧ PoleField period (a.d t).g (pole (a.d t))) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun ht => (h.seat ht).good.and (h.seat ht).bank.axis
  filter_upwards [g,h.steady (j+1),h.poles j] with _ g s p using
    tracks_panel s.g p (fun _ ht => (g _ ht).1) (fun _ ht => (g _ ht).2)

lemma Studio.pack [Early] [Slow] [Brief] [Kind] {make : Blueprint}
    (g : Fits make) (e : (∀ [UIdx] d, chart d = make roof r γ (pole d) d))
    {a : Hy Lot} (h : Studio a) :
    Sweep a :=
  ⟨h.steady, fun ht => (g e).1 _ (h.seat ht), h.profile,h.strong,(g e).2 _ h.toChairs,
    h.poles,h.blocks,h.grove⟩

end Common

/-! ## Strong placement preparation -/

def clockMode (d : Kit) := fromClock d.g d.Y

def Timed (d : Kit) : Prop :=
  ∀ z ∈ X, (Cone.ofSlice (met d.g z)).time (d.Y z)

section Strong

lemma clock_tracks {a : Lot} {j} (h : a.Steady j) (g : ∀ t ∈ a.K, Timed (a.d t)) :
    Tracks j a.K (fun t => clockMode (a.d t)) :=
  Pole.tracks_clock h.g h.Y g

lemma clock_aligned {d : Kit} {S B b r ρ}
    (h : d.StrongTests S B b r ρ) (e : Echo d.period (clockMode d))
    (vertex : ∀ i, d.has i → Vertex.Good (met d.g) (d.vertex i))
    (i) (hi : d.has i) :
    clockMode d (d.vertex i).x = poleVec (d.vertex i) := by
  exact (e.int_mul i.2 (d.v i.1).x).trans (Pole.clock_at (v := d.v i.1) (Y:=d.Y)
      (by simpa using vertex (i.1,0) hi) (h.clock _ hi))

lemma beam_strong : Beam.strong.Good :=
  have g : rad (-axis) = 1 := by rw [rad_neg]; simp [axis,rad]
  ⟨g,g,by norm_num [Beam.strong]⟩

variable [Zoom] [Depth] [Bench] [Brief] [Early] [EAlg.GeometryAPI]

lemma seat_strong (s : weak = false) (mode : Ev (pole = clockMode)) (hg : Ev hall.Good)
    {d : Hy Kit} (bank : Bank d) (hd : Ev (Inside hall d)) (rung : Rung d)
    (time : Ev (Timed d)) {p : Hy Profile} (sp : Std 2 p) (hp : Ev (StrongProfile p))
    (h : Ev (Strong S budget b r cabin charge p d)) :
    Seat d := by
  have nw : weak ≠ true := by simp [s]
  have ready : Ev (∀ i ∈ d.slots, Ready cap budget d.g (d.v i)) := by
    filter_upwards [h,hd] with _ h hd i hi
    have r := h.tests.ready _ hi
    rw [h.fake,hd.cap] at r
    exact r
  have f := bank.foundation hd ready
  refine {
    hall_good := hg
    period_eq := hd.mono Inside.period
    cap0_eq := hd.mono Inside.cap0
    cap_eq := hd.mono Inside.cap
    rung := rung
    reg := bank.reg
    damped := bank.damped
    fake := bank.fake
    fair := bank.old.fair
    fair_f := bank.model.fair
    foundation := f
    background_f := bank.fakeBase hd
    ric := bank.ric
    strong := fun _ => ⟨p,sp,hp.and h⟩
    request := fun w => (nw w).elim
    strongBase := fun _ => ⟨f, ?_, h.mono fun h => h.tests.spaced⟩
    weakBase := fun w => (nw w).elim
    ready := ready
    spectrum := ?_
    beam := ?_
    amplitude := ?_
    ramp := by ugrow [h.mono Strong.ramp]
    flash1 := fun w => (nw w).elim
    flash2 := fun w => (nw w).elim
    axis := bank.poleSpec (fun _ => ?_)
    block_jet := bank.block_mild.raw
    block_good := bank.block
    bank := bank
    aligned := ?_
    germ := fun w => (nw w).elim
  }
  · have n : Ev (0 ≤ (d.slots.card : ℝ) ∧ (d.slots.card : ℝ) ≤ budget / b) :=
      h.mono fun h => ⟨by positivity,h.tests.count⟩
    tempoB [n,budget_tick]
  · intro i hi
    exact spectrum (sp.map fun p _ => p) (.const {0}) (hp.mono fun h => h.good.family)
      (.of_forall (by intro; exact isCompact_singleton))
      ((h.and hi).mono fun g => ⟨0,rfl,(g.1.profile _ g.2).symm⟩)
  · filter_upwards [h,hp] with _ h hp i hi
    rw [h.beam _ hi,h.profile _ hi]
    exact ⟨beam_strong,hp.support⟩
  · intro i hi
    ugrow [(h.and hi).mono fun g => g.1.amp _ g.2,budget_tick]
  · filter_upwards [time,mode] with _ time mode
    rw [mode]
    exact fun _ hz => Pole.clock_axis hz (time _ hz)
  · filter_upwards [h,f.vertex,bank.axis,mode,hd] with _ h v a mode hd
    rw [mode] at a ⊢
    apply clock_aligned h.tests _ v
    rw [hd.period]
    exact a.echo

lemma studio_strong [Render.UpgradeAPI] (s : weak = false) (mode : Ev (pole = clockMode))
    (hg : Ev hall.Good) {a : Hy Lot} {u : Hy (Basis Param)}
    (su : Std 1 u) (hu : ∀ j : ℕ, Ev (u.Good j S)) {n : Hy ℕ}
    (e : Ev (hall = u.hall.repeated n)) {p : Hy Profile} (sp : Std 2 p)
    (hp : Ev (StrongProfile p))
    (h : ∀ j : ℕ, Ev (StrongRequest j S budget b r cabin charge u n p a)) :
    Studio a := by
  have storage : Storage (clocks u) := by
    refine ⟨su.map clocks, ?_, fun j => ?_⟩
    · change Ev (u.hall.period ∣ hall.period)
      filter_upwards [e] with _ e
      rw [e]
      exact dvd_mul_right ..
    · change Ev ((clocks u).Good S hall.cap0 j)
      filter_upwards [e,hu j] with _ e hu
      rw [e]
      exact clocks_good hu
  have has : Ev (∀ t ∈ a.K, (clocks u).has (a.d t).g (a.d t).f (pole (a.d t))) := by
    filter_upwards [mode,h 0] with _ mode h t ht
    obtain ⟨v,hv,g,y⟩ := h.basis _ ht
    refine ⟨v,hv,g,(h.strong _ ht).fake.trans g,?_⟩
    rw [mode,clockMode,g,y]; rfl
  have time : Ev (∀ t ∈ a.K, Timed (a.d t)) := by
    filter_upwards [hu 0,h 0] with _ hu h t ht
    obtain ⟨v,hv,g,y⟩ := h.basis _ ht
    rw [Timed,g,y]
    exact (hu.clock _ hv).time
  have strong := (h 0).mono StrongRequest.strong
  refine {
    seat := ?_
    steady := fun j => (h j).mono StrongRequest.steady
    poles := fun j => ?_
    profile := ((h 0).and hp).mono fun g => g.1.family g.2
    strong := fun _ => ⟨_,sp,hp.and strong⟩
    grove := storage.grove has
  }
  · intro t ht
    refine seat_strong s mode hg (storage.bank (ht.mp (has.all t))) ?_ ?_
      (ht.mp (time.all t)) sp hp (ht.mp (strong.all t))
    · filter_upwards [e,h 0,ht] with _ e h ht
      rw [e]
      exact h.inside _ ht
    · rw [Rung,ite_eq_right (by simp [s])]
      exact ⟨u,su,hu,storage.tiled.and (((h 0).and ht).mono fun g => g.1.basis _ g.2)⟩
  · filter_upwards [h j,time,mode] with _ h time mode
    rw [mode]
    exact clock_tracks h.steady time

end Strong

/-! ## Weak placement preparation -/

section Weak

lemma maskShelf {j S B v} {a : Lot} (w : WeakRequest j S B v a) :
    Shelf j a.K (fun t => (a.d t).mask) :=
  ⟨w.steady.compact, w.steady.mask, ⟨v.period,w.hall.pos,fun t ht => by
    rw [← (w.inside t ht).period]; exact (w.weak _ ht).mask_echo⟩, fun _ ht => (w.weak _ ht).mask_zero⟩

lemma weak_ready {d : Kit} {S B} (w : Weak S B d) (b : 0 < B) (i) (hi : i ∈ d.slots) :
    Ready d.cap B d.g (d.v i) := by
  have r := w.tests.ready i hi
  have e := w.tests.site i hi (d.v i).x (by
    rw [Around,sub_self,norm_zero]
    exact mul_nonneg (inv_pos.mpr b).le (rad_nonneg _))
  exact { r with pull := by rw [met,← e]; exact r.pull }

lemma patches_aligned {d : Kit} {S B} (w : Weak S B d) (b : 0 < B) (i) (hi : d.has i) :
    fromPatches B d (d.vertex i).x = poleVec (d.vertex i) ∧
    fromPatches B d =ᶠ[𝓝 (d.vertex i).x] (fun z =>
      normalized (met d.g z) (parallel (met d.f) (d.vertex i) z)) := by
  have v j (hj : d.has j) : Vertex.Good (met d.g) (d.vertex j) :=
    vertex_good w.reg.echo (weak_ready w b _ hj).toGood
  have g := Pole.patches_germ b w.reg.good (fun j hj => (v j hj).mem)
    w.tests.spaced hi (v i hi) (EAlg.mat.continuous.continuousAt.comp
      (w.reg.cd.contDiffAt (v i hi).mem).continuousAt)
  refine ⟨?_,g⟩
  simp only [g.self_of_nhds,parallel_at,(poleVec_unit (v i hi)).normalized_eq]

variable {a : Hy Lot}

lemma std_slot {k} (s : Std k a) {i : Hy ℕ} (hi : Ev (i ∈ a.slots)) :
    Std k i :=
  (s.map fun a => a.slots.sup id).of_le (hi.mono fun h => Finset.le_sup (f := id) h)

variable [Zoom] [Depth] [Bench] [Brief] [Early] [EAlg.GeometryAPI]
variable (s : weak = true) (mode : Ev (pole = fromPatches budget))
    (sa : Std 1 a) (h : ∀ j : ℕ, Ev (WeakRequest j S budget hall a))
include s mode sa h

lemma seat_weak {t : Hy Param} (ht : Ev (t ∈ a.K)) (bank : Bank (a.d t)) :
    Seat (a.d t) := by
  have g : Ev (Weak S budget (a.d t)) := ((h 0).and ht).mono fun p => p.1.weak _ p.2
  have steady := (h 0).mono WeakRequest.steady
  have c := steady.mono KitFamily.Steady.compact
  have hd : Ev (Inside hall (a.d t)) := ((h 0).and ht).mono fun p => p.1.inside _ p.2
  have b : Ev (0 < budget) := budget_one.mono (zero_lt_one.trans_le ·)
  have ready : Ev (∀ i ∈ (a.d t).slots, Ready cap budget (a.d t).g ((a.d t).v i)) := by
    filter_upwards [g,hd,b] with _ g hd b i hi
    have r := weak_ready g b i hi
    rw [hd.cap] at r
    exact r
  have slots : Ev ((a.d t).slots = a.slots) := (steady.and ht).mono fun p => p.1.slots _ p.2
  have slot {i : Hy ℕ} (hi : Ev (i ∈ (a.d t).slots)) : Ev (i ∈ a.slots) := by
    filter_upwards [slots,hi] with _ e hi using e ▸ hi
  have sa2 := sa.mono (show 1 ≤ 2 by decide)
  have k := sa2.map KitFamily.K
  have amp {i : Hy ℕ} (hi : Ev (i ∈ (a.d t).slots)) : (a.d t).amp i ≲[mac] 1 :=
    compact_le k c (f := fun t => (a.d t).amp i) (by ustd [sa2,std_slot sa2 (slot hi)])
      ((steady.and (slot hi)).mono fun p => p.1.amp _ p.2) ht
  have m : Mild (a.d t).mask :=
    mild_of_shelf (sa.map KitFamily.K) (sa.map fun a t => (a.d t).mask)
      (fun j => (h j).mono maskShelf) (ht.mono fun ht => ⟨_,ht,rfl⟩)
  have f := bank.foundation hd ready
  have ns : weak ≠ false := by simp [s]
  refine {
    hall_good := (h 0).mono WeakRequest.hall
    period_eq := hd.mono Inside.period
    cap0_eq := hd.mono Inside.cap0
    cap_eq := hd.mono Inside.cap
    rung := by
      rw [Rung,ite_eq_left s]
      exact ⟨a,sa2,h, ht.mono fun ht => ⟨_,ht,rfl⟩⟩
    reg := bank.reg
    damped := bank.damped
    fake := bank.fake
    fair := bank.old.fair
    fair_f := bank.model.fair
    foundation := f
    background_f := bank.fakeBase hd
    ric := bank.ric
    strong := fun s => (ns s).elim
    request := fun _ => g
    strongBase := fun s => (ns s).elim
    weakBase := fun _ => ⟨f, ?_,?_,bank.fakeBase hd,g.mono Weak.mask_echo,fun _ => m.raw,budget,
      budget_std.level_bound,budget_one.and (g.mono fun g => g.tests.mask)⟩
    ready := ready
    spectrum := ?_
    beam := g.mono fun g _ hi => ⟨g.beam _ hi,g.support _ hi⟩
    amplitude := amp
    ramp := compact_le k c (sa2.map fun a t => (a.d t).ramp) (steady.mono KitFamily.Steady.ramp) ht
    flash1 := fun _ hc => flash (sa2.map fun a t => (a.d t).flash1) k
      (steady.mono KitFamily.Steady.flash1) c (by
        filter_upwards [h 0, hc] with _ h hc t ht
        exact (h.weak t ht).flash1 ((h.inside t ht).cap.trans_lt hc)) ht
    flash2 := fun _ hc => flash (sa2.map fun a t => (a.d t).flash2) k
      (steady.mono KitFamily.Steady.flash2) c (by
        filter_upwards [h 0, hc] with _ h hc t ht
        exact (h.weak t ht).flash2 ((h.inside t ht).cap.trans_lt hc)) ht
    axis := bank.poleSpec (fun s => (ns s).elim)
    block_jet := bank.block_mild.raw
    block_good := bank.block
    bank := bank
    aligned := ?_
    germ := fun _ => ?_
  }
  · have e : Ev (((a.d t).slots.card : ℝ) = a.slots.card) := slots.mono fun e => by rw [e]
    ugrow [e,(sa2.map fun a => (a.slots.card : ℝ)).level_bound]
  · intro i hi
    tempoB [amp (i:=i.1) (hi.mono fun hi => hi.1)]
  · intro i hi
    exact spectrum (p := fun t => (a.d t).profile i) (by ustd [sa2,std_slot sa2 (slot hi)]) k
      (((h 0).and (slot hi)).mono fun p => p.1.profile _ p.2) c (ht.mono fun ht => ⟨_,ht,rfl⟩)
  · filter_upwards [g,b,mode] with _ g b e
    rw [e]
    exact fun _ hi => (patches_aligned g b _ hi).1
  · filter_upwards [g,b,mode] with _ g b e
    rw [e]
    exact fun _ hi => (patches_aligned g b _ hi).2

lemma studio_weak [Render.UpgradeAPI] (sb : Std 1 budget) (sp : Std 1 period) :
    Studio a := by
  have storage : Storage (patches budget period a) := by
    refine ⟨by ustd [sb,sp,sa], .of_forall (dvd_refl _), fun j => ?_⟩
    filter_upwards [budget_one,h (j+1)] with _ b w using patches_good b w
  have has : Ev (∀ t ∈ a.K, (patches budget period a).has (a.d t).g (a.d t).f (pole (a.d t))) := by
    filter_upwards [mode] with _ e
    rw [e]
    exact fun _ ht => ⟨_,ht,rfl,rfl,rfl⟩
  refine {
    seat := fun ht => seat_weak s mode sa h ht (storage.bank (ht.mp (has.all _)))
    steady := fun j => (h j).mono WeakRequest.steady
    poles := fun j => ?_
    profile := (h 0).mono WeakRequest.profile
    strong := fun e => Bool.noConfusion (s.symm.trans e)
    grove := storage.grove has
  }
  filter_upwards [storage.good j,mode] with _ g e
  rw [e]
  exact g.pole

end Weak

/-! ## Setting up the script -/

def script [Zoom] (make : Blueprint) (w : Bool) (v : Hy Hall) (B θ : Hy ℝ)
    (mode : Hy (Kit → V 4 → V 4)) : Script where
  base := {
    weak := w
    period := v.period
    cap0 := v.cap0
    cap := v.cap
    budget := B
    δ := margin (B + θ⁻¹)
    cabin := θ
    charge := θ
    pole := mode
    chart := fun _ _ => default
  }
  chart := fun k d => make (v.cap + (v.cap0-v.cap) * (5/12)) (b^k) (Real.exp (-(B + θ⁻¹))) (mode d) d

lemma order {I : Hy ℕ} {θ} (h : Levels I θ) (j : ℕ) : Ev (j ≤ I) :=
  (not_std_iff.mp h.huge j (.const _)).mono le_of_lt

lemma brief [Zoom] [Depth] (make : Blueprint) (w : Bool)
    {v : Hy Hall} {I} {B θ : Hy ℝ} (mode : Hy (Kit → V 4 → V 4))
    (h : Levels I θ) (sv : Std 2 v) (hg : Ev v.Good)
    (sb : Std 2 B) (hb : Ev (1 ≤ B)) :
    letI := (script make w v B θ mode).bench
    Brief :=
  letI := (script make w v B θ mode).bench
  ⟨sv.map Hall.period, sv.map Hall.cap0, sv.map Hall.cap, sb,
    show Std 2 (margin (B + θ⁻¹)) from by ustd [sb,h.theta],
    h.theta, h.theta, hg.mono Hall.Good.pos,
    hg.mono (fun g => ⟨g.cap_pos,g.lt,g.caps⟩), hb, .of_forall (Real.exp_pos _),
    margin_lt (rich hb h.pos h.tiny), h.pos,h.pos,h.tiny,h.tiny⟩

public theorem preparation [Render.UpgradeAPI] [EAlg.GeometryAPI]
    (plan : ChartPlan) : Preparation where
  strong I θ u e h su hu se he := by
    obtain ⟨make,f⟩ := plan
    let v : Hy Hall := u.hall.repeated e.n
    let s := script make false v e.B θ clockMode
    refine ⟨s,rfl,?_⟩
    intro _ _ a ha
    have sv : Std 2 v := by unfold v; ustd [su.mono (show 1 ≤ 2 by decide),se]
    have hg : Ev v.Good := (hu.and he).mono fun g => g.1.hall.repeated g.2.1
    let := s.bench
    have : Brief := brief make false clockMode h sv hg (se.map Extras.B) he.right.right.left
    have : Kind :=
      ⟨su.map (fun u => u.hall.cap0), su.map (fun u => u.hall.cap), .of_forall rfl⟩
    exact ⟨inferInstance,Studio.pack f (fun _ => rfl)
      (studio_strong rfl (.of_forall rfl) hg su
        (fun j => (hu.and (order h j)).mono fun g => g.1.of_le g.2) (n := e.n) (.of_forall rfl)
        (se.map Extras.p) he.right.left
        (fun j => (ha.and (order h j)).mono fun g => g.1.of_le g.2))⟩
  weak I θ q h sq hq := by
    obtain ⟨make,f⟩ := plan
    let s := script make true q.v q.B θ (fromPatches q.B)
    refine ⟨s,rfl,?_⟩
    intro _ _
    have sv := sq.map Booking.v
    have sb := sq.map Booking.B
    have w := hq.right.left
    let := s.bench
    have : Brief := brief make true (fromPatches q.B) h (sv.mono (by decide))
      (w.mono WeakRequest.hall) (sb.mono (by decide)) hq.left
    have : Kind := ⟨sv.map Hall.cap0,sv.map Hall.cap,.of_forall rfl⟩
    exact ⟨inferInstance, Studio.pack f (fun _ => rfl)
      (studio_weak rfl (.of_forall rfl) (sq.map Booking.a)
        (fun j => (w.and (order h j)).mono fun g => g.1.of_le g.2)
        sb (sv.map Hall.period))⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop
