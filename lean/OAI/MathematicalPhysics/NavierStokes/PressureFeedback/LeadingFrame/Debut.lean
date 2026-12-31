module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Dock
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Premium
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Datebook
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion.Plate.Receipt
import OAI.Analysis.AsymptoticField.Pushforward
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ActiveTimeNeighborhoods

/-!
# Joint price of the peak and the paired-trajectory criterion

* Though the clock value can be very expensive, its shift across
  labels at fixed active time can be very cheap. Given the seat
  evidence, we budget peak shifts **including the variation due
  to the lane speed**.
* The sales criteria: put together receipts (long and short),
  static data and agreement to get Meter inputs and then prices.
* Interfaces: setting before and after O clearance, and reading the base
  station (A19 motion).
-/

open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.LeadingFrame

open Analysis.AsymptoticField

set_option autoImplicit false

variable [Scale]

namespace Stamp

open MovingDomain ApertureScript Orr StressInverse Cadence PortEnvironment ClockAgreement Set
open BufferedCylinder (Day Hall)
open Material (Farm)
open scoped FastCol Matrix Matrix.Norms.Elementwise

/-!
## Shift prices

Given lane speed through broad caps, we test on smaller caps, so
its variation improves by the reach factor. And a value shift bound
can also pay relative jets through the closed cap.
-/

/-- A shift bound through petite directions yields the relative jets
through the closed cap. Work on a cap patch (`T`) around the point:
by dilating, the slit fare for the shift bounds values throughout.
Then interpolate on that patch, and recover the closed-cap jets. -/
theorem cjet_of_shift
    {S : Set AsymptoticVector3} {k : AsymptoticVector3 → AsymptoticVector3} (hk : IsLinearMap 𝓡 k)
    (step : ∀ x ∈ S, ∀ v, ‖k v‖ < 1 → x + v ∈ S)
    {f : AsymptoticVector3 → 𝓡} {A : ℝ}
      (hf : MovingDomain.HasLineExtensionBound (MovingDomain.plate S {v | ‖k v‖ < 1}) f)
    (h : Shift (MovingDomain.plate S {v | ‖k v‖ < 1}) f A) {x} (hx : x ∈ S) :
    JetBound {v | ‖k v‖ ≤ 1} (fun y => f y - f x) x A := by
  let T := {y ∈ S | ‖k (y - x)‖ < 1}
  have xT : x ∈ T := ⟨hx, by rw [sub_self, hk.map_zero, norm_zero]; exact zero_lt_one⟩
  have u := MovingDomain.plate_ok_cap hk step
  have v := MovingDomain.plate_ok_cap (S := T) hk (fun y hy v hv => ⟨step y hy.1 v hv, by
    rw [add_sub_right_comm, hk.map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt hy.2 hv)⟩)
  have fn := (hf.loan.sub (.const _ (f x))).restrict
    (S := MovingDomain.plate T _) ⟨fun _ hy => hy.1, fun _ => Subset.rfl⟩
  refine (fn.filed.improve_plate v (MovingDomain.cap_dilates hk)
    (h _ _ (u.ray hx (u.zero hx))).nonneg ?_).cjet_cap v hk xT
  intro y hy
  obtain ⟨c, hc, hcv⟩ := MovingDomain.cap_dilates hk (y - x) hy.2
  have mem : c⁻¹ ∈ MovingDomain.slit := MovingDomain.slit_of_norm_lt
    (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hc)
  simpa [inv_smul_smul₀ (norm_pos_iff.mp (zero_lt_one.trans hc))] using
    (h _ _ (u.ray hx hcv)).bound mem

theorem Petite.cap {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [FiniteDimensional 𝓡 X] {S : Set X} {k : X → X} (hk : IsLinearMap 𝓡 k)
    (step : ∀ x ∈ S, ∀ v, ‖k v‖ < 1 → x + v ∈ S) :
    Petite (MovingDomain.plate S {v | ‖k v‖ < 1}) := by
  refine ⟨MovingDomain.plate_ok_cap hk step, fun x hx v hv => ?_⟩
  obtain ⟨c, hc, hcv⟩ := MovingDomain.exists_dilator (show ‖k v‖ < 1 from hv)
  refine ⟨‖c‖, hc, fun z hz => ?_⟩
  have hm : ‖k (z • v)‖ < 1 := by
    rw [hk.map_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans_lt hcv
  exact ⟨hm, step _ hx _ hm⟩

variable [Params]

theorem petite_lot {d : ProbeBudget} {land} (h : Plaza d land) :
    Petite (lot d land) :=
  Petite.cap (cap_linear ..) (fun x hx v hv => h.stable _ hx _ (by simpa using hv.le))

section
variable [HarmonicTransfer.FarApart]

theorem cap_means (s : Tier) {v : AsymptoticVector3} :
    ‖cap s.H s.payZ v‖ ≤ 1 ↔ ‖v‖ ≤ s.H⁻¹ ∧ ‖v 2‖ ≤ s.payZ⁻¹ :=
  cap_le s.H_pos s.H_payZ

theorem cap_hint {d : ProbeBudget} {S} {x v} (hv : v ∈ (lot d S).dir x) :
    ‖v‖ ≤ d.tier.H⁻¹ ∧ ‖v 2‖ ≤ d.tier.payZ⁻¹ := by
  change ‖cap _ _ v‖ < 1 at hv
  exact (cap_means _).mp hv.le

lemma broad_of_cap {s : Tier} {v}
    (hv : ‖cap s.H s.payZ v‖ ≤ 1) : v ∈ broad :=
  ((cap_means _).mp hv).1.trans (by cases s <;> tfast)

end

/-- A scalar paid at broad caps throughout a sale region. -/
structure Broad (S : Set AsymptoticVector3) (f : AsymptoticVector3 → 𝓡) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  reg : RegularOn f S
  jet : ∀ x ∈ S, JetBound broad f x B

namespace Broad

abbrev reach (s : Tier) := s.H / price 300

variable {S : Set AsymptoticVector3} {d : ProbeBudget} {f : AsymptoticVector3 → 𝓡} {B : ℝ}

theorem mono {B'} (h : Broad S f B) (he : B ≤ B') : Broad S f B' :=
  ⟨h.nonneg.trans he, h.reg, fun x hx => (h.jet x hx).mono he⟩

theorem menu [Material.Farm] {r top} (h : Menu top r B) (hs : S ⊆ yard 8)
    (hb : 0 ≤ B) {i} (hi : i ∈ irange 0 top) :
    Broad S (r i) B :=
  ⟨hb, (h.reg _ hi).mono hs, fun x hx => (h.fees _ hi x (hs hx)).2.1⟩

variable [HarmonicTransfer.FarApart]

omit [Scale] in
theorem large (s : Tier) : 1 < reach s := by cases s <;> tfast

theorem dilate (s : Tier) {v : AsymptoticVector3} (hv : ‖v‖ ≤ s.H⁻¹) :
    ∃ c : 𝓡, 1 < ‖c‖ ∧ ‖c‖ = reach s ∧ c • v ∈ broad := by
  obtain ⟨c, -, hc⟩ := MovingDomain.exists_billet (zero_lt_one.trans (large s))
  refine ⟨c, hc.symm ▸ large s, hc, ?_⟩
  change ‖c • v‖ ≤ _
  rw [norm_smul, hc]
  exact (mul_le_mul_of_nonneg_left hv (zero_lt_one.trans (large s)).le).trans (by
    cases s <;> tfast)

theorem loan (h : Broad S f B) (ho : (lot d S).OK) :
    MovingDomain.LineExtensionBound (lot d S) f B := by
  refine MovingDomain.lineExtensionBound_plate_of_cjet ho ?_ h.nonneg h.reg h.jet
  intro v hv
  change v ∈ (lot d S).dir 0 at hv
  obtain ⟨c, hc, -, hv⟩ := dilate _ (cap_hint hv).1
  exact ⟨c, hc, hv⟩

theorem fare (h : Broad S f B) (ho : IsOpen S) {x v}
    (hm : ∀ z ∈ MovingDomain.slit, x + z • v ∈ S)
    (s : Tier) (hv : ‖v‖ ≤ s.H⁻¹) :
    Fare (fun z => f (x + z • v) - f x) (B / reach s) := by
  obtain ⟨c, hc, e, hv⟩ := dilate _ hv
  rw [← e]
  exact MovingDomain.fare_slide h.reg ho hm (fun z hz => h.jet _ (hm _ hz)) hc hv

theorem shift (h : Broad S f B) (ho : (lot d S).OK) :
    Shift (lot d S) f (B / reach d.tier) :=
  fun _ _ hr => h.fare ho.open_dom hr.stays _ (cap_hint (hr.mem_dir ho)).1

end Broad

/-! ## Green lights: from seat prices to the sale -/

namespace Almanac
variable (a : Almanac)

/-- Budget for a rate. -/
abbrev sprint := a.tier.fee 354 354 701

abbrev accuracy :=
  a.tier.which (piScale (-0.12)) (piScale (-0.12)) (ki (-0.104))

abbrev modulation := (rateH a.d)⁻¹ ^ 100

/-- Time, pose and shift certification for a sale. -/
structure Hallmark (k : Run AsymptoticVector3) (s : AsymptoticVector3 → Seat) : Prop where
  run : k.Good
  measured : ∀ x ∈ k.land.dom, a.Measured (s x)
  active : a.Active k s

/-- Song evidence, including the price of every speed. -/
structure Lively (r : Song AsymptoticVector3) (land : Set AsymptoticVector3) : Prop where
  start : r.a = Slot.phi 0.001
  last : r.b = Slot.phi 0.40
  melody : Broad land r.l (rateH a.d / ‖r.w‖)
  modulates : rateH a.d / ‖r.w‖ / Broad.reach a.tier ≤ a.modulation
  rates : ∀ i ∈ irange 0 2, Broad land (fun x => (r.atLabel x).beats.rate i) a.sprint
  length : a.drift ≤ ‖r.w‖ / rateH a.d ^ 100

variable {a}

theorem days (ht : a.tier ≠ .E) : a.active = a.d.days := by
  unfold active
  cases e : a.tier
  · contradiction
  · rfl
  · rfl

section
variable [Material.Farm]

theorem cyan_rate (i : Fin 3) (b) :
    rateQ (cyan i) b = fun x => ((airQ (cyan i)).atLabel x).beats.rate b := by
  funext x
  simp only [rateQ, both, cyan, Fin.addCases_right]

theorem ord_rate (d : 𝓡) (i : Fin 3) (b) :
    rateQ (ord i) b = fun _ => (flowQ d endDay).beats.rate b := by
  funext x
  simp only [rateQ, both, ord, Fin.addCases_left]
  rfl

end

variable [HarmonicTransfer.FarApart] {S : Set AsymptoticVector3}

theorem melody {len} (hl : Broad S (fun x => (len x)⁻¹) (price 300))
    (freq height : 𝓡) :
    Broad S (air freq len height).l (rateH a.d / ‖freq⁻¹‖) := by
  have le : ‖freq‖ * price 300 ≤ rateH a.d / ‖freq⁻¹‖ := by
    rw [norm_inv, div_inv_eq_mul, mul_comm]
    gcongr
    unfold rateH
    cases a.d.tier <;> tfast
  simp only [air, div_eq_mul_inv]
  exact ⟨(mul_nonneg (norm_nonneg freq) hl.nonneg).trans le,
    (RegularOn.const _).mul hl.reg, fun x hx => ((JetBound.const _).mul (hl.jet x hx)).mono le⟩

section
variable [Material.Farm] [Badge] [Lamp]

theorem livelyI (hs : S ⊆ yard 8) : a.Lively (chirpI a.d) S := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · refine melody ?_ _ _
    have n : ‖bulbI⁻¹‖ ≤ price 300 := by tfast
    exact ⟨by tfast, RegularOn.const _, fun _ _ => (JetBound.const _).mono n⟩
  · unfold chirpI rateH modulation rateH tier
    cases a.d.tier <;> tfast
  · intro i hi
    exact (Broad.menu (Lamp.menuI 0) hs (by tfast) hi).mono (by
      unfold sprint; cases a.tier <;> tfast)
  · unfold chirpI rateH drift tier
    cases a.d.tier <;> tfast

theorem livelyQ (ht : a.tier = .K) (hs : S ⊆ yard 8) (i : Fin 3) :
    a.Lively (airQ (cyan i)) S := by
  change a.d.tier = _ at ht
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · have bulb := Lamp.bulbQ (cyan i)
    refine melody ?_ _ _
    exact ⟨by tfast, (bulb.reg.inv fun x hx => (bulb.pos x hx).ne').mono hs,
      fun x hx => (bulb.fees x (hs hx)).2⟩
  · unfold rateH modulation rateH tier
    rw [ht]; tfast
  · intro j hj
    rw [← cyan_rate]
    refine (Broad.menu (Lamp.menuQ _) hs (by tfast) ?_).mono (by
      unfold sprint tier; rw [ht]; tfast)
    simpa only [topQ, both, cyan, Fin.addCases_right] using hj
  · unfold rateH drift tier
    rw [ht]; tfast

end

variable (a)

theorem peak_error :
    max a.drift (max ((a.sprint / Broad.reach a.tier) * a.cap) (a.sprint * a.drift))
    ≤ a.accuracy := by
  unfold accuracy sprint drift cap
  cases a.tier <;> tfast

theorem better : a.drift ≤ a.accuracy :=
  (le_max_left ..).trans a.peak_error

variable {a}

theorem pulse :
    a.drift ≤ ‖a.slow.delay‖ / rateH a.d ∧
    a.accuracy ≤ ‖a.slow.delay‖ * ‖a.slow.l‖ / rateH a.d := by
  unfold accuracy drift slow tier rateH
  cases a.d.tier <;> constructor <;> tfast

/-! Apply the estimates: peak displacement and green lights. -/

variable {s : AsymptoticVector3 → Seat} {t : 𝓡} {L : AsymptoticVector3 → 𝓡}

/-- Shift of the peak, accounting for both time primitive and lane speed. -/
theorem peak_here (h : a.Here (lot a.d S) s t) (ho : (lot a.d S).OK)
    (hL : Broad S L a.sprint) {p} (hp : a.accuracy ≤ p) :
    Fiducial (lot a.d S) t s L p := by
  have lane := hL.loan ho
  refine ⟨(h.eta.add (lane.mul h.time)).filed, ?_⟩
  intro x v hr
  have c := (LineExtensionBound.const MovingDomain.solo (L x)).mono (lane.bound hr.mem)
  have e := (h.deta _ _ hr).add (((hL.shift ho _ _ hr).mul (h.time.fare hr)).add
    (c.mul (h.dtime _ _ hr)))
  refine (e.mono (a.peak_error.trans hp)).congr fun z _ => ?_
  dsimp only [Seat.peak]
  ring

theorem fast_sale (h : a.Timed) (r : Song AsymptoticVector3)
    (hr : a.Lively r S) (g : a.Hallmark (fastRun a.d S) s)
    {m C} (stamp : ∀ x ∈ S, (r.atLabel x).Stamp a.d.U (s x) m C (rateH a.d)) :
    r.Green (fastRun a.d S) a.d.U s m C (rateH a.d) := by
  have hp : a.accuracy ≤ a.modulation := by
    unfold accuracy modulation rateH tier
    cases a.d.tier <;> tfast
  have sm := a.better.trans hp
  have start : r.a ∈ scan := hr.start ▸ Watch.scan_a
  have begin := g.active.here _ start
  refine {
    run := g.run
    active := h.scan_active.trans h.in_long
    start := start
    last := hr.last ▸ Watch.scan_b
    tall := fun _ _ _ h => h
    scene := fun x hx => (g.measured x hx).good
    shape := stamp
    old := g.active.light _ start
    lapse := fun t ht _ _ e => ((g.active.here t ht).lapse _ _ e).mono hr.length
    post := fun t ht _ _ e => ((g.active.here t ht).post _ _ e).mono sm
    strain := ?_
    speed := hr.melody.loan g.run.land
    beat := fun _ _ e => (hr.melody.shift g.run.land _ _ e).mono hr.modulates
    here := fun i hi => peak_here begin g.run.land (hr.rates i hi) hp }
  intro t ht x v e
  have n := ((g.active.here t ht).deta _ _ e).sub (begin.deta _ _ e)
  refine (n.mono (max_le sm sm)).congr fun _ _ => ?_
  exact sub_sub_sub_comm ..

theorem ordinary (h : a.Timed) (ht : a.tier ≠ .E)
    (g : a.Hallmark (slowRun a.d S) s)
    (rates : ∀ i ∈ a.slow.beats.keys, Broad S (fun _ => a.slow.beats.rate i) a.sprint)
    {m C} (stamp : ∀ x ∈ S, a.slow.Stamp a.d.U (s x) m C) :
    a.slow.Green (slowRun a.d S) a.d.U s m C (rateH a.d) where
  run := g.run
  active := show a.d.days ⊆ a.d.U from days ht ▸ h.in_long
  start := (h.slow ht).start
  tail := (h.slow ht).tail
  scene := fun x hx => (g.measured x hx).good
  shape := stamp
  old := g.active.light _ (h.slow ht).start
  widths := (h.slow ht).widths
  rest := (h.slow ht).rest
  lapse := fun t ht _ _ e => ((g.active.here t ht).lapse _ _ e).mono pulse.1
  here := fun i hi => peak_here (g.active.here _ (h.slow ht).start) g.run.land
    (rates i hi) pulse.2

end Almanac

/-! ## Long and short receipts to Meter input -/

namespace Almanac

theorem angleOK {a : Almanac} {f} (hf : Tilt f a.b a.posted)
    (hb : a.b ^ 3 * a.posted ≤ a.c.tilt) :
    AngleOK a.c f.ky := by
  refine ⟨hf.valid.ky_ne, ?_⟩
  have hx : ‖hor f.x‖ ≤ a.posted :=
    (norm_hor_le _).trans ((norm_fst_le f.1).trans ((norm_fst_le f).trans hf.size))
  have pos : 0 < a.b := by unfold b; cases a.tier <;> exact Real.exp_pos _
  have eq := f.ky_x
  rw [dotProduct_hor, add_eq_zero_iff_neg_eq] at eq
  calc
    _ = a.b ^ 3 * ‖f.ky 2 * f.x 2‖ := by
      rw [norm_mul, hf.x, mul_left_comm, mul_inv_cancel₀ (by positivity), mul_one]
    _ ≤ a.b ^ 3 * (‖hor f.ky‖ * a.posted) := by
      rw [← eq, norm_neg]
      gcongr
      exact (norm_dotProduct_le _ _).trans (by gcongr)
    _ ≤ _ := by rw [mul_comm _ a.posted, ← mul_assoc]; gcongr

/-- Short station asks only for the zero temporal direction. -/
abbrev postcard (a : Almanac) : MovingDomain.Sheet 𝓡 :=
  ⟨a.c.U', fun _ => {0}⟩

section
variable {a : Almanac} {S : Set AsymptoticVector3}

lemma postcard_reach {t w} (hw : w ∈ a.postcard.dir t) {c : ℝ} (hc : 0 < c) :
    ‖w‖ < Ports.reach t / c := by
  rw [show w = 0 from hw, norm_zero]
  exact div_pos (Ports.reach_pos _) hc

/-- Collect a spatial visit, allowing room to reprice. -/
lemma Timed.station (h : a.Timed) {P : AsymptoticVector3 → Path} {y fee contrast c e : ℝ}
    (hy : y ≤ a.h) (pos : 0 < fee) (hc : fee ≤ c) (he : contrast ≤ e)
    (seed : ∀ x ∈ S, Seed a.postcard a.shallow y fee (P x))
    (joint : NearlyInternalOn (fun p => P p.2 p.1) (a.c.U' ×ˢ S))
    (filed : ∀ t ∈ a.c.U', MovingDomain.HasLineExtensionBound (lot a.d S) (fun x => P x t))
    (shift : ∀ x ∈ S, ∀ w ∈ S, w - x ∈ (lot a.d S).dir x → ∀ t ∈ a.c.U',
      Close (a.shallow t) (rise a.h (a.shallow t)) contrast (P x t) (P w t)) :
    Visit a.c.U' (lot a.d S) a.shallow (fun t => rise a.h (a.shallow t)) c e P where
  runs _ hx := (seed _ hx).toRuns
  price _ hx _ ht :=
    ((seed _ hx).point ht (mem_singleton 0)).raise
      (zero_lt_one.trans_le (h.part.range ht).1) pos hc hy
  ni := joint
  filed := filed
  shift _ hx _ hw hstep _ ht := by
    have deep := zero_le_one.trans (h.part.range ht).1
    exact (shift _ hx _ hw hstep _ ht).frame.relax deep he
      (mul_le_mul_of_nonneg_right he ((pow_nonneg deep _).trans (le_max_left ..)))

end

variable (a : Almanac)

structure Box (S : Set AsymptoticVector3) (f : AsymptoticVector3 → GramTriple) : Prop
    extends a.Actors (lot a.d S) a.contrast f where
  plaza : Plaza a.d S

/-- Long receipt through both temporal apertures. -/
def silk : MovingDomain.Sheet 𝓡 :=
  ⟨a.d.U, fun t => {w | w ∈ a.wide t ∨ t ∈ scan ∧ ‖w‖ ≤ a.scanRad}⟩

structure FirstClass (f : GramTriple) (P : Path) : Prop extends a.Initial f P where
  air : ∀ t ∈ a.d.U, ∀ w ∈ a.silk.dir t, Air (LeadingFrame.ray P t w) a.posted

variable {a} {f : GramTriple} {P : Path}

theorem FirstClass.deluxe (h : a.FirstClass f P) : a.Deluxe P :=
  fun t ht w hw => h.air t ht w (.inl hw)

theorem Timed.silk_reach (h : a.Timed) {t w}
    (ht : t ∈ a.d.U) (hw : w ∈ a.silk.dir t) : ‖w‖ ≤ Ports.reach t / a.tag :=
  hw.elim (h.reach _ ht _) fun hs => hs.2.trans (h.for_scan _ hs.1)

theorem Timed.silk_step (h : a.Timed) :
    ∀ t ∈ a.silk.dom, ∀ w ∈ a.silk.dir t, ∀ z ∈ MovingDomain.slit, t + z * w ∈ a.silk.dom := by
  intro t ht w hw z hz
  rcases hw with wide | ⟨active, scanWidth⟩
  · exact (h.day _ ht _ wide _ hz).1
  · have r := h.fast_ok univ (MovingDomain.plate_ok_cap (cap_linear ..) (fun _ _ _ _ => mem_univ _))
    exact h.in_long (h.scan_active (r.time.move active scanWidth z hz).1)

theorem Timed.firstClass (h : a.Timed) (hf : Tilt f a.b a.posted)
    {Y b} (hp : Seed a.silk a.deep Y b P)
    (hy : Y ≤ a.h) (pb : 0 < b) (hb : b ≤ a.posted) :
    a.FirstClass f P where
  tilt := hf
  runs := hp.toRuns
  price _ ht :=
    (hp.point ht (.inl (h.wide_zero ht))).raise
      (zero_lt_one.trans_le (h.span.range ht).1) pb hb hy
  air _ ht _ hw := (hp.day _ ht _ hw).mono hb

/-- Pose and clock agreement at all active times. -/
def Fellow (a : Almanac) (f : GramTriple) (P P' : Path) : Prop :=
  EqOn P P' a.active ∧ EqOn (a.sit f P).time (seat a.c.a' f P').time a.active

theorem Timed.matched (h : a.Timed) {P'} (hp : Runs a.d.U P) (hp' : Runs a.c.U' P')
    {v n} (agreement : Agreement a.c n v (fun t => (P t).1) (fun t => (P' t).1)) :
    EqOn P P' a.active := by
  have e := agreement.eq.mono h.suffix
  intro t ht
  refine Prod.ext (e ht) ?_
  apply (hp.deriv t (h.in_long ht)).unique
  exact (hp'.deriv _ (h.era.sub' (h.suffix ht))).congr_of_eventuallyEq
    (e.eventuallyEq_of_mem (h.opened.mem_nhds ht))

theorem fellow (h : a.Timed) (hb : a.b ^ 3 * a.posted ≤ a.c.tilt)
    {P'} (hp : a.Initial f P) (hp' : Runs a.c.U' P')
    {v n} (agreement : Agreement a.c (n + 1) v
      (fun t => (P t).1) (fun t => (P' t).1))
    (untwisted : f.ky ⬝ᵥ v = 0) :
    a.Fellow f P P' := by
  refine ⟨h.matched hp.runs hp' agreement, ?_⟩
  unfold sit
  rw [h.launch]
  exact (agreement.clock hp.tilt.valid hp.tilt.d (angleOK hp.tilt hb) untwisted).mono h.suffix

variable (a)

/-- Lane/session criterion. Worked out for both run types. -/
structure Duo (S : Set AsymptoticVector3) (g : AsymptoticVector3 → GramTriple)
    (P P' : AsymptoticVector3 → Path) : Prop where
  box : a.Box S g
  long : ∀ x ∈ S, a.FirstClass (g x) (P x)
  short : a.visits (lot a.d S) P'
  fellow : ∀ x ∈ S, a.Fellow (g x) (P x) (P' x)

abbrev sits (g : AsymptoticVector3 → GramTriple)
    (P : AsymptoticVector3 → Path) (x) := a.sit (g x) (P x)

variable {a} {S : Set AsymptoticVector3}
  {g : AsymptoticVector3 → GramTriple} {P₁ P₂ : AsymptoticVector3 → Path}

theorem Duo.sync (h : a.Duo S g P₁ P₂) : a.Sync (lot a.d S) g P₁ P₂ :=
  fun x hx => (h.fellow x hx).2

theorem Session.hall [MeterLaw] {k} (h : a.Session k g P₁ P₂)
    (t : a.Timed) (s : a.Sync k.land g P₁ P₂) :
    a.Hallmark k (a.sits g P₁) where
  run := h.good
  measured _ hx := (MeterLaw.get t).measured (h.initial _ hx)
  active := (MeterLaw.get t).active h s

variable [HarmonicTransfer.FarApart]

theorem Box.fast (h : a.Box S g) (t : a.Timed) : a.Players (fastRun a.d S) g where
  good := t.fast_ok _ (petite_lot h.plaza).ok
  petite := petite_lot h.plaza
  active := t.scan_active
  width _ _ _ hw := le_trans (show _ ≤ a.scanRad from hw)
    (by unfold scanRad rateH loss tier; cases a.d.tier <;> tfast)
  toActors := h.toActors

theorem Box.ordinary (h : a.Box S g) (t : a.Timed) (ht : a.tier ≠ .E) :
    a.Players (slowRun a.d S) g where
  good := (t.slow ht).good _ (petite_lot h.plaza).ok
  petite := petite_lot h.plaza
  active := (days ht).ge
  width _ he _ hw := (t.ink _ he.1 _ (t.has_width he.1 hw)).trans (by
    unfold ink loss; cases a.tier <;> tfast)
  toActors := h.toActors

theorem Duo.fast (h : a.Duo S g P₁ P₂) (t : a.Timed) :
    a.Session (fastRun a.d S) g P₁ P₂ where
  toPlayers := h.box.fast t
  initial _ hx := (h.long _ hx).toInitial
  air _ hx _ he _ hw := (h.long _ hx).air _ (t.in_long (t.scan_active he)) _ (.inr ⟨he, hw⟩)
  short := h.short
  same _ hx := (h.fellow _ hx).1

theorem Duo.ordinary (h : a.Duo S g P₁ P₂) (t : a.Timed) (ht : a.tier ≠ .E) :
    a.Session (slowRun a.d S) g P₁ P₂ where
  toPlayers := h.box.ordinary t ht
  initial _ hx := (h.long _ hx).toInitial
  air _ hx _ he _ hw := (h.long _ hx).deluxe _ he.1 _ (t.has_width he.1 hw)
  short := h.short
  same _ hx := (h.fellow _ hx).1

/-! ### Stamp I at both desks -/

variable [Material.Farm] [Badge] [Lamp] [MeterLaw]

theorem beacon (h : a.Duo landI frameI (line a.d.Y) P₂)
    (t : a.Timed)
    (real : ∀ s, a.Measured s → a.RealI s)
    (sub : landI ⊆ yard 8)
    (cal : ∀ x ∈ landI, Calibrated (seatI a.d x) bulbI)
    (beam : a.Beam (fastRun a.d landI) frameI (line a.d.Y)) :
    StampI a.d := by
  have hall := (h.fast t).hall t h.sync
  have watch := (MeterLaw.get t).watch (h.fast t) beam
  exact {
    runway := t.runway
    plaza := h.box.plaza
    stamp := fast_sale t _ (livelyI sub) hall fun x hx =>
      (real _ (hall.measured x hx)).stamp x (cal x hx)
    reaches := fun x hx => (real _ (hall.measured x hx)).reaches x
    toBeaconWatch := watch
  }

end Almanac

/-!
## In front of first clearance

Common land and personnel facts for O clearance and sales.
-/

open BufferedCylinder (Appointment Signal)
open Geo.Ghost (path)

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]
  [Material.Farm] [BufferedCylinder.Appointment] [BufferedCylinder.Signal]
variable [LaunchLabels.Address] [Playbill.GhostID]
open Playbill.GhostID

abbrev registerP :=
  bookP (cargoP (g.y 0 nodeStar))

variable [RP.Calendar]

abbrev foyer := slowRun RP.desk landO

abbrev lotO := lot RP.desk landO

/-- Through the short itinerary: Ghost charged jointly on its card
(pure spatial rays). -/
structure Early (S : MovingDomain.Sheet AsymptoticVector3) : Prop where
  seed : ∀ x ∈ S.dom, Receipt .ghost registerP.postcard (d₁ shortP) (path shortP 0 x)
  filed : MovingDomain.HasLineExtensionBound
    (Run.sheet ⟨registerP.postcard, S⟩) (fun p => path shortP 0 p.2 p.1)
  shift : ∀ x ∈ S.dom, ∀ y ∈ S.dom, y - x ∈ S.dir x →
    ∀ t ∈ pairP.comparison.U',
      Close (d₁ shortP t) (rise ((price 360) ^ 2) (d₁ shortP t))
        Source.ghost.contrast (path shortP 0 x t) (path shortP 0 y t)

class Foyer : Prop where
  timed : registerP.Timed
  desk : RP.desk = registerP.d
  line : LeadingFrame.line RP.desk.Y = path nodeStar 0
  land : landO ⊆ yard 8
  plaza : Plaza RP.desk landO
  players (i) : registerP.Players foyer (frameO i)
  early : Early lotO

/-! ## Through clearance -/

variable [Badge] [RP.Harp]

/-- Sessions on a common short trajectory, after both clearances,
at the setting of `clearPath`. Exact agreement of poses and clocks on
active times, with spatial caps on short. And clearance transmission. -/
class Guests : Prop where
  short : ∃ P, ∀ i, registerP.Session foyer (frameO i) clearPath P ∧
    registerP.Sync lotO (frameO i) clearPath P
  first : pierO.first.Light foyer pierO.scroll.a RP.desk.U (rateH RP.desk)
  next : pierO.next.Light foyer pierO.scroll.a RP.desk.U (rateH RP.desk)

end Stamp

/-!
## Long station receipts

The A19 leading motion of EP, for prelude and P clock stamping.
-/

namespace Noon

open Set HarmonicTransfer
open Cadence Stamp PortEnvironment ApertureScript NonlinearStack MovingDomain ReferenceMotion
open scoped FastCol Matrix Matrix.Norms.Elementwise

wvariable Plate BufferedCylinder.Day BufferedCylinder.Hall Material.Farm

abbrev roll (i) (x) := line (Plate.y i) x

wvariable Plate.Turns

theorem plate {i} (hi : i ≤ t1.m) {t}
    (ht : t ∈ (LaunchDepth.Track.screen t1) i) {x} (hx : x ∈ yard 8) :
    roll i x t = Plate.pose i (t, x) := by
  refine Prod.ext rfl (MovingDomain.dot_frame ?_).symm
  exact (Plate.Turns.screen hi).move.regAt ⟨ht, yard_band (by norm_num) hx⟩

wvariable Plate.Receipt

theorem plate_spin {i} (hi : i ≤ t1.m) {x} (hx : x ∈ yard 8) :
    Static (LaunchDepth.Track.screen t1 i) (roll i x) (Plate.spin x) := by
  intro t ht
  rw [plate hi ht hx]
  exact Plate.Receipt.static hi x hx t ht

wvariable FarApart GridOK TimeStamps

/-- A19 through the entire long screen. -/
theorem pre_E (c : Cargo) {x} (hx : x ∈ yard 8) :
    Receipt .base (bookE c).silk (d₁ nodeN) (roll nodeN x) := by
  have t := TimeStamps.e (c := c)
  refine Seed.congr (Plate.Receipt.receipt GridOK.n.lt.le x hx _ Subset.rfl ?_) t.span.op
    t.silk_step (fun _ ht => plate GridOK.n.lt.le ht hx)
  intro u hu w hw
  exact (t.silk_reach hu hw).trans
    (div_le_div_of_nonneg_left (Ports.reach_pos _).le (by tfast)
      (show Plate.tag ≤ price 306.6 from by tfast))

end Noon
end PressureFeedback.LeadingFrame

end

end OAI.MathematicalPhysics.NavierStokes
