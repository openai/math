module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.AxisKit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits

/-!
# Transition oscillator: calibration interface

See Kit. Here:

* The main calibration law `Issued` (also includes compatibility
  with retaining TT channels);
* A clearance criterion for ordinary waves;
* Admissibility transfer from a short plan to a widened one.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra DSL D.Geo DSL.Geo Head Axis
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] {m : Menu}

namespace Kit

variable (k : Kit m K) (r : Head.Score m K) (η : K) (a : Coord K)

def flat : K := SW.sq (SW.Rosen.metric 1) (k.b.model r 1)

/-- Absence of clipping and perturbative denominator. -/
structure Free (g : ℝ) : Prop where
  size : clipInv k.tiny (k.size r) = (k.size r)⁻¹
  base : clipInv k.tiny (k.b.base r) = (k.b.base r)⁻¹
  longitude : r.exc = false → clipInv k.tiny (k.p r a 0) = (k.p r a 0)⁻¹
  square : clipInv k.tiny (k.q r a) = (k.q r a)⁻¹
  perturbed : r.sec = false →
    k.flat r ≠ 0 ∧ Price g (k.q r a / k.flat r - 1)
  det : let J := k.jacobian r (k.b.jac r.anchor a)
        J.det ≠ 0 ∧ clipInv k.tiny J.det = J.det⁻¹ ∧ clipMat k.tiny J = J⁻¹
  lower : k.lower r a = (k.upper r a)⁻¹
  quarter : clipInv k.tiny (k.quarter r a) = (k.quarter r a)⁻¹
  vol : let v := k.vol r a (k.b.jac r.anchor a)
        clipInv k.tiny v = v⁻¹
  socket : r.sec → pure r η = false → clipInv k.tiny (k.drive r η a) = (k.drive r η a)⁻¹

end Kit

namespace Skin

variable (s : Skin m) [E.Size]

/-- Per-mode calibration facts. -/
structure Responsive (i : Mode m K) : Prop where
  soft {y} : s.breadth (score i) (whistle i) y → (s.window i).Soft y
  bounds : (s.window i).Bounds s.cost
  wide {U} : s.Open U →
    (s.window i).Wide ((s.window i).S ∩ (s.window i).chart ⁻¹' U)
  closed {U} : s.Holds U →
    (s.window i).Closed ((s.window i).S ∩ (s.window i).chart ⁻¹' U)
  tracks {y : MF} {U p} : s.Wide U → s.Holds U → Lifts y →
    (∀ a b, s.breadth (score i) (whistle i) (fun x => y x a b)) →
    (s.window i).Weight ((s.window i).S ∩ (s.window i).chart ⁻¹' U) p y →
    (s.window i).Tracks ((s.window i).S ∩ (s.window i).chart ⁻¹' U) p y

  face {x} : x ∈ s.plan.face i → disc (s.width (score i) (whistle i)) x ⊆ s.plan.face i
  pixel (z) : z ∈ (s.window i).S → s.cell (score i) z = (s.window i).pixel z
  boost : Function.Bijective (s.boost (score i))
  -- Pulse/carrier identity in the case with ruling propagation.
  phase : Kit.pure (score i) (whistle i) → ∀ z ∈ (s.window i).S,
    let r := score i
    (s.window i).e z = s.b.sing r true r.anchor (s.boost r z)
  -- Exact response formula on the face. No support condition.
  response :
    let r := score i
    let η := whistle i
    ∀ a ∈ s.patches r η,
      let x := (s.b.chart r.anchor).pos a
      ∀ {y}, Lifts y → ∀ o,
      s.kit.op r η o y x = (s.kit.cut x : KC) • (s.kit.segment r η a.1).eval o y a.2
  free (a) : a ∈ s.patches (score i) (whistle i) → s.kit.Free (score i) (whistle i) a s.fee
  regular : (score i).sec → (score i).exc = false
  -- Projection for retaining TT data.
  tap :
    Kit.pure (score i) (whistle i) →
      ∀ a ∈ s.patches (score i) (whistle i),
        let x := (s.b.chart (score i).anchor).pos a
        let p := s.kit.cell (score i) a
        ∀ y, s.kit.buzz i y x = p.emit (p.label (y x))
  channel :
    Kit.pure (score i) (whistle i) →
      ∀ a ∈ s.patches (score i) (whistle i),
        let w := s.kit.wing (score i)
        w.Channel a.1 ∧
        ∀ t, w.Pass a.1 a.2 t → (a.1, t) ∈ s.patches (score i) (whistle i)

/-- Calibration law. The weight bound on the frequency range
is a global synthesis cost; one could use smaller pointwise bounds. -/
structure Issued : Prop where
  calibrated : s.plan.Calibrated s.kit.harp
  C : s.kit.harp.C.Good
  T : s.kit.harp.T.Good
  buzz : s.kit.buzz.Good
  entropy : Clock.Weight s.plan.range s.cost
  cost : 0 ≤ s.cost
  fee : 0 < s.fee
  width (r η) : s.width r η ≤ s.baseWidth
  responds : ∀ i, s.plan.Has i → s.Responsive i
  zero : ∀ x, s.xi 0 x = 1

/-- A pure TT seed as a germ along a ruling. -/
def Sings (r : Head.Score m K) (y : MF) (a : Coord K) : Prop :=
  ∃ t : SW.Lane KC, NearZ a.2
    {u | y ((s.b.chart r.anchor).pos (a.1, u)) =
      s.b.sing r true r.anchor (a.1, u) • (s.kit.cell r (a.1, u)).emit t}

/-- Singular-mode clearance condition at a point:
full shutter in a neighborhood; and if pure,
a germ as directed by a pure TT seed. Otherwise the seed is zero here.
(Check at every attached chart preimage.) -/
structure Idle (i : Mode m K) (y : MF) (x : K4) : Prop where
  full : NearZ x {p | s.kit.cut p = 1}
  root : Kit.pure (score i) (whistle i) = false → y x = 0
  lane : Kit.pure (score i) (whistle i) →
    ∀ a, Attached (s.kit.wing (score i)) a →
      (s.b.chart (score i).anchor).pos a = x → s.Sings (score i) y a

/-! ## Contraction -/

namespace Issued

variable {s : Skin m}

theorem entropy_here (hs : s.Issued) (x) : Clock.Weight (s.plan.here x) s.cost :=
  hs.entropy.of_subset (fun _ h => h.1.mem)

variable [Axis.Theory] [ClockTheory]

/-- The driver check for a whole field follows from its per-mode hypotheses. -/
theorem driver (hs : s.Issued) {U} (hw : s.Wide U) (hc : s.Holds U) :
    s.plan.Driver U := by
  intro y hy _ i hi w hwin p hp
  change w = _ at hwin
  subst w
  refine (hs.responds _ hi).tracks hw hc (ClockTheory.lifts_mode hy.fineM_basic.lifts i) ?_ hp
  intro a b
  simp only [Clock.mode_entry]
  exact (hy a b).extra i hi.int hi.mem

theorem stable_above (hs : s.Issued) {U} (hw : s.Wide U) (hc : s.Holds U) :
    s.plan.Stable U (s.plan.above U) s.cost s.fee := by
  refine hs.calibrated.stable_above hs.cost hs.fee (fun _ _ => hs.entropy_here _) ?_
    (hs.driver hw hc)
  intro i hi w hw'
  change w = _ at hw'
  subst w
  have z := hs.responds _ hi
  exact ⟨z.bounds, le_rfl, z.wide hw.1, z.closed hc⟩

theorem stable (hs : s.Issued) :
    s.plan.Stable Set.univ s.plan.all s.cost s.fee := by
  rw [← Plan.above_univ]
  exact hs.stable_above ⟨fun _ _ => Set.subset_univ _, fun _ _ _ => Set.subset_univ _⟩
    (fun _ _ _ _ _ _ _ _ => Set.mem_univ _)

end Issued

/-! ## Transfer -/

/-- Criterion for extending vacuous extra clocks to full usage.
The phase roll and the global scales are held fixed; the shutter can
grow and its smooth cut has to agree on the region of comparison. -/
structure Upgrade (u s : Skin m) (U : Set K4) : Prop where
  short : s.wide = false
  roll : u.kit.b = s.kit.b
  unit : u.kit.unit = s.kit.unit
  tiny : u.kit.tiny = s.kit.tiny
  freq : u.f = s.f
  shutter : s.shutter ⊆ u.shutter
  cut : Set.EqOn u.kit.cut s.kit.cut U

namespace Upgrade

variable {u s : Skin m} {U : Set K4}

theorem silent (h : Upgrade u s U) {i} (hi : s.plan.Has i) :
    whistle i = 0 := by
  by_contra e
  have := (show s.Legal i from hi.mem).band.2 e
  rw [h.short] at this
  contradiction

theorem range (h : Upgrade u s U) : s.plan.range ⊆ u.plan.range := by
  intro i hi
  change s.Legal i at hi
  refine ⟨?_, hi.play, ?_, ?_, hi.other⟩
  · unfold Skin.b
    rw [h.roll, h.freq]
    exact hi.range
  · intro j hj
    rcases hi.enjoys j hj with w|w
    · rw [h.short] at w
      contradiction
    · right; exact w
  · refine ⟨by rw [h.freq]; exact hi.band.1, fun e => ?_⟩
    have := hi.band.2 e
    rw [h.short] at this
    contradiction

theorem face (h : Upgrade u s U) {i} (hi : s.plan.Has i) :
    s.plan.face i ⊆ u.plan.face i := by
  intro x hx
  refine ⟨h.shutter hx.1, fun ne => (ne (h.silent hi)).elim, fun j hj => ?_⟩
  unfold footprint Skin.b
  rw [h.roll]
  exact hx.2.2 j hj

theorem saneF (h : Upgrade u s U) {y} (hy : s.plan.Basic y) : u.plan.Basic y where
  toBand := ⟨hy.lifts, hy.periodic,
    fun i hi he => hy.spectrum i hi (fun hi' => he (h.range hi'))⟩
  face i hi := by
    by_cases hj : i ∈ s.plan.range
    · have hj' : s.plan.Has i := ⟨hi.int, hj⟩
      exact fun x hx => hy.face i hj' x (fun hx' => hx (h.face hj' hx'))
    · rw [hy.spectrum i hi.int hj]
      exact Plan.OnFace.zero

private theorem breadth (h : Upgrade u s U) (hs : s.Issued) (hu : u.Issued)
    {y} (hy : s.plan.Fine y) {i} (hi : u.plan.Has i) :
    u.breadth (score i) (whistle i) (Clock.mode y i) := by
  intro x _
  by_cases hj : i ∈ s.plan.range
  · have hi' : s.plan.Has i := ⟨hi.int, hj⟩
    have we : u.width (score i) (whistle i) = s.width (score i) (whistle i) := by
      unfold Skin.width baseWidth
      rw [h.freq]
    rw [we]
    by_cases hx : x ∈ s.plan.face i
    · refine (hy.extra i hi.int hj _ hx).congr ?_
      intro z _
      unfold strip Skin.b
      rw [h.roll, h.silent hi', hs.zero, hu.zero]
    · refine (Hol.const 0).congr ?_
      intro z hz
      have hn : z ∉ s.plan.face i := fun hz' =>
        hx ((hs.responds i hi').face hz' (mem_disc.mpr
          (by simpa using (mem_disc.mp hz).neg)))
      rw [strip, (hy.face i hi').eq_zero hn, mul_zero]
  · rw [hy.band.spectrum i hi.int hj]
    exact (Hol.const 0).congr (fun _ _ => (mul_zero _).symm)

theorem fine (h : Upgrade u s U) (hs : s.Issued) (hu : u.Issued)
    {y} (hy : s.plan.Fine y) : u.plan.Fine y where
  band := ⟨hy.band.lifts, hy.band.periodic,
    fun i hi he => hy.band.spectrum i hi (fun hi' => he (h.range hi'))⟩
  face i hi := by
    by_cases hj : i ∈ s.plan.range
    · have hj' : s.plan.Has i := ⟨hi.int, hj⟩
      exact fun x hx => hy.face i hj' x (fun hx' => hx (h.face hj' hx'))
    · rw [hy.band.spectrum i hi.int hj]
      exact Plan.OnFace.zero
  regular := hy.regular
  extra _ hi hj := h.breadth hs hu hy ⟨hi, hj⟩
  soft i hi w hw := by
    change w = _ at hw
    subst w
    exact (hu.responds i hi).soft (h.breadth hs hu hy hi)

private theorem slice (h : Upgrade u s U) (i) (z) (y : MF) (hz : z ∈ (u.window i).S)
    (hx : (u.window i).chart z ∈ s.plan.face i) :
    z ∈ (s.window i).S ∧ (u.window i).v z = (s.window i).v z ∧
    (u.window i).Y y z = (s.window i).Y y z := by
  obtain ⟨⟨_, _, _, _, _⟩, _⟩ := s
  obtain ⟨⟨_, _, _, _, _⟩, _⟩ := u
  have h1 := h.roll
  have h2 := h.unit
  have h3 := h.tiny
  dsimp at h1 h2 h3
  cases h1; cases h2; cases h3
  exact ⟨⟨hz.1, hx⟩, rfl, rfl⟩

theorem sliced (h : Upgrade u s U) {y} (hy : s.plan.Basic y)
    (hc : s.plan.Sliced y) : u.plan.Sliced y := by
  intro i hi w hw
  by_cases hj : i ∈ s.plan.range
  · intro z hz
    have hi' : s.plan.Has i := ⟨hi.int, hj⟩
    by_cases hx : w.chart z ∈ s.plan.face i
    · change w = u.window i at hw
      subst w
      obtain ⟨hz', he, hy'⟩ := h.slice i z (Clock.mode y i) hz hx
      rw [he, hy']
      exact hc i hi' _ rfl _ hz'
    · simp only [Window.Y, Window.metric, (hy.face i hi').eq_zero hx,
        mul_zero, zero_mul, smul_zero]
      exact SW.slice_zero _
  · rw [hy.spectrum i hi.int hj]
    exact Window.Sliced.zero

theorem saneY [Axis.Theory] (h : Upgrade u s U) (hs : s.Issued) (hu : u.Issued)
    {y} (hy : s.plan.zone.saneY y) : u.plan.zone.saneY y :=
  ⟨fun _ _ => h.fine hs hu (hy.1 ..), h.sliced (s.plan.basic_of_sane hy) hy.2⟩

section
omit [E.Size]

private theorem op_silent_core (b : Roll m K) (c c') (t t') (n d) (r) (o) (y x)
    (e : c x = c' x) :
    let k : Kit m K := ⟨b, c, t, n, d⟩
    let k' : Kit m K := ⟨b, c', t', n, d⟩
    k.op r 0 o y x = k'.op r 0 o y x := by
  intro k k'
  have ep : k.pulse r 0 = k'.pulse r 0 := by
    funext a
    simp only [Kit.pulse, Kit.neutral, Kit.socket, Kit.drive, zero_mul]
    rfl
  unfold Kit.op Kit.segment
  rw [show k.cut x = k'.cut x from e, ep]
  rfl

theorem op_zero (h : Upgrade u s U) (r o y) {x} (hx : x ∈ U) :
    u.kit.op r 0 o y x = s.kit.op r 0 o y x := by
  change (Kit.mk u.kit.b _ _ u.kit.unit u.kit.tiny).op r 0 o y x = _
  rw [h.roll, h.unit, h.tiny]
  exact op_silent_core _ _ _ _ _ _ _ _ _ _ _ (h.cut hx)

end

private theorem ops (h : Upgrade u s U) {y} (hy : s.plan.Basic y) {x} (hx : x ∈ U)
    {i} (hi : CartInt i) (o) :
    u.kit.op (score i) (whistle i) o (Clock.mode y i) x =
    s.kit.op (score i) (whistle i) o (Clock.mode y i) x := by
  by_cases hj : i ∈ s.plan.range
  · rw [h.silent ⟨hi, hj⟩, h.op_zero _ _ _ hx]
  · rw [hy.spectrum i hi hj, (u.kit.linear_op ..).map_zero, (s.kit.linear_op ..).map_zero]

theorem C (h : Upgrade u s U) {y} (hy : s.plan.Basic y) {z} (hz : z.2 ∈ U) :
    u.kit.harp.ops.C y z = s.kit.harp.ops.C y z := by
  apply congrFun (synthZ_congr _) z.1
  exact fun i hi => h.ops hy hz hi .C

theorem T (h : Upgrade u s U) {y} (hy : s.plan.Basic y) {z} (hz : z.2 ∈ U) :
    u.kit.harp.ops.T y z = s.kit.harp.ops.T y z := by
  apply congrFun (synthZ_congr _) z.1
  exact fun i hi => h.ops hy hz hi .T

end Upgrade

end Skin

/-! ## Points of pure datum -/

section

variable {w : Window} {z : K4} {y : MF}

omit [Request] [Design] [Forecast]

theorem forward_back (g : w.Good) (hz : z ∈ w.S) (A : KM) :
    (w.pixel z).Y ((w.pixel z).back A) = A := by
  have inv := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (g.jac_good _ hz))
  simp only [Pixel.Y, Pixel.back, Window.pixel, mul_smul_comm, smul_mul_assoc,
    smul_inv_smul₀ g.scale, ← mul_assoc, ← Matrix.transpose_mul, inv,
    Matrix.transpose_one, one_mul]
  rw [mul_assoc, inv, mul_one]

theorem datum (g : w.Good) (hz : z ∈ w.S) (hs : w.secular) {t}
    (h : y (w.chart z) = w.e z • (w.pixel z).emit t) :
    w.Y y z = w.render z t ∧ w.label y z = t ∧ w.rest y z = 0 := by
  have f : w.Y y z = w.render z t := by
    change _ • (w.pixel z).Y (y (w.chart z)) = _
    rw [h, (Pixel.linear_Y _).map_smul, inv_smul_smul₀ (g.e _ hz),
      Pixel.emit, forward_back g hz]
    rfl
  have d : w.label y z = t := by
    rw [Window.label, f, Window.render, (SW.lin_readTT _ _).map_smul,
      inv_smul_smul₀ (g.amp_ne hs _ hz)]
    exact (g.frame hs _ hz).read_write t
  exact ⟨f, d, by rw [Window.rest, ite_eq_left hs, d, f, sub_self]⟩

end

namespace Skin

theorem boost_slide (s : Skin m) (r : Head.Score m K) (z : K4) (u) :
    s.boost r (Function.update z 3 u) = ((s.boost r z).1, u) := by
  simp only [boost]
  rw [Function.update_self]
  congr 1
  funext i
  rw [Function.update_of_ne (show i.castSucc ≠ 3 from (Fin.castSucc_lt_last i).ne)]

theorem pure_sec {r : Head.Score m K} {η} (h : Kit.pure r η) : r.sec := by
  simp only [Kit.pure, Bool.and_eq_true] at h
  exact h.1.1

variable {s : Skin m} [E.Size] {i : Mode m K}

namespace Issued

theorem good (hs : s.Issued) (hi : s.plan.Has i) : (s.window i).Good :=
  hs.calibrated.good i hi _ rfl

/-- Pure TT entry from a singing datum on this chart. -/
theorem of_sings (hs : s.Issued) (hi : s.plan.Has i) (hp : Kit.pure (score i) (whistle i))
    {z} (hz : z ∈ (s.window i).S) {y}
    (hy : s.Sings (score i) y (s.boost (score i) z)) :
    (s.window i).rest y z = 0 ∧
      HasDifZ (fun t => (s.window i).label y (Function.update z 3 t)) (z 3) 1 0 := by
  let R := s.rail (score i) (whistle i) z
  have hr : R.Good _ _ _ :=
    (hs.good hi).rail (pure_sec hp) z hz R (ite_eq_left hp)
  obtain ⟨t, ht⟩ := hy
  have he : NearZ (z 3) {u | (s.window i).label y (R.curve u) = t ∧
      (s.window i).rest y (R.curve u) = 0} := by
    refine (hr.near.inter ht).mono ?_
    rintro u ⟨hu, h⟩
    have H := hr.maps hu
    refine (datum (hs.good hi) H (pure_sec hp) (t := t) ?_).2
    rw [← (hs.responds i hi).pixel _ H, (hs.responds i hi).phase hp _ H]
    rw [Set.mem_ofPred, ← boost_slide] at h
    exact h
  refine ⟨hr.here ▸ he.mem.2, (HasDifZ.const t).congr ?_⟩
  exact mem_nhdsZ.mpr (he.mono (fun _ h => h.1.symm))

variable [ArcTheory]

theorem clear_here (hs : s.Issued) (hi : s.plan.Has i)
    {z} (hz : z ∈ (s.window i).S) {y} (h : s.Idle i y ((s.window i).chart z)) :
    (s.window i).Clear z y := by
  have lift : ∀ a, s.kit.cut ((s.window i).chart a) = 1 → (s.window i).taper a = 1 := by
    intro a ha
    change (↑(s.kit.cut ((s.window i).chart a)) : KC) = _
    rw [ha, KC.ofK_one]
  have full := lift z h.full.mem
  cases hp : Kit.pure (score i) (whistle i)
  · have hr : (s.window i).rail z = none := ite_eq_right (by simpa using hp)
    have hy : (s.window i).Y y z = 0 := by
      simp only [Window.Y, Window.metric, h.root hp, mul_zero, zero_mul, smul_zero]
    have hl : (s.window i).label y z = 0 := by
      rw [Window.label, hy, (SW.lin_readTT ..).map_zero, smul_zero]
    refine ⟨full, ?_, fun _ _ => hl, fun _ _ h' => by rw [hr] at h'; contradiction⟩
    simp [Window.rest, hy, hl, ((s.window i).lin_render _).map_zero]
  · have hr : (s.window i).rail z = some _ := ite_eq_left hp
    have hy := hs.of_sings hi hp hz (h.lane hp _ hz.1 rfl)
    refine ⟨full, hy.1, fun _ hn => by rw [hr] at hn; contradiction, ?_⟩
    intro _ R hR
    rw [hr] at hR
    cases hR
    refine ⟨?_, hy.2⟩
    have ct : HolAt (fun t => Function.update z 3 t) (z 3) := by
      apply holAt_pi_iff.mpr
      intro j
      by_cases hj : j = 3
      · simp only [hj, Function.update_self]; exact HolAt.id
      · simp only [Function.update_of_ne hj]; exact .const _
    have cc : HolAt (s.window i).chart z := ⟨_, (hs.good hi).chart.thick _ hz⟩
    have t := ct.contAtZ.tendsto
    rw [Function.update_eq_self] at t
    have near := Filter.mem_map.mp (cc.contAtZ.tendsto.comp t (mem_nhdsZ.mpr h.full))
    exact (mem_nhdsZ.mp near).mono (fun _ hu => lift _ hu)

theorem clear (hs : s.Issued) {U seed f} (hU : s.Open U)
    (hy : ∀ x ∈ U, ∀ j ∈ s.plan.here x, Clock.mode f j x ≠ 0 → s.Idle j (Clock.mode seed j) x) :
    s.plan.Clear U s.cost seed f := by
  refine ⟨hs.cost, fun _ _ => hs.entropy_here _, fun x hx j hj _ => ?_⟩
  obtain ⟨w, hw, z, hz, rfl⟩ := hs.calibrated.cover j hj.1 _ hj.2
  change w = _ at hw
  subst w
  refine ⟨_, rfl, (hs.responds _ hj.1).bounds, _, Set.inter_subset_left,
    (fun _ h => h.2), (hs.responds _ hj.1).wide hU, ⟨z, ⟨hz, hx⟩, rfl⟩, ?_⟩
  exact fun t ht ne => hs.clear_here hj.1 ht.1 (hy _ ht.2 j ⟨hj.1, ht.1.2⟩ ne)

end Issued
end Skin

/-! ## Trimmed responses

Remove the pure TT output, retaining instead the projection complementary
to it. This erases any non-locality in the response formula.
-/

namespace Kit

/-- Move of a scalar input, pre-tapered on output. -/
def carry (k : Kit m K) (r : Head.Score m K) (o : Use) (f : Coord K → KC)
    (a : Coord K) : KC :=
  let e := k.b.sing r true r.anchor
  (k.cut ((k.wing r).chart.pos a) : KC) * (e a *
    (k.wing r).ring a.1 o (fun t => star (e (a.1, t)) * f (a.1, t)) a.2)

variable [E.Size] (k : Kit m K) (i : Mode m K) (o : Use) (y : MF)

abbrev atCoord (a : Coord K) : K4 := (k.wing (score i)).chart.pos a

abbrev unitCut (a : Coord K) : KC := k.cut (k.atCoord i a)

abbrev run : MF := k.op (score i) (whistle i) o y

/-- Pure channel input. -/
def sent (a : Coord K) : SW.Lane KC :=
  (k.cell (score i) a).along.send o (y (k.atCoord i a))

/-- Carried payload with taper. The difference on C and sum on T will
give the right signs on taking a C-minus-T combination. -/
def trip (a : Coord K) : SW.Lane KC :=
  let f := fun j => k.carry (score i) o (fun b => k.sent i o y b j) a
  match o with
  | .C => -f
  | .T => f

/-- Pointwise part with taper. -/
def spot (a : Coord K) : KM :=
  k.unitCut i a • (k.pulse (score i) (whistle i) a).point o (y (k.atCoord i a))

end Kit

namespace Skin.Issued

variable [E.Size] {s : Skin m} {i : Mode m K} {a : Coord K} {y : MF}

theorem run_local (hs : s.Issued) (hi : s.plan.Has i)
    (hp : Kit.pure (score i) (whistle i) = false) (ha : a ∈ s.patches (score i) (whistle i))
    (o) (hy : Lifts y) :
    s.kit.run i o y (s.kit.atCoord i a) = s.kit.spot i o y a := by
  exact ((hs.responds _ hi).response a ha hy o).trans
    (congrArg (_ • ·) (Kit.segment_local _ _ _ _ hp o y))

theorem run_pure (hs : s.Issued) (hi : s.plan.Has i)
    (hp : Kit.pure (score i) (whistle i)) (ha : a ∈ s.patches (score i) (whistle i))
    (o) (hy : Lifts y) :
    s.kit.run i o y (s.kit.atCoord i a) =
      s.kit.spot i o y a + (s.kit.cell (score i) a).emit (s.kit.trip i o y a) := by
  let c := s.kit.unitCut i a
  let p := s.kit.cell (score i) a
  let e := s.b.sing (score i) true (score i).anchor a
  let g := s.kit.segment (score i) (whistle i) a.1
  let b := g.wing.carry a.1 o (fun t => (g.pulse t).send o (y (g.pos t))) a.2
  have H : s.kit.trip i o y a =
      match o with
      | .C => -(c • e • b)
      | .T => c • e • b := by
    unfold b g Kit.segment
    simp only [Kit.pulse_along _ _ _ _ hp]
    cases o <;> rfl
  have E : c • (g.pulse a.2).emit b = p.emit (c • e • b) := by
    rw [p.linear_emit.map_smul, p.linear_emit.map_smul]
    dsimp only [g, Kit.segment]
    rw [Kit.pulse_along _ _ _ _ hp]
    rfl
  refine ((hs.responds _ hi).response a ha hy o).trans ?_
  rw [H]
  cases o
  · change c • (_ - (g.pulse a.2).emit b) = _ + p.emit (-_)
    rw [smul_sub, E, p.linear_emit.map_neg, sub_eq_add_neg]
    rfl
  · change c • (_ + (g.pulse a.2).emit b) = _
    rw [smul_add, E]
    rfl

theorem label_emit (hs : s.Issued) (hi : s.plan.Has i) (h : (score i).sec)
    (ha : a ∈ s.patches (score i) (whistle i)) (t) :
    let p := s.kit.cell (score i) a
    p.label (p.emit t) = t := by
  obtain ⟨z, rfl⟩ := (hs.responds _ hi).boost.2 a
  let w := s.window i
  have hz : z ∈ w.S := ha
  have hw := hs.good hi
  change (s.cell (score i) z).label ((s.cell (score i) z).emit t) = _
  rw [(hs.responds _ hi).pixel _ hz, Pixel.label, Pixel.emit, forward_back hw hz]
  change (w.amp z)⁻¹ • SW.readTT (w.u z) (w.h z) (w.amp z • SW.writeTT (w.h z) t) = _
  rw [(SW.lin_readTT _ _).map_smul, inv_smul_smul₀ (hw.amp_ne h _ hz)]
  exact (hw.frame h _ hz).read_write t

theorem pure_trim (hs : s.Issued) (hi : s.plan.Has i)
    (hp : Kit.pure (score i) (whistle i)) (ha : a ∈ s.patches (score i) (whistle i))
    (o) (hy : Lifts y) :
    let r := s.kit.run i o y
    let p := s.kit.cell (score i) a
    let u := s.kit.spot i o y a
    (r - s.kit.buzz i r) (s.kit.atCoord i a) = u - p.emit (p.label u) := by
  intro r p u
  let x := s.kit.atCoord i a
  have ht : s.kit.buzz i r x = p.emit (p.label (r x)) := (hs.responds _ hi).tap hp _ ha _
  have hr : r x = u + p.emit _ := hs.run_pure hi hp ha o hy
  have hl : ∀ t, p.label (p.emit t) = t := hs.label_emit hi (pure_sec hp) ha
  change r x - s.kit.buzz i r x = _
  rw [ht, hr, p.linear_label.map_add, hl, p.linear_emit.map_add, add_sub_add_right_eq_sub]

theorem rest_buzz (hs : s.Issued) (hi : s.plan.Has i)
    (hp : Kit.pure (score i) (whistle i)) (y z) (hz : z ∈ (s.window i).S) :
    (s.window i).Y (y - s.kit.buzz i y) z = (s.window i).rest y z := by
  let w := s.window i
  let p := w.pixel z
  have sec : w.secular := pure_sec hp
  have label : w.label y z = (w.e z)⁻¹ • p.label (y (w.chart z)) := by
    rw [Window.label, Window.Y, (SW.lin_readTT _ _).map_smul, smul_comm]
    rfl
  have tap : s.kit.buzz i y (w.chart z) = p.emit (p.label (y (w.chart z))) := by
    have pe : p = s.cell (score i) z := ((hs.responds _ hi).pixel _ hz).symm
    rw [pe]
    exact (hs.responds _ hi).tap hp _ hz _
  change w.Y _ z = w.rest y z
  rw [w.lin_Y.map_sub, Pi.sub_apply, Window.rest, ite_eq_left sec, label,
    (w.lin_render z).map_smul]
  change _ - _ • p.Y (s.kit.buzz i y (w.chart z)) = _
  rw [tap, Pixel.emit, forward_back (hs.good hi) hz]
  rfl

end Skin.Issued

theorem Kit.buzz_zero [E.Size] (k : Kit m K) (i : Mode m K)
    (h : pure (score i) (whistle i) = false) (y) : k.buzz i y = 0 := by
  funext x
  simp only [buzz, Kernel.localOp, h]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre
