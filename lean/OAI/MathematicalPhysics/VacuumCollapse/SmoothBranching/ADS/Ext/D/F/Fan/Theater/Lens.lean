module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Theater.Dawn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.TallMeter
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Jac
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Penrose chart estimates at final splitting (ADS demit)

Movement, clock slip, and converting the carrier energies through
the patch. In particular we relate them to the axial index, exactly,
and extract a two-scale angular estimate for the active phase
in pocket coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Theater

set_option autoImplicit false

noncomputable section

open ZoomCalc E.Place T.Glide
open scoped Matrix

variable [Zoom] [Request] [Design] [Forecast]

public section
open scoped ZoomCalc.KGrow ZoomCalc.ZMove

/-- Context for the calculations. -/
structure Session (t : Theater) : Prop where
  valid : t.chance.Valid
  lamp : t.l.Clear t.b t.w t.db
  clock : t.S.Clock t.y t.b

/-- One chart. -/
structure Lens (t : Theater) (g : Glass) : Prop extends
    t.Session, g.Lit t.b t.w t.db t.l

variable {t : Theater} {u : Gear} {g : Glass} {p : ℝ} {q q' z z' : K4}

theorem Dawn.session (h : t.Dawn u) : t.Session := ⟨h.valid, h.cast.lamp, h.clock⟩

theorem Dawn.all (h : t.Dawn u) {y} (hy : y ∈ Glass.eyes t.b) :
    t.Lens (t.C.glass y) :=
  ⟨h.session, by obtain ⟨_, _, _, _, _, a⟩ := h.cast.array; exact a.lit y hy⟩

theorem Dawn.ray (h : t.Dawn u) (r) : t.Lens (t.pane r) := h.all (h.cast.eye r)

namespace Session
variable (h : t.Session)
include h

theorem τ : ExactPrice (t.db/5) t.l.τ := h.lamp.price

theorem dilation : ExactPrice t.db t.unit := lamp_unit h.lamp

theorem Dpos : 0 < t.unit := pow_pos h.lamp.pos _

theorem pitch : ExactPrice (0.4*t.db) t.l.h := by
  unfold Lamp.h
  zprice [h.τ]

theorem kpos : 0 < t.l.k := by
  apply K.sqrt_pos.mpr
  zprice +sign [h.pitch, t.db_pos]

theorem ksq : t.l.k^2 = 1 - t.l.h^2 := K.sq_sqrt (K.sqrt_pos.mp h.kpos).le

theorem k : ExactPrice 0 t.l.k := by zprice [h.pitch, h.ksq, t.db_pos]

theorem km : Price (0.8*t.db) (t.l.k - 1) := by
  have e : (t.l.k-1)*(t.l.k+1) = - t.l.h^2 := by linear_combination h.ksq
  zprice +sign [e, h.kpos, h.pitch]

theorem L : Price (-t.db/100) t.l.L := h.lamp.high

theorem L_ne : t.l.L ≠ 0 := h.lamp.low.ne_zero

theorem beats : Price (-hiss t.y) t.S.beats := by
  zprice [h.clock.freq, show Low 0 t.l.L from h.lamp.low]

theorem red_pos : 0 < t.b.red := by
  rw [h.valid.regular.red]; exact K.sqrt_pos.mpr (by norm_num)

theorem red : ExactPrice 0 t.b.red := by rw [h.valid.regular.red]; kgrow []

theorem PU_pos : 0 < t.b.pocketUnit := div_pos h.valid.regular.len.pos h.valid.regular.a.pos

theorem PU : Price (-(0.01*t.db)) t.b.pocketUnit ∧ Low (0.01*t.db) t.b.pocketUnit := by
  have l := h.valid.regular.len
  have a := h.valid.regular.a
  unfold Spine.pocketUnit
  constructor <;> zprice [l.val, l.pos, l.inv, a.val, a.pos, a.inv, h.lamp.small, h.lamp.nonneg]

theorem PU_ne : t.b.pocketUnit ≠ 0 := h.PU_pos.ne'

end Session

namespace Lens

variable (h : t.Lens g)
include h

theorem diag (i) : |g.tc.frame i i - 1| ≤ 1/100 := by simpa using h.fair.frame i i

theorem diag_pos (i) : 0 < g.tc.frame i i := by kgrow [h.diag i]

theorem diag_price (i) : ExactPrice 0 (g.tc.frame i i) := by kgrow [h.diag i]

theorem A : ExactPrice 0 g.A := h.diag_price 0

theorem B : Price 0 g.B := by
  have : |g.B| ≤ 1/100 := by simpa [Glass.B] using h.fair.frame 1 0
  zprice +sign [this]

theorem C : ExactPrice 0 g.C := h.diag_price 1

theorem ratio : ExactPrice 0 g.tc.ratio := by kgrow [h.fair.ratio]

theorem β : ExactPrice 0 g.β := by kgrow [h.β_bound]

/-! ## Transverse scales -/

omit [Request] [Design] [Forecast] h in
theorem xs_high :
    High p (Glass.xs z' - Glass.xs z) ↔
      High p (z' 2-z 2) ∧ High p (z' 3-z 3) := by
  rw [high_pi_iff]
  exact Fin.forall_fin_two

section
variable [ArcTheory]

theorem back_xs (a : q ∈ Glass.window t.db g.y) (b : q' ∈ Glass.window t.db g.y)
    (d : t.Glimpse q q' p) :
    High p (Glass.xs (g.back q') - Glass.xs (g.back q)) := by
  obtain ⟨r, pr, dx⟩ := d.1
  obtain ⟨s, ps, dy⟩ := d.2
  let m := min (r-2*t.db) (s-t.db)
  have pm : p < m := lt_min (lt_sub_iff_add_lt.mpr pr) (lt_sub_iff_add_lt.mpr ps)
  have m₁ : m ≤ r-2*t.db := min_le_left ..
  have m₂ : m ≤ s-t.db := min_le_right ..
  have along (j : K) (j0 : High 0 j) :
      q + j • mon (-m) • (q'-q) ∈ Glass.window t.db g.y := by
    constructor
    · exact a.1.add (show Price _ (j*(mon (-m)*(q' 2-q 2))) by zprice [m₁, j0, dx])
    · rw [Pi.add_apply, add_sub_right_comm]
      exact a.2.add (show Price _ (j*(mon (-m)*(q' 3-q 3))) by zprice [m₂, j0, dy])
  rw [xs_high]
  exact ⟨((h.hol_back.apply 2).price_sub_scaled
      (fun _ c => (h.into_back c).1) b a along).high (by simpa),
    ((h.hol_back.apply 3).price_sub_scaled (fun _ c => (h.into_back c).2) b a along).high (by simpa)⟩

theorem go (a : z ∈ Glass.patch) (b : z' ∈ Glass.patch) :
    t.Glimpse (g.port z) (g.port z') p ↔ High p (Glass.xs z' - Glass.xs z) := by
  constructor
  · intro d
    simpa [h.left a, h.left b] using h.back_xs (h.into a) (h.into b) d
  · rintro ⟨m, pm, u⟩
    have ux : Price m (z' 2-z 2) := u.apply 0
    have uy : Price m (z' 3-z 3) := u.apply 1
    have along (j : K) (j0 : High 0 j) : z + j • mon (-m) • (z'-z) ∈ Glass.patch := by
      constructor <;> simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      · zprice [a.1, j0, ux]
      · zprice [a.2, j0, uy]
    constructor
    · exact ((h.hol.apply 2).price_sub_scaled
        (fun _ c => (h.into c).1) b a along).high (by linarith)
    · have d := ((h.hol.apply 3).sub (.const g.y)).price_sub_scaled
        (fun _ c => (h.into c).2) b a along
      rw [sub_sub_sub_cancel_right] at d
      exact d.high (by linarith)

end

/-! ## Fibers -/

theorem lift (T Z : K) : ∃ u z, t.Lift g T Z u z := by
  let z := (Z - g.B*(T/g.A))/(g.C*t.l.τ^10)
  let u := (T/g.A + t.l.τ^12*z)/t.l.τ^15
  have e : t.l.τ^15*u - t.l.τ^12*z = T/g.A := by
    rw [mul_div_cancel₀ _ (pow_ne_zero _ h.τ.ne_zero), add_sub_cancel_right]
  refine ⟨u, z, ?_, ?_⟩
  · rw [Glass.stepT, e, mul_div_cancel₀ _ h.A.ne_zero]
  · rw [Glass.stepZ, e, mul_div_cancel₀ _ (mul_ne_zero h.C.ne_zero
      (pow_ne_zero _ h.τ.ne_zero)), add_sub_cancel]

theorem slide_back {u v T Z} (a : q ∈ Glass.window t.db g.y)
    (e : t.Lift g T Z u v) :
    g.back (slide T Z q) = slide u v (g.back q) := by
  have b := h.into_back a
  have c : slide u v (g.back q) ∈ Glass.patch := by simpa [slide, Glass.patch]
  have k := h.left c
  rwa [h.slide_eq, h.right a, e.1, e.2] at k

theorem slice_eq (z : K4) : slice g (g.port z 0) (g.port z 1) (z 2) (z 3) = g.port z := by
  have hg := h.slide_eq ![0, 0, z 2, z 3] (z 0) (z 1)
  have e : slide (z 0) (z 1) ![0, 0, z 2, z 3] = z := by
    ext i; fin_cases i <;> simp [slide]
  rw [e] at hg
  rw [hg]
  ext i; fin_cases i <;> simp [slice, slide]

theorem slice_into (T Z : K) {X s} (a : Price 0 X) (b : Price 0 s) :
    slice g T Z X s ∈ Glass.window t.db g.y ∧
      Glass.xs (g.back (slice g T Z X s)) = ![X, s] := by
  let q := g.port ![0, 0, X, s]
  have patch : ![0, 0, X, s] ∈ Glass.patch := ⟨a, b⟩
  have w : q ∈ Glass.window t.db g.y := h.into patch
  refine ⟨w, ?_⟩
  obtain ⟨_, _, l⟩ := h.lift (T-q 0) (Z-q 1)
  have e : slice g T Z X s = slide (T-q 0) (Z-q 1) q := by
    change ![T, Z, q 2, q 3] = _
    ext i; fin_cases i <;> simp [slide]
  rw [e, h.slide_back w l, h.left patch]
  simp [Glass.xs, slide]

omit h [Request] [Design] [Forecast] in
theorem patch_of_price (a : Price 0 z) : z ∈ Glass.patch := ⟨a.apply 2, a.apply 3⟩

omit h [Request] [Design] [Forecast] in
theorem center_price (a : z ∈ Glass.patch) :
    Price 0 (slide (-z 0) (-z 1) z) := by
  intro i
  fin_cases i <;> simp [slide, a.1, a.2]

section
variable [ArcTheory]

theorem drift_zero (a : Price 0 z) (hp : 0 ≤ p) (v : High p (z'-z)) :
    High (p + 0.9*t.db) (g.port z'-g.port z) := by
  have m {y} (d : y ∈ disc 0 z) : Price 0 y := by
    simpa using (High.price d).add a
  have r := ((h.hol.mono (fun _ d => patch_of_price (m d))).sub
    (.const (Glass.center g.y))).high_sub_disc
    (fun _ d => h.drift (m d)) (v.mono hp) (by simp) v
  rwa [sub_zero, add_comm, sub_sub_sub_cancel_right] at r

theorem drift_fiber (a : z ∈ Glass.patch) (hp : 0 ≤ p) (v : High p (z'-z)) :
    High (p + 0.9*t.db) (g.port z'-g.port z) := by
  have r := h.drift_zero (center_price a) hp (z' := slide (-z 0) (-z 1) z') (by
    rwa [slide, slide, add_sub_add_right_eq_sub])
  rwa [h.slide_eq, h.slide_eq, slide, slide, add_sub_add_right_eq_sub] at r

omit [ArcTheory] in
theorem fiber_recover {u v : K}
    (x : High (p+5*t.db) (g.stepT t.l u v))
    (y : High (p+5*t.db) (g.stepZ t.l u v)) :
    High p u ∧ High p v := by
  unfold Glass.stepT at x
  unfold Glass.stepZ at y
  have q : High (p+5*t.db) (t.l.τ^15*u - t.l.τ^12*v) := by zprice [x, h.A]
  have a15 : ExactPrice (3*t.db) (t.l.τ^15) := by
    convert h.τ.pow 15 using 1; norm_num; ring
  have a10 : ExactPrice (2*t.db) (t.l.τ^10) := by
    convert h.τ.pow 10 using 1; norm_num; ring
  have a12 : ExactPrice (2.4*t.db) (t.l.τ^12) := by
    convert h.τ.pow 12 using 1; norm_num; ring
  have r : High (p+3*t.db) v := by zprice [y, q, h.B, h.C, a10]
  zprice [r, q, a15, a12, t.db_pos]

theorem cost_back_port (a : z ∈ Glass.patch) (b : z' ∈ Glass.patch) (hp : 0 ≤ p)
    (v : High (p+10*t.db) (g.port z'-g.port z)) : High p (z'-z) := by
  have := t.db_pos
  have gl : t.Glimpse (g.port z) (g.port z') (p+5*t.db) :=
    ⟨(v.apply 2).mono (by linarith), (v.apply 3).mono (by linarith)⟩
  obtain ⟨dx, dy⟩ := xs_high.mp ((h.go a b).mp gl)
  let z₀ := ![z 0, z 1, z' 2, z' 3]
  have e : High (p+5*t.db) (z₀-z) := by
    rw [high_pi_iff]; intro i; fin_cases i <;> simp [z₀, dx, dy]
  have w : High (p+5*t.db) (g.port z'-g.port z₀) := by
    rw [← sub_sub_sub_cancel_right _ _ (g.port z)]
    exact (v.mono (by linarith)).sub ((h.drift_fiber a (by linarith) e).mono (by linarith))
  have s := h.slide_eq z₀ (z' 0-z 0) (z' 1-z 1)
  have k : slide (z' 0-z 0) (z' 1-z 1) z₀ = z' := by
    ext i; fin_cases i <;> simp [z₀, slide]
  rw [k] at s
  rw [s, slide, add_sub_cancel_left] at w
  obtain ⟨d0, d1⟩ := h.fiber_recover (w.apply 0) (w.apply 1)
  rw [high_pi_iff]; intro i; fin_cases i
  · exact d0
  · exact d1
  · exact dx.mono (by linarith)
  · exact dy.mono (by linarith)

end

/-! ## Clock slips -/

theorem slope : ExactPrice (-hiss t.y) (t.S.slope g) := by
  unfold Stage.slope
  zprice [h.clock.freq, h.A]

theorem speed : ExactPrice (tilt t.y) (t.S.speed g) := by
  unfold Stage.speed
  zprice [h.slope, h.clock.shift, h.β]

theorem slip₁ (a : z ∈ Glass.patch) :
    Price (0.29*t.db)
      (t.l.χ (g.port z) - t.l.χ (Glass.center g.y) +
       t.l.L * g.A * (z 1 - t.l.τ^3 * z 0)) := by
  have v := h.L.mul (h.slip a)
  rw [mul_sub, mul_div_cancel₀ _ h.L_ne, ← mul_assoc _ g.A, ← neg_sub (z 1), mul_neg, sub_neg_eq_add] at v
  exact v.mono (by linarith)

theorem slip₂ (a : z ∈ Glass.patch) :
    Price (0.2*t.db)
      (t.S.ν (g.port z) - t.S.ν (Glass.center g.y) -
       t.S.slope g * (z 1 - t.l.τ^3 * z 0 - t.S.speed g * z 3)) := by
  have w := (h.clock.shift.price.mul (h.angle a)).mono (show 0.2*t.db ≤ _ by eprice [t.y.pos])
  rw [mul_sub, mul_assoc, mul_div_cancel₀ _ h.dilation.ne_zero] at w
  convert ((h.beats.mul (h.slip₁ a)).mono (show 0.2*t.db ≤ _ by eprice [t.y.pos])).add w using 1
  unfold Stage.ν
  rw [mul_sub (t.S.slope g), ← mul_assoc _ (t.S.speed g), Stage.speed, mul_div_cancel₀ _ h.slope.ne_zero,
    show Glass.center g.y 3 = g.y from rfl, Stage.slope]
  ring

theorem geometry [ArcTheory] : t.Geometry g.y g where
  toLit := h.toLit
  eye_eq := rfl
  lift := h.lift
  back_slide := h.slide_back
  go a b _ := h.go a b
  drift_fiber a _ hp d := (h.drift_fiber a hp d).mono (by linarith [t.db_pos])
  cost_back a b hp d := h.cost_back_port (h.into_back a) (h.into_back b) hp (by
    rwa [h.right b, h.right a])
  slice_eq _ := h.slice_eq _
  slice_into := h.slice_into _ _
  α := h.diag_price _
  A := h.A
  C := h.C
  slip₁ a := (h.slip₁ a).mono (by linarith [t.db_pos])
  slip₂ := h.slip₂
  exact_slope := h.slope
  exact_speed := h.speed

end Lens

namespace Dawn
variable (h : t.Dawn u)
include h

theorem velocity (r) : ExactPrice (tilt t.y) (t.S.vz r) := (h.ray r).speed

theorem yaw (r) : ExactPrice (tilt t.y) (t.S.yaw r) := by
  have a : High (tilt t.y) (t.C.vz r) := (h.cast.vz r).high (by eprice [t.y.pos])
  unfold Stage.yaw
  zprice [a, h.velocity r]

theorem lifts_A : Lifts (fun r => (t.pane r).A) :=
  (h.lifts_frame.apply 0).apply 0

theorem lifts_B : Lifts (fun r => (t.pane r).B) :=
  (h.lifts_frame.apply 1).apply 0

theorem lifts_C : Lifts (fun r => (t.pane r).C) :=
  (h.lifts_frame.apply 1).apply 1

theorem lifts_velocity : Lifts t.S.vz := by
  unfold Stage.vz Stage.speed
  refine LiftsOn.div ?_ ?_ (fun r _ => (h.ray r).slope.ne_zero)
  · zmove [h.lifts_β]
  · unfold Stage.slope
    zmove [h.lifts_A]

theorem base [ArcTheory] (s : t.S.Clear t.y t.b t.mz) (b : t.S.Book t.y) : t.Base := by
  obtain ⟨_, _, _, _, _, a⟩ := h.cast.array
  exact {
    valid := h.valid
    cast := h.cast
    stage := s
    book := b
    geometry := fun _ hy => by simpa only [a.at_eye _ hy] using (h.all hy).geometry
    port := a.port
    port_ray :=
      a.port.comp ((LiftsOn.fst .id |>.post h.cast.published.eye).pair (.snd .id))
        (fun _ ha => ⟨h.cast.eye _, ha⟩)
    back_ray :=
      a.back.comp ((LiftsOn.fst .id |>.post h.cast.published.eye).pair (.snd .id))
        (fun _ ha => ⟨h.cast.eye _, ha⟩)
    unit_ray := by
      unfold Glass.unit E.Touch.Chart.scale
      zmove [h.lifts_ratio]
    pos := h.D_pos
    exact_unit := h.session.dilation
    velocity := h.lifts_velocity
  }

end Dawn

/-! ## Axial and time frequencies -/

@[expose] section

variable (t)

/-- Energy denomination per axial unit. -/
def coin (g : Glass) : K :=
  g.C * t.l.τ^13 * t.b.pocketUnit / (6*K.pi)

/-- Axial frequency in pocket units. -/
def pitch (ax : K) : K := ax * t.b.pocketUnit / 3

/-- Time frequency before clock twist, in pocket units. -/
def speed (g : Glass) (E ax : K) : K :=
  (2*K.pi*E / t.l.τ^15 - t.pitch ax * g.B) / g.A

/-- Actual frequency in the time lattice. -/
def tone (g : Glass) (f : Phase) (ax : K) : K :=
  (t.speed g f.energy ax - 2*K.pi*f.k*t.l.M) / (t.b.pocketUnit*t.b.red)

/-- Phase packages with a normalized gradient estimate. -/
structure Head (g : Glass) (f : Phase) (ax : K) : Prop where
  lattice : f.Lattice t.b t.l g t.y.time.inherited ax
  energy : f.energy ≠ 0
  bounded : ∀ z ∈ Glass.patch, Price 0 (f.normalized z)

end

variable {f : Phase} {freq ax : K}

theorem Dawn.lifts_coin (h : t.Dawn u) : Lifts (fun r => t.coin (t.pane r)) := by
  unfold coin
  simp only [div_eq_mul_inv]
  zmove [h.lifts_C]

theorem coin_times (t : Theater) (g ax) :
    t.coin g * ax = g.C * t.l.τ^13 * t.pitch ax / (2*K.pi) := by
  unfold coin pitch
  ring

namespace Lens

variable (h : t.Lens g)
include h

theorem Apos : 0 < g.A := h.diag_pos _

theorem Cpos : 0 < g.C := h.diag_pos _

theorem τ13 : ExactPrice (2.6*t.db) (t.l.τ^13) := by
  convert h.τ.pow 13 using 1
  norm_num; ring

theorem coin_pos : 0 < t.coin g :=
  div_pos (mul_pos (mul_pos h.Cpos (pow_pos h.lamp.pos _)) h.PU_pos)
    (mul_pos (by norm_num) K.pi_pos)

theorem coin : Price (2.59*t.db) (t.coin g) ∧ Low (2.61*t.db) (t.coin g) := by
  unfold Theater.coin
  zprice [h.PU, h.C, h.τ13]

theorem carrier_iff :
    f.Carrier t.b t.l g freq ax ↔
    f.energy + f.z*t.l.τ^3 = t.coin g * ax ∧
    t.tone g f ax = freq := by
  have π := K.pi_pos.ne'
  have A := h.A.ne_zero
  have τ := h.τ.ne_zero
  unfold Phase.Carrier Glass.stepT Glass.stepZ
  rw [tone, div_eq_iff (mul_ne_zero h.PU_ne h.red_pos.ne'),
    sub_eq_iff_eq_add, Theater.speed, div_eq_iff A,
    sub_eq_iff_eq_add, div_eq_iff (pow_ne_zero _ τ)]
  unfold Theater.coin Theater.pitch
  constructor
  · intro h
    constructor
    · convert h 1 (t.l.τ^3) using 1 <;> ring
    · specialize h 1 0
      field_simp at *
      linear_combination h
  · rintro ⟨a, b⟩ u z
    field_simp at *
    apply mul_left_cancel₀ (pow_ne_zero 3 τ)
    linear_combination z*a + (u*t.l.τ^3-z)*b

theorem lattice_of_zero
    (x : f.energy + f.z*t.l.τ^3 = t.coin g * ax)
    (k : f.k = t.speed g f.energy ax / (2*K.pi*t.l.M)) :
    f.Lattice t.b t.l g t.y.time.inherited ax := by
  refine ⟨0, .zero, h.carrier_iff.mpr ⟨x, ?_⟩⟩
  rw [tone, mul_zero, k, mul_comm _ (_ / _), mul_assoc,
    div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero two_ne_zero K.pi_pos.ne') h.lamp.freq.ne'),
    sub_self, zero_div]

end Lens

/-- Correction to axial/energy ratio. -/
@[expose] def addend (t : Theater) (f : Phase) := (f.energy⁻¹*f.z)*t.l.τ^3

omit [Request] [Design] [Forecast] in
theorem zero_patch : (0:K4) ∈ Glass.patch := ⟨.zero, .zero⟩

namespace Head

variable (b : t.Head g f ax) (h : t.Lens g)
include b h

theorem ax_eq :
    t.coin g * ax = f.energy * (1+t.addend f) := by
  obtain ⟨_, _, c⟩ := b.lattice
  rw [← (h.carrier_iff.mp c).1, addend, mul_add, ← mul_assoc,
    mul_inv_cancel_left₀ b.energy, mul_one]

theorem err : Price (0.6*t.db) (t.addend f) := by
  have a : Price 0 (f.energy⁻¹*f.z) := (b.bounded _ zero_patch).apply 1
  unfold addend
  zprice [a, h.τ]

theorem denom : ExactPrice 0 (1+t.addend f) := by zprice [b.err h, t.db_pos]

theorem denom_pos : 0 < 1+t.addend f := by zprice +sign [b.err h, t.db_pos]

theorem ax_ne : ax ≠ 0 := by
  have a := mul_ne_zero b.energy (b.denom h).ne_zero
  rw [← b.ax_eq h] at a
  exact right_ne_zero_of_mul a

theorem sign :
    0 < f.energy ↔ 0 < ax := by
  rw [← mul_pos_iff_of_pos_right (b.denom_pos h), ← b.ax_eq h,
    mul_pos_iff_of_pos_left h.coin_pos]

theorem ax_price (pf : Price p f.energy) : Price (p-2.61*t.db) ax := by
  zprice [pf, b.denom h, b.ax_eq h, h.coin]

theorem ax_low (pf : Low p f.energy) : Low (p-2.59*t.db) ax := by
  zprice [pf, b.denom h, b.ax_eq h, h.coin]

end Head

omit [Request] [Design] [Forecast] in
theorem price_momentum {vz vx : K} (z : Price 0 vz) (x : Price 0 vx) :
    Price 0 ![1, -vz, -vx, (vz^2+vx^2)/2] := by
  intro i; fin_cases i <;> simp <;> zprice [z, x]

theorem plane_bounded {vz vx}
    (c : f.Plane t.b t.l g p vz vx)
    (hp : 0 ≤ p) (v : Price 0 vz) (x : Price 0 vx) (z) (hz : z ∈ Glass.patch) :
    Price 0 (f.normalized z) := by
  simpa only [sub_add_cancel] using ((c.close z hz).mono hp).add (price_momentum v x)

namespace Dawn
variable (h : t.Dawn u)
include h

theorem old_head {a} (n : t.C.ax a ≠ 0) :
    t.Head (t.pane (t.C.ray a)) (t.C.phase a) (t.C.ax a) where
  lattice := h.cast.lattice a
  energy := (h.cast.energy_low n).ne_zero
  bounded := plane_bounded (t := t) (h.cast.plane n)
    (by eprice [t.y.pos]) ((h.cast.vz _).mono (by eprice [t.y.pos])) (h.cast.vx _)

theorem old_ax (a) : Price (-1.03 * old t.y) (t.C.ax a) := by
  by_cases n : t.C.ax a = 0
  · rw [n]; exact .zero
  · exact ((h.old_head n).ax_price (h.ray _) (h.cast.energy a)).mono (by eprice [t.y.pos])

end Dawn

/-! ## Active slope -/

@[expose] def active (g : Glass) (f : Phase) (q : K4) : K :=
  2*K.pi*f.base (g.back q)

/-- Target angular part. -/
@[expose] def aimVec (t : Theater) (v : K4) : K :=
  v 0 + t.l.h * v 1 - t.l.k * v 3

namespace Lens

variable (h : t.Lens g)
include h

theorem aim_price {v} (hv : Price 0 v) : Price 0 (t.aimVec v) := by
  unfold aimVec
  zprice [hv 0, hv 1, hv 3, h.pitch, h.k, t.db_pos]

theorem aim_near {v} (hv : Price 0 v) :
    Price (0.4*t.db) (t.aimVec v - (v 0 - v 3)) := by
  rw [show t.aimVec v - (v 0 - v 3) =
    t.l.h * v 1 - (t.l.k-1)*v 3 by unfold aimVec; ring]
  zprice [hv 1, hv 3, h.pitch, h.km, t.db_pos]

variable {F : KMat 4 4} {v : K4}

theorem columnC (a : z ∈ Glass.patch) (tr : Lamp.Triad (t.b.gPocket (g.port z)) F) :
    Price (0.9*t.db) (g.C - g.tc.ratio * F 1 1) :=
  h.across a tr 1 1

theorem column11 (a : z ∈ Glass.patch) (tr : Lamp.Triad (t.b.gPocket (g.port z)) F) :
    ExactPrice 0 (F 1 1) := by
  zprice [h.columnC a tr, h.C, h.ratio, t.db_pos]

/-- What a normalized covector reads on the input velocity. -/
theorem velocity_dot (a : z ∈ Glass.patch)
    (tr : Lamp.Triad (t.b.gPocket (g.port z)) F)
    {k : K4} (e : k 0 = 1) (n : Price 0 k) (hv : Price 0 v) :
    let w := (T.Glide.jac g.port z)⁻¹ *ᵥ (F *ᵥ v)
    Price (0.9*t.db) (g.tc.ratio*t.unit^3*(k ⬝ᵥ w) - t.aimVec v) := by
  intro w
  have r := h.velocity a tr hv
  have d : Price (0.9*t.db) (g.tc.ratio*(t.unit^3*w 0) - t.aimVec v) := r 0
  let c : K4 := ![t.aimVec v, v 1 + t.l.h*v 3/t.l.k, v 2, v 3/t.l.k]
  have pc : Price 0 c := by
    intro i; fin_cases i
    · exact h.aim_price hv
    · change Price 0 (v 1 + t.l.h*v 3/t.l.k)
      zprice [hv 1, h.pitch, hv 3, h.k, t.db_pos]
    · exact hv 2
    · change Price 0 (v 3/t.l.k)
      zprice [hv 3, h.k]
  have f : Price 0 (g.tc.ratio •
      ![t.unit^3*w 0, t.unit^2*w 1, t.unit^2*w 2, t.unit*w 3]) := by
    rw [← sub_add_cancel (_ • _) c]
    exact ((Price.mono r (by linarith [t.db_pos])).add pc)
  have one : Price 0 (g.tc.ratio*(t.unit^2*w 1)) := f 1
  have two : Price 0 (g.tc.ratio*(t.unit^2*w 2)) := f 2
  have three : Price 0 (g.tc.ratio*(t.unit*w 3)) := f 3
  rw [dotProduct, Fin.sum_univ_four, e, one_mul, add_assoc, add_assoc,
    mul_add, add_sub_right_comm, mul_assoc]
  refine d.add ?_
  have e1 : Price (-2*t.db) (w 1) := by zprice [one, h.ratio, h.dilation]
  have e2 : Price (-2*t.db) (w 2) := by zprice [two, h.ratio, h.dilation]
  have e3 : Price (-t.db) (w 3) := by zprice [three, h.ratio, h.dilation]
  zprice [n 1, n 2, n 3, e1, e2, e3, h.ratio, h.dilation, t.db_pos]

omit h in
theorem ball_window (a : q ∈ Glass.window t.db g.y) :
    disc (2*t.db) q ⊆ Glass.window t.db g.y := by
  intro y d
  have dx := (High.price d).apply 2
  have dy := (High.price d).apply 3
  exact ⟨by simpa using dx.add a.1, by simpa using
    (dy.mono (show t.db ≤ _ by linarith [t.db_pos])).add a.2⟩

omit [Request] [Design] [Forecast] h in
theorem ball_patch (a : z ∈ Glass.patch) : disc 0 z ⊆ Glass.patch := by
  intro w d
  exact ⟨by simpa using ((High.price d).apply 2).add a.1,
    by simpa using ((High.price d).apply 3).add a.2⟩

theorem hol_active (f : Phase) : Hol (active g f) (Glass.window t.db g.y) :=
  Hol.mul (.const _) (f.hol_base.comp h.hol_back (Set.mapsTo_univ ..))

theorem holAt_active (a : q ∈ Glass.window t.db g.y) (f : Phase) :
    HolAt (active g f) q :=
  ((h.hol_active f).mono (ball_window a)).at_disc (by simp)

theorem holAt_port (a : z ∈ Glass.patch) : HolAt g.port z :=
  (h.hol.mono (ball_patch a)).at_disc (by simp)

variable [ArcTheory]

theorem once (a : z ∈ Glass.patch) (f : Phase) (w : K4) :
    difZ (active g f) (g.port z) (T.Glide.jac g.port z *ᵥ w) =
      2*K.pi*(f.cov z ⬝ᵥ w) := by
  rw [jac_mulVec (h.holAt_port a),
    ← (h.holAt_active (h.into a) f).difZ_comp (h.holAt_port a)]
  have b : HasDifZ (fun x => 2*K.pi*f.base x) z w (2*K.pi*(f.cov z ⬝ᵥ w)) := by
    simpa using (HasDifZ.const (2*K.pi)).mul (f.diff_base z w)
  exact (b.congr (by
    filter_upwards [disc_mem_nhdsZ 0] with x d
    rw [active, h.left (ball_patch a d)])).difZ

theorem diff_active (a : z ∈ Glass.patch) (b : t.Head g f ax) (w : K4) :
    difZ (active g f) (g.port z) w =
      2*K.pi*f.energy*(f.normalized z ⬝ᵥ ((T.Glide.jac g.port z)⁻¹ *ᵥ w)) := by
  nth_rw 1 [← Matrix.one_mulVec w, ← Matrix.mul_nonsing_inv _ (h.det a).isUnit,
    ← Matrix.mulVec_mulVec]
  rw [h.once a, Phase.normalized, smul_dotProduct, smul_eq_mul, mul_assoc _ f.energy,
    mul_inv_cancel_left₀ b.energy]

end Lens

namespace Head
variable (b : t.Head g f ax) (h : t.Lens g)
include b h

omit h in
theorem unit (z) : f.normalized z 0 = 1 := inv_mul_cancel₀ b.energy

theorem calibration (F : KMat 4 4) (n : F 1 1 ≠ 0) :
    t.mult F / ax * (2*K.pi*f.energy) =
      g.C / (g.tc.ratio * F 1 1 * (1+t.addend f)) * (g.tc.ratio*t.unit^3) := by
  have := (b.denom h).ne_zero
  have := b.ax_ne h
  have := h.PU_ne
  have := h.ratio.ne_zero
  have e := b.ax_eq h
  unfold coin at e
  unfold mult Lamp.h Theater.unit Lamp.D
  have := K.pi_pos.ne'
  field_simp at *
  linear_combination -t.l.τ ^ 2 * e

variable [ArcTheory] {F : KMat 4 4}

theorem slope (m : q ∈ Glass.window t.db g.y)
    (tr : Lamp.Triad (t.b.gPocket q) F) :
    ∃ r, Price (0.59*t.db) (r-1) ∧ ∀ {v}, Price 0 v →
      Price (0.89*t.db)
        (t.mult F / ax * difZ (active g f) q (F *ᵥ v) - r*t.aimVec v) := by
  have a := h.into_back m
  rw [← h.right m] at tr ⊢
  let den := g.tc.ratio * F 1 1 * (1+t.addend f)
  have j : ExactPrice 0 den := by
    unfold den
    zprice [h.ratio, h.column11 a tr, b.denom h]
  have p : Price 0 (g.C/den) := by zprice [j, h.C]
  refine ⟨g.C/den, ?_, fun hv => ?_⟩
  · rw [div_sub_one j.ne_zero]
    have s : Price (0.59*t.db) (g.C-den) := by
      rw [show den = _ from mul_add _ 1 _, mul_one, ← sub_sub]
      refine ((h.columnC a tr).mono (by linarith [t.db_pos])).sub ?_
      zprice [h.ratio, h.column11 a tr, b.err h, t.db_pos]
    simpa using s.div j.low
  · rw [h.diff_active a b, ← mul_assoc (t.mult F / ax), b.calibration h _ (tr.positive _).ne',
      mul_assoc (g.C / _), ← mul_sub]
    exact (p.mul (h.velocity_dot a tr (b.unit _) (b.bounded _ a) hv)).mono (by linarith [t.db_pos])

theorem pitch {v} (m : q ∈ Glass.window t.db g.y)
    (tr : Lamp.Triad (t.b.gPocket q) F) (hv : Price 0 v) :
    Price (0.4*t.db)
      (t.mult F / ax * difZ (active g f) q (F *ᵥ v) - (v 0 - v 3)) := by
  obtain ⟨r, e, k⟩ := b.slope h m tr
  rw [← sub_add_sub_cancel _ (r*t.aimVec v)]
  refine ((k hv).mono (by linarith [t.db_pos])).add ?_
  rw [← sub_add_sub_cancel _ (t.aimVec v), ← sub_one_mul]
  exact ((e.mul (h.aim_price hv)).mono (by linarith [t.db_pos])).add (h.aim_near hv)

end Head

/-! ## Inverse metric (from the formal fits) -/

@[expose] def co (t : Theater) (g : Glass) (z : K4) := (g.metric t.b t.l z)⁻¹

section
omit [Request] [Design] [Forecast]

omit [Zoom] in
theorem plane_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (i j) :
    f (Glass.plane i j) = Glass.plane i j := by
  have u : f (-1) = -1 := by simp
  fin_cases i <;> fin_cases j
  all_goals first | exact map_zero f | exact map_one f | exact u

theorem pattern_start (P : Glass.Pattern) (d) :
    P.specialize d 0 = Glass.plane := by
  funext i j
  rw [Glass.Pattern.specialize, P.flat, plane_map]

theorem plane_flat : Glass.plane = Stage.flat := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem flat_price : Price 0 Stage.flat := by
  rw [← plane_flat]
  intro i j
  rw [← plane_map K.real]
  exact Price.real _

end

theorem Dawn.co_close (h : t.Dawn u) (r) (a : z ∈ Glass.patch) :
    Price (0.19*t.db) (t.co (t.pane r) z - Stage.flat) := by
  obtain ⟨_, _, _, _, _, w⟩ := h.cast.array
  intro i j
  have d := (w.cofits _ (h.cast.eye r)).error 1 a i j
  rw [Finset.sum_range_one, pattern_start, plane_map, plane_flat, pow_zero, one_mul] at d
  exact d.mono (by norm_num; linarith [h.cast.lamp.small, h.cast.lamp.nonneg])

theorem co_price (d : Price (0.19*t.db) (t.co g z - Stage.flat)) :
    Price 0 (t.co g z) := by
  simpa using (d.mono (show 0 ≤ 0.19*t.db by linarith [t.db_pos])).add flat_price

namespace Lens
open scoped ZoomCalc.ZMove.Side
variable (h : t.Lens g)
include h

theorem pocket_inv (a : z ∈ Glass.patch) :
    (t.b.gPocket (g.port z))⁻¹ =
    ((g.tc.ratio*t.unit^2)^2)⁻¹ •
      (T.Glide.jac g.port z * t.co g z * (T.Glide.jac g.port z)ᵀ) := by
  set J := T.Glide.jac g.port z
  set G := t.b.gPocket (g.port z)
  set s := ((g.tc.ratio*t.unit^2)^2)⁻¹
  have n : s ≠ 0 := by unfold s; zprice [h.ratio, h.dilation]
  have e : t.co g z = (Jᵀ*G*J*(s • (1:KMat 4 4)))⁻¹ := by
    rw [Matrix.mul_smul, mul_one]
    rfl
  have o : (s • (1:KMat 4 4))⁻¹ = s⁻¹ • 1 :=
    Matrix.inv_eq_right_inv (by rw [Matrix.smul_mul, one_mul, smul_smul,
      mul_inv_cancel₀ n, one_smul])
  have j : IsUnit J.det := (h.det a).isUnit
  rw [e, Matrix.mul_inv_rev, o, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.smul_mul, one_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    mul_inv_cancel₀ n, one_smul,
    ← mul_assoc J, Matrix.mul_nonsing_inv _ j, one_mul,
    mul_assoc, Matrix.nonsing_inv_mul _ (by rwa [Matrix.det_transpose]), mul_one]

/-! ## Transverse derivatives -/

variable [ArcTheory]

omit h [Request] [Design] [Forecast] [ArcTheory] in
private theorem diff_i (z w : K4) (i) :
    HasDifZ (fun z => z i) z w (w i) :=
  @HasDifZ.apply _ _ _ _ z w _ (fun _ : Fin 4 => K) _ _ _ _ _ .id i

omit h [Request] [Design] [Forecast] [ArcTheory] in
private theorem change_diff {z v : K4} {f : K4 → K} {a b}
    (d : HasDifZ f z v a) (e : b = a) : HasDifZ f z v b := e ▸ d

omit h in
private theorem grad_small {w : K4} (a : z ∈ Glass.patch) (nw : Price 0 w)
    {f : K4 → K} {e} (d : HasDifZ f z w e) (hol : Hol f Glass.patch)
    (p : ∀ z ∈ Glass.patch, Price (0.9*t.db) (f z)) :
    Price (0.9*t.db) e := by
  rw [← d.difZ]
  exact hol.price_difZ_line p (fun _ u => ball_patch a
    (by simpa [disc] using High.smul_price u nw))

theorem depth_dot (a : z ∈ Glass.patch) {w} (nw : Price 0 w) :
    Price (0.9*t.db)
      ((T.Glide.jac g.port z *ᵥ w) 2 / t.unit^2 - (g.α*w 2 - 2*g.κ*z 3*w 3)) := by
  have n (x) (b : x ∈ Glass.patch) := h.depth b
  simp only [div_eq_mul_inv, sq] at n
  refine grad_small a nw ?_ ?_ n
  · have dz := diff_i z w 3
    rw [jac_mulVec (h.holAt_port a)]
    refine change_diff (((((h.holAt_port a).hasDifZ w).apply 2).mul (.const _)).sub
      (((HasDifZ.const _).mul (diff_i z w 2)).sub ((HasDifZ.const _).mul (dz.mul dz)))) ?_
    ring
  · zmove [h.hol]
    zside

theorem angle_dot (a : z ∈ Glass.patch) {w} (nw : Price 0 w) :
    Price (0.9*t.db)
      ((T.Glide.jac g.port z *ᵥ w) 3 / t.unit - g.β*w 3) := by
  have n (x) (b : x ∈ Glass.patch) := h.angle b
  simp only [div_eq_mul_inv] at n
  refine grad_small a nw ?_ ?_ n
  · rw [jac_mulVec (h.holAt_port a)]
    refine change_diff ((((((h.holAt_port a).hasDifZ w).apply 3).sub (.const _)).mul (.const _)).sub
      ((HasDifZ.const _).mul (diff_i z w 3))) ?_
    ring
  · zmove [h.hol]
    zside

end Lens

/-! ## Laying off for emission -/

@[expose] section
variable (t)

/-- Adjustment to the phase upon leaving for emission. Instead of using
the full clock coefficient, use a representative of price zero, modulo
integers. This is useful on the clock torus. -/
def release (g : Glass) (f : Phase) (k : K) (q : K4) : K :=
  active g f q - 2*K.pi*k*t.l.χ q

/-- Time frequency after adjustment. -/
def tune (g : Glass) (f : Phase) (ax k : K) : K :=
  (t.speed g f.energy ax - 2*K.pi*k*t.l.M) / (t.b.pocketUnit*t.b.red)

/-- Data for reading one emission front, in the patch. -/
structure Releasing (g : Glass) (f : Phase) (ax σ k : K) (F : Front)
    : Prop extends t.Head g f ax, t.Lens g where
  low : Low (-10*t.db) f.energy
  shift : Price 0 k
  ok : IntK (f.k - k)
  abs : |σ| = 1
  pos : 0 < σ*ax
  freq : F.freq = σ*ax
  tone : F.tone = σ*t.tune g f ax k

end

theorem Session.chi_slide (h : t.Session) (T Z q) :
    t.l.χ (slide T Z q) = t.l.χ q + t.l.M*T := by
  rw [Lamp.χ, h.lamp.slide_eq, mul_add]
  rfl

theorem Session.M_price (h : t.Session) : Price (-2.41*t.db) t.l.M := by
  have n : ExactPrice (2.4*t.db) (t.l.τ^12) := by
    convert h.τ.pow 12 using 1; norm_num; ring
  have p := h.L
  unfold Lamp.L at p
  zprice [n, p]

theorem Session.χ_hol (h : t.Session) (q) : Hol t.l.χ (disc (100*t.w) q) :=
  Hol.mul (.const _) (h.lamp.hol q)

theorem Lens.hol_release (h : t.Lens g) (m : q ∈ Glass.window t.db g.y) (f k) :
    Hol (t.release g f k) (disc (2*t.db) q) :=
  ((h.hol_active f).mono (Lens.ball_window m)).sub
    (.mul (.const _) ((h.χ_hol q).mono (disc_anti (by eprice [t.y.pos]))))

namespace Releasing
variable {σ k : K} {F : Front} (r : t.Releasing g f ax σ k F)
include r

theorem tempo_eq :
    F.tempo t.chance = σ*(t.speed g f.energy ax - 2*K.pi*k*t.l.M) := by
  rw [Front.tempo, r.tone, tune]
  rw [mul_assoc, mul_assoc, div_mul_cancel₀ _ (mul_ne_zero r.PU_ne r.red_pos.ne')]

theorem sig : ExactPrice 0 σ := by kgrow [r.abs]

theorem pitch_E :
    t.pitch ax = 2*K.pi*f.energy*(1+t.addend f)/(g.C*t.l.τ^13) := by
  rw [eq_div_iff (mul_ne_zero r.C.ne_zero r.τ13.ne_zero), mul_comm,
    mul_assoc (2*K.pi), ← r.ax_eq r.toLens, coin_times,
    mul_div_cancel₀ _ (mul_ne_zero two_ne_zero K.pi_pos.ne')]

/-- Ratio of tempo to lead frequency, divided out also by σ. -/
@[expose] def ratio₀ (t : Theater) (f : Phase) (F : Front) (σ : K) :=
  F.tempo t.chance * t.unit^3 / (σ*(2*K.pi*f.energy))

theorem tilt :
    Price (0.4*t.db) (g.A * ratio₀ t f F σ - 1) := by
  have e :
      g.A * ratio₀ t f F σ - 1 =
      -((g.B/g.C)*(1+t.addend f)*t.l.h) - g.A*k*t.l.M*t.unit^3/f.energy := by
    rw [ratio₀, r.tempo_eq, Theater.speed, r.pitch_E]
    unfold Theater.unit Lamp.D Lamp.h
    field_simp [r.sig.ne_zero, K.pi_pos.ne', r.energy, r.τ.ne_zero, r.C.ne_zero, r.A.ne_zero]
    ring
  rw [e]
  refine Price.sub ?_ ?_
  · zprice [r.B, r.C, r.denom r.toLens, r.toLens.pitch]
  · zprice [r.A, r.shift, r.M_price, r.dilation, r.low, t.db_pos]

theorem ratio_pos : 0 < ratio₀ t f F σ := by
  zprice +sign [r.tilt, r.Apos, t.db_pos]

theorem ratio_price : ExactPrice 0 (ratio₀ t f F σ) := by zprice [r.tilt, r.A, t.db_pos]

theorem tempo_pos : 0 < F.tempo t.chance := by
  have ax : 0 < σ*f.energy := by
    rw [← mul_pos_iff_of_pos_right (r.denom_pos r.toLens), mul_assoc,
      ← r.ax_eq r.toLens, mul_left_comm]
    exact mul_pos r.coin_pos r.pos
  have p : 0 < σ*(2*K.pi*f.energy) :=
    by rw [mul_left_comm]; exact mul_pos (mul_pos zero_lt_two K.pi_pos) ax
  exact pos_of_mul_pos_left ((div_pos_iff_of_pos_right p).mp r.ratio_pos) (pow_pos r.Dpos 3).le

theorem tone_pos : 0 < F.tone :=
  pos_of_mul_pos_left (pos_of_mul_pos_left r.tempo_pos r.red_pos.le) r.PU_pos.le

theorem pitch : ExactPrice (0.4*t.db) (F.pitch t.chance) := by
  have e : F.pitch t.chance =
      ((1+t.addend f)*t.l.h)/(g.C*ratio₀ t f F σ) := by
    rw [Front.pitch, r.freq, mul_assoc, mul_div_assoc]
    change σ*t.pitch ax / _ = _
    rw [r.pitch_E, ratio₀]
    unfold Theater.unit Lamp.D Lamp.h
    field_simp [r.tempo_pos.ne', r.sig.ne_zero, K.pi_pos.ne', r.energy, r.τ.ne_zero, r.C.ne_zero]
  rw [e]
  zprice [r.denom r.toLens, r.toLens.pitch, r.C, r.ratio_price]

theorem tone_int
    (l : IntK (2*K.pi*t.l.M / (t.b.red*t.b.pocketUnit*t.y.time.inherited))) :
    IntK (F.tone / t.y.time.inherited) := by
  obtain ⟨n, i, e⟩ := r.lattice
  have v := (r.carrier_iff.mp e).2
  have s : IntK σ := by
    rcases (abs_eq (show (0:K) ≤ 1 by norm_num)).mp r.abs with h|h
    · rw [h]; exact .one
    · rw [h]; exact .neg .one
  by_cases hz : t.y.time.inherited = 0
  · rw [hz, div_zero]; exact .zero
  rw [r.tone, mul_div_assoc]
  refine s.mul ?_
  have a : t.tune g f ax k / t.y.time.inherited =
      t.tone g f ax / t.y.time.inherited +
        (f.k-k)*(2*K.pi*t.l.M / (t.b.red*t.b.pocketUnit*t.y.time.inherited)) := by
    unfold tune Theater.tone
    ring
  rw [a, v, mul_div_cancel_left₀ _ hz]
  exact i.add (r.ok.mul l)

theorem slide (m : q ∈ Glass.window t.db g.y) (T Z) :
    σ*t.release g f k (slide T Z q) =
    F.tone * (T*t.b.pocketUnit*t.b.red) + F.freq * (Z*t.b.pocketUnit/3)
      + σ*t.release g f k q := by
  obtain ⟨u, v, j⟩ := r.lift T Z
  obtain ⟨n, _, c⟩ := r.lattice
  have a : f.Carrier t.b t.l g (t.tone g f ax) ax :=
    r.carrier_iff.mpr ⟨(r.carrier_iff.mp c).1, rfl⟩
  have d := a u v
  rw [j.1, j.2] at d
  unfold release active
  rw [r.slide_back m j, r.chi_slide, f.base_slide, r.tone, r.freq, add_assoc _ (_*u), d]
  have π := K.pi_pos.ne'
  have := r.PU_ne
  have := r.red_pos.ne'
  unfold tune Theater.tone
  field_simp
  ring

variable [ArcTheory]

theorem heading (m : q ∈ Glass.window t.db g.y)
    {G} (tr : Lamp.Triad (t.b.gPocket q) G) {v} (n : Price 0 v) :
    Price (0.3*t.db)
      (t.mult G/F.freq * (σ*difZ (t.release g f k) q (G *ᵥ v)) - (v 0-v 3)) := by
  have e := r.toHead.pitch r.toLens m tr n
  have j := r.holAt_active m f
  have c := (r.lamp.hol q).at_disc (show q ∈ disc _ q by simp)
  have d : difZ (t.release g f k) q (G *ᵥ v) =
      difZ (active g f) q (G *ᵥ v) - 2*K.pi*k*(t.l.M*difZ t.l.C q (G *ᵥ v)) := by
    unfold release Lamp.χ
    simp only [← smul_eq_mul]
    rw [j.difZ_sub (HolAt.smul (.const _) (HolAt.smul (.const _) c)),
      (HolAt.smul (.const _) c).difZ_const_smul, c.difZ_const_smul]
  rw [r.freq, ← mul_assoc (t.mult G / _), mul_comm _ σ, mul_div, mul_div_mul_left _ _ r.sig.ne_zero,
    d, mul_sub, sub_right_comm]
  refine (e.mono (by linarith [t.db_pos])).sub ?_
  have b := r.into_back m
  have a := r.across b (by rwa [r.right m])
    (F:=G) 0 0
  have c0 : Price 0 (G 0 0) := by
    change Price _ (g.A - g.tc.ratio * G 0 0) at a
    zprice [a, r.A, r.ratio, t.db_pos]
  have s := (r.lamp.slope (m.1.high (by eprice [t.y.pos])) m.1 tr n).mono
    (show 0 ≤ _ by rw [le_min_iff]; eprice [t.y.pos])
  have dc : Price 0 (difZ t.l.C q (G *ᵥ v)) := by zprice [c0, s, n 0, n 3, r.k]
  have c11 := r.column11 b (F:=G) (by rwa [r.right m])
  have y : Price 0 (t.mult G) := by
    unfold mult; zprice [r.toLens.pitch, r.PU, c11, t.db_pos]
  zprice [y, dc, r.shift, r.ax_low r.toLens r.low, r.M_price, t.db_pos]

/-- Information at a point `q` (possibly on another sheet) where the front
reads the release in one patch. -/
structure ReadsAt (t : Theater) (g : Glass) (f : Phase) (σ k : K) (F : Front) (z q : K4)
    : Prop where
  patch : z ∈ Glass.patch
  metric : t.b.gPocket q = t.b.gPocket (g.port z)
  slope (v) : difZ (F.phase t.chance 0) q v = σ*difZ (t.release g f k) (g.port z) v

theorem heading_at (s : ReadsAt t g f σ k F z q)
    {G} (tr : Lamp.Triad (t.b.gPocket q) G) {v} (n : Price 0 v) :
    Price (0.3*t.db)
      (t.mult G/F.freq * difZ (F.phase t.chance 0) q (G *ᵥ v) - (v 0-v 3)) := by
  rw [s.slope]
  rw [s.metric] at tr
  exact r.heading (r.into s.patch) tr n

omit r in
private theorem χ_jet (h : t.Lens g) (a : z ∈ Glass.patch)
    {w} (nw : Price 0 w) :
    Price (-2.5*t.db) (difZ t.l.χ (g.port z) (T.Glide.jac g.port z *ᵥ w)) := by
  have c := (h.χ_hol (g.port z)).at_disc (by simp : g.port z ∈ disc _ (g.port z))
  let X := t.l.χ ∘ g.port
  have b := c.comp (h.holAt_port a)
  have f : Hol X (disc 0 z) := h.hol_clock.mono (Lens.ball_patch a)
  have hp {y} (hy : y ∈ disc 0 z) : Price (-2.5*t.db) (X y-X z) := by
    have s := h.lamp.shift ((h.into a).1.high (by eprice [t.y.pos])) _
      ((h.drift_fiber a le_rfl hy).mono (by eprice [t.y.pos]))
    unfold X
    rw [Function.comp_apply, Function.comp_apply, Lamp.χ, Lamp.χ, ← mul_sub]
    zprice [s, h.M_price, t.db_pos]
  have j := (f.sub (.const (X z))).price_difZ_disc (fun _ e => hp e)
    (by simp : z ∈ disc 0 z) nw
  simp only [X, Function.comp_apply] at j
  rw [b.difZ_sub (.const _), c.difZ_comp, difZ_const, sub_zero, add_zero, sub_zero] at j
  · rwa [jac_mulVec (h.holAt_port a)]
  exact h.holAt_port a

theorem cone_dot (s : ReadsAt t g f σ k F z q) (v : K4) :
    F.cone t.chance q ⬝ᵥ v =
      (σ / F.tempo t.chance) * difZ (t.release g f k) (g.port z) v := by
  have b := (r.hol_release (r.into s.patch) f k).at_disc
    (by simp : g.port z ∈ disc _ (g.port z))
  have e : v = ∑ i, v i • Pi.single i 1 := by
    simp_rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [Finset.univ_sum_single]
  conv_rhs => rw [e, b.difZ_dir_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Front.cone, s.slope, b.difZ_dir_smul, smul_eq_mul]
  ring

/-- Reading in normalized Penrose units. -/
@[expose] def hat (t : Theater) (g : Glass) (f : Phase) (σ : K) (F : Front) (z q : K4) : K4 :=
  (F.tempo t.chance / (σ * (2*K.pi*f.energy))) •
    ((T.Glide.jac g.port z)ᵀ *ᵥ F.cone t.chance q)

theorem hat_dot (s : ReadsAt t g f σ k F z q) (w : K4) :
    f.energy*((hat t g f σ F z q - f.normalized z) ⬝ᵥ w) =
      - k * difZ t.l.χ (g.port z) (T.Glide.jac g.port z *ᵥ w) := by
  have b := r.holAt_active (r.into s.patch) f
  have c := (r.χ_hol _).at_disc
    (by simp : g.port z ∈ disc _ (g.port z))
  rw [sub_dotProduct, hat, smul_dotProduct, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
    r.cone_dot s]
  unfold release
  rw [b.difZ_sub (HolAt.mul (.const _) c),
    r.once s.patch, (HolAt.const _).difZ_mul c, difZ_const, zero_mul, zero_add,
    Phase.normalized, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  field_simp [r.tempo_pos.ne', r.sig.ne_zero, r.energy, K.pi_pos.ne']
  ring

theorem hat_error (s : ReadsAt t g f σ k F z q) :
    Price (-2.5*t.db) (f.energy • (hat t g f σ F z q - f.normalized z)) := by
  intro i
  have d := r.hat_dot s (Pi.single i 1)
  rw [dotProduct_single, mul_one] at d
  rw [Pi.smul_apply, smul_eq_mul, d]
  apply Price.mono (Price.mul r.shift.neg (χ_jet r.toLens s.patch _))
  · simp
  · intro j; simp only [Pi.single_apply]; split <;> zprice []

theorem hat_close (s : ReadsAt t g f σ k F z q) :
    Price (Stage.newFee t.y) (hat t g f σ F z q - f.normalized z) := by
  unfold Stage.newFee
  have p : Price (10*t.db) f.energy⁻¹ := by zprice [r.low]
  have a := p.smul (r.hat_error s)
  rw [smul_smul, inv_mul_cancel₀ r.energy, one_smul] at a
  exact a.mono (by linarith [t.db_pos])

theorem hat_price (s : ReadsAt t g f σ k F z q) :
    Price 0 (hat t g f σ F z q) := by
  rw [← sub_add_cancel (hat t g f σ F z q) (f.normalized z)]
  exact ((r.hat_close s).mono (by unfold Stage.newFee; linarith [t.db_pos])).add
    (r.bounded _ s.patch)

omit r [ArcTheory] [Request] [Design] [Forecast] in
theorem dot_price {v w : K4} {p q : ℝ} (a : Price p v) (b : Price q w) :
    Price (p+q) (v ⬝ᵥ w) :=
  Price.sum fun i _ => (a i).mul (b i)

/-- Vector in Penrose coordinates. -/
@[expose] def dir (t : Theater) (g : Glass) (f : Phase) (σ : K) (F : Front) (z q : K4) : K4 :=
  t.co g z *ᵥ hat t g f σ F z q

/-- Factor converting to pocket-coordinate angular velocity units. -/
@[expose] def unitY (t : Theater) (g : Glass) (f : Phase) (σ : K) (F : Front) :=
  (ratio₀ t f F σ * g.tc.ratio ^ 2)⁻¹

omit [ArcTheory] in
theorem vector (s : ReadsAt t g f σ k F z q) :
    F.vector t.chance q =
      (unitY t g f σ F / t.unit) • (T.Glide.jac g.port z *ᵥ dir t g f σ F z q) := by
  rw [Front.vector, s.metric, r.pocket_inv s.patch, Matrix.smul_mulVec, dir, hat,
    Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [mul_assoc (T.Glide.jac g.port z)]
  congr 1
  unfold unitY ratio₀
  field_simp [r.tempo_pos.ne', r.sig.ne_zero, r.energy, K.pi_pos.ne',
    r.Dpos.ne', r.ratio.ne_zero]

omit [ArcTheory] in
theorem defect (s : ReadsAt t g f σ k F z q) :
    F.tempo t.chance * (F.cone t.chance q ⬝ᵥ F.vector t.chance q) =
      (unitY t g f σ F / t.unit * (σ*(2*K.pi))) *
        (f.energy * (hat t g f σ F z q ⬝ᵥ dir t g f σ F z q)) := by
  rw [r.vector s, dotProduct_smul, hat, smul_dotProduct,
    Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, smul_eq_mul, smul_eq_mul]
  field_simp [r.sig.ne_zero, r.energy, K.pi_pos.ne']

omit [ArcTheory] in
theorem y_exact : ExactPrice 0 (unitY t g f σ F) := by
  unfold unitY
  zprice [r.ratio_price, r.ratio]

omit [ArcTheory] in
theorem y_pos : 0.95 < unitY t g f σ F := by
  have a : |g.A - 1| ≤ 1/100 := r.diag 0
  unfold unitY
  have b : ratio₀ t f F σ ≤ 1.02 := by
    have ba : (0.99:K) ≤ g.A := by kgrow [a]
    have m : g.A * ratio₀ t f F σ - 1 ≤ 0.001 := by kgrow [r.tilt, t.db_pos]
    linarith only [m, mul_le_mul_of_nonneg_right ba r.ratio_pos.le]
  have n : |g.tc.ratio| ≤ 1.001 := by kgrow [r.fair.ratio]
  have n' : g.tc.ratio^2 ≤ 1.001^2 := sq_le_sq.mpr (n.trans (le_abs_self _))
  rw [lt_inv_comm₀ (by norm_num) (mul_pos r.ratio_pos
    (sq_pos_of_ne_zero r.ratio.ne_zero))]
  exact lt_of_le_of_lt
    (mul_le_mul b n' (sq_nonneg _) (by norm_num)) (by norm_num)

variable (s : ReadsAt t g f σ k F z q)
variable {vz vx : K} (pl : f.Plane t.b t.l g (Stage.newFee t.y) vz vx)
variable (co : Price (0.19*t.db) (t.co g z - Stage.flat))
include s pl co

theorem defect_price :
    Price (-0.001*t.ω) (F.tempo t.chance * (F.cone t.chance q ⬝ᵥ F.vector t.chance q)) := by
  rw [r.defect s, dir]
  let h := hat t g f σ F z q
  let m := f.normalized z
  have g0 := co_price co
  have eq :
      f.energy * (h ⬝ᵥ (t.co g z *ᵥ h)) =
      ((f.energy • (h-m)) ⬝ᵥ (t.co g z *ᵥ h)) +
        (m ⬝ᵥ (t.co g z *ᵥ (f.energy • (h-m)))) +
          f.energy * (m ⬝ᵥ (t.co g z *ᵥ m)) := by
    rw [smul_dotProduct, sub_dotProduct, Matrix.mulVec_smul, dotProduct_smul,
      Matrix.mulVec_sub, dotProduct_sub, smul_eq_mul, smul_eq_mul]
    ring
  have p : Price (-t.db) (unitY t g f σ F / t.unit * (σ*(2*K.pi))) := by
    zprice [r.y_exact, r.sig, r.dilation]
  rw [eq]
  have u : -0.001*t.ω ≤ -t.db + -2.5*t.db := by eprice [t.y.pos]
  refine (p.mul ?_).mono u
  refine (Price.add (Price.add ?_ ?_) ((pl.defect _ s.patch).mono
    (by unfold Stage.newFee; linarith [t.db_pos])))
  · exact (dot_price (r.hat_error s) (g0.mulVec (r.hat_price s))).mono (by linarith)
  · exact (dot_price (r.bounded _ s.patch) (g0.mulVec (r.hat_error s))).mono (by linarith)

theorem approx :
    Price (Stage.newFee t.y)
      (dir t g f σ F z q - Stage.flat *ᵥ ![1, -vz, -vx, (vz^2+vx^2)/2]) := by
  unfold dir
  rw [← sub_add_sub_cancel _ (Stage.flat *ᵥ hat _ _ _ _ _ _ _),
    ← Matrix.sub_mulVec, ← Matrix.mulVec_sub]
  refine ((co.mulVec (r.hat_price s)).mono
    (by unfold Stage.newFee; linarith [t.db_pos])).add
      ((flat_price.mulVec ?_).mono (zero_add (Stage.newFee t.y)).symm.le)
  rw [← sub_add_sub_cancel _ (f.normalized z)]
  exact (r.hat_close s).add (pl.close _ s.patch)

theorem ray (d : ExactPrice 0 (g.α*vx-2*g.κ*z 3)) :
    F.RayAt t.chance q := by
  let w := dir t g f σ F z q
  have nw : Price 0 w := zero_add (0:ℝ) ▸ (co_price co).mulVec (r.hat_price s)
  set J := T.Glide.jac g.port z
  have ap := r.approx s pl co
  rw [Stage.flat_on] at ap
  have ex : Price (Stage.newFee t.y) (w 2 - -vx) := ap 2
  have ey : Price (Stage.newFee t.y) (w 3 - -1) := ap 3
  have p : 0 < Stage.newFee t.y := mul_pos (by norm_num) t.db_pos
  refine ⟨?_, ?_, r.defect_price s pl co⟩
  · have e : High 0 (g.α*w 2 - 2*g.κ*z 3*w 3 - -(g.α*vx-2*g.κ*z 3)) := by
      have a : Price 0 g.κ := by kgrow [r.κ_bound]
      have b : Price 0 g.α := (r.diag_price _).price
      rw [show _ - -(g.α*vx-2*g.κ*z 3) = g.α*(w 2 - -vx) - 2*g.κ*z 3*(w 3 - -1) by ring]
      zprice [a, b, s.patch.2, ex, ey, p]
    have v : ExactPrice 0 (g.α*w 2 - 2*g.κ*z 3*w 3) := by zprice [d, e]
    have j : ExactPrice (2*t.db) ((J *ᵥ w) 2) := by
      have dx : High 0 ((J *ᵥ w) 2/t.unit^2 - (g.α*w 2-2*g.κ*z 3*w 3)) :=
        (r.depth_dot s.patch nw).high (by linarith [t.db_pos])
      zprice [dx, v, r.dilation]
    rw [r.vector s, Pi.smul_apply, smul_eq_mul]
    change ExactPrice t.db (_ * (J *ᵥ w) 2)
    zprice [j, r.y_exact, r.dilation]
  · have e : High 0 ((J *ᵥ w) 3/t.unit - -g.β) := by
      rw [← sub_add_sub_cancel _ (g.β*w 3)]
      refine ((r.angle_dot s.patch nw).high (by linarith [t.db_pos])).add ?_
      rw [show g.β*w 3 - -g.β = g.β*(w 3 - -1) by ring]
      zprice [r.β, ey, p]
    have j : (J *ᵥ w) 3/t.unit ≤ -0.96 := by kgrow [r.β_bound, e]
    rw [r.vector s, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left j
      (le_trans (by norm_num) r.y_pos.le)).trans_lt (by linarith only [r.y_pos])

end Releasing

open Filter

omit [Request] [Design] [Forecast] in
theorem metric_deck [ArcTheory] {b : Ann K} {w}
    (h : b.Regular w) (a : q ∈ b.pocketBand) {u} (v : Turn u) :
    b.gPocket (q + Pi.single 3 (b.a*u)) = b.gPocket q := by
  let i : K4 := Pi.single 3 (b.a*u)
  let j : K4 := Pi.single 3 u
  have d : Deck j := by simp [Deck, j, v]; simp [Turn]
  have e (q) : b.pocket (q+i) = b.pocket q + j := by
    ext k; fin_cases k <;> simp [Ann.pocket, i, j]
    rw [add_div, mul_div_cancel_left₀ _ h.a.pos.ne']
  have p (q) : HolAt b.pocket q := by
    unfold Ann.pocket Ann.atDepth
    simp only [div_eq_mul_inv]
    refine Hol.at_disc (r:=0) (x:=q) ?_ (by simp)
    zmove
  have jac : T.Glide.jac b.pocket (q+i) = T.Glide.jac b.pocket q := by
    apply Matrix.ext_of_mulVec_single
    intro k
    rw [jac_mulVec (p _), jac_mulVec (p _)]
    let f : K4 → K4 := fun x => x+i
    have s : HolAt f q := HolAt.id.add (.const _)
    have x := (p _).difZ_comp s (Pi.single k 1)
    rw [show difZ f q _ = _ from (HasDifZ.id.add (.const _)).difZ, add_zero,
      show (fun x => b.pocket (f x)) = _ from funext e,
      (p _).difZ_add (.const _), difZ_const, add_zero] at x
    exact x.symm
  rw [Ann.gPocket, Ann.gPocket, T.Glide.pull, T.Glide.pull,
    jac, e, h.g_deck (show b.pocket q ∈ b.band from a) d]

theorem Lens.deck [ArcTheory] (h : t.Lens g)
    (m : q ∈ Glass.window t.db g.y) {u} (v : Turn u) {F : Front} {σ k}
    (e : (fun x => F.phase t.chance 0 (x + Pi.single 3 (t.b.a*u)))
      =ᶠ[nhdsZ q] (fun x => σ*t.release g f k x)) :
    Releasing.ReadsAt t g f σ k F (g.back q) (q+Pi.single 3 (t.b.a*u)) := by
  refine ⟨h.into_back m, ?_, ?_⟩
  · rw [h.right m]
    exact metric_deck h.valid.regular (h.band m) v
  rw [h.right m]
  intro w
  have p := (h.hol_release m f k).at_disc (by simp : q ∈ disc _ q)
  have a : HasDifZ (fun x => F.phase t.chance 0 (x + Pi.single 3 (t.b.a*u))) q w
      (σ*difZ (t.release g f k) q w) := by
    apply HasDifZ.congr _ e.symm
    simpa using (HasDifZ.const σ).mul (p.hasDifZ w)
  apply HasDifZ.difZ
  simpa only [HasDifZ, add_right_comm q (Pi.single 3 (t.b.a*u) : K4)] using a

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Theater
