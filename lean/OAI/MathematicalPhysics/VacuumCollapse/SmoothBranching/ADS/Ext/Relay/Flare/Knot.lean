module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenHealthy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Glass.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Act.Verdict
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveRelief
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisBlind

/-!
# Clearance at a focus

As in ADS breact, *Incidence and the restoration of the optical
comparison*, we use cutoffs in the optical nonstationarity
calculation. We check when the angular screen is fully open.
Besides clearance at directions to be restored, we also need
clearance at a reference angle at lit poses (compare ADS bchirp,
*Angular control by complementary groups*): here the conjugate
knot with respect to `dt`.

* `beacon`: bundle some properties after screening (the Glass
  recipe), in one snapshot.
* `Flash.white`: a speed test for clearance as a germ.
* `Flash.focus`: clearance for the hard/mask screen at that knot.
  Assume a good metric (`Wholesome`) and a velocity test on the
  core, including sibling collinearity on overlaps.

We include the estimate comparing core with posed velocity
(being on the same wing is not quite the same as having the
same velocity; and the hard/mask screen accounts for both
wings even at a pose for just one).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Flare

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Stave DSL Pen.Glass Set Filter
open scoped Matrix

variable [Zoom]

/-! ## White as a germ -/

/-- One snapshot after screening. -/
structure Flash (r : Gear) (τ : K) (g : K4 → Wing.M4)
    (s : Stave K) (band : K4 → K) (f : Pen.Glass K) : Prop where
  rich : s.Rich r g
  angle : Angle r τ g s band f
  soft {i x} : 1/16 ≤ Gate s i x →
    0 < band x ∧ Low r.b (band x) ∧
    ContAtZ band x ∧ ContAtZ (Pen.Glass.V τ g s i) x

theorem bright {t : K} (h : 1/16 ≤ t) : Bright t :=
  Bright.milli ((show (1 : K)/1000 ≤ 1/16 by norm_num).trans h)

theorem beacon [ArcTheory] [Pen.Glass.Theory] [Stave.Theory]
    {ρ : Type} [Finite ρ] {r τ} {g : (ρ → K) → K4 → Wing.M4} {s band}
    (h : Guard r τ g s band) (v) :
    Flash r τ (g v) (s v) (band v) (make τ (g v) (s v) (band v)) where
  rich := h.quality.rich v
  angle := Pen.Glass.Theory.angle h v
  soft {i x} a := by
    obtain ⟨p, _, l, b⟩ := h.band.ready v x i a
    have hb : ContAtZ (Function.uncurry band) (v, x) := HolAt.contAtZ ⟨_, b⟩
    have hv : ContAtZ (fun z => Pen.Glass.V τ (g z.1) (s z.1) i z.2) (v, x) :=
      HolAt.contAtZ ⟨_, (Pen.Glass.Theory.V_hol h.quality h.pitch v x i (bright a)).2⟩
    have c : ContAtZ (fun y => (v, y)) x :=
      contAtZ_iff_limZ.mpr ((LimZ.const v).pair .id)
    exact ⟨p, l, hb.comp c, hv.comp c⟩

namespace Flash

variable {r : Gear} {τ : K} {g : K4 → Wing.M4} {s : Stave K}
  {band : K4 → K} {f : Pen.Glass K}

section
variable {ι : Type} {l : Filter ι}

private theorem remains_lt {u v : ι → K} {x y} (a : LimZ l u x) (b : LimZ l v y)
    (h : x < y) : ∀ᶠ i in l, u i < v i := by
  obtain ⟨p, hp⟩ := exists_low (sub_pos.mpr h).ne'
  filter_upwards [(b.sub a).high p] with i hi
  have t := (abs_lt.mp (hi.abs_lt hp)).1
  rw [abs_of_pos (sub_pos.mpr h)] at t
  exact sub_pos.mp (by simpa only [neg_add_cancel] using lt_sub_iff_add_lt.mp t)

private theorem square {u : ι → K} {x} (a : LimZ l u x) : LimZ l (fun i => u i ^ 2) (x^2) := by
  simp only [sq]; exact a.mul a

private theorem dot {u v : ι → K4} {x y} (a : LimZ l u x) (b : LimZ l v y) :
    LimZ l (fun i => u i ⬝ᵥ v i) (x ⬝ᵥ y) := by
  unfold dotProduct
  exact LimZ.sum (fun i _ => (a.apply i).mul (b.apply i))

private theorem remains_clear {w : ι → K} {q u : ι → K4} {b p v}
    (hw : LimZ l w b) (hq : LimZ l q p) (hu : LimZ l u v)
    (bp : 0 < b) (ne : p ≠ 0)
    (margin : 100 * b ^ 2 * (p ⬝ᵥ p) ≤ (p ⬝ᵥ v) ^ 2) :
    ∀ᶠ i in l, 4 * w i ^ 2 * (q i ⬝ᵥ q i) < (q i ⬝ᵥ u i) ^ 2 := by
  have d : 0 < p ⬝ᵥ p := lt_of_le_of_ne
    (Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))
    (Ne.symm (mt dotProduct_self_eq_zero.mp ne))
  have m : 4 * b ^ 2 * (p ⬝ᵥ p) < 100 * b ^ 2 * (p ⬝ᵥ p) :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by norm_num) (pow_pos bp _)) d
  exact remains_lt (((LimZ.const (4 : K)).mul (square hw)).mul (dot hq hq))
    (square (dot hq hu)) (m.trans_le margin)

end

/-- From a speed test with margin to clearance of the angular
screen as a germ in phase space. -/
theorem white [ArcTheory] (h : Flash r τ g s band f) {x p : K4}
    (hp : Low r.b p) {i}
    (pass : ∀ j, like i j → 1/16 ≤ Gate s j x →
      100 * band x ^ 2 * (p ⬝ᵥ p) ≤ speed τ g s j x p ^ 2) :
    Act.White (f.χ i) (x, p) := by
  have a : LimZ (nhdsZ (x, p)) Prod.fst x := LimZ.id.fst
  have b : LimZ (nhdsZ (x, p)) Prod.snd p := LimZ.id.snd
  have e : ∀ᶠ z in nhdsZ (x, p), ∀ j, like i j → 1/8 < Gate s j z.1 →
      4 * band z.1 ^ 2 * (z.2 ⬝ᵥ z.2) ≤ speed τ g s j z.1 z.2 ^ 2 := by
    refine eventually_all.mpr fun j => ?_
    by_cases l : like i j
    · by_cases t : 1/16 ≤ Gate s j x
      · obtain ⟨bp, _, bc, vc⟩ := h.soft t
        exact (remains_clear (a.cont bc) b (a.cont vc) bp hp.ne_zero (pass j l t)).mono
          fun _ hin _ _ => hin.le
      · have c : UniformZ r.b (Gate s j) := by
          cases j with
          | none => exact h.rich.flag
          | some e => exact (h.rich.pen e).smooth.chart_pad
        have k : ContAtZ (Gate s j) x := HolAt.contAtZ ⟨_, c.hol x⟩
        exact (remains_lt (a.cont k) (LimZ.const (1/8)) ((lt_of_not_ge t).trans (by norm_num))).mono
          (fun _ hn _ hf => False.elim (not_lt_of_ge hn.le hf))
    · exact .of_forall fun _ hl => False.elim (l hl)
  apply mem_nhdsZ.mp
  exact ((b.eventually_low hp).and e).mono fun ⟨_, _⟩ h' =>
    h.angle.clear _ _ _ h'.1 h'.2

end Flash

/-! ## The knot has ordinary size

Suppose the metric is wholesome. The conjugate knot based on `dt`
has time component (after sharpening) *equal* to the inverse
metric entry at time-time, so is nonnegligible. And by nullness
plus spatial coercivity it is not too big, quantitatively.
-/

namespace KnotEstimate
open Act (dt)

theorem dt_dot (q : K4) : dt ⬝ᵥ q = q 0 := by rw [dt, single_dotProduct, one_mul]

theorem dt_sharp (m : Wing.M4) : (m⁻¹ *ᵥ dt) 0 = m⁻¹ 0 0 := by
  rw [dt, Matrix.mulVec_single_one]; rfl

theorem time {k : KnotFrame} {b} (h : k.Valid b) (d : k.d = dt) :
    (k.m⁻¹ *ᵥ k.send 0) 0 = k.m⁻¹ 0 0 := by
  have ne := h.legible.low.ne_zero
  rw [h.send_zero, d, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    KnotFrame.flat, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ h.legible.m_det.isUnit, Matrix.one_mulVec,
    Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    KnotFrame.quad, KnotFrame.sharp, dt_dot, dt_sharp]
  rw [d] at ne
  have c : k.plus 0 = - k.amp dt := by rw [KnotFrame.amp, dt_dot, neg_neg]
  rw [c, mul_neg, div_mul_cancel₀ _ ne, two_mul, add_neg_cancel_right]

private theorem flip {m : Wing.M4} (s : m.IsSymm) (q : K4) :
    q ⬝ᵥ m⁻¹ *ᵥ dt = (m⁻¹ *ᵥ q) 0 := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, s.inv.eq, dotProduct_comm, dt_dot]

private theorem reduce {m : Wing.M4} {q : K4} (s : m.IsSymm)
    (h : q ⬝ᵥ m⁻¹ *ᵥ q = 0) (t : (m⁻¹ *ᵥ q) 0 = m⁻¹ 0 0) :
    quadForm m (Fin.cons 0 (Fin.tail q)) = -m⁻¹ 0 0 * (2 * q 0 - q 0 ^ 2) := by
  have c : (Fin.cons 0 (Fin.tail q) : K4) = q - q 0 • dt := by
    ext i; cases i using Fin.cases <;> simp [Fin.tail, dt]
  rw [c, quadForm, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct,
    dotProduct_sub, h, dotProduct_smul, flip s q, smul_dotProduct,
    dotProduct_sub, dotProduct_smul, dt_dot, dt_dot, dt_sharp, t]
  simp only [smul_eq_mul]
  ring

omit [Zoom] in
private theorem absorb {A : Type} [Field A] [LinearOrder A] [IsStrictOrderedRing A]
    {u x p : A} (p₀ : 0 ≤ p) (lo : 1e-7 ≤ u) (hi : u ≤ (1e-7)⁻¹)
    (e : 1e-7 * p ≤ u * (2 * x - x ^ 2)) :
    x*x + p ≤ 10^15 := by
  have u₀ : 0 ≤ u := le_trans (by norm_num) lo
  linarith only [p₀, hi, e, mul_nonneg u₀ (sq_nonneg (x - 2)),
    mul_le_mul_of_nonneg_right lo (sq_nonneg x)]

theorem size {m : Wing.M4} {q : K4} (w : Wholesome 1e-7 m)
    (h : q ⬝ᵥ m⁻¹ *ᵥ q = 0) (t : (m⁻¹ *ᵥ q) 0 = m⁻¹ 0 0) :
    q ⬝ᵥ q ≤ 10^15 := by
  have e := w.spatial (Fin.tail q)
  rw [reduce w.symm h t] at e
  rw [dotProduct, Fin.sum_univ_succ]
  exact absorb (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    (le_neg.mpr w.time)
    ((neg_le_abs _).trans (w.inv_size 0 0)) e

theorem cheap {q : K4} (h : q ⬝ᵥ q ≤ 10^15) : Price 0 q := by
  intro i
  have s : q i * q i ≤ q ⬝ᵥ q :=
    Finset.single_le_sum (f := fun j => q j * q j)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  have p : Price 0 ((10 : K)^8) := by
    simpa only [mul_zero] using (Price.ofNat 10 (A := K)).pow 8
  refine p.of_abs_le (sq_le_sq.mp ?_)
  rw [sq]
  exact (s.trans h).trans (by norm_num)

theorem v_high {u v : K4} {b} (a : Price 0 u) (c : High b v) :
    High b (u ⬝ᵥ v) :=
  High.sum fun i _ => (zero_add b) ▸ (a.apply i).mul_high (c.apply i)

theorem low {m : Wing.M4} {q : K4} (w : Wholesome 1e-7 m)
    (t : (m⁻¹ *ᵥ q) 0 = m⁻¹ 0 0) : Low 0 q := by
  have d : Bright (-m⁻¹ 0 0) :=
    ⟨1e-7, by norm_num, by rw [Act.map_ofScientific]; exact le_neg.mpr w.time⟩
  have p : Price 0 (m⁻¹ 0) := by
    intro i
    have p₀ : Price 0 ((10 : K)^7) := by
      simpa only [mul_zero] using (Price.ofNat 10 (A := K)).pow 7
    exact p₀.of_abs_le ((w.inv_size 0 i).trans (by norm_num))
  intro h
  apply low_neg_iff.mp d.low
  rw [← t]; exact v_high p h

/-- Both quantitative and valuation bounds. -/
theorem knot_size {k : KnotFrame} {b} (h : k.Valid b)
    (w : Wholesome 1e-7 k.m) (d : k.d = dt) :
    k.send 0 ⬝ᵥ k.send 0 ≤ 10^15 ∧ ExactPrice 0 (k.send 0) := by
  have t := time h d
  have e := size w (h.quad_send 0) t
  exact ⟨e, cheap e, low w t⟩

theorem dt_price : Price 0 dt := by
  intro i
  rw [dt, Pi.single_apply]
  split
  · exact .one
  · exact .zero

/-- At the conjugate knot the speed dominates the velocity's time
component, even if we know only a high accuracy match with the
negative ruling. -/
theorem speed_knot {k : KnotFrame} {b} (h : k.Valid b) (d : k.d = dt)
    (p : Price 0 (k.send 0)) {v : K4} (close : High b (k.plus + v)) (l : Low b (v 0)) :
    |v 0| ≤ |k.send 0 ⬝ᵥ v| := by
  have a : ((2 : K) • dt - k.send 0) ⬝ᵥ k.plus = 0 := by
    have e := h.amp_send 0
    rw [KnotFrame.rho, d, KnotFrame.amp, KnotFrame.amp, mul_neg, neg_inj] at e
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, e, sub_self]
  have p' : Price 0 ((2 : K) • dt) := by
    simpa only [add_zero] using (Price.ofNat 2 (A := K)).smul dt_price
  have z := v_high (p'.sub p) close
  rw [dotProduct_add, a, zero_add, sub_dotProduct, smul_dotProduct, dt_dot, smul_eq_mul] at z
  have t := abs_add_le (2*v 0 - k.send 0 ⬝ᵥ v) (k.send 0 ⬝ᵥ v)
  rw [sub_add_cancel, abs_mul, abs_of_pos (zero_lt_two' K)] at t
  linarith only [z.abs_lt l, t]

end KnotEstimate

/-! ## Ruling comparison -/

namespace Compare

variable {r : Gear} {g : K4 → Wing.M4} {w : Wing K} {a : Coord K}

theorem jac_zero (h : w.Diagram r) :
    (w.jac 0 a).col 3 = difZ w.chart.pos a (0, 1) := by
  have u : Wing.unit 3 = (0, 1) := by
    unfold Wing.unit
    refine Prod.ext ?_ (by simp)
    funext i; change (if i.castSucc = 3 then (1 : K) else 0) = 0
    exact ite_eq_right (Fin.castSucc_ne_last i)
  change difZ (fun p => w.hit p.1 p.2) (0, a) (w.direction a 3) = _
  rw [Wing.direction, u, difZ_dir_zero]
  refine difZ_congr_line (.of_forall fun t => ?_)
  change w.hit (0 + t • 0) (a + _) = _
  rw [smul_zero, add_zero, Wing.hit, h.enter_zero]
  rfl

private theorem fix_first {f : K → Coord K → Wing.M4} {D : Set K} {D' : Set (Coord K)}
    (h : Hol (Function.uncurry f) (D ×ˢ D')) {x} (hx : x ∈ D) : Hol (f x) D' :=
  h.comp ((Hol.const x).pair (Hol.id (U := D'))) fun _ hy => ⟨hx, hy⟩

private theorem jac_hol (h : w.Rich r g) : Hol (w.jac 0) (disc r.b a) :=
  fix_first (h.smooth.jac.hol 0 a) mem_disc_self

omit [Zoom] in
private theorem sep {b p : ℝ} (h : 0 ≤ b) (e : 10^6*b < p) :
    b < p - b ∧ b < -b + (p - b) - b := by
  constructor <;> linarith only [h, e]

theorem jac_gap [ArcTheory] (h : w.Rich r g) (ha : w.Lit a) {z}
    (hz : z ∈ r.band (-1) 1) :
    High r.b (w.jac z a - w.jac 0 (w.enter z a)) := by
  have v := h.valid
  obtain ⟨c, d⟩ := sep (v.η_nonneg.trans v.η_le) v.lt_pitch
  have p : (0 : K) ∈ r.portal := by
    rw [Gear.portal]; split
    · exact ⟨neg_nonpos.mpr v.port_pos.le, v.port_pos.le⟩
    · trivial
  have i : Price (r.pitch-r.b) (w.enter z a - a) := by
    simpa only [Wing.enter, add_sub_cancel_left] using h.diagram.skew z a
  have t : ∀ b ∈ disc r.b a, Price (-r.b) (w.jac 0 b) :=
    fun _ hb => (h.pose p (h.lit_disc ha hb)).jac
  have e := ((jac_hol h).price_sub_disc t (mem_disc.mpr (i.high c)) mem_disc_self i).high d
  simpa only [sub_sub_sub_cancel_right] using ((h.posed hz ha).jac_small.high c).sub e

variable {s : Stave K} {e : Bool}

/-- The core ruling at the pose's spacetime point nearly matches
that of the posed frame (`V` has the negative sign). -/
theorem match_velocity [ArcTheory] (h : (s.wing e).Rich r g)
    (τ : K) (ha : (s.wing e).Lit a) {z} (hz : z ∈ r.band (-1) 1) :
    High r.b (((s.wing e).poseFrame g Act.dt z a).plus +
      Pen.Glass.V τ g s (some e) ((s.wing e).hit z a)) := by
  rw [Wing.hit, V_pos h.chart ((h.lit_enter z a).mpr ha).pos,
    ← jac_zero h.diagram]
  apply high_pi_iff.mpr
  intro i
  change High _ ((s.wing e).frame 0 z a i 3 + -_)
  rw [(h.posed hz ha).frame_last, ← sub_eq_add_neg]
  exact ((jac_gap h ha hz).apply i).apply 3

end Compare

/-! ## A clearance criterion -/

namespace Flash
open KnotEstimate Act

variable {r : Gear} {τ : K} {g : K4 → Wing.M4} {s : Stave K}
  {band : K4 → K} {f : Pen.Glass K} {z : K} {a : Coord K}

private theorem legible {e} (h : (s.wing e).Rich r g)
    (p : (s.wing e).Posed r g z a)
    (l : Low r.b (((s.wing e).poseFrame g dt z a).amp dt)) :
    ((s.wing e).poseFrame g dt z a).Legible r.b := by
  have v := h.valid
  have b := v.η_nonneg.trans v.η_le
  exact {
    price := dt_price.mono (neg_nonpos.mpr b)
    low := l
    nonneg := b
    symm := h.nominal.symm _
    rosen := p.rosen
    m_det := (h.nominal.det_neg _).ne
    F_det := p.frame_low.ne_zero
    m := h.nominal.price _
    m_inv := h.nominal.inv_price _
    F := p.frame.mono (by linarith only [b])
    F_inv := p.frame_inv.mono (by linarith only [b]) }

omit [Zoom] in
private theorem margin {A : Type} [Field A] [LinearOrder A] [IsStrictOrderedRing A]
    {x y p : A} (x₀ : 0 < x) (m : 10^10 * x ≤ |y|) (hp : p ≤ 10^15) :
    100 * x ^ 2 * p ≤ y ^ 2 := calc
  _ ≤ 100 * x ^ 2 * 10^15 := by gcongr
  _ ≤ (10^10 * x)^2 := by linarith only [sq_nonneg x]
  _ ≤ |y|^2 := by gcongr
  _ = _ := sq_abs _

private theorem pad {w : Wing K} (h : w.Rich r g) (z) (ha : 0 < w.canvas a) :
    1/16 ≤ w.chart.pad (w.hit z a) := by
  have b : Bright (1 - 1/16 : K) := .milli (by norm_num)
  have t := b.gt_high (h.canvas_pad ha z).neg
  linarith only [t]

private theorem amplitude {k : KnotFrame} {b} {v : K4}
    (close : High b (k.plus + v)) (l : Low b (v 0)) :
    Low b (k.amp dt) := by
  have c : High b (k.plus 0 + v 0) := close.apply 0
  rw [KnotFrame.amp, dt_dot]
  have t := l.sub c
  rw [sub_add_eq_sub_sub, sub_right_comm, sub_self, zero_sub] at t
  exact t

private theorem parallel {p v v' : K4} (h : ∃ c : K, v' = c • v)
    (a : |v 0| ≤ |p ⬝ᵥ v|) : |v' 0| ≤ |p ⬝ᵥ v'| := by
  obtain ⟨c, rfl⟩ := h
  rw [Pi.smul_apply, dotProduct_smul, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul]
  gcongr

/-- Clearance at all lit poses follows from the siblings' velocity
test on the core (collinearity and temporal margin over the
screening scale). -/
theorem focus [ArcTheory] [KnotFrame.Theory]
    (h : Flash r τ g s band f)
    (wh : ∀ x, Wholesome 1e-7 (g x))
    (time : ∀ e x, 1/16 ≤ Gate s (some e) x →
      10^10 * band x ≤ |Pen.Glass.V τ g s (some e) x 0|)
    (siblings : ∀ e e' x, 1/16 ≤ Gate s (some e) x → 1/16 ≤ Gate s (some e') x →
      ∃ c : K, Pen.Glass.V τ g s (some e') x = c • Pen.Glass.V τ g s (some e) x)
    {e} (ha : 0 < (s.wing e).canvas a) (hz : z ∈ r.band (-1) 1) :
    let k := (s.wing e).poseFrame g dt z a
    Low r.b (k.amp dt) ∧ ExactPrice 0 (k.send 0) ∧
      White f.χH ((s.wing e).hit z a, k.send 0) := by
  intro k
  have u := h.rich.pen e
  let x := (s.wing e).hit z a
  have gate : 1/16 ≤ Gate s (some e) x := pad u z ha
  have lit : (s.wing e).Lit a := by
    rw [Wing.Lit, u.aperture.light ha]
    exact bright_one
  have close := Compare.match_velocity u τ lit hz
  obtain ⟨bp, bl, _, _⟩ := h.soft gate
  have l : Low r.b (Pen.Glass.V τ g s (some e) x 0) :=
    bl.of_abs_le ((le_of_eq (abs_of_pos bp)).trans
      ((le_mul_of_one_le_left bp.le (by norm_num)).trans (time e x gate)))
  have a₀ : Low r.b (k.amp dt) := amplitude close l
  have hv : k.Valid r.b := KnotFrame.Theory.valid (legible u (u.posed hz lit) a₀)
  have ⟨size, p⟩ := knot_size hv (wh x) rfl
  refine ⟨a₀, p, h.white (p.low.mono hv.legible.nonneg) (i := some e) ?_⟩
  rintro (_|e') he gh
  · cases he.mpr rfl
  · exact margin bp ((time e' x gh).trans (parallel (siblings e e' x gate gh)
      (speed_knot hv rfl p.price close l))) size

end Flash

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Flare
