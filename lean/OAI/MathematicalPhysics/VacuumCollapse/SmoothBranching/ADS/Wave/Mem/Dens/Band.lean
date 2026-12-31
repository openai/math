module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Pour
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.MemDensPair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Tone.Cyl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLongitudeHol
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-!
# Latitude bands

Reflecting proof, ADS isynth. Passage to the sphere and through
iterations of the spherical Laplacian. Conversion to the bounds
used in angle synthesis.

* Placement and spherical regularity of wrap-compatible profiles.
* `Pour.lap`: stability under the scaled Laplacian, paying two
  vertical derivatives; `Run.laps` iterates. Here we exploit the
  preserved longitude bandwidth gain.
* `ground`, `Run.veil`, `curtain`: resulting profile estimates
  (given sharp marginal estimates from longitudinal analysis).
* `unmix` (with `Pour.wide`): wide summands.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped ZoomCalc.KGrow KArith
open ZoomCalc Ultra

variable [Zoom]

open Angle KS2

structure Gauge (p : ℝ) (ell : K) : Prop where
  high : High p ell
  nz : ell ≠ 0
  lo : 0 ≤ p

variable {p : ℝ} {ell : K} {f : Sheet} {ρ : KS2 → K}

theorem Gauge.high0 (g : Gauge p ell) : High 0 ell := g.high.mono g.lo

theorem Gauge.nz2 (g : Gauge p ell) : ell / 2 ≠ 0 := div_ne_zero g.nz two_ne_zero

theorem Gauge.low {y} (g : Gauge p ell) (h : Price 0 y) : High 0 (ell * y) := by
  kgrow [g.high0, h]

/-- Placement on the sphere. -/
def place (ell : K) (f : Sheet) (x : KS2) : K :=
  (ell/2)⁻¹ * f (x.val 2 / ell) (exists_longitude x).choose

theorem Warp.band_place (h : Warp p f) (g : Gauge p ell) : band (place ell f) ell = f := by
  funext y φ
  rw [band, place, mul_inv_cancel_left₀ g.nz2]
  generalize eq : longitude φ (ell*y) = x
  by_cases a : High 0 (ell*y)
  · have l := equator_abs_lt_one a
    have v : x.val 2 = ell*y := eq ▸ longitude_z φ l.le
    have e := (exists_longitude x).choose_spec
    generalize (exists_longitude x).choose = θ at e ⊢
    rw [v] at e
    obtain ⟨_, i, s⟩ := (longitude_eq_iff l).mp (e.trans eq.symm)
    rw [s, mul_comm _ (2*K.pi), h.periodic _ φ i, v, mul_div_cancel_left₀ _ g.nz]
  · have v : ¬ High 0 (x.val 2) := by rwa [← eq, high_longitude_z_iff]
    rw [h.off (y := y) (fun t => a (g.low t))]
    exact h.off (fun t => v (by simpa only [mul_div_cancel₀ _ g.nz] using g.low t)) _

theorem from_band (g : Gauge p ell) (x : KS2) {φ}
    (e : longitude φ (x.val 2) = x) :
    (ell/2)⁻¹ * band ρ ell (x.val 2 / ell) φ = ρ x := by
  rw [band, mul_div_cancel₀ _ g.nz, e, inv_mul_cancel_left₀ g.nz2]

theorem Warp.tall (h : Warp p (band ρ ell)) (g : Gauge p ell) {x : KS2}
    (a : ¬High 0 (x.val 2)) : ρ x = 0 := by
  obtain ⟨φ, e⟩ := exists_longitude x
  rw [← from_band (ρ := ρ) g x e, h.off, mul_zero]
  exact fun t => a (by simpa only [mul_div_cancel₀ _ g.nz] using g.low t)

theorem Warp.support (h : Warp p (band ρ ell)) (g : Gauge p ell) (x : KS2) (a : ρ x ≠ 0) :
    |x.val 2| ≤ 1/2 := by
  have hi : High 0 (x.val 2) := not_not.mp fun z => a (h.tall g z)
  have := equator_abs_lt_one (show High 0 (2 * x.val 2) by kgrow [hi])
  rw [abs_mul, abs_of_pos (by norm_num : (0:K)<2)] at this
  karith [this]

theorem lifts_band (g : Gauge p ell) (h : Lifts (Function.uncurry (band ρ ell))) :
    Lifts ρ := by
  let A := (KS2 × K) × K
  let B (a : A) := (ell/2)⁻¹ * band ρ ell (a.1.1.val 2 / ell) a.2
  let bad (a : A) := (longitude a.2 (a.1.1.val 2)).val ≠ a.1.1.val
  have v : Lifts (fun x : KS2 => x.val) :=
    ⟨fun x => x.val, fun _ _ _ => KSph.reads_iff.mp⟩
  have lon : Lifts (Function.uncurry longitude) :=
    ⟨Function.uncurry S2.longitude, fun _ _ _ t => t.fst.longitude t.snd⟩
  have l : Lifts B :=
    (LiftsOn.const _).mul
      (((((LiftsOn.id.fst.fst.post v).apply 2).div (.const ell) (fun _ _ => g.nz)).pair
        LiftsOn.id.snd).post h)
  have d : DetectOn Set.univ bad :=
    .ne (((LiftsOn.id.snd.pair ((LiftsOn.id.fst.fst.post v).apply 2)).post lon).post v)
      (LiftsOn.id.fst.fst.post v)
  have suff (R : K → K → Prop) (r : DetectOn Set.univ (fun a => R a.1.2 (B a))) :
      DetectOn (Set.univ ×ˢ Set.univ) (fun x => R x.2 (ρ x.1)) := by
    refine ((d.or r).mono (Set.subset_univ _)).forall_Icc (l := -K.pi) (r := K.pi) |>.congr ?_
    rintro ⟨x, t⟩ _
    have ok φ (hb : ¬bad ((x, t), φ)) : B ((x, t), φ) = ρ x :=
      from_band g x (Subtype.ext (not_not.mp hb))
    constructor
    · intro b
      obtain ⟨φ, e⟩ := exists_longitude x
      have per : PeriodicAngle (fun ψ => longitude ψ (x.val 2)) := by
        intro ψ m i
        rw [mul_comm _ m]
        exact longitude_int _ _ i
      have n : ¬bad ((x, t), wrapAngle φ) :=
        fun hb => hb (congrArg Subtype.val ((per.wrapAngle_eq φ).trans e))
      simpa only [ok _ n] using (b _ (abs_le.mp (abs_wrapAngle_le_pi φ))).resolve_left n
    · intro b φ _
      exact or_iff_not_imp_left.mpr fun hb => (ok _ hb).symm ▸ b
  exact liftsOn_iff_graph.mpr ⟨suff (·<·) (.lt LiftsOn.id.fst.snd l),
    suff (·>·) (.lt l LiftsOn.id.fst.snd)⟩

section

variable [ArcTheory] [ElemTheory]

theorem Warp.smooth (h : Warp p (band ρ ell)) (g : Gauge p ell) : SmoothZ ρ Set.univ := by
  obtain ⟨r, t⟩ := exists_exact g.nz
  let q := max p (p+r)
  have l : p ≤ q := le_max_left _ _
  have l₀ := g.lo.trans l
  refine ⟨q, (lifts_band g h.lifts).restrict _, fun x _ => ?_⟩
  have near {y : KS2} (m : y ∈ kBall q x) : High q (y.val - x.val) := m
  have ht {y : KS2} (m : y ∈ kBall q x) : High q (y.val 2 - x.val 2) := (near m).apply 2
  by_cases a : High 0 (x.val 2)
  · obtain ⟨φ, e⟩ := exists_longitude x
    have atm {y : KS2} (m : y ∈ kBall q x) : High q (y.val - (longitude φ (x.val 2)).val) := by
      rw [e]; exact near m
    intro f F d
    have fv := KSph.arc_iff.mp F
    have lon : Arc (fun t => azimuth φ (f t).val) :=
      hol_azimuth a fv (fun _ m => (atm (d m)).mono l₀)
    have lat : Arc (fun t => (f t).val 2 / ell) := by
      simp only [div_eq_mul_inv]
      exact (fv.apply 2).mul (.const _)
    have shape {y : KS2} (m : y ∈ kBall q x) :
        (y.val 2 / ell, azimuth φ y.val) ∈ disc p (x.val 2 / ell, φ) := by
      rw [disc_prod]
      refine ⟨?_, (high_azimuth_sub a l₀ (atm m)).mono l⟩
      change High p (_ / _ - _ / _)
      rw [← sub_div]
      kgrow [ht m, t, show p+r ≤ q from le_max_right _ _]
    exact ((Arc.const _).mul
      (h.hol _ (lat.pair lon) (fun _ m => shape (d m)))).congr
      (fun _ m => from_band g _ (longitude_azimuth _ (fore_pos a ((atm (d m)).mono l₀))))
  · refine (Hol.const 0).congr (fun y m => (h.tall g (fun k => a ?_)).symm)
    simpa using k.sub ((ht m).mono l₀)

end

/-! ### Through the Laplacian

Write the formula as a polynomial differential operator producing
`hub` times the scaled Laplacian. This keeps us in the same
classes for `spoke`; then "recover" cancels `hub`, using its
nonvanishing on the support scale. -/

def hub (ell y : K) := 1 - (ell*y)^2

def wheel (ell : K) (f : Sheet) : Sheet :=
  fun y φ => hub ell y * f y φ

def pin (ell : K) (f : Sheet) : Sheet := fun y φ => ell * lat f y φ

def spoke (ell : K) (f : Sheet) : Sheet :=
  fun y φ => wheel ell (mer (wheel ell (mer f))) y φ + pin ell (pin ell f) y φ

theorem Gauge.hub_big (g : Gauge p ell) {y} (h : Price 0 y) : (1:K)/2 ≤ hub ell y := by
  have s := equator_abs_lt_one (show High 0 (2*(ell*y)^2) by kgrow [g.low h])
  unfold hub
  karith [le_abs_self (2*(ell*y)^2), s]

theorem Gauge.hub_ne (g : Gauge p ell) {y} (h : Price 0 y) : hub ell y ≠ 0 :=
  ((show (0:K) < 1/2 by norm_num).trans_le (g.hub_big h)).ne'

section

variable {b : Budget} {n k : ℕ} {M : K}

theorem Gauge.bound [Wispy b] (g : Gauge p ell) : ell ≲ₖ[b] 1 := by kgrow [g.high0]

variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory] [Wispy b]

theorem Pour.wheel' (h : Pour p b n k M f) (g : Gauge p ell) : Pour p b n k M (wheel ell f) := by
  refine (h.sub ((h.y_mul.y_mul.scale (ell^2)).mono ?_)).eq (fun y φ => ?_)
  · kgrow [g.high0]
  · unfold wheel hub; karith

theorem Pour.spoke' [RibbonTheory] (h : Pour p b n (k+2) M f) (g : Gauge p ell) :
    Pour p b n k M (spoke ell f) :=
  ((((h.y (Nat.lt_succ_self (k+1))).wheel' g).y (Nat.lt_succ_self k)).wheel' g).add
    (((h.cut (by omega)).absorb g.high).absorb g.high)

omit [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory] in
theorem Warp.recover (h : Warp p (wheel ell f)) (g : Gauge p ell)
    (off : ∀ {y}, ¬Price 0 y → ∀ φ, f y φ = 0) : Warp p f := by
  let c (y : K) := max (1/2) (hub ell y)
  have hit {y} (a : Price 0 y) : c y = hub ell y := max_eq_right (g.hub_big a)
  have eq (y φ) : (c y)⁻¹ * wheel ell f y φ = f y φ := by
    by_cases a : Price 0 y
    · rw [hit a, wheel, inv_mul_cancel_left₀ (g.hub_ne a)]
    · rw [wheel, off a, mul_zero, mul_zero]
  refine ⟨?_, ?_, ?_, off⟩
  · intro y φ m i
    rw [← eq y (_ + _), h.periodic y φ i, eq]
  · have l : Lifts c :=
      (LiftsOn.const _).max ((LiftsOn.const _).sub (((LiftsOn.const ell).mul .id).pow 2))
    have s y : c y ≠ 0 :=
      ((show (0:K) < 1/2 by norm_num).trans_le (le_max_left _ _)).ne'
    exact (((LiftsOn.id.fst.post l).inv (fun _ _ => s _)).mul h.lifts).congr
      (fun _ _ => eq _ _)
  intro x
  have t {z} (m : z ∈ disc p x) : Price 0 z.1 ↔ Price 0 x.1 := by
    have d : Price 0 (z.1-x.1) := (mem_disc.mp m).fst.price.mono g.lo
    exact ⟨fun a => by simpa using a.sub d, fun a => by simpa using d.add a⟩
  by_cases a : Price 0 x.1
  · have hc : Hol (fun z => c z.1) (disc p x) :=
      ((Hol.const (1:K)).sub (((Hol.const ell).mul Hol.id.fst).pow 2)).congr
        (fun _ m => (hit ((t m).mpr a)).symm)
    have pr z (m : z ∈ disc p x) : ExactPrice 0 (c z.1) := by
      have k := (t m).mpr a
      rw [hit k, hub]
      kgrow [g.low k]
    exact ((hc.inv pr).mul (h.hol x)).congr (fun _ _ => eq _ _)
  · exact (Hol.const 0).congr (fun _ m => (off ((t m).not.mpr a) _).symm)

theorem Pour.recover (h : Pour p b n k M (wheel ell f)) (g : Gauge p ell)
    (off : ∀ {y}, ¬Price 0 y → ∀ φ, f y φ = 0) : Pour p b n k M f := by
  induction k using Nat.strong_induction_on generalizing f with | h k ih =>
  have w := h.warp.recover g off
  refine build w ?_ ?_
  · intro y d
    by_cases a : Price 0 y
    · have s : (hub ell y)⁻¹ ≲ₖ[b] 1 := by unfold hub; kgrow [g.low a]
      exact (((Fret.const s).mul (h.dry y d)).mono (by rw [one_mul])).eq
        (fun _ => (inv_mul_cancel_left₀ (g.hub_ne a) _).symm)
    · exact Fret.zero.eq (off a)
  intro i e
  have r := ih i e (h.cut e.le) off
  refine ih i e ?_ w.y.off
  refine ((h.y e).add ((r.y_mul.scale (2*ell^2)).mono (by kgrow [g.high0]))).eq (fun y φ => ?_)
  have d : HasDifZ (hub ell) y 1 (-(2*ell^2*y)) := by
    convert! (HasDifZ.const (1:K)).sub (((HasDifZ.const ell).mul HasDifZ.id).pow 2) using 1
    norm_num
    karith
  have eq : mer (wheel ell f) y φ =
      -(2*ell^2*y) * f y φ + hub ell y * mer f y φ :=
    (d.mul (w.has y φ)).difZ
  rw [eq, wheel]
  karith

end

section

variable [KmanTheory]

private theorem kR_off {x : KS2} (i) (off : Set.EqOn ρ (fun _ => 0) (kBall 0 x)) :
    Set.EqOn (kRderiv i ρ) (fun _ => 0) (kBall 0 x) :=
  (WidthOp.congr off).trans (fun _ _ => (HasDifZ.const 0).difZ)

/-- Away even from power-small latitudes, support does not enlarge. -/
theorem Warp.late (h : Warp p (band ρ ell)) (g : Gauge p ell) {x : KS2}
    (a : ¬High 0 (x.val 2)) : KS2.lap ρ x = 0 := by
  rw [KS2.lap, Finset.sum_apply]
  have off : Set.EqOn ρ (fun _ => 0) (kBall 0 x) := by
    intro y m
    have d : High 0 (y.val 2 - x.val 2) := (show High 0 (y.val - x.val) from m).apply 2
    exact h.tall g (fun k => a (by simpa using k.sub d))
  exact Finset.sum_eq_zero (fun i _ => kR_off i (kR_off i off) mem_kBall)

variable [ArcTheory]

private theorem kR_mul (h : SmoothZ ρ Set.univ) (i) (c : K) :
    kRderiv i (c • ρ) = c • kRderiv i ρ := by
  obtain ⟨_, h⟩ := h
  exact funext fun x => (((h.hol x trivial).has_kRderiv i).const_smul c).difZ

private theorem lap_mul (h : SmoothZ ρ Set.univ) (c : K) (x : KS2) :
    KS2.lap (c • ρ) x = c * KS2.lap ρ x := by
  rw [lap, lap]
  simp_rw [kR_mul h, fun i => kR_mul (h.op (kRderiv i)), ← Finset.smul_sum]
  rfl

variable [ElemTheory] [Tone.Cyl] [FilterTheory] [TransferTheory]

omit [KmanTheory] [ElemTheory] [Tone.Cyl] in
private theorem pin_pin (h : Warp p f) (c y φ) :
    pin c (pin c f) y φ = c^2 * slope (slope (f y)) φ := by
  have e : lat (pin c f) y φ = c * slope (slope (f y)) φ :=
    ((rhas (h.lon.ribbon y) φ).const_smul c).difZ
  rw [pin, e, sq, mul_assoc]

theorem Warp.gear (h : Warp p (band ρ ell)) (g : Gauge p ell) {y}
    (a : High 0 (ell*y)) (φ) :
    wheel ell (band (scaledLap ell ρ) ell) y φ = spoke ell (band ρ ell) y φ := by
  have s := h.smooth g
  have t := Tone.Cyl.lap ((SmoothZ.const (ell/2)).smul s) φ g.nz (equator_abs_lt_one a)
  dsimp only at t
  rw [spoke, pin_pin h]
  refine Eq.trans ?_ t
  change _ = _ * KS2.lap ((ell/2) • ρ) _
  rw [lap_mul s, wheel, hub, band, scaledLap, Pi.smul_apply, smul_eq_mul]
  karith

variable {b : Budget} [IntegrationTheory] [GenericTheory] [Wispy b] [RibbonTheory]
    {n k : ℕ} {M : K}

theorem Pour.lap (h : Pour p b n (k+2) M (band ρ ell)) (g : Gauge p ell) :
    Pour p b n k M (band (scaledLap ell ρ) ell) := by
  have r := h.spoke' g
  have off {y} (a : ¬ Price 0 y) (φ) : band (scaledLap ell ρ) ell y φ = 0 := by
    by_cases z : High 0 (ell*y)
    · have e := h.warp.gear g z φ
      have ne : ExactPrice 0 (hub ell y) := by unfold hub; kgrow [z]
      rw [wheel, r.warp.off a] at e
      exact (mul_eq_zero.mp e).resolve_left ne.ne_zero
    · rw [band, scaledLap, Pi.smul_apply, h.warp.late g (high_longitude_z_iff.not.mpr z),
          smul_zero, mul_zero]
  refine Pour.recover (r.eq fun y φ => ?_) g off
  by_cases a : Price 0 y
  · exact h.warp.gear g (g.low a) φ
  · rw [wheel, r.warp.off a, off a, mul_zero]

theorem Run.laps (h : Run p b n M (band ρ ell)) (g : Gauge p ell) (i : ℕ) :
    Run p b n M (band ((scaledLap ell)^[i] ρ) ell) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ih.lap g

end

def Plain (f : Sheet) := ∀ y φ, f y φ = f y 0

theorem Plain.mer' (h : Plain f) : Plain (mer f) :=
  fun _ _ => congrArg (fun v => slope v _) (funext fun _ => h _ _)

theorem Plain.wheel' (h : Plain f) : Plain (wheel ell f) :=
  fun _ _ => congrArg (_ * ·) (h _ _)

theorem Plain.lat (h : Plain f) (y φ) : Dens.lat f y φ = 0 := by
  unfold Dens.lat
  rw [funext (h y)]
  exact (HasDifZ.const _).difZ

theorem Plain.pin' (h : Plain f) : Plain (pin ell f) := by
  intro y φ
  rw [pin, pin, h.lat, h.lat]

theorem Plain.spoke' (h : Plain f) : Plain (spoke ell f) :=
  fun y φ => congrArg₂ (·+·) (h.mer'.wheel'.mer'.wheel' y φ) (h.pin'.pin' y φ)

theorem Run.plain [KmanTheory] [ArcTheory] [ElemTheory] [Tone.Cyl] [FilterTheory]
    [TransferTheory] [IntegrationTheory] [GenericTheory] [RibbonTheory]
    {b : Budget} [Wispy b] {n : ℕ} {M}
    (h : Run p b n M (band ρ ell)) (g : Gauge p ell) (t : Plain (band ρ ell)) (i : ℕ) :
    Plain (band ((scaledLap ell)^[i] ρ) ell) := by
  induction i with
  | zero => exact t
  | succ i ih =>
    intro y φ
    by_cases a : Price 0 y
    · rw [Function.iterate_succ_apply']
      have e := (Run.reg (h.laps g i)).gear g (g.low a)
      exact mul_left_cancel₀ (g.hub_ne a) ((e φ).trans ((ih.spoke' y φ).trans (e 0).symm))
    · simp only [(Run.reg (h.laps g _)).off a]

/-! ### Conversion to profile budgets -/

private theorem lp_ok (a : ℝ) : ExpOK (K.real a * K.logSize.log) := by
  refine (show ExpOK K.logSize from .log _).of_le ?_
  kgrow [haze_log, haze_logSize, K.logSize_pos]

theorem lp_add (a b : ℝ) : logPower (a+b) = logPower a * logPower b := by
  simp only [logPower, map_add, add_mul, K.exp_add (lp_ok _) (lp_ok _)]

theorem lp_pos (a : ℝ) : 0 < logPower a :=
  (K.exp_pos_iff (lp_ok a)).mpr (by simpa using lp_ok (-a))

theorem lp_pow (a : ℝ) (n : ℕ) : (logPower a)^n = logPower (a*n) := by
  induction n with
  | zero => simp [logPower]
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, lp_add]

theorem lp_one : logPower 1 = K.logSize := by
  rw [logPower, map_one, one_mul, K.exp_log K.logSize_pos]

theorem lp_mono : Monotone logPower := by
  have t : 1 ≤ K.logSize := by kgrow [haze_logSize, K.logSize_pos]
  have s : 0 ≤ K.logSize.log := by simpa using K.log_le_log one_pos t
  exact fun _ _ a => K.exp_le_exp (lp_ok _) (mul_le_mul_of_nonneg_right
    ((Reads.real _).le (.real _) (.of_forall a)) s)

theorem lp_high {a : ℝ} (ha : 0 < a) : 1 ≺ₖ[haze] logPower a := by
  obtain ⟨n, l⟩ := exists_nat_gt (1/a)
  have b : K.logSize ≤ (logPower a)^n := by
    rw [← lp_one, lp_pow]
    exact lp_mono ((div_lt_iff₀' ha).mp l).le
  intro t
  exact haze_logSize ((KBound.of_le K.logSize_pos.le b).trans (by simpa using t.pow n))

theorem lp_strict {a b : ℝ} (h : a < b) : logPower a ≺ₖ[haze] logPower b := by
  have e := lp_add a (b-a)
  rw [add_sub_cancel] at e
  rw [e]
  kgrow [lp_pos a, lp_high (sub_pos.mpr h)]

def nu := (K.sqrt K.logSize)⁻¹

theorem nu_lp : nu ≺ₖ[haze] logPower (-1/5) := by
  have e := lp_strict (show 0 < 1+(-1/5+ -1/5) by norm_num)
  rw [lp_add, lp_add, lp_one, logPower, map_zero, zero_mul, K.exp_zero] at e
  unfold nu
  kgrow [e, K.logSize_pos]

theorem wt (y : K) : 0 < weight y := by unfold weight; positivity

theorem box_hop (u : K → K) (h) :
    (∫ᶻ φ in 0..(2*K.pi), (u (φ+h) - 2*u φ + u (φ-h))^2) =
      2*K.pi * ∫ᶻ φ, (hop h u φ)^2 ∂circleZ := by
  simp_rw [show ∀ φ, u (φ+h) - 2*u φ + u (φ-h) = hop h u φ by
    intro φ; unfold hop; karith]
  exact boxZ_eq_circleZ _

variable {b : Budget} {M : K}

section

variable [GenericTheory] [IntegrationTheory] [Wispy b]

theorem Fret.zyg {u} (h : Fret b 2 M u) {T} (t : 0 < T) (l : M ≺ₖ[b] T) : Zyg T u := by
  refine ⟨fun φ => by kgrow [h.val φ, t, l], ?_⟩
  intro a ha _
  rw [box_hop]
  have small φ : hop a u φ ≲ₖ[b] M*a := by
    refine (h.step (by decide) a φ).add ?_
    rw [sub_eq_add_neg φ]
    kgrow [h.step (by decide) (-a) φ]
  have sq : (∫ᶻ φ, (hop a u φ)^2 ∂circleZ) ≲ₖ[b] (M*a) * (M*a^2) := by
    simp only [pow_two] -- also denominator powers
    rw [← pow_two a]
    exact ((h.cost le_rfl a).mul (hop_lift h.lifts _) small).avg
  kgrow [sq, t, l, ha]

end

theorem ground {B : Sheet} (g : Gauge p ell)
    (r : Pour p haze 0 0 1 B) (z : Plain B) (s : ∀ y, B (-y) 0 = B y 0)
    (m : (∫ᶻ y, B y 0) = 1) : Ground ell (place ell B) := by
  have e := r.warp.band_place g
  have v := e.symm ▸ r.warp
  refine ⟨lifts_band g v.lifts, v.support g, ?_, ?_, ?_, ?_⟩
  · rw [e]; exact z
  · rw [e]; exact s
  · rw [marginal, e]; exact m
  · intro y ε he
    rw [e]
    have q : B y 0 ≲ₖ[haze] (weight y)⁻¹ * 1 := (r.dry y 8).val 0
    kgrow [q, wt y, lp_pos ε, lp_high he]

theorem lip_grow {u : K → K} {x y} (h : Lip x u) (l : x ≤ y) : Lip y u :=
  ⟨fun φ => (h.value φ).trans l, fun φ a =>
    (h.diff φ a).trans (mul_le_mul_of_nonneg_right l (abs_nonneg _))⟩

section

variable [GenericTheory] [IntegrationTheory]

private theorem Warp.peak (h : Warp p f) (k : ∀ y φ, f y φ ≲ₖ[b] bag y 8 * M) :
    ∃ T, T ≲ₖ[b] M ∧ ∀ y φ, |f y φ| ≤ T / weight y := by
  let c := mon (-1)
  have l : Lifts (fun z : K × K => |f z.1 z.2| * weight z.1) :=
    h.lifts.abs.mul (((LiftsOn.const _).add LiftsOn.id.fst.abs).pow 8)
  have compact (x : K) : CompactZ (Set.uIcc (-x) x) :=
    boxZ_set_k .. ▸ (boxZ (-x) x).compact_set
  obtain ⟨⟨y, φ⟩, _, hs⟩ := ((compact c).prod (compact K.pi)).exists_isMaxOn
    ⟨(_, _), Set.left_mem_uIcc, Set.left_mem_uIcc⟩ (l.restrict _)
  refine ⟨|f y φ| * weight y, ?_, fun z ψ => (le_div_iff₀ (wt z)).mpr ?_⟩
  · have v : f y φ ≲ₖ[b] (weight y)⁻¹ * M := k y φ
    kgrow [v]
  by_cases a : Price 0 z
  · have small : |z| ≤ c := by unfold c; kgrow [a]
    rw [← (h.periodic z).wrapAngle_eq ψ]
    exact hs (a := (z, wrapAngle ψ)) ⟨Set.Icc_subset_uIcc (abs_le.mp small),
      Set.Icc_subset_uIcc (abs_le.mp (abs_wrapAngle_le_pi _))⟩
  · rw [h.off a, abs_zero, zero_mul]
    exact mul_nonneg (abs_nonneg _) (wt y).le

variable [ArcTheory] [FilterTheory] [TransferTheory] [RibbonTheory] [Wispy b]

omit [Wispy b] in
theorem Pour.lip {k} (h : Pour p b 1 k M f) :
    ∃ T, T ≲ₖ[b] M ∧ ∀ y, Lip (T / weight y) (f y) := by
  obtain ⟨x, l, v⟩ := h.warp.peak (fun y => (h.dry y 8).val)
  obtain ⟨z, m, w⟩ := h.warp.lon.peak (fun y => (h.dry y 8).speed' (h.warp.ribbon y) le_rfl)
  refine ⟨max x z, by kgrow [l, m], fun y => ⟨fun φ => (v y φ).trans
    (div_le_div_of_nonneg_right (le_max_left ..) (wt _).le), ?_⟩⟩
  intro φ a
  obtain ⟨t, _, e⟩ := chordZ (h.warp.ribbon y).lifts (rhas (h.warp.ribbon y)) φ (φ+a)
  rw [e, add_sub_cancel_left, abs_mul]
  exact mul_le_mul_of_nonneg_right ((w y t).trans
    (div_le_div_of_nonneg_right (le_max_right ..) (wt _).le)) (abs_nonneg _)

variable [KmanTheory] [ElemTheory] [Tone.Cyl]

theorem Pour.wide (h : Pour p b 1 2 1 f) (g : Gauge p ell) : Wide ell (place ell f) := by
  have t := (h.warp.band_place g).symm ▸ h
  obtain ⟨x, l, v⟩ := t.lip
  obtain ⟨z, m, w⟩ := (t.lap g).lip
  exact ⟨t.warp.smooth g, t.warp.support g, max x z, by kgrow [l, m, wisp_le b], fun y =>
    ⟨lip_grow (v y) (div_le_div_of_nonneg_right (le_max_left ..) (wt y).le),
     lip_grow (w y) (div_le_div_of_nonneg_right (le_max_right ..) (wt y).le)⟩⟩

end

theorem self_pastiche (l : Lifts ρ) (s : ∀ x, ρ x ≠ 0 → |x.val 2| ≤ 1/2)
    (eq : band ρ ell = f) : Pastiche ell f ρ := by
  subst f
  exact ⟨l, s, 0, .zero, fun y => by
    rw [zero_div, sub_self]
    exact ⟨by simp, by simp⟩⟩

theorem Warp.pastiche (h : Warp p f) (g : Gauge p ell) : Pastiche ell f (place ell f) :=
  let e := h.band_place g
  let v := e.symm ▸ h
  self_pastiche (lifts_band g v.lifts) (v.support g) e

theorem paste_sub {s ρ'} (h : Pastiche ell f ρ)
    (k : Pastiche ell s ρ') : Pastiche ell (f-s) (ρ-ρ') := by
  simpa only [neg_one_smul, sub_eq_add_neg] using h.add (k.smul
    (show Price 0 (-1 : K) by kgrow []))

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [FilterTheory] [TransferTheory]
    [RibbonTheory]

theorem Pour.lint [Wispy b] (h : Pour p b 1 0 M f) (g : Gauge p ell) (l : High 0 M)
    (t : Pastiche ell f ρ) : Lint ell ρ := by
  have k := h.warp.pastiche g
  obtain ⟨T, s, v⟩ := h.lip
  have r : Lint ell (place ell f) :=
    ⟨k.lifts, k.support, T, by kgrow [s, l, wisp_le b], by rwa [h.warp.band_place g]⟩
  have a := paste_sub t k
  rw [sub_self, pastiche_zero] at a
  simpa using a.add r

variable [KmanTheory] [ElemTheory] [Tone.Cyl] [Request] [Design]
    {sat : Bool} {vert : K}

def slot : K := 1 / (c 10.9 * K.logSize)

theorem Run.veil (h : Run p haze 2 nu f) (g : Gauge p ell)
    (pl : vert ≠ 0 → Plain f)
    (sharp : sat = false → Zyg slot (fun φ => ∫ᶻ y, f y φ)) :
    Veil sat ell vert (place ell f) := by
  have e := h.reg.band_place g
  have t : Run p haze 2 nu (band (place ell f) ell) := by rw [e]; exact h
  refine ⟨t.reg.smooth g, t.reg.support g, ?_, fun a => t.plain g (by rw [e]; exact pl a),
    fun l => by unfold marginal; rw [e]; exact sharp l⟩
  intro i y
  have r := Run.tap (t.laps g i) y 8
  exact r.zyg (div_pos (lp_pos _) (wt y)) (by
    change (weight y)⁻¹ * nu ≺ₖ[haze] _
    kgrow [nu_lp, wt y])

/--
For near-vertical beams, drop the modulated part `v` into the
remainder. This leaves a zonal contribution `u`, the unmodulated
change from the reference. For other beams use the full residual;
the sharp marginal estimate there is an input here.
-/
theorem curtain {B u v : Sheet} (g : Gauge p ell)
    (base : Warp p B) (field : Pastiche ell (B+(u+v)) ρ)
    (plain : Plain u) (static : Run p haze 2 nu u)
    (modulated : Run p haze 2 M v)
    (small : M ≲ₖ[haze] nu)
    (near : vert ≠ 0 → High 0 M)
    (balanced : sat = false → ∀ φ, (∫ᶻ y, u y φ) = 0)
    (sharp : sat = false → vert = 0 → Zyg slot (fun φ => ∫ᶻ y, v y φ)) :
    Clean sat ell vert (place ell B) ρ := by
  have df := paste_sub field (base.pastiche g)
  rw [add_sub_cancel_left] at df
  by_cases a : vert = 0
  · have t : Run p haze 2 nu (u+v) := static.add (modulated.mono small)
    have d := paste_sub df (t.reg.pastiche g)
    rw [sub_self, pastiche_zero] at d
    refine ⟨_, _, t.veil g (fun h => (h a).elim) ?_, d, by abel⟩
    intro s
    simpa only [Pi.add_apply, integralZ_add, balanced s, zero_add] using sharp s a
  · have d := paste_sub df (static.reg.pastiche g)
    rw [add_sub_cancel_left] at d
    refine ⟨_, _, static.veil g (fun _ => plain) ?_,
      (modulated.down (by decide)).lint g (near a) d, by abel⟩
    intro s
    simp only [balanced s]
    have t : 0 < slot :=
      div_pos one_pos (mul_pos (Nat.cast_pos.mpr (c_pos (by decide +kernel))) K.logSize_pos)
    exact (Fret.zero (M := 0) (b := haze)).zyg t (by kgrow [t])

omit [Request] [Design] in
/-- When a second, broad summand is present in a satellite
profile, remove it at its own scale. -/
theorem unmix {ts : K} {q s : Sheet} (g : Gauge p ell) (w : Pour p thin 1 2 1 f)
    (eq : ∀ y φ, q y φ = s y φ + ts * f (ts*y) φ)
    (field : Pastiche (ts*ell) q ρ) :
    ∃ N H, Pastiche (ts*ell) s N ∧ Wide ell H ∧ ρ = N + H := by
  have wide := w.wide g
  have e := w.warp.band_place g
  have r : band (place ell f) (ts*ell) = q-s := by
    funext y φ
    rw [Pi.sub_apply, Pi.sub_apply, eq, add_sub_cancel_left]
    refine Eq.trans ?_ (congrArg (ts * ·) (congrFun (congrFun e (ts*y)) φ))
    rw [band, band, show ts*ell*y = ell*(ts*y) by karith]
    karith
  have s' := paste_sub field (self_pastiche wide.smooth.liftsOn wide.support r)
  rw [sub_sub_cancel] at s'
  exact ⟨_, _, s', wide, (sub_add_cancel ..).symm⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens
