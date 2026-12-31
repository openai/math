module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Radiant.Phase
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Patch calculus and the local momentum of a packet

Local carrier, first-order phase, change of row, differential closure
of ADS qpackwall tubes (in the Expanded presentation).

* The gradient of the phase at the center of a patch gives a
  working local momentum on the support. We use the secant estimate on
  a larger spinor disc, linearizing at the center (not at the support
  point). At the center the differential of longitude is conveniently
  expressed via the Hopf quadratic in the east direction.
* Nearby rows give the same patch, and carrier difference improves to
  price −p on the large disc, giving slow variation of the phase
  transition on steps of price p−b.
* Differentiation preserves Expanded: differentiating the carrier phase
  itself introduces only holomorphic coefficients.
* Stability also for the Laplacian and energy symbols.
* Closure via price limits. For blends, split on the radiation side by
  time support. This gives price control of the summands; it also gives
  angular holomorphy at the sharp bandwidth for the angular density.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Radiant

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped KArith
open ZoomCalc KSpin Matrix

variable [Zoom]

/-! ## Center of a patch -/

def radialVec (s : RayRow) (ψ φ : K) : Sp := phase ψ (spin s.r (lonSp φ 0))

def center (s : RayRow) (ψ φ : K) : Sp := (2*K.sqrt (s.F φ)) • radialVec s ψ φ

def momentum (s : RayRow) (ψ φ : K) : Sp :=
  (s.τ / 2) • center s ψ φ +
    (s.G φ / s.F φ * K.sqrt (s.F φ)) • radialVec s ψ (φ + K.pi)

theorem center_eq (s : RayRow) (ψ φ : K) :
    center s ψ φ = phase ψ (polarPt s.r (s.F φ, φ, 0)) := by
  rw [polarPt_eq, phase_smul]
  rfl

/-! ## East vector algebra -/

def horizon (φ : K) := (KS2.longitude (φ+K.pi/2) 0).1

theorem horizon_eq (φ : K) : horizon φ = arr3 (-K.sin φ) (K.cos φ) 0 := by
  rw [horizon, KS2.longitude_val _ _ (by simp), K.sin_add_pi_div_two, K.cos_add_pi_div_two]
  simp [K.sqrt_one]

theorem az_horizon (φ : K) : (KS3.az φ).rotate *ᵥ horizon 0 = horizon φ := by
  change (KS2.rotate _ (KS2.longitude (0 + K.pi/2) 0)).1 = _
  rw [rotate_longitude, zero_add, add_comm _ φ]
  rfl

theorem horizon_dot (φ : K) (n : Fin 3 → K) :
    horizon φ ⬝ᵥ n = KS2.east φ n := by
  rw [horizon_eq, dotProduct, Fin.sum_univ_three, arr3_0, arr3_1, arr3_2, KS2.east]
  karith

theorem lonSp_equator (φ : K) :
    lonSp φ 0 = arr4 (K.cos (φ/2)) (K.sin (φ/2)) 0 0 := by
  rw [lonSp_eq, cosLat, sinLat, clip_id (by simp)]
  norm_num [K.sqrt_one]

theorem sigma_equator : spSigma (horizon 0) (lonSp 0 0) = lonSp K.pi 0 := by
  rw [horizon_eq, lonSp_equator, lonSp_equator, K.sin_pi_div_two, K.cos_pi_div_two]
  simp [spSigma, psigma, Fin.sum_univ_three, asReal, mulVec, dotProduct, Fin.sum_univ_two,
    pauli, mat2, asSpin]

theorem sigma_lon (φ : K) :
    spSigma (horizon φ) (lonSp φ 0) = lonSp (φ+K.pi) 0 := by
  rw [lonSp_rotate φ, ← az_horizon, ← spin_spSigma, sigma_equator,
    spin_az_lonSp, add_comm K.pi φ]

def eastern (s : RayRow) (φ : K) := s.r.rotate *ᵥ horizon φ

theorem sigma_radial (s : RayRow) (ψ φ : K) :
    spSigma (eastern s φ) (radialVec s ψ φ) = radialVec s ψ (φ+K.pi) := by
  rw [eastern, radialVec, radialVec, phase_eq_spC, phase_eq_spC, spSigma_spC,
    ← spin_spSigma, sigma_lon]

theorem east_quad (s : RayRow) (φ : K) (z : Sp) :
    z ⬝ᵥ spSigma (eastern s φ) z = 4 * erg z * KS2.east φ (s.view z).1 := by
  rw [spSigma_quad, eastern, ← rot_back s.r (dir z)]
  change _ * (_ ⬝ᵥ s.r.rotate *ᵥ (s.view z).1) = _
  rw [KS3.rotate_dot, horizon_dot]

theorem hasDifZ_quad (v : Fin 3 → K) (z w : Sp) :
    HasDifZ (fun y => y ⬝ᵥ spSigma v y) z w (2 * (spSigma v z ⬝ᵥ w)) := by
  refine (HasDifZ.id.bilinear
    (HasDifZ.id.linear (free_spSigma.toBilin v)) (dotProductBilin K K)).congr_value ?_
  change w ⬝ᵥ spSigma v z + z ⬝ᵥ spSigma v w = _
  rw [← spSigma_symm _ z w, dotProduct_comm w, two_mul]

/-! ## Gradient of the longitude carrier -/

variable {p b : ℝ} {s s' : RayRow} {φ : K} {z : Sp}

theorem bearing_quad [ArcTheory] [ElemTheory]
    (e : s.view z = KS2.longitude φ 0)
    (h : HolAt (fun y => (s.view y).1) z)
    (w : Sp) :
    2 * (spSigma (eastern s φ) z ⬝ᵥ w) =
      4 * erg z * difZ (s.bearing φ) z w := by
  have dh := h.hasDifZ w
  have a := hasDifZ_quad (eastern s φ) z w
  simp only [east_quad] at a
  have g := dh.azimuth_of_lon (by simp : |(0:K)| < 1) (congrArg Subtype.val e)
  unfold RayRow.bearing
  rw [g.difZ, ← a.difZ,
    (((HasDifZ.const 4).mul (hasDifZ_erg z w)).mul (dh.east φ)).difZ, e]
  simp [K.sqrt_one]

theorem center_track (p : ℝ) (s : RayRow) (φ : K) : track p s (s.F φ, φ, 0) := by
  simp [track]

namespace Dial

variable (d : Dial p b s)
include d

theorem read_center (ψ φ : K) :
    ReadsPolar s.r (center s ψ φ) (s.F φ, φ, 0) :=
  .of_phase (d.energy_pos (center_track p s φ).1) (center_eq ..)

theorem center_patch (ψ φ : K) :
    s.Patch p φ (center s ψ φ) :=
  d.put (center_track p s φ) (d.read_center ψ φ)

variable [ArcTheory] [ElemTheory]

theorem gradient (ψ φ : K) (w : Sp) :
    difZ (s.carrier φ) (center s ψ φ) w = momentum s ψ φ ⬝ᵥ w := by
  have h := d.read_center ψ φ
  have e : erg (center s ψ φ) = s.F φ := h.energy
  have c := d.center_patch ψ φ
  have v : s.view (center s ψ φ) = KS2.longitude φ 0 := h.heading
  have g := bearing_quad v ⟨_, d.hol_view c⟩ w
  have sc : spSigma (eastern s φ) (center s ψ φ) =
      (2*K.sqrt (s.F φ)) • radialVec s ψ (φ+K.pi) := by
    rw [center, free_spSigma.smul_right, sigma_radial]
  rw [e, sc, smul_dotProduct, smul_eq_mul] at g
  have a : HolAt (s.bearing φ) (center s ψ φ) := ⟨_, d.hol_bearing c⟩
  refine ((((HasDifZ.const s.τ).mul (hasDifZ_erg _ _)).add
    ((HasDifZ.const _).mul ((a.hasDifZ w).sub (.const _)))).congr_value ?_).difZ
  rw [momentum, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    spDot]
  have pos : 0 < s.F φ := h.pos
  karith [g * (s.G φ / s.F φ),
    div_mul_cancel₀ (s.G φ) pos.ne' * (difZ (s.bearing φ) (center s ψ φ) w)]

/-! ## Linearization -/

theorem price_center {y : Polar} (h : track p s y) (ψ : K) :
    Price (b-p) (phase ψ (polarPt s.r y) - center s ψ y.2.1) := by
  rw [center_eq, ← (kOrth_phase ψ).free.sub]
  apply (kOrth_phase ψ).free.price
  have c := center_track p s y.2.1
  have a : Price (2*b-p) (y.2 - (y.2.1, 0)) :=
    (by simp : Price (2*b-p) (y.2.1-y.2.1)).pair (by simpa using d.offset.mp h.2)
  exact (price_pt_sub s.r (d.energy c.1) (d.energy_pos c.1)
    (d.energy_pos h.1) (d.ceil c) (h.1.mono (by linarith : 2*b-p-2*b ≤ -p)) a).mono (by linarith)

theorem hol_momentum {ψ : K} (h : s.Patch p φ z) (c : Price (b-p) (z - center s ψ φ))
    {x : Rad} (hx : Tube p s x) :
    Hol (fun w => KC.phase (-(momentum s ψ φ ⬝ᵥ w)) • x w) (disc (p-b) z) := by
  have old : Hol (fun w => KC.phase (-s.carrier φ w) • x w) (disc (p-b) z) :=
    fun _ a m i => (expanded hx d.toRowGood i).hol d.exact h a m
  have e : b-p ≤ p-b := by linarith only [d.le]
  have pw {w : Sp} (g : w ∈ disc (p-b) z) : Price (b-p) (w - center s ψ φ) :=
    ((High.price g).mono e).sub_trans c
  have sub : disc (p-b) z ⊆ disc (-b) (center s ψ φ) :=
    fun _ g => (pw g).high (by linarith only [d.sep])
  have a := d.center_patch ψ φ
  have hc := d.hol_carrier a
  refine adjust old ?_ ?_
  · exact (Hol.id.linear (dotProductBilin K K (momentum s ψ φ))).neg.sub (hc.mono sub).neg
  · intro u hu v hv
    have g := hc.price_secant_disc (d.price_carrier a) (sub hv) (sub hu) e (pw hv)
      (High.sub_trans hu (High.sub_symm hv)).price
    rw [d.gradient, dotProduct_sub] at g
    convert g.mono (by linarith : 0 ≤ -2*b + (p-b) - -b + (b-p) - -b) using 1
    karith

theorem local_momentum {x : Rad} (hx : Tube p s x) {y : Sp} (hy : x y ≠ 0) :
    ∃ φ ψ : K, Price (b-p) (y - center s ψ φ) ∧
      ∀ y', Price (p-b) (y'-y) →
        Hol (fun w => KC.phase (-(momentum s ψ φ ⬝ᵥ w)) • x w) (disc (p-b) y') := by
  obtain ⟨a, r⟩ := ReadsPolar.exists_of_support s.r hx.ess.2 hy
  obtain ⟨ψ, rfl⟩ := r.exists_phase
  have t : track p s a := hx.support _ _ _ (r.polar_ne hx.ess.2 hy)
  have c := d.price_center t ψ
  exact ⟨_, _, c, fun y' g => d.hol_momentum (d.stable (d.put t r) g)
    ((g.mono (by linarith only [d.le])).sub_trans c) hx⟩

end Dial

/-! ## Stability for nearby rows -/

theorem turn_price {r r' : KS3} (h : Price p (r.1-r'.1)) (n : KS2) :
    Price p ((KS2.rotate r n).1 - (KS2.rotate r' n).1) := by
  obtain ⟨e, he⟩ := momUnit_spec n
  have g : ExactPrice 0 (momUnit n) :=
    KSph.exactPrice_val (⟨_, he⟩ : KS3)
  have u := price_sub_dir ((kOrth_spin r).low_iff.mpr g.low)
    (price_sub_spin (z' := momUnit n) h g.price (by simp))
  rwa [dir_spin _ g.low.ne_zero, dir_spin _ g.low.ne_zero, e, add_zero, sub_zero] at u

theorem near_view (h : RowNear p s s') (z : Sp) :
    Price p ((s.view z).1 - (s'.view z).1) := by
  rw [RayRow.view, RayRow.view, ← price_krad_iff, ← krad_rotate_sub s.r, rot_back,
    price_krad_iff]
  simpa only [rot_back] using turn_price h.frame.sub_symm (KS2.rotate s'.r⁻¹ (dir z))

namespace Dial

theorem near (d : Dial p b s) (hs' : RowGood p s') (h : RowNear p s s') :
    Dial p b s' :=
  ⟨hs', d.energy (Price.sub_symm (h.freq 0))⟩

variable (d : Dial p b s) (d' : Dial p b s') (h : RowNear p s s')
include d d' h

theorem near_symm : RowNear p s' s :=
  ⟨h.frame.sub_symm, d'.offset.mpr (d.offset.mp h.time).sub_symm,
    h.freq.sub_symm, h.ang.sub_symm⟩

theorem near_patch (a : s.Patch p φ z) : s'.Patch p φ z :=
  d'.build (a.energy.sub_trans (h.freq φ)) (d.offset.mp a.strip)
    ((near_view h z).sub_symm.sub_trans a.span)

variable [ArcTheory] [ElemTheory]

omit d' in
theorem near_bearing (a : s.Patch p φ z) {w : Sp} (hw : w ∈ disc (-b) z) :
    Price p (s.bearing φ w - s'.bearing φ w) := by
  have hu := d.view_in a hw
  have e := near_view h w
  have g := ((KS2.hol_azimuth (d.belt a)).sub (Hol.const φ)).price_sub_disc
    (fun _ _ => price_azimuth ..) hu ((e.sub_symm.high d.pulse).sub_trans hu) e
  rw [sub_sub_sub_cancel_right, zero_add, sub_zero] at g
  exact g

theorem near_carrier (a : s.Patch p φ z) :
    ∀ w ∈ disc (-b) z, Price (-p) (s.carrier φ w - s'.carrier φ w) := by
  intro w hw
  have e : Price (-p) (s.G φ - s'.G φ) := h.ang φ
  rw [show s.carrier φ w - s'.carrier φ w = ((s.τ-s'.τ)*erg w +
      ((s.G φ - s'.G φ)*(s.bearing φ w - φ) +
        s'.G φ * (s.bearing φ w - s'.bearing φ w))) by
          rw [RayRow.carrier, RayRow.carrier]
          karith]
  exact (((d.offset.mp h.time).mul (d.fuel_in a hw).price).mono (by linarith)).add
      (((e.mul (price_azimuth ..)).mono (by linarith)).add
        (((d'.turn φ).mul (d.near_bearing h a hw)).mono (by linarith only [d.le])))

theorem near_hol (a : s.Patch p φ z) {f : Sp → KC} (hf : Expanded p s f) :
    Hol (fun w => KC.phase (-s'.carrier φ w) * f w) (disc (p-b) z) := by
  have g := (d.hol_carrier a).sub (d'.hol_carrier (d.near_patch d' h a))
  refine adjust (P := fun w => -s.carrier φ w) (hf.hol d.exact a) ?_ ?_
  · simp only [neg_sub_neg]
    exact g.mono (fun _ hw => d.widen' hw)
  · intro u hu v hv
    rw [neg_sub_neg, neg_sub_neg]
    exact (g.price_sub_disc (d.near_carrier d' h a) (d.widen' hu) (d.widen' hv)
      (High.sub_trans hu (High.sub_symm hv)).price).mono (by linarith)

end Dial

theorem near_symm (hs : RowGood p s) (hs' : RowGood p s') (h : RowNear p s s') :
    RowNear p s' s :=
  let ⟨_, d⟩ := exists_dial hs
  d.near_symm (d.near hs' h) h

section
variable [ArcTheory] [ElemTheory]
variable (hs : RowGood p s) (hs' : RowGood p s') (h : RowNear p s s')
include hs hs' h

theorem near_expanded {f : Sp → KC} (hf : Expanded p s f) :
    Expanded p s' f := by
  refine ⟨hf.lifts, ?_, ?_⟩
  · intro z hz
    obtain ⟨_, d⟩ := exists_dial hs
    obtain ⟨φ, a⟩ := hf.support z hz
    exact ⟨φ, d.near_patch (d.near hs' h) h a⟩
  · intro b hb φ z a
    have h' := near_symm hs hs' h
    have d' : Dial p b s' := ⟨hs', hb⟩
    have d := d'.near hs h'
    exact d.near_hol d' h (d'.near_patch d h' a) hf

theorem near_tube {x : Rad} (hx : Tube p s x) :
    Tube p s' x :=
  of_expanded hs' hx.ess.2 (fun i => near_expanded hs hs' h (expanded hx hs i))

theorem tube_eq_of_near : Tube p s = Tube p s' :=
  funext (fun _ => propext ⟨near_tube hs hs' h, near_tube hs' hs (near_symm hs hs' h)⟩)

end

/-! ## Differential closure -/

variable {f : Sp → KC}

theorem dif_support (hf : Expanded p s f) (hs : RowGood p s)
    (v z : Sp) (h : difZ f z v ≠ 0) :
    ∃ φ, s.Patch p φ z := by
  obtain ⟨b, d⟩ := exists_dial hs
  by_contra! e
  have n : f =ᶠ[nhdsZ z] fun _ => 0 := by
    refine ⟨p-b, ?_⟩
    intro w hw
    change f w = 0
    by_contra g
    obtain ⟨φ, a⟩ := hf.support w g
    exact e φ (d.stable' a (High.sub_symm hw))
  exact h ((difZ_congr n v).trans (difZ_const ..))

theorem dif_expanded [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]
    (hf : Expanded p s f) (hs : RowGood p s) (v : Sp) :
    Expanded p s (fun z => difZ f z v) := by
  have bf := band hf hs
  refine ⟨(bf.difZ v).lifts, dif_support hf hs v, ?_⟩
  intro b hb φ z a
  have d : Dial p b s := ⟨hs, hb⟩
  have g : Hol (fun w => -s.carrier φ w) (disc (p-b) z) :=
    ((d.hol_carrier a).mono (fun _ h => d.widen' h)).neg
  have l := hf.hol hb a
  have e := WideZ.disc (p-b) z
  refine ((l.hol_difZ_const e v).sub
    ((g.hol_difZ_const e v).smul ((Hol.const KC.I).mul l))).congr ?_
  intro w hw
  have gc := (g.atZ (e.near hw)).hasDifZ v
  dsimp only
  rw [(gc.phase.mul ((bf.holAt w).hasDifZ v)).difZ, KC.smul_def]
  ring

/-! ## Symbols -/

/-- An allowed multiplier: liftable off the origin and holomorphic in
the active patches. -/
structure Symbol (p : ℝ) (s : RayRow) (g : Sp → KC) : Prop where
  lifts : LiftsOn g {z | z ≠ 0}
  hol {b : ℝ} (d : Dial p b s) {φ : K} {z : Sp} (a : s.Patch p φ z) :
    Hol g (disc (p-b) z)

theorem of_symbol (hf : Expanded p s f) (hs : RowGood p s)
    {g : Sp → KC} (hg : Symbol p s g) :
    Expanded p s (fun z => g z * f z) := by
  refine hf.mul_of_lifts ?_ (fun hb => hg.hol ⟨hs, hb⟩)
  obtain ⟨_, d⟩ := exists_dial hs
  refine lifts_big LiftsOn.id ?_ ((hg.lifts.mono (fun _ h => h.2)).mul
    (hf.lifts.mono (fun _ h => h.1)))
  intro z _ e
  obtain ⟨_, a⟩ := hf.support z (right_ne_zero_of_mul e)
  exact d.big a

theorem smul_weight (hf : Expanded p s f) (hs : RowGood p s)
    {g : Sp → K} (l : LiftsOn g {z | z ≠ 0})
    (h : ∀ {b}, Dial p b s → ∀ {φ z}, s.Patch p φ z → Hol g (disc (p-b) z)) :
    Expanded p s (fun z => g z • f z) := by
  simp only [KC.smul_def]
  exact of_symbol hf hs ⟨l.ofK, fun d _ _ a _ u m => ((h d a) u m).ofK⟩

variable [ArcTheory]

theorem smul_inv_erg (hf : Expanded p s f) (hs : RowGood p s) :
    Expanded p s (fun z => (erg z)⁻¹ • f z) :=
  smul_weight hf hs
    ((lifts_erg.mono (Set.subset_univ _)).inv (fun _ h => (erg_pos.mpr h).ne'))
    (fun d _ _ a => (hol_erg.mono (Set.subset_univ _)).inv
      (fun _ hw => d.fuel_in a (d.widen' hw)))

theorem smul_sqrt_erg [ElemTheory] (hf : Expanded p s f) (hs : RowGood p s) (k : ℤ) :
    Expanded p s (fun z => K.sqrt (erg z) ^ k • f z) := by
  refine smul_weight hf hs ?_ ?_
  · have l := lifts_erg.sqrt.mono (Set.subset_univ {z | z ≠ 0})
    cases k with
    | ofNat k => simpa using l.pow k
    | negSucc k =>
      simp only [zpow_negSucc, ← inv_pow]
      exact (l.inv (fun _ h => (K.sqrt_pos.mpr (erg_pos.mpr h)).ne')).pow _
  · intro b d φ z a
    have e := fun {w} (hw : w ∈ disc (p-b) z) => d.fuel_in a (d.widen' hw)
    have l : Hol (fun w => K.sqrt (erg w)) (disc (p-b) z) :=
      fun _ u m => arc_sqrt (arc_erg u) (fun _ ht => e (m ht))
    cases k with
    | ofNat k => simpa using l.pow k
    | negSucc k =>
      simp only [zpow_negSucc, ← inv_pow]
      exact (l.inv (fun _ hw => (e hw).sqrt (erg_nonneg _))).pow _

theorem Dial.dir_hol (d : Dial p b s) (a : s.Patch p φ z) :
    Hol dir (disc (p-b) z) :=
  (hol_dir (d.point a).low).mono (fun _ hw => d.widen' hw)

omit [ArcTheory] in
theorem Dial.dir_step (d : Dial p b s) (a : s.Patch p φ z) :
    Set.MapsTo dir (disc (p-b) z) (kBall p (dir z)) :=
  fun _ h => (d.high_dir a h).mono (by linarith)

theorem smul_dir (hf : Expanded p s f) (hs : RowGood p s)
    {w : KS2 → KC} (hw : RegularZ p w Set.univ) :
    Expanded p s (fun z => w (dir z) * f z) :=
  of_symbol hf hs ⟨liftsOn_dir.post (by simpa using hw.lifts),
    fun d _ _ a => (hw.hol _ trivial).comp (d.dir_hol a) (d.dir_step a)⟩

theorem smulK_dir (hf : Expanded p s f) (hs : RowGood p s)
    {w : KS2 → K} (hw : RegularZ p w Set.univ) :
    Expanded p s (fun z => w (dir z) • f z) :=
  smul_weight hf hs (liftsOn_dir.post (by simpa using hw.lifts))
    (fun d _ _ a => (hw.hol _ trivial).comp (d.dir_hol a) (d.dir_step a))

/-! ## Laplacian -/

def spindle (i : Fin 4) : Sp := Pi.single i 1

def hess {A : Type} [Sub A] [SMul K A] [Prices A]
    (f : Sp → A) (z v w : Sp) :=
  difZ (fun y => difZ f y w) z v

omit [ArcTheory] in
theorem spindle_sum (u : Sp) : ∑ i, pairZ u (spindle i) • spindle i = u := by
  simp only [spindle, pairZ_spIP, spIP_re, dotProduct_single, mul_one]
  funext k
  simp [Pi.single_apply]

variable {q : Sp → Sp}

omit [ArcTheory] in
theorem spindle_turn (h : KOrth q) (u : Sp) :
    ∑ i, pairZ u (q (spindle i)) • q (spindle i) = u := by
  obtain ⟨v, rfl⟩ := h.bijective.2 u
  simp only [h _ _]
  simpa only [map_sum, map_smul, KOrth.equiv_apply] using congrArg h.equiv (spindle_sum v)

private theorem hess_expand (hf : HolAt f z) (u : Sp) (l : Fin 4 → Sp)
    (hl : ∑ i, pairZ u (l i) • l i = u) :
    hess f z u u = ∑ i, pairZ u (l i) • hess f z (l i) u := by
  have e := hf.holAt_difZ_const u
  unfold hess
  simp_rw [← e.difZ_dir_smul, ← e.difZ_dir_sum]
  rw [hl]

theorem hess_trace (hf : HolAt f z) (h : KOrth q) :
    ∑ i, hess f z (spindle i) (spindle i) =
      ∑ i, hess f z (q (spindle i)) (q (spindle i)) := by
  calc
    _ = ∑ i, ∑ j, pairZ (spindle i) (q (spindle j)) • hess f z (q (spindle j)) (spindle i) :=
      Finset.sum_congr rfl fun i _ =>
        hess_expand hf _ (fun j => q (spindle j)) (spindle_turn h _)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      refine Eq.trans ?_ (hess_expand hf _ _ (spindle_sum _)).symm
      apply Finset.sum_congr rfl
      intro j _
      rw [pairZ_comm]
      exact congrArg (_ • ·) (hf.difZ_comm ..)

theorem dif_turn (h : KOrth q) {f g : Sp → KC}
    (hf : ∀ z, HolAt f z) (hg : ∀ z, HolAt g z)
    {c : KC} (e : ∀ z, f (q z) = c * g z) (u z : Sp) :
    difZ f (q z) (q u) = c * difZ g z u := by
  have a : HasDifZ q z u (q u) := HasDifZ.id.linear h.equiv.toLinearMap
  rw [← (a.comp (hf _)).difZ, funext e,
    ((HasDifZ.const c).mul ((hg z).hasDifZ u)).difZ, zero_mul, zero_add]

def laplacian {A : Type} [Sub A] [SMul K A] [Prices A] [AddCommMonoid A]
    (f : Sp → A) (z : Sp) :=
  ∑ i, hess f z (spindle i) (spindle i)

theorem laplacian_turn (hf : ∀ z, HolAt f z) (h : KOrth q)
    {c : KC} (e : ∀ z, f (q z) = c * f z) (z : Sp) :
    laplacian f (q z) = c * laplacian f z := by
  rw [laplacian, hess_trace (hf _) h, laplacian, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact dif_turn h (fun _ => (hf _).holAt_difZ_const _) (fun _ => (hf _).holAt_difZ_const _)
    (dif_turn h hf hf e _) _ z

variable {x : Rad}

theorem laplacian_apply (hx : ∀ z, HolAt x z) (z : Sp) (i : Fin 2) :
    laplacian x z i = laplacian (fun y => x y i) z := by
  rw [laplacian, laplacian, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  unfold hess
  rw [funext (fun y => (hx y).difZ_apply i (spindle j)),
    ((hx z).holAt_difZ_const (spindle j)).difZ_apply]

variable [ElemTheory]

theorem lap [IntegrationTheory] [GenericTheory] (hs : RowGood p s) (hx : Tube p s x) :
    Tube p s (laplacian x) := by
  have ha := hx.ess.softZ.holAt
  apply of_expanded hs
  · intro θ z i
    rw [laplacian_apply ha, laplacian_apply ha]
    exact laplacian_turn (band (expanded hx hs i) hs).holAt (kOrth_phase θ)
      (fun _ => hx.ess.2 θ _ i) z
  · intro i
    simp only [laplacian_apply ha]
    unfold laplacian
    rw [← Finset.sum_fn]
    exact Expanded.sum fun _ _ => dif_expanded (dif_expanded (expanded hx hs i) hs _) hs _

theorem inv_energy (hs : RowGood p s) (hx : Tube p s x) :
    Tube p s (fun z => (erg z)⁻¹ • x z) := by
  refine of_expanded hs ?_ (fun i => smul_inv_erg (expanded hx hs i) hs)
  intro θ z i
  dsimp only
  rw [erg_phase, Pi.smul_apply, Pi.smul_apply, hx.ess.2, mul_smul_comm]

end

/-! ## Closure and blends -/

open ZoomCalc Filter

variable [Zoom] {p a : ℝ} {s s' : RayRow} {x y : Rad}

theorem price_radiation_band [ElemTheory] [FourierTheory]
    (hx : RadBand p x) (px : Price a x) (r : KS3) :
    Price (a-3*p) (radiation r x) := by
  have h : Short (-(2*p)) (polar r x) :=
    fun t j => (reel_band r hx j).support t
  have g : Price (a-p) (polar r x) := by
    intro u
    by_cases e : polar r x u = 0
    · rw [e]; exact .zero
    have c := ((four.price.mul Price.pi_const).mul (h u.1 u.2 e)).sqrt
    exact (c.smul (px _)).mono (by linarith)
  rw [radiation_eq]
  exact (price_project (lifts_polar r hx.band.lifts) h g).mono (by linarith)

theorem screen_core (hs : RowGood p s) {f : Film} (hf : ScreenTube p s f)
    {t : K} {j : Ang} (h : f (t, j) ≠ 0) :
    High 0 (t-s.τ) ∧ High 0 j.2 :=
  let ⟨_, d⟩ := exists_dial hs
  let ⟨a, b⟩ := hf.support _ _ _ h
  ⟨d.offset_high a, d.offset_high b⟩

variable [ArcTheory] [ElemTheory]

theorem closed (hs : RowGood p s) : ClosedPack (Tube p s) := by
  refine closedPack_of_limZ ?_
  intro y hy x hx
  have g (u : Polar) : LimZ atTop (fun i => polar s.r (y i) u) (polar s.r x u) :=
    (LimZ.const (gauge _)).smul (hx.apply _)
  have r : RadBand p x := closed_radBand.limZ (.of_forall fun i => rad (hy i) hs) hx
  refine ⟨r.ess, ?_, ?_⟩
  · intro E φ v e
    by_cases h : ∀ i, polar s.r (y i) (E, φ, v) = 0
    · exact (e ((g _).uniq ((LimZ.const 0).congr (.of_forall fun i => (h i).symm)))).elim
    · obtain ⟨i, hi⟩ := not_forall.mp h
      exact (hy i).support _ _ _ hi
  · intro u j a m
    exact arc_of_limZ (l := (atTop : Filter ℝ))
      (.of_forall fun i => (hy i).hol u a m)
      (fun _ _ => (LimZ.const _).smul (g _))

theorem blend_rad (h : RowPair p s s') (hx : BlendTube p s s' x) :
    RadBand p x := by
  obtain ⟨_, _, a, b, rfl⟩ := hx
  exact (rad a h.fst).add (rad b h.snd)

variable [FourierTheory]

theorem apart (h : RowPair p s s') (hne : s ≠ s') (hy : Tube p s' y)
    {t : K} (ht : High 0 (t-s.τ)) (j : Ang) :
    radiation s.r y (t, j) = 0 := by
  rw [h.frame]
  by_contra g
  have a := screen_core h.snd (radiation_tube h.snd hy) g
  exact (h.gap.resolve_left hne).low (ht.sub_symm.sub_trans a.1)

theorem price_split (h : RowPair p s s') (hne : s ≠ s')
    (hx : Tube p s x) (hy : Tube p s' y) (g : Price (a+13*p) (x+y)) :
    Price a x := by
  have r := (rad hx h.fst).add (rad hy h.snd)
  have scr := radiation_tube h.fst hx
  have k : Price (a+13*p-3*p) (radiation s.r x) := by
    rintro ⟨t, j⟩
    by_cases e : radiation s.r x (t, j) = 0
    · rw [e]; exact .zero
    have b := price_radiation_band r g s.r (t, j)
    rwa [radiation_add, Pi.add_apply, apart h hne hy (screen_core h.fst scr e).1, add_zero] at b
  rw [← unradiation_radiation h.fst hx]
  exact (price_unradiation h.fst scr k).mono (by linarith)

theorem closed_blendTube (h : RowPair p s s') : ClosedPack (BlendTube p s s') := by
  intro z hz
  by_cases he : s = s'
  · subst s'
    refine ⟨z, 0, closed h.fst (fun a => ?_), Tube.zero, (add_zero z).symm⟩
    obtain ⟨_, ⟨_, _, hx, hy, rfl⟩, g⟩ := hz a
    exact ⟨_, hx.add hy, g⟩
  have H (n : ℕ) : ∃ x y, Tube p s x ∧ Tube p s' y ∧ Price n (x+y-z) := by
    obtain ⟨_, ⟨_, _, hx, hy, rfl⟩, g⟩ := hz n
    exact ⟨_, _, hx, hy, g.sub_symm⟩
  choose x y hx hy g using H
  have l : LimZ atTop (fun n => x n + y n) z := by
    intro a
    obtain ⟨m, hm⟩ := exists_nat_gt a
    exact (eventually_ge_atTop m).mono fun n h => (g n).mono (hm.le.trans (by exact_mod_cast h))
  have c : PriceCauchy x := by
    intro a
    obtain ⟨m, hm⟩ := eventually_atTop.1 (l (a+13*p))
    refine ⟨m, fun i hi j hj => price_split h he ((hx i).sub (hx j)) ((hy i).sub (hy j)) ?_⟩
    rw [show x i - x j + (y i - y j) = x i + y i - (x j + y j) by abel]
    exact (hm i hi).sub_trans (hm j hj).sub_symm
  obtain ⟨w, hw⟩ := c.complete
  have ly : LimZ atTop y (z-w) :=
    (l.sub hw.limZ).congr (.of_forall fun _ => add_sub_cancel_left ..)
  exact ⟨_, _, (closed h.fst).limZ (.of_forall hx) hw.limZ,
    (closed h.snd).limZ (.of_forall hy) ly, (add_sub_cancel ..).symm⟩

omit [ArcTheory] [ElemTheory] [FourierTheory] in
theorem film_disjoint {f g : Film} (h : ∀ u, f u ≠ 0 → g u = 0) :
    filmIP f g = 0 := by
  have e (u : Polar) : kip (f u) (g u) = 0 := by
    by_cases hu : f u = 0
    · rw [hu, kip_zero_left]
    · rw [h u hu, kip_zero_right]
  simp [filmIP, e]

section
variable [PolarTheory] [IntegrationTheory]

omit [FourierTheory] in
theorem kip2_zero_of_nofreq
    (h : RowGood p s) (h' : RowGood p s') (hf : s.r = s'.r)
    (hF : ∀ φ, ¬ Price (-p) (s.F φ - s'.F φ))
    (hx : Tube p s x) (hy : Tube p s' y) :
    kip2 x y = 0 := by
  rw [← filmIP_polar s.r (rad hx h).nice (rad hy h').nice]
  apply film_disjoint
  intro u a
  rw [hf]
  by_contra b
  exact hF _ ((hx.support _ _ _ a).1.sub_symm.sub_trans (hy.support _ _ _ b).1)

theorem kip2_zero_of_rowPair (h : RowPair p s s') (hne : s ≠ s')
    (hx : Tube p s x) (hy : Tube p s' y) :
    kip2 x y = 0 := by
  rw [← filmIP_radiation s.r (rad hx h.fst).nice (rad hy h.snd).nice]
  exact film_disjoint (fun _ a => apart h hne hy
    (screen_core h.fst (radiation_tube h.fst hx) a).1 _)

end

/-! ## Sharp angular disintegration for blends -/

/-- At a fixed screen time the blend is described by a single film. -/
theorem slice (h : RowPair p s s') (t : K) :
    ∃ d, RowGood p d ∧ ∀ x, BlendTube p s s' x →
      ∃ f, ScreenTube p d f ∧ ∀ j : Ang, radiation s.r x (t, j) = f (t, j) := by
  by_cases he : s = s'
  · subst s'
    refine ⟨_, h.fst, ?_⟩
    rintro _ ⟨_, _, hx, hy, rfl⟩
    exact ⟨_, radiation_tube h.fst (hx.add hy), fun _ => rfl⟩
  by_cases ht : High 0 (t-s.τ)
  · refine ⟨_, h.fst, ?_⟩
    rintro _ ⟨_, _, hx, hy, rfl⟩
    exact ⟨_, radiation_tube h.fst hx, fun j => by
      rw [radiation_add, Pi.add_apply, apart h he hy ht, add_zero]⟩
  · refine ⟨_, h.snd, ?_⟩
    rintro _ ⟨x, _, hx, hy, rfl⟩
    refine ⟨_, radiation_tube h.snd hy, fun j => ?_⟩
    have a : radiation s.r x (t, j) = 0 := by
      by_contra g
      exact ht (screen_core h.fst (radiation_tube h.fst hx) g).1
    rw [radiation_add, Pi.add_apply, a, zero_add, h.frame]

theorem slice_hol (h : RowPair p s s') (hx : BlendTube p s s' x) (hy : BlendTube p s s' y)
    (t : K) (u : Ang) :
    Hol (fun j => kip (radiation s.r x (t, j)) (radiation s.r y (t, j))) (disc p u) := by
  obtain ⟨d, hd, k⟩ := slice h t
  obtain ⟨f, hf, ef⟩ := k x hx
  obtain ⟨g, hg, eg⟩ := k y hy
  simp only [ef, eg]
  have a := ((screen_test hd).mp hf.hol).1 t u
  have b := ((screen_test hd).mp hg.hol).1 t u
  exact (a.bilinear b kipLinear).congr (fun _ _ => kip_common ..)

theorem regular_angVal_kip [SpinTheory] [IntegrationTheory]
    (h : RowPair p s s') (hx : BlendTube p s s' x) (hy : BlendTube p s s' y) :
    RegularZ p (angVal (fun z => kip (x z) (y z))) Set.univ := by
  have a := (blend_rad h hx).nice
  have b := (blend_rad h hy).nice
  refine regular_sphere (r := s.r) h.fst.width_pos.le ?_ ?_ ?_
  · exact lifts_angVal (a.ess.softZ.bilinear b.ess.softZ kipLinear).integrableZ
      (kip_phase a.ess.2 b.ess.2)
  · intro u
    simp only [angVal_radiation a b]
    intro j aj m
    refine (Arc.const _).smul (arc_integralZ (fun t _ => slice_hol h hx hy t u aj m) ?_)
    exact fun k _ => (((match_nice _ a).right (j k)).bilinear
      ((match_nice _ b).right (j k)) kipLinear).integrableZ
  · intro n
    obtain ⟨φ, v, hv, rfl⟩ := exists_lon s.r n
    rw [angVal_radiation a b, lon, back_rot, KS2.longitude_z _ hv]
    contrapose!
    intro g
    have e (t : K) : radiation s.r x (t, φ, v) = 0 := by
      obtain ⟨_, hd, k⟩ := slice h t
      obtain ⟨_, hf, ef⟩ := k x hx
      rw [ef]
      by_contra q
      exact g (screen_core hd hf q).2
    simp only [e, kip_zero_left, integralZ_zero, smul_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Radiant
