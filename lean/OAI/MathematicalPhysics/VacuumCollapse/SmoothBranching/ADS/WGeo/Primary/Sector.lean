module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Primary.Compensation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineFitTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreAnalysis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveMachineEngineAD
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierSpace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeEven
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLongitude

/-!
# Packet and sky sectors in the primary problem

Part of reflecting proof; ADS §H. Internal API for the primary solve.
We work with a valid pose and tier. Packets live in the space of
`Test` states; `Nice` states are in the axial carrier sector and
at the natural L² size.

In particular:

* Size and closure lemmas on the subspaces we will use.
* Passing from equal-energy cancellation of the optical field
  to Lipschitz and first-variation estimates.
* Gradient and latitude estimates. A wallet measuring Lipschitz
  size on the sky sector at the natural tier.
* A lemma for lifting the tuning slope.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Primary

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

section

open ZoomCalc Wave Wave.Mem Pack
open Pose

variable [Request] [Design]

/-! ## Tiers -/

abbrev Range (w : ℝ) : Prop := w ∈ Prime.widths

lemma lower_base : 0.999 < base := by price []
lemma upper_base : base < 1 := by price []
lemma positive_base : 0 < base := lt_trans (by norm_num) lower_base
lemma range_base : Range base := ⟨le_rfl, by price []⟩
lemma range_top : Range auxTop := ⟨range_base.2, le_rfl⟩

lemma Range.tier {w} (hw : Range w) : Tier w :=
  ⟨le_trans (by price []) hw.1, hw.2.trans (by price [])⟩

lemma Range.pos {w} (hw : Range w) : 0 < w := positive_base.trans_le hw.1

variable [Book] [Block]

/-- Environment for the packet sector. -/
structure Here (p : Pose) (w : ℝ) : Prop where
  valid : p.Valid
  width : Range w

variable [Loom]

/-- L² size, uniformly on packet rows. -/
def N (q : ℝ) (x : Sheaf) : Prop :=
  ∀ v, Price q (knorm2 (x v))

/-- Axial carrier sector. -/
structure Pure (p : Pose) (w : ℝ) (x : Sheaf) : Prop extends Test p w x where
  axial : Sheaf.Axial wind x
  carrier : Pose.CarrierOnly x

variable {p p' : Pose} {w w' : ℝ} {x y : Sheaf}

lemma Nice.pure (hx : Nice p w x) : Pure p w x := {hx with}

lemma Pure.nice (hx : Pure p w x) (hn : N base x) : Nice p w x :=
  {hx with norm := hn}

lemma Nice.N (hx : Nice p w x) : N base x := hx.norm

lemma Test.here (hx : Test p w x) : Here p w := {hx with}

lemma Here.test (h : Here p w) (hx : Sheaf.Fits p.can false w x) : Test p w x :=
  {h with fits := hx}

/-! ## Geometry -/

variable [PoseTheory]

lemma Here.canopy (h : Here p w) : p.can.Valid true w :=
  (PoseTheory.valid h.valid).mono h.width.1

lemma Here.ready (h : Here p w) : p.can.Ready false w :=
  h.canopy.ready h.width.tier le_top

lemma no_sat (p : Pose) : p.can.flag 0 = 0 := by
  by_contra hn
  obtain ⟨e, he⟩ := (PoseTheory.active p 0).mp hn
  exact PoseTheory.clr_ne_zero e he

lemma Here.deck (h : Here p w) : DeckOK p.can true w where
  tier := h.width.tier
  valid := h.canopy.mono h.width.tier.2
  drop := h.ready.buffered.low
  nosat _ := no_sat _

lemma Test.tight (hx : Test p w x) : Sheaf.Tight p.can false w x :=
  hx.fits.tight hx.here.ready.fits

lemma Test.no_sat (hx : Test p w x) {v} (hv : x v ≠ 0) : v 0 = 0 := by
  by_contra hn
  exact ((hx.fits.shot hv).1.uses hn).2.1 (Primary.no_sat _)

/-- The very short moves preserve tube membership exactly. -/
lemma matched (hp : Price 10 (p - p')) : p.can.Matched p'.can where
  flag := rfl
  frame := by simp [Pose.can]
  time i hi := by
    obtain ⟨e, rfl⟩ := (PoseTheory.active p i).mp hi
    simp only [Pose.can, PoseTheory.color_clr]
    exact hp.fst e.1
  radius := fun _ _ => by simp [Pose.can]
  freq := fun _ _ => by simp [Pose.can]

/-! ## Subspace -/

-- Remaining internal lemmas use this shared set of theories.

variable [FitTheory] [IntegrationTheory] [KIPTheory]
set_option linter.unusedSectionVars false

lemma Here.solid_fits (h : Here p w) : Solid (Sheaf.Fits p.can false w) :=
  Sheaf.solid_fits h.ready.buffered

lemma Test.zero (h : Here p w) : Test p w 0 :=
  h.test .zero

lemma Test.add (hx : Test p w x) (hy : Test p w y) : Test p w (x+y) :=
  hx.here.test (hx.fits.add hy.fits)

lemma Test.neg (hx : Test p w x) : Test p w (-x) :=
  hx.here.test hx.fits.neg

lemma Test.sub (hx : Test p w x) (hy : Test p w y) : Test p w (x-y) :=
  hx.here.test (hx.fits.sub hy.fits)

lemma Test.smul (hx : Test p w x) (u : K) : Test p w (u • x) :=
  hx.here.test (hx.fits.smul _)

lemma Test.widen (hx : Test p w x) (h : Range w') (hw : w ≤ w') : Test p w' x :=
  ⟨hx.valid, h, hx.fits.mono hw⟩

lemma Test.transport (hx : Test p w x) (hp : p'.Valid) (hd : Price 10 (p - p')) :
    Test p' w x :=
  let h : Here p' w := ⟨hp, hx.width⟩
  h.test (hx.fits.transport hx.here.ready.buffered h.ready.buffered (matched hd))

lemma Here.solid (h : Here p w) : Solid (Test p w) := by
  simpa only [show Sheaf.Fits p.can false w = Test p w from
    funext fun _ => propext ⟨h.test, Test.fits⟩] using h.solid_fits

lemma Test.tube (hx : Test p w x) (v) : Tube w (p.can.row false v) (x v) :=
  Canopy.tube_single.mp (hx.tight.tube v)

lemma Test.band (hx : Test p w x) (v) : RadBand w (x v) :=
  hx.tight.rad hx.here.ready v

lemma Test.plain (hx : Test p w x) : Sheaf.Plain x :=
  hx.tight.plain hx.here.ready

lemma Test.int (hx : Test p w x) (v) : IntegrableZ (x v) volumeZ :=
  (hx.band v).band.integrableZ

/-! ## Axial carrier sector -/

abbrev Axial := Sheaf.Axial wind

lemma axial_zero : Axial 0 := fun _ => Sheaf.act_zero ..

lemma axial_add (hx : Axial x) (hy : Axial y) : Axial (x+y) :=
  fun θ => (Sheaf.act_add ..).trans (congrArg₂ _ (hx θ) (hy θ))

lemma axial_smul (hx : Axial x) (a : K) : Axial (a • x) :=
  fun θ => (Sheaf.act_smul ..).trans (congrArg _ (hx θ))

lemma axial_neg (hx : Axial x) : Axial (-x) := by
  rw [←neg_one_smul K]; exact axial_smul hx _

lemma axial_sub (hx : Axial x) (hy : Axial y) : Axial (x-y) := by
  rw [sub_eq_add_neg]; exact axial_add hx (axial_neg hy)

lemma axial_closed : ClosedPack Axial := by
  intro x h θ
  apply eq_of_price
  intro q
  obtain ⟨y, hy, d⟩ := h q
  refine Price.sub_trans ?_ d.sub_symm
  rw [←hy θ]
  intro v z
  simp only [Sheaf.turn, Sheaf.act, rspin, Pi.sub_apply, Pi.smul_apply, ←smul_sub]
  rw [←zero_add q]
  exact Price.smul (by zprice []) (d _ _)

lemma carrier_iff : CarrierOnly x ↔ ∀ v, v ∉ Set.range poseLabel → x v = 0 := by
  constructor
  · intro hx v hv
    by_contra hn
    obtain ⟨e, rfl⟩ := hx v hn
    exact hv ⟨e, rfl⟩
  · intro h v hn
    obtain ⟨e, rfl⟩ := of_not_not (mt (h v) hn)
    exact ⟨e, rfl⟩

lemma carrier_zero : CarrierOnly 0 := carrier_iff.mpr fun _ _ => rfl

lemma carrier_add (hx : CarrierOnly x) (hy : CarrierOnly y) : CarrierOnly (x+y) :=
  carrier_iff.mpr fun v hv => by
    rw [Pi.add_apply, carrier_iff.mp hx v hv, carrier_iff.mp hy v hv, add_zero]

lemma carrier_smul (hx : CarrierOnly x) (a : K) : CarrierOnly (a • x) :=
  carrier_iff.mpr fun v hv => by rw [Pi.smul_apply, carrier_iff.mp hx v hv, smul_zero]

lemma carrier_neg (hx : CarrierOnly x) : CarrierOnly (-x) := by
  rw [←neg_one_smul K]; exact carrier_smul hx _

lemma carrier_sub (hx : CarrierOnly x) (hy : CarrierOnly y) : CarrierOnly (x-y) := by
  rw [sub_eq_add_neg]; exact carrier_add hx (carrier_neg hy)

lemma carrier_closed : ClosedPack CarrierOnly :=
  fun _ h => carrier_iff.mpr fun v hv => eq_of_price fun q =>
    let ⟨_, hy, d⟩ := h q
    carrier_iff.mp hy v hv ▸ Price.apply d v

lemma Pure.zero (h : Here p w) : Pure p w 0 :=
  ⟨.zero h, axial_zero, carrier_zero⟩

lemma Pure.add (hx : Pure p w x) (hy : Pure p w y) : Pure p w (x+y) :=
  ⟨hx.toTest.add hy.toTest, axial_add hx.axial hy.axial, carrier_add hx.carrier hy.carrier⟩

lemma Pure.neg (hx : Pure p w x) : Pure p w (-x) :=
  ⟨hx.toTest.neg, axial_neg hx.axial, carrier_neg hx.carrier⟩

lemma Pure.sub (hx : Pure p w x) (hy : Pure p w y) : Pure p w (x-y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

lemma Pure.smul (hx : Pure p w x) (a : K) : Pure p w (a • x) :=
  ⟨hx.toTest.smul _, axial_smul hx.axial _, carrier_smul hx.carrier _⟩

lemma Here.solid_pure (h : Here p w) : Solid (Pure p w) where
  zero := Pure.zero h
  add := Pure.add
  smul := Pure.smul
  priced hx := h.solid.priced hx.toTest
  closed _ g :=
    ⟨h.solid.closed (fun q => let ⟨_, hy, d⟩ := g q; ⟨_, hy.toTest, d⟩),
     axial_closed (fun q => let ⟨_, hy, d⟩ := g q; ⟨_, hy.axial, d⟩),
     carrier_closed (fun q => let ⟨_, hy, d⟩ := g q; ⟨_, hy.carrier, d⟩)⟩

/-! ## Size -/

variable {q r : ℝ} {a : K}

lemma dim_sp : Nat.card (Cart.Index Sp) = 4 := by
  change Nat.card ((_ : Fin 4) × Unit) = 4
  simp [Nat.card_eq_fintype_card]

lemma N.zero : N q 0 := fun _ => by rw [Pi.zero_apply, knorm2_zero]; exact .zero

lemma N.mono (hx : N q x) (hr : r ≤ q) : N r x := fun v => (hx v).mono hr

lemma N.neg (hx : N q x) : N q (-x) :=
  fun v => by rw [Pi.neg_apply, knorm2_neg]; exact hx v

lemma N.smul (hx : N q x) (ha : Price r a) : N (r+q) (a • x) :=
  fun v => by rw [Pi.smul_apply, knorm2_smulK]; exact ha.abs.mul (hx v)

lemma Test.addN (hx : Test p w x) (hy : Test p w y)
    (px : N q x) (py : N q y) : N q (x+y) :=
  fun v => (hx.int v).price_knorm2_add (hy.int v) (px v) (py v)

lemma Test.subN (hx : Test p w x) (hy : Test p w y)
    (px : N q x) (py : N q y) : N q (x-y) :=
  sub_eq_add_neg x y ▸ hx.addN hy.neg px py.neg

lemma Test.price_of_N (hx : Test p w x) (px : N q x) : Price (q-3) x := by
  intro v
  have h := (hx.band v).band.price_of_price_knorm2 (px v)
  rw [dim_sp] at h
  exact h.mono (by karith [hx.here.width.tier.2])

lemma Test.N_of_price (hx : Test p w x) (px : Price q x) : N (q-3) x := by
  intro v
  have h := (hx.band v).band.price_knorm2 (px v)
  rw [dim_sp] at h
  exact h.mono (by karith [hx.here.width.tier.2])

lemma Nice.zero (h : Here p w) : Nice p w 0 :=
  (Pure.zero h).nice .zero

lemma Nice.price (hx : Nice p w x) : Price (-3) x :=
  (hx.toTest.price_of_N hx.N).mono (by karith [positive_base])

lemma Nice.add (hx : Nice p w x) (hy : Nice p w y) : Nice p w (x+y) :=
  (hx.pure.add hy.pure).nice (hx.addN hy.toTest hx.N hy.N)

lemma Nice.neg (hx : Nice p w x) : Nice p w (-x) :=
  hx.pure.neg.nice hx.N.neg

lemma Nice.sub (hx : Nice p w x) (hy : Nice p w y) : Nice p w (x-y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

lemma Nice.smul (hx : Nice p w x) (ha : Price 0 a) : Nice p w (a • x) :=
  (hx.pure.smul _).nice (zero_add base ▸ hx.N.smul ha)

lemma Nice.line (hx : Nice p w x) (hy : Nice p w y) {t} (ht : t ∈ delta) :
    Nice p w (x + t • y) :=
  hx.add (hy.smul (mem_delta.mp ht).price)

lemma Nice.widen (hx : Nice p w x) (hw' : Range w') (hw : w ≤ w') : Nice p w' x :=
  {hx with toTest := hx.toTest.widen hw' hw}

/-! ## Energy polarization -/

section
omit [Book] [Loom] [PoseTheory] [FitTheory] [IntegrationTheory] [KIPTheory]

lemma dens_add (V : KS2 → KC) (x y : Rad) :
    mADens V (x+y) = mADens V x + mADens V y := by
  funext z
  simp only [mADens, Pi.add_apply, smul_add]

lemma dens_smul (V : KS2 → KC) (a : K) (x : Rad) :
    mADens V (a • x) = a • mADens V x := by
  funext z
  simp only [mADens, Pi.smul_apply]
  rw [smul_comm _ a, smul_comm _ a]

def mixed (x y : Rad) : K :=
  (kip2 x (mADens 1 y)).re + (kip2 y (mADens 1 x)).re

lemma mass_line (x y : Rad) (t : K) :
    waveMass (x + t • y) =
      waveMass x + t * (mixed x y + t * waveMass y) := by
  simp only [waveMass, mixed, dens_add, dens_smul, kip2_add_left, kip2_add_right, kip2_real_left,
    kip2_real_right, KC.add_re, KC.smul_re]
  karith

lemma mass_dif (x y : Rad) :
    HasDifZ (fun t : K => waveMass (x + t • y)) 0 1 (mixed x y) := by
  have i : HasDifZ (fun t : K => t) 0 1 1 := .id
  simpa [mass_line] using
    (HasDifZ.const (waveMass x)).add (i.mul
      ((HasDifZ.const (mixed x y)).add (i.mul (.const (waveMass y)))))

lemma mass_sub (x y : Rad) (t : K) :
    waveMass (x + t • y) - waveMass (x + t • (-y)) = 2*t*mixed x y := by
  rw [smul_neg, ←neg_smul, mass_line, mass_line]
  karith

end

/-! ## Compensation gain

Here we exploit the equal-mass cancellation from the flat-optics
estimates. We apply it to $x \pm ty$ with vanishing mixed energy,
so the gain passes through the Lipschitz and derivative calculations.
-/

variable [Through] [Preset] [WeatherTheory]

private lemma estimate (hx : Nice p w x) (hy : Nice p w y)
    (h : ∀ v, mixed (x v) (y v) = 0) (t) (ht : t ∈ delta) :
    Price 0.7 (compensator (x + t • y) - compensator (x + t • (-y))) :=
  WeatherTheory.cancel (hx.line hy ht) (hx.line hy.neg ht) (fun v =>
    sub_eq_zero.mp (by
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, mass_sub, h, mul_zero]))

variable [ArcTheory]

/-- Gain on the short secant. -/
lemma cancel_secant (hx : Nice p w x) (hy : Nice p w y)
    (h : ∀ v, mixed (x v) (y v) = 0)
    (ha : Arc (fun t => compensator (x + t • y)))
    (hb : Arc (fun t => compensator (x + t • (-y))))
    {t : K} (hq : 0 < q) (ht : Price q t) :
    Price (q + 0.7) (compensator (x + t • y) - compensator (x + t • (-y))) := by
  intro n
  have g := (ha.gsub hb).apply n
  have u := g.price_sub (fun s hs => estimate hx hy h s hs n)
    (ht.high hq) zero_mem_delta (q := q) (by rwa [sub_zero])
  rwa [zero_smul, zero_smul, sub_self, Pi.zero_apply, sub_zero, add_comm] at u

/-- Gain on the derivative. -/
lemma cancel_dif (hx : Nice p w x) (hy : Nice p w y)
    (h : ∀ v, mixed (x v) (y v) = 0)
    (ha : Arc (fun t => compensator (x + t • y)))
    (hb : Arc (fun t => compensator (x + t • (-y))))
    {G} (hd : HasDifZ compensator x y G) :
    Price 0.7 G := by
  intro n
  have hd' := hd.dir_smul (-1)
  rw [neg_one_smul, neg_one_smul] at hd'
  have d := ((hasDifZ_line_iff.mpr hd).sub (hasDifZ_line_iff.mpr hd')).apply n
  have g := ((ha.gsub hb).apply n).price_difZ
    (fun s hs => estimate hx hy h s hs n) zero_mem_delta Price.one
  rw [d.difZ, Pi.sub_apply, Pi.neg_apply, sub_neg_eq_add, ←two_mul] at g
  zprice [g]

/-- Gain for states of equal energies. -/
lemma cancel_lip
    (arc : ∀ x y, Nice p w x → Nice p w y →
      Arc (fun t => compensator (x + t • y)))
    (hx : Nice p w x) (hy : Nice p w y)
    (h : ∀ v, waveMass (x v) = waveMass (y v))
    (hq : N (base + q) (x-y)) :
    Price (q + 0.7) (compensator x - compensator y) := by
  rcases le_or_gt q 0 with hr|hr
  · exact (WeatherTheory.cancel hx hy h).mono (by karith [hr])
  let m := (2:K)⁻¹ • (x+y)
  let z := mon (-q) • (2:K)⁻¹ • (x-y)
  have b : Price 0 (2:K)⁻¹ := by zprice []
  have hm : Nice p w m := (hx.add hy).smul b
  have hz : Nice p w z :=
    (((hx.pure.sub hy.pure).smul _).smul _).nice
      (((hq.smul b).smul (Price.mon (-q))).mono (by karith))
  have l : m + mon q • z = x := by
    dsimp only [m, z]
    rw [mon_neg, smul_inv_smul₀ (mon_pos _).ne']
    module
  have r : m + mon q • (-z) = y := by
    dsimp only [m, z]
    rw [mon_neg, smul_neg, smul_inv_smul₀ (mon_pos _).ne']
    module
  rw [←l, ←r] at h ⊢
  refine cancel_secant hm hz (fun v => ?_) (arc _ _ hm hz) (arc _ _ hm hz.neg) hr (.mon _)
  exact (mul_eq_zero.mp ((mass_sub ..).symm.trans (sub_eq_zero.mpr (h v)))).resolve_left (by zprice [])

end

open ZoomCalc Wave Wave.Mem Pack

/-! ## The sky sector

Even, axial. Mean and mean-free projection; gradient estimates; closure.
Here `SmoothZ` is unrestricted tier and `RegularZ` fixed tier.
-/

variable [Request] [Design] [Block]

structure Cap (w : ℝ) (v : Sky) : Prop where
  even : EvenZ w v
  axial : KS2.Axial v

def mean (v : Sky) : K := integralZ kProb2 v

def free (v : Sky) : Sky := fun n => v n - mean v

variable {w w' q : ℝ} {u v : Sky}

lemma Cap.const (a : K) : Cap w (fun _ => a) := ⟨.const _, .const _⟩
lemma Cap.zero : Cap w 0 := .const 0

-- Common context for sky lemmas below.

set_option linter.unusedSectionVars false
variable [ArcTheory] [KmanTheory] [KBridgeTheory] [GenericTheory] [IntegrationTheory]

lemma Cap.add (hu : Cap w u) (hv : Cap w v) : Cap w (u+v) :=
  ⟨hu.even.add hv.even, hu.axial.add hv.axial⟩

lemma Cap.neg (hu : Cap w u) : Cap w (-u) :=
  ⟨hu.even.neg, hu.axial.neg⟩

lemma Cap.sub (hu : Cap w u) (hv : Cap w v) : Cap w (u-v) :=
  ⟨hu.even.sub hv.even, hu.axial.sub hv.axial⟩

lemma Cap.smul (hu : Cap w u) (a : K) : Cap w (a • u) :=
  ⟨hu.even.smul a, hu.axial.smul a⟩

lemma Cap.free (hu : Cap w u) : Cap w (free u) :=
  hu.sub (.const _)

lemma mean_const (a : K) : mean (fun _ => a) = a := by
  rw [mean, integralZ_const, kProb2, kProb_mass, one_smul]

lemma mean_add (u v) : mean (u+v) = mean u + mean v := integralZ_add ..

lemma mean_sub (u v) : mean (u-v) = mean u - mean v := integralZ_sub ..

lemma mean_smul (a : K) (u) : mean (a • u) = a • mean u := integralZ_smul ..

lemma mean_free (u) : mean (free u) = 0 := by
  change mean (u - fun _ => mean u) = 0
  rw [mean_sub, mean_const, sub_self]

lemma Cap.even_free (hu : Cap w u) : EvenZ0 w (Primary.free u) :=
  ⟨hu.free.even, mean_free _⟩

lemma price_mean (hu : Lifts u) (hq : Price q u) : Price q (mean u) :=
  zero_add q ▸ price_integralZ_finite
    (by rw [kProb2, kProb_mass]; exact .one) hu (fun n _ => hq n)

lemma price_free (hu : Lifts u) (hq : Price q u) : Price q (free u) :=
  fun n => (hq n).sub (price_mean hu hq)

lemma arc_mean {u : K → Sky} (hu : Arc u) (hl : ∀ t ∈ delta, Lifts (u t)) :
    Arc (fun t => mean (u t)) :=
  arc_integralZ_finite (fun _ _ => hu.apply _) hl

lemma mean_mono (hu : Lifts u) (hv : Lifts v) (h : u ≤ v) : mean u ≤ mean v :=
  integralZ_mono_finite (by rw [kProb2, kProb_mass]; exact zero_le_one)
    hu hv (fun n _ => h n)

lemma mean_level (hu : Lifts u) (h : ∀ n, Limited (u n)) : |mean u| ≤ K.logSize := by
  have g (n) : -K.logSize ≤ u n ∧ u n ≤ K.logSize := by
    obtain ⟨r, hr⟩ := h n
    exact abs_le.mp (((hr.abs.lt (.real _) (lt_add_one _)).trans (K.real_lt_logSize _)).le)
  exact abs_le.mpr ⟨mean_const (-K.logSize) ▸ mean_mono (.const _) hu (fun _ => (g _).1),
    mean_const K.logSize ▸ mean_mono hu (.const _) (fun _ => (g _).2)⟩

open Filter

omit [Request] [Design] [Block] [ArcTheory] [KmanTheory] [KBridgeTheory] [GenericTheory] [IntegrationTheory] in
lemma closed_of_limit {X : Type} [Prices X] {P : X → Prop}
    [AddCommGroup X] [PriceGroup X]
    (h : ∀ {s x}, (∀ n, P (s n)) → Convs s x → P x) : ClosedPack P := by
  intro x g
  choose s hs he using fun n : ℕ => g n
  exact h hs fun r => (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)).mono
    (fun n hn => (he n).sub_symm.mono hn)

lemma priced_sky (hu : Lifts u) : ∃ q, Price q u :=
  let ⟨q, h⟩ := (kProb2.compact_set.image hu).exists_price
  ⟨q, fun n => h _ ⟨n, trivial, rfl⟩⟩

lemma solid_even (w) : Solid (EvenZ w) where
  zero := .zero
  add := EvenZ.add
  smul := EvenZ.smul
  priced h := priced_sky h.lifts
  closed := closed_of_limit (fun h hs => .limit hs (.of_forall h))

lemma solid_cap (w) : Solid (Cap w) where
  zero := .zero
  add := Cap.add
  smul := Cap.smul
  priced h := priced_sky h.even.lifts
  closed := closed_of_limit (fun h hs =>
    ⟨.limit hs (.of_forall fun n => (h n).even), .limit hs (.of_forall fun n => (h n).axial)⟩)

lemma raw_cap (hu : RawSky u) : Cap base u := ⟨hu.even, hu.axial⟩

lemma raw_level {b : K} {W : Sky} (hu : RawSky u) (hl : ∀ n, Limited (u n))
    (hb : b = -mean u) (hW : ∀ n, W n = u n + b) :
    EvenZ0 base W ∧ KS2.Axial W ∧ |b| ≤ K.logSize := by
  subst b
  rw [show W = free u from funext fun n => by rw [free, hW, sub_eq_add_neg], abs_neg]
  exact ⟨(raw_cap hu).even_free, (raw_cap hu).free.axial, mean_level hu.even.lifts hl⟩

lemma Cap.weaken (hu : Cap w u) (h : w ≤ w') : Cap w' u :=
  ⟨⟨hu.even.even, hu.even.reg.weaken h⟩, hu.axial⟩

/-! ## Gradient -/

abbrev Reg (w : ℝ) (u : Sky) := RegularZ w u Set.univ

lemma Cap.reg (hu : Cap w u) : Reg w u := hu.even.reg

lemma dot_cross (x y z : Fin 3 → K) :
    x ⬝ᵥ cross3 y z = y ⬝ᵥ cross3 z x := by
  simp only [dotProduct, Fin.sum_univ_three, cross3, arr3_0, arr3_1, arr3_2]
  karith

open KS2 (grad)

lemma grad_dir (hu : Reg w u) (n) (a) :
    HasDifZ (fun x => u (KSph.toSph x)) n.val a (a ⬝ᵥ grad u n) := by
  rw [grad, dot_cross, dotProduct_comm]
  exact hasDifZ_pull_ks2 (hu.hol n trivial) _

lemma grad_has (hu : Reg w u) (n) (i) :
    HasDifZ (fun x => u (KSph.toSph x)) n.val (Pi.single i 1) (grad u n i) := by
  simpa using grad_dir hu n (Pi.single i 1)

lemma grad_const (a : K) : grad (fun _ => a) = 0 := by
  funext n i
  exact (grad_has (w := 0) (.const a) n i).uniq (.const a)

lemma grad_add (hu : Reg w u) (hv : Reg w v) :
    grad (u+v) = grad u + grad v := by
  funext n i
  exact (grad_has (hu.add hv) n i).uniq ((grad_has hu n i).add (grad_has hv n i))

lemma grad_sub (hu : Reg w u) (hv : Reg w v) :
    grad (u-v) = grad u - grad v := by
  funext n i
  exact (grad_has (hu.sub hv) n i).uniq ((grad_has hu n i).sub (grad_has hv n i))

lemma grad_neg (hu : Reg w u) : grad (-u) = -grad u := by
  funext n i
  exact (grad_has hu.neg n i).uniq (grad_has hu n i).neg

lemma grad_smul (hu : Reg w u) (a : K) : grad (a • u) = a • grad u := by
  funext n i
  exact (grad_has ((RegularZ.const a).smul hu) n i).uniq ((grad_has hu n i).const_smul a)

lemma grad_free (hu : Reg w u) : grad (free u) = grad u := by
  rw [show free u = u - fun _ => mean u from rfl]
  rw [grad_sub hu (.const _), grad_const, sub_zero]

private lemma cross_price {x y : Fin 3 → K} (hx : Price q x) (hy : Price 0 y) :
    Price q (cross3 x y) := by
  intro i; rw [← add_zero q]; fin_cases i
  all_goals exact Price.sub ((hx _).mul (hy _)) ((hx _).mul (hy _))

lemma grad_price (hu : Reg w u) (hw : 0 ≤ w) (hq : Price q u) :
    Price (q-w) (grad u) := by
  intro n
  refine cross_price (fun i => ?_) (exactPrice_ksph_val n).price
  simpa using WidthOp.price (D := kRderiv i) hw (hu.hol n trivial) (fun m _ => hq m) n mem_kBall

private lemma cross_regular {f g : KS2 → Fin 3 → K}
    (hf : RegularZ w f Set.univ) (hg : RegularZ w g Set.univ) :
    RegularZ w (fun n => cross3 (f n) (g n)) Set.univ := by
  apply RegularZ.pi; intro i; fin_cases i
  all_goals exact ((hf.apply _).mul (hg.apply _)).sub ((hf.apply _).mul (hg.apply _))

lemma grad_regular (hu : Reg w u) (hw : 0 ≤ w) :
    RegularZ w (grad u) Set.univ :=
  cross_regular (.pi fun i => RegularZ.op (kRderiv i) hu hw) ((tightZ_ksph_val _).regularZ hw)

private lemma cross_arc {f g : K → Fin 3 → K} (hf : Arc f) (hg : Arc g) :
    Arc (fun t => cross3 (f t) (g t)) := by
  intro i; fin_cases i
  all_goals exact ((hf.apply _).mul (hg.apply _)).sub ((hf.apply _).mul (hg.apply _))

lemma grad_arc (hw : 0 ≤ w) {u : K → Sky}
    (hu : ∀ t ∈ delta, Reg w (u t)) (ha : Arc u) :
    Arc (fun t => grad (u t)) :=
  fun n => cross_arc (fun i =>
    WidthOp.arc (D := kRderiv i) hw (fun t ht => (hu t ht).hol n trivial)
      (fun m _ => ha.apply m) n mem_kBall) (.const _)

/-! ## Lipschitz-size wallet on sky -/

attribute [local irreducible] KS2.grad

lemma grad_limit {s : ℕ → Sky} (hw : 0 ≤ w)
    (h : Convs s u) (hs : ∀ᶠ n in atTop, Reg w (s n)) (hu : Reg w u) :
    Convs (fun n => grad (s n)) (grad u) := by
  intro q
  filter_upwards [hs, h (q+w)] with n hn he
  rw [←grad_sub hn hu, ←add_sub_cancel_right q w]
  exact grad_price (hn.sub hu) hw he

/-- Wallet grading by size of value and gradient at the natural tier.
The unit ball is the raw sky. -/
def cash : Wallet Sky where
  val q v := Cap base v ∧ Price q v ∧ Price q (grad v)
  law := {
    zero := ⟨.zero, .zero, by rw [show grad 0 = 0 from grad_const 0]; exact .zero⟩
    add hx hy := ⟨hx.1.add hy.1, hx.2.1.add hy.2.1, by
      rw [grad_add hx.1.reg hy.1.reg]; exact hx.2.2.add hy.2.2⟩
    smul ha hx := ⟨hx.1.smul _, ha.smul hx.2.1, by
      rw [grad_smul hx.1.reg]; exact ha.smul hx.2.2⟩
    mono hx h := ⟨hx.1, hx.2.1.mono h, hx.2.2.mono h⟩
    close h := ⟨(h _ (sub_one_lt _)).1, .close fun _ he => (h _ he).2.1,
      .close fun _ he => (h _ he).2.2⟩
    bound hx := hx.2.1
    limit h g :=
      let hx := (solid_cap base).limit h (g.mono fun _ => And.left)
      let k := grad_limit positive_base.le h (g.mono fun _ hv => hv.1.reg) hx.reg
      ⟨hx, h.price (g.mono fun _ hv => hv.2.1), k.price (g.mono fun _ hv => hv.2.2)⟩
  }

lemma cash_raw : cash 0 u ↔ RawSky u :=
  ⟨fun h => ⟨h.1.even, h.1.axial, h.2.1, h.2.2⟩,
   fun h => ⟨raw_cap h, h.price, h.grad⟩⟩

lemma Cap.cash_has (hu : Cap base u) : cash.Has u :=
  let ⟨_, hq⟩ := priced_sky hu.even.lifts
  ⟨_, hu, hq.mono (sub_le_self _ positive_base.le), grad_price hu.reg positive_base.le hq⟩

lemma cash_free (h : cash q u) : cash q (free u) :=
  ⟨h.1.free, price_free h.1.even.lifts h.2.1, grad_free h.1.reg ▸ h.2.2⟩

lemma raw_zero : RawSky 0 := cash_raw.mp .zero

lemma raw_complete : CompleteZ {u | RawSky u} :=
  .of_closed (fun _ _ h hc =>
    cash_raw.mp (.limit hc (.of_forall fun n => cash_raw.mpr (h n))))

lemma raw_neg (h : RawSky u) : RawSky (-u) := cash_raw.mp (cash_raw.mpr h).neg

/-! ## Latitude variations

We use these for the finite crossing (the equatorial slope
lifts) and for later angular pairings.
-/

variable [ElemTheory]

open KS2 (longitude)

private def lon (t : K) := (longitude 0 t).val

private lemma lon_arc : Arc lon := by
  have h : Arc (fun t => K.sqrt (1-t^2)) :=
    Arc.sqrt (p := 0) ((Arc.const 1).sub (.pow .id 2))
      (by zprice []) (by intro t ht; zprice [ht])
  refine Arc.congr (f := fun t => arr3 (_ * K.cos 0) (_ * K.sin 0) t)
    ?_ (fun t ht => (KS2.longitude_val 0 t (KS2.equator_abs_lt_one ht).le).symm)
  intro i; fin_cases i
  · exact h.mul (.const _)
  · exact h.mul (.const _)
  · exact Arc.id

private lemma lon_lift : Lifts (longitude 0) :=
  ⟨fun [_] => S2.longitude 0, fun _ _ _ h => Reads.zero.longitude h⟩

attribute [local semireducible] KS2.grad

private lemma lon_dif (hu : Reg w u) (z : K) (hz : z ∈ delta) :
    HasDifZ (fun t => u (longitude 0 t)) z 1
      (difZ lon z 1 ⬝ᵥ grad u (longitude 0 z)) := by
  rw [grad, dot_cross, dotProduct_comm]
  exact (hu.hol _ trivial).hasDifZ_comp_ks2 (lon_arc.hasDifZ hz _)

private lemma lon_difference (h : Cap w u) (hp : Price 0 (grad u))
    {a b : K} (ha : a ∈ delta) (hb : b ∈ delta) (hab : a < b) (hd : Price q (b-a)) :
    Price q (u (longitude 0 b) - u (longitude 0 a)) := by
  have g : Set.Ioo a b ⊆ delta := by
    intro t ht
    rcases le_total 0 t with hl | hl
    · exact High.of_abs_le hb (by rw [abs_of_nonneg hl]; exact ht.2.le.trans (le_abs_self _))
    · exact High.of_abs_le ha (by rw [abs_of_nonpos hl]; exact (neg_le_neg ht.1.le).trans (neg_le_abs _))
  obtain ⟨z, hz, e⟩ := mean_valueZ hab
    (h.even.lifts.comp (lon_lift.mono (Set.subset_univ _)) (Set.mapsTo_univ ..))
    (fun z hz => lon_dif h.reg z (g hz))
  rw [e, ←zero_add q]
  have hdz : Price 0 (difZ lon z 1) :=
    zero_add (0:ℝ) ▸ lon_arc.price_difZ (fun t _ => (exactPrice_ksph_val _).price) (g hz) .one
  apply Price.mul _ hd
  exact Price.sum (fun i _ => zero_add (0:ℝ) ▸ (hdz i).mul (hp _ i))

lemma Cap.equator (hu : Cap w u) (hp : Price 0 (grad u)) {z : K} (hq : 0 < q)
    (hz : Price q z) :
    Price q (u (longitude 0 z) - u (longitude 0 0)) := by
  rcases lt_trichotomy z 0 with g | rfl | g
  · exact (lon_difference hu hp (hz.high hq) zero_mem_delta g (zero_sub z ▸ hz.neg)).sub_symm
  · rw [sub_self]; exact .zero
  · exact lon_difference hu hp zero_mem_delta (hz.high hq) g (by rwa [sub_zero])

/-! ## Slope -/

private lemma lift_lon_dif {P R : Type} [Reps P R] {S : Set P} {f : P → Sky}
    (hw : 0 ≤ w) (h : ∀ p ∈ S, Reg w (f p))
    (hl : LiftsOn (fun z : P × KS2 => f z.1 z.2) {z | z.1 ∈ S}) :
    LiftsOn (fun p => difZ (fun t => f p (longitude 0 t)) 0 1) S := by
  let d := cross3 (lon 0) (difZ lon 0 1)
  let n := longitude 0 0
  have l (i) : LiftsOn (fun p => kRderiv i (f p) n) S :=
    (LiftOp.liftsOn (D := kRderiv i) (f := f) (s := {z | z.1 ∈ S}) hw (fun _ _ hp _ _ => hp)
      (fun p m hp => (h p hp).hol m trivial) hl).comp (f := fun p => (p, n))
        (.pair .id (.const n)) (fun _ hp => hp)
  have lf := LiftsOn.sum (s := Finset.univ) (fun i _ => (LiftsOn.const (d i)).smul (l i))
  exact lf.congr fun p hp => ((h p hp).hol n trivial |>.hasDifZ_comp_ks2 (g := longitude 0)
    (lon_arc.hasDifZ zero_mem_delta 1)).difZ.symm

lemma lift_slope [Book] [Loom] {x : Pose → Sheaf}
    (h : ∀ p ∈ valid, RegularZ base (afWind (x p)) Set.univ)
    (l : LiftsOn (fun z : Pose × KS2 => afWind (x z.1) z.2) {z | z.1 ∈ valid}) :
    LiftsOn (fun p => slopeAt (x p)) valid := by
  let a := (K.real (book.factor * target))⁻¹
  refine lift_lon_dif (f := fun p => aftilt (x p)) positive_base.le ?_ ?_
  · intro p hp
    have g := (RegularZ.const a).smul (h p hp)
    have n := (tightZ_ksph_val 2).regularZ positive_base.le
    exact (g.apply 2).sub ((RegularZ.sum (f := fun t i => (a • afWind (x p) t) i * t.val i)
      (fun i _ => (g.apply i).mul (n.apply i))).mul (n.apply 2))
  · have g := (LiftsOn.const a).smul l
    have n : LiftsOn (fun z : Pose × KS2 => z.2.val) {z | z.1 ∈ valid} :=
      (tightZ_ksph_val 2).lifts_univ.comp LiftsOn.id.snd (Set.mapsTo_univ ..)
    exact (g.apply 2).sub ((LiftsOn.sum (s := Finset.univ)
      (fun i _ => (g.apply i).mul (n.apply i))).mul (n.apply 2))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Primary
