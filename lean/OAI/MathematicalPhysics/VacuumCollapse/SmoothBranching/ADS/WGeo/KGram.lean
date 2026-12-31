module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Gates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStableLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Piano
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.BlueGram
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreJump
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.SiteSum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Footing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Primary.Fees
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Lace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIInstall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.MicroLees
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemCellar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Primary cell: compact generator response

Part of reflecting proof (ADS §§H–J). Here we prove quantitative
faithfulness for all four compact generators on the primary in radiation
space. This uses orthogonality: the ideal primary has separated carrier
packets. To demonstrate faithfulness on one packet, we use KT:
a compact generator acting trivially would give a relation among
the pin columns.

We then prove `Footing` (below) by diagonal expansion across all
cells, and interpolation in the energy moments.
Lastly we transfer to real launch amplitudes for `BlueGram`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.KGram

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open ZoomCalc Wave Pack
open scoped ZoomCalc.Fast.Table ZoomCalc.Fast

-- Shared assumptions.

set_option linter.unusedSectionVars false

section

variable [Zoom]

abbrev Key := K × (Fin 3 → K)

/-- Action (momentum convention) at packet level.
The first coordinate acts as width × compact energy. -/
def play (u : K) (k : Key) (x : Rad) : Rad :=
  k.1 • rEnergy u x + rang k.2 x

variable [IntegrationTheory] [KIPTheory] [TubeTheory] [MomentTheory] [InstallTheory]
variable {x y : Rad} {p q : ℝ}

lemma play_sub (hx : SoftZ x) (hy : SoftZ y) (u k) :
    play u k (x-y) = play u k x - play u k y := by
  unfold play
  rw [(energy_laws.lin _).sub hx hy, (ang_laws.lin _).sub hx hy, smul_sub, sub_add_sub_comm]

lemma rang_zero (hx : SoftZ x) : rang 0 x = 0 := by
  simpa using ang_laws.param hx 0 0 0 0

lemma play_key (hx : SoftZ x) (u k) (a : K) :
    play u (a • k) x = a • play u k x := by
  have eq : rang (a • k.2) x = a • rang k.2 x := by
    simpa using ang_laws.param hx k.2 0 a 0
  simp only [play, Prod.smul_fst, Prod.smul_snd, eq, smul_eq_mul, mul_smul, smul_add]

lemma play_rad (hx : RadBand p x) (u k) : RadBand p (play u k x) :=
  ((energy_laws.rad hx u).smulK _).add (ang_laws.rad hx _)

lemma play_tube {s} (hs : RowGood p s) (hx : Tube p s x) (u k) : Tube p s (play u k x) :=
  ((energy_laws.tube hs hx u).smulK _).add (ang_laws.tube hs hx _)

lemma play_price (hx : RadBand p x) (px : Price q x) {u : K} (pu : Price 0 u)
    {r : ℝ} {k : Key} (pk : Price r k) : Price (r+q-2*p) (play u k x) :=
  ((pk.1.smul (energy_laws.price hx.band pu px)).mono (by linarith only)).add
    (ang_laws.price hx.band pk.2 px)

lemma play_adj (hx : SoftZ x) (hy : SoftZ y) (u k) :
    kip2 x (play u k y) = kip2 (play u k x) y := by
  rw [play, kip2_add_right, kip2_real_right, energy_laws.adj hy hx, ang_laws.adj hy hx,
      play, kip2_add_left, kip2_real_left]

lemma dim : Nat.card (Cart.Index Sp) = 4 := by
  change Nat.card ((_ : Fin 4) × Unit) = 4
  simp [Nat.card_eq_fintype_card]

private lemma cost : q-2*p ≤ q - (Nat.card (Cart.Index Sp) : ℝ)*p/2 := by
  rw [dim]
  linarith only

lemma norm_price (hx : RadBand p x) (px : Price q x) : Price (q-2*p) (knorm2 x) :=
  (hx.band.price_knorm2 px).mono cost

lemma of_norm_price (hx : RadBand p x) (px : Price q (knorm2 x)) : Price (q-2*p) x :=
  (hx.band.price_of_price_knorm2 px).mono cost

lemma kip_price (hx : RadBand p x) (px : Price q x)
    (hy : RadBand p y) {r} (py : Price r y) :
    Price ((q-2*p)+(r-2*p)) (kip2 x y) :=
  hx.band.integrableZ.price_kip2 hy.band.integrableZ (norm_price hx px) (norm_price hy py)

lemma energy_zero : rEnergy 0 x = mADens 1 x := by
  funext z
  simp [rEnergy, mADens]

end

open Wave.Mem

variable [Request] [Design] [Book] [Block] [Loom] [Through] [Prime]
  [IntegrationTheory] [KIPTheory] [TubeTheory] [MomentTheory] [InstallTheory]
  [ArcTheory] [ElemTheory] [GenericTheory] [PoseTheory] [UniformPair] [QuadTheory] [SobTheory] [CLogTheory]
  [PrimeKT] [PrimeLaws] [CellarTheory]

open WGeo.Prime Pose

def choir (φ : Word) : Rad :=
  fun z => ∫ᶻ w, KC.phase (φ ⬝ᵥ w) • stem.X w z ∂gridZ

/-! ## First packet and the pin columns -/

abbrev row (e) := (Wrap.atPose pose e).row
abbrev carrier (e : Side) := stem.X (poseLabel e)
abbrev wing := stem.wave 1

lemma wing_eq : wing = carrier (major 0) := by
  simp only [carrier, poseLabel, PoseTheory.first]
  rfl

lemma row_good (e) : RowGood (1-a₀) (row e) :=
  (Wrap.pose_valid PrimeLaws.valid e).row Wrap.width

lemma carrier_tube (e) : Tube (1-a₀) (row e) (carrier e) := by
  obtain ⟨_, _, ha, hb, h⟩ := PrimeLaws.fits.tube (poseLabel e) _ le_rfl (.inl (Wrap.label_zero e))
  rw [row, Wrap.pose_row, ←PrimeLaws.can, carrier, h]
  exact ha.add hb

lemma wing_band : RadBand (1-a₀) wing := by
  rw [wing_eq]
  exact (carrier_tube _).rad (row_good _)

lemma wing_price : Price (-c 29) wing :=
  (Bud.price_iff.mp PrimeLaws.price).2.2.2.2.2 _

lemma pin_one : stem.Pin 1 := PrimeKT.perfect.pin_one

lemma mass_price : ExactPrice 0 (waveMass wing) := PrimeKT.perfect.mass pin_one.1

abbrev lever := stem.can.impact 1

lemma lever_price : ExactPrice 0 lever := by
  rw [lever, PrimeLaws.can, ←PoseTheory.first, PoseTheory.impact]
  exact PoseTheory.beta_price _

lemma components (w : Fin 3 → K) :
    w 0 • stem.body 0 + w 1 • stem.body 1 + w 2 • stem.body 2 = w := by
  apply Eq.trans _ (Wrap.rotate_one w)
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Stem.body, PrimeLaws.can, Pose.can,
             Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp only [mul_comm]

def rake (w : Fin 3 → K) : Fin 4 → K :=
  arr4 0 (w 2 * lever) (-(w 1 * lever)) (w 0 * lever)

def tip (α : Fin 4 → K) : Rad :=
  ∑ i, α i • stem.pinOp 1 wing i

lemma spindle (k : Key) :
    play 0 k wing = (k.1 + rake k.2 1) • mADens 1 wing + tip (rake k.2) := by
  have e := ang_laws.param wing_band.ess.1
    (k.2 0 • stem.body 0 + k.2 1 • stem.body 1) (stem.body 2) 1 (k.2 2)
  rw [one_smul, one_smul, components, ang_laws.param wing_band.ess.1] at e
  rw [play, energy_zero, e, tip, Fin.sum_univ_four]
  change _ = (k.1 + k.2 2 * lever) • _ + ((0:K) • _ +
    (k.2 2 * lever) • (lever⁻¹ • rang (stem.body 2) wing - mADens 1 wing) +
    (-(k.2 1 * lever)) • (-(lever⁻¹ • rang (stem.body 1) wing)) +
    (k.2 0 * lever) • lever⁻¹ • rang (stem.body 0) wing)
  simp only [zero_smul, zero_add, add_smul, mul_smul, neg_smul, smul_sub, smul_neg, neg_neg,
    smul_inv_smul₀ lever_price.ne_zero]
  abel

lemma tip_orth (α : Fin 4 → K) : (kip2 wing (tip α)).re = 0 := by
  rw [tip, kip2_sum_right, KC.re_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h := PrimeLaws.pins 1 i
  rw [Stem.pins, ite_eq_left pin_one] at h
  have z : (kip2 wing (stem.pinOp 1 wing i)).re = 0 :=
    (div_eq_zero_iff.mp h).resolve_right mass_price.ne_zero
  rw [kip2_real_right, KC.smul_re, z, mul_zero]

/-!
If a combination of pin moments is small **acting on the wing**,
its coefficients are small. Feed a pure column input to KT;
its output has only a single-label packet entry.
-/

def comb (α : Fin 4 → K) : Aux := ⟨0, Pi.single 1 α, 0⟩

lemma comb_cols (α) :
    stem.cols (comb α) = Pi.single (Stem.car 1) ((waveMass wing)⁻¹ • tip α) := by
  simp only [Stem.cols, comb, Pi.zero_apply, zero_smul, add_zero]
  rw [Finset.sum_eq_single 1, Pi.single_eq_same]
  · simp only [Stem.geoCol, ite_eq_left pin_one]
    funext w
    by_cases h : w = Stem.car 1
    · rw [h, Pi.single_eq_same, tip, Finset.smul_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, Pi.single_eq_same]
      exact smul_comm ..
    · simp [h]
  · intro i _ h
    simp [h]
  · simp

lemma tip_cost {α p} (ht : Price p (tip α)) : Price (p-c 29) α := by
  have kt := PrimeKT.perfect
  have kit : stem.Kit true true false _ := kt.kit le_rfl le_rfl le_rfl kt.top
  have exam := CellarTheory.exam kt.toReady le_rfl
  have z : (0:Aux).Fits stem.can true (1-a₀) :=
    ((CellarTheory.sky kt.deck le_rfl).cash.zero (p:=0)).1
  have f : (comb α).Fits stem.can true (1-a₀) := z
  have out_zero : stem.out false 0 = 0 := by simpa using exam.out_smul false z 0
  have same : (stem.out false (comb α)).geo = (stem.out false 0).geo := by
    funext i
    simp only [Stem.out, Bool.false_eq_true, ↓reduceIte, Stem.ktMap, comb, Aux.zero_y, Aux.zero_geo]
    by_cases h : i = 1
    · rw [h, ite_eq_left pin_one, ite_eq_left pin_one]
    · rw [Pi.single_eq_of_ne h]; rfl
  have out : Price p (stem.out false (comb α)) := by
    have base : Price p (stem.out false 0) := by rw [out_zero]; exact .zero
    rw [Aux.price_iff, Bud.price_iff] at base ⊢
    rw [same]
    simp only [Stem.out, Bool.false_eq_true, ↓reduceIte, Stem.ktMap, comb,
      Aux.zero_y, Aux.zero_phase] at base ⊢
    obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, geo, phase⟩ := base
    refine ⟨⟨h1, h2, h3, h4, h5, ?_⟩, geo, phase⟩
    change Price _ (stem.dG 0 + stem.cols (comb α))
    simp [Stem.cols] at h6
    rw [comb_cols]
    apply h6.add
    intro w
    rw [Pi.single_apply]
    split
    · simpa using mass_price.inv.price.smul ht
    · exact .zero
  have back := kit.price (exam.out false f) out
  rw [kit.back_out f] at back
  simpa [comb] using (Aux.price_iff.mp back).2.1 1

lemma wing_cost {k : Key} (h : Price (c 65) (play 0 k wing)) : Price (c 61) k := by
  have s := (kip_price wing_band wing_price (play_rad wing_band 0 k) h).re.mono
    (show (c 64:ℝ) ≤ _ by price [])
  rw [spindle, kip2_add_right, KC.add_re, tip_orth, add_zero, kip2_real_right, KC.smul_re] at s
  change Price _ ((k.1 + rake k.2 1) * waveMass wing) at s
  have scalar : Price (c 64) (k.1 + rake k.2 1) := by zprice [s, mass_price]
  have dens := energy_laws.price wing_band.band (show Price 0 (0:K) from .zero) wing_price
  rw [energy_zero] at dens
  have tip_small : Price (c 63) (tip (rake k.2)) := by
    rw [←sub_eq_iff_eq_add'.mpr (spindle k)]
    exact (h.mono (by price [])).sub ((scalar.smul dens).mono (by price []))
  have a := (tip_cost tip_small).mono (show (c 61:ℝ) ≤ _ by price [])
  constructor
  · have s' : Price (c 61) (k.1 + rake k.2 1) := scalar.mono (by price [])
    simpa using s'.sub (a 1)
  · intro i
    have m : Price (c 61) (k.2 i * lever) := by
      fin_cases i
      · exact a 3
      · simpa using (show Price _ (-(k.2 1 * lever)) from a 2).neg
      · exact a 1
    zprice [m, lever_price]

/-! ## Isolating that packet -/

lemma orth {x y e f} (hx : Tube (1-a₀) (row e) x) (hy : Tube (1-a₀) (row f) y) (hne : e ≠ f) :
    kip2 x y = 0 := by
  refine kip2_zero_of_nofreq (row_good e) (row_good f) rfl (fun _ => ?_) hx hy
  change ¬Price _ (Pose.f e/plume^2 - Pose.f f/plume^2)
  rw [←sub_div]
  intro h
  have p := (PoseTheory.f_apart hne).div (plume_price.pow 2)
  exact p.low (h.high (by price []))

def note (φ : Word) (e : Side) := KC.phase (φ ⬝ᵥ poseLabel e)

lemma choir_sum (φ) : choir φ = ∑ e, note φ e • carrier e := by
  funext z
  rw [Finset.sum_apply, choir, Primary.pose_sum]
  · rfl
  intro w hw
  have h : stem.X w = 0 := by
    by_contra hn
    obtain ⟨e, rfl⟩ := PrimeLaws.carrier w hn
    exact hw ⟨e, rfl⟩
  rw [h, Pi.zero_apply, smul_zero]

lemma extract {φ} (hy : SoftZ (choir φ)) (k) :
    kip2 (play 0 k wing) (play 0 k (choir φ)) =
      note φ (major 0) * ((knorm2 (play 0 k wing)^2 : K):KC) := by
  have band := play_rad wing_band 0 k
  rw [play_adj band.ess.1 hy, choir_sum, kip2_sum_right, Finset.sum_eq_single (major 0)]
  · rw [kip2_smul_right, ←wing_eq, ←play_adj band.ess.1 wing_band.ess.1,
        band.band.integrableZ.kip2_self]
  · intro e _ he
    rw [kip2_smul_right, wing_eq, orth _ (carrier_tube e) he.symm, mul_zero]
    exact play_tube (row_good _) (play_tube (row_good _) (carrier_tube _) _ _) _ _
  · simp

lemma choir_cost {k φ} (hk : Price 0 k) (hy : RadBand (c 65) (choir φ))
    (py : Price (c 68) (play 0 k (choir φ))) : Price (c 61) k := by
  have pw := play_price wing_band wing_price (u:=0) .zero hk
  have bw := play_rad wing_band 0 k
  have kip := kip_price (bw.mono (by price [])) pw (play_rad hy _ _) py
  rw [extract hy.ess.1, note] at kip
  have p : Price (2*(c 66 : ℝ))
      (KC.phase (φ ⬝ᵥ poseLabel (major 0)) * ((knorm2 (play 0 k wing)^2 : K):KC)) :=
    kip.mono (by price [])
  have w : Price (c 66) (knorm2 (play 0 k wing)) := by zprice [p]
  exact wing_cost ((of_norm_price bw w).mono (by price []))

/-- The primary entry responds faithfully in radiation-space units. -/
theorem reed_unit {v θ g φ} (h : Lees v θ g φ)
    {k : Key} (hk : ExactPrice 0 k) :
    Low (c 69) (knorm2 (play (v.grid.u 0) k (g 0))) := by
  intro hi
  have by_ := h.small 0
  have p := of_norm_price (play_rad by_.toRadBand _ _) hi.price
  have e : Price (c 68) (play 0 k (g 0)) := by
    rw [←sub_sub_self (play (v.grid.u 0) k (g 0)) (play 0 k (g 0))]
    apply (p.mono (by price [])).sub
    rw [play, play, add_sub_add_right_eq_sub, ←smul_sub, energy_zero]
    exact (hk.price.1.smul
      (energy_laws.price_error by_.band h.primary.price by_.price)).mono (by price [])
  have idl : RadBand (c 65) (choir φ) := h.ideal.toRadBand
  have d := play_price (by_.toRadBand.sub idl) h.close (u:=0) .zero hk.price
  rw [play_sub by_.ess.1 idl.ess.1] at d
  have y : Price (c 68) (play 0 k (choir φ)) := by
    simpa using e.sub (d.mono (by price []))
  exact hk.low ((choir_cost hk.price idl y).high (by price []))

theorem reed {v θ g φ} (h : Lees v θ g φ)
    {k : Key} {p : ℝ} (hk : Low p k) :
    Low (p+c 69) (knorm2 (play (v.grid.u 0) k (g 0))) := by
  obtain ⟨r, hr⟩ := exists_exact hk.ne_zero
  have e := reed_unit h (show ExactPrice 0 (mon (-r) • k) by
    simpa using (ExactPrice.mon (-r)).smul hr)
  rw [play_key (h.small 0).ess.1, knorm2_smulK] at e
  have : Low (r+c 69) (knorm2 (play (v.grid.u 0) k (g 0))) := by zprice [e]
  exact this.mono (add_le_add_left (hr.price.le hk) _)

end

/-!
# Compact moments on the wall

We need three moments on the pump. We obtain them by exact diagonal
expansion and estimates after taking out cell width powers.
-/

section
open ZoomCalc Wave Pack
open scoped ZoomCalc.Fast.Table ZoomCalc.Fast

set_option linter.unusedSectionVars false

section
variable [Zoom]

def rim (k : Key) (x : WallOsc) : WallOsc :=
  k.1 • wEnergy x + wAng k.2 x

def focus (u : K) (k : Key) : Key :=
  (k.1/u, k.2)

def time : Key := (1, 0)

def moment (x : WallOsc) (k : Key) (n : ℕ) :=
  (kip2 x ((rim k)^[n] x)).re

def localMoment (u : K) (x : Rad) (k : Key) (n : ℕ) :=
  (kip2 x ((play u k)^[n] x)).re

variable [IntegrationTheory] [KIPTheory] [TubeTheory] [MomentTheory] [InstallTheory]

lemma focus_low {p k} (hk : Low p k) {u} (hu : Price 0 u) (hne : u ≠ 0) :
    Low p (focus u k) := by
  intro h
  obtain ⟨q, hq, h⟩ := h
  have h1 : Price q (k.1/u) := h.1
  exact hk ⟨q, hq, by simpa [div_mul_cancel₀ _ hne] using h1.mul hu, h.2⟩

variable {x y : WallOsc}

lemma soft (hx : SoftZ x) (k) : SoftZ (rim k x) :=
  ((osc_laws.energy.soft hx).const_smul k.1).add ((osc_laws.ang k.2).soft hx)

lemma smul (hx : SoftZ x) (k) (a : K) : rim k (a • x) = a • rim k x := by
  rw [rim, osc_laws.energy.lin.smulK hx, (osc_laws.ang _).lin.smulK hx,
    smul_comm k.1, ←smul_add, rim]

lemma soft_iter (hx : SoftZ x) (k) (n : ℕ) : SoftZ ((rim k)^[n] x) := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact soft ih _

lemma adj (hx : SoftZ x) (hy : SoftZ y) (k) :
    kip2 x (rim k y) = kip2 (rim k x) y := by
  rw [rim, kip2_add_right, kip2_real_right, osc_laws.energy.adj hy hx, (osc_laws.ang _).adj hy hx,
    rim, kip2_add_left, kip2_real_left]

lemma adj_iter (hx : SoftZ x) (hy : SoftZ y) (k) (n : ℕ) :
    kip2 x ((rim k)^[n] y) = kip2 ((rim k)^[n] x) y := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', adj hx (soft_iter hy _ _), ih (soft hx _),
                     Function.iterate_succ_apply]

lemma ang_zero (hx : SoftZ x) : wAng 0 x = 0 := by
  have a := install 0 (u:=1) zero_lt_one
  have z := a.inst_rang (a.adj_soft hx) 0
  rw [rang_zero (a.adj_soft hx), a.lin.zero, a.inst_adj hx, (osc_laws.ang _).lin.add hx hx] at z
  exact (smul_eq_zero.mp (show (2:K) • (wAng 0 x) = 0 from (two_smul ..).trans z.symm)).resolve_left
    (by norm_num)

lemma energy (hx : SoftZ x) : rim time x = wEnergy x := by
  simp [rim, time, ang_zero hx]

lemma angular (x) (w) : rim (0, w) x = wAng w x := by simp [rim]

lemma moment_one (x) (k) : moment x k 1 = (kip2 x (rim k x)).re := rfl

lemma moment_two (hx : SoftZ x) (k) : moment x k 2 = knorm2 (rim k x)^2 := by
  change (kip2 _ (rim k (rim k x))).re = _
  rw [adj hx (soft hx _), (soft hx _).integrableZ.kip2_self, KC.ofK_re]

variable {z : Rad} {p : ℝ}

lemma local_two (hz : RadBand p z) (u k) : localMoment u z k 2 = knorm2 (play u k z)^2 := by
  change (kip2 _ (play u k (play u k z))).re = _
  have t := (play_rad hz u k).ess.1
  rw [play_adj hz.ess.1 t, t.integrableZ.kip2_self, KC.ofK_re]

lemma rad_iter (hz : RadBand p z) (u k) (n : ℕ) : RadBand p ((play u k)^[n] z) := by
  induction n with
  | zero => exact hz
  | succ n ih => rw [Function.iterate_succ_apply']; exact play_rad ih _ _

lemma install_play {q u} (hu : 0 < u) (hz : RadBand p z) (k) :
    rim k (inst q u z) = inst q u (play u (focus u k) z) := by
  have a := install q hu
  have e := (energy_laws.rad hz u).ess.1
  rw [play, a.lin.add ((energy_laws.rad hz u).smulK _).ess.1 (ang_laws.rad hz _).ess.1,
    a.lin.smulK e, a.inst_rEnergy hz.ess.1, a.inst_rang hz.ess.1]
  simp [rim, focus, smul_smul, hu.ne']

lemma install_iter {q u} (hu : 0 < u) (hz : RadBand p z) (a : K) (k) (n : ℕ) :
    (rim k)^[n] (a • inst q u z) = a • inst q u ((play u (focus u k))^[n] z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have b := rad_iter hz u (focus u k) n
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      smul ((install q hu).soft b.ess.1), install_play hu b]

lemma iter_price (hz : RadSmall p z)
    {u : K} (pu : Price 0 u) {r k} (pk : Price r k) (n : ℕ) :
    Price (n*(r-2*p)-p) ((play u k)^[n] z) := by
  induction n with
  | zero => simpa using hz.price
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (play_price (rad_iter hz.toRadBand _ _ _) ih pu pk).mono (by push_cast; linarith only)

lemma local_price (hz : RadSmall p z)
    {u : K} (pu : Price 0 u) {r k} (pk : Price r k) (n : ℕ) :
    Price (n*(r-2*p)-6*p) (localMoment u z k n) :=
  (kip_price hz.toRadBand hz.price (rad_iter hz.toRadBand _ _ _)
      (iter_price hz pu pk n)).re.mono (by linarith only)

end

open Wave.Mem

variable [Request] [Design] [Book] [Block] [Loom] [Through] [Prime]
  [IntegrationTheory] [KIPTheory] [TubeTheory] [MomentTheory] [InstallTheory]
  [ArcTheory] [ElemTheory] [GenericTheory] [PoseTheory] [UniformPair] [QuadTheory] [SobTheory] [CLogTheory]
  [PrimeKT] [PrimeLaws] [CellarTheory]
  [SiteTheory]

/-! ## Decomposition

Pair the total wave against an installed test at a single site. Only
that site's contribution survives. For a compact moment we can move
the operators to get this test setup on each site. We get liftability
also, by reading the local term as paired with a fixed total test.
-/

section
variable (v : Boat) (g : Site → Rad)

def installAt (i : Site) (x : Rad) : WallOsc :=
  K.sqrt (v.grid.u i) • inst (v.grid.q i) (v.grid.u i) x

abbrev cell (i : Site) := installAt v i (g i)

def beat (k : Key) (n : ℕ) (i : Site) : K :=
  v.grid.u i * localMoment (v.grid.u i) (g i) (focus (v.grid.u i) k) n
end

section
variable {v θ g φ} (h : Lees v θ g φ)
include h

lemma widths (i) : ∃ U ≤ Bb+Jj, Narrow Vv U (v.grid.u i) := by
  by_cases hi : i = 0
  · rw [hi]; exact ⟨_, le_rfl, h.primary⟩
  obtain ⟨U, hU, a⟩ := h.ordinary hi
  exact ⟨U, hU.trans (by price []), a⟩

lemma band_cell (i) : Band Bb (cell v g i) := by
  obtain ⟨U, hU, a⟩ := widths h i
  have b := (install (v.grid.q i) a.pos).band (by price []) a.exactPrice (h.small i).band
  have u0 : 0 ≤ U := le_trans (by price []) a.width
  have e : (c 65 : ℝ)+|U|/2 ≤ Bb := by rw [abs_of_nonneg u0]; price [hU]
  exact (b.mono e e).const_smul (K.sqrt (v.grid.u i))

lemma lift_cell : LiftsOn (Function.uncurry (cell v g)) (siteZ.set ×ˢ Set.univ) :=
  h.joint.mono (fun _ _ => Set.mem_univ _)

lemma sum_cell : v.wave θ = fun z => ∫ᶻ i, cell v g i z ∂siteZ := h.wave

lemma soft_wave : SoftZ (v.wave θ) := by
  rw [sum_cell h]
  exact (phaseBand_integralZ (fun i _ => band_cell h i) (lift_cell h)
    (.of_compact siteZ.compact_set ..)).softZ

lemma pair_cell {x : WallOsc} (hx : SoftZ x) :
    (kip2 x (v.wave θ)).re = ∫ᶻ i, (kip2 x (cell v g i)).re ∂siteZ := by
  rw [sum_cell h, kip2_integralZ hx.lifts (lift_cell h)
    ((supportFamilyZ_of_phaseBand (fun i _ => band_cell h i)).uncurry (.of_compact siteZ.compact_set ..))]
  exact map_integralZ _ _ KC.reₗ

lemma lift_pair {x : WallOsc} (hx : SoftZ x) :
    Lifts (fun i => (kip2 x (cell v g i)).re) := by
  exact (liftsOn_kip2 (f:= fun _ => x) (LiftsOn.id.snd.post hx.lifts) (lift_cell h)
    (fun i _ z _ => (band_cell h i).support z)).re

omit h in
lemma swap (x y : WallOsc) : (kip2 x y).re = (kip2 y x).re := by
  rw [←kip2_conj_symm x y, KC.conj_re]

lemma test {z : Rad} (hz : RadBand (c 65) z) (i) :
    (kip2 (v.wave θ) (installAt v i z)).re = v.grid.u i * (kip2 (g i) z).re := by
  obtain ⟨U, -, a⟩ := widths h i
  have s : SoftZ (installAt v i z) :=
    ((install _ a.pos).soft hz.ess.1).const_smul (K.sqrt (v.grid.u i))
  rw [swap, pair_cell h s, siteZ_single i]
  · rw [swap, cell, installAt, installAt, kip2_real_left, kip2_real_right,
        kip2_inst (by price []) hz.band (h.small i).toRadBand (a.mono (by price [])),
        KC.smul_re, KC.smul_re, ←mul_assoc, ←sq, K.sq_sqrt a.pos.le]
  · intro j hji
    obtain ⟨V, -, b⟩ := widths h j
    have g₁ : Pack.Across (min V U / 2) (v.grid.q j) (v.grid.q i) :=
      (h.across hji).mono ((show (c 81:ℝ) ≤ Vv/2 by price []).trans
        (by gcongr; exact le_min b.width a.width))
    rw [installAt, cell, installAt, kip2_real_left, kip2_real_right,
        kip2_inst_across (by price []) (h.small j).band hz
          (b.mono (by price [])) (a.mono (by price [])) g₁,
        smul_zero, smul_zero, KC.zero_re]

lemma at_cell (k n) : (fun i => (kip2 ((rim k)^[n] (v.wave θ)) (cell v g i)).re)
    = beat v g k n := by
  funext i
  obtain ⟨U, -, a⟩ := widths h i
  rw [←adj_iter (soft_wave h) (band_cell h i).softZ, cell, installAt,
      install_iter a.pos (h.small i).toRadBand]
  exact test h (rad_iter (h.small i).toRadBand _ _ _) i

/-- Compact moments are **exactly diagonal** after installation. -/
lemma diagonal (k n) : moment (v.wave θ) k n = integralZ siteZ (beat v g k n) := by
  rw [moment, swap, pair_cell h (soft_iter (soft_wave h) _ _), at_cell h]

lemma lift_beat (k n) : Lifts (beat v g k n) :=
  at_cell h k n ▸ lift_pair h (soft_iter (soft_wave h) _ _)

/-! ## Moment estimates

Read off second moments from below using the primary local term alone
(nonnegative integral over sites with the primary site of measure one).
Crude upper estimates for first and third.
-/

lemma time_price (n : ℕ) (hn : 1 ≤ (n:ℝ)) :
    Price ((1-n)*(Bb+Jj) - (2*n+6)*c 65 - Jj)
      (moment (v.wave θ) time n) := by
  rw [diagonal h]
  refine price_siteZ (lift_beat h time n) fun i => ?_
  obtain ⟨U, hU, a⟩ := widths h i
  have f : Price (-U) (focus (v.grid.u i) time) := by
    simp only [focus, time, one_div]
    exact ⟨a.exactPrice.inv.price, .zero⟩
  have loc := local_price (h.small i) (a.price.mono (by price [])) f n
  have e : (1-n)*(Bb+Jj) ≤ (1-(n:ℝ))*U :=
    mul_le_mul_of_nonpos_left hU (sub_nonpos.mpr hn)
  exact (a.exactPrice.price.mul loc).mono (by linarith only [e])

lemma one_price : Price (-c 89) (moment (v.wave θ) time 1) :=
  (time_price h 1 (by norm_num)).mono (by push_cast; price [])

lemma three_price : Price (-2*Bb-c 89) (moment (v.wave θ) time 3) :=
  (time_price h 3 (by norm_num)).mono (by push_cast; price [])

lemma angular_price {w} (hw : Price 0 w) : Price (c 105) (moment (v.wave θ) (0, w) 1) := by
  rw [diagonal h]
  refine (price_siteZ (p:=Vv-8*c 65) (lift_beat h _ _) ?_).mono (by price [])
  intro i
  obtain ⟨U, -, a⟩ := widths h i
  have f : Price 0 (focus (v.grid.u i) (0, w)) := by
    simp only [focus, zero_div]
    exact ⟨.zero, hw⟩
  exact (a.price.mul
    (local_price (h.small i) (a.price.mono (by price [])) f 1)).mono (by push_cast; linarith only)

open Ultra in
lemma primary_le (k) : beat v g k 2 0 ≤ moment (v.wave θ) k 2 := by
  rw [diagonal h, ←siteZ_spike 0 (beat v g k 2 0)]
  have l (x : K) : Lifts (fun j : Site => if j = 0 then x else 0) :=
    Site.Ticks.lifts (g := fun n =>
      if n = (0 : Site).tick then rep x else rep (0 : K))
      (fun _ => reads_ite Site.eq_tick (.rep _) (.rep _))
  refine integralZ_mono_finite siteZ_mass_pos.le (l _) (lift_beat h _ _) (fun i _ => ?_)
  split
  · next e => rw [e]
  · obtain ⟨U, -, a⟩ := widths h i
    rw [beat, local_two (h.small i).toRadBand]
    exact mul_nonneg a.pos.le (sq_nonneg _)

lemma primary_low {p k} (hf : Low p (focus (v.grid.u 0) k)) :
    Low (Bb+2*p+c 89) (moment (v.wave θ) k 2) := by
  have s := primary_le h k
  rw [beat, local_two (h.small 0).toRadBand] at s
  have r := reed h hf
  have a := h.primary.exactPrice.low.mul (r.pow 2)
  refine (a.mono ?_).of_abs_le ?_
  · push_cast
    linarith only [show Jj+2*c 69 ≤ (c 89:ℝ) by price []]
  · rw [abs_of_nonneg (mul_nonneg h.primary.pos.le (sq_nonneg _))]
    exact s.trans (le_abs_self _)

lemma rim_low {k} (hk : Low 0 k) : Low (c 130) (knorm2 (rim k (v.wave θ))) := by
  have t := primary_low h
    (focus_low hk (h.primary.price.mono (by price [])) h.primary.pos.ne')
  have l := t.mono (show _ ≤ 2 * (c 130:ℝ) by price [])
  rw [moment_two (soft_wave h)] at l
  zprice [l]

lemma two_low : Low (-Bb+c 89) (moment (v.wave θ) time 2) := by
  have f : Low (-Bb) (focus (v.grid.u 0) time) := by
    simp only [focus, time, one_div]
    rintro ⟨q, hq, p⟩
    exact (h.primary.exactPrice.inv.low.mono (show _ ≤ -Bb by price [])) ⟨q, hq, p.1⟩
  exact (primary_low h f).mono (by linarith only)

end

/-! ## Positive energy and interpolation -/

variable [RotateTheory] [PhaseTheory]

lemma energy_pos {x : WallOsc} (hx : SoftZ x) : 0 ≤ moment x time 1 := by
  let := Fintype.ofFinite (Cart.Index (Sp × Sp))
  rw [moment_one, energy hx, wEnergy_eq, hx.kNumber_eq, finsum_eq_sum_of_fintype, dim]
  push_cast
  rw [smul_sub, smul_sub, smul_smul (1 / 2 : K) 4, smul_smul _ (_ * _),
    show (1/2:K)*(1/2*4) = 1 by norm_num, one_smul, sub_add_cancel,
    kip2_real_right, kip2_real_right, KC.smul_re, KC.smul_re,
    kip2_sum_right, KC.re_sum]
  refine mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ => ?_)))
  rw [←hx.kip2_weylGen (hx.weylGen _), (hx.weylGen _).integrableZ.kip2_self, KC.ofK_re]
  exact sq_nonneg _

lemma interp {x : WallOsc} (hx : SoftZ x) :
    moment x time 2 ^ 2 ≤ moment x time 1 * moment x time 3 := by
  have d : discrim (moment x time 1) (2*moment x time 2) (moment x time 3) ≤ 0 := by
    refine discrim_le_zero (fun t => ?_)
    let y := rim time x
    have hy : SoftZ y := soft hx _
    have ht : SoftZ (t • x) := hx.const_smul t
    have hz : SoftZ (t • x + y) := ht.add hy
    have lin : rim time (t • x+y) = t • rim time x + rim time y := by
      rw [←smul hx, energy hz, energy ht, energy hy, osc_laws.energy.lin.add ht hy]
    have h := energy_pos hz
    rw [moment_one, lin, kip2_add_right, kip2_real_right, kip2_add_left,
      kip2_real_left, kip2_add_left, kip2_real_left] at h
    dsimp only [y] at h
    rw [←adj hx (soft hy _), ←adj hx hy] at h
    simp only [KC.add_re, KC.smul_re] at h
    change 0 ≤ t*(t*moment x time 1 + moment x time 2) + (t*moment x time 2 + moment x time 3) at h
    exact h.trans (le_of_eq (by ring))
  unfold discrim at d
  linarith only [d]

lemma deep {v θ g φ} (h : Lees v θ g φ) : Deep (v.wave θ) := by
  have a := one_price h
  have b := three_price h
  have hx := soft_wave h
  have r := ((two_low h).pow 2).of_abs_le (b:=moment (v.wave θ) time 1 * moment (v.wave θ) time 3) <| by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (interp hx).trans (le_abs_self _)
  have r' := r.mono (show _ ≤ -2*Bb+(c 90:ℝ) by push_cast; price [])
  constructor
  · rw [←energy hx, ←moment_one]
    have : Low ((-2*Bb+c 90) - (-2*Bb-c 89)) (moment (v.wave θ) time 1) := by zprice [b, r']
    exact this.mono (by price [])
  · rw [←energy hx, ←moment_one]
    exact a.mono (by price [])
  · rw [←energy hx, ←energy (soft hx _), ←energy (soft (soft hx _) _)]
    have : Low ((-2*Bb+c 90)-(-c 89)) (moment (v.wave θ) time 3) := by zprice [a, r']
    exact this.mono (by price [])
  · intro w hw
    rw [←angular, ←moment_one]
    exact angular_price h hw
  · intro t w hk
    change Low _ (knorm2 (rim (t, w) (v.wave θ)))
    exact rim_low h hk.low

public theorem footing [Loft] [Vapor] [Cleared] [LeesTheory] : Footing where
  deep θ := by
    obtain ⟨_, _, h⟩ := LeesTheory.data θ
    exact deep h

end

/-!
# Transfer to the real launch amplitudes

Still on a block, pass from the wall oscillator to card Lie
actions on the finite-band tune. Real tunes are conjugate-symmetric.
Their complex inner product turns into a real chiral-wave pairing.

We obtain `BlueGram` also after diagonal selection.
-/

section
open ZoomCalc Ultra Wave Wave.WStable Pack
open Wave.WStable.Tune
open scoped ZoomCalc.Fast.Table ZoomCalc.Fast Real InnerProductSpace
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean

set_option linter.unusedSectionVars false

variable [OptNorm]

def ampR := √(2*qOpt)

variable [Request] [Design] [PianoTheory]

section
variable [Moment]

lemma amp_pair {x y : Tune} (hx : real x) (hy : real y) :
    (ip2 (data (ampR • x)).1 (data (ampR • y)).1).re / qOpt = (⟪x, y⟫_ℂ).re := by
  have scale (z : Tune) (h : real z) : real (ampR • z) := by rw [real, map_smul, h]
  have h := congrArg Complex.re (inner_data (scale x hx) (scale y hy))
  have sqr : ampR ^ 2 = 2 * qOpt := Real.sq_sqrt (mul_nonneg (by norm_num) OptNorm.pos.le)
  have e : (⟪ampR • x, ampR • y⟫_ℂ).re = ampR^2 * (⟪x, y⟫_ℂ).re := by
    rw [←Complex.coe_smul ampR x, ←Complex.coe_smul ampR y, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal]
    simp [sq, mul_assoc]
  rw [Complex.ofReal_re, e, sqr] at h
  apply (div_eq_iff OptNorm.pos.ne').mpr
  linarith only [h]

def how (t : ℝ) (w : V 3) (v : Tune) := J (cardLie t w v)

lemma how_data (t w) (v : Tune) :
    (data (ampR • how t w v)).1 =
      -Complex.I • (data (cardLie t w (ampR • v))).1 := by
  rw [how, ←Complex.coe_smul ampR v, ←Complex.coe_smul ampR, ←map_smul, ←map_smul, data_J]

lemma how_square (t w) (v : Tune) :
    (⟪how t w v, how t w v⟫_ℂ).re = ‖cardLie t w v‖^2 := by
  rw [how, inner_self_eq_norm_sq_to_K, norm_J]
  exact (congrArg Complex.re (Complex.ofReal_pow _ _).symm).trans (Complex.ofReal_re _)

end

section
variable [Block] [BridgeTheory] [IntegrationTheory] [KIPTheory] [TubeTheory] [MomentTheory] [InstallTheory]

structure Plays (x : WallOsc) (v : ∀ [UIdx], Tune) : Prop where
  soft : SoftZ x
  real : Ev (real v)
  rap : RapLift x (data (ampR • v)).1

lemma opt_price : ExactPrice 0 (K.real qOpt) := by zprice [OptNorm.pos.ne']

variable {x y : WallOsc} {v v' : ∀ [UIdx], Tune}

lemma Plays.inner (h : Plays x v) (g : Plays y v') :
    Reads ((kip2 x y).re / K.real qOpt) (⟪v, v'⟫_ℂ).re :=
  ((h.rap.reads_kip2 g.rap h.soft g.soft).re.div (.real _) opt_price.ne_zero).congr
    ((h.real.and g.real).mono (fun ⟨a, b⟩ => amp_pair a b))

lemma Plays.turn (h : Plays x v) {k : Key} {t : Hy ℝ} {w : Hy (V 3)}
    (r : Reads k (t, w)) :
    Plays (rim k x) (how t w v) where
  soft := KGram.soft h.soft _
  real := h.real.mono (fun h => (h.cardLie _ _).J)
  rap := by
    have a : Ev (Tune.real (ampR • v)) := h.real.mono (fun h => by rw [Tune.real, map_smul, h])
    have l := (lift_cardLie a h.rap r.fst r.snd).smul Reads.I.neg
    rw [smul_smul, neg_mul, KC.I_mul_I, neg_neg, one_smul] at l
    exact l.congr (.of_forall (how_data ..).symm)

lemma Plays.blue (h : Plays x v) {k : Key} {t : Hy ℝ} {w : Hy (V 3)}
    (r : Reads k (t, w)) :
    Reads ((kip2 x (rim k x)).re / K.real qOpt) (blue v t w) :=
  h.inner (h.turn r)

lemma Plays.norm (h : Plays x v) {k : Key} {t : Hy ℝ} {w : Hy (V 3)}
    (r : Reads k (t, w)) :
    Reads (knorm2 (rim k x)^2 / K.real qOpt) (‖cardLie t w v‖^2) := by
  have a := h.turn r
  have b := a.inner a
  rw [a.soft.integrableZ.kip2_self, KC.ofK_re] at b
  exact b.congr (.of_forall (how_square ..))

lemma reads_d (p : ℝ) : Reads (mon p) (d^p) :=
  (Reads.mon _).congr (.of_forall (by intro; rw [stepR_eq, Block.zoom_eps]))

variable (h : Plays x v) (deep : Deep x)

include h in
lemma energy_read :
    Reads ((kip2 x (wEnergy x)).re / K.real qOpt) (blue v 1 0) := by
  rw [←energy h.soft]
  exact h.blue (Reads.one.pair Reads.zero)

include h deep

lemma upper : Ev (|blue v 1 0| ≤ (d^Bb)^(-0.3:ℝ)) := by
  have z := (energy_read h).abs.ev_lt (reads_d (Bb*(-0.3)))
    (((deep.price.div opt_price.low).high (by price [])).abs_lt_mon)
  exact z.mono (fun g => by rw [←Real.rpow_mul d_pos.le]; exact g.le)

lemma gap : Ev (∀ w, ‖w‖ ≤ 1 → |blue v 0 w| + d^(c 160:ℝ) ≤ |blue v 1 0|) := by
  refine ev_forall.mpr fun w => ev_imp.mpr fun hw => ?_
  have b : ‖w‖ ≲[thin] stepR 0 := .of_le (.of_forall (norm_nonneg _))
    (hw.mono (fun a => by rw [stepR_zero]; exact a))
  obtain ⟨w', r⟩ := (Moderate.of_thin b).exists_norm_value (A := Fin 3 → K)

  have a := h.blue (Reads.zero.pair r)
  rw [angular] at a
  have p := (deep.tiny _ (r.price_norm_iff.mpr b)).div opt_price.low
  have q := deep.low.div opt_price.price opt_price.ne_zero
  refine ((a.abs.add (reads_d _)).ev_lt (energy_read h).abs ?_).mono (fun z => z.le)
  exact (le_abs_self _).trans_lt (((p.abs.add ((Price.mon (c 160)).mono (by price []))).high
    (by price [])).abs_lt q)

lemma unit : Ev (∀ (t : ℝ) (w : V 3), ‖(t, w)‖ = 1 → d^(c 160:ℝ) ≤ ‖cardLie t w v‖) := by
  refine ev_forall.mpr fun t => ev_forall.mpr fun w => ev_imp.mpr fun a => ?_
  have b : ‖(t, w)‖ ≲[thin] stepR 0 := .of_le (.of_forall (norm_nonneg _))
    (a.mono (fun z => by rw [z, stepR_zero]))
  obtain ⟨k, r⟩ := (Moderate.of_thin b).exists_norm_value (A := Key)
  have pk : ExactPrice 0 k :=
    ⟨r.price_norm_iff.mpr b, r.low_norm_iff.mpr (.of_abs_le (a.mono (fun z => by rw [z, stepR_zero])))⟩
  have m := reads_d (c 160)
  refine ((m.pow 2).ev_lt (h.norm r).abs ?_).mono (fun z => ?_)
  · have l : Low (c 130) (knorm2 (rim k x)) := deep.faithful _ _ pk
    have p := (l.pow 2).div opt_price.price opt_price.ne_zero
    exact (le_abs_self _).trans_lt ((((Price.mon _).pow _).high (by push_cast; price [])).abs_lt p)
  rw [abs_of_nonneg (sq_nonneg _)] at z
  exact le_of_sq_le_sq z.le (norm_nonneg _)

theorem launch : Ev (DeepBlue v) := by
  refine (((upper h deep).and (gap h deep)).and (unit h deep)).mono (fun ⟨⟨a, b⟩, l⟩ => ⟨a, b, fun t w => ?_⟩)
  rw [Real.rpow_neg d_pos.le, le_inv_mul_iff₀ (Real.rpow_pos_of_pos d_pos _)]
  let n := ‖(t, w)‖
  rcases (norm_nonneg (t, w)).eq_or_lt with z | z
  · rw [←z, mul_zero]
    exact norm_nonneg _
  have en : ‖(n⁻¹*t, n⁻¹ • w)‖ = 1 := by
    change ‖n⁻¹ • (t, w)‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr z.le)]
    exact inv_mul_cancel₀ z.ne'
  have p := l _ _ en
  rw [cardLie_smul, smul_apply, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr z.le), le_inv_mul_iff₀ z] at p
  exact (mul_comm _ _).trans_le p

end

public theorem pilot
    [Block] [Loom] [Screen.Tidy] [Loft] [Vapor] [Cleared] [Footing]
    [SecMetric] [Puffer] [Signal] [SignalOK] [LaunchLift]
    [BridgeTheory] [IntegrationTheory] [KIPTheory] [TubeTheory] [MomentTheory] [InstallTheory] :
    BlueGram where
  blue := by
    obtain ⟨_, _, free⟩ := LaunchLift.runs.free
    refine launch ?_ (Footing.deep 0)
    exact ⟨(free.wave_pos 0).1, SignalOK.echoes.mono (fun h => h.real), LaunchLift.shots.signal⟩

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.KGram.footing
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.KGram.pilot

open scoped DiagGate
open Wave Wave.WStable

attribute [local instance] Signal.diag

@[diag_gate] theorem gate [Request] [Design] [Blocks] [∀ [Track], Signal] [∀ [Track], BlueGram] :
    DiagGate BlueGram :=
  ⟨DeepBlue signal, BlueGram.blue, fun h => ⟨h⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.KGram
