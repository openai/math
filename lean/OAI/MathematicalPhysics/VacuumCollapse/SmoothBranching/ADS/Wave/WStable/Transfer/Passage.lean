module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.RaysAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeBeamAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeTies
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLongitude
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineEngineSuccess
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineFitTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIAF
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIMoment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIOptic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIQuartic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APISpin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIStrong
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APITube
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Lace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Spread
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.PaleAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Size
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStableTransferAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Transfer.Energy

/-!
# From installed packets to the stability certificate

Reflecting proof, ADS hstable. Proves `TransferTheory`.

* Whole-site packets of the pump
* Transporting local blocks to the cylinder
* Reading the unstable signal (with assembly)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Transfer

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Use a common battery of base calculus and packet theories on internal lemmas

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
open scoped ZoomCalc.ZRead

/-!
# Whole-site packets of the pump

Reflecting proof. Uses the settled regular pump; specializes to the primary
focus and the actual scale and carrier phases. Key station facts for the
stability passage:

* each installed spoke (one per site) uses a single annular packet;
* angular energy at the site is unaffected by phases (disjoint word
  energies), hence the distant field comparison uses the same densities;
* the primary packet is close to the ideal primary pack;
* through compensation at the primary holds to high precision.

Covers also some liftability issues of summation (sites and words).
-/

section
open WGeo Pack Mem Fan Fan.FanTheory ZoomCalc
open scoped ComplexConjugate Matrix

variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Rotor] [Through] [FanTheory]
  [IntegrationTheory] [GenericTheory] [KIPTheory] [InstallTheory]
  [OptNorm] [SecNorm] [Loft] [Vapor] [Turn] [Wish] [Cleared] [Fact Cleared.x.Settled]
  [HullLaw] [LoftLaws] [RawAD]
  [Palette] [Script] [Lock.Foundry] [LoftLinks] [PrimeLaws] [PoseTheory]
  [TubeTheory] [Echo.Rays.Theory] [SiteTheory] [ElemTheory]

/-! ## Centers, scales and through compensation -/

abbrev node := Cleared.x

theorem settled : node.Settled := Fact.out (p := Cleared.x.Settled)

theorem safe : Sh.Safe false Room.second.hi node := settled.coast.safe

theorem ledger : Sh.Ledger false Room.second.hi node := safe.near.ledger

theorem lift_u : Lifts node.u := ledger.grid.lifts_u

theorem lift_q : Lifts node.q := ledger.grid.lifts_q

theorem upos (i : Site) : 0 < node.u i := ledger.u_pos i

theorem une (i : Site) : node.u i ≠ 0 := (upos i).ne'
theorem qzero : node.q 0 = 0 := ledger.output.dial.zero

def width (i : Site) := (valZ (node.u i)).toReal

theorem width_zero : width 0 = Bb + Jj := by
  rw [width, exactPrice_iff_valZ.mp ledger.primary, EReal.toReal_coe]

theorem exactWidth (i : Site) : ExactPrice (width i) (node.u i) := by
  obtain ⟨p,h⟩ := exists_exact (une i)
  rwa [width, exactPrice_iff_valZ.mp h, EReal.toReal_coe]

theorem lo (i : Site) : Vv ≤ width i :=
  Price.le (ledger.scales i) (exactWidth i).low

theorem ordinary {i : Site} (hi : i ≠ 0) : width i ≤ Vv + 2 * Jj :=
  neg_le_neg_iff.mp ((ledger.ordinary hi).le (exactWidth i).inv.low)

theorem hi (i : Site) : width i ≤ Bb + Jj :=
  if h : i = 0 then by rw [h, width_zero]
  else (ordinary h).trans (by price [])

theorem narrow (i : Site) {p : ℝ} (h : p ≤ Vv) :
    Narrow p (width i) (node.u i) :=
  ⟨upos i, exactWidth i, h.trans (lo i)⟩

theorem across {i j : Site} (h : i ≠ j) :
    Pack.Across (3 * Jj) (node.q i) (node.q j) := by
  obtain ⟨ne,p⟩ := ledger.grid.apart (une i) (une j) h
  unfold Pack.Across
  change Low _ (K.sin (node.grid.q i - node.grid.q j))
  zprice [ne,p]

def delay := -K.log (node.u 0)

theorem priceDelay : Price 0 delay := (Price.log _).neg

/-- Total distant potential from one site. -/
def fog (i : Site) (n : KS2) : K :=
  if i = 0 then 0 else Through.total (node.q 0 - node.q i) (node.ρ i) n

theorem compensation (n : KS2) :
    Price (c 77) ((∫ᶻ i, fog i n ∂siteZ) - node.d0 - pot delay n) := by
  have e := ledger.field 0 node.g n
  change (∫ᶻ i, fog i n ∂siteZ) + _ - _ - _ = _ at e
  simp only [settled.U, Pi.zero_apply, qzero, mul_zero, K.sin_zero, zero_mul, add_zero] at e
  have f : (∫ᶻ i, fog i n ∂siteZ) - node.d0 =
      (node.bud (Loft.beta 0) 0).pot n - delay * node.σ 0 := by
    rw [← e, delay]; ring
  rw [f, pot, ← LoftLinks.bulb_zero, sub_sub_sub_comm, ← mul_sub]
  have p := RawAD.pot safe 0 n
  have q := RawAD.mass safe 0
  exact (p.mono (by price [])).sub ((priceDelay.mul q).mono (by price []))

/-! ## Distinct word packets at one site have disjoint momentum support -/

variable {i : Site} {w : Word}

theorem fires (h : node.X i w ≠ 0) : (Loft.tray i).Positive w :=
  (safe.fits.X.site i).shot h

theorem row_good (h : node.X i w ≠ 0) : RowGood (1+a₁) ((Loft.tray i).row false w) :=
  (LoftLaws.valid i).basic.rowGood ⟨by price [], by price []⟩
    (LoftLaws.valid i).fits (fires h) _

theorem tube (i w) : Tube (1+a₁) ((Loft.tray i).row false w) (node.X i w) := by
  obtain ⟨x,y,h,g,e⟩ := (safe.fits.X.site i).tube w _ safe.tier.2 (.inr (LoftLaws.valid i).fits)
  rw [e]
  exact h.add g

theorem rad_X (i w) : RadBand 20 (node.X i w) := by
  by_cases h : node.X i w = 0
  · rw [h]; exact .zero
  exact ((tube i w).rad (row_good h)).mono (by price [])

private theorem nz {x : Rad} {z} (h : x z ≠ 0) : x ≠ 0 := by
  rintro rfl; exact h rfl

private theorem hit {z : Sp} (h : node.X i w z ≠ 0) :
    let v := (polarWitness (Loft.tray i).frm z).1
    Price (-(1+a₁)) (v.1 - ((Loft.tray i).row false w).F v.2.1) := by
  let g := row_good (nz h)
  refine ((tube i w).polar g |>.support _ _ (polarWitness (Loft.tray i).frm z).1.2.2 ?_).1
  intro e
  apply h
  rw [← g.tubeRules.unpolar_polar (tube i w), unpolar]
  split
  · rfl
  · dsimp only
    erw [e]
    funext j
    simp

theorem disjointWords {w'} {z : Sp}
    (h : node.X i w z ≠ 0) (g : node.X i w' z ≠ 0) : w = w' := by
  by_contra ne
  have d := Echo.Rays.Theory.row_freq (LoftLaws.valid i)
    (fires (nz h)).1 (fires (nz g)).1 ne (e₁ := false) (e₂ := false) (by simp) (by simp)
  have p := (hit g).sub (hit h)
  rw [sub_sub_sub_cancel_left] at p
  exact (p.le (d _)).not_gt (by price [])

/-! ## Lumping each site -/

def turn (t : K) : Phase := (-t) • ((mon (s 600) / K.pi) • node.speed).ν

def char (t : K) (i : Site) (w : Word) := KC.phase (turn t i ⬝ᵥ w)

/-- One word packet after satellite occupation. -/
def shard (t : K) (i : Site) (w : Word) : Rad :=
  char t i w • (node.z i ^ satDeg w) • node.X i w

/-- One cell of the pump at time t. -/
def cell (t : K) (i : Site) : Rad :=
  fun z => ∫ᶻ w, shard t i w z ∂readZ

variable (t : K)

theorem liftChar : Lifts (fun a : Site × Word => char t a.1 a.2) := by
  unfold char
  zread [(turn t).lifts]

theorem liftZ : Lifts node.z := by
  unfold Sh.z; zread [safe.fits.lam]

theorem liftShard : LiftsOn (fun a : Site × Word × Sp => shard t a.1 a.2.1 a.2.2)
    {a | IntWord a.2.1} := by
  unfold shard
  simp only [Pi.smul_apply]
  zread [safe.fits.X.lifts, liftChar t, liftsOn_pow_satDeg, liftZ]
  exact fun _ h => h

theorem liftCell : Lifts (fun a : Site × Sp => cell t a.1 a.2) := by
  unfold cell
  apply LiftsOn.integralZ_finite (μ := readZ)
  unfold Function.uncurry
  zread [liftShard t]
  exact fun _ h => int_readZ h.2

theorem radShard (i w) : RadBand 20 (shard t i w) :=
  ((rad_X i w).smulK _).smul _

theorem radCell (i) : RadBand 20 (cell t i) := by
  apply integral_radBand _ (fun w _ => radShard t i w)
  unfold LiftPacket Function.uncurry
  zread [liftShard t]
  exact fun _ h => int_readZ h

theorem priceShard (i w) : Price (-c 40) (shard t i w) := by
  have x : Price (-c 40) (node.X i w) := Sh.eye_X.price ledger.price i w
  have z : Price 0 (node.z i) := by
    unfold Sh.z; zprice [ledger.lam i]
  have p : Price 0 (node.z i ^ satDeg w) := by simpa using z.pow (satDeg w)
  unfold shard char; zprice [p,x]

theorem priceCell (i) : Price (-c 40) (cell t i) := by
  intro z
  refine (price_integralZ_finite mass_readZ ?_ (fun w _ => priceShard t i w z)).mono (zero_add _).ge
  zread [liftShard t]
  exact fun _ h => int_readZ h

/-! ## Actual angular energy -/

theorem intensity (i) (z) : kip (cell t i z) (cell t i z) =
    ∫ᶻ w, (node.lam i ^ satDeg w) • kip (node.X i w z) (node.X i w z) ∂gridZ := by
  obtain ⟨w,h,s⟩ : ∃ w, Short w ∧ ∀ v, v ≠ w → node.X i v z = 0 := by
    by_cases h : ∃ w, node.X i w z ≠ 0
    · obtain ⟨w,h⟩ := h
      exact ⟨w,(fires (nz h)).1.1, fun v ne => by_contra fun g => ne (disjointWords g h)⟩
    · push Not at h
      exact ⟨0, .zero, fun _ _ => h _⟩
  have e : cell t i z = shard t i w z := by
    apply gridBoxZ_eq_single h.mem_readZ
    intro v _ ne
    simp [shard, s v ne]
  rw [e, gridZ_eq_single (x := w) (gridZ_word.mpr h.int)]
  · simp only [shard, char, Pi.smul_apply]
    rw [kip_smul_left, kip_smul_right, ← mul_assoc, KC.conj_phase, ← KC.phase_add,
      neg_add_cancel, KC.phase_zero, one_mul, kip_real_left, kip_real_right, ← mul_smul,
      ← sq, ← pow_right_comm, Sh.z, K.sq_sqrt (settled.lam _)]
  · intro v _ ne; simp [s v ne]

theorem ang_intensity (i) (n) : mρ (cell t i) (cell t i) n =
    ∫ᶻ w, (node.lam i ^ satDeg w) • mρ (node.X i w) (node.X i w) n ∂gridZ := by
  unfold mρ angVal
  simp only [intensity, ← integralZ_smul]
  rw [integralZ_swap]
  · refine integralZ_congr fun w _ => integralZ_congr fun E _ => ?_
    rw [smul_comm (_ : K) (_ ^ _), smul_comm _ (_ ^ _)]
  · unfold Function.uncurry erg
    simp only [kip_pi, kip_kc]
    zread [safe.fits.X.lifts, liftsOn_pow_satDeg]
    · norm_num
    · exact fun _ h => gridZ_word.mp h.2
    · exact fun _ h _ _ => gridZ_word.mp h.2
  · obtain ⟨p,hp⟩ : ∃ p, momUnit n ≠ 0 → ExactPrice p (momUnit n) := by
      by_cases h : momUnit n = 0
      · exact ⟨0,fun g => False.elim (g h)⟩
      · obtain ⟨p,hp⟩ := exists_exact h; exact ⟨p,fun _ => hp⟩
    refine ⟨(boxZ 0 (mon (-41-2*p))).set ×ˢ readZ.set,
      CompactZ.prod MeasureZ.Finite.compact_set MeasureZ.Finite.compact_set,
      fun _ h => ⟨trivial, h.2.1⟩, ?_⟩
    rintro ⟨E,w⟩ _ h
    simp only [Function.uncurry] at h
    have nz' : node.X i w ((2*E.sqrt) • momUnit n) ≠ 0 := by
      intro e; simp [e] at h
    refine ⟨?_, (fires (nz nz')).1.1.mem_readZ⟩
    have hE : 0 < E := by
      by_contra! g; simp [max_eq_right g] at h
    have hn : momUnit n ≠ 0 := by
      intro e; simp [e,erg] at h
    have P := (rad_X i w).band.support _ nz'
    have q : E ≤ mon (-41-2*p) := by zprice +sign [P,hE,hp hn]
    rw [boxZ_set_k, Set.uIcc_of_le (mon_pos _).le]
    exact ⟨hE.le,q⟩

theorem rho (i) (n) : mρ (cell t i) (cell t i) n = ↑(node.ρ i n) := by
  ext
  · rw [ang_intensity, re_integralZ]
    simp only [KC.smul_re, KC.ofK_re]; rfl
  · simp [mρ, angVal, im_integralZ, kip_self]

theorem even_rho (i) (n) :
    mρ (cell t i) (cell t i) (-n) = mρ (cell t i) (cell t i) n := by
  rw [rho,rho,(ledger.ρ i).even]

/-! ## Primary cell -/

def colors : Side → KC :=
  fun e => char t 0 (Stem.car (Pose.clr e))

def base := pack (colors t)

theorem primary_shard (w) : shard t 0 w = char t 0 w • node.X 0 w := by
  by_cases h : node.X 0 w = 0
  · simp [shard,h]
  obtain ⟨i,_,ne,g⟩ := (fires h).1.2
  have hz : w 0 = 0 := by
    by_contra! b
    specialize g 0 b
    rw [LoftLaws.primary, abs_zero] at g
    exact ne (abs_eq_zero.mp g.symm)
  simp [shard,satDeg,hz]

theorem radFan (e) : RadBand 20 (Fan.X e) :=
  ((fit_X e).tube.rad (tuned le_rfl (by norm_num) e .zero).row).mono (by price [])

theorem radBase : RadBand 20 (base t) :=
  .sum (fun e _ => (radFan e).smul _)

theorem base_eq (z) : base t z =
    ∫ᶻ w, char t 0 w • Prime.stem.X w z ∂readZ := by
  classical
  let k (e) := Stem.car (Pose.clr e)
  have hk : Function.Injective k := by
    intro e j h
    have g := congrFun h (Pose.clr e)
    apply PoseTheory.clr_injective
    by_contra ne; simp [k,Stem.car,ne] at g
  let f (w) := char t 0 w • Prime.stem.X w z
  have eq (w) : f w = ∑ e, if w = k e then f (k e) else 0 := by
    by_cases h : ∃ e, w = k e
    · obtain ⟨e,rfl⟩ := h
      simp [hk.eq_iff]
    have g : Prime.stem.X w = 0 := by
      by_contra ne; exact h (PrimeLaws.carrier _ ne)
    push Not at h
    simp [h,f,g]
  unfold base pack
  rw [Finset.sum_apply, integralZ_congr (fun w _ => eq w), integralZ_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  change f (k e) = _
  by_cases h : Prime.stem.X (k e) = 0
  · simp [f,h]
  rw [gridBoxZ_eq_single (PrimeLaws.fits.shot h).1.1.mem_readZ, ite_eq_left rfl]
  intro w _ n; rw [ite_eq_right n]

theorem primary : Price (c 77) (cell t 0 - base t) := by
  intro z
  rw [Pi.sub_apply, cell, base_eq, ← integralZ_sub]
  refine (price_integralZ_finite (q := c 77) mass_readZ ?_ ?_).mono (zero_add _).ge
  · have l := PrimeLaws.fits.lifts
    unfold Sheaf.Lifts at l
    zread [liftShard t, liftChar t, l] <;> exact fun _ h => int_readZ h
  · intro w _
    rw [primary_shard, Pi.smul_apply, ← smul_sub, ← LoftLinks.X_zero]
    have h : Price hullSize (node.X 0 w z - Loft.o.X 0 w z) :=
      Sh.eye_X.price safe.small 0 w z
    unfold char; zprice [h]

theorem priceBase : Price (-c 40) (base t) := by
  rw [← sub_sub_cancel (cell t 0) (base t)]
  exact (priceCell t 0).sub ((primary t).mono (by price []))

/-! ## The wave as sum over sites -/

abbrev spot (i) := inst (node.q i) (node.u i)
theorem posSpot (i) : Install (node.q i) (node.u i) := install _ (upos i)

def root (i) := K.sqrt (node.u i)
theorem root_price (i) : ExactPrice (width i / 2) (root i) :=
  (exactWidth i).sqrt (upos i).le
theorem root_sq (i) : root i ^ 2 = node.u i := K.sq_sqrt (upos i).le
theorem root_pos (i) : 0 < root i := K.sqrt_pos.mpr (upos i)

def spoke (i) := root i • spot i (cell t i)
abbrev wave := Cleared.staff.wave t

theorem posSpoke (i) : Pos (spoke t i) :=
  ((posSpot i).pos (radCell t i).ess).smulK _

theorem widthBudget (i) : 20 + |width i|/2 ≤ c 170 := by
  rw [abs_of_nonneg ((show 0 ≤ Vv by price []).trans (lo i))]
  price [hi i]

theorem bandSpoke (i) : Band (c 170) (spoke t i) :=
  (((posSpot i).band (by norm_num) (exactWidth i) (radCell t i).band).const_smul (root i)).mono
    (widthBudget i) (widthBudget i)

theorem both_u (i) : 0 < node.u i ∧ Price (-(Bb+Jj)) (node.u i) ∧ Price (-(Bb+Jj)) (node.u i)⁻¹ :=
  ⟨upos i, (exactWidth i).price.mono (by price [lo i]),
    (exactWidth i).inv.price.mono (neg_le_neg (hi i))⟩

theorem liftSpoke : Lifts (fun a : Site × Sp => spoke t a.1 a.2) := by
  have h := lifts_inst (s := Set.univ) (fun i _ => both_u i)
    (fun i _ => (radCell t i).band) lift_q lift_u (by
      unfold LiftPacket Function.uncurry; zread [liftCell t])
  unfold LiftPacket Function.uncurry at h
  unfold spoke root spot
  simp only [Pi.smul_apply]
  zread [lift_u,h]
  exact fun _ _ => trivial

theorem spot_cell (i) (z) : spot i (cell t i) z =
    ∫ᶻ w, spot i (shard t i w) z ∂gridZ := by
  have l : LiftPacket (shard t i) {w | IntWord w} := by
    unfold LiftPacket Function.uncurry
    zread [liftShard t]
    exact fun _ h => h
  rw [gridZ_eq_readZ]
  · exact congrFun (inst_integral readZ (fun w _ => (radShard t i w).band)
      (l.mono fun _ h => int_readZ h) _ (upos i)) z
  · have h := lifts_inst (fun _ _ => both_u i) (fun w _ => (radShard t i w).band)
      (.const (node.q i)) (.const _) l
    unfold LiftPacket Function.uncurry at h
    unfold spot
    zread [h]
    exact fun _ g => g
  · intro w _ hw
    exact (fires (i := i) (by
      intro e
      apply hw
      rw [shard, spot, e, smul_zero, smul_zero, (posSpot i).lin.zero]
      rfl)).1.1

theorem totalWave : wave t = fun z => ∫ᶻ i, spoke t i z ∂siteZ := by
  funext z
  change (∫ᶻ i, root i • (∫ᶻ w, char t i w *
    spot i ((node.z i ^ satDeg w) • node.X i w) z ∂gridZ) ∂siteZ) = _
  refine integralZ_congr fun i _ => ?_
  rw [spoke, Pi.smul_apply, spot_cell]
  congr 1
  refine integralZ_congr fun w _ => ?_
  rw [shard, spot, (posSpot i).lin.smul ((rad_X i w).smulK _).ess.1]
  rfl

theorem waveBand : Band (c 170) (wave t) := by
  rw [totalWave]
  exact phaseBand_integralZ (fun i _ => bandSpoke t i) ((liftSpoke t).mono (Set.subset_univ _))
    (.of_compact MeasureZ.Finite.compact_set _ _)

theorem wavePos : Pos (wave t) := by
  refine ⟨(waveBand t).softZ, ?_⟩
  rw [totalWave]
  intro a z
  dsimp only
  rw [← integralZ_const_mul_c]
  exact integralZ_congr fun i _ => (posSpoke t i).2 a z

/-! ## Scale and detuning of the primary oscillators -/

def coef : ℝ := book.factor * WGeo.target
def invCoef : K := (K.real coef)⁻¹
theorem coef_pos : 0 < coef := mul_pos factor_pos (by norm_num [WGeo.target])
theorem coef_price : ExactPrice 0 (K.real coef) := .real coef_pos.ne'
theorem coefPos : 0 < K.real coef := by simpa using K.real_strictMono coef_pos

theorem priceIC : ExactPrice 0 invCoef := by simpa [invCoef] using coef_price.inv

theorem cursor_eq : cursor = -invCoef / plank := by
  rw [cursor, invCoef, coef, map_mul, mul_inv, neg_div, div_eq_mul_inv]

theorem priceCursor : Price (-2) cursor := by
  rw [cursor_eq]; zprice [priceIC,plank_price]

theorem twoOpt : 0 < (2 * K.real qOpt : K) :=
  mul_pos zero_lt_two (by simpa using K.real_strictMono OptNorm.pos)

theorem rate : Cleared.staff.rate = mon (s 600) / K.pi := by
  rw [Staff.rate, Cleared.staff, Boat.staff]
  dsimp only
  rw [K.sq_sqrt (div_pos (mon_pos _) twoOpt).le, div_mul_cancel₀ _ twoOpt.ne']

theorem sigma : Cleared.staff.σ = K.real coef * mon (s 600) / (K.pi * node.u 0) := by
  rw [coef,map_mul]; rfl

theorem sigma_pos : 0 < Cleared.staff.σ := by
  rw [sigma]
  exact div_pos (mul_pos coefPos (mon_pos _)) (mul_pos K.pi_pos (upos _))

theorem gain : Cleared.staff.σ * invCoef * node.u 0 = Cleared.staff.rate := by
  rw [rate,sigma,invCoef]
  field_simp [coefPos.ne', une 0, K.pi_pos.ne']

def freq0 (e : Side) := node.nu 0 (Pose.clr e)

theorem colors_eq (e) :
    colors t e = KC.phase (t * (Cleared.staff.σ * (-invCoef * freq0 e))) := by
  unfold colors char Stem.car
  rw [dotProduct_single,mul_one]
  change KC.phase ((-t) * (_ * node.phases.val 0 (Pose.clr e))) = _
  rw [node.phases_of_lifts ledger.frequencies, Sh.freqs, Pi.smul_apply, smul_eq_mul,
    freq0, ← rate, ← gain]
  congr 1
  rw [← mul_assoc (_ * node.u 0),mul_inv_cancel_right₀ (une _)]
  ring

theorem freq0_price (e) : Price (-c 40) (freq0 e) :=
  Sh.eye_nu.price ledger.price 0 (Pose.clr e)

theorem speed_diff (e) : Price (c 77) (freq0 e - speed e) := by
  have hω : Price (-3) (Pose.omega e) := by
    rw [← PoseTheory.f_eq]
    zprice [PoseTheory.f_price e, PoseTheory.beta_price e, plume_price]
  rw [speed, PrimeLaws.w, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
    ← LoftLinks.nu_zero, ← sub_sub]
  refine Price.sub ?_ ?_
  · exact (Sh.eye_nu.price safe.small 0 (Pose.clr e)).mono (by price [])
  · unfold primaryβ
    zprice [hω]

theorem pure_colors : Pure (colors t) := fun _ => KC.abs_phase _

theorem lifts_colors : Lifts colors := by
  rw [show colors = _ from funext fun t' => funext (colors_eq t')]
  zread

theorem hol_colors : Hol colors (disc Score.discFee t) := by
  rw [show colors = _ from funext fun t' => funext (colors_eq t')]
  refine hol_pi_iff.mpr fun e =>
    (hol_phase (t * (Cleared.staff.σ * (-invCoef * freq0 e)))).comp (Hol.id.mul (.const _)) ?_
  intro x hx
  change High _ _ at hx ⊢
  rw [← sub_mul,sigma]
  unfold Score.discFee at hx
  zprice [hx,coef_price,priceIC,freq0_price e,ledger.primary]

def dColors : Colors :=
  fun e => (-KC.I) * (invCoef • freq0 e • colors t e)

theorem dif_colors : HasDifZ colors t 1 (Cleared.staff.σ • dColors t) := by
  rw [show colors = _ from funext fun t' => funext (colors_eq t')]
  refine hasDifZ_pi_iff.mpr fun e => ?_
  have h : HasDifZ (fun x => x * (Cleared.staff.σ * (-invCoef * freq0 e))) t 1
      (Cleared.staff.σ * (-invCoef * freq0 e)) := by
    simpa using ((HasDifZ.id (x := t) (v := 1)).mul (.const
      (Cleared.staff.σ * (-invCoef * freq0 e))))
  convert h.phase using 1
  rw [Pi.smul_apply,dColors,colors_eq]
  simp only [KC.smul_def,KC.ofK_mul,KC.ofK_neg]; ring

def pump : PumpData where
  u := node.u 0
  U := width 0
  narrow := narrow _ (by price [])
  budget := widthBudget _
  L := delay
  priceL := priceDelay
  priceCursor := priceCursor
  staff := Cleared.staff
  pos := sigma_pos
  θ := colors
  pure := pure_colors
  lifts := lifts_colors
  hol := hol_colors
  dθ := dColors
  dif := dif_colors

end

/-!
# Transporting local blocks to the cylinder

Reflecting proof, ADS hstable. Proof of the hypotheses for transferring
the stable local metric and rows: weak covariance of emissions, and
symmetric growth estimate on the unobserved sector.

We expand the two parts of the linearization separately. For the antilinear
part, only the primary contribution survives. For the complex-linear part
tested on an emission there is additionally a through potential from each
other site. In both computations first sum the cubic interactions to high
precision, using strong column laws. Then we may replace the primary cell
by the unperturbed primary profile (normalizing the difference as a new
packet).
-/

section
open scoped KArith
open WGeo Pack Mem Fan Fan.FanTheory ZoomCalc
open scoped ComplexConjugate Matrix

/-! ## Weak estimates and summation

Use the test-leg formulation even when proving norm bounds. No pointwise
estimates are needed for the outputs of the resonant cubic.
-/

section

variable [Request] [Design] [Block] [Loom] [SiteTheory] [KIPTheory]
  [GenericTheory] [IntegrationTheory]

def Quiet (p : ℝ) (x : WallOsc) : Prop :=
  ∀ z : WallOsc, Pos z → Price 0 (knorm2 z) → Price p (kip2 z x)

namespace Quiet

variable {x y z : WallOsc} {p q : ℝ}

theorem zero : Quiet p 0 := fun z _ _ => by rw [kip2_zero_right]; exact .zero

theorem mono (h : Quiet p x) (g : q ≤ p) : Quiet q x := fun z hz pz => (h z hz pz).mono g

theorem add (h : Quiet p x) (g : Quiet p y) : Quiet p (x + y) := by
  intro z hz pz
  rw [kip2_add_right]
  exact (h z hz pz).add (g z hz pz)

theorem trans (h : Quiet p (x-y)) (g : Quiet p (y-z)) : Quiet p (x-z) := by
  simpa using h.add g

theorem scale {a : K} (h : Quiet p x) (ha : Price q a) : Quiet (q+p) (a • x) := by
  intro z hz pz
  rw [kip2_real_right]
  exact ha.smul (h z hz pz)

theorem scalar (h : Quiet p x) {a : K} (ha : Price 0 a) : Quiet p (a • x) := by
  simpa using h.scale ha

theorem of_norm (hx : Pos x) (px : Price p (knorm2 x)) : Quiet p x := by
  intro z hz pz
  exact price_norm_iff.mp (((pz.mul px).mono (zero_add _).ge).of_le (KC.abs_nonneg _)
    (hz.1.integrableZ.kip2_abs_le hx.1.integrableZ))

theorem sub (h : Quiet p x) (g : Quiet p y) : Quiet p (x - y) := by
  intro z hz pz
  rw [kip2_sub_right]
  exact (h z hz pz).sub (g z hz pz)

end Quiet

def WSum (f : Site → WallOsc) (x : WallOsc) : Prop :=
  ∀ z : WallOsc, Pos z →
    Lifts (fun i => kip2 z (f i)) ∧ (∫ᶻ i, kip2 z (f i) ∂siteZ) = kip2 z x

def spike (i : Site) (x : WallOsc) (j : Site) : WallOsc :=
  if j = i then x else 0

theorem spike_sum (i : Site) (x) : WSum (spike i x) x := by
  intro z _
  simp only [spike, apply_ite (kip2 _), kip2_zero_right, siteZ_spike, and_true]
  exact Site.Ticks.lifts (g := fun n => if n = i.tick then rep (kip2 z x) else rep (0 : KC))
    (fun _ => reads_ite Site.eq_tick (.rep _) (.rep _))

namespace WSum

variable {f g : Site → WallOsc} {x y : WallOsc}

theorem of_band {p : ℝ} (lf : Lifts (fun a : Site × Sp => f a.1 a.2))
    (bf : ∀ i, Band p (f i)) :
    WSum f (fun w => ∫ᶻ i, f i w ∂siteZ) := by
  intro z hz
  constructor
  · refine liftsOn_kip2 ?_ ?_ (fun i _ w _ => (bf i).support w)
    · unfold Function.uncurry; zread [hz.1.lifts]
    · unfold Function.uncurry; zread [lf]
  · refine (kip2_integralZ hz.1.lifts (lf.mono (Set.subset_univ _)) ?_).symm
    apply SupportFamilyZ.uncurry_of_compact _ MeasureZ.Finite.compact_set
    exact supportFamilyZ_of_phaseBand (fun _ _ => bf _)

theorem add (h : WSum f x) (k : WSum g y) : WSum (fun i => f i + g i) (x+y) := by
  intro z hz
  simp only [kip2_add_right]
  exact ⟨(h z hz).1.add (k z hz).1, by rw [integralZ_add, (h z hz).2, (k z hz).2]⟩

theorem scalar (h : WSum f x) (a : K) : WSum (fun i => a • f i) (a • x) := by
  intro z hz
  simp only [kip2_real_right]
  exact ⟨by zread [(h z hz).1], by rw [integralZ_smul, (h z hz).2]⟩

theorem quiet {p : ℝ} (h : WSum f x) (k : WSum g y)
    (q : ∀ i, Quiet p (f i - g i)) : Quiet (p - Jj) (x - y) := by
  intro z hz pz
  rw [kip2_sub_right, ← (h z hz).2, ← (k z hz).2, ← integralZ_sub]
  refine price_siteZ ((h z hz).1.sub (k z hz).1) fun i => ?_
  rw [← kip2_sub_right]
  exact q i z hz pz

/-- If off-diagonal interactions are small and diagonal effects sum to y,
the total field approximates y. -/
theorem reduce {φ : Site → Site → WallOsc}
    (row : ∀ i, WSum (φ i) (f i)) (h : WSum f x) (k : WSum g y)
    (diag : ∀ i, Quiet (4 * Jj) (φ i i - g i))
    (off : ∀ i j, i ≠ j → Quiet (4 * Jj) (φ i j)) :
    Quiet (c 76) (x - y) := by
  refine (h.quiet k (p := 4 * Jj - Jj) fun i => ?_).mono (by price [])
  refine (row i).quiet (spike_sum i _) fun j => ?_
  unfold spike
  split
  · subst j; exact diag i
  · rw [sub_zero]; exact off _ _ (Ne.symm ‹_›)

end WSum

variable [OptNorm] [SecNorm] [QuarticTheory]
variable {x y z w : WallOsc}

theorem cubic_pos (hx : Pos x) (hy : Pos y) (hz : Pos z) :
    Pos (G3 x y z) := G3_pos hx.1 hy.1 hz.1

theorem pull₃ (hx : Pos x) (hy : Pos y) (hz : Pos z) (hw : Pos w) :
    kip2 w (G3 x y z) = conj (kip2 (G3 x y w) z) := by
  rw [kip2_conj_symm, kip2_G3 hx.1 hy.1 hz.1 hw.1, kip2_G3 hx.1 hy.1 hw.1 hz.1,
    B_swap_right hx.1 hy.1 hz.1 hw.1]

theorem pull₁ (hx : Pos x) (hy : Pos y) (hz : Pos z) (hw : Pos w) :
    kip2 w (G3 x y z) = kip2 (G3 w z y) x := by
  rw [← kip2_conj_symm _ x, kip2_G3 hx.1 hy.1 hz.1 hw.1, kip2_G3 hw.1 hz.1 hy.1 hx.1,
    B_swap_right hw.1 hz.1 hy.1 hx.1, B_conj hw.1 hz.1 hx.1 hy.1,
    B_swap_right hx.1 hy.1 hz.1 hw.1]

namespace WSum
variable {f : Site → WallOsc}

theorem left (h : WSum f x) (hf : ∀ i, Pos (f i)) (hx : Pos x) (hy : Pos y) (hz : Pos z) :
    WSum (fun i => G3 (f i) y z) (G3 x y z) := by
  intro w hw
  simp only [pull₁ (hf _) hy hz hw, pull₁ hx hy hz hw]
  exact h _ (cubic_pos hw hz hy)

theorem middle (h : WSum f y) (hf : ∀ i, Pos (f i)) (hx : Pos x) (hy : Pos y) (hz : Pos z) :
    WSum (fun i => G3 x (f i) z) (G3 x y z) := by
  simp only [G3_swap hx.1 (hf _).1 hz.1, G3_swap hx.1 hy.1 hz.1]
  exact h.left hf hy hx hz

theorem bra (h : WSum f z) (hf : ∀ i, Pos (f i)) (hx : Pos x) (hy : Pos y) (hz : Pos z) :
    WSum (fun i => G3 x y (f i)) (G3 x y z) := by
  intro w hw
  simp only [pull₃ hx hy (hf _) hw, pull₃ hx hy hz hw]
  obtain ⟨l,e⟩ := h _ (cubic_pos hx hy hw)
  exact ⟨by zread [l], by rw [← conj_integralZ, e]⟩

end WSum

theorem ketL (hx : Pos x) (hy : Pos y) (hz : Pos z) (a : K) :
    G3 (a • x) y z = a • G3 x y z :=
  (G3_lin_left hy.1 hz.1).smulK hx.1 _

theorem ketR (hx : Pos x) (hy : Pos y) (hz : Pos z) (a : K) :
    G3 x (a • y) z = a • G3 x y z := by
  rw [G3_swap hx.1 (hy.smulK _).1 hz.1, ketL hy hx hz, G3_swap hy.1 hx.1 hz.1]

theorem braR (hx : Pos x) (hy : Pos y) (hz : Pos z) (a : K) :
    G3 x y (a • z) = a • G3 x y z :=
  (G3_anti hx.1 hy.1).smulK hz.1 _

end

variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Rotor] [Through] [FanTheory]
  [IntegrationTheory] [GenericTheory] [KIPTheory] [InstallTheory]
  [OptNorm] [SecNorm] [Loft] [Vapor] [Turn] [Wish] [Cleared] [Fact Cleared.x.Settled]
  [HullLaw] [LoftLaws] [RawAD]
  [Palette] [Script] [Lock.Foundry] [LoftLinks] [PrimeLaws] [PoseTheory]
  [TubeTheory] [Echo.Rays.Theory] [SiteTheory] [ElemTheory]
  [MomentTheory] [ThroughTheory] [QuarticTheory] [StrongTheory] [AFTheory]

abbrev Small := RadSmall (c 41)
abbrev Pay (x : WallOsc) := Price (-c 42) (knorm2 x)

variable (t : K) {i j : Site} {p : ℝ} {x y : WallOsc} {z a : Rad}

theorem cell_small (i) : Small (cell t i) :=
  ⟨(radCell t i).mono (by price []), (priceCell t i).mono (by price [])⟩

theorem base_small : Small (base t) :=
  ⟨(radBase t).mono (by price []), (priceBase t).mono (by price [])⟩

namespace Small

theorem positive (h : Small z) (i) : Pos (spot i z) := (posSpot i).pos h.ess
theorem big (h : Small z) : RadSmall (3 * Jj) z := h.mono (by price [])
theorem same (hz : Small z) (ha : Small a) (i) :
    SameLaw (c 41) (width i) (node.q i) (node.u i) z a :=
  strong_same (by price []) (narrow _ (by price [])) _ hz ha

theorem sep (hz : Small z) (ha : Small a) (h : i ≠ j) :
    SepLaw (3*Jj) (width i) (width j) (node.q i) (node.u i) (node.q j) (node.u j) z a :=
  strong_sep (by price []) (narrow _ (by price [])) (narrow _ (by price []))
    (across h) hz.big ha.big

end Small

theorem card : Nat.card (Cart.Index Sp) = 4 := by
  unfold Sp; rw [card_index_pi_k]; simp

theorem pay_of_packet (i) {r : ℝ} (hz : Band r z) (pz : Price p z) :
    Price (p - 2*r) (knorm2 (spot i z)) := by
  have h := hz.price_knorm2 pz
  rw [card] at h
  push_cast at h
  exact (show Price _ (2 * knorm2 z) from
    ((Price.ofNat 2).mul h).mono (by linarith)).of_le (knorm2_nonneg _)
    ((posSpot i).norm_le hz.softZ)

theorem Small.pay (hz : Small z) (i) : Pay (spot i z) :=
  (pay_of_packet i hz.band hz.price).mono (by price [])

theorem spoke_sum : WSum (spoke t) (wave t) :=
  totalWave t ▸ WSum.of_band (liftSpoke t) (bandSpoke t)

/-! ## Replacing the primary packet -/

def grain : Rad := (mon (c 77))⁻¹ • (cell t 0 - base t)

theorem grain_small : Small (grain t) :=
  ⟨(((radCell t 0).sub (radBase t)).smulK _).mono (by price []),
    by unfold grain; zprice [primary t]⟩

theorem spot_grain :
    spot 0 (cell t 0) - spot 0 (base t) = mon (c 77) • spot 0 (grain t) := by
  unfold spot grain
  rw [(posSpot 0).lin.smulK ((radCell t 0).sub (radBase t)).ess.1,
    (posSpot 0).lin.sub (radCell t 0).ess.1 (radBase t).ess.1,
    smul_inv_smul₀ (mon_pos _).ne']

def kernel (i) (a b : Rad) (x : WallOsc) :=
  node.u i ^ 2 • G3 (spot i a) (spot i b) x

theorem kernel_swap (ha : Small a) (hz : Small z) (hx : Pos x) (i) :
    kernel i a z x = kernel i z a x := by
  unfold kernel
  rw [G3_swap (ha.positive _).1 (hz.positive _).1 hx.1]

theorem kernel_pos (ha : Small a) (hz : Small z) (hx : Pos x) (i) :
    Pos (kernel i a z x) :=
  (cubic_pos (ha.positive _) (hz.positive _) hx).smulK _

theorem kernel_bound (ha : Small a) (hz : Small z) (hx : Pos x) (px : Pay x) (i) :
    Quiet (-c 43) (kernel i a z x) :=
  (Quiet.of_norm (kernel_pos ha hz hx i) ((ha.same hz i).norm hx px)).mono (by price [])

theorem replace_ket (ha : Small a) (hx : Pos x) (px : Pay x) :
    Quiet (c 76) (kernel 0 a (cell t 0) x - kernel 0 a (base t) x) := by
  rw [kernel_swap ha (cell_small t _) hx, kernel_swap ha (base_small t) hx]
  unfold kernel
  have h := (G3_lin_left (ha.positive 0).1 hx.1).sub
    ((cell_small t 0).positive 0).1 ((base_small t).positive 0).1
  rw [← smul_sub, ← h, spot_grain, ketL ((grain_small t).positive _) (ha.positive _) hx,
    smul_comm]
  exact ((kernel_bound (grain_small t) ha hx px 0).scale (Price.mon _)).mono (by price [])

theorem replace_bra (ha : Small a) (hz : Small z) :
    Quiet (c 76) (kernel 0 a z (spot 0 (cell t 0)) - kernel 0 a z (spot 0 (base t))) := by
  unfold kernel
  rw [← smul_sub, ← (G3_anti (ha.positive _).1 (hz.positive _).1).sub
      ((cell_small t 0).positive _).1 ((base_small t).positive _).1,
    spot_grain, braR (ha.positive _) (hz.positive _) ((grain_small t).positive _), smul_comm]
  exact ((kernel_bound ha hz ((grain_small t).positive _) ((grain_small t).pay _) 0).scale
    (Price.mon _)).mono (by price [])

theorem Quiet.rescale {c d : K} {C D p r : ℝ}
    (h : Quiet p (c • x)) (pc : ExactPrice C c) (pd : ExactPrice D d)
    (le : r ≤ (D - C) + p) : Quiet r (d • x) := by
  have e := h.scale (pd.div pc).price
  rw [← mul_smul, div_mul_cancel₀ _ pc.ne_zero] at e
  exact e.mono le

theorem sep_bound (ha : Small a) (hz : Small z) (ne : i ≠ j)
    (hx : Pos x) (px : Pay x) :
    Quiet (-10^9*Jj) ((2 * node.u i * node.u j) • G3 (spot i a) (spot j z) x) :=
  (Quiet.of_norm ((cubic_pos (ha.positive _) (hz.positive _) hx).smulK _)
    ((ha.sep hz ne).norm hx px)).mono (by price [])

theorem sep_price (i j) : ExactPrice (0 + width i + width j)
    (2 * node.u i * node.u j) :=
  by zprice [exactWidth i,exactWidth j]

/-! ## Two pump kets -/

def antiWave (x : WallOsc) := node.u 0 • G3 (wave t) (wave t) x

theorem anti_sum (hx : Pos x) (px : Pay x) :
    Quiet (c 76) (antiWave t x - kernel 0 (base t) (base t) x) := by
  have b := base_small t
  let s := cell_small t
  refine Quiet.trans (y := kernel 0 (cell t 0) (cell t 0) x) ?_ ?_
  swap
  · refine (replace_ket t (s 0) hx px).trans ?_
    rw [kernel_swap (s 0) b hx]; exact replace_ket t b hx px
  refine WSum.reduce
    (fun i => ((spoke_sum t).middle (posSpoke t) (posSpoke t i) (wavePos t) hx).scalar (node.u 0))
    (((spoke_sum t).left (posSpoke t) (wavePos t) (wavePos t) hx).scalar _)
    (spike_sum 0 _) ?_ ?_
  · intro i
    have p := (s i).positive i
    rw [spoke, ketL p (p.smulK _) hx, ketR p p hx, ← mul_smul (root _), ← sq, root_sq,
      ← mul_smul, spike]
    split
    · subst i; rw [kernel, sq, sub_self]; exact .zero
    · rename_i ne; rw [sub_zero]
      exact (kernel_bound (s i) (s i) hx px i).rescale ((exactWidth i).pow 2)
        (ledger.primary.mul (exactWidth i)) (by push_cast; price [ordinary ne])
  · intro i j ne
    have p := (s i).positive i
    have q := (s j).positive j
    rw [spoke, spoke, ketL p (q.smulK _) hx, ketR p q hx, ← mul_smul, ← mul_smul]
    refine (sep_bound (s i) (s j) ne hx px).rescale (sep_price i j)
      ((ledger.primary.mul (root_price i)).mul (root_price j)) ?_
    by_cases h : j = 0
    · subst j; price [ordinary ne, hi 0]
    price [hi i, ordinary h]

theorem ess_af (ha : Small a) (hz : Small z) {r} (hr : SoftZ r) :
    ess (af delay a z r) :=
  af_laws.ess ⟨_,ha.toRadBand⟩ ⟨_,hz.toRadBand⟩ hr _

theorem kernel_af (ha : Small a) (hz : Small z) {r} (hr : Small r) :
    Quiet (c 76) (kernel 0 a z (spot 0 r) - spot 0 (af delay a z r)) :=
  (Quiet.of_norm
    ((kernel_pos ha hz (hr.positive _) _).sub
      ((posSpot 0).pos (ess_af ha hz hr.ess.1)))
    ((ha.same hz _).closedLeg hr)).mono (by rw [width_zero]; price [])

theorem anti_queue (hz : Small z) :
    Quiet (c 76) (antiWave t (spot 0 z) - spot 0 (af delay (base t) (base t) z)) :=
  (anti_sum t (hz.positive _) (hz.pay _)).trans
    (kernel_af (base_small t) (base_small t) hz)

theorem anti_open (hx : Pos x) (px : Pay x) :
    Quiet (c 76) (antiWave t x -
      spot 0 (af delay (base t) (base t) (instAdj (node.q 0) (node.u 0) x))) := by
  have b := base_small t
  exact (anti_sum t hx px).trans ((Quiet.of_norm
    ((kernel_pos b b hx 0).sub
      ((posSpot 0).pos (ess_af b b ((posSpot 0).adj_soft hx.1))))
    ((b.same b 0).openLeg hx px)).mono (by rw [width_zero]; price []))

/-! ## Distant field entering at primary -/

theorem crossFog (ne : i ≠ 0) :
    crossVal (node.q 0 - node.q i) (cell t i) (cell t i) =
      fun n => (fog i n : KC) := by
  funext n
  ext <;> simp [crossVal,rho,fog,ne]
  have h := (ThroughTheory.good_total (node.q 0 - node.q i)).smul (ledger.ρ i).reg.smoothZ 0
  simp only [zero_smul] at h
  exact congrFun h n

theorem regFog (i) : RegularZ (c 41) (fog i) Set.univ := by
  unfold fog
  by_cases h : i = 0
  · simp only [h, ↓reduceIte]; exact .const _
  simp only [h, ↓reduceIte]
  exact (ThroughTheory.good_total _).reg (by price [])
    ((ledger.ρ i).reg.weaken (by price [safe.tier.2]))

theorem liftFog : Lifts (fun p : Site × KS2 => fog p.1 p.2) := by
  let τ (i) := node.q 0 - node.q i
  let a (i : Site) : K := if i = 0 then 1 else 0
  have ta : Lifts τ := by unfold τ; zread [lift_q]
  have ha : Lifts a :=
    Site.Ticks.lifts (g := fun n => if n = Site.tick 0 then rep (1 : K) else rep (0 : K))
      (fun _ => reads_ite Site.eq_tick (.rep _) (.rep _))
  have nz (i) : 2 * K.sin (τ i) + a i ≠ 0 := by
    by_cases h : i = 0
    · simp [h,τ,a,K.sin_zero]
    rw [show a i = 0 from ite_eq_right h, add_zero]
    exact mul_ne_zero two_ne_zero (show Low _ _ from across (Ne.symm h)).ne_zero
  have v := ThroughTheory.smooth_val.lifts ta (fun i _ => (ledger.ρ i).reg)
    (ledger.lifts.mono (Set.subset_univ _))
  have e (i) (n) : fog i n = (1 - a i) *
      ((-K.log (2 * K.sin (τ i) + a i) + K.real (2 * Real.log 2 - 1/2)) * node.σ i +
        Through.val (τ i) (node.ρ i) n) := by
    by_cases h : i = 0
    · simp [fog,a,h]
    rw [fog, ite_eq_right h, Through.total, Through.scalar, ledger.energy,
      show a i = 0 from ite_eq_right h, add_zero, sub_zero, one_mul]
  simp only [e]
  zread [v,ta,ha,ledger.input.weights.lifts]
  · exact fun _ _ => nz _
  · exact fun _ _ => ⟨trivial,trivial⟩

def mist (n) := ∫ᶻ i, fog i n ∂siteZ

abbrev Airy (u : KS2 → K) := RegularZ (c 41) u Set.univ

theorem mist_reg : Airy mist :=
  regularZ_integralZ_finite (f := fun n i => fog i n)
    (by unfold Function.uncurry; zread [liftFog])
    (fun n hn i _ => (regFog i).hol n hn)

theorem pot_reg : Airy (pot delay) :=
  (PrimeLaws.pot.reg.weaken (by price [])).sub (.const _)

/-- Real angular multiplier. -/
def act (u : KS2 → K) (z : Rad) := mADens (fun n => (u n : KC)) z

theorem act_apply (u : KS2 → K) (z : Rad) (w : Sp) :
    act u z w = erg w • u (Pack.dir w) • z w := by
  rw [act, mADens, ← KC.algebraMap_apply, IsScalarTower.algebraMap_smul]

theorem radAct {u} (hu : Airy u) (hz : Small z) : RadBand (2 * c 41) (act u z) :=
  dens_laws.act_rad (by price []) hu.ofK hz.toRadBand

private theorem liftPacket_lifts (f : Site → WallOsc) (lf : LiftPacket f siteZ.set) :
    Lifts (fun a : Site × Sp => f a.1 a.2) := lf

theorem mist_sum (hz : Small z) :
    WSum (fun i => spot 0 (act (fog i) z)) (spot 0 (act mist z)) := by
  let f i := act (fog i) z
  have bf (i) : Band (2*c 41) (f i) := (radAct (regFog i) hz).band
  have lf : LiftPacket f siteZ.set :=
    dens_laws.act_lifts (fun i _ => (regFog i).ofK) (fun _ _ => hz.toRadBand)
      (by unfold LiftPacket Function.uncurry; zread [liftFog])
      (by unfold LiftPacket Function.uncurry; zread [hz.band.lifts])
  have e : act mist z = fun w => ∫ᶻ i, f i w ∂siteZ := by
    funext w
    simp only [f,act_apply,mist,integralZ_smul,integralZ_smul_const]
  change WSum (fun i => inst (node.q 0) (node.u 0) (f i)) (inst (node.q 0) (node.u 0) (act mist z))
  rw [e, inst_integral siteZ (fun i _ => bf i) lf (node.q 0) (upos 0)]
  refine WSum.of_band ?_ fun i => (posSpot 0).band (by price []) (exactWidth _) (bf i)
  apply liftPacket_lifts (fun i => inst (node.q 0) (node.u 0) (f i))
  exact lifts_inst (s := siteZ.set) (q := fun _ => node.q 0) (fun _ _ => both_u 0) (fun i _ => bf i)
    (.const _) (.const _) lf

/-! ## One pump ket and one pump bra -/

def pairField (z : Rad) (i j) :=
  (2 * node.u 0 * root i * root j) •
    G3 (spot 0 z) (spot i (cell t i)) (spot j (cell t j))

theorem coeff_price (i j) : ExactPrice ((0+(Bb+Jj)) + width i/2 + width j/2)
    (2 * node.u 0 * root i * root j) := by
  zprice [ledger.primary,root_price i,root_price j]

theorem off_field (hz : Small z) (ne : i ≠ j) : Quiet (4 * Jj) (pairField t z i j) := by
  unfold pairField
  have s := cell_small t
  have P := cubic_pos (hz.positive 0) ((s i).positive i) ((s j).positive j)
  by_cases m : i = 0
  · subst i
    have same := strong_same (by price []) (narrow 0 (by price [])) (node.q 0)
      hz.big (s 0).big
    have h := same.foreign (narrow j (by price [])) (across ne) (s j).big
    refine (Quiet.of_norm (P.smulK _) h).rescale (ledger.primary.pow 2) (coeff_price _ _) ?_
    rw [width_zero]; push_cast; price [lo j]
  by_cases n : j = 0
  · subst j
    refine (sep_bound hz (s i) (Ne.symm m) ((s 0).positive _) ((s 0).pay _)).rescale
      (sep_price _ _) (coeff_price _ _) ?_
    rw [width_zero]; price [ordinary m]
  have h := (hz.sep (s i) (Ne.symm m)).foreign (narrow j (by price []))
    (across (Ne.symm n)) (across ne) (s j).big
  refine (Quiet.of_norm (P.smulK _) h).rescale (sep_price _ _) (coeff_price _ _) ?_
  rw [width_zero]; price [lo i,lo j,ordinary m]

def nearField (z : Rad) :=
  (2:K) • kernel 0 z (cell t 0) (spot 0 (cell t 0))

theorem diag_field (hz : Small z) (i) :
    Quiet (4 * Jj) (pairField t z i i -
      (spike 0 (nearField t z) i + spot 0 (act (fog i) z))) := by
  have s := cell_small t
  rw [pairField, mul_assoc, ← sq, root_sq, spike]
  split
  · subst i
    have e : act (fog 0) z = 0 := by funext w; rw [act_apply]; simp [fog]
    rw [e, show spot 0 0 = 0 from (posSpot 0).lin.zero, add_zero,
      nearField,kernel,← mul_smul,sq,← mul_assoc,sub_self]
    exact .zero
  · rename_i ne
    rw [zero_add]
    have h := (hz.sep (s i) (Ne.symm ne)).closedLeg (s i).big (even_rho t i)
    rw [crossFog t ne] at h
    have P := cubic_pos (hz.positive 0) ((s i).positive i) ((s i).positive i)
    refine (Quiet.of_norm ((P.smulK _).sub ((posSpot 0).pos (radAct (regFog i) hz).ess)) h).mono ?_
    price [lo i,lo 0]

def hot (x : WallOsc) := (2 * node.u 0) • G3 x (wave t) (wave t)

theorem linear_sum (hz : Small z) :
    Quiet (c 76) (hot t (spot 0 z) -
      ((2 : K) • spot 0 (af delay z (base t) (base t)) + spot 0 (act mist z))) := by
  have w := spoke_sum t
  have s := posSpoke t
  have p := hz.positive 0
  refine Quiet.trans (y := nearField t z + spot 0 (act mist z)) ?_ ?_
  · have e (i j) :
        (2*node.u 0) • G3 (spot 0 z) (spoke t i) (spoke t j) = pairField t z i j := by
      have a := (cell_small t i).positive i
      rw [spoke,ketR p a (s j),spoke,braR p a ((cell_small t j).positive j),
        ← mul_smul, ← mul_smul]
      rfl
    refine WSum.reduce (fun i => (w.bra s p (s i) (wavePos t)).scalar (2 * node.u 0))
      ((w.middle s p (wavePos t) (wavePos t)).scalar _)
      ((spike_sum 0 _).add (mist_sum hz)) ?_ ?_
    · intro i; rw [e]; exact diag_field t hz i
    · intro i j ne; rw [e]; exact off_field t hz ne
  · have v := cell_small t 0
    rw [add_sub_add_right_eq_sub,nearField, ← smul_sub]
    exact ((replace_ket t hz (v.positive 0) (v.pay 0)).trans
      ((replace_bra t hz (base_small t)).trans
        (kernel_af hz (base_small t) (base_small t)))).scalar (Price.ofNat 2)

/-! ## Detuning -/

def drift (x : WallOsc) :=
  node.d0 • node.u 0 • wEnergy x + node.u 0 • wAng node.speed.Ω x

def dRad (z : Rad) := node.d0 • rEnergy (node.u 0) z + node.u 0 • rang node.speed.Ω z

theorem d_band (hz : Small z) : RadBand (c 41) (dRad z) :=
  ((energy_laws.rad hz.toRadBand _).smulK _).add ((ang_laws.rad hz.toRadBand _).smulK _)

theorem install_d (hz : Small z) : spot 0 (dRad z) = drift (spot 0 z) := by
  have p := posSpot 0
  have e := (energy_laws.rad hz.toRadBand (node.u 0))
  have a := ang_laws.rad hz.toRadBand node.speed.Ω
  rw [dRad, spot, p.lin.add (e.smulK _).ess.1 (a.smulK _).ess.1, p.lin.smulK e.ess.1,
    p.lin.smulK a.ess.1, p.inst_rEnergy hz.ess.1, p.inst_rang hz.ess.1]
  rfl

def err : KS2 → K := mist - fun n => node.d0 + pot delay n

theorem err_reg : Airy err := mist_reg.sub ((RegularZ.const _).add pot_reg)

theorem err_price : Price (c 77) (fun n => (err n : KC)) := by
  intro n
  have h : Price (c 77) (err n) := by
    rw [err, Pi.sub_apply, ← sub_sub]
    exact compensation n
  zprice [h]

theorem priceΩ : Price (-(Vv+Jj)) node.speed.Ω := by
  have g : Price 0 axisZ := by
    intro i
    rw [axisZ, Pi.single_apply]
    split
    · exact .one
    · exact .zero
  change Price _ (node.rate • axisZ)
  zprice [ledger.rate,g]

theorem d_price (hz : Small z) :
    Price (c 76) (act mist z - dRad z - act (pot delay) z) := by
  have eq : act mist z - dRad z - act (pot delay) z =
      act err z - node.d0 • (rEnergy (node.u 0) z - mADens 1 z) -
        node.u 0 • rang node.speed.Ω z := by
    funext w
    simp only [dRad, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, act_apply, err,
      mADens, Pi.one_apply, one_smul]
    module
  rw [eq]
  have h : Price (c 76) (act err z) :=
    (dens_laws.act_price (by price []) err_reg.ofK hz.toRadBand err_price hz.price).mono (by price [])
  zprice [h, energy_laws.price_error hz.band ledger.primary.price hz.price, ledger.primary,
    ledger.d0, ang_laws.price hz.band priceΩ hz.price]

theorem quiet_packet (i) {r : ℝ} (hz : RadBand r z) (pz : Price p z) :
    Quiet (p - 2*r) (spot i z) :=
  .of_norm ((posSpot i).pos hz.ess) (pay_of_packet _ hz.band pz)

theorem drift_sum (hz : Small z) :
    Quiet (c 75) (spot 0 (act mist z) - drift (spot 0 z) - spot 0 (act (pot delay) z)) := by
  have v := radAct mist_reg hz
  have w := radAct pot_reg hz
  have d := (d_band hz).mono (show (c 41 : ℝ) ≤ 2*c 41 by price [])
  rw [← install_d hz, spot, ← (posSpot 0).lin.sub v.ess.1 d.ess.1,
    ← (posSpot 0).lin.sub (v.sub d).ess.1 w.ess.1]
  exact (quiet_packet 0 ((v.sub d).sub w) (d_price hz)).mono (by price [])

def selfWave (x : WallOsc) := hot t x - drift x

def total (x : WallOsc) := selfWave t x + antiWave t x

def primaryField (z : Rad) :=
  (2:K) • af delay z (base t) (base t) + af delay (base t) (base t) z +
    act (pot delay) z

theorem field_ess (hz : Small z) : ess (primaryField t z) := by
  have b := base_small t
  exact (((ess_af hz b b.ess.1).smulK _).add (ess_af b b hz.ess.1)).add (radAct pot_reg hz).ess

theorem total_sum (hz : Small z) :
    Quiet (c 75) (total t (spot 0 z) - spot 0 (primaryField t z)) := by
  have b := base_small t
  have a := ess_af hz b b.ess.1
  have d := ess_af b b hz.ess.1
  have L := (posSpot 0).lin
  have eq : spot 0 (primaryField t z) = (2:K) • spot 0 (af delay z (base t) (base t)) +
      spot 0 (af delay (base t) (base t) z) + spot 0 (act (pot delay) z) := by
    unfold spot primaryField
    rw [L.add ((a.smulK _).add d).1 (radAct pot_reg hz).ess.1,
      L.add (a.smulK _).1 d.1, L.smulK a.1]
  rw [eq, total, selfWave]
  convert (((linear_sum t hz).add (anti_queue t hz)).mono (by price [])).add (drift_sum hz) using 1
  abel

theorem pumpB (x : WallOsc) : pump.B t x = -KC.I • invCoef • total t x := by
  change Cleared.staff.σ⁻¹ • -KC.I • Cleared.staff.rate •
    ((2:K) • G3 x (wave t) (wave t) + G3 (wave t) (wave t) x -
      node.d0 • wEnergy x - wAng node.speed.Ω x) = _
  rw [smul_comm Cleared.staff.σ⁻¹, ← mul_smul, ← gain, mul_assoc Cleared.staff.σ,
    inv_mul_cancel_left₀ sigma_pos.ne', mul_smul]
  congr 2
  unfold total selfWave hot drift antiWave
  module

theorem posB (hx : Pos x) : Pos (pump.B t x) := by
  rw [pumpB]
  have w := wavePos t
  have d : Pos (drift x) :=
    (((osc_laws.energy.pos hx).smulK _).smulK _).add (((osc_laws.ang _).pos hx).smulK _)
  have g : Pos (total t x) :=
    (((cubic_pos hx w w).smulK _).sub d).add ((cubic_pos w w hx).smulK _)
  exact (g.smulK _).smul _

theorem adj (hx : Pos x) (hy : Pos y) :
    kip2 x (selfWave t y) = kip2 (selfWave t x) y := by
  have w := wavePos t
  simp only [selfWave, hot, drift, kip2_add_right, kip2_add_left, kip2_sub_right,
    kip2_sub_left, kip2_real_left, kip2_real_right]
  rw [osc_laws.energy.adj hy.1 hx.1, (osc_laws.ang _).adj hy.1 hx.1, pull₁ hy w w hx]

theorem hamilton (hx : Pos x) (hy : Pos y) :
    ipR (KC.I • pump.B t x) y = ipR x (KC.I • pump.B t y) := by
  have w := wavePos t
  simp only [pumpB, ← mul_smul KC.I, mul_neg, KC.I_mul_I, neg_neg, one_smul, total, ipR_smul,
    ipR_smul', ipR_add, ipR_add']
  unfold ipR antiWave
  rw [adj t hx hy, kip2_real_right, kip2_real_left,
    KC.smul_re, KC.smul_re, pull₃ w w hy hx, KC.conj_re]

attribute [local irreducible] Pins.interval

theorem emitted (θ) (j : Index) (v) :
    pump.emitWall θ j v = spot 0 (Fan.join θ j.k j.b v) := by
  rw [spot,qzero]; rfl

theorem outer_claim (hx : Pos x) (px : Price 0 (knorm2 x))
    (perp : ∀ j v, Core v → ipR (pump.emitWall (colors t) j v) x = 0) :
    High 0 (ipR x (pump.B t x)) := by
  let a := instAdj (node.q 0) (node.u 0) x
  have p := posSpot 0
  have ha : ess a := p.adj_ess hx
  have pa : Price 0 (knorm2 a) := by
    unfold a; rw [p.adj_norm hx.1]; zprice [px]
  have orth (j : Index) (v) (hv : Core v) :
      kip2 (Fan.join (colors t) j.k j.b v) a = 0 := by
    rw [← kip2_conj_symm, show a = _ from rfl,
      ← p.adj (join_band _ j v).ess.1 hx.1, kip2_conj_symm]
    change kip2 (spot 0 _) x = 0
    rw [← emitted]
    ext
    · rw [KC.zero_re]; exact perp j _ hv
    · have h := perp j (ii v) (hv.J.smul _)
      rw [pump.emit_ii, ipR, kip2_smul_left] at h
      simpa [KC.mul_re] using h
  have high : High 0.05 (kip2 a (af delay (base t) (base t) a)) :=
    FanTheory.outer priceDelay (pure_colors t) ha ha pa pa fun _ g b v hv => by
      simpa only [Index.k_mk, Index.b_mk] using orth (.mk g b) v hv
  have q := anti_open t hx (px.mono (by price [])) x hx px
  have b := base_small t
  rw [kip2_sub_right, spot, p.adj (ess_af b b ha.1).1 hx.1] at q
  have s : (kip2 x (selfWave t x)).im = 0 := by
    have h : kip2 x (selfWave t x) = conj (kip2 x (selfWave t x)) :=
      (adj t hx hx).trans (kip2_conj_symm _ _).symm
    have g := congrArg KC.im h
    rw [KC.conj_im] at g
    karith [g]
  rw [pumpB, ipR, kip2_smul_right, kip2_real_right, total, kip2_add_right]
  simp only [KC.mul_re, KC.smul_im, KC.add_im, s, KC.neg_re, KC.neg_im,
    KC.I_re, KC.I_im, neg_zero, zero_mul, zero_add]
  have h : High 0 (kip2 x (antiWave t x)) := by
    simpa only [a, sub_add_cancel] using
      (q.high (by price [])).add (high.mono (show 0 ≤ (0.05 : ℝ) by norm_num))
  zprice [priceIC,h]

/-! ## Covariance -/

variable (j : Index) {v : pins.V}

theorem price_piece (pv : Price (-c 22) v) (e) :
    Price (-c 23) (emit j.k j.b v e + echo j.k j.b v e) := by
  have E := emit_band j.good j.b v
  have F := echo_band j.good j.b v
  have b := ip_eq j.good j.b v v
  rw [v.ip_self, ← KC.ofK_pow] at b
  have h := congrArg KC.re b
  simp only [KC.re_sum, KC.add_re, KC.conj_re, (E _).ess.1.integrableZ.kip2_self,
    (F _).ess.1.integrableZ.kip2_self, KC.ofK_re] at h
  have g := (Finset.single_le_sum (by intros; positivity) (Finset.mem_univ e)).trans h.ge
  have piece {x} (hx : RadBand 20 x) (n : knorm2 x ^ 2 ≤ v.size ^ 2) : Price (-c 23) x := by
    have m := (Pins.V.price_size_iff.mpr pv).of_le (knorm2_nonneg _)
      (le_of_sq_le_sq n v.size_nonneg)
    exact (hx.band.price_of_price_knorm2 m).mono (by rw [card]; push_cast; price [])
  exact (piece (E e) ((le_add_of_nonneg_right (sq_nonneg _)).trans g)).add
    (piece (F e) ((le_add_of_nonneg_left (sq_nonneg _)).trans g))

abbrev arcPkt (v) := Fan.join (colors t) j.k j.b v

theorem priceC (e) : Price 0 (colors t e) := by
  rw [colors_eq]; zprice []

theorem smallArc (pv : Price (-c 22) v) : Small (arcPkt t j v) :=
  ⟨(join_band _ _ _).mono (by price []), Price.sum fun e _ =>
    ((priceC t e).smul (price_piece j pv e)).mono (by price [])⟩

def tempo (v) (u : Side → K) :=
  ∑ e, u e • colors t e • (emit j.k j.b v e + echo j.k j.b v e)

theorem tempo_rad (v u) : RadBand 20 (tempo t j v u) :=
  .sum fun _ _ => (((emit_band j.good _ _ _).add (echo_band j.good _ _ _)).smul _).smulK _

theorem tempo_error (pv : Price (-c 22) v) :
    Quiet (c 75) (spot 0 (tempo t j v speed) - spot 0 (tempo t j v freq0)) := by
  have m : Price (c 76) (tempo t j v speed - tempo t j v freq0) := by
    rw [tempo,tempo, ← Finset.sum_sub_distrib]
    refine Price.sum fun e _ => ?_
    rw [← sub_smul]
    zprice [(speed_diff e).sub_symm, priceC t e, price_piece j pv e]
  have r := tempo_rad t j v
  rw [spot, ← (posSpot 0).lin.sub (r _).ess.1 (r _).ess.1]
  exact (quiet_packet 0 ((r _).sub (r _)) m).mono (by price [])

theorem emitted_d (v) :
    pump.emitWall (dColors t) j v =
      -KC.I • invCoef • spot 0 (tempo t j v freq0) := by
  have e := (tempo_rad t j v freq0).ess
  rw [emitted, spot, ← (posSpot 0).lin.smulK e.1,
    ← (posSpot 0).lin.smul (e.smulK _).1, Fan.join, tempo,
    Finset.smul_sum, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dColors, mul_smul, smul_assoc, smul_assoc]

theorem dynamics (hv : Core v) :
    Fan.join (colors t) j.k j.b (pump.A j v) =
      -KC.I • invCoef • (primaryField t (arcPkt t j v) - tempo t j v speed) := by
  change Fan.join _ _ _ ((KC.I * (cursor : KC)) • J (H delay j.k j.b v)) = _
  rw [mul_comm KC.I, mul_smul, ← KC.algebraMap_apply, IsScalarTower.algebraMap_smul,
    join_smul j.good, join_I_J j.good, join_H delay j.good _ (pure_colors t) hv]
  change cursor • KC.I • plank • (primaryField t (arcPkt t j v) - tempo t j v speed) = _
  rw [smul_comm cursor, ← mul_smul, cursor_eq, div_mul_cancel₀ _ plank_pos.ne',
    neg_smul, smul_neg, neg_smul]

theorem motion : pump.Motion where
  pos := posB
  hamilton := hamilton
  outer := outer_claim
  covary t j v hv pv x hx px := by
    have s := smallArc t j pv
    let z := arcPkt t j v
    let e := total t (spot 0 z) - (spot 0 (primaryField t z) - spot 0 (tempo t j v speed)) -
      spot 0 (tempo t j v freq0)
    have q : Quiet (c 75) e := by
      unfold e; rw [← sub_add, add_sub_assoc]
      exact (total_sum t s).add (tempo_error t j pv)
    have a := field_ess t s
    have b := (tempo_rad t j v speed).ess
    change Price _ (ipR x (pump.B t (pump.emitWall (colors t) j v)) -
      ipR x (pump.emitWall (colors t) j (pump.A j v)) - ipR x (pump.emitWall (dColors t) j v))
    rw [← ipR_sub', ← ipR_sub', pumpB, emitted_d, emitted, emitted, dynamics t j hv]
    unfold spot
    rw [(posSpot 0).lin.smul ((a.sub b).smulK _).1, (posSpot 0).lin.smulK (a.sub b).1,
      (posSpot 0).lin.sub a.1 b.1]
    simp only [← smul_sub]
    change Price _ (ipR x (-KC.I • invCoef • e))
    rw [ipR, kip2_smul_right, kip2_real_right]
    zprice [priceIC,q x hx px]

end

/-!
# Reading the unstable signal

Reflecting proof, ADS hstable. We transfer optical detection on the exceptional
block to the cylinder score. The variance bound controls observations on the
full oscillator; the AF approximation identifies the azimuthal signal on
the measured rows. The latter comparison incurs very small *absolute* error,
before taking any shadow.
-/

section
open WGeo Pack Mem Fan Fan.FanTheory ZoomCalc
open scoped ComplexConjugate Matrix

variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Rotor] [Through] [FanTheory]
  [IntegrationTheory] [GenericTheory] [KIPTheory] [InstallTheory]
  [OptNorm] [SecNorm] [Loft] [Vapor] [Turn] [Wish] [Cleared]
  [HullLaw] [LoftLaws] [RawAD]
  [Palette] [Script] [Lock.Foundry] [LoftLinks] [PrimeLaws] [PoseTheory]
  [TubeTheory] [Echo.Rays.Theory] [SiteTheory] [ElemTheory]
  [MomentTheory] [ThroughTheory] [QuarticTheory] [StrongTheory] [AFTheory]
  [OpticTheory] [SpinTheory]

section

variable [Fact Cleared.x.Settled]
/-! ## Normalization -/

def foremost : ℝ := Real.sqrt (8 * qOpt * Real.pi / coef)

theorem rad_pos : 0 < 8 * qOpt * Real.pi / coef :=
  div_pos (mul_pos (mul_pos (by norm_num) OptNorm.pos) Real.pi_pos) coef_pos

theorem foremost_pos : 0 < foremost := Real.sqrt_pos.mpr rad_pos

abbrev loud : K := K.real foremost

theorem loud_price : ExactPrice 0 loud := .real foremost_pos.ne'

theorem loud_sq : loud ^ 2 = 8 * K.real qOpt * K.pi / K.real coef := by
  rw [loud, foremost, ← map_pow, Real.sq_sqrt rad_pos.le]
  simp [K.pi, map_ofNat]

theorem loud_eq :
    4 * K.real qOpt * Cleared.staff.α / K.sqrt Cleared.staff.σ = loud * root 0 := by
  have pos : 0 < (K.real qOpt : K) := by simpa using K.real_strictMono OptNorm.pos
  change 4 * K.real qOpt * K.sqrt (mon (s 600) / (2 * K.real qOpt)) / _ = _
  have a := div_pos (mon_pos (s 600)) twoOpt
  apply (sq_eq_sq₀ (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) pos.le)
    (K.sqrt_pos.mpr a).le) (K.sqrt_pos.mpr sigma_pos).le)
    (mul_nonneg (by simpa using (K.real_strictMono foremost_pos).le) (root_pos 0).le)).mp
  rw [div_pow, mul_pow, K.sq_sqrt a.le, K.sq_sqrt sigma_pos.le, sigma,
    mul_pow loud, loud_sq, root_sq]
  field_simp [(mon_pos (s 600)).ne', pos.ne', K.pi_pos.ne', une 0, coefPos.ne']
  ring

def aim (n : KS2) : Sp := (2 : K) • momUnit n

theorem aim_freq (n) : erg (aim n) = 1 := by
  rw [aim, erg_smul, erg, (momUnit_spec n).2]
  norm_num

theorem aim_dir (n) : Pack.dir (aim n) = n := by
  rw [aim, Pack.dir_smul (by norm_num), (momUnit_spec n).1]

theorem scale {z} (h : erg z = 1) : ExactPrice 0 z :=
  ⟨price_erg.mp (by rw [h]; zprice []), low_erg.mp (by rw [h]; zprice [])⟩

theorem probe_price (n) : Price (-(c 41 : ℝ)) (Staff.probe n) := by
  apply (kOrth_twMove 0).price_iff.mpr
  change Price _ (aim (-n), (0 : Sp))
  zprice [scale (aim_freq (-n))]

theorem probe_horz (n) : twHorizontal (Staff.probe n) := by
  rw [Staff.probe, twBroad, twHorizontal_iff_twX, twX_twMove, twX]
  simp

/-! ## Full Hilbert space estimates -/

variable {x : WallOsc} {z : Rad}

theorem opticPay (hx : Pos x) (px : Pay x) (hz : Small z) (i n) :
    Price (-(c 44 : ℝ)) (node.u i • optic (spot i z) x (Staff.probe n)) := by
  let m := mon (c 42)
  have py : Price 0 (knorm2 (m • x)) := by
    rw [knorm2_smulK]
    unfold m
    zprice [show Price _ _ from px]
  have h := price_optic_variance (by price []) (narrow i (by price [])) hz
    (hx.smulK m).1 py (probe_price n) (probe_horz n) (node.q i)
  rw [(optic_anti (hz.positive i).1 _).smulK hx.1, smul_comm _ m] at h
  simpa [inv_smul_smul₀ (mon_pos _).ne', m] using
    (show Price (-(c 44 : ℝ)) (m⁻¹ • _) from
      ((ExactPrice.mon _).inv.1.smul h).mono (by price []))

private theorem primary_only (f : Site → KC) (lf : Lifts f)
    (pf : ∀ i, i ≠ 0 → Price (3 * Jj) (f i)) :
    Price (c 76) ((∫ᶻ i, f i ∂siteZ) - f 0) := by
  have l : Lifts (fun i : Site => if i = 0 then f 0 else 0) :=
    Site.Ticks.lifts (g := fun n =>
      if n = (0 : Site).tick then rep (f 0) else rep (0 : KC))
      (fun _ => reads_ite Site.eq_tick (.rep _) (.rep _))
  have p := price_siteZ (p := 3 * Jj) (lf.sub l) (fun i => by
    split
    · subst i; rw [sub_self]; exact .zero
    · rw [sub_zero]; exact pf i ‹_›)
  rw [integralZ_sub, siteZ_spike] at p
  exact p.mono (by price [])

variable (t : K) (n : KS2)

private theorem primary_spoke (hx : Pos x) (px : Pay x) :
    Price (c 76) (root 0 • optic (wave t) x (Staff.probe n) -
      node.u 0 • optic (spot 0 (cell t 0)) x (Staff.probe n)) := by
  have l : Lifts (fun i => optic (spoke t i) x (Staff.probe n)) := by
    obtain ⟨p,bx⟩ := hx.1
    refine lifts_optic (fun i _ => (bandSpoke t i).mono (le_max_left _ p) (le_max_left _ _))
      (fun _ _ => bx.mono (le_max_right _ _) (le_max_right _ _)) ?_ ?_ (.const _)
    · exact (liftSpoke t).mono (Set.subset_univ _)
    · unfold LiftPacket Function.uncurry; zread [hx.1.lifts]
  have key (i) := (optic_lin hx.1 (Staff.probe n)).smulK
    ((cell_small t i).positive i).1 (root i)
  rw [← root_sq, pow_two, mul_smul, ← key, totalWave,
    optic_integralZ_left (fun i _ => bandSpoke t i)
      ((liftSpoke t).mono (Set.subset_univ _)) hx.1, ← integralZ_smul]
  refine primary_only (fun i => root 0 • optic (spoke t i) x (Staff.probe n))
    (by zread [l]) (fun i hi => ?_)
  rw [spoke, key]
  have h := ((root_price 0).1.div (root_price i).2).smul (opticPay hx px (cell_small t i) i n)
  rw [width_zero, ← root_sq, pow_two, mul_smul, ← mul_smul (_ / _),
    div_mul_cancel₀ _ (root_pos i).ne'] at h
  exact h.mono (by price [ordinary hi])

def nearOpt (x) := node.u 0 • optic (spot 0 (base t)) x (Staff.probe n)

theorem near_ping (hx : Pos x) (px : Pay x) :
    Price (c 76) (Cleared.staff.ping t n x - loud * (nearOpt t n x).re) := by
  have h : Price (c 76) (node.u 0 • optic (spot 0 (cell t 0)) x (Staff.probe n) -
      nearOpt t n x) := by
    rw [nearOpt, ← smul_sub,
      ← (optic_lin hx.1 _).sub ((cell_small t _).positive _).1 ((base_small t).positive _).1,
      spot_grain, (optic_lin hx.1 _).smulK ((grain_small t).positive _).1, smul_comm]
    zprice [opticPay hx px (grain_small t) 0 n]
  have p := (primary_spoke t n hx px).add h
  rw [sub_add_sub_cancel] at p
  rw [Staff.ping, loud_eq, mul_assoc, ← KC.smul_re, ← mul_sub, ← KC.sub_re]
  zprice [loud_price, p]

theorem pricePing (hx : Pos x) (px : Pay x) :
    Price (-(c 45 : ℝ)) (Cleared.staff.ping t n x) := by
  have p : Price (-(c 44 : ℝ)) (nearOpt t n x) := opticPay hx px (base_small t) _ _
  rw [← sub_add_cancel (Cleared.staff.ping t n x) (loud * (nearOpt t n x).re)]
  zprice [near_ping t n hx px, loud_price, p]

theorem hilbert : Cleared.staff.Hilbert := by
  intro t v x hx
  obtain ⟨y,hy,py,-,e⟩ := scale_pos hx
  have g : Cleared.staff.ping t v x = knorm2 x * Cleared.staff.ping t v y := by
    conv => lhs; rw [← e]
    rw [Staff.ping, (optic_anti (wavePos t).1 _).smulK hy.1, KC.smul_re, mul_left_comm]
    rfl
  rw [g, abs_mul, abs_of_nonneg (knorm2_nonneg _), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (knorm2_nonneg _)
  zprice +sign [pricePing t v hy (py.mono (by price []))]

/-! ## Angular regularity -/

private theorem represent (bx : Band (c 170) x) :
    ∃ z, Band (c 170) z ∧ inst 0 1 z = x := by
  have g := install 0 zero_lt_one
  have b : Band (c 170) (instAdj 0 1 x) := by
    simpa using g.adj_band (by price []) .one bx
  refine ⟨(2 : K)⁻¹ • instAdj 0 1 x, b.const_smul ((2 : K)⁻¹), ?_⟩
  rw [g.lin.smulK b.softZ, g.inst_adj bx.softZ, ← two_smul K x,
    inv_smul_smul₀ (by norm_num : (2 : K) ≠ 0)]

variable [KGeom] [ArcTheory]

theorem pingReg (bx : Band (c 170) x) :
    RegularZ (10*c 170) (fun n => Cleared.staff.ping t n x) Set.univ := by
  unfold Staff.ping
  refine (RegularZ.const _).mul (RegularZ.re ?_)
  obtain ⟨z,bz,ez⟩ := represent (waveBand t)
  obtain ⟨y,by',ey⟩ := represent bx
  have h := (regular_crossOpt (by price []) bz by' zero_lt_one 0 0).pre
    (tightZ_ksph_neg 2) (by price []) (Set.mapsTo_univ _ _)
  simp only [crossOpt, ez, ey, one_smul] at h
  exact h

theorem pingClose (hx : Pos x) (px : Pay x) (bx : Band (c 170) x) (n' : KS2)
    (h : Price (0.01 * (s 600 : ℝ)) (n.val - n'.val)) :
    Price (c 72) (Cleared.staff.ping t n x - Cleared.staff.ping t n' x) := by
  have q := (((pingReg t bx).hol n' trivial).pull_ksph (by price [])).price_sub_disc
    (fun _ _ => pricePing t _ hx px) (h.high (by price [])) mem_disc_self h
  rw [KSph.toSph_val_self, KSph.toSph_val_self] at q
  exact q.mono (by price [])

/-! ## AF comparison on primary -/

theorem pingAF (hz : Small z) {w} (hw : erg w = 1) (dw : Pack.dir w = -n) :
    Price (c 76) (Cleared.staff.ping t n (spot 0 z) -
      loud * (afOpt delay (base t) z (w,0)).re) := by
  have s := scale hw
  have h := optic_self_af (by price []) (narrow 0 (by price [])) (base_small t) hz
    (Z := (w,0)) (by zprice [s]) (s.2.mono (by price [])) (node.q 0)
  have e : node.u 0 • optic (spot 0 (base t)) (spot 0 z)
      (twLoc (node.q 0) (node.u 0) (w,0)) = nearOpt t n (spot 0 z) := by
    rw [show twLoc _ _ (w,0) = twBroad 0 w from by simp [twLoc, qzero, twBroad]]
    unfold spot
    rw [optic_broad (base_small t).ess.1 hz.ess.1 (upos _), hw, dw, one_smul]
    rfl
  rw [width_zero, e, ← delay] at h
  have g : Price (c 76) (loud * (nearOpt t n (spot 0 z)).re -
      loud * (afOpt delay (base t) z (w,0)).re) := by
    rw [← mul_sub, ← KC.sub_re]
    zprice [loud_price, h]
  simpa using (near_ping t n (hz.positive 0) (hz.pay 0)).add g

/-! ## Azimuthal average -/

theorem spin_meridian (φ z : K) :
    KS2.rotate (KS3.az φ) (KS2.longitude 0 z) = KS2.longitude φ z := by
  apply Subtype.ext
  change KS3.rotate _ *ᵥ _ = _
  rw [KS3.az_mulVec, KS2.longitude_val', KS2.longitude_val']
  simp [mul_comm]

private theorem rad_sum {a : Side → Rad} (ha : ∀ i, SoftZ (a i)) (s : Finset Side) :
    SoftZ (∑ i ∈ s, a i) := by
  change SoftZ (fun z => (∑ i ∈ s, a i) z)
  simp only [Finset.sum_apply]
  exact SoftZ.sum (fun i _ => ha i)

private theorem map_rad_sum (f : Rad → KC) (zf : f 0 = 0)
    (af : ∀ {x y}, SoftZ x → SoftZ y → f (x+y) = f x + f y)
    {a : Side → Rad} (ha : ∀ i, SoftZ (a i)) (s : Finset Side) :
    f (∑ i ∈ s, a i) = ∑ i ∈ s, f (a i) := by
  induction s using Finset.induction_on with
  | empty => simp [zf]
  | insert _ _ h ih => rw [Finset.sum_insert h, af (ha _) (rad_sum ha _), ih, Finset.sum_insert h]

def spinRate (e : Side) := Pose.omega e

theorem axial {a e b x} (hx : Fit a e 0 b x) (φ : K) :
    rspin (KS3.az φ) x = (KC.phase (φ*spinRate e))⁻¹ • x := by
  rw [eq_inv_smul_iff₀ (KC.phase_ne_zero _)]
  simpa [freq, spinRate] using hx.axial φ

private theorem softScalar {z : Rad} (h : SoftZ z) (c : KC) : SoftZ (c • z) := h.const_smul c

theorem spin_soft {a e b x} (hx : Fit a e 0 b x) (φ : K) :
    SoftZ (rspin (KS3.az φ) x) := by
  rw [axial hx]
  exact softScalar hx.ess.1 _

theorem azimuth {a e b x a' j b' y} (hx : Fit a e 0 b x) (hy : Fit a' j 0 b' y)
    (φ : K) (Z : Zond) :
    afOpt delay x y (twSpin (KS3.az φ) Z) =
      KC.phase ((spinRate e - spinRate j) * φ) * afOpt delay x y Z := by
  have lx := hx.axial φ
  have ly := hy.axial φ
  conv => lhs; rw [← lx, ← ly]
  rw [(afOpt_lin (softScalar (spin_soft hy φ) _) _ _).smul (spin_soft hx φ),
      (afOpt_anti (spin_soft hx φ) _ _).smul (spin_soft hy φ),
      afOpt_rspin hx.ess.1 hy.ess.1, ← mul_smul, KC.conj_phase, ← KC.phase_add, smul_eq_mul]
  simp only [freq, spinRate, add_zero]
  rw [sub_mul, mul_comm φ, mul_comm φ, sub_eq_add_neg]

def touch (v) := -KC.I • arcPkt t ex v

theorem touch_expansion {v} (hv : sharp v = v) :
    touch t v = ∑ j, (2 * colors t j * -KC.I) • emit 0 false v j := by
  rw [touch, arcPkt, k_ex, b_ex, Fan.join, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [echo, neg_zero, hv, ← two_smul KC, ← mul_smul, ← mul_smul]
  congr 1
  ring

def chord (v) (Z : Zond) (e j) :=
  2 * colors t e * conj (colors t j) *
    afOpt delay (X e) (-KC.I • emit 0 false v j) Z

def melody (v : pins.V) (Z : Zond) (φ : K) : KC :=
  ∑ e, ∑ j, KC.phase ((spinRate e - spinRate j) * φ) * chord t v Z e j

theorem melody_eq {v} (hv : sharp v = v) (Z) (φ) :
    afOpt delay (base t) (touch t v) (twSpin (KS3.az φ) Z) = melody t v Z φ := by
  have hx e := (fit_X e).ess.1
  have hy j := (emit_fit .zero false v j).ess.1
  have fx e := softScalar (hx e) (colors t e)
  have fy j := softScalar (hy j) (2 * colors t j * -KC.I)
  have l := afOpt_lin (rad_sum fy Finset.univ) delay (twSpin (KS3.az φ) Z)
  rw [base, pack, touch_expansion t hv, map_rad_sum (fun x => afOpt delay x _ _)
    l.zero l.add fx]
  refine Finset.sum_congr rfl fun e _ => ?_
  have a := afOpt_anti (fx e) delay (twSpin (KS3.az φ) Z)
  rw [map_rad_sum (fun y => afOpt delay _ y _) a.zero a.add fy]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [a.smul (hy j), (afOpt_lin (hy j) _ _).smul (hx e),
      azimuth (fit_X e) (emit_fit .zero _ _ _),
      chord, (afOpt_anti (hx e) _ _).smul (hy j)]
  simp only [smul_eq_mul, map_mul, map_ofNat]
  ring

private theorem wash {k : K} (hk : IntK k) (h : k ≠ 0) (b : KC) :
    (∫ᶻ φ, KC.phase (k * (φ + K.pi)) * b ∂circleZ) = 0 := by
  simpa only [mul_add, KC.phase_add, mul_assoc, modeZ, neg_mul, neg_neg, smul_eq_mul] using
    modeZ_const_of_ne hk.neg (neg_ne_zero.mpr h) (KC.phase (k*K.pi) * b)

def meridian (y : K) : Sp := aim (KS2.longitude 0 (plume * y))

theorem melody_signal (v) (y) :
    (∫ᶻ φ, melody t v (meridian y,0) (φ + K.pi) ∂circleZ).re = 2 * torch delay v y := by
  simp only [melody, spinRate, integralZ_sum, torch, Finset.mul_sum]
  rw [KC.re_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ _)
    (fun j _ ne => wash ((PoseTheory.omega_int _).sub (PoseTheory.omega_int _))
      (sub_ne_zero.mpr (PoseTheory.omega_injective.ne ne.symm)) _)]
  simp only [sub_self, zero_mul, KC.phase_zero, one_mul, circleZ_const]
  rw [chord, mul_assoc 2, KC.mul_conj, ← KC.sq_abs, pure_colors t e]
  simp [two_mul, meridian, aim]

private theorem pointwise {v} (hv : sharp v = v) (sv : Small (touch t v)) (y φ : K) :
    Price (c 76) (Cleared.staff.ping t (KS2.longitude φ (plume*y)) (spot 0 (touch t v)) -
      loud * (melody t v (meridian (-y),0) (φ + K.pi)).re) := by
  rw [← melody_eq t hv, twSpin]
  dsimp only
  rw [show spin (KS3.az (φ+K.pi)) 0 = 0 from
    (kOrth_spin _).linear.map_zero]
  have h : erg (meridian (-y)) = 1 := aim_freq _
  refine pingAF t _ sv (by rw [erg_spin,h]) ?_
  rw [dir_spin _ (erg_pos.mp (by rw [h]; exact zero_lt_one)), meridian, aim_dir,
    spin_meridian, mul_neg, KS2.longitude_neg]

theorem azimuth_signal {v} (hv : sharp v = v) (sv : Small (touch t v))
    (b : Band (c 170) (spot 0 (touch t v))) (y) :
    Price (c 76) ((∫ᶻ φ, Cleared.staff.ping t (KS2.longitude φ (plume*y))
      (spot 0 (touch t v)) ∂circleZ) - 2*loud * torch delay v (-y)) := by
  rw [mul_comm 2, mul_assoc, ← melody_signal t, re_integralZ,
    ← integralZ_const_mul, ← integralZ_sub]
  refine price_circleZ ?_ (fun φ _ => pointwise t hv sv y φ)
  refine LiftsOn.sub ((pingReg t b).liftsOn.comp ?_ (Set.mapsTo_univ _ _)) ?_
  · exact ⟨fun x => S2.longitude x (rep (plume*y)), fun _ _ _ h => h.longitude (.rep _)⟩
  · unfold melody; zread

/-! ## Detection -/

namespace Bank

variable (r : Bank pump) (i : Fin r.d.m)

theorem rowArc : Small (arcPkt t ex (r.d.y i)) :=
  smallArc t ex ((r.exc.y_price i).mono (by price []))

theorem rowTouch : Small (touch t (r.d.y i)) := by
  unfold touch
  exact ⟨(r.rowArc t i).1.smul _, by zprice [(r.rowArc t i).price]⟩

theorem row_eq : -KC.I • r.score.row t i = spot 0 (touch t (r.d.y i)) := by
  rw [touch, spot, (posSpot 0).lin.smul (r.rowArc t i).ess.1]
  exact congrArg (-KC.I • ·) (emitted (colors t) ex (r.d.y i))

theorem bandTouch : Band (c 170) (spot 0 (touch t (r.d.y i))) := by
  rw [← r.row_eq]
  exact (r.register.row_note t i).band.const_smul (-KC.I)

open Detect

def reading (y) := Detect.circle (r.score.hit Cleared.staff) t (beltK*y)

def echoTorch (y) := (2*loud) • fun i => torch delay (r.d.y i) (-y)

theorem priceReading (y) : Price (c 76) (r.reading t y - r.echoTorch y) := by
  rw [reading, Detect.circle, ← circleZ_eq_boxZ]
  intro i
  simp only [Pi.sub_apply, integralZ_apply, Score.hit, r.row_eq]
  exact azimuth_signal t (r.exc.y_real i) (r.rowTouch t i) (r.bandTouch t i) y

theorem shows (f : Flaring delay r.d) : Shows (r.score.hit Cleared.staff) r.score.A where
  bounded t n i := by
    rw [Score.hit, r.row_eq]
    exact (pricePing t n ((r.rowTouch t i).positive _) ((r.rowTouch t i).pay _)).mono
      (by price [])
  close t n n' h i := by
    rw [Pi.sub_apply, Score.hit, Score.hit, r.row_eq]
    exact pingClose t n ((r.rowTouch t i).positive _) ((r.rowTouch t i).pay _)
      (r.bandTouch t i) n' h
  still t y _ := by
    have p := (r.priceReading t y).sub (r.priceReading 0 y)
    rw [sub_sub_sub_cancel_right] at p
    exact p.mono (by price [])
  limit := by
    obtain ⟨C,Q,cC,dC,cQ,full⟩ := f
    have hdet := isUnit_iff_ne_zero.mpr r.exc.det
    have h := Matrix.nonsing_inv_mul r.d.P hdet
    refine ⟨_, _, C, (-(2*foremost)) • Q, Matrix.mul_nonsing_inv _ hdet, h,
      r.exc.price_P.mono (by price []), r.exc.price_inv.mono (by price []), ?_, dC, ?_, ?_⟩
    · change Shadows ((-plume) • (_ * r.d.Aᵀ * _)) C
      rw [mul_assoc, neg_smul, ← smul_neg, ← mul_neg, ← neg_mul, ← r.exc.change_basis,
        ← mul_assoc, h, one_mul]
      exact cC
    · intro y y' hy
      have g := cQ _ _ hy.neg
      have e : (fun i => erf (-y' / book.width i)) = -(fun i => erf (y' / book.width i)) := by
        funext i; rw [neg_div, erf_neg, Pi.neg_apply]
      rw [e, Matrix.mulVec_neg] at g
      have s : Shadows (2*loud) (2*foremost) := by
        simpa only [map_mul, map_ofNat] using Shadows.real (2*foremost)
      have a := s.smul g
      rw [← Matrix.mulVec_smul, smul_neg, ← neg_smul, ← Matrix.smul_mulVec,
        ← Matrix.transpose_smul] at a
      have p : Price (-(c 19 : ℝ)) r.d.Pᵀ := fun i j => r.exc.price_P j i
      have b := ((p.mulVec (r.priceReading 0 y)).high (by price [])).shadows
      rw [Matrix.mulVec_sub, echoTorch] at b
      have f := b.add a
      rw [sub_add_cancel, zero_add] at f
      exact f
    · have ne : -(2*foremost) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by norm_num) foremost_pos.ne')
      simp only [Matrix.smul_mulVec, smul_eq_zero, ne, false_or]
      exact full

end Bank

end

/-! ## Assembly -/

variable [KGeom] [ArcTheory] [TrackTheory] [SmallBook] [ShiftTheory] [PolarGap] [LevelGap]

theorem shiftBound [Fact Cleared.x.Settled] : cursor * plank ≲ₖ[haze] 1 := by
  rw [cursor_eq, div_mul_cancel₀ _ plank_pos.ne', invCoef, ← map_inv₀, ← map_neg]
  exact KBound.real _

theorem stable [Fact Cleared.x.Settled] (j : Index) (h : j ≠ ex) :
    (pump.band j).Stable (c 19) := by
  change (Fan.band delay cursor j.k j.b).Stable _
  by_cases hj : 1 < |j.k|
  · refine ShiftTheory.stable priceDelay shiftBound j.good hj _ _ ?_
    have m : (book.n : ℝ) ≤ c 10 := by exact_mod_cast SmallBook.size
    price [m]
  have low : j.k = 0 ∨ |j.k| = 1 := by
    refine or_iff_not_imp_left.mpr fun g => le_antisymm (le_of_not_gt hj) ?_
    have i : IntK |j.k| := by
      rcases abs_choice j.k with e|e
      · rw [e]; exact j.good.1
      rw [e]; exact j.good.1.neg
    simpa using IntK.zero.add_one_le i (abs_pos.mpr g)
  cases b : j.b with
  | true => exact LevelGap.stable priceDelay low
  | false =>
    exact PolarGap.stable priceDelay (low.resolve_left fun z =>
      h (Index.ext (z.trans k_ex.symm) (b.trans b_ex.symm)))

theorem transferTheory [Screen.Tidy] [Screen.Portal] [ClearedSuccess] :
    TransferTheory := by
  have : Fact Cleared.x.Settled := ⟨ClearedSuccess.profile.success.toSettled⟩
  refine ⟨hilbert, ?_⟩
  obtain ⟨d,k,exc,f⟩ := PolarGap.exception priceDelay
  have hd : (pump.band ex).Exception (c 19) sharp d := by
    rw [PumpData.band, k_ex, b_ex]; exact exc
  obtain ⟨r,rfl⟩ := pump.bank stable hd
  exact ⟨_, k, r.score, r.good motion, r.shows f⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.WStable.Transfer.transferTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Transfer
