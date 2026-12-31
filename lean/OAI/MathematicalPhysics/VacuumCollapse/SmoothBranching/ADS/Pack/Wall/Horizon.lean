module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Wall.Front
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIExpanded
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferOps

/-!
# Exact retarded marking at the horizon

ADS qpackwall. We compute the short-pulse asymptotics by combining the
global Gaussian kernel with adapted transport. This file gives the exact
initial data at the horizon (`Horizon`, via `horizon_of_axis` and
`Pole.axis`). Sections:

* Leading film (weighted radiation).
* Horizon exchange (a differential, small helicity swap).
* Horizon formula, reduction via polar coordinates.
* Moment formula on axis: coherent state computation.

# Leading film

The candidate leading term of marking is just radiation with a frequency
weight. Here we set it up as an exact isomorphism between tubes/screens
(with price estimates). `lead_kernel` exhibits the integral that will
identify it at the horizon.

We also gather pairing estimates on tubes for use in the response calculation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Wall

set_option autoImplicit false

-- Internal lemmas for WallTheory. Often used together with these deps available.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

section

open Matrix Set Filter KSpin ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

def loadSize : K := K.real (16 * Real.sqrt 2 * Real.pi^2 / 3)
def loadAmp : KC := KC.I * loadSize
def loadSq : K := K.real (512 * Real.pi^4 / 9)

theorem load_price : ExactPrice 0 loadAmp := by
  have e : ExactPrice 0 loadSize := ExactPrice.real (by positivity)
  simpa [loadAmp] using ExactPrice.I.mul e.ofK

theorem amp_ne : loadAmp ≠ 0 := load_price.low.ne_zero

theorem load_sq : conj loadAmp * loadAmp = loadSq := by
  rw [loadAmp,map_mul,KC.conj_I,KC.conj_ofK,mul_mul_mul_comm,neg_mul,KC.I_mul_I,
    neg_neg,one_mul,←KC.ofK_mul,loadSize,←map_mul,loadSq]
  congr 2
  linear_combination (256*Real.pi^4/9) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

def power (m : ℤ) : Rad →ₗ[KC] Rad where
  toFun x z := K.sqrt (erg z)^m • x z
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' c x := funext fun z => smul_comm (K.sqrt (erg z)^m) c (x z)

/-- Radiative loading (complex constant times energy to power 3/2). -/
def load : Rad →ₗ[KC] Rad := loadAmp • power 3

def unload : Rad →ₗ[KC] Rad := loadAmp⁻¹ • power (-3)

def lead (r : KS3) : Rad →ₗ[KC] Film := (radiationLinear r).comp load

def unlead (r : KS3) : Film →ₗ[KC] Rad := unload.comp (unradiationLinear r)

theorem power_apply (m : ℤ) (x : Rad) (z : Sp) :
    power m x z = K.sqrt (erg z)^m • x z := rfl

theorem load_apply (x : Rad) (z : Sp) :
    load x z = loadAmp • K.sqrt (erg z)^3 • x z := by
  simp [load,power_apply,zpow_ofNat]

theorem unload_apply (x : Rad) (z : Sp) :
    unload x z = loadAmp⁻¹ • (K.sqrt (erg z)^3)⁻¹ • x z := by
  simp [unload,power_apply,zpow_ofNat]

variable {p a b : ℝ} {s s' : RayRow} {x y : Rad} {f g : Film} {z : Sp}

private theorem amp_rad (hx : RadBand p x) (hn : x z ≠ 0) :
    Low p (K.sqrt (erg z)) :=
  ((low_erg.mpr (hx.annular _ hn)).sqrt (erg_nonneg z)).mono (by linarith only)

theorem load_unload (hx : RadBand p x) : load (unload x) = x := by
  funext z
  rw [load_apply,unload_apply,smul_comm loadAmp,smul_inv_smul₀ amp_ne]
  by_cases hn : x z = 0
  · simp [hn]
  exact smul_inv_smul₀ (pow_ne_zero 3 (amp_rad hx hn).ne_zero) _

theorem unload_load (hx : RadBand p x) : unload (load x) = x := by
  funext z
  rw [unload_apply,load_apply,smul_comm loadAmp⁻¹,inv_smul_smul₀ amp_ne]
  by_cases hn : x z = 0
  · simp [hn]
  exact inv_smul_smul₀ (pow_ne_zero 3 (amp_rad hx hn).ne_zero) _

theorem price_load (hx : RadBand p x) (px : Price a x) :
    Price (a-3*p) (load x) := by
  intro z
  rw [load_apply]
  by_cases h : x z = 0
  · simp [h]
  have r := (price_erg.mpr (hx.band.support _ h)).sqrt
  exact (load_price.price.smul ((r.pow 3).smul (px.apply z))).mono (by push_cast; linarith only)

theorem price_of_load (hx : RadBand p x) (px : Price a (load x)) :
    Price (a-3*p) x := by
  intro z
  by_cases h : x z = 0
  · simp [h]
  rw [←unload_load hx,unload_apply]
  exact (load_price.inv.price.smul (((amp_rad hx h).pow 3).inv.smul (px.apply z))).mono
    (by push_cast; linarith only)

/-! ## Isomorphism -/

variable [TubeTheory] [ExpandedTheory]

theorem tube_power (hs : RowGood p s) (hx : Tube p s x) (m : ℤ) : Tube p s (power m x) := by
  apply Tube.of_expanded hs
  · intro θ z i
    rw [power_apply,power_apply,erg_phase,Pi.smul_apply,Pi.smul_apply,hx.ess.helic,
      mul_smul_comm]
  · exact fun i => (hx.expanded hs i).smul_sqrt_erg hs m

theorem blend_power (rr : RowPair p s s') (hx : BlendTube p s s' x) (m : ℤ) :
    BlendTube p s s' (power m x) :=
  hx.map (power m) (fun _ h => tube_power rr.fst h _) (fun _ h => tube_power rr.snd h _)
    (fun _ _ _ _ => map_add ..)

theorem tube_load (hs : RowGood p s) (hx : Tube p s x) : Tube p s (load x) :=
  (tube_power hs hx 3).smul _

theorem blend_load (rr : RowPair p s s') (hx : BlendTube p s s' x) :
    BlendTube p s s' (load x) :=
  (blend_power rr hx 3).smul _

theorem tube_lead (hs : RowGood p s) (hx : Tube p s x) :
    ScreenTube p s (lead s.r x) :=
  (tube_load hs hx).radiation hs

theorem blend_lead (rr : RowPair p s s') (hx : BlendTube p s s' x) :
    Screen p s s' (lead s.r x) :=
  hx.map (lead s.r) (fun _ h => tube_lead rr.fst h)
    (fun _ h => by rw [rr.frame]; exact tube_lead rr.snd h) (fun _ _ _ _ => map_add ..)

private theorem tube_unlead (hs : RowGood p s) (hf : ScreenTube p s f) : Tube p s (unlead s.r f) :=
  (tube_power hs (hf.unradiation hs) (-3)).smul _

theorem blend_unlead (rr : RowPair p s s') (hf : Screen p s s' f) :
    BlendTube p s s' (unlead s.r f) :=
  hf.map (unlead s.r) (fun _ h => tube_unlead rr.fst h)
    (fun _ h => by rw [rr.frame]; exact tube_unlead rr.snd h) (fun _ _ _ _ => map_add ..)

private theorem tube_right (hs : RowGood p s) (hf : ScreenTube p s f) :
    lead s.r (unlead s.r f) = f := by
  change radiation s.r (load (unload (unradiation s.r f))) = f
  rw [load_unload ((hf.unradiation hs).rad hs),hs.tubeRules.radiation_unradiation hf]

private theorem tube_left (hs : RowGood p s) (hx : Tube p s x) :
    unlead s.r (lead s.r x) = x := by
  change unload (unradiation s.r (radiation s.r (load x))) = x
  rw [hs.tubeRules.unradiation_radiation (tube_load hs hx),unload_load (hx.rad hs)]

theorem lead_unlead (rr : RowPair p s s') (hf : Screen p s s' f) :
    lead s.r (unlead s.r f) = f := by
  obtain ⟨_,_,h,k,rfl⟩ := hf
  rw [map_add,map_add,tube_right rr.fst h,rr.frame,tube_right rr.snd k]

theorem unlead_lead (rr : RowPair p s s') (hx : BlendTube p s s' x) :
    unlead s.r (lead s.r x) = x := by
  obtain ⟨_,_,h,k,rfl⟩ := hx
  rw [map_add,map_add,tube_left rr.fst h,rr.frame,tube_left rr.snd k]

theorem price_lead_single (hs : RowGood p s) (hx : Tube p s x) (px : Price a x) :
    Price (a-13*p) (lead s.r x) :=
  (hs.tubeRules.price_radiation (tube_load hs hx)
    (price_load (hx.rad hs) px)).mono (by linarith only)

theorem pair_lead (rr : RowPair p s s') (hx : BlendTube p s s' x) (hy : BlendTube p s s' y) :
    filmIP (lead s.r x) (lead s.r y) = kip2 (load x) (load y) :=
  filmIP_radiation _ ((blend_load rr hx).rad rr).nice ((blend_load rr hy).rad rr).nice

/-! ## Supp and pairing estimates -/
variable [PolarTheory] [TT.KTheory] [WallMotionTheory] [InstallTheory]

theorem Screen.locus : CLocus (Screen p s s') :=
  ScreenTube.locus.blend ScreenTube.locus

theorem Screen.lifts (hf : Screen p s s' f) : Lifts f :=
  let ⟨_,_,h,k,e⟩ := hf
  e.symm ▸ h.lifts.add k.lifts

theorem Screen.time (hf : Screen p s s' f) (rr : RowPair p s s') {t φ z : K}
    (h : f (t,φ,z) ≠ 0) : Price 0 t := by
  obtain ⟨g,k,hg,hk,rfl⟩ := hf
  by_cases n : g (t,φ,z) = 0
  · rw [Pi.add_apply,n,zero_add] at h
    exact strip.time (hk.support _ _ _ h) rr.snd
  exact strip.time (hg.support _ _ _ n) rr.fst

variable [IntegrationTheory] [GenericTheory]

/-- Any time integral with support of price zero can be cut to a fixed box. -/
theorem cut_time {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup R] [Module ℝ R] [Reps A R] [RepsCart A R] {g : K → A}
    (l : Lifts g) (h : ∀ t, g t ≠ 0 → Price 0 t) (hp : 0 < p) :
    integralZ volumeZ g = integralZ (boxZ (-(mon (-p))) (mon (-p))) g := by
  have e := neg_le_self (mon_pos (-p)).le
  refine volumeZ_eq_boxZ l (fun _ => e) (fun t n => ?_)
  rw [boxZ_set_k,uIcc_of_le e,mem_Icc, ←abs_le]
  exact (((h t n).high (neg_lt_zero.mpr hp)).abs_lt
    (ExactPrice.mon _).low).le.trans (abs_of_pos (mon_pos _)).le

theorem price_filmIP (rr : RowPair p s s') (hf : Screen p s s' f) (hg : Screen p s s' g)
    (pf : Price a f) (pg : Price b g) :
    Price (a+b) (filmIP f g) := by
  let h (y : K × K) (t : K) := kip (f (t,y)) (g (t,y))
  have l := hf.lifts.kip hg.lifts
  have l₁ (y) : Lifts (h y) := (LiftsOn.id.pair (.const y)).post l
  have sup (y t) (n : h y t ≠ 0) : Price 0 t := by
    obtain ⟨φ,z⟩ := y
    apply hf.time rr (φ := φ) (z := z)
    intro e
    exact n (by simp [h,e])
  let j (y : K × K) := ∫ᶻ t, h y t
  have lj : Lifts j :=
    (LiftsOn.integralZ_finite (μ := boxZ (-(mon (-p))) (mon (-p))) (f := h)
      ((LiftsOn.id.snd.pair LiftsOn.id.fst).post l)).congr
      (fun y _ => (cut_time (l₁ y) (sup y) rr.fst.width_pos).symm)
  have pj (y) : Price (a+b) (j y) :=
    (price_volumeZ (l₁ y) (fun t => (pf.apply (t,y)).kip (pg.apply (t,y))) (sup y)).mono
      (by simp)
  have m : Price 0 (boxZ 0 (2*K.pi)).mass := by
    rw [boxZ_mass_k,sub_zero]
    exact ((Price.ofNat 2).mul (Price.real Real.pi)).mono (by norm_num)
  have m' : Price 0 (boxZ (-1 : K) 1).mass := by rw [boxZ_mass_k]; exact Price.one.sub Price.one.neg
  change Price (a+b) (∫ᶻ φ in 0..2*K.pi, ∫ᶻ z in -1..1, j (φ,z))
  rw [←zero_add (a+b), ←zero_add (0+(a+b))]
  exact price_integralZ_finite m (.integralZ_finite (lj.mono (subset_univ _))) fun φ _ =>
    price_integralZ_finite m' (((LiftsOn.const φ).pair LiftsOn.id).post lj)
      (fun z _ => pj (φ,z))

variable [KIPTheory]

private theorem card_sp : Nat.card (Cart.Index Sp) = 4 := by
  change Nat.card (Σ _ : Fin 4, Unit) = 4
  simp [Nat.card_eq_fintype_card]

theorem price_knorm (hx : RadBand p x) (px : Price a x) :
    Price (a-2*p) (knorm2 x) :=
  (hx.band.price_knorm2 px).mono (by rw [card_sp]; push_cast; linarith only)

theorem price_of_knorm (hx : RadBand p x) (px : Price a (knorm2 x)) :
    Price (a-2*p) x :=
  (hx.band.price_of_price_knorm2 px).mono (by rw [card_sp]; push_cast; linarith only)

theorem price_pair (hx : RadBand p x) (hy : RadBand p y) (px : Price a x) (py : Price b y) :
    Price (a+b-4*p) (kip2 x y) :=
  (hx.ess.1.integrableZ.price_kip2 hy.ess.1.integrableZ (price_knorm hx px)
    (price_knorm hy py)).mono (by linarith only)

theorem price_of_lead (rr : RowPair p s s') (hx : BlendTube p s s' x)
    (px : Price a (lead s.r x)) : Price (a-5*p) x := by
  have bx := (blend_load rr hx).rad rr
  have lx := blend_lead rr hx
  have h := price_filmIP rr lx lx px px
  rw [pair_lead rr hx hx] at h
  have pn : Price a (knorm2 (load x)) := by
    rw [kip2_self_pairZ] at h
    simpa only [KC.ofK_re,knorm2, add_self_div_two] using h.re.sqrt
  exact (price_of_load (hx.rad rr) (price_of_knorm bx pn)).mono (by linarith only)

theorem price_unlead (rr : RowPair p s s') (hf : Screen p s s' f) (pf : Price a f) :
    Price (a-5*p) (unlead s.r f) :=
  price_of_lead rr (blend_unlead rr hf) (by rw [lead_unlead rr hf]; exact pf)

/-- Self-test: L² pairing with x gains a certain price, hence x itself
has that price (up to a bandwidth loss). -/
theorem self_test (hx : RadBand p x)
    (h : ∀ b, Price b x → Price (b+a) (kip2 x x)) :
    Price (a-4*p) x := by
  by_cases hn : x = 0
  · rw [hn]; exact .zero
  obtain ⟨r,e⟩ := exists_exact (hx.ess.1.integrableZ.knorm2_pos.mpr hn).ne'
  have px := price_of_knorm hx e.price
  have c := h _ px
  rw [hx.ess.1.integrableZ.kip2_self] at c
  have t := c.le (e.pow 2).ofK.low
  push_cast at t
  exact px.mono (by linarith only [t])

/-- Decompose a blended tube with component prices, using orthogonality
between distinct rows. -/
theorem split_blend (rr : RowPair p s s') (hx : BlendTube p s s' x) (px : Price a x) :
    ∃ y z, Tube p s y ∧ Tube p s' z ∧ Price (a-8*p) y ∧ Price (a-8*p) z ∧ x = y+z := by
  have px' : Price (a-8*p) x := px.mono (by linarith only [rr.fst.width_pos])
  have bx := hx.rad rr
  obtain ⟨y,z,hy,hz,rfl⟩ := hx
  by_cases e : s = s'
  · subst s'
    exact ⟨_,_,hy.add hz,.zero,px',.zero,(add_zero _).symm⟩
  have by' := hy.rad rr.fst
  have py : Price (a-8*p) y := by
    rw [show a-8*p = a-4*p-4*p by ring]
    apply self_test by'
    intro b t
    have h := price_pair by' bx t px
    rw [kip2_add_right, kip2_zero_of_rowPair rr e hy hz,add_zero] at h
    exact h.mono (by linarith only)
  exact ⟨_,_,hy,hz,py,by simpa using px'.sub py,rfl⟩

theorem price_lead (rr : RowPair p s s') (hx : BlendTube p s s' x) (px : Price a x) :
    Price (a-21*p) (lead s.r x) := by
  obtain ⟨y,z,hy,hz,py,pz,rfl⟩ := split_blend rr hx px
  rw [map_add, show a-21*p = a-8*p-13*p by ring]
  apply (price_lead_single rr.fst hy py).add
  rw [rr.frame]
  exact price_lead_single rr.snd hz pz

/-! ## The leading kernel -/

def beamFactor : KC := KC.I * (32*K.pi^2/3 : K)

def readout (x : Rad) (v : Sp) : Hel :=
  ∫ᶻ E : K, beamFactor • max E 0 ^ 2 • x ((2*K.sqrt E) • v)

private theorem normalize :
    (K.sqrt (2*K.pi))⁻¹ * K.sqrt (4*K.pi) * loadSize = 32*K.pi^2/3 := by
  have np : K.sqrt (2*K.pi) ≠ 0 :=
    (K.sqrt_pos.mpr (mul_pos zero_lt_two K.pi_pos)).ne'
  rw [show (4:K) * K.pi = (2*K.pi)*2 by ring, K.sqrt_mul (mul_nonneg zero_le_two K.pi_pos.le),
    inv_mul_cancel_left₀ np,
    show loadSize = 16*K.sqrt 2*K.pi^2/3 by simp only [loadSize,map_div₀,map_mul,map_pow,
      ← K.sqrt_real,map_ofNat,K.pi]]
  linear_combination (16*K.pi^2/3) * K.sq_sqrt (zero_le_two (α := K))

private theorem factors {E : K} (e : 0 ≤ E) :
    ((K.sqrt (2*K.pi))⁻¹ * K.sqrt (4*K.pi*E)) * (loadSize * K.sqrt E^3) =
      (32*K.pi^2/3) * E^2 := by
  rw [K.sqrt_mul (mul_nonneg (by norm_num) K.pi_pos.le) E, ←normalize]
  linear_combination
    ((K.sqrt (2*K.pi))⁻¹ * K.sqrt (4*K.pi)*loadSize*(K.sqrt E^2+E)) * K.sq_sqrt e

theorem lead_kernel (r : KS3) (x : Rad) (σ φ z : K) :
    lead r x (σ,φ,z) = readout (rshift (-σ) x) (polarUnit r φ z) := by
  change radiation r (load x) _ = _
  rw [radiation,←integralZ_smul]
  apply integralZ_congr
  intro E _
  change (K.sqrt (2*K.pi))⁻¹ • KC.phase (-(σ*E)) • K.sqrt (4*K.pi*E) •
    load x (polarPt r (E,φ,z)) =
    beamFactor • max E 0 ^2 • rshift (-σ) x (polarPt r (E,φ,z))
  rw [load_apply,rshift,erg_polarPt]
  by_cases e : 0 ≤ E
  · rw [max_eq_left e, neg_mul, smul_comm (KC.phase _), smul_comm (KC.phase _) loadAmp,
      smul_comm (KC.phase _), loadAmp,mul_smul,beamFactor,mul_smul]
    have m (k : K) (v : Hel) : (k:KC) • v = k • v :=
      IsScalarTower.algebraMap_smul KC k v
    rw [m,m, ←mul_smul, smul_comm _ KC.I, ←mul_smul loadSize, ←mul_smul, factors e,mul_smul]
  · rw [max_eq_right (not_le.mp e).le]; simp

end

/-!
# Horizon exchange

On spinor amplitudes the second, smaller helicity contribution at the
horizon is again exact: a fourth order differential operator. Here we set
up this operator and show it preserves tubes, using Expanded (differential
word closure). `turn` raises the phase winding by two, so `crossOver`
takes the plus winding (-4) to the minus winding (+4).
-/

section

open Matrix Set Filter KSpin ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

def turn (f : WallOsc) : WallOsc :=
  fun z => difZ f z (antip z) + KC.I * difZ f z (spC KC.I (antip z))

def over (f : WallOsc) : WallOsc :=
  fun z => ((4*erg z)^4)⁻¹ • (turn^[4] f) z

def crossOver (x : Rad) : Rad := fun z => arr2 0 (over (plus x) z)

def exchange (x : Rad) := crossOver x + rflip (crossOver (rflip x))

def winds (k : K) (f : WallOsc) : Prop :=
  ∀ θ z, f (phase θ z) = KC.phase (k * θ) * f z

variable {p a : ℝ} {s : RayRow} {f : WallOsc} {x : Rad} {k : K}
variable [ArcTheory] [ExpandedTheory] [TubeTheory] [ElemTheory]

/-! ## Closure under turn -/

private theorem expand_d (hs : RowGood p s) (hf : Expanded p s f)
    {v : Sp → Sp} (hv : FreeLin v) :
    Expanded p s (fun z => difZ f z (v z)) := by
  let e (i : Fin 4) : Sp := Pi.single i 1
  let d (i : Fin 4) (z : Sp) := z i • difZ f z (v (e i))
  have h : Expanded p s (∑ i, d i) :=
    Expanded.sum (fun i _ => (hf.difZ hs (v (e i))).smul_coord i)
  convert h using 1
  funext z
  rw [Finset.sum_apply]
  let L := ((hf.band hs).holAt z).difZLinear.comp hv.toLinearMap
  change L z = ∑ i, z i • L (e i)
  simp only [← map_smul, ←map_sum]
  congr 1
  funext i
  simp [Finset.sum_apply,e,Pi.single_apply]

private theorem expand_turn (hs : RowGood p s) (hf : Expanded p s f) :
    Expanded p s (turn f) :=
  (expand_d hs hf kOrth_antip.free).add
    ((expand_d hs hf ((kOrth_spC KC.abs_I).free.comp kOrth_antip.free)).smul KC.I)

private theorem expand_turns (hs : RowGood p s) (hf : Expanded p s f) (n : ℕ) :
    Expanded p s (turn^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact expand_turn hs ih

private theorem expand_over (hs : RowGood p s) (hf : Expanded p s f) :
    Expanded p s (over f) := by
  have h := ((expand_turns hs hf 4).smul_sqrt_erg hs (-8)).smulK ((4^4 : K)⁻¹)
  convert h using 1
  funext z
  have e : K.sqrt (erg z)^8 = erg z ^ 4 := by
    rw [show (8 : ℕ) = 2*4 from rfl, pow_mul, K.sq_sqrt (erg_nonneg z)]
  rw [over,Pi.smul_apply,_root_.zpow_neg,zpow_ofNat,e,mul_pow,mul_inv,mul_smul]

private theorem price_turn (hs : RowGood p s) (hf : Expanded p s f) (pf : Price a f) :
    Price (a-2*p) (turn f) := by
  intro z
  by_cases h : turn f z = 0
  · rw [h]; exact .zero
  have pz := kOrth_antip.free.price (((expand_turn hs hf).band hs).support z h)
  have d {v : Sp} (pv : Price (-p) v) : Price (a-2*p) (difZ f z v) :=
    ((hf.band hs).price_difZ pf pv z).mono (by linarith only)
  exact (d pz).add ((ExactPrice.I.price.mul (d ((kOrth_spC KC.abs_I).free.price pz))).mono
    (by simp))

private theorem price_over (hs : RowGood p s) (hf : Expanded p s f) (pf : Price a f) :
    Price (a-16*p) (over f) := by
  have t (n : ℕ) : Price (a-2*p*n) (turn^[n] f) := by
    induction n with
    | zero => simpa using pf
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (price_turn hs (expand_turns hs hf n) ih).mono (by push_cast; linarith only)
  intro z
  by_cases h : over f z = 0
  · rw [h]; exact .zero
  have l := low_erg.mpr ((expand_over hs hf).annular hs z h)
  exact (((four_cost.low.mul l).pow 4).inv.smul ((t 4).apply z)).mono (by push_cast; linarith only)

/-! ## Winding -/

private theorem anti_linear (L : Sp →ₗ[K] KC) (a : KC) (v : Sp) :
    L (spC a v) + KC.I * L (spC KC.I (spC a v)) =
      conj a * (L v + KC.I * L (spC KC.I v)) := by
  rw [←KC.re_add_im a]
  rw [map_add,map_mul,KC.conj_ofK,KC.conj_ofK,KC.conj_I,add_spC,mul_spC, ofK_spC, ofK_spC,
    spC_add,spC_smul,spC_smul, ←mul_spC,KC.I_mul_I,neg_spC,one_spC]
  simp only [map_add,map_smul,map_neg,KC.smul_def]
  linear_combination (a.im : KC)* L (spC KC.I v)*KC.I_mul_I

private theorem winds_turn (hs : RowGood p s) (hf : Expanded p s f) (hw : winds k f) :
    winds (k+2) (turn f) := by
  intro θ z
  have b := hf.band hs
  have d (v : Sp) :
      difZ f (phase θ z) (phase θ v) = KC.phase (k*θ) * difZ f z v := by
    have e : HasDifZ (phase θ) z v (phase θ v) :=
      HasDifZ.id.linear (kOrth_phase θ).free.toLinearMap
    rw [←(e.comp (b.holAt _)).difZ, funext (hw θ),
      ((HasDifZ.const _).mul (b.hasDifZ z v)).difZ,zero_mul,zero_add]
  let v := antip z
  let w := phase (-(2*θ)) v
  have e : antip (phase θ z) = phase θ w := by
    rw [antip_phase,show -θ = θ+ -(2*θ) by ring, phase_add]
  have rot : spC KC.I (phase θ w) = phase θ (spC KC.I w) := by
    rw [phase_eq_spC,phase_eq_spC,←mul_spC,mul_comm,mul_spC]
  have aw : difZ f z w + KC.I * difZ f z (spC KC.I w) =
      KC.phase (2*θ) * turn f z := by
    have h := anti_linear (b.holAt z).difZLinear (KC.phase (-(2*θ))) v
    rw [KC.conj_phase,neg_neg] at h
    exact h
  rw [turn,e,rot,d,d, mul_left_comm KC.I,←mul_add,aw,add_mul,KC.phase_add,mul_assoc]

private theorem winds_over (hs : RowGood p s) (hf : Expanded p s f) (hw : winds (-4) f) :
    winds 4 (over f) := by
  have h (n : ℕ) : winds (-4+2*n) (turn^[n] f) := by
    induction n with
    | zero => simpa using hw
    | succ n ih =>
      rw [Function.iterate_succ_apply',Nat.cast_succ,mul_add,mul_one,←add_assoc]
      exact winds_turn hs (expand_turns hs hf n) ih
  have v : winds 4 (turn^[4] f) := by convert h 4 using 1; norm_num
  intro θ z
  rw [over,over,erg_phase,v,mul_smul_comm]

theorem plus_expand (hs : RowGood p s) (hx : Tube p s x) : Expanded p s (plus x) :=
  hx.expanded hs 0

theorem plus_winds (hx : Tube p s x) : winds (-4) (plus x) :=
  fun θ z => hx.ess.helic θ z 0

theorem cross_tube (hs : RowGood p s) (hx : Tube p s x) : Tube p s (crossOver x) := by
  have e := plus_expand hs hx
  apply Tube.of_expanded hs
  · intro θ z i
    fin_cases i
    · simp [crossOver]
    · exact winds_over hs e (plus_winds hx) θ z
  intro i
  fin_cases i
  · exact Expanded.zero
  · exact expand_over hs e

theorem exchange_tube (hs : RowGood p s) (hx : Tube p s x) : Tube p s (exchange x) :=
  (cross_tube hs hx).add ((cross_tube hs (hx.rflip hs)).rflip hs)

private theorem price_cross (hs : RowGood p s) (hx : Tube p s x) (px : Price a x) :
    Price (a-16*p) (crossOver x) := by
  intro z i
  fin_cases i
  · exact Price.zero
  · exact price_over hs (plus_expand hs hx) (fun v => (px.apply v).apply 0) z

theorem price_exchange (hs : RowGood p s) (hx : Tube p s x) (px : Price a x) :
    Price (a-16*p) (exchange x) :=
  (price_cross hs hx px).add
    (rflip_laws.price (price_cross hs (hx.rflip hs) (rflip_laws.price px)))

/-! ## Covariance for rotations and retardation -/

def twist (t : K) (r : KS3) (f : WallOsc) : WallOsc :=
  fun z => KC.phase (t * erg z) * f (spin r z)

private theorem turn_twist (hs : RowGood p s) (hf : Expanded p s f) (t : K) (r : KS3) :
    turn (twist t r f) = twist t r (turn f) := by
  funext z
  have d (v) (hv : spIP v z = 0) :
      difZ (twist t r f) z v = KC.phase (t * erg z) * difZ f (spin r z) (spin r v) := by
    have e : HasDifZ (spin r) z v (spin r v) :=
      HasDifZ.id.linear (kOrth_spin r).free.toLinearMap
    unfold twist
    rw [(((HasDifZ.const t).mul (hasDifZ_erg z v)).phase.mul
      (e.comp ((hf.band hs).holAt _))).difZ]
    rw [spDot,dotProduct_comm,←spIP_re,hv]
    simp
  rw [turn, d _ (spIP_antip_self z),
    d _ (by rw [spIP_spC_left,spIP_antip_self,mul_zero]),
    mul_left_comm KC.I, ←mul_add, spin_spC,spin_antip]
  rfl

private theorem over_twist (hs : RowGood p s) (hf : Expanded p s f) (t : K) (r : KS3) :
    over (twist t r f) = twist t r (over f) := by
  have h (n : ℕ) : turn^[n] (twist t r f) = twist t r (turn^[n] f) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        turn_twist hs (expand_turns hs hf n)]
  funext z
  rw [over,h,twist,twist,over,erg_spin,mul_smul_comm]

/-- The data needed on the first oscillator component for the horizon
evaluation. -/
structure Ready (f : WallOsc) : Prop where
  soft : SoftZ f
  soft_over : SoftZ (over f)
  winding : winds (-4) f
  winding_over : winds 4 (over f)

theorem twist_over_plus (hs : RowGood p s) (hx : Tube p s x) (t : K) (r : KS3) :
    over (twist t r (plus x)) = twist t r (over (plus x)) :=
  over_twist hs (plus_expand hs hx) t r

theorem ready (hs : RowGood p s) (hx : Tube p s x) (t : K) (r : KS3) :
    Ready (twist t r (plus x)) := by
  let y (w : Rad) := rshift t (rspin r⁻¹ w)
  have e (w i) : twist t r (fun z => w z i) = (fun z => y w z i) := by
    funext z
    simp [y,rshift,rspin,twist]
  have h {w} (hw : Tube p s w) : ess (y w) :=
    (rshift_laws t).ess ((rspin_laws _).toMotionLaws.ess hw.ess)
  have e₀ : twist t r (plus x) = (fun z => y x z 0) := e x 0
  have e₁ : over (twist t r (plus x)) = (fun z => y (crossOver x) z 1) :=
    (twist_over_plus hs hx t r).trans (e (crossOver x) 1)
  have k := h (cross_tube hs hx)
  exact {
    soft := e₀.symm ▸ (h hx).1.apply 0
    soft_over := e₁.symm ▸ k.1.apply 1
    winding := by rw [e₀]; exact fun θ z => (h hx).2 θ z 0
    winding_over := by rw [e₁]; exact fun θ z => k.2 θ z 1
  }

end

/-!
# The horizon, reduction to an axial integral

At central retarded time a marking is exactly its leading value **plus**
the leading value of a small exchanged packet. Thus also after translating
the packet, which sets up the forward transport calculation.

Here we reduce to `Axis`, a two-dimensional moment formula on a single
direction; that formula is where one needs the Gaussian squeeze kernel.
-/

section

open Matrix Set Filter KSpin ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

abbrev DiscPt := Fin 2 → K

def cyl (v : DiscPt) : Sp := arr4 (v 0) 0 (v 1) 0
def aff (v : DiscPt) := KC.mk (v 0) (v 1)
def probe (v : DiscPt) : Hel := arr2 (aff v) (conj (aff v))

def moment (f : WallOsc) (i : Fin 2) : KC :=
  ∫ᶻ a, probe a i ^ 4 * f (cyl a)

def axisFactor : KC := KC.I * (K.pi/6 : K)

/-- Unreflected contribution at normal `dir v`. -/
def head (u : K) (f : WallOsc) (v : Sp) : Hel :=
  u^2 • (2/3 : KC) • P v (Diamond.ray u f (K.pi/2) (KS3.equator (dir v)))

/-- Exact formula at the north pole. Proved separately. -/
def Axis : Prop :=
  ∀ {u : K}, 0 < u → ∀ {f : WallOsc}, Ready f →
  head u f spNorth 0 = axisFactor * moment f 0 ∧
  head u f spNorth 1 = u^4 • (axisFactor * moment (over f) 1)

/-- Formula desired. Here t is retarded time; the observation is at the
base of the front, with t accounted for by shifting the packet. -/
def Horizon : Prop :=
  ∀ {p : ℝ} {s : RayRow}, RowGood p s → ∀ {x : Rad}, Tube p s x →
    ∀ {u : K}, 0 < u → ∀ q t φ z,
      u^2 • P (polarUnit s.r φ z)
        (mark q u (rshift (-t) x) (base q,lon s.r φ z))
      = lead s.r (x + u^4 • exchange x) (t,φ,z)

/-! ## The axial integral, in polar coordinates -/

def observe (f : WallOsc) (v : Sp) : KC :=
  ∫ᶻ E : K, beamFactor * (max E 0 ^2 • f ((2*K.sqrt E) • v))

variable {p : ℝ} {s : RayRow} {x : Rad} {v : Sp} {u : K} {f : WallOsc}

theorem readout_apply (x : Rad) (v : Sp) (i : Fin 2) :
    readout x v i = observe (fun z => x z i) v := by rw [readout,integralZ_apply]; rfl

theorem free_cyl : FreeLin cyl where
  add a b := by funext i; fin_cases i <;> simp [cyl]
  smul a b := by funext i; fin_cases i <;> simp [cyl]
  price h i := by
    fin_cases i
    · exact h.apply 0
    · exact Price.zero
    · exact h.apply 1
    · exact Price.zero

theorem price_of_cyl {a} (h : Price p (cyl a)) : Price p a := by
  intro i; fin_cases i
  · exact h.apply 0
  · exact h.apply 2

theorem cyl_spin (a : DiscPt) : asSpin (cyl a) = arr2 (aff a) 0 := by
  funext i
  fin_cases i
  · rfl
  ext <;> simp [cyl,asSpin]

theorem lifts_aff : Lifts aff := (LiftsOn.id.apply 0).mk (LiftsOn.id.apply 1)

theorem lifts_probe (i : Fin 2) : Lifts (fun a => probe a i) := by
  fin_cases i
  · exact lifts_aff
  · exact lifts_aff.conj

private theorem four (θ : K) : KC.phase θ^4 = KC.phase (4*θ) := by
  rw [show 4*θ = θ+θ+θ+θ by ring, KC.phase_add,KC.phase_add,KC.phase_add]
  ring

private theorem swept {i : Fin 2} (hw : winds (winding i) f) (r θ : K) :
    probe (r • (kCircle θ).1) i ^ 4 * f (cyl (r • (kCircle θ).1)) =
      r^4 • f (r • spNorth) := by
  have a : aff (r • (kCircle θ).1) = r * KC.phase θ := by
    ext <;> simp [aff,kCircle]
  have c : cyl (r • (kCircle θ).1) = phase θ (r • spNorth) := by
    apply asSpin_injective
    rw [cyl_spin,a,phase_eq_spC,asSpin_spC,asSpin_smul,north_spinor]
    funext j; fin_cases j <;> simp [KC.smul_def,mul_comm]
  have k : probe (r • (kCircle θ).1) i ^ 4 =
      (r:KC)^4 * KC.phase (-(winding i * θ)) := by
    fin_cases i
    · change aff _ ^ 4 = _ * KC.phase (-(-4*θ))
      rw [a,mul_pow, four, neg_mul,neg_neg]
    · change conj (aff _) ^ 4 = _ * KC.phase (-(4*θ))
      rw [a,map_mul, KC.conj_ofK, KC.conj_phase, mul_pow, four, mul_neg]
  rw [k,c,hw,←mul_assoc,mul_assoc _ (KC.phase _) (KC.phase _),←KC.phase_add,
    neg_add_cancel,KC.phase_zero,mul_one,KC.smul_def,KC.ofK_pow]

variable [SpinTheory] [KAnnulus] [KAreaPolar] [IntegrationTheory]

private theorem radial (hf : Band p f) {i} (hw : winds (winding i) f) {b : K} (hb : 0 < b)
    (big : ∀ x : K, Price (-p) x → x < b) :
    moment f i =
      ∫ᶻ r in 0..b, r • (2*K.pi) • r^4 • f (r • spNorth) := by
  let g (a : DiscPt) := probe a i ^ 4 * f (cyl a)
  have l : Lifts g :=
    ((lifts_probe i).pow 4).mul ((free_cyl.lifts LiftsOn.id).post hf.lifts)
  have sup (a : DiscPt) (d : b ≤ krad a) : g a = 0 := by
    by_cases h : f (cyl a) = 0
    · simp [g,h]
    exact (not_lt_of_ge d (big _ (price_of_cyl (hf.support _ h)).krad)).elim
  rw [moment,volumeZ_polar (n := 1) l hb.le sup]
  apply integralZ_congr
  intro r _
  dsimp only
  have li : Lifts (fun q : KSph 1 => g (r • q.1)) :=
    ((LiftsOn.const r).smul LiftsOn.id.ksph_val).post l
  rw [pow_one,kArea1_circle li]
  simp only [g,swept hw,integralZ_const,boxZ_mass_k,sub_zero]

private theorem axial_bound {b E : K} (big : ∀ x : K, Price (-p) x → x < b)
    (hf : Band p f) (hn : beamFactor * (max E 0 ^ 2 • f ((2*K.sqrt E) • spNorth)) ≠ 0) :
    E ∈ Icc 0 (b^2/4) := by
  have e : 0 ≤ E := by
    by_contra w
    exact hn (by simp [max_eq_right (not_le.mp w).le])
  have h : f ((2*K.sqrt E) • spNorth) ≠ 0 := fun w => hn (by simp [w])
  have r : 2*K.sqrt E < b := by
    apply big
    simpa [spNorth] using (hf.support _ h).apply 0
  refine ⟨e,?_⟩
  have t := pow_le_pow_left₀ (mul_nonneg zero_le_two (K.sqrt_nonneg E)) r.le 2
  rw [mul_pow,K.sq_sqrt e] at t
  linarith only [t]

private theorem at_north (hf : SoftZ f) {i} (hw : winds (winding i) f) :
    axisFactor * moment f i = observe f spNorth := by
  obtain ⟨p,hf⟩ := hf
  let b : K := mon (-p-1)
  have hb : 0 < b := mon_pos _
  have big (x : K) (h : Price (-p) x) : x < b :=
    (le_abs_self x).trans_lt (((h.high (by linarith only)).abs_lt
      (ExactPrice.mon _).low).trans_le (abs_of_pos hb).le)
  have l : Lifts (fun r : K => (2*K.pi) • r^4 • f (r • spNorth)) :=
    (LiftsOn.const _).smul ((LiftsOn.id.pow _).smul
      ((LiftsOn.id.smul (.const _)).post hf.lifts))
  have d : 0 ≤ b^2/4 := div_nonneg (sq_nonneg _) (by norm_num)
  have ll : Lifts (fun E : K => beamFactor * (max E 0 ^2 • f ((2*K.sqrt E) • spNorth))) :=
    (LiftsOn.const _).mul (((LiftsOn.id.max (.const 0)).pow _).smul
      ((((LiftsOn.const _).mul LiftsOn.id.sqrt).smul (.const _)).post hf.lifts))
  rw [radial hf hw hb big,interval_rad_energy hb.le (l.mono (subset_univ _)),
    ←integralZ_const_mul_c,observe, volumeZ_eq_boxZ (a := 0) (b := b^2/4) ll (fun _ => d) (fun E h => by
      rw [boxZ_set_k,uIcc_of_le d]; exact axial_bound big hf h)]
  apply integralZ_congr
  intro E e
  rw [boxZ_set_k,uIcc_of_le d] at e
  have p4 : (2*K.sqrt E)^4 = 2^4 * E^2 := by
    rw [mul_pow,show (4:ℕ) = 2*2 from rfl, pow_mul (K.sqrt E), K.sq_sqrt e.1]
  simp only [max_eq_left e.1,p4,KC.smul_def,axisFactor,beamFactor]
  push_cast
  ring

/-! ## Rotations -/

theorem head_wall (u : K) (f : WallOsc) (hv : unitSpin v) :
    head u f v = u^2 • P v (Grav.kWall (winst 0 u f) (K.pi/2,dir v)) := by
  rw [head, ←P_trace (unit_ne hv)]
  rfl

variable [InstallTheory] [WallMotionTheory]

private theorem to_north (hu : 0 < u) (hf : SoftZ f) (hv : unitSpin v)
    {r : KS3} (e : spin r spNorth = v) :
    head u f v = head u (f ∘ spin r) spNorth := by
  have k := (install 0 hu).wspin_winst hf r⁻¹
  rw [inv_inv] at k
  rw [head_wall _ _ hv,head_wall _ _ dot_spNorth, ←k,
    kWall_wspin ((install 0 hu).pre.soft hf)]
  simp only [inv_inv,← dir_spin r north_ne,e]
  have e' : spNorth = spin r⁻¹ v := by rw [←e,spin_inv_spin]
  rw [e']
  change _ = u^2 • P _ (rot _ * _ * (rot _)ᵀ)
  rw [P_spin]

private theorem observe_spin {r : KS3} (e : spin r spNorth = v) (f : WallOsc) :
    observe (f ∘ spin r) spNorth = observe f v := by
  simp only [observe, Function.comp_apply, (kOrth_spin r).free.smul, e]

variable [TubeTheory] [ExpandedTheory] [ArcTheory] [ElemTheory]

private theorem direct (ax : Axis) (hu : 0 < u) (hv : unitSpin v)
    (hs : RowGood p s) (hx : Tube p s x) (t : K) :
    head u (plus (rshift t x)) v 0 = readout (rshift t x) v 0 ∧
      head u (plus (rshift t x)) v 1 =
        u^4 • readout (rshift t (crossOver x)) v 1 := by
  obtain ⟨r,e⟩ : ∃ r, spin r spNorth = v := ⟨_,spin_spFrame ⟨v,hv⟩⟩
  have hf : SoftZ (plus (rshift t x)) := ((rshift_laws t).soft hx.ess.1).apply 0
  have eq (w : Rad) (i : Fin 2) :
      (fun z => rshift t w z i) ∘ spin r = twist t r (fun z => w z i) := by
    funext z
    simp [rshift,erg_spin,twist]
  have e₀ : plus (rshift t x) ∘ spin r = twist t r (plus x) := eq x 0
  have e₁ : over (twist t r (plus x)) = (fun z => rshift t (crossOver x) z 1) ∘ spin r :=
    (twist_over_plus hs hx t r).trans (eq (crossOver x) 1).symm
  have h := ready hs hx t r
  obtain ⟨h₀,h₁⟩ := ax hu h
  rw [to_north hu hf hv e,e₀,h₀,h₁]
  constructor
  · rw [at_north (i := 0) h.soft h.winding, ←e₀,observe_spin e,readout_apply]
    rfl
  · rw [at_north (i := 1) h.soft_over h.winding_over,e₁,observe_spin e,readout_apply]

/-! ## Include reflection -/

private theorem antip_read (y : Rad) (v : Sp) (i : Fin 2) :
    readout y (antip v) i = readout (rflip y) v i.rev := by
  rw [readout_apply, readout_apply]
  simp only [observe,rflip,kOrth_antip.free.smul,Fin.rev_rev]

private theorem exchange₀ (x : Rad) (v : Sp) (t : K) :
    readout (rshift t (exchange x)) v 0 =
      readout (rshift t (rflip (crossOver (rflip x)))) v 0 := by
  rw [readout_apply, readout_apply]
  simp [exchange,rshift,crossOver]

private theorem exchange₁ (x : Rad) (v : Sp) (t : K) :
    readout (rshift t (exchange x)) v 1 =
      readout (rshift t (crossOver x)) v 1 := by
  rw [readout_apply, readout_apply]
  have rv : (1:Fin 2).rev = 0 := rfl
  simp [exchange,rshift,crossOver,rflip,rv]

variable [Diamond.ZoomAPI]

private theorem add_head (hu : 0 < u) (hv : unitSpin v)
    (q : K) (hx : ess x) (i : Fin 2) :
    (u^2 • P v (mark q u x (base q,dir v))) i =
      head u (plus x) v i + head u (plus (rflip x)) (antip v) i.rev := by
  rw [mark_two hu hx,P_trace (unit_ne hv),base,add_sub_cancel_left,
    map_add,smul_add,smul_add,Pi.add_apply,head,head,dir_antip (unit_ne hv)]
  simp only [Pi.smul_apply,P_antip,Fin.rev_rev]

private theorem assembly (ax : Axis) (hu : 0 < u) (hv : unitSpin v)
    (hs : RowGood p s) (hx : Tube p s x) (q t : K) :
    u^2 • P v (mark q u (rshift t x) (base q,dir v)) =
      readout (rshift t x) v + u^4 • readout (rshift t (exchange x)) v := by
  have d := direct ax hu hv hs hx t
  have e := direct ax hu (unit_antip hv) hs (hx.rflip hs) t
  rw [antip_read, rflip_rshift, hx.ess.helic.rflip_rflip, antip_read,rflip_rshift,
    show (0:Fin 2).rev = 1 from rfl, show (1:Fin 2).rev = 0 from rfl] at e
  funext i
  rw [add_head hu hv _ ((rshift_laws t).ess hx.ess),rflip_rshift,Pi.add_apply,Pi.smul_apply]
  obtain rfl|rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rw [d.1,exchange₀, ←e.2]
    rfl
  · rw [d.2,exchange₁,←e.1,add_comm]
    rfl

theorem horizon_of_axis [PolarTheory] [TT.KTheory] [GenericTheory] [KIPTheory]
    (ax : Axis) : Horizon := by
  intro p s hs x hx u hu q t φ z
  rw [← dir_polarUnit,assembly ax hu (dot_polarUnit ..) hs hx,
    map_add,LinearMap.map_smul_of_tower,Pi.add_apply,Pi.smul_apply,lead_kernel,lead_kernel]

end

/-!
# Moment formula at the axis

Exact squeezed kernel on coherent packets. Resolve a general packet
into coherents; relate label moments to axial physical integrals via the
coherent marginal. For the opposite helicity this needs four turns of
the packet; differentiate synthesis to produce the appropriate moment.
-/

open Matrix Set Filter KSpin ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

namespace Pole
open Diamond

def point := KS3.equator (dir spNorth)

def sky := Matrix.diagonal (arr2 1 (-1:KC))

def label (Z : Zond) (i : Fin 2) := 2 * Grav.kLabelV Z i

def amp (Z : Zond) := 2 * KC.exp (exponent Z sky)

def scale (u : K) (i : Fin 2) := arr2 1 (u:KC) i

theorem spec_dir (a b : KC) :
    spec (dir spNorth) a b = Matrix.diagonal (arr2 a b) := by
  have ps : psigma (dir spNorth).1 = pauli 0 := by
    simp [north_dir,psigma,Fin.sum_univ_succ]
  rw [spec,ps]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [pauli,mat2] <;> ring

variable {u : K}

theorem sky_eq (hu : u ≠ 0) :
    (skyR u (K.pi/2) point).det = u ∧
    skyV u (K.pi/2) point = sky ∧
    skyT u (K.pi/2) point = Matrix.diagonal (scale u) := by
  have un : (u:KC) ≠ 0 := (KC.ofK_eq_zero _).not.mpr hu
  rw [point, ← KS3.polar_pi_div_two, det_skyR, skyV_spec hu,skyT_spec hu,spec_dir,spec_dir]
  simp [charV,Diamond.denom,oblique,sky,KC.phase_neg,un]
  exact ⟨rfl,rfl⟩

theorem polarize (w : CVec 2) (i : Fin 2) :
    P spNorth (pol w) i = w i ^ 4 := by
  rw [P_pol]
  fin_cases i <;> simp [arms,asSpin_antip,north_spinor,dotProduct,Fin.sum_univ_two]
  ring

theorem kernel (hu : u ≠ 0) (Z : Zond) (i : Fin 2) :
    u^2 • ((2/3 : KC) * P spNorth (response u Z (K.pi/2) point) i) =
      scale u i ^ 4 * axisFactor * (label Z i ^ 4 * amp Z) := by
  have un : (u:KC) ≠ 0 := (KC.ofK_eq_zero _).not.mpr hu
  obtain ⟨d,v,t⟩ := sky_eq hu
  rw [response,d,v,t,map_smul,Pi.smul_apply,smul_eq_mul,polarize,mulVec_diagonal,
    show -3 * (K.pi/2) = -K.pi + -(K.pi/2) by ring]
  rw [KC.phase_add, ←KC.conj_phase, ←KC.conj_phase]
  simp [axisFactor,label,amp,KC.smul_def]
  field_simp
  ring

/-! ## The axial marginal -/

def axl (z : Sp) : DiscPt := arr2 (z 0) (z 2)
def ort (z : Sp) : DiscPt := arr2 (z 1) (z 3)

def m (x : DiscPt) := -(x ⬝ᵥ x)/2

def coh (x y a : DiscPt) := weylShift (x,y) kVac a

def arg2 (x y a : DiscPt) := y ⬝ᵥ (a - (1/2:K) • x)

theorem product (x y a X Y b : DiscPt) :
    coh x y a * coh X Y b =
    KC.phase (arg2 x y a + arg2 X Y b) *
      ((K.pi⁻¹ * K.exp (m (a-x) + m (b-X)) : K) : KC) := by
  have ok (z) : ExpOK (m z) := .of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr <| Finset.sum_nonneg fun _ _ => mul_self_nonneg _) zero_le_two)
  have vac (x y a) : coh x y a =
      KC.phase (arg2 x y a) * (((K.sqrt K.pi)⁻¹ * K.exp (m (a-x)) : K) : KC) := by
    simp only [coh,weylShift,kVac,pairZ_eq_dot,card_index_pi_k,Nat.card_fin,
      inv_pow,K.sq_sqrt (K.sqrt_nonneg _)]
    rfl
  rw [K.exp_add (ok _) (ok _),KC.phase_add,vac,vac,mul_mul_mul_comm,←KC.ofK_mul,
    mul_mul_mul_comm (K.sqrt K.pi)⁻¹, ←pow_two, inv_pow,K.sq_sqrt K.pi_pos.le]

theorem split (Z : Zond) (a : DiscPt) :
    coherent Z (cyl a) = coh (axl Z.1) (axl Z.2) a * coh (ort Z.1) (ort Z.2) 0 := by
  rw [coherent,product,ground]
  have r : m (a-axl Z.1) + m (0-ort Z.1) =
      -((cyl a - Z.1) ⬝ᵥ (cyl a - Z.1))/2 := by
    simp [m,dotProduct,cyl,axl,ort,Fin.sum_univ_two,Fin.sum_univ_four]
    ring
  rw [r]
  congr 2
  simp [arg2,dotProduct,cyl,axl,ort,Fin.sum_univ_two,Fin.sum_univ_four]
  ring

theorem exponent_amp (Z : Zond) :
    exponent Z sky = KC.mk
      (m (0-axl Z.2) + m (0-ort Z.1))
      (arg2 (axl Z.2) (-axl Z.1) 0 + arg2 (ort Z.1) (ort Z.2) 0) := by
  have hr : ((2:KC)⁻¹).re = 2⁻¹ := by
    rw [← KC.ofK_ofNat,← KC.ofK_inv, KC.ofK_re]
  have hi : ((2:KC)⁻¹).im = 0 := by
    rw [← KC.ofK_ofNat,← KC.ofK_inv, KC.ofK_im]
  -- keep coercion of twEnergy intact
  apply KC.ext <;> simp [exponent,Grav.kLabelW,Grav.kLabelV,sky,m,axl,ort,dotProduct,
    mulVec_diagonal,asSpin,arg2,Fin.sum_univ_two,KC.star_def,hr,hi]
  · simp [twEnergy,erg,dotProduct,Fin.sum_univ_four]
    ring
  · ring

variable [PhaseTheory] [RotateTheory]

theorem coh_integral (x y : DiscPt) :
    (∫ᶻ a, coh x y a) = (2*K.pi) • coh y (-x) 0 := by
  have pos := mul_pos zero_lt_two K.pi_pos
  have d : fourierScale DiscPt = (2*K.pi)⁻¹ := by
    rw [fourierScale, card_index_pi_k, Nat.card_fin, inv_pow, K.sq_sqrt pos.le]
  have h : fourierZ (coh x y) 0 = coh y (-x) 0 := by
    unfold coh
    rw [softZ_kVac.fourierZ_weylShift,fourierZ_kVac,
      show -psJ (x,y) = (y,-x) from Prod.ext (neg_neg y) rfl]
  rw [←h,fourierZ_zero_index,d,smul_inv_smul₀ pos.ne']

theorem marginal (Z : Zond) :
    (∫ᶻ a, coherent Z (cyl a)) = amp Z := by
  simp only [split,integralZ_mul_const_c,coh_integral]
  rw [KC.smul_def,mul_assoc,product,amp,exponent_amp, KC.exp, KC.mk_re, KC.mk_im]
  push_cast
  have n : (K.pi : KC) ≠ 0 := (KC.ofK_eq_zero _).not.mpr K.pi_pos.ne'
  field_simp

/-! ## Spin derivatives of coherent packets -/

def pairLabel (Z : Zond) (v : Sp) := star (asSpin v) ⬝ᵥ label Z

variable [ArcTheory] [ElemTheory]

theorem dif_coherent (Z : Zond) (z v : Sp) :
    difZ (coherent Z) z v =
      ((pairZ Z.1 v : KC) - pairZ z v + KC.I * pairZ Z.2 v) * coherent Z z := by
  have a : HasDifZ (fun w => pairZ Z.2 (w - (1/2:K) • Z.1)) z v (pairZ Z.2 v) := by
    have h : HasDifZ (fun w => w - (1/2:K) • Z.1) z v (v-0) :=
      HasDifZ.id.sub (.const _)
    rw [sub_zero] at h
    exact h.linear (pairZLinear Z.2)
  have b : HasDifZ (fun w => w - Z.1) z v (v-0) := HasDifZ.id.sub (.const _)
  rw [sub_zero] at b
  rw [coherent_eq]
  unfold weylShift
  simp only [smul_eq_mul]
  rw [(a.phase.mul (b.comp (softZ_kVac.holAt _))).difZ,
    difZ_kVac, KC.smul_def, pairZ_sub_left]
  push_cast
  ring

theorem ipLift (z v : Sp) :
    spIP v z = pairZ z v + KC.I * pairZ z (spC KC.I v) := by
  rw [pairZ_eq_dot,pairZ_eq_dot,dotProduct_comm z v,dotProduct_comm z, ← spIP_re,
    ← spIP_re,spIP_spC_left]
  ext <;> simp

theorem pairLabel_lift (Z : Zond) (v : Sp) :
    pairLabel Z v = spIP v Z.1 + KC.I * spIP v Z.2 := by
  have e : label Z = asSpin Z.1 + KC.I • asSpin Z.2 := by
    change (2:KC) • Grav.kLabelV Z = _
    rw [Grav.kLabelV,smul_inv_smul₀ two_ne_zero]
  rw [pairLabel,e,dotProduct_add,dotProduct_smul]
  rfl

theorem lower (Z : Zond) (z v : Sp) :
    difZ (coherent Z) z v + KC.I * difZ (coherent Z) z (spC KC.I v) =
      (pairLabel Z v - spIP v z) * coherent Z z := by
  rw [dif_coherent,dif_coherent,pairLabel_lift,ipLift,ipLift,ipLift]
  ring

abbrev Form := Sp →ₗ[K] KC
def analytic (L : Form) := ∀ z, L (spC KC.I z) = KC.I * L z

def packet (Z : Zond) (L : Form) (n : ℕ) (z : Sp) := L z ^ n * coherent Z z

theorem packet_low (Z : Zond) {L : Form} (h : analytic L) (n : ℕ) (z v : Sp) :
    difZ (packet Z L n) z v + KC.I * difZ (packet Z L n) z (spC KC.I v) =
      (pairLabel Z v - spIP v z) * packet Z L n z := by
  have l (w) : HasDifZ L z w (L w) := HasDifZ.id.linear L
  have c := (soft_coherent Z).hasDifZ z
  unfold packet
  rw [(((l _).pow n).mul (c _)).difZ, (((l _).pow n).mul (c _)).difZ, h]
  linear_combination (L z)^n * lower Z z v +
    n * (L z)^(n-1) * L v * coherent Z z * KC.I_mul_I

theorem band_packet {Z p} (h : Band p (coherent Z)) (L n) : Band p (packet Z L n) where
  support z e := h.support z (right_ne_zero_of_mul e)
  hol z := ((Hol.id.linear L).pow n).mul (h.hol z)
  lifts := ((LiftsOn.id.linear L).pow n).mul h.lifts

theorem soft_packet (Z L n) : SoftZ (packet Z L n) :=
  let ⟨_,h⟩ := soft_coherent Z
  ⟨_,band_packet h _ _⟩

/-! ## First moment -/

def proj : Form where
  toFun z := asSpin z 0
  map_add' z v := by rw [asSpin_add]; rfl
  map_smul' a z := by rw [asSpin_smul]; rfl

theorem analytic_proj : analytic proj := fun z => by
  change asSpin (spC KC.I z) 0 = _
  rw [asSpin_spC]; rfl

theorem ladder (Z n z) :
    difZ (packet Z proj n) z spNorth +
      KC.I * difZ (packet Z proj n) z (spC KC.I spNorth) =
      label Z 0 * packet Z proj n z - packet Z proj (n+1) z := by
  have k : pairLabel Z spNorth = label Z 0 := by
    simp [pairLabel,north_spinor,dotProduct,Fin.sum_univ_two]
  have ip : spIP spNorth z = proj z := by
    simp [spIP,north_spinor,dotProduct,Fin.sum_univ_two]
    rfl
  rw [packet_low Z analytic_proj, k, ip,packet,packet,pow_succ]
  ring

theorem soft_cyl {f : WallOsc} (hf : SoftZ f) : SoftZ (fun a => f (cyl a)) := by
  obtain ⟨p,hf⟩ := hf
  have m (a) : MapsTo cyl (disc p a) (disc p (cyl a)) := by
    rintro v ⟨b,h,pv⟩
    exact ⟨b,h,(map_sub free_cyl.toLinearMap v a).symm ▸ free_cyl.price pv⟩
  exact ⟨p,{
    support a e := price_of_cyl (hf.support _ e)
    hol a := (hf.hol _).comp (Hol.id.linear free_cyl.toLinearMap) (m a)
    lifts := (free_cyl.lifts LiftsOn.id).post hf.lifts
  }⟩

theorem ibp {f : WallOsc} (hf : SoftZ f) (v : DiscPt) :
    (∫ᶻ a, difZ f (cyl a) (cyl v)) = 0 := by
  have d (a) : difZ (fun z => f (cyl z)) a v = difZ f (cyl a) (cyl v) :=
    ((HasDifZ.id.linear free_cyl.toLinearMap).comp (hf.holAt _)).difZ
  have e := congrFun ((soft_cyl hf).fourierZ_weylGen (v,0)) 0
  rw [weylGen_momentum,fourierZ_zero_index,
    show -psJ (v,0) = (0,-v) from Prod.ext (neg_neg _) rfl, weylGen_position] at e
  simp [d,integralZ_neg,KC.I_ne_zero,integralZ_const_mul_c,(fourierScale_pos DiscPt).ne'] at e
  exact e

theorem first (Z : Zond) (n : ℕ) :
    (∫ᶻ a, packet Z proj n (cyl a)) = label Z 0 ^ n * amp Z := by
  induction n with
  | zero => simp [packet,marginal]
  | succ n ih =>
    have e := congrArg (integralZ volumeZ) (funext (fun a => ladder Z n (cyl a)))
    have v : spC KC.I spNorth = cyl (arr2 0 1) := by
      apply asSpin_injective
      rw [asSpin_spC,north_spinor,cyl_spin]
      funext i; fin_cases i <;> simp [aff]
      ext <;> simp
    rw [integralZ_add,integralZ_const_mul_c,integralZ_sub,integralZ_const_mul_c,v,
      show spNorth = cyl (arr2 1 0) by funext i; fin_cases i <;> simp [spNorth,cyl], ibp (soft_packet ..),
      ibp (soft_packet ..), ih,mul_zero,add_zero] at e
    rw [← sub_eq_zero.mp e.symm,pow_succ',mul_assoc]

theorem aff_proj (a : DiscPt) : proj (cyl a) = aff a :=
  congrFun (cyl_spin a) 0

/-! ## Turned packets -/

def blade (Z : Zond) : Form where
  toFun z := asSpin z 1 * label Z 0 - asSpin z 0 * label Z 1
  map_add' z v := by rw [asSpin_add]; dsimp only [Pi.add_apply]; ring
  map_smul' a z := by
    rw [asSpin_smul]
    simp only [Pi.smul_apply,RingHom.id_apply,KC.smul_def]
    ring

theorem blade_pair (Z z) : blade Z z = pairLabel Z (antip z) := by
  simp [pairLabel,asSpin_antip,blade,dotProduct,Fin.sum_univ_two,KC.star_def,sub_eq_add_neg]

theorem analytic_blade (Z) : analytic (blade Z) := by
  intro z
  simp [blade,asSpin_spC]
  ring

theorem turn_packet (Z n) :
    turn (packet Z (blade Z) n) = packet Z (blade Z) (n+1) := by
  funext z
  rw [turn, packet_low Z (analytic_blade Z), ← blade_pair, spIP_antip_self,packet,
    packet, pow_succ', sub_zero,mul_assoc]

theorem lifts_label (i : Fin 2) : Lifts (fun Z => label Z i) :=
  (LiftsOn.const _).mul ((show Lifts Grav.kLabelV from
    .smul (.const _) (.add (free_asSpin.lifts (.fst .id))
      (.smul (.const _) (free_asSpin.lifts (.snd .id))))).apply i)

theorem lifts_blade (z) : Lifts (fun Z => blade Z z) :=
  ((LiftsOn.const _).mul (lifts_label _)).sub ((LiftsOn.const _).mul (lifts_label _))

/-! ## Resolution -/

def cut (f : WallOsc) (Z : Zond) := ((2*K.pi)^4)⁻¹ • kwin kVac f Z

variable [IntegrationTheory] [GenericTheory] {f : WallOsc}

theorem soft_cut (hf : SoftZ f) : SoftZ (cut f) :=
  (softZ_kVac.kwin hf).const_smul ((2*K.pi)^4)⁻¹

theorem res (hf : SoftZ f) (z : Sp) :
    (∫ᶻ Z, cut f Z * coherent Z z) = f z := by
  simp only [cut, smul_mul_assoc, integralZ_smul]
  exact Diamond.synth hf z

def germ (f : WallOsc) (n : ℕ) (z : Sp) (Z : Zond) :=
  cut f Z * packet Z (blade Z) n z

theorem turn_mul (hf : SoftZ f) (c : KC) (z : Sp) :
    turn (fun v => c * f v) z = c * turn f z := by
  have d (w : Sp) : difZ (fun v => c * f v) z w = c * difZ f z w := by
    rw [((HasDifZ.const _).mul (hf.hasDifZ z w)).difZ,zero_mul,zero_add]
  rw [turn,d,d,mul_left_comm KC.I,←mul_add]
  rfl

theorem turn_germ (f n Z z) :
    turn (fun v => germ f n v Z) z = germ f (n+1) z Z := by
  unfold germ
  rw [turn_mul (soft_packet ..), turn_packet]

theorem turn_integral (hf : SoftZ f) (n) :
    turn (fun z => ∫ᶻ Z, germ f n z Z) = (fun z => ∫ᶻ Z, germ f (n+1) z Z) := by
  funext z
  obtain ⟨q,hq⟩ := (soft_cut hf).boundSupportZ
  let p := max (-q) 0
  have h (Z : Zond) (_ : Z ∈ volumeZ.set) :
      Hol (fun v => germ f n v Z) (disc p z) := by
    by_cases m : cut f Z = 0
    · simp only [germ,m,zero_mul]
      exact Hol.const _
    have pc : Band p (coherent Z) := by
      rw [coherent_eq]
      apply (band_kVac.mono (le_max_right _ _) (le_max_right _ _)).band_weylShift
      exact (hq Z m).mono (neg_le.mp (le_max_left _ _))
    exact (Hol.const _).mul ((band_packet pc _ _).hol _)
  have i (x) (_ : x ∈ disc p z) : IntegrableZ (germ f n x) volumeZ :=
    integrableZ_volumeZ.mpr
      ⟨(soft_cut hf).lifts.mul (((lifts_blade _).pow _).mul (lifts_coherent .id (.const _))),
        q,fun Z e => hq Z (left_ne_zero_of_mul e)⟩
  have d := hasDifZ_integralZ_hol h i (.disc _ _)
  rw [turn,(d _).difZ, (d _).difZ, ← integralZ_const_mul_c, ← integralZ_add]
  exact integralZ_congr (fun Z _ => turn_germ _ _ _ _)

theorem turn_res (hf : SoftZ f) (n : ℕ) :
    turn^[n] f = (fun z => ∫ᶻ Z, germ f n z Z) := by
  induction n with
  | zero => simp [germ,packet,res hf]
  | succ n ih => rw [Function.iterate_succ_apply',ih,turn_integral hf n]

/-! ## Axial resolution and Fubini -/

def samples (f : WallOsc) (χ : DiscPt × Zond → KC) (a : DiscPt) :=
  ∫ᶻ Z, cut f Z * (χ (a,Z) * coherent Z (cyl a))

variable {χ : DiscPt × Zond → KC}

theorem lifts_join (hf : SoftZ f) (hc : Lifts χ) :
    Lifts (fun p => cut f p.2 * (χ p * coherent p.2 (cyl p.1))) :=
  (LiftsOn.id.snd.post (soft_cut hf).lifts).mul (hc.mul
    (lifts_coherent (.snd .id) (free_cyl.lifts (.fst .id))))

theorem lifts_samples (hf : SoftZ f) (hc : Lifts χ) : Lifts (samples f χ) := by
  apply LiftsOn.integralZ
  · exact (lifts_join hf hc).mono (subset_univ _)
  rw [volumeZ_set]
  obtain ⟨s,a,b,c⟩ := (soft_cut hf).boundSupportZ.hasCompactSupport
  exact ⟨s,a,b,fun _ _ Z hz e => c Z hz (left_ne_zero_of_mul e)⟩

theorem sample_total (hf : SoftZ f) (hc : Lifts χ) :
    (∫ᶻ a, samples f χ a) = ∫ᶻ Z, cut f Z * ∫ᶻ a, χ (a,Z) * coherent Z (cyl a) := by
  simp only [← integralZ_const_mul_c,samples]
  rw [integralZ_swap]
  · exact (lifts_join hf hc).mono (subset_univ _)
  rw [volumeZ_set,volumeZ_set,univ_prod_univ]
  obtain ⟨p,hp⟩ := (soft_cut hf).boundSupportZ
  apply BoundSupportZ.hasCompactSupport
  refine ⟨min p 0, ?_⟩
  rintro ⟨a,Z⟩ h
  have pz := (hp Z (left_ne_zero_of_mul h)).mono (min_le_left p 0)
  have t : Price (min p 0) (cyl a - Z.1) :=
    (price_of_coherent (right_ne_zero_of_mul (right_ne_zero_of_mul h))).mono (min_le_right ..)
  exact (price_of_cyl (sub_add_cancel (cyl a) Z.1 ▸ t.add pz.fst)).pair pz

def signal (f : WallOsc) (i : Fin 2) :=
  ∫ᶻ Z, cut f Z * (label Z i ^ 4 * amp Z)

theorem signal_first (hf : SoftZ f) : moment f 0 = signal f 0 := by
  let χ (p : DiscPt × Zond) := aff p.1 ^ 4
  have e (a) : probe a 0 ^ 4 * f (cyl a) = samples f χ a := by
    rw [←res hf, ←integralZ_const_mul_c]
    exact integralZ_congr (fun _ _ => mul_left_comm ..)
  simp only [moment,e]
  rw [sample_total hf ((LiftsOn.id.fst.post lifts_aff).pow 4),signal]
  simp only [← first,packet,aff_proj]

def χ₂ (p : DiscPt × Zond) := label p.2 1 ^ 4

theorem lifts_χ₂ : Lifts χ₂ := (LiftsOn.id.snd.post (lifts_label _)).pow _

theorem sampleTurn (hf : SoftZ f) (a : DiscPt) :
    turn^[4] f (cyl a) = aff a ^ 4 * samples f χ₂ a := by
  rw [turn_res hf,samples,← integralZ_const_mul_c]
  apply integralZ_congr
  intro Z _
  simp [germ,packet,blade,cyl_spin,χ₂]
  ring

theorem aff_ne {a : DiscPt} (h : a ≠ 0) : aff a ≠ 0 := by
  intro e
  have r := congrArg KC.re e; have i := congrArg KC.im e
  simp [aff] at r i
  exact h (by funext j; fin_cases j; exact r; exact i)

theorem sampleOver (hf : SoftZ f) (a : DiscPt) (ha : a ≠ 0) :
    probe a 1 ^ 4 * over f (cyl a) = samples f χ₂ a := by
  have k : 4 * erg (cyl a) = (aff a).normSq := by
    simp [erg,cyl,aff,dotProduct,Fin.sum_univ_four,KC.normSq_apply,pow_two]
    ring
  have n := aff_ne ha
  have d : conj (aff a) ≠ 0 := by simpa using n
  rw [over,sampleTurn hf,k,KC.smul_def,KC.ofK_inv,KC.ofK_pow,←KC.mul_conj]
  change conj (aff a)^4 * _ = _
  field_simp

theorem spread {x : DiscPt → KC} (hx : Lifts x) (h : ∀ a, a ≠ 0 → x a = 0)
    (a : DiscPt) : x a = 0 := by
  rcases eq_or_ne a 0 with rfl|n
  · by_contra e
    obtain ⟨p,hp⟩ := exists_exact e
    have b : {z | Price (p+1) (z-x 0)} ∈ nhdsZ (x 0) :=
      mem_nhdsZ_iff.mpr ⟨_,fun _ hz => hz⟩
    obtain ⟨q,k⟩ := mem_nhdsZ_iff.mp ((hx.tendsto (a := 0) .univ) b)
    let v : DiscPt := fun _ => mon q
    have m : v ≠ 0 := fun c => (mon_pos q).ne' (congrFun c 0)
    have r : Price (p+1) (x v - x 0) := k v (by rw [sub_zero]; exact fun _ => Price.mon _)
    rw [h v m] at r
    have g : Price (p+1) (x 0) := by simpa using r.neg
    exact (lt_add_one p).not_ge (g.le hp.low)
  · exact h a n

theorem signal_second (hf : Ready f) : moment (over f) 1 = signal f 1 := by
  have e (a) : probe a 1 ^ 4 * over f (cyl a) = samples f χ₂ a :=
    sub_eq_zero.mp (spread ((((lifts_probe 1).pow 4).mul (soft_cyl hf.soft_over).lifts).sub
      (lifts_samples hf.soft lifts_χ₂)) (fun b hb => sub_eq_zero.mpr (sampleOver hf.soft b hb)) a)
  simp only [moment,e]
  rw [sample_total hf.soft lifts_χ₂,signal]
  simp only [χ₂,integralZ_const_mul_c,marginal]

variable [WallMotionTheory] [KernelAPI]

theorem head_const (hu : 0 < u) (hf : SoftZ f) :
    ray u f (K.pi/2) point = ∫ᶻ Z, cut f Z • response u Z (K.pi/2) point := by
  rw [ray_resolution hu hf,← integralZ_smul]
  simp only [cut,ray_coherent hu,smul_assoc]

theorem head_signal (hu : 0 < u) (hf : SoftZ f) (i : Fin 2) :
    head u f spNorth i = scale u i ^ 4 * axisFactor * signal f i := by
  have e (g : Zond → Ten) :
      P spNorth (∫ᶻ Z, g Z) = ∫ᶻ Z, P spNorth (g Z) :=
    map_integralZ _ _ ((P spNorth).restrictScalars K)
  rw [head, ← point,head_const hu hf,e,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
    integralZ_apply,← integralZ_const_mul_c, ← integralZ_smul,signal,← integralZ_const_mul_c]
  apply integralZ_congr
  intro Z _
  simp only [map_smul,Pi.smul_apply,smul_eq_mul]
  rw [mul_left_comm _ (cut f Z), ← mul_smul_comm, kernel hu.ne', mul_left_comm (cut f Z)]

theorem axis : Axis := by
  intro u hu f hf
  rw [head_signal hu hf.soft,head_signal hu hf.soft,signal_first hf.soft,signal_second hf]
  simp [scale,KC.smul_def,mul_assoc]

end Pole

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Wall
