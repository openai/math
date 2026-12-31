module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp.Blind.Sound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreOscillator
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Lighting the axial packet

Use one amplitude for the longitudinal window and the phase shutter.
Mild carrier constant, the stamp winds integrally, the web is constant
in longitude. We can then exactly reconstruct the wave by averaging a
two-angle family over the sky torus (with twist). By isotropy this
whole family consists of rotations of a single shuttered wave,
described at its center by a Weyl shift.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp.Blind

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped RealArith

open ZoomCalc Wave Wave.Mem Pack
open ZoomCalc.Characteristic
open scoped ComplexConjugate

variable [Zoom]

structure Lamp (r m : ℝ) (ℓ : K) (p : Beacon) (U : Screen) : Prop where
  pitch : Pitch r m ℓ
  room : 10^9*m < r
  valid : p.Valid ℓ
  soft : Soft m U

structure Filtered (m : ℝ) (c : Taper) : Prop where
  band : Band m c
  price : Price (-m) c

def bulb (p : Beacon) (U : Screen) (j : Fin 2) : Leaf :=
  ⟨p.line, j, fun _ => p.β * p.f, fun _ y => U y j⟩

def tile (c : Taper) (U : Screen) (j : Fin 2) : Tile :=
  fun t => c t.1 * U t.2 j

abbrev Sky := K × K

def light (ℓ : K) (p : Beacon) (c : Taper) (U : Screen) (s : Sky) : Rad :=
  fun w j => (bulb p U j).slice ℓ s.1 s.2 c c w

def core (ℓ : K) (p : Beacon) (c : Taper) (U : Screen) : Rad :=
  fun w j => p.post.blowup ℓ j c (tile c U j) w

def model (p : Beacon) (c : Taper) (U : Screen) : Rad :=
  fun w j => p.post.emit c (tile c U j) w

def spot (p : Beacon) (a : K) : Post := {p.post with α := a}

variable {r m n : ℝ} {ℓ : K} {p : Beacon} {U : Screen} {c : Taper}

theorem bulb_signal (ℓ : K) (p : Beacon) (U : Screen) (j : Fin 2) (w : Sp) :
    (bulb p U j).signal ℓ w = p.wave ℓ U w j := by
  simp only [bulb, Leaf.signal, Leaf.packet, Beacon.wave, Line.packOne,
    Line.pack, unradiation, unpolar]
  split
  · rfl
  · simp only [Pi.smul_apply, integralZ_apply, Line.exposeFilm, Pi.single_eq_same]

theorem chirp_const (h : ℓ ≠ 0) (g a t : K) : chirp ℓ (fun _ => g) a t = 1 := by
  simp only [chirp, stamp, primitive, saw, circleZ_const, smul_eq_mul,
    KC.conj_phase, ← KC.phase_add]
  rw [← KC.phase_zero]
  congr 1
  generalize (integralZ circleZ _ : K) = b
  field_simp
  ring

theorem bulb_tile (h : ℓ ≠ 0) (p : Beacon) (U : Screen) (j : Fin 2) (c : Taper) (a : K) :
    (bulb p U j).tile ℓ a c = tile c U j := by
  funext x
  simp only [Leaf.tile, bulb, chirp_const h, mul_one, tile]

theorem Filtered.mono (h : Filtered m c) (le : m ≤ n) : Filtered n c :=
  ⟨h.band.mono le le,h.price.mono (neg_le_neg le)⟩

namespace Lamp

variable (h : Lamp r m ℓ p U)
include h

theorem nn : 0 ≤ m := h.pitch.nonneg
theorem ne : ℓ ≠ 0 := h.pitch.pos.ne'
theorem warp : WarpPitch r m ℓ := ⟨h.pitch,by rarith [h.room,h.nn]⟩

theorem grow (le : m ≤ n) (room : 10^9*n < r) :
    Lamp r n ℓ p U :=
  ⟨h.pitch.move (h.nn.trans le) (by rarith [h.nn,le,room]),room,h.valid,
   h.soft.band.mono le le,h.soft.price.mono (neg_le_neg le)⟩

theorem tile_band (hc : Filtered m c) (j) : Band m (tile c U j) :=
  hc.band.tensor (h.soft.band.apply j) (LinearMap.mul K KC)

theorem tile_price (hc : Filtered m c) (j) : Price (-m + -m) (tile c U j) :=
  fun t => (hc.price t.1).mul (h.soft.price t.2 j)

theorem post : p.post.Mild 0 :=
  ⟨⟨h.valid.time, h.valid.radius⟩, h.valid.pos,
    by rw [neg_zero]; exact h.valid.freq.price, h.valid.freq.low⟩

theorem spot_mild (a : K) : (spot p a).Mild m :=
  Post.Mild.mono ⟨h.post.valid,h.post.freq⟩ h.nn

theorem freq_eq : p.β * p.f / p.β = p.f :=
  mul_div_cancel_left₀ _ h.valid.radius.low.ne_zero

theorem bulb_post (j) (a : K) : (bulb p U j).post a = spot p a :=
  Post.ext rfl rfl h.freq_eq

theorem bulb_mild (j) : (bulb p U j).Mild r m ℓ := by
  have u := h.soft.band.apply j
  refine ⟨⟨h.post.valid,
    ⟨fun _ _ _ => rfl, LiftsOn.const _, fun _ _ _ _ => Arc.const _⟩,?_,?_,?_⟩,
    ⟨fun _ _ _ => rfl, LiftsOn.id.snd.post u.lifts,
      fun _ y _ a g => u.hol y a.snd (fun _ ht => (g ht).2), fun _ => u.support⟩⟩
  · simp only [Wind, bulb, circleZ_const]
    exact h.valid.int
  · simp only [bulb, difZ_const]; exact fun _ => Price.zero
  · intro a
    change Freq m (p.β * p.f / p.β)
    rw [h.freq_eq]
    exact h.post.freq.mono h.nn

variable [WarpTheory] (hc : Filtered m c)
include hc

theorem shot (a : K) (j) : (spot p a).ShotLaw r m ℓ j c (tile c U j) :=
  h.warp.law.shot (h.spot_mild a) j hc.band (h.tile_band hc j)

theorem base (j) : p.post.ShotLaw r m ℓ j c (tile c U j) := h.shot hc 0 j

theorem slice (j) : (bulb p U j).SliceLaw m ℓ c c :=
  WarpTheory.slice h.pitch h.room (h.bulb_mild j) hc.band hc.band

theorem core_band : Band (10000*m) (core ℓ p c U) :=
  .pi (fun j => (h.base hc j).band_blowup)

theorem model_band : Band (10000*m) (model p c U) :=
  .pi (fun j => (h.base hc j).band_emit)

theorem core_model : Price (r-20000*m) (core ℓ p c U - model p c U) :=
  fun w j => (((h.base hc j).approx hc.price (h.tile_price hc j)).mono
    (by rarith [h.nn])) w

theorem model_price : Price (-(20000*m)) (model p c U) :=
  fun w j => (((h.base hc j).price_emit hc.price (h.tile_price hc j)).mono
    (by rarith [h.nn])) w

theorem core_price : Price (-(20000*m)) (core ℓ p c U) := by
  rw [← sub_add_cancel (core ℓ p c U) (model p c U)]
  exact ((h.core_model hc).mono (by rarith [h.pitch.r_pos])).add (h.model_price hc)

omit hc [WarpTheory] in
theorem light_eq (a b : K) (c : Taper) (j) :
    (fun w => light ℓ p c U (a,b) w j) =
      stamp ℓ (fun _ => p.β * p.f) a • (spot p a).shot ℓ j b c (tile c U j) := by
  change (bulb p U j).slice ℓ a b c c = _
  rw [Leaf.slice,h.bulb_post,bulb_tile h.ne]
  rfl

theorem spread : Spread (r+10000*m) (light ℓ p c U) where
  lift := .pi (fun j =>
    (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.pair LiftsOn.id.snd)).post (h.slice hc j).lifts)
  band := by
    rintro ⟨a,b⟩
    apply PhaseBand.pi
    intro j
    rw [h.light_eq]
    exact ((h.shot hc a j).band b).const_smul (stamp ℓ (fun _ => p.β * p.f) a)

end Lamp

structure Twisted {A : Type} (f : Sky → A) : Prop where
  deck (a b : K) {k : K} : IntK k → f (a+2*K.pi*k, b+K.pi*k) = f (a,b)
  peri (a : K) : PeriodicAngle (fun b => f (a,b))

theorem Twisted.post {A B : Type} {f : Sky → A} (h : Twisted f) (g : A → B) :
    Twisted (fun s => g (f s)) :=
  ⟨fun a b _ hk => congrArg g (h.deck a b hk), fun a b _ hk => congrArg g (h.peri a b hk)⟩

abbrev sky : MeasureZ Sky := boxZ (0,0) (2*K.pi,2*K.pi)

abbrev slit (b : K) : MeasureZ Sky := boxZ (-b,-b) (b,b)

namespace Lamp

variable [WarpTheory] (h : Lamp r m ℓ p U) (hc : Filtered m c)
include h hc

theorem twisted : Twisted (light ℓ p c U) where
  deck a b _ hk := funext fun w => funext fun j => congrFun ((h.slice hc j).deck a b hk) w
  peri a b _ hk := funext fun w => funext fun j => congrFun ((h.slice hc j).periodic a b hk) w

theorem blur [IntegrationTheory] {b : K} (hb : Price (-m) b) (s : Sky) :
    collect (slit b) (fun t => light ℓ p c U (s + ℓ • t)) = light ℓ p (broaden b c) U s := by
  funext w j
  rw [collect, integralZ_apply, boxZ_prod]
  · exact (h.slice hc j).blur hb s.1 s.2 w
  · exact ((((LiftsOn.const s).add ((LiftsOn.const ℓ).smul .id)).pair (.const w)).post
      (h.spread hc).lift).apply j

variable (norm : integralZ volumeZ c = 1)
include norm

theorem stage (a : K) (w : Sp) (j) :
    (∫ᶻ b in (0:K)..2*K.pi, light ℓ p c U (a,b) w j) =
      ℓ • (bulb p U j).slot ℓ a c w := by
  rw [boxZ_eq_circleZ]
  simp_rw [show ∀ b, light ℓ p c U (a,b) w j =
    stamp ℓ (fun _ => p.β * p.f) a * (spot p a).shot ℓ j b c (tile c U j) w from
      fun b => congrFun (h.light_eq a b c j) w]
  rw [integral_cmul, (h.shot hc a j).avg, norm, one_mul, mul_smul_comm, smul_smul,
    mul_div_cancel₀ _ (mul_ne_zero two_ne_zero K.pi_pos.ne'), Leaf.slot,
    h.bulb_post, bulb_tile h.ne]
  rfl

variable [IntegrationTheory]

theorem gather : collect sky (light ℓ p c U) = ℓ^2 • p.wave ℓ U := by
  funext w j
  rw [collect, integralZ_apply, boxZ_prod]
  · simp_rw [h.stage hc norm]
    rw [integralZ_smul, boxZ_eq_circleZ,
      (WarpTheory.slot h.pitch h.room (h.bulb_mild j) hc.band).avg,
      norm, one_mul, bulb_signal, smul_smul (2*K.pi),
      mul_div_cancel₀ _ (mul_ne_zero two_ne_zero K.pi_pos.ne'), smul_smul, ← sq]
    rfl
  · exact ((LiftsOn.id.pair (.const w)).post (h.spread hc).lift).apply j

theorem wave_eq : p.wave ℓ U = (ℓ^2)⁻¹ • collect sky (light ℓ p c U) := by
  rw [h.gather hc norm, inv_smul_smul₀ (pow_ne_zero _ h.ne)]

theorem wave_band [GenericTheory] : Band (r+10000*m) (p.wave ℓ U) := by
  rw [h.wave_eq hc norm]
  exact ((h.spread hc).gather sky).const_smul (ℓ^2)⁻¹

end Lamp

/-! ## Around one light -/

def ray (s : Sky) (w : Sp) : Sp :=
  KSpin.phase s.2 (spin (KS3.az s.1) w)

def roll (s : Sky) (W : Zond) : Zond :=
  (ray s W.1, ray s W.2)

theorem orth_ray (s : Sky) : KOrth (ray s) :=
  (kOrth_spC (KC.abs_phase s.2)).comp (kOrth_spin _)

theorem orth_roll (s : Sky) : KOrth (roll s) :=
  fun X Y => by simp only [roll,pairZ_prod,orth_ray s _ _]

def star0 (ℓ : K) (p : Beacon) : Zond :=
  ℓ⁻¹ • p.post.center

def starAt (ℓ : K) (p : Beacon) (s : Sky) : Zond :=
  roll s (star0 ℓ p)

def flux (ℓ : K) : K := ℓ^2 / (2*K.pi)

/-- Phase (one per helicity). -/
def halo (ℓ : K) (p : Beacon) (s : Sky) (j : Fin 2) : K :=
  let X := star0 ℓ p
  primitive (fun _ => p.β*p.f) s.1 / ℓ^2 + winding j * s.2 + p.τ*p.f/ℓ^2
    - pairZ X.2 ((1/2 : K) • X.1)

def dyed (f : Fin 2 → K) (u : Rad) : Rad :=
  fun w j => KC.phase (f j) * u w j

theorem kwig_dyed (f : Fin 2 → K) (u v : Rad) :
    kwig (dyed f u) (dyed f v) = kwig u v := by
  rw [kwig_pi, kwig_pi u]
  apply Finset.sum_congr rfl
  intro j _
  change kwig (KC.phase (f j) • (fun w => u w j)) (KC.phase (f j) • (fun w => v w j)) = _
  rw [kwig_smul_left, kwig_smul_right, smul_smul, KC.conj_phase,
    ← KC.phase_add, add_neg_cancel, KC.phase_zero, one_smul]

theorem band_dyed {m : ℝ} {u : Rad} (h : Band m u) (f : Fin 2 → K) :
    Band m (dyed f u) :=
  .pi (fun j => (h.apply j).const_smul (KC.phase (f j)))

theorem price_dyed {q : ℝ} {u : Rad} (h : Price q u) (f : Fin 2 → K) :
    Price q (dyed f u) :=
  fun w j => ((Price.phase _).mul (h w j)).mono (by simp)

theorem band_rot {u : Rad} {e : Sp → Sp} (h : Band m u) (he : KOrth e) :
    Band m (fun w => u (e w)) := by
  apply h.comp (he.free.lifts .id) (fun _ => he.price_iff.mp)
    (fun _ _ a _ => he.free.arc a)
  intro w v hv
  rw [mem_disc, ← he.linear.map_sub]
  obtain ⟨q,hq,t⟩ := mem_disc.mp hv
  exact ⟨q,hq,he.price_iff.mpr t⟩

theorem kwig_orth [PhaseTheory] {u v : Rad} {e : Sp → Sp} (he : KOrth e)
    (hu : SoftZ u) (hv : SoftZ v) (W : Zond) :
    kwig (u ∘ e) (v ∘ e) W = kwig u v (e W.1, e W.2) := by
  refine (hu.kwig_comp_linearEquiv hv he.equiv W).trans ?_
  rw [kAbsDet_of_orth (e := he.equiv) he, KOrth.kAdj_eq (e := he.equiv) he, inv_one, one_smul]
  rfl

theorem Flash.orth {q : ℝ} {u : Rad} {e : Sp → Sp} {X : Zond} (he : KOrth e)
    (h : Flash m q X (u ∘ e)) : Flash m q (e X.1,e X.2) u := by
  obtain ⟨v,hv,pv,g⟩ := h
  refine ⟨_,band_rot hv (KOrth.symm (e := he.equiv) he), fun w => pv _, ?_⟩
  funext z
  obtain ⟨w,rfl⟩ := he.equiv.surjective z
  rw [show u (he.equiv w) = _ from congrFun g w]
  simp only [weylShift]
  rw [show he.equiv w = e w from rfl,
    ← he.linear.map_smul, ← he.linear.map_sub, ← he.linear.map_sub, he,
    show e (w-X.1) = he.equiv _ from rfl, he.equiv.symm_apply_apply]

namespace Lamp

variable [WarpTheory] (h : Lamp r m ℓ p U) (hc : Filtered m c)
include h hc

theorem lit (s : Sky) (w : Sp) (j) :
    light ℓ p c U s (ray s w) j =
      KC.phase (primitive (fun _ => p.β*p.f) s.1 / ℓ^2 + winding j * s.2) *
        p.post.shot ℓ j 0 c (tile c U j) w := by
  refine (congrFun (h.light_eq s.1 s.2 c j) (ray s w)).trans ?_
  have g := (h.shot hc s.1 j).phase s.2 0 (spin (KS3.az s.1) w)
  rw [zero_add] at g
  have t := (h.base hc j).shift s.1 0 w
  simp only [Beacon.post, Beacon.line, zero_add, inv_one, one_mul, mul_one] at t
  rw [Pi.smul_apply,ray,g, KC.phase_add,smul_eq_mul, mul_assoc]
  exact congrArg (fun x => _ * (_ * x)) t

theorem around (s : Sky) :
    light ℓ p c U s ∘ ray s =
      weylShift (star0 ℓ p) (flux ℓ • dyed (halo ℓ p s) (core ℓ p c U)) := by
  let X := star0 ℓ p
  funext z j
  obtain ⟨w,rfl⟩ : ∃ w, z = X.1 + w := ⟨z-X.1, by abel⟩
  change light ℓ p c U s (ray s _) j = weylShift X (_ : Rad) (X.1+w) j
  have delta : X.1 + w - (1/2 : K) • X.1 = w + (1/2 : K) • X.1 := by module
  rw [h.lit hc, weylShift, delta, pairZ_add_right, add_sub_cancel_left]
  simp only [Pi.smul_apply, dyed, core, Post.blowup, mul_smul_comm, smul_eq_mul,
    smul_smul]
  rw [flux, ← mul_div_assoc, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero K.pi_pos.ne'),
    div_self (pow_ne_zero _ h.ne), one_smul, ← mul_assoc, ← mul_assoc,
    ← KC.phase_add, ← KC.phase_add]
  refine congrArg (fun x => KC.phase x * _) ?_
  have e : pairZ p.post.ζ w / ℓ = pairZ X.2 w :=
    (div_eq_inv_mul ..).trans (pairZ_smul_left ..).symm
  rw [e]
  simp only [halo, X, Beacon.post, Beacon.line]
  abel

omit [WarpTheory] hc in
theorem flux_price : Price (2*r) (flux ℓ) := by
  have k : ExactPrice 0 K.pi := ExactPrice.real Real.pi_ne_zero
  exact ((h.pitch.price.price.pow 2).div (two.low.mul k.low)).mono (by norm_num)

theorem flash (s : Sky) :
    Flash (10000*m) (2*r - 20000*m) (starAt ℓ p s) (light ℓ p c U s) := by
  apply Flash.orth (X := star0 ℓ p) (orth_ray s)
  exact ⟨_,(band_dyed (h.core_band hc) _).const_smul (flux ℓ),
    fun w => h.flux_price.smul (price_dyed (h.core_price hc) _ w),
    h.around hc s⟩

variable [PhaseTheory] [ElemTheory] {V : Screen} {d : Taper}

/-- Wigner near a star. -/
theorem lit_kwig (g : Lamp r m ℓ p V) (hd : Filtered m d) (s : Sky) (W : Zond) :
    kwig (light ℓ p c U s) (light ℓ p d V s) (roll s (star0 ℓ p + W)) =
      (flux ℓ)^2 • kwig (core ℓ p c U) (core ℓ p d V) W := by
  rw [roll, ← kwig_orth (orth_ray s) ((h.spread hc).band s).softZ
      ((g.spread hd).band s).softZ, h.around hc, g.around hd,
    SoftZ.kwig_weylShift, kwig_real_left, kwig_real_right, kwig_dyed]
  · rw [add_sub_cancel_left, Pi.smul_apply, Pi.smul_apply, smul_smul, sq]
  · exact ((band_dyed (h.core_band hc) _).const_smul (flux ℓ)).softZ
  · exact ((band_dyed (g.core_band hd) _).const_smul (flux ℓ)).softZ

theorem lit_scan [LinChangeTheory] [IntegrationTheory]
    (g : Lamp r m ℓ p V) (hd : Filtered m d) {P : Zond → KC} (hl : Lifts P) (s : Sky) :
    scan P (light ℓ p c U s) (light ℓ p d V s) = (flux ℓ)^2 •
      ∫ᶻ W, P (roll s (star0 ℓ p + W)) * kwig (core ℓ p c U) (core ℓ p d V) W := by
  have i := mul_integ hl ((((h.spread hc).band s).kwig ((g.spread hd).band s)).softZ.integrableZ)
  rw [scan, ← (orth_roll s).integralZ_comp i, ← volumeZ_translate (star0 ℓ p)]
  · simp only [add_comm _ (star0 ℓ p), h.lit_kwig hc g hd, mul_smul_comm, integralZ_smul]
  · obtain ⟨l,q,hq⟩ := integrableZ_volumeZ.mp i
    exact integrableZ_volumeZ.mpr ⟨((orth_roll s).free.lifts .id).post l, q,
      fun _ hn => (orth_roll s).price_iff.mp (hq _ hn)⟩

end Lamp

/-! ## Windows -/

def wick : Taper := fun t => kip (kVac t) (kVac t)

section

variable [RotateTheory]

theorem wick_mass : integralZ volumeZ wick = 1 := kip2_kVac

theorem wick_filtered : Filtered 0 wick := by
  have h : Band 0 (kVac : Taper) := band_kVac
  exact ⟨h.bilinear h kipLinear, fun t => ((price_kVac t).kip (price_kVac t)).mono (by simp)⟩

def veil (n : ℝ) : Taper := broaden (mon (-n)) wick

variable [IntegrationTheory]

theorem veil_filtered [GenericTheory] (hn : 0 ≤ n) : Filtered n (veil n) := by
  let b := mon (-n)
  have pb : Price (-n) b := Price.mon _
  have w := wick_filtered
  constructor
  · refine phaseBand_integralZ (μ := boxZ (-b) b) ?_
      ((LiftsOn.id.snd.sub LiftsOn.id.fst).post w.band.lifts)
      (.of_compact (MeasureZ.Finite.compact_set) _ _)
    intro t ht
    rw [boxZ_set_k, Set.uIcc_of_le (neg_le_self (mon_pos _).le)] at ht
    have pt := pb.of_abs_le ((abs_le.mpr ht).trans (le_abs_self _))
    simp only [sub_eq_add_neg]
    exact (w.mono hn).band.translate pt.neg
  · intro t
    have pm : Price (-n) (boxZ (-b) b).mass := by rw [boxZ_mass_k]; exact pb.sub pb.neg
    exact (price_integralZ_finite pm (((LiftsOn.const t).sub .id).post w.band.lifts)
      (fun u _ => w.price (t-u))).mono (by simp)

theorem veil_one (hn : 0 < n) {t : K} (pt : Price 0 t) : veil n t = 1 := by
  have w := wick_filtered.band
  simp only [veil, broaden, sub_eq_neg_add]
  have g := w.translate (pt.mono (by simp))
  have i := neg_le_self (mon_pos (-n)).le
  rw [← volumeZ_eq_boxZ g.reflect.lifts, volumeZ_neg g.softZ.integrableZ,
    volumeZ_translate t w.softZ.integrableZ, wick_mass]
  · intro _
    exact i
  · intro x hx
    have h := ((g.reflect.support x hx).high (neg_lt_neg hn)).abs_lt (ExactPrice.mon _).low
    rw [abs_of_pos (mon_pos _)] at h
    rw [boxZ_set_k, Set.uIcc_of_le i]
    exact abs_le.mp h.le

end

/-! ## Model distribution -/

section

variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

def sew (f : A × A → KC) (g : B × B → KC) (w : (A × B) × A × B) : KC :=
  f (w.1.1,w.2.1) * g (w.1.2,w.2.2)

variable {R S : Type} [Reps A R] [Reps B S]
variable [AddCommGroup R] [Module ℝ R] [AddCommGroup S] [Module ℝ S]
variable [RepsCart A R] [RepsCart B S]

variable [IntegrationTheory]

theorem sew_integ {f : A × A → KC} {g : B × B → KC}
    (hf : IntegrableZ f volumeZ) (hg : IntegrableZ g volumeZ) :
    IntegrableZ (sew f g) volumeZ := by
  obtain ⟨fl,p,hp⟩ := integrableZ_volumeZ.mp hf
  obtain ⟨gl,q,hq⟩ := integrableZ_volumeZ.mp hg
  refine integrableZ_volumeZ.mpr
    ⟨((LiftsOn.id.fst.fst.pair LiftsOn.id.snd.fst).post fl).mul
      ((LiftsOn.id.fst.snd.pair LiftsOn.id.snd.snd).post gl), min p q, ?_⟩
  intro w hn
  have a := (hp _ (left_ne_zero_of_mul hn)).mono (min_le_left p q)
  have b := (hq _ (right_ne_zero_of_mul hn)).mono (min_le_right p q)
  exact ⟨⟨a.fst,b.fst⟩,a.snd,b.snd⟩

theorem slice_integ {f : A × B → KC} (h : IntegrableZ f volumeZ) (a : A) :
    IntegrableZ (fun b => f (a,b)) volumeZ := by
  obtain ⟨l,p,hp⟩ := integrableZ_volumeZ.mp h
  exact integrableZ_volumeZ.mpr ⟨((LiftsOn.const a).pair .id).post l,p,fun _ hn => (hp _ hn).snd⟩

variable [GenericTheory]

omit [AddCommGroup R] [Module ℝ R] [RepsCart A R] in
theorem inner_integ {f : A × B → KC} (h : IntegrableZ f volumeZ) :
    IntegrableZ (fun a => ∫ᶻ b, f (a,b)) volumeZ :=
  integrableZ_integralZ (h.lifts.mono fun _ _ => trivial)
    (by rw [volumeZ_set,volumeZ_set,Set.univ_prod_univ]; exact h.support)

theorem integral_sew {f : A × A → KC} {g : B × B → KC}
    (hf : IntegrableZ f volumeZ) (hg : IntegrableZ g volumeZ) :
    integralZ volumeZ (sew f g) = integralZ volumeZ f * integralZ volumeZ g := by
  have h := sew_integ hf hg
  have e (a : A) (b : B) :
      (∫ᶻ z, sew f g ((a,b),z)) = (∫ᶻ x, f (a,x)) * (∫ᶻ y, g (b,y)) := by
    rw [volumeZ_prod (slice_integ h _)]
    simp only [sew, integral_cmul, integral_mulc]
  rw [volumeZ_prod h, volumeZ_prod (inner_integ h), volumeZ_prod hf, volumeZ_prod hg]
  simp only [e, integral_cmul, integral_mulc]

end

def soot (n : ℝ) := kwig wick (veil n)

def cloud (n : ℝ) (ℓ : K) (p : Beacon) (U V : Screen) : Zond → KC :=
  kwig (core ℓ p wick U) (core ℓ p (veil n) V)

def mock (n : ℝ) (p : Beacon) (U V : Screen) : Zond → KC :=
  kwig (model p wick U) (model p (veil n) V)

section

variable [PhaseTheory] [RotateTheory] [GenericTheory] [IntegrationTheory]

theorem kernel_soot (hn : 0 < n) {t : K} (ht : Price 0 t) :
    (∫ᶻ z, KC.phase (pairZ z.2 t) * soot n z) = 1 := by
  have u := wick_filtered.band.softZ
  have v := (veil_filtered hn.le).band.softZ
  unfold soot
  rw [volumeZ_prod (mul_integ (LiftsOn.id.snd.pairZ (.const t)).phase
    (u.kwig v).integrableZ)]
  simp_rw [u.kernel_kwig v]
  refine Eq.trans ?_ ((volumeZ_translate ((1/2 : K) • t) u.integrableZ).trans wick_mass)
  apply integralZ_congr
  intro x _
  dsimp only
  rw [kip_kc]
  by_cases e : wick (x+(1/2 : K) • t) = 0
  · rw [e,mul_zero]
  · rw [veil_one hn, map_one, one_mul]
    have h := wick_filtered.band.support _ e
    rw [neg_zero] at h
    rw [show x - (1/2 : K) • t = x + (1/2 : K) • t - t by module]
    exact h.sub ht

theorem mass_soot (hn : 0 < n) : integralZ volumeZ (soot n) = 1 := by
  simpa using kernel_soot hn (t := 0) Price.zero

theorem integ_soot (hn : 0 < n) : IntegrableZ (soot n) volumeZ :=
  (wick_filtered.band.softZ.kwig (veil_filtered hn.le).band.softZ).integrableZ

end

structure Rig (r m n : ℝ) (ℓ : K) (p : Beacon) (U V : Screen) : Prop where
  left : Lamp r m ℓ p U
  right : Lamp r m ℓ p V
  gap : 10^6*m < n
  room : 10^9*n < r

namespace Rig

variable {V : Screen} (g : Rig r m n ℓ p U V)
include g

theorem mn : m < n := by rarith [g.gap,g.left.nn]
theorem np : 0 < n := g.left.nn.trans_lt g.mn
theorem wl : Lamp r n ℓ p U := g.left.grow g.mn.le g.room
theorem wr : Lamp r n ℓ p V := g.right.grow g.mn.le g.room

variable [WarpTheory]

theorem la : p.post.LA 0 := WarpTheory.la le_rfl g.left.post

variable [RotateTheory]

omit [WarpTheory] in
theorem wick_n : Filtered n wick := wick_filtered.mono g.np.le

variable [IntegrationTheory] [GenericTheory]

omit [WarpTheory] in
theorem veil_n : Filtered n (veil n) := veil_filtered g.np.le

variable [PhaseTheory]

theorem cloud_band : Band (10000*n) (cloud n ℓ p U V) :=
  (g.wl.core_band g.wick_n).kwig (g.wr.core_band g.veil_n)

theorem mock_band : Band (10000*n) (mock n p U V) :=
  (g.wl.model_band g.wick_n).kwig (g.wr.model_band g.veil_n)

theorem launched (w : PatchPS) :
    mock n p U V (p.post.launch w) = sew (soot n) (sew (soot n) (kwig U V)) w := by
  rw [mock, kwig_pi, kwig_pi U]
  simp only [Finset.sum_apply, sew, soot, Finset.mul_sum, model]
  apply Finset.sum_congr rfl
  intro j _
  have a := g.wick_n.band.softZ
  have b := g.veil_n.band.softZ
  rw [g.la.kwig_emit a b
    (g.wl.tile_band g.wick_n j).softZ (g.wr.tile_band g.veil_n j).softZ]
  congr 1
  exact a.kwig_tensor b (g.left.soft.band.apply j).softZ (g.right.soft.band.apply j).softZ
    (· * ·) (fun _ _ _ _ => by simp only [kip_kc, map_mul]; ac_rfl) _

theorem mock_mass : integralZ volumeZ (mock n p U V) = kip2 V U := by
  have a := integ_soot g.np
  have b := (g.left.soft.band.kwig g.right.soft.band).softZ.integrableZ
  rw [← g.la.integral g.mock_band.softZ.integrableZ, funext g.launched,
    integral_sew a (sew_integ a b), integral_sew a b, mass_soot g.np, one_mul, one_mul]
  exact g.left.soft.band.softZ.integralZ_kwig g.right.soft.band.softZ

end Rig

def Traces (p : Beacon) (F : Zond → K) (Q : Y × Y) (c : K) : Prop :=
  ∀ w : PatchPS, F (p.post.launch w) = pairZ Q (w.1.2.2,w.2.2.2) + c * w.2.1

namespace Rig

variable {V : Screen} {F : Zond → K} {Q : Y × Y} {c : K}

variable [WarpTheory]

theorem free_trace (g : Rig r m n ℓ p U V)
    (e : Traces p F Q c) (hQ : Price 0 Q) (hc : Price 0 c) : FreeLin F where
  add x y := by
    obtain ⟨x,rfl⟩ := g.la.bijective.2 x
    obtain ⟨y,rfl⟩ := g.la.bijective.2 y
    rw [← g.la.linear.map_add,e,e,e]
    simp only [Prod.fst_add, Prod.snd_add, ← Prod.mk_add_mk, pairZ_add_right,mul_add]
    abel
  smul t x := by
    obtain ⟨x,rfl⟩ := g.la.bijective.2 x
    rw [← g.la.linear.map_smul,e,e]
    simp only [Prod.smul_fst, Prod.smul_snd, ← Prod.smul_mk, pairZ_smul_right,smul_eq_mul]
    ring
  price {k x} hx := by
    obtain ⟨w,rfl⟩ := g.la.bijective.2 x
    have h : Price k w := by simpa using g.la.price_of hx
    rw [e, ← zero_add k]
    exact (hQ.pairZ ⟨h.fst.snd.snd,h.snd.snd.snd⟩).add (hc.mul h.snd.fst)

variable [PhaseTheory] [RotateTheory] [IntegrationTheory] [GenericTheory] [FourierTheory]

theorem trace_character (g : Rig r 0 n ℓ p U V)
    (e : Traces p F Q c) (hQ : ExactPrice 0 Q) (hc : Price 0 c) (t : K) :
    push (mock n p U V) F (ph t) = push (kwig U V) (pairZ Q) (ph t) := by
  let f := fun w : K × K => KC.phase (pairZ w.2 (t*c)) * soot n w
  let b := fun z => ph (t • Q) z * kwig U V z
  have bw := g.left.soft.band.kwig g.right.soft.band
  have ib : IntegrableZ b volumeZ :=
    mul_integ ((LiftsOn.const _).pairZ .id).phase bw.softZ.integrableZ
  have eb : integralZ volumeZ b = cf (kwig U V) (t • Q) :=
    integralZ_congr (fun _ _ => mul_comm ..)
  calc
    _ = integralZ volumeZ (sew f (sew (soot n) b)) := by
      simp only [push,mul_comm _ (ph t _)]
      unfold ph
      rw [← g.la.integral (mul_integ
        ((LiftsOn.const t).pairZ ((g.free_trace e hQ.price hc).lifts .id)).phase
        g.mock_band.softZ.integrableZ)]
      refine integralZ_congr (fun w _ => ?_)
      dsimp only [sew,f,b,ph]
      rw [e, g.launched]
      simp only [pairZ_k, mul_add, KC.phase_add, pairZ_smul_left, sew]
      rw [← mul_assoc t c, mul_comm (t*c)]
      ac_rfl
    _ = integralZ volumeZ f * cf (kwig U V) (t • Q) := by
      have a := integ_soot g.np
      rw [integral_sew _ (sew_integ a ib), integral_sew a ib, mass_soot g.np,one_mul,eb]
      exact mul_integ (LiftsOn.id.snd.pairZ (.const _)).phase a
    _ = cf (kwig U V) (t • Q) := by
      by_cases hz : cf (kwig U V) (t • Q) = 0
      · rw [hz,mul_zero]
      have pt : Price 0 t := by
        refine Price.close (fun k hk => ?_)
        by_contra hn
        exact (Low.of_not hn).smul hQ.low ((cf_supp bw hz).high (by simpa))
      have k : integralZ volumeZ f = 1 :=
        kernel_soot g.np ((pt.mul hc).mono (by simp))
      rw [k,one_mul]
    _ = _ := by simp only [cf,push,ph,id, pairZ_smul_left,pairZ_k]

theorem trace_test (g : Rig r 0 n ℓ p U V)
    (e : Traces p F Q c) (hQ : ExactPrice 0 Q) (hc : Price 0 c) {P : K → K} (hl : Lifts P) :
    (∫ᶻ W, P (F W) • mock n p U V W) = ∫ᶻ z, P (pairZ Q z) • kwig U V z := by
  have a := g.mock_band.softZ
  have b := (g.left.soft.band.kwig g.right.soft.band).softZ
  simp only [KC.smul_def, mul_comm (KC.ofK _)]
  exact without_expected_type push_eq a.lifts a.boundSupportZ ((g.free_trace e hQ.price hc).lifts .id)
    b.lifts b.boundSupportZ ((LiftsOn.const _).pairZ .id) (g.trace_character e hQ hc) hl.ofK

end Rig

/-! ## Price accuracy -/

theorem card_sp : (Nat.card (Cart.Index Sp) : ℝ) = 4 := by
  norm_cast
  change Nat.card (((_ : Fin 4) × Unit)) = 4
  simp [Nat.card_eq_fintype_card]

theorem card_zond : (Nat.card (Cart.Index Zond) : ℝ) = 8 := by
  norm_cast
  change Nat.card (((_ : Fin 4) × Unit) ⊕ ((_ : Fin 4) × Unit)) = 8
  simp [Nat.card_eq_fintype_card]

namespace Rig

variable [WarpTheory] [PhaseTheory] [RotateTheory] [IntegrationTheory]
variable [ElemTheory] [KIPTheory]

variable {V : Screen}

omit [WarpTheory] [RotateTheory] in
theorem price_wig {x y : Rad} {a b : ℝ} (hx : Band (10000*n) x) (hy : Band (10000*n) y)
    (px : Price (a - 20000*n) x) (py : Price (b - 20000*n) y) :
    Price (a+b-80000*n) (kwig x y) :=
  (hx.softZ.price_kwig hy.softZ (hx.price_knorm2 px) (hy.price_knorm2 py)).mono
    (by rw [card_sp]; rarith)

variable [GenericTheory] (g : Rig r m n ℓ p U V)
include g

theorem price_cloud : Price (-(80000*n)) (cloud n ℓ p U V) := by
  rw [← zero_sub, ← zero_add (0 : ℝ)]
  exact price_wig (g.wl.core_band g.wick_n) (g.wr.core_band g.veil_n)
    (by simpa using g.wl.core_price g.wick_n) (by simpa using g.wr.core_price g.veil_n)

theorem mock_error : Price (r-80000*n) (cloud n ℓ p U V - mock n p U V) := by
  have a := g.wl.core_band g.wick_n
  have a' := g.wl.model_band g.wick_n
  have b := g.wr.core_band g.veil_n
  have b' := g.wr.model_band g.veil_n
  have u := price_wig (x := core ℓ p wick U - model p wick U) (b := 0) (a.sub a') b (g.wl.core_model g.wick_n)
    (by simpa using g.wr.core_price g.veil_n)
  have v := price_wig (y := core ℓ p (veil n) V - model p (veil n) V) (a := 0) a' (b.sub b')
    (by simpa using g.wl.model_price g.wick_n) (g.wr.core_model g.veil_n)
  rw [kwig_sub_left,add_zero] at u
  rw [kwig_sub_right,zero_add] at v
  exact u.sub_trans v

theorem norm_cloud : Price (-(160000*n)) (∫ᶻ W, (cloud n ℓ p U V W).abs) := by
  refine (price_volumeZ g.cloud_band.lifts.norm (fun W => (g.price_cloud W).norm)
    (fun W hn => g.cloud_band.support W (fun e => hn (by simp [e])))).mono ?_
  rw [card_zond]
  rarith

theorem mass_cloud : Price (r-160000*n) (integralZ volumeZ (cloud n ℓ p U V) - kip2 V U) := by
  rw [← g.mock_mass, ← integralZ_sub]
  have h := g.cloud_band.sub g.mock_band
  exact (price_volumeZ h.lifts (fun W => g.mock_error W) h.support).mono (by rw [card_zond]; rarith)

omit g in
theorem marginal [FourierTheory] (g : Rig r 0 n ℓ p U V)
    {F : Zond → K} {Q : Y × Y} {c h : K} (e : Traces p F Q c)
    (hQ : ExactPrice 0 Q) (hc : Price 0 c) (hh : Price 0 h) :
    Price (r-170000*n)
      ((∫ᶻ W, |h + F W| • cloud n ℓ p U V W) - ∫ᶻ z, |h + pairZ Q z| • kwig U V z) := by
  have b := g.cloud_band.sub g.mock_band
  have f := g.free_trace e hQ.price hc
  have l : Lifts (fun t => |h+t|) := ((LiftsOn.const h).add .id).abs
  rw [← g.trace_test e hQ hc l, ← integralZ_sub]
  simp only [← smul_sub]
  refine (price_volumeZ (b := -(10000*n)+(r-80000*n))
    (((f.lifts .id).post l).smul b.lifts) ?_
    (fun W hn => b.support W (right_ne_zero_of_smul hn))).mono (by rw [card_zond]; rarith)
  intro W
  by_cases hw : cloud n ℓ p U V W - mock n p U V W = 0
  · rw [hw,smul_zero]; exact Price.zero
  exact ((hh.mono (by rarith [g.np])).add (f.price (b.support W hw))).abs.smul (g.mock_error W)

end Rig

section

variable [WarpTheory]

theorem arc_core {p : K → Beacon} {U : K → Screen}
    (h : ∀ t ∈ delta, Lamp r n ℓ (p t) (U t)) (a : Arc U)
    (hp : Post.Move (fun t => (p t).post) (10000*n))
    (hc : Filtered n c) :
    Arc (fun t => core ℓ (p t) c (U t)) := by
  intro W j
  have au : Arc (fun t => tile c (U t) j) := fun z =>
    (Arc.const _).mul (a z.2 j)
  exact (h 0 zero_mem_delta).warp.law.arc_blowup hp (fun t ht => (h t ht).spot_mild 0)
    j (.const c) (fun _ _ => hc.band) au (fun t ht => (h t ht).tile_band hc j) W

theorem arc_cloud [IntegrationTheory] [GenericTheory] [RotateTheory] [PhaseTheory]
    {p : K → Beacon} {U V : K → Screen}
    (g : ∀ t ∈ delta, Rig r m n ℓ (p t) (U t) (V t)) (a : Arc U) (b : Arc V)
    (hp : Post.Move (fun t => (p t).post) (10000*n)) :
    Arc (fun t => cloud n ℓ (p t) (U t) (V t)) :=
  let i := (g _ zero_mem_delta).wick_n
  let j := (g _ zero_mem_delta).veil_n
  arc_kwig (arc_core (fun t ht => (g t ht).wl) a hp i)
    (arc_core (fun t ht => (g t ht).wr) b hp j)
    (fun t ht => ((g t ht).wl.core_band i).softZ)
    (fun t ht => ((g t ht).wr.core_band j).softZ)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp.Blind
