module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFEdgeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFWarpWarpLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIMix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIAF
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveTrig
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear

/-!
# The small mixer box with patches

For `Mem.WarpCore`. Finite part and folding; shutter insertion
(which allows working with a spin-plane neighborhood of the centers,
not all of the phase fibers); coordinates for the infinitesimal mixer.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Edge.Spindle

set_option autoImplicit false
set_option linter.unusedSectionVars false -- uniform parameters in the internal lemmas

@[expose] public section
noncomputable section

/-!
## Pairing two shots

Parameters and notation for `WarpCore`. Working at the edge pitch
(r,m,n), with patch width cost n. We allow larger cost for the
auxiliary (ket-side) shutter; all these costs are much smaller than r.
-/

section

open Pack ZoomCalc Post Post.Warp
open scoped ComplexConjugate

variable [Zoom]

structure Dock (r m n : ℝ) (ℓ s : K) (c : Chord) : Prop where
  pitch : EdgePitch r m n ℓ s
  good : c.Good m n

abbrev extra (n : ℝ) := 10^7*n

def weight (z : Duo) : K := detSq z / 2

def charge (ℓ : K) : K := 2*K.pi/ℓ

def ket (ℓ : K) (c : Chord) : Twin := pair (c.x.ket ℓ) (c.y.ket ℓ)
def bra (ℓ : K) (c : Chord) : Twin := pair (c.x.bra ℓ) (c.y.bra ℓ)

def pay (ℓ : K) (c : Chord) (a : Twin) : KC :=
  charge ℓ^2 • kip2 (bra ℓ c) (fun z => weight z • a z)

variable {r m n : ℝ} {ℓ s : K} {c : Chord}

theorem pay_ket : pay ℓ c (ket ℓ c) = c.detMass ℓ := rfl

theorem single_band {p : ℝ} {x : Sp → KC} (h : Band p x) (i : Fin 2) :
    Band p (fun z => (Pi.single i (x z) : Hel)) := by
  refine PhaseBand.pi fun j => ?_
  rcases eq_or_ne j i with rfl|ne
  · simpa
  · simp only [Pi.single_eq_of_ne ne]
    exact PhaseBand.zero

abbrev big (r n : ℝ) := r+10000*n

namespace Dock
open scoped RealLinear
variable (g : Dock r m n ℓ s c)
include g

theorem nm : 0 ≤ m := g.pitch.nonneg

theorem le : m ≤ n := by rlinear [g.nm,g.pitch.apart]
theorem nn : 0 ≤ n := g.nm.trans g.le
theorem ne' : n ≤ extra n := by unfold extra; rlinear [g.nn]
theorem me : m ≤ extra n := g.le.trans g.ne'
theorem nr : 0 ≤ r := g.pitch.toPitch.r_pos.le
theorem room : 10^30*n < r := g.pitch.room

theorem big_nn : 0 ≤ big r n := by unfold big; rlinear [g.nn,g.nr]

theorem warp : WarpPitch r n ℓ :=
  ⟨g.pitch.toPitch.move g.nn (by rlinear [g.nn,g.room]), by rlinear [g.nn,g.room]⟩
theorem warp' : WarpPitch r (extra n) ℓ := by
  unfold extra
  exact ⟨g.pitch.toPitch.move (by rlinear [g.nn]) (by rlinear [g.nn,g.room]),
    by rlinear [g.nn,g.room]⟩

theorem small : High 0 s := g.pitch.s_upper.high (by rlinear [g.nn,g.room])

theorem x : c.x.Good m n := g.good.x
theorem y : c.y.Good m n := g.good.y

theorem switch (i j : Fin 2) : Dock r m n ℓ s (c.switch i j) :=
  ⟨g.pitch, ⟨g.x.mild,g.x.band_u,g.x.band_v,g.x.price_u,g.x.price_v⟩,
    ⟨g.y.mild,g.y.band_u,g.y.band_v,g.y.price_u,g.y.price_v⟩, g.good.frame⟩

theorem set (θ : K) : Dock r m n ℓ s (c.set θ) :=
  ⟨g.pitch, ⟨⟨g.x.mild.valid,g.x.mild.freq⟩,g.x.band_u,g.x.band_v,g.x.price_u,g.x.price_v⟩,
    g.y,g.good.frame⟩

variable [IntegrationTheory] [FourierTheory] [KIPTheory] [PolarTheory]
  [ArcTheory] [ElemTheory] [PhaseTheory] [RotateTheory] [LinChangeTheory]
variable [GenericTheory]

theorem leg_bra {d : Dyad} (h : d.Good m n) : Band (big r n) (d.bra ℓ) :=
  single_band (band_ray g.warp (h.mild.mono g.le) h.band_v _) _

theorem leg_ket {d : Dyad} (h : d.Good m n) : Band (big r n) (d.ket ℓ) :=
  single_band (band_ray g.warp (h.mild.mono g.le) h.band_u _) _

theorem bra_band : Band (big r n) (bra ℓ c) :=
  band_pair (g.leg_bra g.x) (g.leg_bra g.y)

theorem ket_band : Band (big r n) (ket ℓ c) :=
  band_pair (g.leg_ket g.x) (g.leg_ket g.y)

theorem leg_helic {d : Dyad} (h : d.Good m n) : helic (d.ket ℓ) := by
  intro θ z i
  unfold Dyad.ket vector
  rcases eq_or_ne i d.i with rfl|ne
  · rw [Pi.single_eq_same, Pi.single_eq_same]
    exact ray_phase g.warp.toPitch (h.mild.mono g.le) h.band_u ..
  · simp [Pi.single_eq_of_ne ne]

theorem ket_helic : twinHelic (ket ℓ c) :=
  twinHelic_pair (g.leg_helic g.x) (g.leg_helic g.y)

end Dock

end

/-!
## Finite-part reduction

Extract the determinant-weighted mixer term of the matrix element
(after the large-mixer and diagonal subtractions).
-/

section

open Pack ZoomCalc Post Post.Warp
open scoped ComplexConjugate

variable [Zoom]

open Set

theorem lifts_weight : Lifts weight :=
  lifts_detSq.div (.const _) (fun _ _ => two_ne_zero)

variable {r m n : ℝ} {ℓ s : K} {c : Chord}

theorem pay_sub (a b : Twin) :
    pay ℓ c (a - b) = pay ℓ c a - pay ℓ c b := by
  simp only [pay, kip2, Pi.sub_apply, smul_sub, kip_sub_right, integralZ_sub]

theorem pay_smul (t : K) (a : Twin) :
    pay ℓ c (t • a) = t • pay ℓ c a := by
  unfold pay kip2
  simp only [Pi.smul_apply, kip_real_right]
  simp only [smul_comm _ t, integralZ_smul]

def tanHalf (θ : K) : K := K.sin (θ/2) / K.cos (θ/2)

def stop (s θ : K) : K := iris (tanHalf θ / s)

def raw (s : K) (a : Twin) (θ : K) : Twin :=
  (mixCut θ / K.sin θ) • (stop s θ • mixAvg a θ - a)

theorem raw_eq (a : Twin) (θ : K) : raw s a θ =
    (mixCut θ / K.sin θ) • (mixAvg a θ - a) - wideCut s θ • mixAvg a θ := by
  unfold raw wideCut stop tanHalf
  module

theorem raw_sum (a : Twin) : mixFM a - wide_mix s a =
    fun z => ∫ᶻ θ in 0..K.pi, raw s a θ z := by
  funext z
  simp only [raw_eq, Pi.sub_apply, Pi.smul_apply, integralZ_sub]
  rfl

def priceAt (ℓ s : K) (c : Chord) (θ : K) : KC :=
  (K.sin θ)⁻¹ • (stop s θ • pay ℓ c (mixAvg (ket ℓ c) θ) - c.detMass ℓ)

theorem pay_raw (θ : K) : pay ℓ c (raw s (ket ℓ c) θ) = mixCut θ • priceAt ℓ s c θ := by
  rw [raw, pay_smul, pay_sub, pay_smul, pay_ket, priceAt, smul_smul, div_eq_mul_inv]

variable [IntegrationTheory] [FourierTheory] [KIPTheory] [PolarTheory]
  [ArcTheory] [ElemTheory] [PhaseTheory] [RotateTheory] [LinChangeTheory]
variable [GenericTheory]

namespace Dock
variable (g : Dock r m n ℓ s c)
include g

theorem pay_int {A T : Type} [Reps A T] {μ : MeasureZ A} [μ.Finite] {a : A → Twin}
    (h : LiftsOn (Function.uncurry a) (μ.set ×ˢ univ)) :
    LiftsOn (fun i => pay ℓ c (a i)) μ.set ∧
    pay ℓ c (fun z => ∫ᶻ i, a i z ∂μ) = ∫ᶻ i, pay ℓ c (a i) ∂μ := by
  let f := fun i z => kip (bra ℓ c z) (weight z • a i z)
  have l : LiftsOn (Function.uncurry f) (μ.set ×ˢ univ) :=
    (LiftsOn.id.snd.post g.bra_band.lifts).kip ((LiftsOn.id.snd.post lifts_weight).smul h)
  have d : ∀ i ∈ μ.set, ∀ z, f i z ≠ 0 → Price (-big r n) z := by
    intro i _ z hf
    refine g.bra_band.support z (fun e => hf ?_)
    simp [f, e]
  constructor
  · exact (LiftsOn.const _).smul (LiftsOn.integralZ (by rwa [volumeZ_set]) (fence _ d))
  · dsimp [f] at l d
    rw [pay, kip2]
    simp only [pay, kip2, integralZ_smul]
    rw [exchange _ l d]
    simp only [kip_real_right, kip_integralZ_right, integralZ_smul]

variable [AFTheory] [DispatchTheory]

theorem wide : Hunt.WideLaws s := DispatchTheory.wideLaws g.pitch.s_pos

theorem raw_lift {a : Twin} {p : ℝ} (ha : Band p a) :
    LiftsOn (Function.uncurry (raw s a)) ((boxZ 0 K.pi).set ×ˢ univ) := by
  rw [boxZ_set_k]
  let V := uIcc 0 K.pi
  have k : LiftPacket (fun _ => a) V :=
    LiftPacket.constFamily ha.lifts
  have l := lifts_mixFM_integrand (fun _ _ => ha) k
  have t : LiftsOn Prod.fst (V ×ˢ (univ : Set Duo)) := .fst .id
  change LiftsOn (fun z : K × Duo => raw s a z.1 z.2) _
  simp only [raw_eq, Pi.sub_apply, Pi.smul_apply]
  apply LiftsOn.sub
  · have h := l.comp (t.pair .id) (fun _ h => ⟨h.1,h.1⟩)
    exact h
  · apply LiftsOn.smul (t.post g.wide.lifts_wideCut)
    have h := lifts_mixAvg (a:=fun _ => a) (θ:=fun t => t) k .id
    exact h.mono (fun _ hz => hz.1)

theorem flat_pay :
    c.mixPart ℓ s = pay ℓ c (mixFM (ket ℓ c) - wide_mix s (ket ℓ c)) := by
  let a := ket ℓ c
  let d := fun z => afWeight 0 z • a z
  let f := fun z => weight z • mixFM a z
  have la : Lifts (d + f) :=
    (((LiftsOn.pair (.const 0) .id).post lifts_afWeight).smul g.ket_band.lifts).add
      (lifts_weight.smul (band_mixFM g.big_nn g.ket_band).lifts)
  have lw : Lifts (wide_op s a) :=
    lifts_weight.smul (g.wide.mix.band g.big_nn g.ket_band).lifts
  have x := (g.leg_bra g.x).softZ
  have y := (g.leg_bra g.y).softZ
  change charge ℓ^2 •
    (kip2 (c.x.bra ℓ) (contract (d + f) (c.y.bra ℓ)) -
      kip2 (c.x.bra ℓ) (contract (wide_op s a) (c.y.bra ℓ))) -
    charge ℓ^2 • kip2 (bra ℓ c) d = _
  rw [kip2_contract la x y, kip2_contract lw x y, kip2_add_right, pay_sub,
    add_sub_assoc, smul_add, bra, add_sub_cancel_left, smul_sub]
  rfl

theorem uncut :
    LiftsOn (fun θ => mixCut θ • priceAt ℓ s c θ) (uIcc 0 K.pi) ∧
    c.mixPart ℓ s = ∫ᶻ θ in 0..K.pi, mixCut θ • priceAt ℓ s c θ := by
  rw [g.flat_pay, raw_sum]
  simpa only [pay_raw,boxZ_set_k] using g.pay_int (g.raw_lift g.ket_band)

end Dock

end

/-!
## Folding

The cutoff switch falls away since the remaining average term is
supported at small mixing angle.
-/

section

open Pack ZoomCalc Post Post.Warp
open scoped ComplexConjugate

variable [Zoom]

open Set

theorem cut_pair (θ : K) : mixCut (K.pi-θ) = 1-mixCut θ := by
  rw [mixCut, K.cos_pi_sub,
    show 1/2 + -K.cos θ = 1 - (1/2 + K.cos θ) by ring,
    K.smoothTransition.one_sub, mixCut]

theorem iris_bound {x : K} (h : iris x ≠ 0) : Price 0 x := by
  have d : 0 < 2-x^2 := lt_of_not_ge fun ne => h (K.smoothTransition.zero_of_nonpos ne)
  have e : |x| ≤ 2 := abs_le.mpr (by constructor <;> nlinarith)
  exact (show Price 0 (2:K) from .ofNat _).of_abs_le (e.trans (le_abs_self _))

theorem early {s θ : K} (hs : s ≠ 0) (d : High 0 s)
    (hsin : K.sin θ ≠ 0) (h : stop s θ ≠ 0) :
    1/2 ≤ K.cos θ ∧ mixCut θ = 1 := by
  have c : K.cos (θ/2) ≠ 0 := by
    intro e
    have k := K.sin_two_mul (θ/2)
    rw [e, mul_zero, mul_div_cancel₀ _ two_ne_zero] at k
    exact hsin k
  have t := (iris_bound h).mul_high d
  rw [div_mul_cancel₀ _ hs, tanHalf] at t
  have k := t.mul_price (Price.cos (θ/2))
  rw [div_mul_cancel₀ _ c, add_zero, add_zero] at k
  have j := k.add k
  have l : 1/2 ≤ K.cos θ := by
    have small := abs_lt.mp (tiny_one j)
    have q := K.cos_two_mul' (θ/2)
    rw [mul_div_cancel₀ _ two_ne_zero] at q
    nlinarith
  exact ⟨l,K.smoothTransition.one_of_one_le (by linarith)⟩

abbrev half := K.pi/2

theorem half_mem : half ∈ Icc 0 K.pi := by
  unfold half
  constructor <;> linarith [K.pi_pos]

theorem half_cos {θ} (h : θ ∈ Icc 0 half) : 0 ≤ K.cos θ := by
  obtain ⟨a,b⟩ := h
  rw [← K.sin_pi_div_two_sub]
  exact K.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr b) (by linarith [K.pi_pos])

variable {r m n : ℝ} {ℓ s : K} {c : Chord}

theorem fold_cut (g : Dock r m n ℓ s c) {θ} (h : θ ∈ Icc 0 half) :
    mixCut θ • priceAt ℓ s c θ +
      mixCut (K.pi-θ) • priceAt ℓ s c (K.pi-θ) = priceAt ℓ s c θ := by
  rw [cut_pair]
  unfold priceAt
  rw [K.sin_pi_sub]
  by_cases ne : K.sin θ = 0
  · simp [ne]
  by_cases hz : stop s θ = 0
  · have h' : stop s (K.pi-θ) = 0 := by
      by_contra hh
      have k := (early g.pitch.s_pos.ne' g.small (by rwa [K.sin_pi_sub]) hh).1
      rw [K.cos_pi_sub] at k
      linarith [half_cos h]
    rw [hz,h',zero_smul,zero_smul,← add_smul,add_sub_cancel,one_smul]
  · rw [(early g.pitch.s_pos.ne' g.small ne hz).2,sub_self,zero_smul,one_smul,add_zero]

theorem clip_fold [IntegrationTheory] {f j : K → KC}
    (hf : LiftsOn f (uIcc 0 K.pi))
    (h : ∀ θ ∈ Icc 0 half, f θ + f (K.pi-θ) = j θ) :
    LiftsOn j (Icc 0 half) ∧ (∫ᶻ θ in 0..K.pi, f θ) = ∫ᶻ θ in 0..half, j θ := by
  obtain ⟨a,b⟩ := half_mem
  rw [uIcc_of_le K.pi_pos.le] at hf
  have u := hf.mono (Icc_subset_Icc le_rfl b)
  have v := hf.mono (Icc_subset_Icc a le_rfl)
  have d : -half+K.pi = half := by unfold half; ring
  constructor
  · have hm : MapsTo (fun θ => K.pi-θ) (Icc 0 half) (Icc 0 K.pi) := by
      rintro θ ⟨l,r⟩
      constructor <;> dsimp only <;> linarith
    exact (u.add (hf.comp ((LiftsOn.const _).sub .id) hm)).congr (fun θ e => h θ e)
  have k : LiftsOn f (uIcc 0 half ∪ uIcc half K.pi) := by
    rw [uIcc_of_le a,uIcc_of_le b, Icc_union_Icc_eq_Icc a b]
    exact hf
  have k' : LiftsOn (fun t => f (t+K.pi)) (Icc (-half) 0) := by
    refine v.comp (LiftsOn.id.add (.const _)) ?_
    rintro θ ⟨l,r⟩
    constructor <;> dsimp only <;> linarith
  have e := boxZ_translate (f:=f) (a:=0) (b:= -half) (t:=K.pi) (by
    rwa [d, zero_add, boxZ_set_k, uIcc_comm, uIcc_of_le b])
  rw [zero_add,d, boxZ_symm_k (a:=half) (by rwa [uIcc_of_le b])] at e
  have n := boxZ_scale (a:=0) (b:=half) (c:= -1) (f:=fun t => f (t+K.pi)) (by
    rwa [neg_one_smul,neg_one_smul, neg_zero, boxZ_set_k, uIcc_comm,
      uIcc_of_le (neg_nonpos.mpr a)])
  have one : Nat.card (Cart.Index K) = 1 := by change Nat.card Unit = 1; simp
  simp only [one, pow_one, neg_one_smul, neg_zero, e, neg_inj] at n
  rw [← boxZ_add_k k, ← n, ← integralZ_add]
  refine integralZ_congr (fun θ ht => ?_)
  rw [boxZ_set_k,uIcc_of_le a] at ht
  rw [← h θ ht, sub_eq_neg_add]

variable [IntegrationTheory] [FourierTheory] [KIPTheory] [PolarTheory]
  [ArcTheory] [ElemTheory] [PhaseTheory] [RotateTheory] [LinChangeTheory]
variable [GenericTheory]

variable [AFTheory] [DispatchTheory]

theorem Dock.finite_mix (g : Dock r m n ℓ s c) :
    LiftsOn (priceAt ℓ s c) (Icc 0 half) ∧
    c.mixPart ℓ s = ∫ᶻ θ in 0..half, priceAt ℓ s c θ := by
  rw [g.uncut.2]
  exact clip_fold g.uncut.1 (fun _ => fold_cut g)

end

/-!
## Inserting a pair of shutters

If the observable is helicity-equivariant, we can localize each
leg on the bra side of the integral. This applies in particular
to the azimuth-averaged mixer, **before** extracting its individual
azimuths.
-/

section

open Pack ZoomCalc Post Post.Warp
open scoped ComplexConjugate

variable [Zoom]

open Set

def ketRay (ℓ : K) (d : Dyad) := d.p.ray ℓ d.i d.u

def braRay (ℓ : K) (d : Dyad) := d.p.ray ℓ d.j d.v

def lid (ℓ : K) (d : Dyad) (t : K) := d.p.shot ℓ d.j t tickle d.v

def eye (ℓ : K) (d : Dyad) (t : K) := charge ℓ • lid ℓ d t

def pick (c : Chord) (a : Twin) (z : Duo) : KC := a z c.x.j c.y.j

def test (f h : Sp → KC) (a : Duo → KC) (z : Duo) : KC :=
  weight z • (conj (f z.1 * h z.2) * a z)

def prize (f h : Sp → KC) (a : Duo → KC) : KC :=
  integralZ volumeZ (test f h a)

variable {r m n : ℝ} {ℓ s : K} {c : Chord}

theorem pay_pick (a : Twin) : pay ℓ c a =
    charge ℓ^2 • prize (braRay ℓ c.x) (braRay ℓ c.y) (pick c a) := by
  unfold pay kip2 prize
  congr 1
  refine integralZ_congr (fun z _ => ?_)
  rw [kip_real_right, test, kip_pi, Finset.sum_eq_single_of_mem c.x.j (Finset.mem_univ _)]
  · rw [kip_pi, Finset.sum_eq_single_of_mem c.y.j (Finset.mem_univ _)]
    · rw [kip_kc]
      simp only [bra, pair, Dyad.bra, vector, Pi.single_eq_same]
      rfl
    · intro j _ ne
      simp [bra, pair, Dyad.bra, vector, Pi.single_eq_of_ne ne]
  · intro i _ ne
    have e : bra ℓ c z i = 0 := by
      funext j
      simp [bra, pair, Dyad.bra, vector, Pi.single_eq_of_ne ne]
    rw [e, kip_zero_left]

variable [IntegrationTheory] [FourierTheory] [KIPTheory] [PolarTheory]
  [ArcTheory] [ElemTheory] [PhaseTheory] [RotateTheory] [LinChangeTheory]
variable [GenericTheory]

variable {b : ℝ} {a : Duo → KC}

theorem test_lift {f h : Sp → KC} (lf : Lifts f) (lh : Lifts h) (la : Lifts a) :
    Lifts (test f h a) :=
  (lifts_detSq.div (.const _) (fun _ _ => two_ne_zero)).smul
    (((LiftsOn.id.fst.post lf).mul (LiftsOn.id.snd.post lh)).conj.mul la)

theorem test_price {f h : Sp → KC} (hf : Band b f) (hh : Band b h)
    (z : Duo) (ne : test f h a z ≠ 0) : Price (-b) z :=
  ⟨hf.support _ (fun e => ne (by simp [test,e])),
    hh.support _ (fun e => ne (by simp [test,e]))⟩

section
variable {f h : K → Sp → KC} {a : K → Duo → KC}

theorem prize_rotate (hf : Cargo univ b f) (hh : Cargo univ b h)
    (la : Lifts (Function.uncurry a)) :
    (∫ᶻ i, prize (f i) (h i) (a i) ∂circleZ) =
      ∫ᶻ z, ∫ᶻ i, test (f i) (h i) (a i) z ∂circleZ := by
  refine exchange (-b) ?_ (fun i _ => test_price (hf.band i trivial) (hh.band i trivial))
  have l := LiftsOn.id (U:=circleZ.set ×ˢ (univ : Set Duo))
  have lf := (hf.comp l.fst (fun _ _ => trivial)).eval l.snd.fst
  have lh := (hh.comp l.fst (fun _ _ => trivial)).eval l.snd.snd
  have w := (l.snd.post lifts_detSq).div (.const 2) (fun _ _ => two_ne_zero)
  exact w.smul ((lf.mul lh).conj.mul (la.restrict _))
end

def rot (t u : K) (z : Duo) : Duo := (KSpin.phase t z.1, KSpin.phase u z.2)

theorem turn (t u : K) : KOrth (rot t u) := by
  intro z w
  simp only [pairZ_prod, rot, kOrth_phase _ _ _]

namespace Dock
variable (g : Dock r m n ℓ s c)
include g

theorem lid_cargo {d : Dyad} (hd : d.Good m n) :
    Cargo univ (big r n) (lid ℓ d) := by
  have hp := hd.mild.mono g.le
  exact ⟨(Mast.const hp).shotL g.warp (.const (tickle_band g.nn)) (.const hd.band_v)
    (.fst .id) (.snd .id) _, fun _ _ => band_shot g.warp hp (tickle_band g.nn) hd.band_v _ _⟩

theorem eye_cargo {d : Dyad} (hd : d.Good m n) :
    Cargo univ (big r n) (eye ℓ d) :=
  ⟨(LiftsOn.const _).smul (g.lid_cargo hd).lifts,
    fun t ht => ((g.lid_cargo hd).band t ht).const_smul (charge ℓ)⟩

theorem eye_ray (d : Dyad) (x : Sp) :
    (∫ᶻ t, eye ℓ d t x ∂circleZ) = braRay ℓ d x := by
  simp only [eye, Pi.smul_apply, integralZ_smul]
  exact (unshoot g.warp ..).symm

theorem eye_turn {d : Dyad} (hd : d.Good m n) (t : K) (z : Sp) :
    eye ℓ d t (KSpin.phase t z) = KC.phase (winding d.j * t) * eye ℓ d 0 z := by
  have h := shot_phase g.warp.toPitch (hd.mild.mono g.le) hd.band_v d.j tickle t 0 z
  rw [zero_add] at h
  simp only [eye, lid, Pi.smul_apply, h, mul_smul_comm]

variable {a : Twin} (la : Lifts (pick c a)) (ha : twinHelic a)
include la ha

theorem eye_invariant (t u : K) :
    prize (eye ℓ c.x t) (eye ℓ c.y u) (pick c a) =
      prize (eye ℓ c.x 0) (eye ℓ c.y 0) (pick c a) := by
  have hf := (g.eye_cargo g.x).band t trivial
  have hh := (g.eye_cargo g.y).band u trivial
  unfold prize
  rw [← (turn t u).integralZ_comp
    ((test_lift hf.lifts hh.lifts la).integrable_volumeZ ⟨_,test_price hf hh⟩)]
  refine integralZ_congr (fun z _ => ?_)
  simp only [test, pick, weight, rot, detSq_phase]
  rw [g.eye_turn g.x, g.eye_turn g.y, ha, mul_mul_mul_comm (KC.phase _),
    ← KC.phase_add, map_mul, KC.conj_phase, mul_mul_mul_comm, ← KC.phase_add,
    neg_add_cancel, KC.phase_zero, one_mul]

theorem eye_open (u : K) :
    prize (braRay ℓ c.x) (eye ℓ c.y u) (pick c a) =
      prize (eye ℓ c.x 0) (eye ℓ c.y 0) (pick c a) := by
  have e := prize_rotate (g.eye_cargo g.x) (.const ((g.eye_cargo g.y).band u trivial))
    (a:=fun _ => pick c a) (LiftsOn.id.snd.post la)
  simp only [g.eye_invariant la ha _ u, circleZ_const] at e
  rw [e]
  refine integralZ_congr (fun z _ => ?_)
  simp only [test, map_mul]
  rw [integralZ_smul, integralZ_mul_const_c, integralZ_mul_const_c, ← conj_integralZ,
      g.eye_ray]

theorem eye_both :
    prize (braRay ℓ c.x) (braRay ℓ c.y) (pick c a) =
      prize (eye ℓ c.x 0) (eye ℓ c.y 0) (pick c a) := by
  have hf : Band (big r n) (braRay ℓ c.x) :=
    band_ray g.warp (g.x.mild.mono g.le) g.x.band_v _
  have e := prize_rotate (.const hf) (g.eye_cargo g.y)
    (a:=fun _ => pick c a) (LiftsOn.id.snd.post la)
  simp only [g.eye_open la ha, circleZ_const] at e
  rw [e]
  refine integralZ_congr (fun z _ => ?_)
  simp only [test, map_mul]
  rw [integralZ_smul, integralZ_mul_const_c, integralZ_const_mul_c, ← conj_integralZ,
      g.eye_ray]

theorem shutter : pay ℓ c a =
    charge ℓ^4 • prize (lid ℓ c.x 0) (lid ℓ c.y 0) (pick c a) := by
  rw [pay_pick, g.eye_both la ha, show charge ℓ^4 = charge ℓ^2 * (charge ℓ * charge ℓ) by ring,
    mul_smul]
  congr 1
  unfold prize
  rw [← integralZ_smul]
  refine integralZ_congr (fun z _ => ?_)
  simp only [test, eye, Pi.smul_apply, smul_mul_assoc, mul_smul_comm]
  rw [smul_smul]
  simp [KC.smul_def]
  ring

end Dock

end

/-!
## A shuttered mixer average

Including the helicity coefficient of an individual azimuth.
-/

section

open Pack ZoomCalc Post Post.Warp
open scoped ComplexConjugate

variable [Zoom]

open Set

def fermAt (i k j l : Fin 2) (R : K) (b : KC) : KC :=
  if i = j ∧ k = l then
    if j = l then 1 else KC.ofK (R^8)
  else if i = l ∧ k = j then
    if j = 0 then b^8 else conj (b^8)
  else 0

def ferm (c : Chord) := fermAt c.x.i c.y.i c.x.j c.y.j

theorem ferm_mix (θ φ : K) (i k j l : Fin 2) (A B : KC) :
    mixHel θ φ (fun x y => (Pi.single i A : Hel) x * (Pi.single k B : Hel) y) j l =
      fermAt i k j l (K.cos (θ/2)) (mixB θ φ) * (A*B) := by
  fin_cases j <;> fin_cases l <;> fin_cases i <;> fin_cases k <;>
    simp [mixHel, fermAt, KC.smul_def]

def tiltFn (ℓ : K) (c : Chord) (θ φ : K) : Duo → KC :=
  test (lid ℓ c.x 0) (lid ℓ c.y 0) (pick c (mix (ket ℓ c) θ φ))

def tilt (ℓ : K) (c : Chord) (θ φ : K) : KC :=
  charge ℓ ^ 4 • integralZ volumeZ (tiltFn ℓ c θ φ)

variable {r m n : ℝ} {ℓ s : K} {c : Chord}

theorem tilt_eq (θ φ : K) (z : Duo) :
    tiltFn ℓ c θ φ z =
      ferm c (K.cos (θ/2)) (mixB θ φ) *
      test (lid ℓ c.x 0) (lid ℓ c.y 0) (fun x =>
        ketRay ℓ c.x (mixPt θ φ x).1 * ketRay ℓ c.y (mixPt θ φ x).2) z := by
  simp only [tiltFn, test, pick, mix, ket, Dyad.ket, ketRay]
  unfold pair vector
  rw [ferm_mix, mul_smul_comm, mul_left_comm]
  rfl

theorem lift_pick {a : Twin} (ha : Lifts a) : Lifts (pick c a) :=
  (ha.apply _).apply _

variable [IntegrationTheory] [FourierTheory] [KIPTheory] [PolarTheory]
  [ArcTheory] [ElemTheory] [PhaseTheory] [RotateTheory] [LinChangeTheory]
variable [GenericTheory]

namespace Dock
variable (g : Dock r m n ℓ s c)
include g

theorem lift_tilt (θ : K) :
    Lifts (Function.uncurry (fun φ => pick c (mix (ket ℓ c) θ φ))) := by
  have b := (Mixer.Sweep.compressed false).lifts (s:=univ)
    (.constFamily g.ket_band.lifts) (.const θ) .id
  have h := (b.apply c.x.j).apply c.y.j
  exact h.mono (fun _ _ => trivial)

theorem tiltFn_int (θ φ : K) : IntegrableZ (tiltFn ℓ c θ φ) volumeZ := by
  have h := (g.lid_cargo g.x).band 0 trivial
  have k := (g.lid_cargo g.y).band 0 trivial
  have l : Lifts (pick c (mix (ket ℓ c) θ φ)) :=
    (LiftsOn.pair (.const φ) .id).post (g.lift_tilt _)
  exact (test_lift h.lifts k.lifts l).integrable_volumeZ ⟨_,test_price h k⟩

theorem tilt_zero (φ : K) : tilt ℓ c 0 φ = c.detMass ℓ := by
  have h : mix (ket ℓ c) 0 φ = ket ℓ c := (Mixer.Sweep.compressed false).zero φ (ket ℓ c)
  rw [← pay_ket,g.shutter (lift_pick g.ket_band.lifts) g.ket_helic]
  unfold tilt tiltFn
  rw [h]; rfl

theorem tilt_avg (θ : K) : pay ℓ c (mixAvg (ket ℓ c) θ) =
    ∫ᶻ φ, tilt ℓ c θ φ ∂circleZ := by
  have h := prize_rotate (.const ((g.lid_cargo g.x).band 0 trivial))
    (.const ((g.lid_cargo g.y).band 0 trivial)) (a:=fun φ => pick c (mix (ket ℓ c) θ φ))
    (g.lift_tilt θ)
  have a := g.ket_helic.avg g.ket_band.lifts θ
  rw [g.shutter (lift_pick (band_mixAvg g.ket_band θ).lifts) a]
  simp only [test, pick, integralZ_smul, integralZ_const_mul_c, ← integralZ_apply,
    ← mixAvg_circle] at h
  change _ = ∫ᶻ φ, charge ℓ^4 • prize (lid ℓ c.x 0) (lid ℓ c.y 0)
    (pick c (mix (ket ℓ c) θ φ)) ∂circleZ
  rw [integralZ_smul,h]
  rfl

end Dock
end

/-!
## Geometry at the posts

The infinitesimal mixer. At a separation root we compute its pullback
to the patch exactly. Virial phase and leading determinant weight.
-/

open Pack ZoomCalc Post Post.Warp
open scoped ComplexConjugate

variable [Zoom]

open KSpin

def base (c : Chord) : Duo := (c.x.p.Z, c.y.p.Z)

def mom (c : Chord) : Duo := (c.x.p.ζ, c.y.p.ζ)

def μ (c : Chord) : K := (2 * C c.x.p * C c.y.p)⁻¹

def coax (c : Chord) (v : Y) : KC := μ c • KC.mk (v 0) (v 1)

def N (c : Chord) (v : Y) : K := (coax c v).normSq

def sk (b : KC) : Duo →ₗ[K] Duo where
  toFun z := (spC (-conj b) z.2, spC b z.1)
  map_add' _ _ := Prod.ext (spC_add ..) (spC_add ..)
  map_smul' _ _ := Prod.ext (spC_smul ..) (spC_smul ..)

def T (c : Chord) (v : Y) := sk (coax c v)

def drift (c : Chord) (v : Y) : Duo := T c v (base c)

def kick (c : Chord) (v : Y) : Duo := T c v (mom c)

theorem adjoint (b : KC) (x y : Sp) :
    pairZ x (spC b y) = pairZ (spC (conj b) x) y := by
  rw [pairZ_spIP, pairZ_spIP, spIP_spC_right, spIP_spC_left, starRingEnd_self_apply]

theorem skew (b : KC) (x y : Duo) : pairZ x (sk b y) = -pairZ (sk b x) y := by
  simp only [pairZ_prod, sk, LinearMap.coe_mk, AddHom.coe_mk, adjoint,
    pairZ_neg_right, starRingEnd_self_apply, neg_spC, pairZ_neg_left]
  ring

theorem sk2 (b : KC) (x : Duo) : sk b (sk b x) = (-b.normSq) • x := by
  simp only [sk, LinearMap.coe_mk, AddHom.coe_mk, ← mul_spC, mul_neg, neg_mul]
  rw [mul_comm (conj b), KC.mul_conj, ← KC.ofK_neg, ofK_spC, ofK_spC]
  rfl

def flip (c : Chord) : Chord := ⟨c.y,c.x⟩
def rev (v : Y) : Y := arr2 (-v 0) (v 1)

variable (c : Chord) (v : Y)

theorem flip_coax : coax (flip c) (rev v) = -conj (coax c v) := by
  have e : μ (flip c) = μ c := by unfold μ flip; dsimp only; ring_nf
  rw [coax, coax, e]
  ext <;> simp [rev]

theorem flip_drift : (drift (flip c) (rev v)).1 = (drift c v).2 := by
  simp only [drift, T, flip_coax, sk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_neg, starRingEnd_self_apply, neg_neg]
  rfl

theorem flip_kick : (kick (flip c) (rev v)).1 = (kick c v).2 := by
  simp only [kick, T, flip_coax, sk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_neg, starRingEnd_self_apply, neg_neg]
  rfl

def cs : K := K.cos (c.θ/2)
def sn : K := K.sin (c.θ/2)

theorem flip_θ : (flip c).θ = -c.θ := by simp [Chord.θ, flip]
theorem flip_cs : cs (flip c) = cs c := by rw [cs, flip_θ, neg_div, K.cos_neg, cs]
theorem flip_sn : sn (flip c) = -sn c := by rw [sn, flip_θ, neg_div, K.sin_neg, sn]

theorem sep : c.sep = (c.x.p.L.β+c.y.p.L.β)*sn c - (c.x.p.L.τ-c.y.p.L.τ)*cs c := rfl
theorem slope : c.slope = (c.x.p.L.β+c.y.p.L.β)*cs c + (c.x.p.L.τ-c.y.p.L.τ)*sn c := rfl

theorem flip_sep : (flip c).sep = -c.sep := by
  rw [sep,sep,flip_sn,flip_cs]; dsimp only [flip]; ring

theorem flip_slope : (flip c).slope = c.slope := by
  rw [slope,slope,flip_sn,flip_cs]; dsimp only [flip]; ring

def twirl (p : Post) (v : Y) := arr2 (p.L.σ * v 0) (v 1)

def sway (w : Y) (a b h f : K) : PatchPS := ((f,0,b • w),(0,-h,(-a) • w))

/-- Proposed displacement in first slot. Swap to get other slot. -/
def offset : PatchPS := sway (twirl c.x.p v) c.posX c.freqX
  (v 0 * c.slope/2) (v 1 * cs c / (2*c.x.p.f))

variable {r m n : ℝ} {ℓ s : K} {c}
namespace Dock
variable (g : Dock r m n ℓ s c)
include g

theorem other : Dock r m n ℓ s (flip c) := ⟨g.pitch,g.y,g.x,g.good.frame.symm⟩

theorem convert_frame (x : Sp) :
    axes c.x.p x = spin (KS3.az (-c.θ)) (axes c.y.p x) := by
  rw [axes_eq,axes_eq,← spin_mul]
  unfold frame
  rw [g.good.frame, mul_inv_rev, mul_inv_rev, ← mul_assoc, ← KS3.az_neg, ← KS3.az_neg,
    ← KS3.az_add, show -c.θ + -c.y.p.α = -c.x.p.α by unfold Chord.θ; ring]

theorem second_Z :
    axes c.x.p c.y.p.Z = arr4 (cs c * (2*C c.y.p)) (-sn c * (2*C c.y.p)) 0 0 := by
  rw [g.convert_frame, axes_Z, Warp.turn]
  simp [cs, sn, neg_div]

theorem second_ζ :
    axes c.x.p c.y.p.ζ =
      arr4 ((cs c*c.y.p.L.τ+sn c*c.y.p.L.β)*C c.y.p)
           ((-sn c*c.y.p.L.τ+cs c*c.y.p.L.β)*C c.y.p) 0 0 := by
  rw [g.convert_frame, axes_ζ, Warp.turn]
  simp [cs, sn, neg_div]
  ring_nf

omit g in
theorem axes_spC (p : Post) (z : KC) (x : Sp) :
    axes p (spC z x) = spC z (axes p x) := spin_spC ..

theorem cast_vec (a b : K) :
    spC (-conj (coax c v)) (arr4 (a*C c.y.p) (b*C c.y.p) 0 0) =
      let d := 2*C c.x.p
      arr4 (-(v 0)*a/d) (-(v 0)*b/d) (v 1*a/d) (v 1*b/d) := by
  simp [spC, coax, asReal, asSpin, μ]
  congr 1 <;> field_simp [C_ne g.y.mild,C_ne g.x.mild]

theorem axes_kick :
    axes c.x.p (kick c v).1 =
      let a := cs c*c.y.p.L.τ+sn c*c.y.p.L.β
      let b := -sn c*c.y.p.L.τ+cs c*c.y.p.L.β
      let d := 2*C c.x.p
      arr4 (-(v 0)*a/d) (-(v 0)*b/d) (v 1*a/d) (v 1*b/d) := by
  change axes _ (spC _ c.y.p.ζ) = _
  rw [axes_spC,g.second_ζ,g.cast_vec]

theorem axes_drift :
    axes c.x.p (drift c v).1 =
      let d := C c.x.p
      arr4 (-(v 0)*cs c/d) (v 0*sn c/d) (v 1*cs c/d) (-(v 1)*sn c/d) := by
  change axes _ (spC _ c.y.p.Z) = _
  rw [axes_spC,g.second_Z, ← mul_assoc, ← mul_assoc, g.cast_vec]
  dsimp only
  ring_nf

theorem action_x :
    pairZ c.x.p.ζ (drift c v).1 = v 0 * (-c.x.p.L.τ * cs c + c.x.p.L.β * sn c) := by
  rw [pair_axes c.x.p, axes_ζ, g.axes_drift]
  simp
  field_simp [C_ne g.x.mild]

theorem action : pairZ (mom c) (drift c v) = c.sep * v 0 := by
  have y := g.other.action_x (rev v)
  rw [flip_drift, flip_cs, flip_sn] at y
  simp only [flip, rev] at y
  rw [pairZ_prod]
  simp only [mom, g.action_x, y, sep]
  simp
  ring

theorem det :
    spdet c.x.p.Z c.y.p.Z = KC.ofK (-4 * C c.x.p * C c.y.p * sn c) := by
  rw [← spdet_spin (frame c.x.p)⁻¹, ← axes_eq, ← axes_eq, axes_Z, g.second_Z]
  ext <;> simp [spdet, asSpin]
  ring

theorem weight_eq : weight (base c) = c.wt := by
  simp only [weight, detSq, base, g.det, KC.normSq_ofK]
  have h := K.cos_two_mul' (c.θ/2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h
  rw [Chord.wt, Chord.ff, ← C_sq g.x.mild, ← C_sq g.y.mild, h, ← sn]
  ring

omit g in
theorem x_launch (p : Post) (w : Y) (a b h f : K) :
    axes p (p.launch (sway w a b h f)).1 =
      arr4 ((-a*w 0-p.L.σ*h)/R p/C p) (-(C p*p.L.σ*b*w 0))
        (2*C p*f) (C p*b*w 1) := by
  simp [sway,launch,axes_point,R]
  ring_nf

omit g in
theorem p_launch (p : Post) (w : Y) (a b h f : K) :
    (p.launch (sway w a b h f)).2 =
      p.L.graph (p.launch (sway w a b h f)).1 +
        p.axis (-(R p*(b*w 0)*C p)) (-(p.L.σ*(-a*w 0))/C p)
          ((0+2*p.g*(b*w 1))/(2*C p)) ((-a*w 1)/C p) := rfl

theorem sig_sq : c.x.p.L.σ^2 = 1 := by
  rw [Line.σ, div_pow, sq_abs, div_self (pow_ne_zero _ g.x.mild.valid.radius.ne_zero)]

theorem pos_launch : (c.x.p.launch (offset c v)).1 = (drift c v).1 := by
  apply (axes c.x.p).injective
  rw [offset, x_launch, g.axes_drift]
  simp [twirl, Chord.freqX, Chord.posX, cs,sn, ← C_sq g.x.mild]
  have nc := C_ne g.x.mild
  congr 1
  · rw [g.x.mild.valid.σ_eq, ← R]
    field_simp [R_ne g.x.mild,g.x.mild.valid.radius.ne_zero]
    ring
  all_goals field_simp
  · rw [g.sig_sq]; ring

theorem kick_pred :
    axes c.x.p (c.x.p.launch (offset c v)).2 =
      axes c.x.p (c.x.p.L.graph (drift c v).1) +
        arr4 (v 0*c.x.p.L.β*sn c/C c.x.p) (v 0*c.posX/C c.x.p)
          (-(v 1)*c.x.p.L.β*sn c/C c.x.p) (-(v 1)*c.posX/C c.x.p) := by
  rw [offset,p_launch, ← offset, g.pos_launch,map_add,axes_axis]
  congr 1
  have nc := C_ne g.x.mild
  rw [Chord.freqX, ← sn]
  simp [twirl, Post.g, ← C_sq g.x.mild]
  congr 1
  · rw [Line.σ, ← R]
    field_simp [R_ne g.x.mild]
  all_goals field_simp
  rw [g.sig_sq, one_mul]

theorem kick_launch (h : c.sep = 0) :
    (c.x.p.launch (offset c v)).2 = (kick c v).1 := by
  rw [sep] at h
  have a : cs c*c.y.p.L.τ+sn c*c.y.p.L.β = cs c*c.x.p.L.τ-sn c*c.x.p.L.β := by
    linear_combination h
  have b : -sn c*c.y.p.L.τ+cs c*c.y.p.L.β =
      c.slope - sn c*c.x.p.L.τ - cs c*c.x.p.L.β := by rw [slope]; ring
  apply (axes c.x.p).injective
  rw [g.kick_pred, axes_graph, g.axes_drift, g.axes_kick, a,b,Chord.posX, ← cs]
  ext i
  fin_cases i <;> simp [J] <;> ring

theorem launch_offset (h : c.sep = 0) :
    c.x.p.launch (offset c v) = ((drift c v).1,(kick c v).1) :=
  Prod.ext (g.pos_launch v) (g.kick_launch v h)

end Dock

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Edge.Spindle
