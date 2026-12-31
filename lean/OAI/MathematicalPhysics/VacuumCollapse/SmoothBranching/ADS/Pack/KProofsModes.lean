module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.KCoreFock
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveTreeAPICoreProject

/-!
# Modes and phase space

Providers for `ModeTheory`, `TesterTheory`, `FockTheory`.

* Importing the Hermite system and ladders.
* Shell support: iterating shifted number.
* Transform and completeness.
* Finite renderer.
* Representing functionals.
* Spin charge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

noncomputable section

section
namespace Modes
open ZoomCalc Ultra Matrix
open scoped FastAdd ComplexConjugate

-- Internal lemmas: put contract inputs in scope throughout.

set_option linter.unusedSectionVars false

variable [ElemTheory] [ArcTheory] [IntegrationTheory] [GenericTheory] [KIPTheory]
  [PhaseTheory] [RotateTheory] [RawTheory] [OscAPI] [SchAPI] [BridgeTheory]
variable [Zoom] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {x y a : (ι → K) → KC} {g : Hy ((ι → ℝ) → ℂ)}
variable {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1)
variable {m n : ι → K} {j : Hy (ι → ℕ)} {p q : ℝ}

/-! ## Reading the modes

Oscillator basis at a readable occupation number immediately
gives a soft packet, since the seminorm rates are at least affine.
We return to sharpen its exact band using STFT.
-/

theorem weight (hj : ModeReads m j) :
    Reads (1 + kDeg m) (Osc.weight j) := Reads.one.add hj.deg

section
include hU

theorem spn_est (j : Hy (ι → ℕ)) (b : Budget) (k) :
    spn k (Osc.hn U j) ≲[b] Osc.weight j ^ (k + Fintype.card ι + 2) := by
  obtain ⟨C, -, h⟩ := (Osc.system_hn hU).spn_est k
  apply b.of_at (b.const C)
  exact .of_forall (fun [_] => by
    rw [abs_of_nonneg (spn_nonneg ..),
      abs_of_nonneg (pow_nonneg ((Osc.system_hn hU).pos _).le _)]
    exact h _)

theorem tame (hj : ModeReads m j) : TameRap (Osc.hn U j) :=
  ⟨.of_forall (Osc.rapid_hn hU _),
    fun k => (spn_est hU j _ k).trans ((weight hj).pow _).moderate⟩

theorem rap (hj : ModeReads m j) : RapLift (kMode U m) (Osc.hn U j) := by
  rw [kMode, dite_eq_left hj.index]
  have h := hj.index.exists_modeReads.choose_spec
  exact (tame hU h).rapLift_shadow.congr (((h.eq_iff hj).mp rfl).mono (congrArg _))

theorem soft (m) : SoftZ (kMode U m) := by
  by_cases hm : ModeIndex m
  · obtain ⟨j, hj⟩ := hm.exists_modeReads
    obtain ⟨q, hq⟩ := exists_price (1 + kDeg m)
    refine ⟨-q, (rap hU hj).band_of_spn (a := (Fintype.card ι + 2)*q) (fun k => ?_)⟩
    rw [show (Fintype.card ι + 2)*q-k*(-q) = ↑(k + Fintype.card ι + 2)*q by push_cast; ring]
    exact (spn_est hU j _ k).trans (((weight hj).pow _).price_iff.mp (hq.pow _))
  · rw [kMode_of_not U hm]
    exact .zero

theorem ip (hm : ModeIndex m) :
    kip2 (kMode U m) (kMode U n) = if m = n then 1 else 0 := by
  by_cases hn : ModeIndex n
  · obtain ⟨j, hj⟩ := hm.exists_modeReads
    obtain ⟨k, hk⟩ := hn.exists_modeReads
    have h := (rap hU hj).reads_kip2 (rap hU hk) (soft hU m) (soft hU n)
    simp only [Osc.ip_hn hU] at h
    split
    · rename_i e
      exact (h.congr (((hj.eq_iff hk).mp e).mono (fun e => ite_eq_left e))).uniq .one
    · rename_i e
      exact (h.congr ((ev_not.mpr (mt (hj.eq_iff hk).mpr e)).mono (fun e => ite_eq_right e))).uniq .zero
  · rw [kMode_of_not U hn, kip2_zero_right, ite_eq_right (fun (e : m = n) => hn (e ▸ hm))]

theorem vac : kMode U 0 = kVac := by
  have h : ModeReads (0 : ι → K) 0 := by intro; simp only [Pi.zero_apply, Nat.cast_zero]; exact .zero
  exact ((rap hU h).congr (.of_forall (Osc.hn_zero hU))).uniq rapLift_kVac

theorem number (m) : kNumber (kMode U m) = kDeg m • kMode U m := by
  by_cases hm : ModeIndex m
  · obtain ⟨j, hj⟩ := hm.exists_modeReads
    have h := rap hU hj
    exact h.kNumber.uniq ((h.smul hj.deg).congr (.of_forall (fun [_] => by
      rw [Osc.number_hn hU, ← Complex.ofReal_natCast, Complex.coe_smul])))
  · rw [kMode_of_not U hm, smul_zero]
    exact packetOp_kNumber.map_zero

end

theorem realHermite (m z : ι → K) : conj (kHermite m z) = kHermite m z := by
  by_cases hm : ModeIndex m
  · obtain ⟨j, hj⟩ := hm.exists_modeReads
    have h := (rap unitary_one hj).reads (.rep z)
    exact (h.conj.congr (.of_forall (Osc.conj_hn_one ..))).uniq h
  · rw [kHermite, kMode_of_not _ hm, Pi.zero_apply, map_zero]

/-! ## Ladders -/

theorem single (i : ι) : Reads (Pi.single i 1 : ι → K) (Pi.single i 1) := by
  intro j
  by_cases h : j = i
  · subst j; simp only [Pi.single_eq_same]; exact .one
  · simp only [Pi.single_eq_of_ne h]; exact .zero

theorem up (hj : ModeReads m j) (i : ι) :
    ModeReads (m + Pi.single i 1) (Osc.up i j) := by
  intro k
  refine ((hj k).add (single i k)).congr (.of_forall (fun [_] => ?_))
  simp [Osc.up, Pi.single_apply]

theorem down (hj : ModeReads m j) {i} (hi : m i ≠ 0) :
    ModeReads (m - Pi.single i 1) (Osc.down i j) := by
  intro k
  have h := (hj.index.nonneg i).lt_of_ne hi.symm
  refine ((hj k).sub (single i k)).congr ?_
  filter_upwards [Reads.zero.ev_lt (hj i) h] with _ h
  simp only [Osc.down, Pi.sub_apply, Pi.single_apply]
  split
  · subst k; rw [Nat.cast_sub (Nat.cast_pos.mp h), Nat.cast_one]
  · simp

section
variable (U)

theorem pos_coord (hx : PhaseBand p q x) (j : ι) :
    PhaseBand p q (fun z => z j • x z) :=
  hx.smul_of_right (LiftsOn.id.apply j) (fun _ _ ha _ => ha.apply j)

theorem band_plus (i) (hx : PhaseBand p q x) : PhaseBand p q (kCreate U i x) := by
  unfold kCreate
  simp only [div_eq_mul_inv]
  exact .sum fun _ _ => (((pos_coord hx _).sub (hx.difZ _)).const_mul _).mul_const _

theorem band_minus (i) (hx : PhaseBand p q x) : PhaseBand p q (kAnnih U i x) := by
  unfold kAnnih
  simp only [div_eq_mul_inv]
  exact .sum fun _ _ => (((pos_coord hx _).add (hx.difZ _)).const_mul _).mul_const _

theorem denominator : (K.sqrt 2 : KC) ≠ 0 := by
  simpa using (K.sqrt_pos.mpr zero_lt_two).ne'

theorem plus (i) (hg : RapLift x g) :
    RapLift (kCreate U i x) (Osc.create U i g) where
  toTameRap := hg.toTameRap.map (Osc.rapOp_create U i)
  models := by
    intro z _ t ht
    simp only [kCreate, KC.smul_def, Osc.create]
    exact .sum fun j _ => .div (.mul (.complex _)
      (.sub ((ht j).ofK.mul (hg.reads ht)) ((hg.directional (single j)).reads ht)))
        (Reads.ofNat 2).sqrt.ofK denominator

theorem minus (i) (hg : RapLift x g) :
    RapLift (kAnnih U i x) (Osc.annih U i g) where
  toTameRap := hg.toTameRap.map (Osc.rapOp_annih U i)
  models := by
    intro z _ t ht
    simp only [kAnnih, KC.smul_def, Osc.annih]
    exact .sum fun j _ => .div (.mul (.conj (.complex _))
      (.add ((ht j).ofK.mul (hg.reads ht)) ((hg.directional (single j)).reads ht)))
        (Reads.ofNat 2).sqrt.ofK denominator

theorem adj (i) (hx : SoftZ x) (hy : SoftZ y) :
    kip2 (kCreate U i x) y = kip2 x (kAnnih U i y) := by
  have hx₁ : SoftZ (kCreate U i x) := let ⟨_, h⟩ := hx; (band_plus U i h).softZ
  have hy₁ : SoftZ (kAnnih U i y) := let ⟨_, h⟩ := hy; (band_minus U i h).softZ
  have hg := hx.rapLift
  have hh := hy.rapLift
  exact (((plus U i hg).reads_kip2 hh hx₁ hy).congr
    ((hg.rapid.and hh.rapid).mono fun h => Osc.ip_create U i h.1 h.2)).uniq
      (hg.reads_kip2 (minus U i hh) hx hy₁)

end

theorem lifts_op {L : ((ι → K) → KC) → (ι → K) → KC}
    {R : ((ι → ℝ) → ℂ) → (ι → ℝ) → ℂ}
    (h : ∀ {x} {g : Hy ((ι → ℝ) → ℂ)}, RapLift x g → RapLift (L x) (R g))
    {α T : Type} [Reps α T] {s : Set α} {x : α → (ι → K) → KC}
    (hl : LiftsOn (Function.uncurry x) (s ×ˢ Set.univ))
    (hx : ∀ t ∈ s, Band p (x t)) :
    LiftsOn (Function.uncurry (fun t ↦ L (x t))) (s ×ˢ Set.univ) := by
  obtain ⟨g, hg⟩ := exists_jointRapLift hx hl
  exact ⟨fun z => R (g z.1) z.2, fun _ ht _ hz => (h (hg ht.1 hz.fst)).reads hz.snd⟩

section
include hU

theorem comm (i j) (hx : SoftZ x) :
    kAnnih U i (kCreate U j x) = kCreate U j (kAnnih U i x) + if i = j then x else 0 := by
  have hg := hx.rapLift
  refine ((minus U i (plus U j hg)).congr (hg.rapid.mono fun h => Osc.annih_create hU i j h)).uniq
    ((plus U j (minus U i hg)).add ?_)
  by_cases e : i = j
  · simp only [ite_eq_left e]; exact hg
  · simp only [ite_eq_right e]; exact .zero

theorem sum (hx : SoftZ x) :
    kNumber x = ∑ i, kCreate U i (kAnnih U i x) := by
  have hg := hx.rapLift
  funext z
  refine ((hg.kNumber.congr (hg.rapid.mono fun h => Osc.number_eq hU h)).reads (.rep z)).uniq ?_
  simp only [Finset.sum_apply]
  exact .sum fun i _ => (plus U i (minus U i hg)).reads (.rep z)

theorem raise (i m) : kCreate U i (kMode U m) =
    K.sqrt (m i + 1) • kMode U (m + Pi.single i 1) := by
  by_cases hm : ModeIndex m
  · obtain ⟨j, hj⟩ := hm.exists_modeReads
    exact ((plus U i (rap hU hj)).congr (.of_forall (fun [_] => by
      rw [Osc.create_hn hU, Complex.coe_smul]))).uniq
        ((rap hU (up hj i)).smul ((hj i).add .one).sqrt)
  · have hz : kCreate U i 0 = 0 := by funext; simp [kCreate, Pi.zero_def, difZ_const]
    rw [kMode_of_not U hm, hz]
    by_cases hn : ModeIndex (m + Pi.single i 1)
    · have h : m i + 1 = 0 := by
        by_contra h
        exact hm (by simpa using hn.down (i := i) (by simpa using h))
      rw [h, K.sqrt_zero, zero_smul]
    · rw [kMode_of_not U hn, smul_zero]

theorem lower (i m) : kAnnih U i (kMode U m) =
    K.sqrt (m i) • kMode U (m - Pi.single i 1) := by
  by_cases hm : ModeIndex m
  · obtain ⟨j, hj⟩ := hm.exists_modeReads
    refine ((minus U i (rap hU hj)).congr (.of_forall
      (fun [_] => (Osc.annih_hn hU i j).trans (Complex.coe_smul ..)))).uniq ?_
    by_cases hi : m i = 0
    · rw [hi, K.sqrt_zero, zero_smul]
      refine RapLift.zero.congr ?_
      have h0 : Reads (0 : K) (↑(0 : ℤ)) := by rw [Int.cast_zero]; exact .zero
      exact ((hj.intCast i).eq_int_iff h0 |>.mp hi).mono fun e => by
        simp [show j i = 0 by simpa using e]
    · exact (rap hU (down hj hi)).smul (hj i).sqrt
  · have hn : ¬ModeIndex (m - Pi.single i 1) := fun h => hm (by simpa using h.up i)
    rw [kMode_of_not U hm, kMode_of_not U hn, smul_zero]
    funext; simp [kAnnih, Pi.zero_def, difZ_const]

end

/-! ## Localization in phase space

For a soft packet x of number d ≥ 0, its STFT is localized to
phase space energy E(v)=|v|²/2 close to d. Precisely we have

    R(E(v)) − R(d)  has price zero,

on STFT support, with R(d) = √(1+d).

Indeed under a Weyl shift, number turns into the sum of E(v)
and an operator costing at most the size of R(E(v)) on
price-zero windows of band zero. Thus to multiply STFT
by (d−E(v)) / (R(E(v))+R(d)) we just change window.
Iterate to taste.
-/

def energy (v : (ι → K) × (ι → K)) := pairZ v v / 2
def radius (d : K) := K.sqrt (1+d)

variable {v : (ι → K) × (ι → K)} {d : K}

theorem enn (v : (ι → K) × (ι → K)) : 0 ≤ energy v := div_nonneg (pairZ_self_nonneg _) zero_le_two

theorem energy_price : Price (q+q) (energy v) ↔ Price q v := by
  conv_rhs => rw [← price_pairZ_self]
  constructor
  · intro h
    rw [← add_zero (q+q), ← div_mul_cancel₀ (pairZ v v) two_ne_zero]
    exact h.mul (.ofNat _)
  · exact fun h => h.of_le (enn _) (half_le_self (pairZ_self_nonneg _))

theorem one_le (hd : 0 ≤ d) : 1 ≤ radius d :=
  K.sqrt_one ▸ K.sqrt_mono (le_add_of_nonneg_right hd)

theorem square (hd : 0 ≤ d) : radius d ^ 2 = 1 + d :=
  K.sq_sqrt (add_nonneg zero_le_one hd)

theorem radius_price (hd : 0 ≤ d) (hq : q ≤ 0) :
    Price q (radius d) ↔ Price (q+q) d := by
  have ho : Price (q+q) (1 : K) := Price.one.mono (add_nonpos hq hq)
  constructor
  · intro h
    rw [← add_sub_cancel_left 1 d, ← square hd, sq]
    exact (h.mul h).sub ho
  · intro h
    rw [← add_self_div_two q]
    exact (ho.add h).sqrt

theorem bounded {c : K} {z : KC} (hz : z ≠ 0) (h : ∀ n : ℕ, Price p (c^n • z)) :
    Price 0 c := by
  rcases eq_or_ne c 0 with rfl|hc
  · exact .zero
  obtain ⟨r, hr⟩ := exists_exact hc
  obtain ⟨a, ha⟩ := exists_exact hz
  apply hr.price_iff.mpr
  by_contra! he
  obtain ⟨n, hn⟩ := exists_nat_gt ((a-p)/(-r))
  rw [div_lt_iff₀ (neg_pos.mpr he)] at hn
  linarith [((hr.pow n).smul ha).price_iff.mp (h n)]

theorem localize (hd : 0 ≤ d) (hx : SoftZ x) (he : kNumber x = d • x)
    (hv : kwin kVac x v ≠ 0) :
    Price 0 (radius (energy v) - radius d) := by
  obtain ⟨p, hp⟩ := exists_price (knorm2 x)
  let s := radius d + radius (energy v)
  let r := radius d - radius (energy v)
  have h₁ := one_le hd
  have h₂ := one_le (enn v)
  have hs : 0 < s := add_pos (zero_lt_one.trans_le h₁) (zero_lt_one.trans_le h₂)
  obtain ⟨q, hq⟩ := exists_exact hs.ne'
  have hrad : Price q (radius (energy v)) := hq.price.of_le (zero_le_one.trans h₂)
    (le_add_of_nonneg_left (zero_le_one.trans h₁))
  have hn : q ≤ 0 := ExactPrice.one.price_iff.mp (hrad.of_le zero_le_one h₂)
  have hc : Price q v := energy_price.mp ((radius_price (enn _) hn).mp hrad)
  have hr : s*r = d - energy v := by
    unfold s r
    rw [← sq_sub_sq, square hd, square (enn v), add_sub_add_left_eq_sub]
  rw [← neg_sub]
  apply Price.neg
  suffices ∀ n : ℕ, ∀ {y}, Band 0 y → Price 0 (knorm2 y) → Price p (r^n • kwin y x v) from
    bounded hv (fun n => this n band_kVac (by rw [knorm2_kVac]; exact .one))
  intro n
  induction n with
  | zero =>
    intro y hy h
    rw [pow_zero, one_smul, ← zero_add p]
    exact (hy.softZ.weylShift v).integrableZ.price_kip2 hx.integrableZ
      (by simpa only [hy.softZ.knorm2_weylShift]) hp
  | succ n ih =>
    intro y hy h
    let z := kNumber y + weylGen (-psJ v) y
    have hn' := (hy.price_knorm2_kNumber le_rfl h).mono (show q ≤ _ by simpa using hn)
    have hj : Price (q+0) (-psJ v) := by
      rw [add_zero]; exact (kOrth_psJ.price_iff.mpr hc).neg
    have hw := hy.price_knorm2_weylGen h hj.1 hj.2
    rw [zero_add] at hw
    have hz : Price q (knorm2 z) := hy.kNumber.integrableZ.price_knorm2_add
      (hy.weylGen _).integrableZ hn' hw
    have shift : (s*r) • kwin y x v = kwin z x v := by
      have h := (hy.softZ.weylShift v).kip2_kNumber hx
      rw [he, kip2_real_right, hy.softZ.kNumber_weylShift, weylShift_add, weylShift_real,
        kip2_add_left, kip2_real_left] at h
      rw [hr, sub_smul]
      exact sub_eq_of_eq_add h.symm
    have e : r • kwin y x v = kwin (s⁻¹ • z) x v := by
      unfold kwin at shift ⊢
      rw [weylShift_real, kip2_real_left, ← shift, mul_smul, inv_smul_smul₀ hs.ne']
    rw [pow_succ, mul_smul, e]
    apply ih (y := s⁻¹ • z) ((hy.kNumber.add (hy.weylGen _)).const_smul s⁻¹)
    rw [knorm2_smulK, ← neg_add_cancel q]
    exact hq.inv.abs.price.mul hz

include hU

theorem index (hv : kwin kVac (kMode U m) v ≠ 0) : ModeIndex m :=
  by_contra fun h => hv (by rw [kMode_of_not U h, kwin, kip2_zero_right])

theorem shell (hv : kwin kVac (kMode U m) v ≠ 0) :
    Price 0 (radius (energy v) - radius (kDeg m)) :=
  localize (index hU hv).deg_nonneg (soft hU m) (number hU m) hv

theorem match_price (hp : 0 ≤ p) (hv : kwin kVac (kMode U m) v ≠ 0) :
    Price (-p) v ↔ Price (-2*p) m := by
  have hm := index hU hv
  have h : -p ≤ 0 := neg_nonpos.mpr hp
  have hh := (shell hU hv).mono h
  rw [← energy_price, ← radius_price (enn _) h, ← hm.price_deg_iff,
    show -2*p = -p + -p by ring, ← radius_price hm.deg_nonneg h]
  exact ⟨fun hp => by simpa using hp.sub hh, fun hp => by simpa using hh.add hp⟩

theorem band (hp : 0 ≤ p) (hm : Price (-2*p) m) : Band p (kMode U m) :=
  ((soft hU m).band_iff_kwin (band_kVac.mono hp hp) kip2_kVac).mpr
    (fun _ hv => (match_price hU hp hv).mpr hm)

theorem coeff_support (hp : 0 ≤ p) (hx : Band p x) (m) (hm : kCoeff U x m ≠ 0) :
    Price (-2*p) m := by
  have h : kip2 (kwin kVac (kMode U m)) (kwin kVac x) ≠ 0 := by
    rw [softZ_kVac.kip2_kwin (soft hU m) softZ_kVac hx.softZ, kip2_kVac, one_mul]
    exact smul_ne_zero (inv_ne_zero (pow_ne_zero _ (ExactPrice.fourierScale _).ne_zero)) hm
  by_contra hn
  refine h ((integralZ_congr ?_).trans (integralZ_zero _))
  intro v _
  dsimp only
  by_cases hv : kwin kVac (kMode U m) v = 0
  · rw [hv, kip_zero_left]
  · have hw : kwin kVac x v = 0 := by_contra fun he => hn
      ((match_price hU hp hv).mp (((band_kVac.mono hp hp).kwin hx).support _ he))
    rw [hw, kip_zero_right]

/-! ## Completeness

The Hermite coefficients see every soft packet. We can even test
whether a given tame Schwartz family represents it, by just reading
all the coefficients. Indeed to know all seminorms of an error are
flat, we may test its weighted coefficients (by real completeness
and the seminorm bounds). And as the error is tame, we may restrict
these tests to readable indices.
-/

omit hU in
theorem big {J : Type} [Nonempty J] {f : J → ℝ} {c z : ℝ} (hc : 0 < c)
    (hf : ∀ j, 0 ≤ f j)
    (h : ∀ {b}, 0 ≤ b → (∀ j, f j ≤ b) → z ≤ c * b) :
    ∃ j, z ≤ (2*c)*f j := by
  by_contra! hn
  have hz : 0 < z := (mul_nonneg (by positivity) (hf _)).trans_lt (hn (Classical.ofNonempty))
  have he : z ≤ c * (z / (2*c)) := h (by positivity)
    (fun j => (le_div_iff₀' (by positivity)).mpr (hn j).le)
  rw [← div_div, mul_div_cancel₀ _ hc.ne'] at he
  exact (half_lt_self hz).not_ge he

theorem big_coeff (hg : Ev (Rapid g)) (k) :
    ∃ (n : ℕ) (j : Hy (ι → ℕ)),
      spn k g ≲[wide] Osc.weight j ^ n * ‖ip2 (Osc.hn U j) g‖ := by
  have hs := Osc.system_hn hU
  let n := k + 3*Fintype.card ι + 2
  obtain ⟨c, hc, h⟩ := hs.spn_synth_est k
  have e : Ev (∃ j, spn k g ≤ (2*c) * (Osc.weight j ^ n * ‖ip2 (Osc.hn U j) g‖)) :=
    hg.mono fun hg => big hc
      (fun _ => mul_nonneg (pow_nonneg (hs.pos _).le _) (norm_nonneg _))
      (fun hr hb => by
        rw [← Osc.synth_coeff_hn hU hg]
        exact h (hs.coeff_rapid hg) hr hb)
  obtain ⟨j, hj⟩ := ev_exists.mp e
  refine ⟨n, j, wide.of_at (wide.const (2*c)) (hj.mono (fun h => ?_))⟩
  rw [abs_of_nonneg (spn_nonneg ..),
    abs_of_nonneg (mul_nonneg (pow_nonneg (hs.pos _).le _) (norm_nonneg _))]
  exact h

theorem coeff_mod (hg : TameRap g) (n : ℕ) (j : Hy (ι → ℕ)) :
    Moderate (Osc.weight j ^ n * ‖ip2 (Osc.hn U j) g‖) := by
  have hs := Osc.system_hn hU
  obtain ⟨c, -, h⟩ := hs.coeff_est n
  exact ((Moderate.const c).mul (hg.mod _)).of_bound (.of_le
    (.of_forall (mul_nonneg (pow_nonneg (hs.pos _).le _) (norm_nonneg _)))
    (hg.rapid.mono fun hg => h hg _))

theorem coeff_flat (hg : TameRap g)
    (h : ∀ m (j : Hy (ι → ℕ)), ModeReads m j → Flat ‖ip2 (Osc.hn U j) g‖) (k) :
    Flat (spn k g) := by
  obtain ⟨n, j, hj⟩ := big_coeff hU hg.rapid k
  suffices Flat (Osc.weight j ^ n * ‖ip2 (Osc.hn U j) g‖) from this.of_bound hj
  by_contra hn
  have hb := (Budget.Bound.refl (Osc.weight j)).mul (of_not_flat hn)
  simp only [mul_one, ← mul_assoc, ← pow_succ'] at hb
  have hm := (coeff_mod hU hg (n+1) j).of_bound hb
  have hd : Moderate ↑(Osc.deg j) := hm.of_bound (.of_le
    (.of_forall (Nat.cast_nonneg _)) (.of_forall (le_add_of_nonneg_left zero_le_one)))
  obtain ⟨m, hj⟩ := exists_modeReads_iff.mpr hd
  exact hn ((h m j hj).mul_left ((weight hj).pow _).moderate)

theorem reads (hx : SoftZ x) (hg : RapLift x g) (hj : ModeReads m j) :
    Reads (kCoeff U x m) (ip2 (Osc.hn U j) g) :=
  (rap hU hj).reads_kip2 hg (soft hU _) hx

theorem rap_iff (hx : SoftZ x) (hg : TameRap g) :
    RapLift x g ↔ ∀ m (j : Hy (ι → ℕ)), ModeReads m j →
      Reads (kCoeff U x m) (ip2 (Osc.hn U j) g) := by
  refine ⟨fun h _ _ => reads hU hx h, fun h => ?_⟩
  have hs : RapLift (shadowZ (ι → K) KC g) g := hg.rapLift_shadow
  have hh := hx.rapLift
  suffices x = shadowZ (ι → K) KC g by rw [this]; exact hs
  refine (hh.eq_iff hs).mpr (coeff_flat hU (hh.toTameRap.sub hg) ?_)
  intro m j hj
  exact (((reads hU hx hh hj).flat_norm_sub_iff (h m j hj)).mpr rfl).congr
    ((hh.rapid.and hg.rapid).mono fun hh => congrArg _
      ((Osc.rapid_hn hU _).rapObs_ip2.sub hh.1 hh.2).symm)

theorem complete (hx : SoftZ x) (hy : SoftZ y) (he : kCoeff U x = kCoeff U y) : x = y :=
  hx.rapLift.uniq ((rap_iff hU hy hx.rapLift.toTameRap).mpr
    (fun _ _ hj => by rw [← he]; exact reads hU hx hx.rapLift hj))

/-! ## The transform

Synthesis is an integral over the mode grid. By Fubini and
orthonormality its coefficients are what they should be, so we
conclude inversion by completeness. And synthesis preserves bands
since they are closed under integration, so we get the exact band
correspondence.
-/

variable {α T : Type} [Reps α T] {s : Set α}

theorem lifts_mode :
    LiftsOn (Function.uncurry (kMode U)) (gridZ.set ×ˢ Set.univ) := by
  have hl : LiftsOn (Function.uncurry (fun z m => kMode U m z)) (Set.univ ×ˢ gridZ.set) :=
    liftsOn_grid_of_mode (g := fun z j => Osc.hn U j z)
      (fun _ _ _ hz _ _ hj => (rap hU hj).reads hz)
      (fun _ _ _ _ hm => by rw [kMode_of_not U hm]; rfl)
  exact hl.comp (.pair (.snd .id) (.fst .id)) (fun _ h => ⟨h.2, h.1⟩)

theorem lifts_coeff {x : α → (ι → K) → KC}
    (hl : LiftsOn (Function.uncurry x) (s ×ˢ Set.univ))
    (hx : ∀ t ∈ s, Band p (x t)) :
    LiftsOn (Function.uncurry (fun t ↦ kCoeff U (x t))) (s ×ˢ gridZ.set) := by
  obtain ⟨g, hg⟩ := exists_jointRapLift hx hl
  exact liftsOn_grid_of_mode (g := fun z j => ip2 (Osc.hn U j) (g z))
    (fun t ht _ hz _ _ hj => reads hU (hx t ht).softZ (hg ht hz) hj)
    (fun _ _ _ _ hm => kCoeff_of_not U hm _)

theorem coeff_band (hp : 0 ≤ p) (hx : Band p x) : ModeBand p (kCoeff U x) where
  valid := valid_kCoeff U x
  support := coeff_support hU hp hx
  lifts := liftsOn_kip2 (lifts_mode hU)
    (g := fun _ => x) (hx.lifts.comp (.snd .id) (Set.mapsTo_univ ..))
    (fun _ _ _ _ => hx.support _)

theorem coeff_soft (hx : SoftZ x) : ∃ p, ModeBand p (kCoeff U x) :=
  let ⟨_, h, hp⟩ := (hx.bands.and (Filter.eventually_ge_atTop 0)).exists
  ⟨_, coeff_band hU hp h⟩

omit hU in
theorem support {β : Type} {s : Set β} {f : β → (ι → K) → KC}
    (h : ∀ t ∈ s, ∀ m, f t m ≠ 0 → Price p m) :
    SupportFamilyZ f s gridZ.set := by
  obtain ⟨q, hq⟩ := exists_lt p
  refine ⟨_, (gridBoxZ (fun _ => -mon q) (fun _ => mon q)).compact_set,
    (fun _ hm => (mem_gridBoxZ_set.mp hm).1), fun t ht m hm hn => ?_⟩
  exact mem_gridBoxZ_set_pi.mpr fun i => mem_gridBoxZ_set_k.mpr
    ⟨cartInt_k.mp (cartInt_pi.mp hm i), abs_le.mp ((price_mon_all_iff.mp (h t ht m hn i) q hq).le)⟩

theorem lifts_synth {a : α → (ι → K) → KC}
    (hl : LiftsOn (Function.uncurry a) (s ×ˢ gridZ.set))
    (ha : ∀ t ∈ s, ModeBand p (a t)) :
    LiftsOn (Function.uncurry (fun t ↦ kSynth U (a t))) (s ×ˢ Set.univ) := by
  unfold Function.uncurry kSynth
  apply LiftsOn.integralZ
  · exact (hl.comp (.pair (.fst (.fst .id)) (.snd .id)) (fun _ h => ⟨h.1.1, h.2⟩)).mul
      ((lifts_mode hU).comp (.pair (.snd .id) (.snd (.fst .id))) (fun _ h => ⟨h.2, h.1.2⟩))
  · exact support fun _ ht _ h => (ha _ ht.1).support _ (left_ne_zero_of_mul h)

theorem synth (hp : 0 ≤ p) (ha : ModeBand p a) :
    Band p (kSynth U a) ∧ ∀ {x}, SoftZ x →
      kip2 x (kSynth U a) = ∫ᶻ m, a m * kip2 x (kMode U m) ∂gridZ := by
  let f (m) := a m • kMode U m
  have hl : LiftsOn (Function.uncurry f) (gridZ.set ×ˢ Set.univ) :=
    (ha.lifts.comp (.fst .id) (fun _ h => h.1)).mul (lifts_mode hU)
  have hb (m) (_ : m ∈ gridZ.set) : Band p (f m) := by
    unfold f
    by_cases hm : a m = 0
    · rw [hm, zero_smul]; exact .zero
    · exact (band hU hp (ha.support _ hm)).const_smul (a m)
  have hs : SupportFamilyZ (fun z m => f m z) Set.univ gridZ.set :=
    support fun _ _ _ h => ha.support _ (left_ne_zero_of_mul h)
  exact ⟨phaseBand_integralZ (μ := gridZ) hb hl hs, fun hx =>
    (kip2_integralZ (μ := gridZ) hx.lifts hl ((supportFamilyZ_of_phaseBand hb).uncurry hs)).trans
      (integralZ_congr fun _ _ => kip2_smul_right ..)⟩

theorem soft_synth (ha : ModeBand p a) : SoftZ (kSynth U a) :=
  (synth hU (le_max_right ..) (ha.mono (le_max_left ..))).1.softZ

theorem coeff_synth (ha : ModeBand p a) : kCoeff U (kSynth U a) = a := by
  funext m
  by_cases hm : ModeIndex m
  · rw [kCoeff, (synth hU (le_max_right ..) (ha.mono (le_max_left ..))).2 (soft hU m),
      gridZ_eq_single hm.cartInt, ip hU hm, ite_eq_left rfl, mul_one]
    intro n _ hn
    rw [ip hU hm, ite_eq_right (Ne.symm hn), mul_zero]
  · rw [kCoeff_of_not U hm]
    exact (by_contra fun he => hm (ha.valid _ (Ne.symm he)))

theorem inversion (hx : SoftZ x) : kSynth U (kCoeff U x) = x :=
  let ⟨_, h⟩ := coeff_soft hU hx
  complete hU (soft_synth hU h) hx (coeff_synth hU h)

theorem parseval (hx : SoftZ x) (hy : SoftZ y) :
    kip2 x y = ∫ᶻ m, conj (kCoeff U x m) * kCoeff U y m ∂gridZ := by
  obtain ⟨_, h⟩ := coeff_soft hU hy
  conv_lhs => rw [← inversion hU hy]
  rw [(synth hU (le_max_right ..) (h.mono (le_max_left ..))).2 hx]
  exact integralZ_congr fun _ _ => by simp only [kCoeff, kip2_conj_symm, mul_comm]

theorem arc {x : K → (ι → K) → KC} (hx : ∀ t ∈ delta, SoftZ (x t)) :
    Arc x ↔ Arc (fun t ↦ kCoeff U (x t)) := by
  refine ⟨fun h m => arc_kip2 (.const _) h (fun _ _ => (soft hU m).integrableZ)
    (fun t ht => (hx t ht).integrableZ), fun h z => ?_⟩
  suffices hs : Arc (fun t => kSynth U (kCoeff U (x t)) z) from
    hs.congr fun t ht => congrFun (inversion hU (hx t ht)) z
  refine arc_integralZ (fun m _ => (h m).mul (.const _)) (fun t ht => ?_)
  obtain ⟨_, ha⟩ := coeff_soft hU (hx t ht)
  exact ha.integrableZ.mul_right ((lifts_mode hU).comp
    (.pair .id (.const z)) (fun _ h => ⟨h, Set.mem_univ _⟩))

/-! ## Finite rendering

To synthesize a packet we may take a hyperfinite set of modes,
every one readable, containing all with nonzero coefficients.
Then the obvious real counterpart, a linear combination of real-world
Hermite modes, is a Schwartz representative. No quantitative
precision on the raw coefficients needed: only that on this set
each gives its corresponding K value.
-/

section
omit [ElemTheory] [ArcTheory] [IntegrationTheory] [GenericTheory] [KIPTheory]
  [PhaseTheory] [RotateTheory] [RawTheory] [BridgeTheory] [Zoom]

def finiteSum (U : Matrix ι ι ℂ) (s : Finset (ι → ℕ)) (b : (ι → ℕ) → ℂ) :=
  ∑ j ∈ s, b j • Osc.hn U j

theorem rapid_fin (s b) : Rapid (finiteSum U s b) :=
  rapid_sum fun _ _ => (Osc.rapid_hn hU _).smul _

theorem coeff_fin (s b j) :
    ip2 (Osc.hn U j) (finiteSum U s b) = if j ∈ s then b j else 0 := by
  rw [finiteSum, (Osc.rapid_hn hU j).rapObs_ip2.sum (fun _ _ => (Osc.rapid_hn hU _).smul _)]
  simp [ip2_smul_right, Osc.ip_hn hU]

end

theorem render {b : Hy ((ι → ℕ) → ℂ)} {s : Hy (Finset (ι → ℕ))}
    (ha : ModeBand p a)
    (h : ∀ m (j : Hy (ι → ℕ)), ModeReads m j → a m ≠ 0 → Ev (j ∈ s))
    (hs : ∀ j : Hy (ι → ℕ), Ev (j ∈ s) → Moderate ↑(Osc.deg j))
    (hb : ∀ m (j : Hy (ι → ℕ)), ModeReads m j → Ev (j ∈ s) → Reads (a m) (b j)) :
    RapLift (kSynth U a) (finiteSum U s b) := by
  have hr : Ev (Rapid (finiteSum U s b)) := .of_forall (rapid_fin hU s b)
  have ht : TameRap (finiteSum U s b) := by
    refine ⟨hr, fun k => ?_⟩
    obtain ⟨n, j, hj⟩ := big_coeff hU hr k
    simp only [coeff_fin hU] at hj
    refine Moderate.of_bound ?_ hj
    by_cases hj : Ev (j ∈ s)
    · obtain ⟨m, hm⟩ := exists_modeReads_iff.mpr (hs j hj)
      exact (((weight hm).pow n).moderate.mul (hb m j hm hj).moderate_norm).congr
        (hj.mono fun hj => by rw [ite_eq_left hj])
    · exact (Moderate.const 0).congr
        ((ev_not.mpr hj).mono fun hj => by rw [ite_eq_right hj, norm_zero, mul_zero])
  refine (rap_iff hU (soft_synth hU ha) ht).mpr (fun m j hj => ?_)
  simp only [coeff_synth hU ha, coeff_fin hU]
  by_cases he : Ev (j ∈ s)
  · exact (hb m j hj he).congr (he.mono fun he => (ite_eq_left he).symm)
  · rw [not_not.mp (mt (h m j hj) he)]
    exact Reads.zero.congr ((ev_not.mpr he).mono fun he => (ite_eq_right he).symm)

end Modes
end

section
open ZoomCalc

public theorem makeModeTheory [ElemTheory] [ArcTheory] [IntegrationTheory] [GenericTheory] [KIPTheory]
    [PhaseTheory] [RotateTheory] [RawTheory] [OscAPI] [SchAPI] [BridgeTheory] : ModeTheory where
  softZ_kMode h := Modes.soft h
  band_kMode h := Modes.band h
  shell_kMode h := Modes.shell h
  rapLift_kMode h := Modes.rap h
  kip2_kMode h := Modes.ip h
  kMode_zero h := Modes.vac h
  kNumber_kMode h := Modes.number h
  conj_kHermite := Modes.realHermite
  modeBand_kCoeff h := Modes.coeff_band h
  band_kSynth h _ _ hp ha := (Modes.synth h hp ha).1
  kSynth_kCoeff h := Modes.inversion h
  kCoeff_kSynth h := Modes.coeff_synth h
  parseval_kCoeff h := Modes.parseval h
  liftsOn_kMode h := Modes.lifts_mode h
  liftsOn_kCoeff h := Modes.lifts_coeff h
  liftsOn_kSynth h := Modes.lifts_synth h
  arc_iff_kCoeff h := Modes.arc h
  rapLift_iff_kCoeff h := Modes.rap_iff h
  rapLift_kSynth h := Modes.render h
  kCreate_kMode h := Modes.raise h
  kAnnih_kMode h := Modes.lower h
  kip2_kCreate U i := Modes.adj U i
  kAnnih_kCreate h i j := Modes.comm h i j
  kNumber_eq_sum h := Modes.sum h
  rapLift_kCreate U i := Modes.plus U i
  phaseBand_kCreate U i := Modes.band_plus U i
  liftsOn_kCreate U i := Modes.lifts_op (Modes.plus U i)
  rapLift_kAnnih U i := Modes.minus U i
  phaseBand_kAnnih U i := Modes.band_minus U i
  liftsOn_kAnnih U i := Modes.lifts_op (Modes.minus U i)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Pack.makeModeTheory

/-! ## Testers

Representing a tame complex-linear functional: on any band,
we may pair with a packet synthesized from its raw values (conjugated)
on a large enough cutoff of modes. Indeed we can represent
both the input and the tester by packets of this cutoff, thanks
to finite rendering; now this is just finite-dimensional linear
algebra in the raw world.
-/

section
namespace Modes
open ZoomCalc Ultra Matrix
open scoped FastAdd ComplexConjugate

-- Internal lemmas: put contract inputs in scope throughout.

set_option linter.unusedSectionVars false

variable [OscAPI] [SchAPI] [BridgeTheory] [ModeTheory]
variable [Zoom] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1)

-- Hyperfinite cutoff that takes in all nonzeros.

structure Cutoff (p : ℝ) (s : Hy (Finset (ι → ℕ))) : Prop where
  contains (m) (j : Hy (ι → ℕ)) :
    ModeReads m j → Price (-2*p) m → Ev (j ∈ s)
  bounded (m) (j : Hy (ι → ℕ)) :
    ModeReads m j → Ev (j ∈ s) → Price (-2*(p+1)) m
  moderate (j : Hy (ι → ℕ)) : Ev (j ∈ s) → Moderate ↑(Osc.deg j)

theorem exists_cutoff (p : ℝ) : ∃ s, Cutoff (ι := ι) p s := by
  obtain ⟨R, hR⟩ := exists_reads (mon (-2*(p+1)))
  have hf (r : ℝ) : {j : ι → ℕ | (Osc.deg j : ℝ) ≤ r}.Finite :=
    ((Osc.system_hn (unitary_one (ι := ι))).finite (1+r)).subset
      fun j hj => show 1 + (Osc.deg j : ℝ) ≤ 1+r from add_le_add le_rfl hj
  refine ⟨(hf R).toFinset, ?_, ?_, ?_⟩
  · intro m j hj hm
    have hl := price_mon_all_iff.mp (hj.index.price_deg_iff.mpr hm) (-2*(p+1)) (by linarith)
    exact (hj.deg.ev_lt hR (lt_of_abs_lt hl)).mono fun h => (hf R).mem_toFinset.mpr h.le
  · intro m j hj he
    exact hj.index.price_deg_iff.mp ((Price.mon _).of_le hj.index.deg_nonneg (hj.deg.le hR
      (he.mono fun h => (hf R).mem_toFinset.mp h)))
  · intro j he
    exact hR.moderate.of_bound (.of_le (.of_forall (Nat.cast_nonneg _))
      (he.mono fun h => (hf R).mem_toFinset.mp h))

variable {p : ℝ} {s : Hy (Finset (ι → ℕ))}
include hU

theorem cutoff_rap (hs : Cutoff p s) (hp : 0 ≤ p)
    {x : (ι → K) → KC} {g : Hy ((ι → ℝ) → ℂ)} (hx : Band p x) (hg : RapLift x g) :
    RapLift x (finiteSum U s (oscCoeff (Osc.hn U) g)) :=
  have h := modeBand_kCoeff hU hp hx
  kSynth_kCoeff hU hx.softZ ▸ rapLift_kSynth hU h
    (fun m _ hj hm => hs.contains _ _ hj (h.support m hm))
    hs.moderate (fun _ _ hj _ => reads_kCoeff hU hx.softZ hg hj)

theorem cutoff_packet (hs : Cutoff p s) (b : Hy ((ι → ℕ) → ℂ))
    (hb : ∀ m (j : Hy (ι → ℕ)), ModeReads m j → Moderate ‖b j‖) :
    ∃ y : (ι → K) → KC, SoftZ y ∧ RapLift y (finiteSum U s b) := by
  classical
  let c : Hy ((ι → ℕ) → ℂ) := fun j => if j ∈ s then b j else 0
  have h (m) : ∃ z : KC, (z ≠ 0 → ModeIndex m) ∧
      ∀ j : Hy (ι → ℕ), ModeReads m j → Reads z (c j) := by
    by_cases hm : ModeIndex m
    · obtain ⟨j, hj⟩ := hm.exists_modeReads
      have hm' : Moderate ‖c j‖ := (hb m j hj).of_bound (.of_le
        (.of_forall (norm_nonneg _))
        (.of_forall (by intro; dsimp only [c]; split <;> simp)))
      exact ⟨_, fun _ => hm, fun _ hk => hm'.reads_ofZ.congr
        (((hj.eq_iff hk).mp rfl).mono (fun e => congrArg _ e))⟩
    · exact ⟨0, fun h => (h rfl).elim, fun _ hj => (hm hj.index).elim⟩
  choose a hv hr using h
  have hl : LiftsOn (Function.uncurry (fun _ : K => a)) (Set.univ ×ˢ gridZ.set) :=
    liftsOn_grid_of_mode (g := fun _ => c) (fun _ _ _ _ => hr)
      (fun _ _ m _ => not_imp_comm.mp (hv m))
  have hm (m) (j : Hy (ι → ℕ)) (hj : ModeReads m j) (hn : a m ≠ 0) : Ev (j ∈ s) :=
    by_contra fun he => hn (((hr m j hj).congr ((ev_not.mpr he).mono
      (fun h => show c j = 0 from ite_eq_right h))).uniq .zero)
  have ha : ModeBand (p+1) a :=
    ⟨hl.comp (.pair (.const 0) .id) (fun _ h => ⟨Set.mem_univ _, h⟩), hv, fun m hn =>
      let ⟨_, hj⟩ := (hv m hn).exists_modeReads
      hs.bounded _ _ hj (hm _ _ hj hn)⟩
  exact ⟨_, softZ_kSynth hU ha, rapLift_kSynth hU ha hm hs.moderate
    (fun m j hj he => (hr m j hj).congr (he.mono fun h => ite_eq_left h))⟩

theorem finite_obs {L : ((ι → ℝ) → ℂ) → ℂ} (hL : RapObs L)
    (hi : ∀ a, Rapid a → L (Complex.I • a) = Complex.I * L a)
    (s : Finset (ι → ℕ)) (b) :
    ip2 (finiteSum U s (fun j => conj (L (Osc.hn U j)))) (finiteSum U s b)
    = L (finiteSum U s b) := by
  let g := finiteSum U s (fun j => conj (L (Osc.hn U j)))
  change ip2 g _ = _
  have hg : Rapid g := rapid_fin hU _ _
  have h (j) (_ : j ∈ s) : Rapid (b j • Osc.hn U j) := (Osc.rapid_hn hU _).smul _
  rw [finiteSum, hg.rapObs_ip2.sum h, hL.sum h]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' := Osc.rapid_hn hU j
  unfold g
  rw [ip2_smul_right, ← ip2_conj, coeff_fin hU, ite_eq_left hj, starRingEnd_self_apply,
    ← Complex.re_add_im (b j), add_mul, mul_assoc, add_smul, mul_smul,
    Complex.coe_smul, Complex.coe_smul,
    hL.add (hj'.smul _) ((hj'.smul _).smul _), hL.smul _ hj', hL.smul _ (hj'.smul _), hi _ hj']
  simp only [Complex.real_smul]

theorem tester {L : Hy (((ι → ℝ) → ℂ) → ℂ)} (hL : TameObs L)
    (hi : Ev (∀ a, Rapid a → L (Complex.I • a) = Complex.I * L a))
    (p : ℝ) :
    ∃ y : (ι → K) → KC, SoftZ y ∧
      ∀ {x} {g : Hy ((ι → ℝ) → ℂ)}, Band p x → RapLift x g → Reads (kip2 y x) (L g) := by
  let b : Hy ((ι → ℕ) → ℂ) := fun j => conj (L (Osc.hn U j))
  have hb (m) (j : Hy (ι → ℕ)) (hj : ModeReads m j) : Moderate ‖b j‖ := by
    simp only [b, Complex.norm_conj]
    exact hL.moderate (rapLift_kMode hU hj).toTameRap
  obtain ⟨s, hs⟩ := exists_cutoff (ι := ι) (max p 0)
  obtain ⟨y, hy, hry⟩ := cutoff_packet hU hs b hb
  refine ⟨y, hy, fun hx hg => ?_⟩
  have hr := cutoff_rap hU hs (le_max_right ..) (hx.mono (le_max_left ..) (le_max_left ..)) hg
  exact ((hry.reads_kip2 hr hy hx.softZ).congr
    ((hL.obs.and hi).mono fun h => finite_obs hU h.1 h.2 _ _)).of_flat_norm (hL.flat hg hr)

end Modes
end

section
open ZoomCalc

public theorem makeTesterTheory [OscAPI] [SchAPI] [BridgeTheory] [ModeTheory] : TesterTheory where
  tester h hi := by
    classical
    exact Modes.tester unitary_one h hi

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Pack.makeTesterTheory

/-! ## The charge condition

Specializing to the four-dimensional wall oscillator. Its circular
basis diagonalizes spin phases; positive-frequency packets correspond
to support on a sublattice. We obtain the charge criterion
by noting the phase change is exactly a mode multiplier. And
representatives may be projected to satisfy the charge condition:
we just check the required modes.
-/

section
namespace Charge
open ZoomCalc Ultra
open Grav (unitary_fockBasis)
open scoped FastAdd ComplexConjugate

variable [Zoom] [OscAPI] [ModeTheory]

variable {m : Sp} {x : WallOsc} {g : Hy GravOsc}

omit [OscAPI] [ModeTheory] in
theorem character {a : K} {n : Hy ℤ} (hg : RapLift x g) (ha : Reads a ↑n)
    (hc : Ev (∀ t z, g (Spin.phase t z) =
      Complex.exp (-(n : ℂ)*Complex.I*t)*g z))
    (θ z) :
    x (KSpin.phase θ z) = KC.phase (-a*θ) * x z :=
  (hg.reads ((Reads.rep θ).spinPhase (.rep z))).eq
    ((ha.neg.mul (.rep θ)).phase.mul (hg.reads (.rep z)))
    (hc.mono fun h => by
      rw [h, mul_right_comm _ Complex.I]
      push_cast
      rfl)

omit [OscAPI] [ModeTheory] in
theorem pos (hx : SoftZ x) (hg : RapLift x g) (hs : Ev (Grav.State g)) : Pos x :=
  ⟨hx, character hg (n := 4)
    (by rw [Int.cast_ofNat]; exact .ofNat _)
    (hs.mono fun h => by rw [Int.cast_ofNat]; exact h.chiral)⟩

theorem circular (m θ z) :
    kMode Grav.fockBasis m (KSpin.phase θ z) =
      KC.phase (-kCharge m * θ) * kMode Grav.fockBasis m z := by
  by_cases hm : ModeIndex m
  · obtain ⟨_, hj⟩ := hm.exists_modeReads
    exact character (rapLift_kMode unitary_fockBasis hj) hj.charge
      (.of_forall (Grav.circular_phase _)) θ z
  · rw [kMode_of_not _ hm, Pi.zero_apply, Pi.zero_apply, mul_zero]

omit [OscAPI] [ModeTheory] in
theorem character_inj {a b : K} (h : ∀ t, KC.phase (a*t) = KC.phase (b*t)) : a = b := by
  by_contra hn
  have e (t) : KC.phase ((a-b)*t) = 1 := by
    rw [sub_mul, sub_eq_add_neg, KC.phase_add, h, ← KC.phase_add, add_neg_cancel, KC.phase_zero]
  have he := e (K.pi/(a-b))
  rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hn), KC.phase_pi] at he
  exact (by norm_num : (-1 : KC) ≠ 1) he

theorem chiral_iff (hx : SoftZ x) :
    chiral x ↔ ∀ m, kCoeff Grav.fockBasis x m ≠ 0 → kCharge m = 4 := by
  let s (θ m) := KC.phase (-kCharge m * θ)
  have hs (θ) : LiftsOn (s θ) gridZ.set :=
    .phase (.mul (.neg (.sub (.sub (.add (.apply .id _) (.apply .id _))
      (.apply .id _)) (.apply .id _))) (.const _))
  have he (θ z) : x (KSpin.phase θ z) = kSymbolOp Grav.fockBasis (s θ) x z := by
    conv_lhs => rw [← kSynth_kCoeff unitary_fockBasis hx]
    refine integralZ_congr (fun _ _ => ?_)
    rw [Pi.mul_apply, circular, ← mul_assoc, mul_comm _ (s θ _)]
  constructor
  · intro h m hm
    refine neg_injective (character_inj (fun θ => mul_right_cancel₀ hm ?_))
    have hop : kSymbolOp Grav.fockBasis (s θ) x = KC.phase (-4*θ) • x :=
      funext fun z => (he θ z).symm.trans (h θ z)
    exact (kCoeff_kSymbolOp unitary_fockBasis (hs θ) hx _).symm.trans
      (by rw [hop, kCoeff_smul]; rfl)
  · intro h θ z
    exact (he θ z).trans (congrFun (kSymbolOp_eq_of_support unitary_fockBasis (hs θ) hx
      (KC.phase (-4*θ)) (fun m hm => by unfold s; rw [h m hm])) z)

variable [SchAPI]

theorem rap_iff (hx : Pos x) (hg : TameRap g) (hs : Ev (Grav.State g)) :
    RapLift x g ↔ ModelsOn (KMode.coeff x) (GMode.coeff g) Set.univ := by
  refine ⟨fun h _ _ _ => KMode.reads_coeff hx.1 h, fun h =>
    (rapLift_iff_kCoeff unitary_fockBasis hx.1 hg).mpr ?_⟩
  intro m j hj
  by_cases hm : kCharge m = 4
  · let k : KMode := ⟨m, hj.index, hm⟩
    obtain ⟨_, hi⟩ := exists_reads k
    have he := ((KMode.reads_occupation hi).eq_iff hj).mp rfl
    exact (h (Set.mem_univ k) hi).congr (he.mono fun e => by
      dsimp only
      rw [GMode.coeff_apply, GMode.fock_eq, e]; rfl)
  have hn : kCoeff Grav.fockBasis x m = 0 :=
    by_contra fun he => hm ((chiral_iff hx.1).mp hx.2 m he)
  rw [hn]
  refine Reads.zero.congr ?_
  filter_upwards [hs, ev_not.mpr (mt hj.charge_iff.mpr hm)] with _ hs he
  change (0 : ℂ) = ip2 (Grav.circular j) g
  have hr : Rapid (Grav.circular j) := Osc.rapid_hn unitary_fockBasis _
  rw [← hs.proj_eq, ← Grav.ip2_proj hr hs.rapid,
    Grav.proj_circular, ite_eq_right he]
  simp [ip2]

theorem projected (hx : Pos x) (hg : RapLift x g) : RapLift x (Grav.proj g) := by
  have ht := hg.toTameRap.map Grav.tame_proj.toRapOp
  refine (rap_iff hx ht (hg.rapid.mono Grav.state_proj)).mpr (fun _ _ _ hj => ?_)
  exact (KMode.reads_coeff hx.1 hg hj).congr
    (hg.rapid.mono fun h => congrFun (GMode.coeff_proj h).symm _)

end Charge
end

public theorem makeFockTheory [OscAPI] [ModeTheory] [SchAPI] : FockTheory where
  kCircular_phase := Charge.circular
  chiral_iff := Charge.chiral_iff
  rapLift_proj := Charge.projected
  pos_of_state := Charge.pos
  rapLift_iff_coeff := Charge.rap_iff

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Pack.makeFockTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
