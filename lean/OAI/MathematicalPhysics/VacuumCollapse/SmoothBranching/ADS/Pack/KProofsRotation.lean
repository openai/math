module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.KCoreFock
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.KCoreVolumeRead

/-!
# The oscillator calculus

Providers for `RotateTheory`, `RawTheory`.

* Reading vacuum and Wigner. This lets us start from the vacuum
  identities (Gaussian integrals).
* Number and covariance under Weyl shifts.
* Building the unitary rotation over K, including compatibility
  with arcs and differentiation.
* Time generator: it suffices to check against coherent packets.
* Reading rotations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

noncomputable section
section
namespace Rotate

open ZoomCalc Ultra MeasureTheory
open scoped FastAdd ComplexConjugate

variable [Zoom]
variable [ElemTheory] [ArcTheory] [IntegrationTheory] [GenericTheory]
  [FourierTheory] [KIPTheory] [BridgeTheory] [SchAPI] [PhaseTheory]

-- Internal lemmas: put contract inputs in scope throughout.

set_option linter.unusedSectionVars false

/-! ## Reading real transforms -/

section Raw
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R] [RepsCart A R]
  [MeasureSpace R] [BorelSpace R] [Cartesian R] [CartesianVol R] [AlignedCart A R]
variable {x y : A → KC} {g h : Hy (R → ℂ)}

theorem rap_shift {v} {Z : Hy (R × R)} (hg : RapLift x g) (hz : Reads v Z) :
    RapLift (weylShift v x) (disp Z g) where
  rapid := hg.rapid.mono fun h => h.disp _
  mod n := by
    obtain ⟨C, -, b⟩ := spn_disp_est R n
    have hm : Moderate ((1 + ‖Z‖) ^ (2*n)) := by
      simpa only [Moderate, one_pow] using ((Moderate.const 1).add hz.moderate_norm).pow (2*n)
    exact (((Moderate.const C).mul hm).mul (hg.mod n)).of_bound (.of_le
      (.of_forall (spn_nonneg ..)) (hg.rapid.mono fun h => b _ h))
  models := by
    intro q _ t ht
    simp only [weylShift, disp, smul_eq_mul, mul_comm Complex.I, one_div]
    exact (reads_pairing hz.snd
      (ht.sub (((Reads.ofNat 2).inv two_ne_zero).smul hz.fst))).phase.mul
        (hg.reads (ht.sub hz.fst))

theorem rap_kwin (hg : RapLift x g) (hh : RapLift y h) (hx : SoftZ x) (hy : SoftZ y) :
    RapLift (kwin x y) (stft g h) where
  rapid := (hg.rapid.and hh.rapid).mono fun h => h.1.stft h.2
  mod n := by
    obtain ⟨C, -, b⟩ := spn_stft_est R n
    exact (((Moderate.const C).mul (hg.mod _)).mul (hh.mod _)).of_bound (.of_le
      (.of_forall (spn_nonneg ..)) ((hg.rapid.and hh.rapid).mono fun h => b h.1 h.2))
  models := fun _ _ _ hz => (rap_shift hg hz).reads_kip2 hh (hx.weylShift _) hy

theorem rap_reflect (hg : RapLift x g) : RapLift (fun q => x (-q)) (fun t => g (-t)) where
  rapid := hg.rapid.mono fun h => h.reflect
  mod n := (hg.mod n).congr (hg.rapid.mono fun h => (h.spn_reflect _).symm)
  models := fun _ _ _ ht => hg.reads ht.neg

theorem dim : Module.finrank ℝ R = Nat.card (Cart.Index A) := by
  let := Fintype.ofFinite (Cart.Index A)
  rw [(RepsCart.coord (A := A)).finrank_eq, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

theorem rap_kwig (hg : RapLift x g) (hh : RapLift y h) (hx : SoftZ x) (hy : SoftZ y) :
    RapLift (kwig x y) (wigner g h) where
  rapid := (hg.rapid.and hh.rapid).mono fun h => h.1.wigner h.2
  mod n := by
    obtain ⟨C, -, b⟩ := spn_wigner_est R n
    exact (((Moderate.const C).mul (hg.mod _)).mul (hh.mod _)).of_bound (.of_le
      (.of_forall (spn_nonneg ..)) ((hg.rapid.and hh.rapid).mono fun h => b h.1 h.2))
  models := by
    intro v _ Z hz
    rw [hx.kwig_eq_kwin hy, fourierScale_sq, ← mul_pow, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ two_ne_zero, one_mul]
    refine ((((Reads.real Real.pi).inv K.pi_ne_zero).pow _).smul
      ((rap_kwin (rap_reflect hh) hg hy.reflect hx).reads ((Reads.ofNat 2).smul hz))).congr ?_
    refine .of_forall (fun [_] => ?_)
    change _ = wigner g h Z
    rw [← wigner_conj, wigner_eq, dim (A := A), map_mul, map_pow, map_inv₀, Complex.conj_ofReal,
      ip2_conj, Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_inv]
    rfl

theorem rap_vac : RapLift (kVac : A → KC) (fun [_] => (oscVac : R → ℂ)) where
  rapid := .of_forall rapid_oscVac
  mod _ := .const _
  models := by
    intro q _ t ht
    have hp := K.sqrt_pos.mpr (K.sqrt_pos.mpr K.pi_pos)
    have he := ((reads_pairing ht ht).neg.div (.ofNat 2) two_ne_zero).exp
      (.of_nonpos <| div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos_of_nonneg (pairZ_self_nonneg q)) zero_le_two)
    refine (((((Reads.real Real.pi).sqrt.sqrt.inv hp.ne').pow _).mul he).ofK).congr ?_
    exact .of_forall (fun [_] => by simp [oscVac, dim (A := A)])

end Raw

structure Vacuum (A : Type) {R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] : Prop where
  band : Band 0 (kVac : A → KC)
  price : Price 0 (kVac : A → KC)
  dif (q t : A) : difZ kVac q t = -(pairZ q t) • kVac q
  ip : kip2 (kVac : A → KC) kVac = 1
  fft : fourierZ (kVac : A → KC) = kVac
  win (v : A × A) : kwin kVac kVac v = K.exp (-pairZ v v / 4)
  wig (v : A × A) :
    kwig kVac kVac v = (K.pi⁻¹ ^ Nat.card (Cart.Index A) * K.exp (-pairZ v v) : K)

section
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R] [RepsCart A R]
  [MeasureSpace R] [BorelSpace R] [Cartesian R] [CartesianVol R] [AlignedCart A R]

theorem vacuum_aligned : Vacuum A := by
  have h := rap_vac (A := A)
  have hb : Band 0 (kVac : A → KC) :=
    h.band_of_spn (a := 0) (fun n => by simp only [mul_zero, sub_zero, stepR_zero]; exact .const _)
  have hs := hb.softZ
  refine ⟨hb, h.price_iff.mpr (by simp only [stepR_zero]; exact .const _), ?_, ?_, ?_, ?_, ?_⟩
  · intro q t
    rw [pairZ_comm]
    exact ((h.directional (.rep t)).reads (.rep q)).uniq <|
      ((reads_pairing (.rep t) (.rep q)).neg.smul (h.reads (.rep q))).congr
        (.of_forall fun [_] => by simp [fderiv_oscVac, Complex.real_smul])
  · exact ((h.reads_kip2 h hs hs).congr (.of_forall ip2_oscVac)).uniq .one
  · exact ((h.rapLift_sft hs).congr (.of_forall SFT_oscVac)).uniq h
  · intro v
    exact ((rap_kwin h h hs hs).reads (.rep v)).uniq <|
      (((reads_pairing (.rep v) (.rep v)).neg.div (.ofNat 4) (by norm_num)).exp
        (.of_nonpos <| div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos_of_nonneg (pairZ_self_nonneg _)) (by positivity))).ofK.congr
        (.of_forall fun [_] => by simp [stft_oscVac])
  · intro v
    exact ((rap_kwig h h hs hs).reads (.rep v)).uniq <|
      (((Reads.pi_const.inv K.pi_ne_zero).pow _).mul
        ((reads_pairing (.rep v) (.rep v)).neg.exp
          (.of_nonpos <| neg_nonpos_of_nonneg (pairZ_self_nonneg _)))).ofK.congr
        (.of_forall fun [_] => by simp [wigner_oscVac, dim (A := A)])

end

section Symbolic

variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem vac : Vacuum A := by
  -- No extra assumption in using the aligned setting.
  let := Fintype.ofFinite (Cart.Index A)
  let e : R ≃ₗ[ℝ] (Cart.Index A → ℝ) := RepsCart.coord (A := A)
  let := NormedAddCommGroup.induced R _ e e.injective
  let := NormedSpace.induced ℝ R _ e
  have : FiniteDimensional ℝ R := FiniteDimensional.of_injective e.toLinearMap e.injective
  let f := e.toContinuousLinearEquiv
  let : Cartesian R := ⟨_, f, _, fun _ _ => rfl⟩
  have : AlignedCart A R := ⟨.refl _, fun _ _ => rfl⟩
  let := borel R
  let : MeasureSpace R := ⟨Measure.map f.symm volume⟩
  have : BorelSpace R := ⟨rfl⟩
  have : CartesianVol R := ⟨f.continuous.measurable, by
    change Measure.map f (Measure.map f.symm volume) = volume
    rw [Measure.map_map f.continuous.measurable f.symm.continuous.measurable,
      f.self_comp_symm, Measure.map_id]⟩
  exact vacuum_aligned

theorem softVac : SoftZ (kVac : A → KC) := vac.band.softZ

/-! ## Number

The identity `number_eq` expresses twice number + dimension as the
sum of squares of Weyl generators. It gives symmetry, band
preservation, and the number price by duality in a band. Moreover
the conjugation law for number under Weyl shifts follows by
completing the square.
-/

variable {x y : A → KC} {p r a : ℝ}

theorem square [Fintype (Cart.Index A)] (q : A) :
    ∑ i, (Cart.coord q i)^2 = pairZ q q := by
  simpa only [map_sum, map_smul, pairZLinear_apply, pairZ_unit_right, smul_eq_mul, sq]
    using congrArg (pairZLinear q) (Cart.sum_coord q)

def second (v : A × A) (x : A → KC) := weylGen v (weylGen v x)

theorem halves [Fintype (Cart.Index A)] (f : A × A → KC) :
    ∑ᶠ i, f (Cart.unit i) = ∑ i, f (Cart.unit i, 0) + ∑ i, f (0, Cart.unit i) := by
  have hl (i) : (Cart.unit (Sum.inl i) : A × A) = (Cart.unit i, 0) := by
    apply pairZ_left_ext; intro q
    rw [pairZ_unit_left, pairZ_prod, pairZ_zero_left, add_zero, pairZ_unit_left]; rfl
  have hr (i) : (Cart.unit (Sum.inr i) : A × A) = (0, Cart.unit i) := by
    apply pairZ_left_ext; intro q
    rw [pairZ_unit_left, pairZ_prod, pairZ_zero_left, zero_add, pairZ_unit_left]; rfl
  change ∑ᶠ i : Cart.Index A ⊕ Cart.Index A, f (Cart.unit i) = _
  rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
  simp only [hl, hr]

theorem number_eq (hx : SoftZ x) :
    kNumber x = (1/2 : K) • ((∑ᶠ i, second (Cart.unit i) x) -
                              (Nat.card (Cart.Index A) : K) • x) := by
  let := Fintype.ofFinite (Cart.Index A)
  let := Fintype.ofFinite (Cart.Index (A × A))
  funext q
  have hl (t) : second (t, 0) x q = -difZ (fun r ↦ difZ x r t) q t := by
    simp only [second, weylGen_momentum]
    rw [(HolAt.const (-KC.I)).difZ_smul' ((hx.difZ t).holAt _), difZ_const, zero_smul, zero_add,
      ← mul_smul, neg_mul_neg, KC.I_mul_I, neg_one_smul]
  have hr (i) : second (0, Cart.unit i) x q = (Cart.coord q i)^2 • x q := by
    rw [← neg_neg (Cart.unit i)]
    simp only [second, weylGen_position]
    rw [← mul_smul, pairZ_neg_left, neg_mul_neg, pairZ_unit_left, sq]
  rw [kNumber, Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, finsum_eq_sum_of_fintype
    (f := fun i => second (Cart.unit i) x), Finset.sum_apply,
    ← finsum_eq_sum_of_fintype, halves (fun v => second v x q)]
  simp only [hl, hr, ← Finset.sum_smul, square, Finset.sum_neg_distrib,
    finsum_eq_sum_of_fintype, sub_smul]
  congr 1
  abel

include R

theorem number_vac : kNumber (kVac : A → KC) = 0 := by
  classical
  let := Fintype.ofFinite (Cart.Index A)
  funext q
  have d (i) (r : A) : difZ kVac r (Cart.unit i) = -(Cart.coord r i) • kVac r := by
    rw [vac.dif, pairZ_unit_right]
  have e (i) : difZ (fun r => difZ kVac r (Cart.unit i)) q (Cart.unit i) =
      ((Cart.coord q i)^2 - 1) • kVac q := by
    have h : HasDifZ (fun r => Cart.coord r i) q (Cart.unit i) 1 := by
      simpa only [pairZLinear_apply, pairZ_unit_left, Cart.coord_unit, Pi.single_eq_same]
        using (HasDifZ.id (x := q) (v := Cart.unit i)).linear (pairZLinear (Cart.unit i))
    simp only [d]
    rw [(h.neg.smul ((softVac.holAt _).hasDifZ _)).difZ, d,
      ← mul_smul, neg_mul_neg, ← add_smul, sq, sub_eq_neg_add]
  simp only [kNumber, e, finsum_eq_sum_of_fintype, ← Finset.sum_smul,
    Finset.sum_sub_distrib, square, Finset.sum_const, Finset.card_univ, nsmul_one,
    Nat.card_eq_fintype_card, sub_self, smul_zero, Pi.zero_apply]

theorem band_number (hx : PhaseBand p r x) : PhaseBand p r (kNumber x) := by
  let := Fintype.ofFinite (Cart.Index (A × A))
  rw [number_eq hx.softZ, finsum_eq_sum_of_fintype, Finset.sum_fn]
  exact ((PhaseBand.sum (fun _ _ => (hx.weylGen _).weylGen _)).sub
    (hx.const_smul (_ : K))).const_smul (_ : K)

theorem soft_number (hx : SoftZ x) : SoftZ (kNumber x) :=
  let ⟨_, h⟩ := hx
  (band_number h).softZ

theorem ip_number (hx : SoftZ x) (hy : SoftZ y) :
    kip2 (kNumber x) y = kip2 x (kNumber y) := by
  let := Fintype.ofFinite (Cart.Index (A × A))
  rw [number_eq hx, number_eq hy]
  simp only [finsum_eq_sum_of_fintype, kip2_real_left, kip2_real_right, kip2_sub_left,
    kip2_sub_right, kip2_sum_left, kip2_sum_right, second,
    (hx.weylGen _).kip2_weylGen hy _, hx.kip2_weylGen (hy.weylGen _) _]

theorem price_number (hx : Band p x) (hp : 0 ≤ p) (ha : Price a (knorm2 x)) :
    Price (a-2*p) (knorm2 (kNumber x)) := by
  let := Fintype.ofFinite (Cart.Index (A × A))
  apply (band_number hx).price_knorm2_iff.mpr
  intro y hy h
  rw [number_eq hx.softZ, finsum_eq_sum_of_fintype, kip2_real_right, kip2_sub_right,
    kip2_sum_right, kip2_real_right, ← zero_add (a - _)]
  have hc : Price 0 (1/2 : K) := Price.one.of_le (by norm_num) (by norm_num)
  apply hc.smul
  refine Price.sub (.sum fun i _ => ?_)
    (((Price.natCast _).smul (hx.price_knorm2_iff.mp ha y hy h)).mono (by linarith))
  have hv : Price (-p+p) (Cart.unit i) := by rw [neg_add_cancel]; exact Cart.price_unit _
  rw [show a - 2*p = a + -p + -p by ring]
  exact ((hx.weylGen _).weylGen _).price_knorm2_iff.mp
    ((hx.weylGen _).price_knorm2_weylGen (hx.price_knorm2_weylGen ha hv.1 hv.2) hv.1 hv.2) y hy h

theorem lifts_number {α U : Type} [Reps α U] {s : Set α} {x : α → A → KC}
    (hl : LiftsOn (Function.uncurry x) (s ×ˢ Set.univ))
    (hx : ∀ t ∈ s, Band p (x t)) :
    LiftsOn (Function.uncurry (fun t => kNumber (x t))) (s ×ˢ Set.univ) := by
  let := Fintype.ofFinite (Cart.Index A)
  unfold Function.uncurry kNumber
  simp only [finsum_eq_sum_of_fintype]
  refine .smul (.const _) (.sub (.smul
    (.sub (.pairZ (.snd .id) (.snd .id)) (.const _)) hl) (.sum fun i _ => ?_))
  let e : R ≃ₗ[ℝ] (Cart.Index A → ℝ) := RepsCart.coord (A := A)
  let := NormedAddCommGroup.induced R _ e e.injective
  let := NormedSpace.induced ℝ R _ e
  obtain ⟨g, hg⟩ := exists_jointRapLift hx hl
  obtain ⟨w, hw⟩ := exists_reads (Cart.unit i)
  exact ⟨fun z => fderiv ℝ (fun r => fderiv ℝ (g z.1) r w) z.2 w,
    fun _ h _ hz => (((hg h.1 hz.fst).directional hw).directional hw).reads hz.snd⟩

def gen (hx : SoftZ x) : A × A →ₗ[K] (A → KC) where
  toFun v := weylGen v x
  map_add' := hx.weylGen_add_left
  map_smul' := hx.weylGen_smul_left

theorem gen_apply (hx : SoftZ x) (v) : gen hx v = weylGen v x := rfl

theorem second_shift (hx : SoftZ x) (v w : A × A) :
    second w (weylShift v x) = weylShift v (second w x +
      (2 : K) • (psPair w v • weylGen w x) + (psPair w v)^2 • x) := by
  have hs : SoftZ (psPair w v • weylShift v x) := (hx.weylShift v).const_smul (psPair w v)
  rw [second, hx.weylGen_weylShift,
    ((hx.weylGen w).weylShift v).weylGen_add hs,
    (hx.weylShift v).weylGen_real, hx.weylGen_weylShift, (hx.weylGen w).weylGen_weylShift]
  rw [two_smul, weylShift_add, weylShift_add, weylShift_add,
    weylShift_real, weylShift_real, second, sq, mul_smul, smul_add]
  abel

theorem number_shift (hx : SoftZ x) (v : A × A) :
    kNumber (weylShift v x) = weylShift v
      (kNumber x + weylGen (-psJ v) x + (pairZ v v / 2) • x) := by
  let := Fintype.ofFinite (Cart.Index (A × A))
  have hc (i) : psPair (Cart.unit i) v = Cart.coord (-psJ v) i := by
    rw [psPair_swap, ← pairZ_psJ, ← pairZ_neg_left, pairZ_unit_right]
  have hg : ∑ i, Cart.coord (-psJ v) i • weylGen (Cart.unit i) x = weylGen (-psJ v) x := by
    simpa only [map_sum, map_smul, gen_apply] using congrArg (gen hx) (Cart.sum_coord (-psJ v))
  rw [number_eq (hx.weylShift _), number_eq hx]
  have ha (f : Cart.Index (A × A) → A → KC) : ∑ i, weylShift v (f i) = weylShift v (∑ i, f i) :=
    (map_sum (weylShiftLinear v) f _).symm
  simp only [finsum_eq_sum_of_fintype, second_shift hx, hc, ha, ← weylShift_real, ← weylShift_sub]
  congr 1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.smul_sum, hg,
    ← Finset.sum_smul, square, pairZ_neg_left, pairZ_neg_right, neg_neg, kOrth_psJ _ _]
  module

/-! ## Coherent rotations

With a phase-space unitary M we associate the operator `kRotate M`
defined by synthesizing from STFT coefficients, moving the
corresponding coherent packets by M.

The case M = id is identity by STFT inversion. In general the
coherent overlaps are invariant under M, so we can compare back to
that case; STFT just transforms by M (`win`). Now composition,
unitarity, and Weyl covariance are immediate.
-/

variable {M N : A × A → A × A} {α T : Type} [Reps α T]

abbrev packet (v : A × A) : A → KC := weylShift v kVac

theorem soft (v : A × A) : SoftZ (packet v) := softVac.weylShift v

theorem lifts_vac {s : Set α} :
    LiftsOn (Function.uncurry (fun _ : α => (kVac : A → KC))) (s ×ˢ Set.univ) :=
  softVac.lifts.comp (.snd .id) (Set.mapsTo_univ ..)

theorem lifts_packet {s : Set α} {v : α → A × A} {q : α → A}
    (hv : LiftsOn v s) (hq : LiftsOn q s) : LiftsOn (fun t => packet (v t) (q t)) s :=
  hv.weylShift lifts_vac hq

theorem win_band (hx : Band p x) (hp : 0 ≤ p) : Band p (kwin kVac x) :=
  (vac.band.mono hp hp).kwin hx

def term (M : A × A → A × A) (x : A → KC) (v : A × A) : A → KC :=
  kwin kVac x v • packet (M v)

theorem rotate_def (M : A × A → A × A) (x : A → KC) :
    kRotate M x = (fourierScale A ^ 2) • (fun q => ∫ᶻ v, term M x v q) := by
  funext
  simp only [kRotate, Pi.smul_apply, term, smul_eq_mul, packet, mul_comm]

theorem rotate_id (hx : SoftZ x) : kRotate id x = x := by
  rw [rotate_def]
  change kwinSynth _ _ = _
  rw [softVac.kwinSynth_kwin softVac hx, vac.ip, one_smul]

theorem core (hx : Band p x) (hp : 0 ≤ p) (hm : KUnitary M) :
    Band p (kRotate M x) ∧ ∀ {y}, SoftZ y →
      kip2 y (kRotate M x) =
        (fourierScale A ^ 2) • ∫ᶻ v, kwin kVac x v * kip2 y (packet (M v)) := by
  have h := win_band hx hp
  have hb (v) (_ : v ∈ Set.univ) : Band p (term M x v) := by
    by_cases hv : kwin kVac x v = 0
    · rw [term, hv, zero_smul]; exact .zero
    · have hu := hm.orth.price_iff.mpr (h.support _ hv)
      exact ((vac.band.mono hp hp).weylShift hu.1 hu.2).const_smul (kwin kVac x v)
  have hl : LiftsOn (Function.uncurry (term M x)) (Set.univ ×ˢ Set.univ) := by
    have hm' : Lifts M := .linear .id hm.orth.equiv.toLinearMap
    exact (h.lifts.comp (.fst .id) (Set.mapsTo_univ ..)).smul (lifts_packet
      (hm'.comp (.fst .id) (Set.mapsTo_univ ..)) (.snd .id))
  have hs : SupportFamilyZ (fun q v => term M x v q) Set.univ Set.univ := by
    obtain ⟨s, hc, hv⟩ := exists_compactZ_of_price (A := A × A) (-p)
    exact ⟨s, hc, Set.subset_univ _, fun q _ v _ hn => hv v (h.support _ fun e => hn (by
      change term M x v q = 0; rw [term, e, zero_smul]; rfl))⟩
  rw [rotate_def]
  refine ⟨(phaseBand_integralZ (μ := volumeZ) hb hl hs).const_smul (fourierScale A ^ 2), fun {y} hy => ?_⟩
  rw [kip2_real_right, kip2_integralZ hy.lifts hl ((supportFamilyZ_of_phaseBand hb).uncurry hs)]
  simp only [term, kip2_smul_right]

theorem get_band (hx : SoftZ x) : ∃ p, Band p x ∧ 0 ≤ p :=
  (hx.bands.and (Filter.eventually_ge_atTop _)).exists

theorem rotated (hx : SoftZ x) (hm : KUnitary M) : SoftZ (kRotate M x) :=
  let ⟨_, h, hp⟩ := get_band hx
  (core h hp hm).1.softZ

theorem compare (hx : SoftZ x) (hm : KUnitary M) {z}
    (hy : SoftZ y) (hz : SoftZ z) (he : ∀ v, kwin kVac y (M v) = kwin kVac z v) :
    kip2 y (kRotate M x) = kip2 z x := by
  obtain ⟨_, h, hp⟩ := get_band hx
  conv_rhs => rw [← rotate_id hx]
  rw [(core h hp hm).2 hy, (core h hp .id).2 hz]
  congr 1
  apply integralZ_congr
  intro v _
  dsimp only
  rw [← kip2_conj_symm y, ← kip2_conj_symm z]
  exact congrArg (fun c => _ * conj c) (he v)

theorem win (hx : SoftZ x) (hm : KUnitary M) (v) :
    kwin kVac (kRotate M x) (M v) = kwin kVac x v := by
  refine compare hx hm (soft _) (soft _) (fun w => ?_)
  have hs : M (w-v) = M w - M v := map_sub hm.orth.equiv w v
  rw [softVac.kwin_weylShift_right softVac, softVac.kwin_weylShift_right softVac,
    hm.sympl, vac.win, vac.win, ← hs, hm.orth]

theorem ip (hx : SoftZ x) (hy : SoftZ y) (hm : KUnitary M) :
    kip2 (kRotate M x) (kRotate M y) = kip2 x y :=
  compare hy hm (rotated hx hm) hx (win hx hm)

theorem win_ext (hx : SoftZ x) (hy : SoftZ y)
    (he : ∀ v, kwin kVac x v = kwin kVac y v) : x = y := by
  rw [← rotate_id hx, ← rotate_id hy]
  funext
  simp only [kRotate, he]

theorem via (hx : SoftZ x) (hm : KUnitary M) (hy : SoftZ y)
    (he : ∀ v, kwin kVac y (M v) = kwin kVac x v) :
    kRotate M x = y := by
  refine win_ext (rotated hx hm) hy (fun w => ?_)
  obtain ⟨v, rfl⟩ := hm.bijective.2 w
  rw [he, win hx hm]

theorem comp (hx : SoftZ x) (hm : KUnitary M) (hn : KUnitary N) :
    kRotate (M ∘ N) x = kRotate M (kRotate N x) :=
  via hx (hm.comp hn) (rotated (rotated hx hn) hm)
    (fun _ => (win (rotated hx hn) hm _).trans (win hx hn _))

theorem rot_vac (hm : KUnitary M) : kRotate M kVac = kVac :=
  via softVac hm softVac (fun v => by rw [vac.win, vac.win, hm.orth])

theorem rot_shift (hx : SoftZ x) (hm : KUnitary M) (v) :
    kRotate M (weylShift v x) = weylShift (M v) (kRotate M x) := by
  refine via (hx.weylShift _) hm ((rotated hx hm).weylShift _) (fun w => ?_)
  have hs : M (w-v) = M w - M v := map_sub hm.orth.equiv w v
  rw [softVac.kwin_weylShift_right (rotated hx hm), softVac.kwin_weylShift_right hx,
    hm.sympl, ← hs, win hx hm]

theorem op (hm : KUnitary M) : PacketOp (kRotate M) := by
  refine ⟨fun hx => rotated hx hm, fun hy => ⟨_, rotated hy hm.invFun, fun hx => ?_⟩⟩
  rw [← ip (rotated hy hm.invFun) hx hm, ← comp hy hm hm.invFun,
    (Function.rightInverse_invFun hm.bijective.2).id, rotate_id hy]

theorem rot_orth (hx : SoftZ x) {f : A → A} (hf : KOrth f) (q) :
    kRotate (Prod.map f f) x (f q) = x q := by
  have he (v) : weylShift (Prod.map f f v) kVac (f q) = weylShift v kVac q := by
    simp only [weylShift, Prod.map_fst, Prod.map_snd, ← hf.linear.map_smul,
      ← hf.linear.map_sub, hf _ _, kVac]
  simpa only [kRotate, he, id_eq] using congrFun (rotate_id hx) q

theorem rot_fft (hx : SoftZ x) :
    kRotate (phaseRot (-(K.pi/2))) x = fourierZ x := by
  refine via hx (kUnitary_phaseRot _) hx.fourierZ (fun v => ?_)
  have h : phaseRot (-(K.pi/2)) v = -psJ v := by
    simp [phaseRot_eq]
  rw [kwin, kwin, ← (soft v).kip2_fourierZ hx, softVac.fourierZ_weylShift, vac.fft, h]

/-! ## Families of rotations

To vary M along an arc while retaining arcs of packets in band p ≥ 0,
we allow variation of price 2p on unit vectors. Thus for labels v in
STFT support (price −p), Mv varies by price p. This lets us apply
the arc criterion for Weyl shifts, then integrate.
-/

theorem lifts_rot {s : Set α} {M : α → A × A → A × A}
    {x : α → A → KC}
    (hm : LiftsOn (Function.uncurry M) (s ×ˢ Set.univ))
    (hl : LiftsOn (Function.uncurry x) (s ×ˢ Set.univ))
    (hx : ∀ t ∈ s, Band p (x t)) :
    LiftsOn (Function.uncurry (fun t ↦ kRotate (M t) (x t))) (s ×ˢ Set.univ) := by
  have hw := liftsOn_kwin lifts_vac hl (fun t ht => (hx t ht).support)
  unfold Function.uncurry kRotate
  apply LiftsOn.smul (.const _)
  apply LiftsOn.integralZ
  · let U := (s ×ˢ (Set.univ : Set A)) ×ˢ (Set.univ : Set (A × A))
    have l : LiftsOn (fun z => (z.1.1, z.2)) U := .pair (.fst (.fst .id)) (.snd .id)
    have m : Set.MapsTo (fun z => (z.1.1, z.2)) U (s ×ˢ Set.univ) :=
      fun _ h => ⟨h.1.1, h.2⟩
    have l₁ := hm.comp l m
    have l₂ := hw.comp l m
    exact (lifts_packet l₁ (.snd (.fst .id))).mul l₂
  · obtain ⟨s, hc, hv⟩ := exists_compactZ_of_price (A := A × A) (-max p 0)
    refine ⟨s, hc, Set.subset_univ _, ?_⟩
    rintro ⟨t, q⟩ ⟨ht, -⟩ v _ hn
    exact hv _ ((win_band ((hx t ht).mono (le_max_left ..) (le_max_left ..))
      (le_max_right ..)).support _ (right_ne_zero_of_mul hn))

theorem arc_rot {M : K → A × A → A × A} {x : K → A → KC}
    (h : Arc M) (g : Arc x) (hp : 0 ≤ p) (hx : ∀ t ∈ delta, Band p (x t))
    (hm : ∀ t ∈ delta, KUnitary (M t))
    (hu : ∀ t ∈ delta, ∀ v, Price 0 v → Price (2*p) (M t v - M 0 v)) :
    Arc (fun t ↦ kRotate (M t) (x t)) := by
  intro q
  unfold kRotate
  refine .smul (.const _) (arc_integralZ ?_ ?_)
  · intro v _
    by_cases hv : Price (-p) v
    · have hd (t) (ht : t ∈ delta) : Price p (M t v - M 0 v) := by
        have hv' := (Price.mon p).smul hv
        rw [add_neg_cancel] at hv'
        have hs := (Price.mon (-p)).smul (hu t ht _ hv')
        rwa [(hm t ht).orth.linear.map_smul, (hm _ zero_mem_delta).orth.linear.map_smul,
          ← smul_sub, mon_neg, inv_smul_smul₀ (mon_pos _).ne', show -p + 2*p = p by ring] at hs
      exact (arc_weylShift (h v) (.const kVac) (fun _ _ => vac.band.mono hp hp)
        (fun t ht => (hm t ht).orth.price_iff.mpr hv) hd q).mul
        (arc_kwin (.const _) g (fun _ _ => softVac) (fun t ht => (hx t ht).softZ) v)
    · exact (Arc.const 0).congr fun t ht =>
        (mul_eq_zero_of_right _ (by_contra fun hn => hv ((win_band (hx t ht) hp).support _ hn))).symm
  · exact fun t ht => (win_band (hx t ht) hp).integrableZ.mul_left
      (lifts_packet (.linear .id (hm t ht).orth.equiv.toLinearMap) (.const _))

theorem arc_time {σ : K → K} {x : K → A → KC}
    (h : Arc σ) (g : Arc x) (hp : 0 ≤ p) (hx : ∀ t ∈ delta, Band p (x t))
    (hu : ∀ t ∈ delta, Price (2*p) (σ t - σ 0)) :
    Arc (fun t ↦ kRotate (phaseRot (σ t)) (x t)) := by
  refine arc_rot ?_ g hp hx (fun _ _ => kUnitary_phaseRot _) ?_
  · intro v
    simp only [phaseRot_eq]
    have h0 := fun t ht => (hu t ht).mono (mul_nonneg (by norm_num) hp)
    exact ((h.cos h0).smul (.const _)).add ((h.sin h0).smul (.const _))
  · intro t ht v hv
    rw [phaseRot_eq, phaseRot_eq, add_sub_add_comm, ← sub_smul, ← sub_smul]
    simpa only [add_zero] using ((hu t ht).cos_sub.smul hv).add
      ((hu t ht).sin_sub.smul (kOrth_psJ.price_iff.mpr hv))

/-! ## Differentiation of operators

For a smooth (holomorphic in the zoom sense) parameter curve in
the soft space, derivatives are soft and adjointable operators pass
through them. Use a common reparameterization to work on `delta`.
-/

structure Path (f : K → A → KC) : Prop where
  soft (t) : SoftZ (f t)
  hol (t) : HolAt f t

def velocity (f : K → A → KC) (t : K) (q : A) :=
  difZ (fun s => f s q) t 1

variable {f g : K → A → KC}

theorem Path.rescale (hf : Path f) (hg : Path g) (t : K) :
    ∃ (σ : K → K) (u : K), σ 0 = t ∧
      Arc (fun s => f (σ s)) ∧ Arc (fun s => g (σ s)) ∧
      (fun q => difZ (fun s => f (σ s) q) 0 u) = velocity f t ∧
      (fun q => difZ (fun s => g (σ s) q) 0 u) = velocity g t := by
  obtain ⟨p, hp⟩ := hf.hol t
  obtain ⟨r, hr⟩ := hg.hol t
  let σ (s) := t + mon (max p r) * s
  let u := (mon (max p r))⁻¹
  have h : Arc σ := .add (.const _) (.mul (.const _) .id)
  have e : σ 0 = t := by simp [σ]
  have d : HasDifZ σ 0 u 1 := by
    simpa only [zero_add, u, smul_eq_mul, mul_inv_cancel₀ (mon_pos _).ne'] using
      (HasDifZ.const t).add ((HasDifZ.id (x := (0 : K)) (v := u)).const_smul (mon (max p r)))
  have hm : Set.MapsTo σ delta (disc (max p r) t) := fun s hs => add_mem_disc (by
    simpa only [add_zero] using (Price.mon (max p r)).mul_high (show High 0 s from hs))
  have he {f} (hf : Path (A := A) f) (q) :
      difZ (fun s => f (σ s) q) 0 u = velocity f t q := by
    rw [(d.comp ((hf.hol _).apply q)).difZ, e]; rfl
  exact ⟨σ, u, e,
    hp h (fun _ hs => disc_anti (le_max_left ..) (hm hs)),
    hr h (fun _ hs => disc_anti (le_max_right ..) (hm hs)),
    funext (he hf), funext (he hg)⟩

theorem Path.vel (hf : Path f) (t) : SoftZ (velocity f t) := by
  obtain ⟨_, u, -, h, -, e, -⟩ := hf.rescale hf t
  rw [← e]
  exact softZ_difZ_arc h (fun _ _ => hf.soft _) zero_mem_delta u

theorem Path.ip_zero (hf : Path f) (hg : Path g)
    {c} (hc : ∀ s, kip2 (f s) (g s) = c) (t) :
    kip2 (velocity f t) (g t) + kip2 (f t) (velocity g t) = 0 := by
  obtain ⟨σ, u, h, h₁, h₂, e₁, e₂⟩ := hf.rescale hg t
  simpa only [h, e₁, e₂, hc, difZ_const] using
    (hasDifZ_kip2_arc h₁ h₂ (fun _ _ => (hf.soft _).integrableZ)
      (fun _ _ => (hg.soft _).integrableZ) zero_mem_delta u).difZ.symm

theorem Path.op (hf : Path f) (hg : Path g) {U : (A → KC) → (A → KC)}
    (hu : PacketOp U) (he : ∀ s, U (f s) = g s) (t) :
    U (velocity f t) = velocity g t := by
  obtain ⟨σ, u, -, h, -, e₁, e₂⟩ := hf.rescale hg t
  rw [← e₁, ← e₂, ← hu.difZ_arc h (fun _ _ => hf.soft _) zero_mem_delta u]
  simp only [he]

/-! ## Infinitesimal covariance -/

theorem path_shift (hx : SoftZ x) (v : A × A) :
    Path (fun t : K => weylShift (t • v) x) where
  soft _ := hx.weylShift _
  hol t := by
    obtain ⟨a, ha⟩ := exists_price (t • v)
    obtain ⟨b, hb⟩ := exists_price v
    obtain ⟨p, hx, hp, h⟩ := (hx.bands.and
      ((Filter.eventually_ge_atTop 0).and (Filter.eventually_ge_atTop (-a)))).exists
    refine ⟨p-b, fun σ hs hm => ?_⟩
    have hv (s) (hs : s ∈ delta) : Price p (σ s • v - t • v) := by
      rw [← sub_smul, ← sub_add_cancel p b]
      exact (mem_disc.mp (hm hs)).price.smul hb
    refine arc_weylShift (hs.smul (.const v)) (.const _) (fun _ _ => hx) ?_ ?_
    · intro s hs
      change Price (-p) (σ s • v)
      rw [← sub_add_cancel (σ s • v) (t • v)]
      exact ((hv s hs).mono (by linarith)).add (ha.mono (by linarith))
    · intro s hs
      change Price p (σ s • v - σ 0 • v)
      simpa only [sub_sub_sub_cancel_right] using (hv s hs).sub (hv _ zero_mem_delta)

theorem vel_shift (hx : SoftZ x) {z : K → A × A} {t v} (hz : HasDifZ z t 1 v) :
    velocity (fun s => weylShift (z s) x) t = (-KC.I) • weylShift (z t)
      (weylGen v x + (psPair v (z t) / 2) • x) := by
  funext q
  have hh : HolAt (fun w => weylShift w x q) (z t) :=
    (hx.holAt_weylShift _).comp (f := fun w => (w, q)) (.pair .id (.const _))
  rw [velocity, (hz.comp hh).difZ, (hx.hasDifZ_weylShift q _ _).difZ,
    weylShift_add, weylShift_real]
  rfl

theorem vel_line (hx : SoftZ x) (v : A × A) :
    velocity (fun s => weylShift (s • v) x) 0 = (-KC.I) • weylGen v x := by
  rw [vel_shift hx (HasDifZ.id.smul (.const v))]
  simp

theorem rot_gen (hx : SoftZ x) (hm : KUnitary M) (v) :
    kRotate M (weylGen v x) = weylGen (M v) (kRotate M x) := by
  have h := (path_shift hx v).op (path_shift (rotated hx hm) (M v)) (op hm)
    (fun s => by rw [rot_shift hx hm, hm.orth.linear.map_smul]) 0
  rw [vel_line hx, vel_line (rotated hx hm), kRotate_smul] at h
  exact smul_right_injective _ (neg_ne_zero.mpr KC.I_ne_zero) h

/-! ## Time generator

For the central rotations, differentiate their action on coherent
packets (`packet_vel`), using covariance of number under shifts.
Since we know number is symmetric, the general derivative formula
`velocity_orbit` follows by testing against all coherents.

Centrality now shows all unitary rotations commute with number.
Thus the derivative gives the time rotation on any number eigenspace.
-/

abbrev orbit (x : A → KC) (t : K) := kRotate (phaseRot t) x

theorem path (hx : SoftZ x) : Path (orbit x) where
  soft _ := rotated hx (kUnitary_phaseRot _)
  hol t := by
    obtain ⟨p, hx, hp⟩ := get_band hx
    refine ⟨2*p, fun σ hs hm => arc_time hs (.const x) hp (fun _ _ => hx) (fun s h => ?_)⟩
    simpa only [sub_sub_sub_cancel_right] using
      ((mem_disc.mp (hm h)).sub (mem_disc.mp (hm zero_mem_delta))).price

theorem packet_orbit (v : A × A) (t) :
    orbit (packet v) t = packet (phaseRot t v) := by
  unfold orbit packet
  rw [rot_shift softVac (kUnitary_phaseRot _), rot_vac (kUnitary_phaseRot _)]

theorem rot_deriv (v : A × A) (t) :
    HasDifZ (fun s => phaseRot s v) t 1 (psJ (phaseRot t v)) := by
  simp only [phaseRot_eq, map_add, map_smul, psJ_psJ, smul_neg]
  rw [add_comm (_ • psJ v)]
  simpa only [smul_zero, add_zero, mul_one, neg_smul] using
    ((hasDifZ_cos t 1).smul (.const v)).add ((hasDifZ_sin t 1).smul (.const (psJ v)))

theorem packet_vel (v : A × A) (t) :
    velocity (orbit (packet v)) t = KC.I • kNumber (packet (phaseRot t v)) := by
  rw [funext (packet_orbit v)]
  unfold packet
  rw [vel_shift softVac (rot_deriv v t)]
  generalize phaseRot t v = w
  rw [number_shift softVac, number_vac, zero_add, ← pairZ_psJ, psJ_psJ,
    pairZ_neg_left, neg_div, neg_smul, ← gen_apply softVac (-_), map_neg, gen_apply]
  rw [neg_smul, ← sub_eq_add_neg, ← smul_neg, ← weylShift_neg, neg_sub, sub_eq_neg_add]

theorem velocity_orbit (hx : SoftZ x) (t) :
    velocity (orbit x) t = KC.I • kNumber (orbit x t) := by
  have hy := (path hx).soft t
  refine win_ext ((path hx).vel t) ((soft_number hy).const_smul KC.I) (fun w => ?_)
  change kip2 (packet w) _ = kip2 (packet w) (KC.I • _)
  obtain ⟨v, rfl⟩ := (kUnitary_phaseRot t).bijective.2 w
  have h := (path (soft v)).ip_zero (path hx)
    (fun _ => ip (soft v) hx (kUnitary_phaseRot _)) t
  rw [packet_orbit, packet_vel, kip2_smul_left, ip_number (soft _) hy, KC.conj_I,
    neg_mul, ← sub_eq_neg_add] at h
  rw [kip2_smul_right]
  exact sub_eq_zero.mp h

theorem deriv (hx : SoftZ x) (q t v) :
    HasDifZ (fun s => orbit x s q) t v (v • (KC.I * kNumber (orbit x t) q)) := by
  change HasDifZ _ _ _ (v • (KC.I • kNumber (orbit x t)) q)
  have h := ((path hx).hol t).apply q
  rw [← velocity_orbit hx t, velocity, ← h.difZ_eq_smul v]
  exact h.hasDifZ _

theorem orbit_zero (hx : SoftZ x) : orbit x 0 = x := by
  unfold orbit
  rw [show phaseRot 0 = (id : A × A → A × A) from funext phaseRot_zero, rotate_id hx]

theorem rot_number (hx : SoftZ x) (hm : KUnitary M) :
    kRotate M (kNumber x) = kNumber (kRotate M x) := by
  have he (t) : kRotate M (orbit x t) = orbit (kRotate M x) t := by
    have c : phaseRot t ∘ M = M ∘ phaseRot t := funext (hm.phaseRot t)
    unfold orbit
    rw [← comp hx hm (kUnitary_phaseRot _), ← comp hx (kUnitary_phaseRot _) hm, c]
  have h := (path hx).op (path (rotated hx hm)) (op hm) he 0
  rw [velocity_orbit hx, velocity_orbit (rotated hx hm), orbit_zero hx,
    orbit_zero (rotated hx hm), kRotate_smul] at h
  exact smul_right_injective _ KC.I_ne_zero h

theorem lifts_orbit (hx : SoftZ x) (q) {s : Set K} : LiftsOn (fun t => orbit x t q) s := by
  have l := hx.lifts
  obtain ⟨_, h⟩ := hx
  have hm : LiftsOn (Function.uncurry (phaseRot (A := A))) (s ×ˢ Set.univ) := by
    unfold Function.uncurry
    simp only [phaseRot_eq]
    exact .add (.smul (.cos (.fst .id)) (.snd .id))
      (.smul (.sin (.fst .id)) (.linear (.snd .id) (psJ (A := A)).toLinearMap))
  have hr := lifts_rot (x := fun _ => x) hm (l.comp (.snd .id) (Set.mapsTo_univ ..)) (fun _ _ => h)
  have lq : LiftsOn (fun t => (t, q)) s := .pair .id (.const _)
  have e := hr.comp lq (fun _ h => ⟨h, Set.mem_univ _⟩)
  exact e

theorem eigen (hx : SoftZ x) {a : K} (he : kNumber x = a • x) (t) :
    orbit x t = KC.phase (t*a) • x := by
  have ha (s) : kNumber (orbit x s) = a • orbit x s := by
    unfold orbit
    rw [← rot_number hx (kUnitary_phaseRot _), he, kRotate_real]
  funext q
  have h : LiftsOn (fun s => KC.phase (t*a-s*a) * orbit x s q) (Set.uIcc 0 t) :=
    .mul (.phase (.sub (.const _) (.mul .id (.const _)))) (lifts_orbit hx q)
  suffices ∀ s ∈ Set.uIoo 0 t, HasDifZ (fun s => KC.phase (t*a-s*a) * orbit x s q) s 1 0 by
    simpa [orbit_zero hx] using eq_of_hasDifZ_zero h this
  intro s _
  have d := (HasDifZ.const (t*a)).sub ((HasDifZ.id (x := s) (v := 1)).mul (.const a))
  refine (congrArg _ ?_).mp (d.phase.mul (deriv hx q s 1))
  simp only [ha, Pi.smul_apply, one_smul, one_mul, mul_zero, add_zero, zero_sub,
    KC.ofK_neg, mul_neg, neg_mul, mul_assoc]
  rw [KC.smul_def, neg_add_cancel]

end Symbolic

end Rotate
end

section
open ZoomCalc

public theorem makeRotateTheory [ElemTheory] [ArcTheory] [IntegrationTheory] [GenericTheory]
  [FourierTheory] [KIPTheory] [BridgeTheory] [SchAPI] [PhaseTheory] :
    RotateTheory where
  band_kVac := Rotate.vac.band
  price_kVac := Rotate.vac.price
  difZ_kVac := Rotate.vac.dif
  kip2_kVac := Rotate.vac.ip
  fourierZ_kVac := Rotate.vac.fft
  kwin_kVac := Rotate.vac.win
  kwig_kVac := Rotate.vac.wig
  kNumber_kVac := Rotate.number_vac
  kNumber_eq := Rotate.number_eq
  kNumber_weylShift := Rotate.number_shift
  kip2_kNumber := Rotate.ip_number
  price_knorm2_kNumber := Rotate.price_number
  liftsOn_kNumber := Rotate.lifts_number
  kRotate_kVac := Rotate.rot_vac
  kRotate_id := Rotate.rotate_id
  kRotate_comp := Rotate.comp
  kip2_kRotate := Rotate.ip
  kRotate_weylShift := Rotate.rot_shift
  kRotate_weylGen := Rotate.rot_gen
  kRotate_kNumber := Rotate.rot_number
  kRotate_prod_map hx hf := Rotate.rot_orth hx hf
  liftsOn_kRotate := Rotate.lifts_rot
  arc_kRotate := Rotate.arc_rot
  kRotate_eq_fourierZ := Rotate.rot_fft
  kRotate_eigen hx he := Rotate.eigen hx he
  arc_kRotate_phaseRot := Rotate.arc_time
  holAt_kRotate_phaseRot hx q t := ((Rotate.path hx).hol t).apply q
  hasDifZ_kRotate_phaseRot := Rotate.deriv
  kNumber := Rotate.band_number
  kRotate hx hp hm := (Rotate.core hx hp hm).1

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Pack.makeRotateTheory

/-! ## Representation compatibility

Under a raw compact metaplectic rotation, affine rates of Schwartz
seminorms remain affine. Thus we can take a soft shadow. Now
compare STFT behaviors.
-/

section
namespace Rotate
open ZoomCalc Ultra MeasureTheory
open scoped FastAdd

variable [Zoom] [ElemTheory] [ArcTheory] [IntegrationTheory] [GenericTheory]
  [FourierTheory] [KIPTheory] [BridgeTheory] [SchAPI] [PhaseTheory]
  [RotateTheory]

set_option linter.unusedSectionVars false

section
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R] [RepsCart A R]
  [MeasureSpace R] [BorelSpace R] [Cartesian R] [CartesianVol R] [AlignedCart A R]
variable {x : A → KC} {g : Hy (R → ℂ)} {M : A × A → A × A} {N : Hy (R × R → R × R)}

theorem pair_reads {v w : A × A} {Z W : Hy (R × R)}
    (hv : Reads v Z) (hw : Reads w W) :
    Reads (psPair v w) (dispPair Z W) :=
  (reads_pairing hv.fst hw.snd).sub (reads_pairing hv.snd hw.fst)

theorem unitary (hm : ModelsOn M N Set.univ) (hn : Ev (PhaseRotation N)) :
    KUnitary M := by
  have h (v) := hm (Set.mem_univ v) (.rep _)
  exact ⟨fun v w => ((reads_pairing (h v) (h w)).congr
      (hn.mono fun h => h.pair ..)).uniq (reads_pairing (.rep v) (.rep w)),
    fun v w => ((pair_reads (h v) (h w)).congr
      (hn.mono fun h => h.skew ..)).uniq (pair_reads (.rep v) (.rep w))⟩

theorem bound_rot (hg : RapLift x g) (hn : Ev (PhaseRotation N)) (b : Budget) (k) :
    spn k (mpCompact N g) ≲[b] spn (4*k + 5 * Module.finrank ℝ R + 3) g := by
  obtain ⟨C, hC, h⟩ := spn_mpCompact_est R k
  apply b.of_at (b.const C)
  exact (hn.and hg.rapid).mono fun ⟨hn, hg⟩ => by
    rw [abs_of_nonneg (spn_nonneg ..), abs_of_nonneg (spn_nonneg ..)]
    exact h hn hg

theorem rap_rot (hg : RapLift x g) (hx : SoftZ x)
    (hm : ModelsOn M N Set.univ) (hn : Ev (PhaseRotation N)) :
    RapLift (kRotate M x) (mpCompact N g) := by
  have ht : TameRap (mpCompact N g) :=
    ⟨(hn.and hg.rapid).mono fun ⟨h, g⟩ => h.rapid_mp g,
      fun n => (bound_rot hg hn _ n).trans (hg.mod _)⟩
  let y := shadowZ A KC (mpCompact N g)
  have hr : RapLift y (mpCompact N g) := ht.rapLift_shadow
  have hy : SoftZ y := by
    obtain ⟨p, hp, hp0⟩ := get_band hx
    obtain ⟨a, ha⟩ := hg.exists_price
    let d : ℝ := 5 * Module.finrank ℝ R + 3
    refine ⟨8*p, hr.band_of_spn (a := a-d*(p+p)) (fun n => ?_)⟩
    rw [show a-d*(p+p)-n*(8*p) = a-↑(4*n+5 * Module.finrank ℝ R+3)*(p+p) by
      dsimp [d]; push_cast; ring]
    exact (bound_rot hg hn _ n).trans (hg.spn_of_band hp hp0 hp0 ha _)
  suffices kRotate M x = y by rw [this]; exact hr
  refine hx.kRotate_kwin_ext hy (unitary hm hn) fun v => ?_
  have h := (rap_kwin rap_vac hr softZ_kVac hy).reads (hm (Set.mem_univ v) (.rep _))
  exact ((rap_kwin rap_vac hg softZ_kVac hx).reads (.rep v)).uniq
    (h.congr ((hn.and hg.rapid).mono fun ⟨h, g⟩ => h.stft_mp_vac g _))

end

variable [OscAPI]

theorem half : Reads (1/2 : K) (1/2) := Reads.one.div (.ofNat _) two_ne_zero

theorem rap_number {ι : Type} [Fintype ι] [DecidableEq ι]
    {x : (ι → K) → KC} {g : Hy ((ι → ℝ) → ℂ)}
    (hg : RapLift x g) : RapLift (kNumber x) (Osc.number g) where
  toTameRap := hg.toTameRap.map Osc.rapOp_number
  models := by
    intro q _ t ht
    have e (i : ι) : Reads (Pi.single i 1 : ι → K) (Pi.single i 1) := by
      intro j
      by_cases h : j = i
      · subst j; simp only [Pi.single_eq_same]; exact .one
      · simp only [Pi.single_eq_of_ne h]; exact .zero
    have d : Reads (∑ i, difZ (fun r ↦ difZ x r (Pi.single i 1)) q (Pi.single i 1))
        (∑ i, Osc.partialD i (Osc.partialD i g) t) :=
      .sum fun i _ => ((hg.directional (e i)).directional (e i)).reads ht
    rw [kNumber_pi, ← pairZ_eq_dot]
    refine (half.smul ((((reads_pairing ht ht).sub (.natCast _)).smul (hg.reads ht)).sub d)).congr ?_
    refine .of_forall (fun [_] => ?_)
    simp only [Osc.number, Complex.real_smul]
    push_cast
    ring

theorem rap_energy {x : WallOsc} {g : Hy GravOsc}
    (hg : RapLift x g) : RapLift (wEnergy x) (Grav.energy g) := by
  rw [wEnergy_eq]
  refine (((rap_number hg).smul half).add hg).congr ?_
  refine .of_forall (fun [_] => funext fun z => ?_)
  have hz : pairing z z = z ⬝ᵥ z := rfl
  simp only [Pi.add_apply, Pi.smul_apply, Osc.number, hz, Fintype.card_fin,
    Grav.energy, Complex.real_smul]
  unfold Osc.partialD
  push_cast
  ring

end Rotate
end

section
open ZoomCalc

public theorem makeRawTheory [ElemTheory] [ArcTheory] [IntegrationTheory] [GenericTheory]
    [FourierTheory] [KIPTheory] [BridgeTheory] [SchAPI] [PhaseTheory]
    [RotateTheory] [OscAPI] : RawTheory where
  rapLift_kVac := Rotate.rap_vac
  kUnitary_of_models := Rotate.unitary
  weylShift := Rotate.rap_shift
  kwin := Rotate.rap_kwin
  kwig := Rotate.rap_kwig
  kRotate := Rotate.rap_rot
  kNumber := Rotate.rap_number
  wEnergy := Rotate.rap_energy

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Pack.makeRawTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
