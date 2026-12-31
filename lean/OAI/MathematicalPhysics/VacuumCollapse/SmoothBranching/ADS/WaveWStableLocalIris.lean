module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Fan.Perch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreOscillator

/-!
# Coherent transform in the fan

Here we record a little microlocal calculus with coherent atoms over K.
Everything is exact in this setting. For example a multiplier regular
to scale s around a given center moves the coherent support by at most
that dual width at that center. Conversely one may infer local regularity
from coherent support. We include bookkeeping like Plancherel and orthogonal
and tensor product laws, vector-valued case.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

namespace Wave.WStable.Fan

open WGeo Pack Mem ZoomCalc
open scoped ComplexConjugate

open scoped FastAdd

-- Internal API. Keep a uniform list of ambient theories
-- and Cartesian assumptions.

set_option linter.unusedSectionVars false

variable [Zoom] [RotateTheory] [PhaseTheory] [LinChangeTheory] [KIPTheory]
  [IntegrationTheory] [ElemTheory] [ArcTheory]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
  [Module KC B] [IsScalarTower K KC B] [UnitaryCart B]

/-- Gaussian at phase point Z. -/
def seed (Z : A × A) : A → KC := weylShift Z kVac

/-- Coherent transform. -/
def eye (x : A → B) (Z : A × A) : B :=
  ∫ᶻ z, conj (seed Z z) • x z

theorem eye_scalar (x : A → KC) (Z) : eye x Z = kwin kVac x Z := by
  rw [kwin, kip2_kc]; rfl

theorem eye_kip (b : B) (x : A → B) (Z) :
    kip b (eye x Z) = kwin kVac (fun z => kip b (x z)) Z := by
  rw [eye, kwin, kip_integralZ_right, kip2_kc]
  simp only [kip_smul_right]
  rfl

theorem eye_apply {ι : Type} [Finite ι] (x : A → ι → B) (Z) (i) :
    eye x Z i = eye (fun z => x z i) Z := by
  rw [eye, integralZ_apply]; rfl

theorem eye_linear (x : A → B) (Z) (L : B →ₗ[KC] B) :
    eye (fun z => L (x z)) Z = L (eye x Z) :=
  calc
    _ = ∫ᶻ z, L (conj (seed Z z) • x z) := by simp only [eye, map_smul]
    _ = _ := (map_integralZ _ _ (L.restrictScalars K)).symm

theorem eye_smul (c : KC) (x : A → B) :
    eye (c • x) = c • eye x := by
  funext Z
  simp only [eye, Pi.smul_apply, smul_comm _ c, integralZ_csmul]

variable {x y : A → B} {p s : ℝ} {Z : A × A} {z : A}

theorem kip_right_ext {b b' : B} (h : ∀ c, kip c b = kip c b') : b = b' :=
  pairZ_right_ext fun c => by simpa only [kip_re] using congrArg KC.re (h c)

theorem band_eye (hp : 0 ≤ p) (hx : Band p x) : Band p (eye x) := by
  have h : Band p (fun Z => Cart.coord (eye x Z)) := by
    apply PhaseBand.pi
    intro i
    have hc := ((band_kVac.mono hp hp).kwin (hx.linear (kipLinear (Cart.unit i)))).re
    simpa only [kipLinear_apply, ← eye_kip, kip_re, pairZ_unit_left] using hc
  simpa using h.linear Cart.coord.symm.toLinearMap

theorem soft_eye (hx : SoftZ x) : SoftZ (eye x) := by
  obtain ⟨q,hq⟩ := hx
  exact (band_eye (le_max_left 0 q) (hq.mono (le_max_right ..) (le_max_right ..))).softZ

theorem resolution (hx : SoftZ x) (z) :
    x z = (fourierScale A ^ 2) • ∫ᶻ Z, seed Z z • eye x Z := by
  apply kip_right_ext
  intro b
  rw [kip_real_right, kip_integralZ_right]
  have h := softZ_kVac.kwinSynth_kwin softZ_kVac (hx.linear (kipLinear b))
  rw [kip2_kVac, one_smul] at h
  simpa only [kwinSynth, kipLinear_apply, smul_eq_mul, kip_smul_right,
    eye_kip, seed, mul_comm] using congrFun h.symm z

theorem soft_seed (Z : A × A) : SoftZ (seed Z) :=
  softZ_kVac.weylShift Z

omit [RotateTheory] [PhaseTheory] [LinChangeTheory] [KIPTheory] [ArcTheory]
  [IntegrationTheory] [ElemTheory] in
section
omit [Zoom] in
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Price.landed
    {C : Type} [AddCommGroup C] [Prices C] [PriceGroup C] {u v : C}
    (hu : Price p u) (h : Price p (v - u)) : Price p v := by
  simpa using h.add hu

omit [Zoom] in
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.LiftsOn.afterAll
    {X P Y Q W T : Type} [Reps X P] [Reps Y Q] [Reps W T] {U : Set X}
    {f : Y → W} (hf : Lifts f) {g : X → Y} (hg : LiftsOn g U) :
    LiftsOn (fun t => f (g t)) U :=
  hf.comp hg (fun _ _ => trivial)

theorem someIntegral {X C : Type} [AddCommGroup C] [Module K C] [Prices C]
    [Arcs C] [Cart C] {f : X → C} {μ : MeasureZ X} (h : integralZ μ f ≠ 0) :
    ∃ a ∈ μ.set, f a ≠ 0 := by
  by_contra! hn
  exact h ((integralZ_congr (g := fun _ => 0) hn).trans (integralZ_zero ..))

end

section
include R

theorem seed_price (h : seed Z z ≠ 0) : Price 0 (z - Z.1) := by
  simpa only [neg_zero] using band_kVac.support _ (right_ne_zero_of_smul h)

theorem lifts_seed {X T : Type} [Reps X T] {U : Set X}
    {w : X → A × A} (hw : LiftsOn w U) {z : X → A} (hz : LiftsOn z U) :
    LiftsOn (fun t => seed (w t) (z t)) U :=
  hw.weylShift (band_kVac.lifts.afterAll LiftsOn.id.snd) hz

theorem seed_lab (x : A → B) (Z) (b) :
    kip2 x (fun z => seed Z z • b) = kip (eye x Z) b := by
  rw [kip2, eye, kip_integralZ_left]
  simp only [kip_smul_right, kip_smul_left, starRingEnd_self_apply]

theorem moyal (hx : SoftZ x) (hy : SoftZ y) :
    kip2 x y = (fourierScale A ^ 2) • kip2 (eye x) (eye y) := by
  have e : y = (fourierScale A ^ 2) • (fun z => ∫ᶻ Z, seed Z z • eye y Z) :=
    funext (resolution hy)
  nth_rw 1 [e]
  rw [kip2_real_right, kip2_integralZ (g := fun Z z => seed Z z • eye y Z) hx.lifts]
  · simp only [seed_lab]; rfl
  · exact (lifts_seed LiftsOn.id.fst LiftsOn.id.snd).csmul
      ((soft_eye hy).lifts.afterAll LiftsOn.id.fst)
  · obtain ⟨p,hp⟩ := soft_eye hy
    obtain ⟨t,ht,h⟩ := exists_compactZ_of_price (A := (A × A) × A) (min (-p) 0)
    refine ⟨_, ht, fun _ _ => ⟨trivial,trivial⟩, ?_⟩
    rintro ⟨W,z⟩ - ne
    have pW := (hp.support W (right_ne_zero_of_smul ne)).mono (min_le_left (-p) 0)
    exact h _ (pW.pair (pW.fst.landed
      ((seed_price (left_ne_zero_of_smul ne)).mono (min_le_right ..))))

theorem price_eye (hx : SoftZ x) (px : Price p (knorm2 x)) : Price p (knorm2 (eye x)) := by
  have h : knorm2 x = fourierScale A * knorm2 (eye x) := by
    refine (sq_eq_sq₀ (knorm2_nonneg _) (mul_nonneg (fourierScale_pos _).le
      (knorm2_nonneg _))).mp ?_
    have e := moyal hx hx
    rw [hx.integrableZ.kip2_self, (soft_eye hx).integrableZ.kip2_self,
      KC.smul_def, ← KC.ofK_mul, ← mul_pow] at e
    exact_mod_cast e
  rw [h] at px
  simpa only [neg_zero, zero_add, inv_mul_cancel_left₀ (fourierScale_pos A).ne'] using
    (ExactPrice.fourierScale A).inv.price.mul px

theorem primal_of_eye (h : eye x Z ≠ 0) : ∃ z, x z ≠ 0 ∧ Price 0 (z-Z.1) := by
  rw [eye] at h
  obtain ⟨z,-,hz⟩ := someIntegral h
  exact ⟨z, right_ne_zero_of_smul hz, seed_price (fun e =>
    left_ne_zero_of_smul hz (by rw [e,map_zero]))⟩

theorem eye_of_primal (hx : SoftZ x) (h : x z ≠ 0) :
    ∃ Z, eye x Z ≠ 0 ∧ Price 0 (z-Z.1) := by
  rw [resolution hx z] at h
  obtain ⟨Z,-,hZ⟩ := someIntegral (right_ne_zero_of_smul h)
  exact ⟨Z, right_ne_zero_of_smul hZ, seed_price (left_ne_zero_of_smul hZ)⟩

theorem eye_eq (h : ∀ z, Price 0 (z-Z.1) → x z = y z) : eye x Z = eye y Z := by
  apply integralZ_congr
  intro z _
  dsimp
  by_cases hn : seed Z z = 0
  · rw [hn,map_zero,zero_smul,zero_smul]
  · rw [h z (seed_price hn)]

theorem eye_overlap (hx : SoftZ x) (hy : SoftZ y) (h : kip2 x y ≠ 0) :
    ∃ Z, eye x Z ≠ 0 ∧ eye y Z ≠ 0 := by
  rw [moyal hx hy, kip2] at h
  obtain ⟨Z,-,hZ⟩ := someIntegral (right_ne_zero_of_smul h)
  exact ⟨Z, fun e => hZ (by rw [e,kip_zero_left]), fun e => hZ (by rw [e,kip_zero_right])⟩

theorem eye_orth {e : A → A} (he : KOrth e) (hx : SoftZ x) (Z) :
    eye (fun z => x (e z)) Z = eye x (e Z.1,e Z.2) := by
  have hs (z) : seed (e Z.1,e Z.2) (e z) = seed Z z := by
    have hs (z w) : e z - e w = e (z-w) := (map_sub he.equiv z w).symm
    have hm (c : K) (w) : c • e w = e (c • w) := (map_smul he.equiv c w).symm
    simp only [seed, weylShift, kVac, hm, hs, he _ _]
  have hi := ((soft_seed (e Z.1,e Z.2)).conj.smul hx).integrableZ
  simpa only [eye,hs] using he.integralZ_comp hi

/-! ## Local multiplier -/

/-- Regular within subpower distance of the signal. -/
structure ClearGlass (s : ℝ) (x : A → B) (w : A → KC) : Prop where
  nonneg : 0 ≤ s
  lifts : Lifts w
  hol (t : ℝ) (ht : s < t) (z z' : A) (ne : x z ≠ 0) (near : Price 0 (z'-z)) :
    Hol w (disc t z')

theorem band_glass {w : A → KC} (lw : Lifts w) (hx : Band p x)
    (hw : ∀ z, x z ≠ 0 → Hol w (disc p z)) :
    Band p (fun z => w z • x z) where
  lifts := lw.csmul hx.lifts
  support _ hn := hx.support _ (right_ne_zero_of_smul hn)
  hol z := by
    by_cases hn : ∃ v ∈ disc p z, x v ≠ 0
    · obtain ⟨v,hv,ne⟩ := hn
      rw [← disc_eq hv]
      exact (hw v ne).bilinear (hx.hol v) (smulBilinearZ KC B)
    · push Not at hn
      exact (Hol.const 0).congr (fun v hv => by rw [hn v hv, smul_zero])

namespace ClearGlass

variable {w : A → KC}

theorem soft (hw : ClearGlass s x w) (hx : SoftZ x) :
    SoftZ (fun z => w z • x z) := by
  obtain ⟨q,hq⟩ := hx
  have e := le_max_left q (s+1)
  exact (band_glass hw.lifts (hq.mono e e) (fun z ne => hw.hol _
    ((lt_add_one _).trans_le (le_max_right ..)) z z ne (by simp))).softZ

theorem recoil (hw : ClearGlass s x w) (hx : SoftZ x)
    (h : eye (fun z => w z • x z) Z ≠ 0) :
    ∃ W, eye x W ≠ 0 ∧ Price (-s) (W-Z) := by
  obtain ⟨z,hz,near⟩ := primal_of_eye h
  let f (u : A) := conj (w (u + Z.1)) * kVac u
  have band (t) (ht : s < t) : Band t f := by
    have ht' := hw.nonneg.trans ht.le
    refine band_glass ((hw.lifts.afterAll (LiftsOn.id.add (.const _))).conj)
      (band_kVac.mono ht' ht') ?_
    intro u ne
    have pu := band_kVac.support u ne
    rw [neg_zero] at pu
    exact ((hw.hol t ht z (u + Z.1) (right_ne_zero_of_smul hz) (by
      rw [add_sub_assoc]; exact pu.add near.sub_symm)).comp
      (Hol.id.add (.const Z.1)) (fun v hv => by
        change High t (v + Z.1 - (u + Z.1))
        rw [add_sub_add_right_eq_sub]
        exact hv)).linear (starLinearEquiv K (A := KC)).toLinearMap
  have fs := (band _ (lt_add_one _)).softZ
  by_contra! no
  apply h
  apply kip_right_ext
  intro b
  rw [kip_zero_right, eye_kip, kwin, kip2_kc]
  have e (u) : conj (weylShift Z kVac u) * kip b (w u • x u) =
      conj (weylShift Z f u) * kip b (x u) := by
    simp only [weylShift, f, sub_add_cancel, kip_smul_right, smul_eq_mul, map_mul,
      starRingEnd_self_apply]
    ac_rfl
  simp only [e, ← kip2_kc]
  by_contra ne
  obtain ⟨W,fw,xw⟩ := eye_overlap (fs.weylShift Z) (hx.linear (kipLinear b)) ne
  simp only [eye_scalar, kipLinear_apply, ← eye_kip] at xw
  apply no W (fun e => xw (by rw [e, kip_zero_right]))
  rw [eye_scalar, softZ_kVac.kwin_weylShift_right fs] at fw
  apply Price.close
  intro t ht
  have lt : s < -t := by linarith
  have tp := hw.nonneg.trans lt.le
  simpa only [neg_neg] using ((band_kVac.mono tp tp).kwin (band _ lt)).support _
    (right_ne_zero_of_mul fw)

end ClearGlass

/-! ## Local demodulation -/

theorem hol_seed (hs : 0 ≤ s) {v} (h : Price (-s) (Z.2-v)) (z) :
    Hol (fun u => KC.phase (-pairZ v u) * seed Z u) (disc s z) := by
  simp only [seed, weylShift, smul_eq_mul, ← mul_assoc, ← KC.phase_add]
  refine Hol.mul ?_ ?_
  · let k := (1/2 : K) • Z.1
    apply (hol_phase (-pairZ v z + pairZ Z.2 (z-k))).comp
      ((Hol.id.linear (pairZLinear v)).neg.add
        ((Hol.id.sub (.const k)).linear (pairZLinear Z.2)))
    intro u hu
    change High 0 (-pairZ v u + pairZ Z.2 (u-k) - _)
    convert h.pairZ_high (show High s (u-z) from hu) using 1
    · simp
    · simp only [pairZ_sub_left, pairZ_sub_right]; abel
  · apply (band_kVac.hol (z-Z.1)).comp (Hol.id.sub (.const _))
    intro u hu
    change High 0 (u-Z.1 - (z-Z.1))
    rw [sub_sub_sub_cancel_right]
    exact High.mono hu hs

theorem hol_demod (hs : 0 ≤ s) (hx : SoftZ x) {v}
    (near : ∀ W, eye x W ≠ 0 → Price 0 (z-W.1) → Price (-s) (W.2-v)) :
    Hol (fun u => KC.phase (-pairZ v u) • x u) (disc s z) := by
  have e (u) : KC.phase (-pairZ v u) • x u = (fourierScale A ^ 2) •
      ∫ᶻ W, (KC.phase (-pairZ v u) * seed W u) • eye x W := by
    simp only [mul_smul, integralZ_csmul]
    rw [resolution hx u, smul_comm]
  simp only [e]
  refine (Hol.const _).smul (hol_integralZ ?_ ?_)
  · intro W _
    by_cases ok : eye x W ≠ 0 ∧ Price 0 (z-W.1)
    · exact (hol_seed hs (near W ok.1 ok.2) z).linear ((smulBilinearZ KC B).flip _)
    · refine (Hol.const 0).congr ?_
      intro u hu
      symm
      by_contra ne
      exact ok ⟨right_ne_zero_of_smul ne, ((High.price hu).mono hs).sub_symm.sub_trans
        (seed_price (right_ne_zero_of_mul (left_ne_zero_of_smul ne)))⟩
  · intro u _
    have i := (soft_eye hx).integrableZ
    refine ⟨((LiftsOn.const _).mul (lifts_seed .id (.const _))).csmul i.lifts, ?_⟩
    obtain ⟨t,c,h,h'⟩ := i.support
    exact ⟨t,c,h,fun W hw ne => h' W hw (right_ne_zero_of_smul ne)⟩

end

/-! ## Products -/

theorem kVac_prod (u : A × A) : kVac u = kVac u.1 * kVac u.2 := by
  have n : Nat.card (Cart.Index (A × A)) = Nat.card (Cart.Index A) + Nat.card (Cart.Index A) :=
    Nat.card_sum
  have e (v : A) : ExpOK (-pairZ v v / 2) :=
    .of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pairZ_self_nonneg v)) (by norm_num))
  rw [kVac,kVac,kVac,n,pow_add,pairZ_prod,neg_add,add_div,K.exp_add (e _) (e _),
    ← KC.ofK_mul]
  congr 1
  ac_rfl

/-- Interchange grouping by leg with grouping by position/momentum. -/
def turn (v : (A × A) × (A × A)) : (A × A) × (A × A) :=
  ((v.1.1,v.2.1),(v.1.2,v.2.2))

theorem orth_turn : KOrth (turn (A := A)) := by
  intro u v
  simp only [pairZ_prod, turn]
  exact add_add_add_comm ..

theorem seed_prod (w) (u : A × A) :
    seed (turn w) u = seed w.1 u.1 * seed w.2 u.2 := by
  simp only [seed, weylShift, turn, pairZ_prod, kVac_prod, Prod.fst_sub,
    Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, KC.phase_add, smul_eq_mul]
  ac_rfl

theorem face (x : Rad) : view x = eye x := by
  funext Z j
  rw [eye_apply, eye_scalar]
  rfl

theorem volume_tensor {f g : A → B} (hf : SoftZ f) (hg : SoftZ g)
    (L : B →ₗ[K] B →ₗ[K] B) :
    (∫ᶻ z : A × A, L (f z.1) (g z.2)) = L (∫ᶻ x, f x) (∫ᶻ y, g y) := by
  rw [volumeZ_prod (hf.tensor hg L).integrableZ]
  simp only [← map_integralZ]
  exact (map_integralZ _ _ (L.flip _)).symm

/-- Two polarization slots. -/
def comb (a b : Hel) : HH := fun i j => a i * b j

theorem eye_pair {x y : Rad} (hx : SoftZ x) (hy : SoftZ y) (w) :
    eye (pair x y) (turn w) = comb (eye x w.1) (eye y w.2) := by
  funext i j
  simp only [comb, eye_apply, pair]
  simp only [eye, smul_eq_mul, seed_prod, map_mul]
  simp only [mul_mul_mul_comm _ _ (x _ i)]
  exact volume_tensor ((soft_seed w.1).conj.mul (hx.apply _))
    ((soft_seed w.2).conj.mul (hy.apply _)) (LinearMap.mul K KC)

theorem kip_comb (a b c d) : kip (comb a b) (comb c d) = kip a c * kip b d := by
  simp only [comb, kip_pi, kip_kc, map_mul, Finset.sum_mul]
  simp only [Finset.mul_sum]
  simp only [mul_mul_mul_comm _ _ (c _)]

theorem knorm_comb (a b) : knorm (comb a b) = knorm a * knorm b := by
  have h := kip_comb a b a b
  rw [kip_self, kip_self, kip_self, ← KC.ofK_mul] at h
  rw [knorm, KC.ofK_injective h, K.sqrt_mul (pairZ_self_nonneg _)]
  rfl

theorem eye_pair_support {x y : Rad} (hx : SoftZ x) (hy : SoftZ y)
    {w} (h : eye (pair x y) w ≠ 0) :
    eye x (turn w).1 ≠ 0 ∧ eye y (turn w).2 ≠ 0 := by
  replace h : eye (pair x y) (turn (turn w)) ≠ 0 := h
  rw [eye_pair hx hy] at h
  constructor <;> intro e <;> apply h <;> funext i j <;> simp [comb,e]

end Wave.WStable.Fan

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
