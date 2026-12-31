module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseOscAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierSpace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseCompactness
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreAnalysis

/-!
# Proofs for `OscTheory`

1. Nonstationary phase via a low-pass multiplier
2. Fresnel integral, normalization by Fourier
3. Localized stationary phase
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

-- Internal lemmas: keep uniform parameter lists

set_option linter.unusedSectionVars false

noncomputable section

section
namespace OscProof

open Filter
open scoped ComplexConjugate Fast
open Classical
attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory] [FourierTheory]
  [Pack.LinChangeTheory] [Zoom]

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-! ## Nonstationarity test: large gradient -/

theorem hol_of_slow {ψ : A → K} {x : A} {q : ℝ} (h : Hol ψ (disc q x))
    (hp : ∀ y ∈ disc q x, Price 0 (ψ y - ψ x)) :
    Hol (fun y => KC.phase (ψ y)) (disc q x) := by
  apply (hol_phase (ψ x)).comp h
  intro y hy
  simpa only [mem_disc, sub_self, sub_zero] using (h.sub (.const (ψ x))).mapsTo_disc hp hy

theorem dual (L : A →ₗ[K] K) : ∃ ξ, ∀ v, pairZ ξ v = L v := by
  let := Fintype.ofFinite (Cart.Index A)
  refine ⟨Cart.coord.symm fun i => L (Cart.unit i), fun v => ?_⟩
  rw [pairZ_comm, pairZ_eq, LinearEquiv.apply_symm_apply]
  simpa only [map_sum, map_smul, smul_eq_mul] using congrArg L (Cart.sum_coord v)

theorem by_phase {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Module KC B] [IsScalarTower K KC B] {φ : A → K} {f : A → B} {x : A} {p q r : ℝ}
    (hr : r ≤ q) (hq : 0 ≤ p + 2 * (q - r)) (h : Hol φ (disc r x))
    (hp : ∀ y ∈ disc r x, Price p (φ y - φ x)) (hf : Hol f (disc q x))
    {v} (hv : Price 0 v) (hn : ¬ Price (-q) (difZ φ x v)) :
    NonstationaryZ q (fun y => KC.phase (φ y) • f y) x := by
  have ha : HolAt φ x := ⟨_, h⟩
  obtain ⟨ξ, hξ⟩ := dual ha.difZLinear
  simp only [HolAt.difZLinear_apply] at hξ
  refine .of_demod (ξ := ξ) (fun he => hn ?_) ?_
  · simpa only [hξ, add_zero] using he.pairZ hv
  simp only [← mul_smul, ← KC.phase_add]
  apply Hol.smul' (hol_of_slow ?_ ?_) hf
  · exact (.add (.neg (.linear .id (pairZLinear ξ))) (h.mono (disc_anti hr)))
  · intro y hy
    rw [show -pairZ ξ y + φ y - (-pairZ ξ x + φ x) =
          φ y - φ x - (pairZ ξ y - pairZ ξ x) by abel, ← pairZ_sub_right, hξ]
    have hb := (h.sub (.const (φ x))).price_sub_difZ_disc hp (disc_anti hr hy)
      (mem_disc.mp hy).price
    simpa only [ha.difZ_sub (.const _), difZ_const, sub_self, sub_zero] using hb.mono hq

variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {s r q b : ℝ}

local notation "dimZ" X:max => (Nat.card (Cart.Index X) : ℝ)

/-! ## Frequency cutoff and convolution kernel -/

def cut (r : ℝ) (ξ : A) : KC := KC.ofK (radialCutZ (-r) ξ)
def kernel (r : ℝ) : A → KC := fourierZ (cut r)

theorem band_cut (r : ℝ) : PhaseBand r (-r) (cut (A := A) r) := by
  simpa only [neg_neg] using! (phaseBand_radialCutZ (A := A) (-r)).ofK

theorem band_kernel (r : ℝ) : PhaseBand (-r) r (kernel (A := A) r) :=
  (band_cut r).fourierZ

include R

theorem support_kernel {x : A} (h : kernel r x ≠ 0) : Price r x := by
  simpa only [neg_neg] using (band_kernel r).support x h

theorem price_kernel (r : ℝ) (x : A) : Price (-(dimZ A * r)) (kernel r x) := by
  simpa only [zero_add, mul_neg] using!
    price_fourierZ (band_cut r).lifts (band_cut r).support
      (fun ξ => (price_radialCutZ _ ξ).ofK) x

theorem fourier_kernel (r : ℝ) (ξ : A) : fourierZ (kernel r) ξ = cut r ξ := by
  rw [kernel, (band_cut r).softZ.fourierZ_fourierZ]
  simp only [cut, radialCutZ_neg]

theorem kernel_real (r : ℝ) (x : A) : KC.ofK (kernel r x).re = kernel r x := by
  have h : conj (kernel r x) = kernel r x := by
    rw [kernel, conj_fourierZ, show (fun y : A => conj (cut r y)) = cut r by
      funext y; simp [cut]]
    rw [← fourierZ_reflect (band_cut r).lifts (band_cut r).boundSupportZ]
    simp only [cut, radialCutZ_neg]
    rfl
  have := congrArg KC.im h
  rw [KC.conj_im, neg_eq_self] at this
  ext <;> simp [this]

/-! ## Low-pass multiplier -/

section
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  {S : Type} [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
  [Module KC B] [IsScalarTower K KC B] {f : A → B}

def window (r : ℝ) (f : A → B) (ξ : A) : B := cut r ξ • fourierZ f ξ
def pass (r : ℝ) (f : A → B) : A → B := fourierInvZ (window r f)

theorem soft_window (hf : Lifts f) (hc : BoundSupportZ f) (r : ℝ) :
    SoftZ (window r f) := by
  obtain ⟨p, hp⟩ := id hc
  have h := (band_cut (A := A) r).mono le_rfl (le_max_left _ (-p))
  apply PhaseBand.softZ (h.smul_of_left (lifts_fourierZ hf hc) _)
  exact (hol_fourierZ_iff hf hc).mpr fun x hx =>
    (hp x hx).mono (neg_le.mp (le_max_right _ _))

theorem soft_pass (hf : Lifts f) (hc : BoundSupportZ f) (r : ℝ) :
    SoftZ (pass r f) :=
  (soft_window hf hc r).fourierInvZ

theorem fourier_pass (hf : Lifts f) (hc : BoundSupportZ f) (r : ℝ) :
    fourierZ (pass r f) = window r f :=
  (soft_window hf hc r).fourierZ_fourierInvZ

theorem volume_pass (hf : Lifts f) (hc : BoundSupportZ f) (r : ℝ) :
    ∫ᶻ x, pass r f x = ∫ᶻ x, f x := by
  apply smul_right_injective B (fourierScale_pos A).ne'
  dsimp only
  rw [← fourierZ_zero_index, ← fourierZ_zero_index, fourier_pass hf hc]
  simp [window, cut]

theorem absorb (hf : Lifts f) (hc : BoundSupportZ f) (h : r < q) :
    pass r (pass q f) = pass r f := by
  apply congrArg fourierInvZ
  funext ξ
  rw [window, fourier_pass hf hc, window, window]
  by_cases he : cut r ξ = 0
  · simp only [he, zero_smul]
  simp [cut, radialCutZ_one (((band_cut r).support ξ he).high (neg_lt_neg h))]

theorem convolution (hf : Lifts f) (hc : BoundSupportZ f) (r : ℝ) (x : A) :
    pass r f x = fourierScale A • ∫ᶻ y, kernel r (y - x) • f y := by
  have hk := (band_kernel (A := A) r).softZ
  have ht := hk.translate (-x)
  simp only [sub_eq_add_neg]
  change _ = fourierScale A •
    ∫ᶻ y, LinearMap.lsmul KC B (kernel r (y + -x)) (f y)
  rw [← fourierZ_zero_index, fourierZ_bilin_of_support _ ht.lifts ht.boundSupportZ
    hf hc ht.fourierZ.boundSupportZ]
  have hw := soft_window hf hc r
  rw [pass, fourierInvZ, ← fourierZ_reflect hw.lifts hw.boundSupportZ, fourierZ_apply]
  simp only [window, fourierZ_translate hk.lifts hk.boundSupportZ, fourier_kernel,
    zero_sub, pairZ_neg_right, cut, radialCutZ_neg]
  congr 1
  apply integralZ_congr'
  intro ξ _
  rw [pairZ_comm, ← smul_assoc]
  rfl

variable {x y c : A}

omit [Module KC B] [IsScalarTower K KC B] in
theorem support_bound (hs : ∀ x, f x ≠ 0 → Price s (x - c)) : BoundSupportZ f := by
  obtain ⟨p, hp⟩ := exists_price c
  exact ⟨min s p, fun x he => by
    simpa using ((hs x he).mono (min_le_left s p)).add (hp.mono (min_le_right s p))⟩

omit [Module KC B] [IsScalarTower K KC B] in
theorem price_int (hf : Lifts f) (hs : ∀ x, f x ≠ 0 → Price s (x - c))
    (hp : ∀ x, Price b (f x)) :
    Price (b + dimZ A * s) (∫ᶻ x, f x) := by
  rw [← volumeZ_translate c (hf.integrable_volumeZ (support_bound hs))]
  exact price_volumeZ (.post (.add .id (.const c)) hf) (fun _ => hp _)
    (fun x h => by simpa using hs _ h)

/-- Even if the action of `KC` on `B` is not price-compatible,
we have exact local preservation of bounds: kernel is real. -/
theorem price_pass (hf : Lifts f) (hc : BoundSupportZ f)
    (hp : ∀ y, Price r (y - x) → Price b (f y)) : Price b (pass r f x) := by
  rw [convolution hf hc]
  suffices Price ((-(dimZ A * r) + b) + dimZ A * r)
      (∫ᶻ y, kernel r (y - x) • f y) by
    apply ((ExactPrice.fourierScale A).price.smul this).mono
    exact le_of_eq (by ring)
  apply price_int (c := x)
  · exact .csmul (.post (.sub .id (.const x)) (band_kernel r).lifts) hf
  · exact fun y he => support_kernel fun e => he (by rw [e, zero_smul])
  · intro y
    by_cases he : kernel r (y - x) = 0
    · rw [he, zero_smul]
      exact Price.zero
    rw [← kernel_real, KC.ofK, algebraMap_smul]
    exact (price_kernel r (y - x)).re.smul (hp y (support_kernel he))

theorem support_pass (hf : Lifts f) (hs : ∀ y, f y ≠ 0 → Price s (y - c))
    (hr : s ≤ r) (x : A) (hx : pass r f x ≠ 0) :
    Price s (x - c) := by
  by_contra hn
  apply hx
  apply zero_of_price
  intro b
  apply price_pass hf (support_bound hs)
  intro y hy
  have : f y = 0 := by
    by_contra he
    exact hn ((hy.mono hr).sub_symm.sub_trans (hs y he))
  rw [this]
  exact Price.zero

/-! ## Local cancellation -/

theorem kill (hf : Lifts f) (hc : BoundSupportZ f) {ξ : A}
    (hξ : ¬ Price (-q) ξ)
    (h : ∀ z, f z ≠ 0 →
      Hol (fun y => KC.phase (-pairZ ξ y) • f y) (disc q z)) :
    ∫ᶻ y, f y = 0 := by
  let g (y : A) := KC.phase (pairZ (-ξ) y) • f y
  have hg : Lifts g := .csmul (.phase (.pairZ (.const (-ξ)) .id)) hf
  have hc' : BoundSupportZ g := by
    obtain ⟨p, hp⟩ := hc
    exact ⟨p, fun y he => hp y fun e => he (by simp [g, e])⟩
  have ha (x) : Hol g (disc q x) := by
    by_cases hx : ∀ z ∈ disc q x, f z = 0
    · exact (Hol.const 0).congr fun z hz => by simp [g, hx z hz]
    push Not at hx
    obtain ⟨z, hz, he⟩ := hx
    rw [← disc_eq hz]
    simpa only [g, pairZ_neg_left] using h z he
  by_contra hn
  suffices Price (-q) (-ξ) by exact hξ (neg_neg ξ ▸ this.neg)
  apply (hol_iff_fourierZ hg hc').mp ha
  unfold g
  rw [fourierZ_modulate, sub_self, fourierZ_zero_index]
  exact smul_ne_zero (fourierScale_pos A).ne' hn

theorem pass_zero (hf : Lifts f) (hc : BoundSupportZ f)
    {ξ : A} (hξ : ¬ Price (-q) ξ)
    (h : Hol (fun z => KC.phase (-pairZ ξ z) • f z) (disc r x))
    (hr : r < q) (hy : Price q (y - x)) : pass q f y = 0 := by
  rw [convolution hf hc, kill _ _ hξ, smul_zero]
  · intro z he
    have hz : z ∈ disc r x := mem_disc.mpr (((support_kernel fun e =>
      he (by rw [e, zero_smul])).sub_trans hy).high hr)
    rw [← disc_eq hz] at h
    have hk : Hol (fun w => kernel q (w - y)) (disc q z) := by
      apply ((band_kernel q).hol (z - y)).comp (.sub .id (.const y))
      intro w hw
      simpa only [mem_disc, sub_sub_sub_cancel_right] using hw
    exact (hk.smul' (h.mono (disc_anti hr.le))).congr (fun _ _ => smul_comm ..)
  · exact .csmul (.post (.sub .id (.const y)) (band_kernel q).lifts) hf
  · exact support_bound fun z he => support_kernel fun e => he (by rw [e, zero_smul])

/-! ## A point witnessing large contributions at every scale -/

theorem compact_ball (s : ℝ) (c : A) :
    ∃ C, CompactZ C ∧ ∀ x, Price s (x - c) → x ∈ C := by
  have h : BoundSupportZ (fun x => if Price s (x - c) then (1:K) else 0) :=
    support_bound fun x he => Classical.by_contradiction fun h => he (ite_eq_right h)
  obtain ⟨C, hc, -, hC⟩ := h.hasCompactSupport
  exact ⟨C, hc, fun x hx => hC _ trivial (by simp [hx])⟩

theorem chain_finite (hf : Lifts f) (hs : ∀ x, f x ≠ 0 → Price s (x - c))
    (hn : ¬ Price (b + dimZ A * s) (∫ᶻ x, f x)) (F : Finset ℝ) (hr : ∀ q ∈ F, s ≤ q) :
    ∃ x, ¬ Price b (f x) ∧
      ∀ q ∈ F, ∃ y, Price q (y - x) ∧ ¬ Price b (pass q f y) := by
  induction F using Finset.induction_on_max generalizing f with
  | empty =>
    obtain ⟨x, hx⟩ := not_forall.mp (mt (price_int hf hs) hn)
    exact ⟨x, hx, by simp⟩
  | insert q F hmax ih =>
    have hc := support_bound hs
    -- First find a chain for `pass q f`. Then descend locally to `f`.
    have hrq := hr q (Finset.mem_insert_self ..)
    obtain ⟨y, hy, hyF⟩ := ih (soft_pass hf hc q).lifts (support_pass hf hs hrq)
      (by rwa [volume_pass hf hc]) (fun _ hi => hr _ (Finset.mem_insert_of_mem hi))
    have h := mt (price_pass hf hc) hy
    push Not at h
    obtain ⟨x, hxy, hx⟩ := h
    refine ⟨x, hx, fun r hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact ⟨y, hxy.sub_symm, hy⟩
    obtain ⟨z, hzy, hz⟩ := hyF r hi
    rw [absorb hf hc (hmax r hi)] at hz
    exact ⟨z, hzy.sub_trans (hxy.sub_symm.mono (hmax r hi).le), hz⟩

theorem chain (hf : Lifts f) (hs : ∀ x, f x ≠ 0 → Price s (x - c))
    (hn : ¬ Price (b + dimZ A * s) (∫ᶻ x, f x)) :
    ∃ x, Low b (f x) ∧
      ∀ q : ℚ, s ≤ q → ∃ y, Price q (y - x) ∧ Low b (pass q f y) := by
  obtain ⟨C, hC, hw⟩ := compact_ball s c
  let P (q : ℚ) (x : A) :=
    Low b (f x) ∧ (s ≤ q → ∃ y ∈ C, Price q (y - x) ∧ Low b (pass q f y))
  suffices ∃ x ∈ C, ∀ q, P q x by
    obtain ⟨x, -, h⟩ := this
    refine ⟨x, (h 0).1, fun q hq => ?_⟩
    obtain ⟨y, -, hy⟩ := (h q).2 hq
    exact ⟨y, hy⟩
  apply hC.countable_inter
  · intro q
    have h : DetectOn (C ×ˢ C) (fun p =>
        ¬ Price q (p.2 - p.1) ∨ High b (pass q f p.2)) :=
      .or (.not_price (.sub (.snd .id) (.fst .id)) _)
        (.high (.post (.snd .id) (soft_pass hf (support_bound hs) q).lifts) b)
    have h₁ : DetectOn C (fun x => High b (f x)) := .high (hf.mono (Set.subset_univ _)) b
    apply (h₁.or ((DetectOn.const (s ≤ q)).and (h.forall_compactZ hC))).congr
    intro x _
    simp only [P, Low, not_and_or, Classical.not_imp, not_exists, not_not]
    simp only [imp_iff_not_or]
  · intro F
    let F' := (F.filter (fun q : ℚ => s ≤ q)).image (fun q : ℚ => (q : ℝ))
    have hF : ∀ q ∈ F', s ≤ q := by
      intro _ h
      obtain ⟨_, hm, rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hm).2
    obtain ⟨x, hx, hxF⟩ := chain_finite hf hs hn F' hF
    have hxc := hs x (Low.of_not hx).ne_zero
    refine ⟨x, hw x hxc, fun q hq => ⟨.of_not hx, fun h => ?_⟩⟩
    obtain ⟨y, hy, he⟩ := hxF q (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hq, h⟩))
    exact ⟨y, hw y ((hy.mono h).sub_trans hxc), hy, .of_not he⟩

theorem nsp {f : A → B} {c : A} {a s : ℝ}
    (hf : Lifts f) (hs : ∀ x, f x ≠ 0 → Price s (x - c))
    (hn : ∀ x, ¬ Price a (f x) → ∃ q, NonstationaryZ q f x) :
    Price (a + dimZ A * s) (∫ᶻ x, f x) := by
  apply Price.close
  intro p hp
  by_contra he
  obtain ⟨x, hx, hw⟩ := chain (b := p - dimZ A * s) hf hs (by rwa [sub_add_cancel])
  obtain ⟨_, r, -, ξ, hξ, hg⟩ := hn x fun h => hx (h.high (sub_lt_iff_lt_add.mpr hp))
  have hc := support_bound hs
  rcases lt_or_ge r s with h|h
  · -- Whole support within witness disc.
    apply he
    rw [kill hf hc hξ]
    · exact Price.zero
    intro z hz
    have hd : z ∈ disc r x := mem_disc.mpr
      (((hs z hz).sub_trans (hs x hx.ne_zero).sub_symm).high h)
    rwa [disc_eq hd]
  · obtain ⟨u, hu, huξ⟩ := not_price_iff.mp hξ
    obtain ⟨q, hq, huq⟩ := exists_rat_btwn (lt_neg.mp hu)
    obtain ⟨y, hy, hl⟩ := hw q (h.trans hq.le)
    apply hl.ne_zero
    exact pass_zero hf hc (fun g => huξ (g.high (lt_neg.mp huq))) hg hq hy

theorem vanish (hf : Lifts f) (hs : BoundSupportZ f)
    (hn : ∀ x, f x ≠ 0 → ∃ q, NonstationaryZ q f x) :
    ∫ᶻ x, f x = 0 := by
  obtain ⟨s, hs⟩ := hs
  apply zero_of_price
  intro p
  rw [← sub_add_cancel p (dimZ A * s)]
  exact nsp hf (c := 0) (by simpa only [sub_zero] using hs)
    (fun x h => hn x <| (Low.of_not h).ne_zero)

end

/-! ## Fresnel integrals -/

def wave (H : A →ₗ[K] A) (x : A) : KC := KC.phase (quadZ H x)

theorem lifts_fresnel {D T : Type} [Reps D T] {H : D → A →ₗ[K] A} {s : Set D}
    (h : ∀ x, LiftsOn (fun d => H d x) s) : LiftsOn (fun d => fresnelZ (H d)) s := by
  simp only [fresnelZ_eq, ← fourierZ_zero_index, quadZ, div_eq_mul_inv]
  apply liftsOn_fourierZ _ _ (.const _)
  · have h₂ : LiftsOn (Prod.snd (β := A)) (s ×ˢ Set.univ) := .snd .id
    have hH : LiftsOn (fun p => H p.1 p.2) (s ×ˢ Set.univ) := by
      let := Fintype.ofFinite (Cart.Index A)
      have : LiftsOn (fun p => ∑ i, Cart.coord p.2 i • H p.1 (Cart.unit i)) (s ×ˢ Set.univ) :=
        .sum fun i _ => (h₂.coord.apply i).smul ((h _).comp (.fst .id) (fun _ hp => hp.1))
      exact this.congr (fun p _ => by simp_rw [← map_smul, ← map_sum, Cart.sum_coord])
    exact .smul (h₂.post (lifts_radialCutZ _)) (.phase ((hH.pairZ h₂).mul (.const _)))
  · exact ⟨_, fun d _ x he => radialCutZ_support fun e => he (by rw [e, zero_smul])⟩

theorem lifts_wave (H : A →ₗ[K] A) : Lifts (wave H) := by
  unfold wave
  simp only [quadZ, div_eq_mul_inv]
  exact .phase (.mul (.pairZ (.linear .id H) .id) (.const _))

variable {H : A →ₗ[K] A}

theorem hol_wave (h : MorseZ H) {x : A} (hx : Price 0 x) :
    Hol (wave H) (disc 0 x) := by
  have hq {y} (hy : Price 0 y) : Price 0 (quadZ H y) := by simpa using h.price_quadZ hy
  apply hol_of_slow
  · unfold quadZ
    simp only [div_eq_mul_inv]
    exact .mul (.bilinear (.linear .id H) .id pairZLinear) (.const _)
  · exact fun y hy => (hq (by simpa using (mem_disc.mp hy).price.add hx)).sub (hq hx)

theorem square (h : MorseZ H) (x y : A) :
    KC.phase (-pairZ (H x) y) * wave H y = wave H (y - x) * conj (wave H x) := by
  simp only [wave, KC.conj_phase, ← KC.phase_add]
  rw [show y - x = -x + y by abel, h.quadZ_add, map_neg, pairZ_neg_left, quadZ_neg]
  congr 1
  abel

theorem nonstationary_wave (h : MorseZ H) {x : A} (hx : ¬ Price 0 x) :
    NonstationaryZ 0 (wave H) x := by
  refine .of_demod (ξ := H x) (by rwa [neg_zero, h.price_zero]) ?_
  simp only [smul_eq_mul, square h]
  apply Hol.mul _ (.const _)
  apply (hol_wave h Price.zero).comp (.sub .id (.const x))
  intro y hy
  simpa only [mem_disc, sub_zero] using hy

def burst (H : A →ₗ[K] A) (r : ℝ) (x : A) : KC := radialCutZ r x • wave H x

theorem int_burst (H : A →ₗ[K] A) (r : ℝ) : IntegrableZ (burst H r) volumeZ :=
  integrableZ_volumeZ.mpr ⟨(lifts_radialCutZ _).smul (lifts_wave H),
    r, fun x he => radialCutZ_support fun e => he (by rw [burst, e, zero_smul])⟩

theorem independent (h : MorseZ H) {χ : A → K} (hl : Lifts χ) (hc : BoundSupportZ χ)
    (ha : ∀ x, Hol χ (disc 0 x)) (hp : ∀ x, Price 0 x → χ x = 1) :
    fresnelZ H = fourierScale A • ∫ᶻ x, χ x • wave H x := by
  have hr : (-1 : ℝ) < 0 := neg_one_lt_zero
  have hi : IntegrableZ (fun x => (radialCutZ (-1) x - χ x) • wave H x) volumeZ := by
    simp only [sub_smul]
    apply (int_burst H (-1)).sub
    obtain ⟨r, hc⟩ := hc
    exact integrableZ_volumeZ.mpr ⟨hl.smul (lifts_wave H),
      r, fun x he => hc x fun e => he (by simp only [e, zero_smul])⟩
  obtain ⟨h₁, h₂⟩ := integrableZ_volumeZ.mp hi
  rw [fresnelZ_eq]
  congr 1
  change (∫ᶻ x, radialCutZ (-1) x • wave H x) = _
  rw [← sub_eq_zero, ← integralZ_sub]
  simp only [← sub_smul]
  apply vanish h₁ h₂
  intro x he
  have hx : ¬ Price 0 x :=
    fun hx => he (by rw [radialCutZ_one (hx.high hr), hp x hx, sub_self, zero_smul])
  exact ⟨0, (nonstationary_wave h hx).smul
    (((hol_radialCutZ _ x).mono (disc_anti hr.le)).sub (ha x))⟩

/-! ## Normalization via the low-pass multiplier

Take a wide burst. Near zero it is regular; the multiplier at width 1
therefore reconstructs its value at zero. On the other hand, in the frequency
region seen by this multiplier we have an exact Fourier transform formula
by completing the square.
-/

theorem band_burst (h : MorseZ H) : PhaseBand 0 0 (burst H 0) where
  lifts := (integrableZ_volumeZ.mp (int_burst H 0)).1
  support x he := by
    rw [neg_zero]
    exact radialCutZ_support fun e => he (by rw [burst, e, zero_smul])
  hol x := by
    by_cases hx : Price 0 x
    · exact (hol_radialCutZ _ x).smul (hol_wave h hx)
    apply (Hol.const 0).congr
    intro y hy
    have : radialCutZ 0 y = 0 := by
      by_contra he
      exact hx (by simpa using (mem_disc.mp hy).price.sub_symm.add (radialCutZ_support he))
    rw [burst, this, zero_smul]

theorem reconstruct (h : MorseZ H) {r : ℝ} (hr : r < 0) :
    pass 1 (burst H r) 0 = 1 := by
  have hb := band_burst h
  have hw : window 1 (burst H 0) = fourierZ (burst H 0) := by
    funext ξ
    rw [window]
    by_cases he : fourierZ (burst H 0) ξ = 0
    · rw [he, smul_zero]
    simp [cut, radialCutZ_one ((hb.fourierZ.support _ he).high (neg_lt_neg zero_lt_one))]
  have hn : pass 1 (burst H 0) 0 = 1 := by
    rw [pass, hw, hb.softZ.fourierInvZ_fourierZ]
    simp [burst, wave]
  obtain ⟨hl, hc⟩ := integrableZ_volumeZ.mp (int_burst H r)
  refine Eq.trans ?_ hn
  rw [convolution hl hc, convolution hb.lifts hb.boundSupportZ]
  simp only [sub_zero]
  congr 1
  apply integralZ_congr'
  intro y _
  by_cases he : kernel 1 y = 0
  · rw [he, zero_smul, zero_smul]
  have hy := (support_kernel he).high zero_lt_one
  rw [burst, burst, radialCutZ_one hy, radialCutZ_one (hy.mono hr.le)]

theorem fourier_burst (h : MorseZ H) {r : ℝ} (hr : r < 0)
    {x : A} (hx : High r x) :
    fourierZ (burst H r) (H x) = fresnelZ H * conj (wave H x) := by
  let χ (y : A) := radialCutZ r (y + x)
  have hb := (phaseBand_radialCutZ r).translate (a := x) (by simpa using hx.price)
  have hi : IntegrableZ (fun y => χ y • wave H y) volumeZ :=
    integrableZ_volumeZ.mpr ⟨hb.lifts.smul (lifts_wave H), _,
      fun y he => hb.support y fun e => he (by simp only [χ, e, zero_smul])⟩
  have he := independent h (χ := χ) hb.lifts hb.boundSupportZ
    (fun y => (hb.hol y).mono (disc_anti hr.le))
    (fun y hy => radialCutZ_one ((hy.high hr).add hx))
  rw [he, ← volumeZ_translate (-x) hi, smul_mul_assoc, ← integralZ_mul_const_c, fourierZ_apply]
  congr 1
  apply integralZ_congr'
  intro y _
  simp only [burst, smul_eq_mul, χ, ← sub_eq_add_neg, sub_add_cancel, mul_smul_comm,
    smul_mul_assoc, square h]

theorem normalization (h : MorseZ H) :
    KC.normSq (fresnelZ H) = |LinearMap.det H|⁻¹ := by
  let w := window 1 (burst H (-2))
  have hi := int_burst H (-2)
  have ⟨hl, hc⟩ := integrableZ_volumeZ.mp hi
  have at_zero : fourierScale A • (∫ᶻ ξ, w ξ) = 1 := by
    have t := reconstruct h (r := -2) (by norm_num)
    rwa [pass, fourierInvZ, neg_zero, fourierZ_zero_index] at t
  have cv : (∫ᶻ x, w (H x)) = |LinearMap.det H|⁻¹ • (∫ᶻ ξ, w ξ) :=
    Pack.volumeZ_comp_linearEquiv (soft_window hl hc 1).integrableZ h.equiv
  let χ := fun x => radialCutZ (-1) (H x)
  have hw (x) : w (H x) = fresnelZ H * conj (χ x • wave H x) := by
    change cut 1 (H x) • _ = _
    by_cases he : χ x = 0
    · have : cut 1 (H x) = 0 := by
        change KC.ofK (χ x) = 0
        simp [he]
      simp [this, he]
    have hx := h.price_iff.mp (radialCutZ_support he)
    rw [fourier_burst h (by norm_num) (hx.high (by norm_num))]
    simp only [cut, χ, smul_eq_mul, KC.smul_def, map_mul, KC.conj_ofK]
    rw [mul_left_comm]
  have hχ : fresnelZ H = fourierScale A • ∫ᶻ x, χ x • wave H x := by
    apply independent h
    · exact .post (.linear .id H) (lifts_radialCutZ _)
    · exact ⟨_, fun x he => h.price_iff.mp (radialCutZ_support he)⟩
    · intro x
      apply (hol_radialCutZ (-1) (H x)).comp (.linear .id H)
      intro y hy
      exact mem_disc.mpr (by
        rw [← map_sub, h.high_iff]
        exact (mem_disc.mp hy).mono (by norm_num))
    · exact fun x hx => radialCutZ_one ((h.price_iff.mpr hx).high (by norm_num))
  apply KC.ofK_injective
  rw [← KC.mul_conj]
  calc
    _ = fourierScale A • ∫ᶻ x, w (H x) := by
      simp only [hw, integralZ_const_mul_c, ← conj_integralZ]
      rw [← mul_smul_comm]
      congr 1
      rw [hχ]
      simp [KC.smul_def]
    _ = _ := by rw [cv, smul_comm, at_zero, KC.smul_def, mul_one]

/-! ## Core estimate

If the same integral value is obtained for all cutoffs shrinking down to
`Price 0`, its price is controlled by the integrand on that core.
-/

section
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  {S : Type} [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S] {f : A → B} {a : ℝ}

theorem widen (hl : Lifts f) (hp : ∀ x, Price 0 x → Price a (f x)) (hb : b < a) :
    ∃ q < (0 : ℝ), ∀ x, Price q x → Price b (f x) := by
  obtain ⟨C, hC, hw⟩ := compact_ball (-1) (0 : A)
  simp only [sub_zero] at hw
  let P (i : Set.Iio (0:ℚ)) (x : A) := ¬ Price i.val x ∨ High b (f x)
  have hd (i) : DetectOn C (P i) :=
    .or (.not_price .id _) (.high (hl.mono (Set.subset_univ _)) _)
  have hm (x : A) (_ : x ∈ C) : Monotone (fun i => P i x) :=
    fun _ _ h => Or.imp_left fun hn hpx => hn (hpx.mono (Rat.cast_le.mpr h))
  have hc (x : A) (_ : x ∈ C) : ∃ i, P i x := by
    by_cases hx : Price 0 x
    · exact ⟨⟨-1, Set.mem_Iio.mpr neg_one_lt_zero⟩, .inr ((hp x hx).high hb)⟩
    obtain ⟨p, hp, hh⟩ := not_price_iff.mp hx
    obtain ⟨q, hpq, hq⟩ := exists_rat_btwn hp
    exact ⟨⟨q, Set.mem_Iio.mpr (by exact_mod_cast hq)⟩, .inl fun h => hh (h.high hpq)⟩
  obtain ⟨i, hi⟩ := hC.uniform_cover hd hm hc
  refine ⟨max (-1) i.val, max_lt neg_one_lt_zero ?_, fun x hx => ?_⟩
  · exact_mod_cast Set.mem_Iio.mp i.property
  · exact ((hi x (hw x (hx.mono (le_max_left ..)))).resolve_left
      (not_not.mpr (hx.mono (le_max_right ..)))).price

open scoped Topology in
theorem core_price (hl : Lifts f) (hp : ∀ x, Price 0 x → Price a (f x)) {v : B}
    (he : ∀ r < 0, v = fourierScale A • ∫ᶻ x, radialCutZ r x • f x) : Price a v := by
  apply Price.close
  intro p hpa
  obtain ⟨b, hpb, hba⟩ := exists_between hpa
  obtain ⟨q, hq, hw⟩ := widen hl hp hba
  have ht : Tendsto (fun r => b + dimZ A * r) (𝓝[<] (0:ℝ)) (𝓝 b) := by
    have h : Tendsto (fun r => r) (𝓝[<] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := b)).add
      ((tendsto_const_nhds (x := dimZ A)).mul h)
  obtain ⟨r, hrp, hr⟩ :=
    ((ht.eventually (lt_mem_nhds hpb)).and (Ioo_mem_nhdsLT hq)).exists
  rw [he r hr.2]
  have hv : Price (b + dimZ A * r) (∫ᶻ x, radialCutZ r x • f x) := by
    apply price_volumeZ ((lifts_radialCutZ r).smul hl)
    · intro x
      by_cases h : radialCutZ r x = 0
      · rw [h, zero_smul]
        exact Price.zero
      simpa using (price_radialCutZ r x).smul (hw x ((radialCutZ_support h).mono hr.1.le))
    · exact fun x hx => radialCutZ_support fun e => hx (by rw [e, zero_smul])
  apply ((ExactPrice.fourierScale A).price.smul hv).mono
  rw [zero_add]
  exact le_of_lt hrp

end

theorem independent_radial (h : MorseZ H) (hr : r < 0) :
    fresnelZ H = fourierScale A • ∫ᶻ x, radialCutZ r x • wave H x :=
  independent h (lifts_radialCutZ r) (phaseBand_radialCutZ r).boundSupportZ
    (fun x => (hol_radialCutZ r x).mono (disc_anti hr.le))
    (fun _ hx => radialCutZ_one (hx.high hr))

theorem stability {H H' : A →ₗ[K] A} {p : ℝ} (h : MorseZ H) (h' : MorseZ H')
    (hp : ∀ x, Price 0 x → Price p (H x - H' x)) :
    Price p (fresnelZ H - fresnelZ H') := by
  apply core_price ((lifts_wave H).sub (lifts_wave H'))
  · intro x hx
    apply Price.phase_sub
    rw [quadZ, quadZ, ← sub_div, ← pairZ_sub_left, div_eq_mul_inv]
    have ht : ExactPrice 0 (2 : K) := by
      simpa only [map_ofNat] using ExactPrice.real (c := 2) (by norm_num)
    simpa using ((hp x hx).pairZ hx).mul ht.inv.price
  · intro r hr
    simp only [independent_radial h hr, independent_radial h' hr,
      smul_sub, integralZ_sub]

/-! ## Stationary phase -/

section
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  {S : Type} [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

theorem change (x : A) {f : A → B} (hl : Lifts f) (hc : BoundSupportZ f)
    {τ : K} (hτ : τ ≠ 0) :
    (fourierScale A / |τ| ^ Nat.card (Cart.Index A)) • (∫ᶻ y, f y) =
      fourierScale A • ∫ᶻ z, f (τ • z + x) := by
  have hi : IntegrableZ (fun y => f (y + x)) volumeZ := by
    obtain ⟨p, hp⟩ := hc
    apply LiftsOn.integrable_volumeZ (.post (.add .id (.const x)) hl)
    exact support_bound (s := p) (c := -x) (fun y he => by simpa using hp _ he)
  rw [← volumeZ_translate x (hl.integrable_volumeZ hc), ← volumeZ_scale hi hτ, smul_smul,
    div_mul_cancel₀ _ (pow_ne_zero _ (abs_ne_zero.mpr hτ))]

variable [Module KC B] [IsScalarTower K KC B]

theorem localize {f : A → B} (hl : Lifts f) (hc : BoundSupportZ f)
    {τ : K} {t : ℝ} (hτ : ExactPrice t τ) {x : A}
    (hn : ∀ y, f y ≠ 0 → ¬ Price t (y - x) → NonstationaryZ t f y)
    (hr : r < 0) :
    (fourierScale A / |τ| ^ Nat.card (Cart.Index A)) • (∫ᶻ y, f y) =
      fourierScale A • ∫ᶻ z, radialCutZ r z • f (τ • z + x) := by
  let χ (y : A) := radialCutZ r (τ⁻¹ • (y - x))
  have hχ : Lifts χ := .post (.smul (.const _) (.sub .id (.const x))) (lifts_radialCutZ r)
  have ha (y) : Hol χ (disc t y) := by
    apply (hol_radialCutZ r (τ⁻¹ • (y - x))).comp (.smul (.const _) (.sub .id (.const x)))
    intro z hz
    rw [mem_disc, ← smul_sub, sub_sub_sub_cancel_right]
    exact (hτ.inv.price.smul_high (mem_disc.mp hz)).mono (by simpa using hr.le)
  have hs (c : A → K) : BoundSupportZ (fun y => c y • f y) := by
    obtain ⟨p, hp⟩ := hc
    exact ⟨p, fun y he => hp y fun e => he (by simp only [e, smul_zero])⟩
  have hv : (∫ᶻ y, (1 - χ y) • f y) = 0 := by
    apply vanish (((LiftsOn.const 1).sub hχ).smul hl) (hs _)
    intro y he
    refine ⟨t, (hn y (fun e => he (by rw [e, smul_zero])) ?_).smul (.sub (.const _) (ha y))⟩
    intro hy
    have e : χ y = 1 :=
      radialCutZ_one ((hτ.inv.price.smul hy).high (by simpa using hr))
    exact he (by rw [e, sub_self, zero_smul])
  simp only [sub_smul, one_smul, integralZ_sub, sub_eq_zero] at hv
  rw [hv, change x (hχ.smul hl) (hs χ) hτ.ne_zero]
  simp only [χ, add_sub_cancel_right, inv_smul_smul₀ hτ.ne_zero]

theorem stationary {f : A → B} {x : A} {H : A →ₗ[K] A} {τ : K} {t a : ℝ} {b : B}
    (hl : Lifts f) (hc : BoundSupportZ f)
    (h : MorseZ H) (hτ : ExactPrice t τ)
    (hp : ∀ y, Price t (y - x) →
      Price a (f y - wave H (τ⁻¹ • (y - x)) • b))
    (hn : ∀ y, f y ≠ 0 → ¬ Price t (y - x) → NonstationaryZ t f y) :
    Price a ((fourierScale A / |τ| ^ Nat.card (Cart.Index A)) • (∫ᶻ y, f y)
      - fresnelZ H • b) := by
  have hg : Lifts (fun z => f (τ • z + x) - wave H z • b) :=
    .sub (.post (.add (.smul (.const _) .id) (.const _)) hl) ((lifts_wave H).csmul (.const _))
  apply core_price hg
  · intro z hz
    simpa only [add_sub_cancel_right, inv_smul_smul₀ hτ.ne_zero] using
      hp (τ • z + x) (by simpa using hτ.price.smul hz)
  · intro r hr
    simp only [smul_sub, integralZ_sub]
    rw [localize hl hc hτ hn hr, independent_radial h hr, smul_assoc,
      ← integralZ_csmul_const]
    simp only [smul_assoc]

end

end OscProof
end

public theorem makeOscTheory [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
    [FourierTheory] [Pack.LinChangeTheory] : OscTheory where
  nonstationaryZ_of_phase := @OscProof.by_phase _ _ _ _ _ _
  price_volumeZ_of_nonstationary := @OscProof.nsp _ _ _ _ _ _
  fresnelZ_eq_volume := @OscProof.independent _ _ _ _ _ _
  normSq_fresnelZ := @OscProof.normalization _ _ _ _ _ _
  price_sub_fresnelZ := @OscProof.stability _ _ _ _ _ _
  liftsOn_fresnelZ := @OscProof.lifts_fresnel _ _ _ _ _ _
  stationaryZ := @OscProof.stationary _ _ _ _ _ _

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.ZoomCalc.makeOscTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
