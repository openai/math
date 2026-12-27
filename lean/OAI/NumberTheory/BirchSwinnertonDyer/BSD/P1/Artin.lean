module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Padding
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.EnergyDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Count
import OAI.NumberTheory.BirchSwinnertonDyer.Bounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.FourierTransform
import OAI.NumberTheory.BirchSwinnertonDyer.Test
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Window

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1


open Common Interpolation
open scoped Matrix.Norms.Frobenius

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

/-- The Fourier matrices match to the required orders. -/
def ArtinMatch (P f : Gal(K/ℚ) → ℝ → ℝ) : Prop :=
  ∀ (r : Irr Gal(K/ℚ)) (y : ℝ) (k : ℕ), k < mult r y →
    iteratedDeriv k (fourier r P) (center y) =
    iteratedDeriv k (fourier r f) (center y)

/-- Maximum of multiplicities at the node. -/
def maxMult (y : ℝ) : ℕ :=
  Finset.univ.sup fun r : Irr Gal(K/ℚ) => mult r y

lemma mult_le_max {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (r : Irr Gal(K/ℚ)) (y : ℝ) : mult r y ≤ maxMult K y :=
  Finset.le_sup (f := fun r => mult r y) (Finset.mem_univ r)

lemma maxMult_neg (y : ℝ) : maxMult K (-y) = maxMult K y := by
  have h (u : ℝ) : maxMult K (-u) ≤ maxMult K u := by
    refine Finset.sup_le fun r _ => ?_
    rw [← mult_star]
    exact mult_le_max ..
  exact (h y).antisymm (by simpa using h (-y))

lemma maxMult_le_sum (y : ℝ) :
    maxMult K y ≤ ∑ r : Irr Gal(K/ℚ), mult r y := by
  exact Finset.sup_le fun _ hr => Finset.single_le_sum (f := fun r => mult r y)
    (fun _ _ => Nat.zero_le _) hr

lemma maxMult_sparse : ∃ D : ℝ, 0 < D ∧ LogSparse (maxMult K) D := by
  obtain ⟨D,hD,h⟩ := mult_density K
  refine ⟨D,hD,⟨hD,?_⟩⟩
  intro u s hs
  refine le_trans (Finset.sum_le_sum fun y _ => Nat.cast_le.mpr (maxMult_le_sum K y))
    (h u s fun y hy => ?_)
  obtain ⟨_,_⟩ := hs y hy
  exact abs_le.mpr ⟨by linarith,by linarith⟩

variable {K} {a B : ℝ} {P f : Gal(K/ℚ) → ℝ → ℝ}

lemma ArtinMatch.packetEq (h : ArtinMatch K P f) : PacketEq K P f := by
  intro r y hy
  simpa using h r y 0 (Nat.pos_of_ne_zero hy)

lemma center_sub_half (y : ℝ) : center y - 1/2 = iy y := by rw [center,iy]; ring

section
variable {G : Type} [Group G] [Finite G] {g : G → ℝ → ℝ}

lemma HasDecay.fourier_analyticAt (hg : HasDecay a g)
    (r : Irr G) {s : ℂ} (hs : |s.re - 1/2| < a) : AnalyticAt ℂ (fourier r g) s :=
  analyticAt_fourierC r (fun j => (hg.ofReal.laplaceAt (by simpa using hs) j).analyticAt)

lemma HasDecay.fourier_analyticAt_center (hg : HasDecay a g) (ha : 0 < a)
    (r : Irr G) (y : ℝ) : AnalyticAt ℂ (fourier r g) (center y) :=
  hg.fourier_analyticAt r (by simpa)

lemma HasDecay.fourier_jet (hg : HasDecay a g) (ha : 0 < a)
    (r : Irr G) (y : ℝ) (k : ℕ) :
    iteratedDeriv k (fourier r g) (center y) =
      r.fourier (jet g y k) := by
  rw [fourier, iteratedDeriv_fourierC, center_sub_half]
  · rfl
  rw [center_sub_half]
  exact fun j => (hg.ofReal.laplaceAt (iy_ok ha _) j).analyticAt

lemma HasDecay.fourier_rapid (hg : HasDecay a g) (ha : 0 < a)
    (r : Irr G) (k : ℕ) (y : ℝ) :
    ‖fourier r g (center y)‖ ≤
      √r.d * (2/a * 3^k) * decayNorm a k g / (1 + |y|)^k := by
  rw [mul_assoc (√r.d), mul_div_assoc, fourier, fourierC, center_sub_half]
  refine norm_finiteFourier_le r fun j => (le_div_iff₀' (by positivity)).mpr ?_
  have h := hg.ofReal.laplace_rapid ha (z := iy y) (by simp) k j
  rw [sub_zero] at h
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left (hg.norm_ofReal _) (by positivity)))
  gcongr
  norm_num
  simp [iy]

end

/-- The spectral sum converges (a nonnegative family per representation;
there are only finitely many representations). -/
def SpectralEnergyConverges (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (f : Gal(K/ℚ) → ℝ → ℝ) : Prop :=
  ∀ r : Irr Gal(K/ℚ),
    Summable fun y : ℝ => (mult r y : ℝ) * ‖fourier r f (center y)‖ ^ 2

lemma spectralEnergy_bound (ha : 0 < a)
    (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ B > 0, ∀ f : Gal(K/ℚ) → ℝ → ℝ, HasDecay a f →
      SpectralEnergyConverges K f ∧ spectralEnergy K f ≤ B * decayNorm a 2 f ^ 2 := by
  let c (r : Irr Gal(K/ℚ)) := √r.d * (2/a * 3^2)
  let h (r : Irr Gal(K/ℚ)) (y : ℝ) := mult r y / (1+|y|)^2 * c r ^ 2
  have h0 (r) (y) : 0 ≤ h r y := by unfold h; positivity
  refine ⟨(∑ r, ∑' y, h r y) / 2 + 1,
    add_pos_of_nonneg_of_pos (by positivity) zero_lt_one, fun f hf => ?_⟩
  have cost (r) (y) :
      mult r y * ‖fourier r f (center y)‖ ^ 2 ≤ h r y * decayNorm a 2 f ^ 2 := by
    unfold h
    rw [mul_assoc, ← mul_pow, div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
    gcongr
    refine (hf.fourier_rapid ha r 2 y).trans ?_
    have hd := decayNorm_nonneg a 2 f
    gcongr
    nlinarith [abs_nonneg y]
  have sm (r) : Summable fun y => h r y * decayNorm a 2 f ^ 2 :=
    ((mult_summable r).mul_right _).mul_right _
  have conv : SpectralEnergyConverges K f :=
    fun r => (sm r).of_nonneg_of_le (fun y => by positivity) (cost r)
  refine ⟨conv, le_trans ?_
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))⟩
  rw [div_mul_eq_mul_div, spectralEnergy, Finset.sum_mul]
  gcongr with r
  rw [← tsum_mul_right]
  exact (conv r).tsum_le_tsum (cost r) (sm r)

lemma HasDecay.spectralEnergyConverges (hf : HasDecay a f) (ha : 0 < a) :
    SpectralEnergyConverges K f := by
  obtain ⟨_,_,h⟩ := spectralEnergy_bound ha K
  exact (h f hf).1

lemma Interpolation.JetMatch.artinMatch (h : JetMatch (maxMult K) P f)
    (hB : 0 < B) (hP : HasDecay B P) (ha : 0 < a) (hf : HasDecay a f) :
    ArtinMatch K P f := by
  intro r y k hk
  rw [hP.fourier_jet hB, hf.fourier_jet ha]
  have hj := h y k (hk.trans_le (mult_le_max r y))
  by_cases hy : y = 0
  · subst y
    have hr : r ≠ 1 := by rintro rfl; rw [mult_one_zero] at hk; omega
    have he : jet P 0 k - jet f 0 k = fun _ => jet P 0 k 1 - jet f 0 k 1 :=
      funext fun i => sub_eq_sub_iff_sub_eq_sub.mpr (hj.diff i 1)
    rw [← sub_eq_zero, ← map_sub, he, finiteFourier_constant_zero hr]
  · exact congrArg r.fourier (funext (hj.eq hy))

variable (K)

theorem Interpolation.padding_artin {C : ℝ} (ha : 0 < a) (hB : a ≤ B)
    (hC : 0 < C) :
    ∃ (k : ℕ) (M : ℕ → ℝ), (∀ j, 0 < M j) ∧
      ∀ {E : Set ℝ} {T : ℝ}, Room E T C →
      ∀ {f : Gal(K/ℚ) → ℝ → ℝ}, HasDecay a f →
        ∃ P, Interpolant B E (maxMult K) f P ∧
          (∀ i j, f i = f j → P i = P j) ∧
          ∀ j, decayNorm B j (shift (-T) P) ≤
            M j * Real.exp (a*|T|) * decayNorm a (j+k) f := by
  obtain ⟨D,hD,hm⟩ := maxMult_sparse K
  obtain ⟨δ,hδ⟩ := hm.exists_zeroGap
  obtain ⟨k,H,M,-,hM,h⟩ := padding.{0} ha hB hC hD
  exact ⟨k,fun j => M j * Real.exp (H/δ),fun j => mul_pos (hM j) (Real.exp_pos _),
    fun hE _ hf => h (maxMult_neg K) hm hδ hE hf⟩

/-! ## Prescribing one mass -/

open MeasureTheory Set Filter Real

variable {K} {c w : ℝ}

section
variable {J : Type*} {g h : J → ℝ → ℝ}

lemma HasDecay.integrable_mass (hg : HasDecay B g) (hw : |w| < B) (j : J) :
    Integrable fun x => Real.exp (w*x) * g j x := by
  have h := (hg.ofReal.laplaceAt (z:= w) hw j).integrable
  simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul] at h
  exact h.re

variable [Finite J]

lemma HasDecay.mass_add (hg : HasDecay B g) (hh : HasDecay B h) (hw : |w| < B) :
    mass (g+h) w = mass g w + mass h w := by
  let := Fintype.ofFinite J
  simp only [mass_def, Pi.add_apply, mul_add, integral_add (hg.integrable_mass hw _)
    (hh.integrable_mass hw _), Finset.sum_add_distrib]

variable [Nonempty J]

lemma HasDecay.mass_pos (hg : HasDecay B g) (hw : |w| < B) (hn : 0 ≤ g)
    {x : ℝ} {j : J} (hx : 0 < g j x) : 0 < mass g w := by
  let := Fintype.ofFinite J
  have h (j : J) : 0 ≤ fun x => Real.exp (w*x) * g j x :=
    fun x => mul_nonneg (exp_pos _).le (hn _ _)
  rw [mass_def,Nat.card_eq_fintype_card]
  refine mul_pos (by positivity) (Finset.sum_pos' (fun j _ => integral_nonneg (h j))
    ⟨j, Finset.mem_univ j, integral_pos_of_integrable_nonneg_nonzero ?_
      (hg.integrable_mass hw j) (h j) (mul_pos (exp_pos _) hx).ne'⟩)
  exact (continuous_const.mul continuous_id').rexp.mul (hg.smooth j).continuous

lemma mass_le_center (hg : HasDecay B g) (hw : |w| < B)
    (T : ℝ) :
    mass g w ≤ exp (w*T) * (decayNorm B 0 (shift (-T) g) * (2 / (B-|w|))) := by
  let := Fintype.ofFinite J
  have hB := sub_pos.mpr hw
  rw [mass_def,Nat.card_eq_fintype_card, inv_mul_le_iff₀ (by positivity)]
  rw [← Finset.card_univ, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ (fun j _ => ?_)
  rw [← integral_add_right_eq_self _ T]
  simp_rw [add_comm _ T, mul_add, exp_add, mul_assoc]
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  simp_rw [add_comm T, ← sub_neg_eq_add _ T]
  have h := (hg.shift (-T)).ofReal.norm_laplace hw (z:=w) le_rfl j
  rw [laplace_ofReal, Complex.norm_real, Real.norm_eq_abs] at h
  refine (le_abs_self _).trans (h.trans ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((hg.shift (-T)).norm_ofReal 0) (by positivity)

end

namespace Interpolation

variable {C T : ℝ} {E : Set ℝ}

/-- A nonnegative null test nonzero somewhere, by padding a negative bump. -/
lemma exists_null (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (hB : 0 < B) (hC : 0 < C) (hE : Room E T C) :
    ∃ H, Interpolant B E (maxMult K) (0 : Gal(K/ℚ) → ℝ → ℝ) H ∧
      ∃ x, 0 < H 1 x := by
  obtain ⟨u,_,hu⟩ := hE 4 (by norm_num)
  let g : Gal(K/ℚ) → ℝ → ℝ := shift u (cutSignal (fun _ => sech B) 0)
  have hg : HasDecay B g := ((hasDecay_sech B).cut _).shift u
  obtain ⟨_,_,_,h⟩ := padding_artin K (half_pos hB) (half_le_self hB.le) hC
  obtain ⟨P,hP,_⟩ := h hE ((hg.mono (half_le_self hB.le)).neg)
  refine ⟨g+P,⟨hg.add hP.decay,add_nonneg ?_ hP.nonneg,?_,?_⟩,u,
    add_pos_of_pos_of_nonneg ?_ (hP.nonneg 1 u)⟩
  · exact fun _ _ => mul_nonneg (cutoff.nonneg ..) (sech_pos ..).le
  · intro j x hx
    have hzero : cutoff 0 (x-u) = 0 := by
      by_contra hn
      have := abs_lt.mp (cutoff.support hn)
      exact hx (hu ⟨by linarith,by linarith⟩)
    simp [g,shift,cutSignal,hzero,hP.zero j x hx]
  · simpa using JetMatch.refl.add hP.jets hB hg hg hP.decay hg.neg
  · simp [g,cutSignal,cutoff.one, sech_pos]

lemma raise_mass (hw : |w| < B) (hC : 0 < C) (hE : Room E T C)
    (hP : Interpolant B E (maxMult K) f P) (hc : mass P w ≤ c) :
    ∃ Q, Interpolant B E (maxMult K) f Q ∧ mass Q w = c := by
  have hB := (abs_nonneg _).trans_lt hw
  obtain ⟨H,hH,x,hx⟩ := exists_null K hB hC hE
  have hpos := hH.decay.mass_pos hw hH.nonneg hx
  let d := (c - mass P w) / mass H w
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hc) hpos.le
  refine ⟨P + d • H,⟨hP.decay.add (hH.decay.const_smul d),
    add_nonneg hP.nonneg (fun j x => mul_nonneg hd (hH.nonneg j x)),?_,?_⟩,?_⟩
  · intro j x hx
    simp [hP.zero j x hx,hH.zero j x hx]
  · refine JetMatch.trans ?_ hP.jets
    simpa using JetMatch.refl.add (hH.jets.smul d) hB hP.decay hP.decay
      (hH.decay.const_smul d) (by simp; exact .zero)
  · rw [hP.decay.mass_add (hH.decay.const_smul d) hw, mass_smul, show d = _ from rfl,
      div_mul_cancel₀ _ hpos.ne', add_sub_cancel]

variable (left : Bool)

abbrev halfline (left : Bool) (T : ℝ) : Set ℝ :=
  if left then Iic T else Ici T

abbrev weight (left : Bool) : ℝ :=
  if left then 1/2 else -(1/2)

lemma room_halfline (T : ℝ) : Room (halfline left T) T 1 := by
  cases left; exact .Ici _; exact .Iic _

private lemma abs_weight : |weight left| = 1/2 := by cases left <;> norm_num [weight]

private lemma choose_T (ha : a < 1/2) (hc : 0 < c) (T₀ M : ℝ) :
    ∃ T, halfline left T ⊆ halfline left T₀ ∧
      exp (weight left*T) * exp (a*|T|) * M < c := by
  have h := (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr ha))).mul_const M
  rw [zero_mul] at h
  obtain ⟨u,hu,hu'⟩ := ((eventually_ge_atTop |T₀|).and (h.eventually (Iio_mem_nhds hc))).exists
  have hu0 := (abs_nonneg _).trans hu
  cases left
  · refine ⟨u,Ici_subset_Ici.mpr ((le_abs_self T₀).trans hu),?_⟩
    rw [← exp_add,abs_of_nonneg hu0, show weight false*u+a*u = (a-1/2)*u by
      simp [weight]; ring]
    exact hu'
  · refine ⟨-u,Iic_subset_Iic.mpr (abs_le.mp hu).1,?_⟩
    rw [← exp_add,abs_neg,abs_of_nonneg hu0, show weight true*(-u)+a*u = (a-1/2)*u by
      simp [weight]; ring]
    exact hu'

lemma padding_mass (T₀ : ℝ) (ha : 0 < a) (hB : 1/2 < B) (hc : 0 < c)
    (hf : HasDecay a f) :
    ∃ P, Interpolant B (halfline left T₀) (maxMult K) f P ∧ mass P (weight left) = c := by
  let a' := min a (1/4)
  have ha' : 0 < a' := by unfold a'; positivity
  have ha'' : a' < 1/2 := (min_le_right ..).trans_lt (by norm_num)
  obtain ⟨k,M,_,h⟩ := padding_artin K ha' (ha''.trans hB).le zero_lt_one
  obtain ⟨T,hT,hc'⟩ := choose_T left ha'' hc T₀ (M 0 * decayNorm a' (0+k) f * (2 / (B-
    |weight left|)))
  obtain ⟨P,hP,-,hp⟩ := h (room_halfline left T) (hf.mono (min_le_left ..))
  have hw : |weight left| < B := (abs_weight left).trans_lt hB
  have hsmall : mass P (weight left) < c := by
    have hB' := sub_pos.mpr hw
    refine (mass_le_center hP.decay hw T).trans_lt ?_
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hp 0) (by positivity)) (exp_pos _).le)
      ((le_of_eq (by ring)).trans_lt hc')
  obtain ⟨Q,hQ,hm⟩ := raise_mass hw zero_lt_one (room_halfline left T) hP hsmall.le
  exact ⟨Q,{ hQ with zero := fun j x hx => hQ.zero j x (mt (@hT x) hx) },hm⟩

end Interpolation
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
