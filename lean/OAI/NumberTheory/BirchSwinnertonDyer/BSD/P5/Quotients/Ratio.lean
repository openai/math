module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Quotients.Orbits
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Weight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Relative
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Coupled
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Chosen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RelativeFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Atomic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Base.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Ray
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic

/-!
# Quotients on arriving branches, before sign and absolute Lie descent
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P5.Quotients

open Common CategoryTheory
open scoped Classical
local notation "Ω" => AlgebraicClosure ℚ

open AV

/-! ## Orbit weights plus rank -/

/-- Additive invariant respecting equal-rank geometric comparisons. -/
structure Comparisons (b : AV ℚ → ℝ) : Prop where
  pi : ∀ {ι : Type} [Fintype ι] (S : ι → AV ℚ), b (AV.pi S) = ∑ i, b (S i)
  congr : ∀ {A A' : AV ℚ}, A.GeomIsogenous A'.toGS → A.rank = A'.rank → b A = b A'

abbrev Parameters := ℝ × (Orbit → ℝ)

def price (p : Parameters) (A : AV ℚ) : ℝ :=
  A.rank * p.1 + total p.2 (multiplicities A)

-- As in OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.RelativeSamples.
private lemma rank_pi {ι : Type} [Fintype ι] (A : ι → AV ℚ) :
    (AV.pi A).rank = ∑ i, (A i).rank := by
  have : ∀ i, Module.Finite ℤ ((A i).pts ℚ) := fun _ => AV.mordellWeil ..
  calc (AV.pi A).rank
    _ = _ := ((AV.pi A).finrank_tensor_pts ℚ).symm
    _ = _ := (TensorProduct.piRight ℤ ℚ ℚ (fun i => (A i).pts ℚ)).finrank_eq
    _ = _ := by rw [Module.finrank_pi_fintype]; simp_rw [AV.finrank_tensor_pts]

lemma comparisons_price (p : Parameters) : Comparisons (price p) where
  pi S := by
    unfold price
    rw [(geoWeight_total p.2).pi S, rank_pi, Nat.cast_sum, Finset.sum_mul,
      Finset.sum_add_distrib]
  congr h e := congrArg₂ (· + ·) (by rw [e]) ((geoWeight_total p.2).congr h)

variable {A B E F : AV ℚ}

lemma rank_parameter (p : Parameters) (h : E.GeomIsogenous F.toGS)
    (e : E.rank = 0) (f : F.rank = 1) :
    price p F - price p E = p.1 := by
  have z := (geoWeight_total p.2).congr h
  simp [price, z, e, f]

def unrank (b : AV ℚ → ℝ) (t : ℝ) (A : AV ℚ) : ℝ := b A - A.rank * t

variable {b : AV ℚ → ℝ}

lemma Comparisons.unrank_geo (hb : Comparisons b) (h : E.GeomIsogenous F.toGS)
    (e : E.rank = 0) (f : F.rank = 1) :
    GeoWeight (unrank b (b F - b E)) where
  pi S := by simp [unrank, rank_pi, hb.pi, Finset.sum_sub_distrib, Finset.sum_mul]
  congr {A B} g := by
    wlog lt : B.rank ≤ A.rank
    · exact (this hb h e f g.symm (le_of_not_ge lt)).symm
    obtain ⟨n,r⟩ := Nat.exists_eq_add_of_le lt
    let S (i : Option (Fin n)) : AV ℚ := Option.casesOn i A (fun _ => E)
    let T (i : Option (Fin n)) : AV ℚ := Option.casesOn i B (fun _ => F)
    have eq : b (AV.pi S) = b (AV.pi T) :=
      hb.congr (GS.GeomIsogenous.pi (by rintro (_|_) <;> assumption))
        (by simp [rank_pi,Fintype.sum_option,S,T,r,e,f])
    simp [hb.pi,Fintype.sum_option,S,T] at eq
    unfold unrank
    rw [r,Nat.cast_add]
    linear_combination eq

/-- All and only parameters occur, uniquely. -/
theorem comparisons_iff : Comparisons b ↔ ∃! p, b = price p := by
  constructor
  · intro hb
    obtain ⟨E,F,h,e,f⟩ : ∃ E F, P6.Interpolation.Coupled E F :=
      ⟨_,_,P6.Star.coupled_five⟩
    let t := b F.toAV - b E.toAV
    have u : GeoWeight (unrank b t) := hb.unrank_geo h e f
    obtain ⟨W,w,uniq⟩ := weights_unique u
    refine ⟨(t, W), ?_, ?_⟩
    · funext A
      simp [price, ← w, unrank]
    · rintro ⟨r,V⟩ rfl
      have z : t = r := rank_parameter (r,V) h e f
      refine Prod.ext z.symm (uniq V (fun A => ?_))
      simp [unrank,z,price]
  · rintro ⟨p,rfl,-⟩
    exact comparisons_price p

/-! ## Application to δ -/

open P4

variable (B : Basin) {K : Type} [Field K] [NumberField K]

/-- The orbit weights in the relative formula. -/
def charge (o : Orbit) : ℝ := B.δ o.rep

lemma δ_sum (A : AV K) (i : K →+* Ω) :
    B.δ (A.bc i) = total (charge B) (multiplicities A) := by
  rw [multiplicities_eq A i]
  exact weight_eq B.overWeight_δ _

lemma degree_eq_price : (fun A : AV ℚ => B.degree A.toGS) = price (0, charge B) := by
  funext A
  simp [price, ← δ_sum B A (algebraMap ℚ Ω), B.δ_bc_rat]

lemma charge_orbit {A : AV Ω} (h : A.Simple) : charge B (orbit h) = B.δ A :=
  weight_conjugate B.overWeight_δ (conjugate_rep h).symm

lemma charge_calibrate {A : AV K} (h : A.Simple) (i : K →+* Ω) (z : B.δ (A.bc i) = 0)
    (o : Orbit) (ho : multiplicities A o ≠ 0) : charge B o = 0 :=
  weight_calibrate B.overWeight_δ h i z o.simple (by rwa [o.rep_eq])

end BSD.P5.Quotients

namespace BSD.P5.Quotients

open Common CategoryTheory
open scoped Classical
local notation "Ω" => AlgebraicClosure ℚ

open P4 Behavior Set Filter Metric
open scoped Topology unitInterval

variable (B : Basin) {K M : Type} [Field K] [NumberField K] [Places K]
  [Field M] [NumberField M] [Places M]

/-- Leading coefficients on arrivals, in the z-variable (no phase choice).
We take paths all the way to zero. This doesn't change the set:
`Arriving.arrives` extends every arrival in a small punctured disk to the
center with the right order. -/
def Coefficient (A : AV K) (c : ℂ) : Prop :=
  ∃ (a : ℂ) (γ : Path a 0) (F : I → ℂ → ℂ), 1/2 < a.re ∧ Branch A.euler.L γ F ∧
    iteratedDeriv A.rank (F 1) 0 / A.rank.factorial = c

def correction (A : AV K) : ℝ := B.degree (A.res ℚ).toGS
def expected (A : AV K) : ℝ := A.B * Real.exp (correction B A)

lemma core (A : AV K) :
    ∃ P, Global P A.euler.L (1/2) A.rank (expected B A) :=
  exists_global_relative B A

lemma expected_pos (A : AV K) : 0 < expected B A :=
  (core B A).choose_spec.toBase.pos

lemma exists_coefficient (A : AV K) : ∃ c, Coefficient A c := by
  obtain ⟨a,γ,F,ha,-,h⟩ := (core Basin.chosen A).choose_spec.exists_branch
  exact ⟨_,a,γ,F,ha,h,rfl⟩

lemma coefficient_norm {A : AV K} {c : ℂ} (hc : Coefficient A c) :
    ‖c‖ = expected B A := by
  obtain ⟨a,γ,F,ha,h,rfl⟩ := hc
  obtain ⟨ε,hε,e⟩ := (core B A).choose_spec.arrives
  obtain ⟨u,hu,-,he,hF⟩ := e γ F ha (mem_ball_self hε) h
  rw [HasLead.iteratedDeriv_lead (hu _ (mem_ball_self hε)) hF, he]

omit [Places K] in
lemma correction_eq (A : AV K) (i : K →+* Ω) :
    correction B A = Module.finrank ℚ K * B.δ (A.bc i) :=
  (B.δ_bc A i).symm

lemma coefficient_iff {A : AV K} (i : K →+* Ω) {c : ℂ} (hc : Coefficient A c) :
    ‖c‖ = A.B ↔ B.δ (A.bc i) = 0 := by
  rw [coefficient_norm B hc, expected, correction_eq B A i]
  have h : (Module.finrank ℚ K : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr Module.finrank_pos).ne'
  conv_lhs => rhs; rw [← mul_one A.B]
  rw [mul_right_inj' A.B_ne_zero, Real.exp_eq_one_iff, mul_eq_zero, or_iff_right h]

/-- The BSD coefficient formula in modulus is known along at least
one arrival for a simple AV over a number field, containing a
geometric isogeny factor from the orbit. -/
def Calibrated (o : Orbit) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Places K)
    (A : AV K) (c : ℂ), A.Simple ∧ multiplicities A o ≠ 0 ∧ Coefficient A c ∧ ‖c‖ = A.B

lemma calibration {o : Orbit} (ho : Calibrated o) : charge B o = 0 := by
  obtain ⟨K,_,_,_,A,c,s,m,hc,e⟩ := ho
  let i := (IsAlgClosed.lift : K →ₐ[ℚ] Ω).toRingHom
  exact charge_calibrate B s i ((coefficient_iff B i hc).mp e) o m

/-- Calibrated geometric factors. -/
def Covered (A : AV K) : Prop := ∀ o, multiplicities A o ≠ 0 → Calibrated o

omit [Places K] in
lemma covered_δ {A : AV K} (h : Covered A) (i : K →+* Ω) :
    B.δ (A.bc i) = 0 := by
  rw [δ_sum,total_eq]
  refine Finset.sum_eq_zero fun o ho => ?_
  simp [calibration B (h o (Finsupp.mem_support_iff.mp ho))]

theorem covered_arriving {A : AV K} (h : Covered A) :
    Arriving A.euler.L (1/2) A.rank A.B := by
  simpa [expected,correction_eq Basin.chosen A (IsAlgClosed.lift : K →ₐ[ℚ] Ω).toRingHom,
    covered_δ Basin.chosen h] using (core Basin.chosen A).choose_spec.toArriving

/-- Elliptic orbits from ℚ are covered. -/
lemma covered_ec (E : EC ℚ) : Covered E.toAV := by
  intro o ho
  obtain ⟨c,hc⟩ := exists_coefficient E.toAV
  refine ⟨ℚ,inferInstance,inferInstance,inferInstance,E.toAV,c,
    AV.simple_of_dim E.dim_eq_one,ho,hc,?_⟩
  rw [coefficient_iff Basin.chosen (algebraMap ℚ Ω) hc,Basin.δ_bc_rat,degree_ec]

/-- Tower. -/
theorem tower [Algebra K M] {A : AV K} {c d : ℂ}
    (h : Coefficient A c) (g : Coefficient (A.bc (algebraMap K M)) d) :
    ‖d‖ / ‖c‖ ^ Module.finrank K M =
      (A.bc (algebraMap K M)).B / A.B ^ Module.finrank K M := by
  let i := (IsAlgClosed.lift : M →ₐ[ℚ] Ω).toRingHom
  have e : correction Basin.chosen (A.bc (algebraMap K M)) =
      Module.finrank K M * correction Basin.chosen A := by
    rw [correction_eq _ _ i, correction_eq _ _ (i.comp (algebraMap K M)),
      ← Module.finrank_mul_finrank ℚ K M,Nat.cast_mul,mul_comm (Module.finrank ℚ K : ℝ),
      mul_assoc]
    rfl
  rw [coefficient_norm Basin.chosen h, coefficient_norm Basin.chosen g, expected, expected,
    e, Real.exp_nat_mul,mul_pow,mul_div_mul_right _ _ (by positivity)]

/-! ## Quotient coefficient formula -/

structure Item where
  K : Type
  [field : Field K]
  [nf : NumberField K]
  [places : Places K]
  A : AV K
  n : ℤ

attribute [instance] Item.field Item.nf Item.places

variable {ι : Type*} [Fintype ι] (t : ι → Item)

def quotient (z : ℂ) : ℂ := ∏ i, (t i).A.euler.L z ^ (t i).n

def ord : ℤ := ∑ i, (t i).A.rank * (t i).n

def predicted : ℝ := ∏ i, (t i).A.B ^ (t i).n

lemma predicted_pos : 0 < predicted t := Finset.prod_pos fun i _ => zpow_pos (t i).A.B_pos _

def balance (o : Orbit) : ℤ :=
  ∑ i, (t i).n * Module.finrank ℚ (t i).K * multiplicities (t i).A o

/-- Zero exponent-sum for each orbit on which the discrepancy doesn't vanish. -/
def Balanced : Prop := ∀ o, charge B o ≠ 0 → balance t o = 0

lemma cancel (h : Balanced B t) :
    ∑ i, (t i).n * correction B (t i).A = 0 := by
  let S := Finset.univ.biUnion (fun i => (multiplicities (t i).A).support)
  have e (i) : correction B (t i).A = Module.finrank ℚ (t i).K *
      ∑ o ∈ S, multiplicities (t i).A o * charge B o := by
    let j : (t i).K →ₐ[ℚ] Ω := IsAlgClosed.lift
    have s : (multiplicities (t i).A).support ⊆ S :=
      fun _ g => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,g⟩
    rw [correction_eq _ _ j.toRingHom,δ_sum,total_eq,Finsupp.sum_of_support_subset _ s _ (by simp)]
  simp_rw [e, ← mul_assoc, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun o _ => ?_
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  have := show (balance t o : ℝ) * charge B o = 0 by
    by_cases g : charge B o = 0 <;> [simp [g]; simp [h o g]]
  simpa [balance] using this

lemma predict (h : Balanced B t) :
    ∏ i, expected B (t i).A ^ (t i).n = predicted t := by
  have exp_zpow (x : ℝ) (n : ℤ) : Real.exp x ^ n = Real.exp (n * x) := by
    rw [← Real.exp_log (zpow_pos (Real.exp_pos x) n),Real.log_zpow,Real.log_exp]
  simp_rw [expected, mul_zpow, exp_zpow]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, cancel B t h, Real.exp_zero, mul_one]
  rfl

/-- Equation (quotient-coefficient), in terms of leading coefficients on
any branches arriving for the individual factors. -/
theorem ratio (h : Balanced B t) (c : ι → ℂ) (hc : ∀ i, Coefficient (t i).A (c i)) :
    ‖∏ i, (c i) ^ (t i).n‖ = predicted t := by
  simp_rw [norm_prod, norm_zpow]
  simp_rw [show ∀ i, ‖c i‖ = _ from fun i => coefficient_norm B (hc i)]
  exact predict B t h

end BSD.P5.Quotients

namespace BSD.P5.Quotients

open Common P4 P3.Potential Behavior Set Filter Metric Real
open scoped Topology unitInterval ComplexOrder

/-- Continuation on the chart off a finite set;
**all arrivals**, even by paths outside the chart, have the specified
order and Laurent leading modulus. -/
structure Landing (L : ℂ → ℂ) (m : ℤ) (b : ℝ) : Prop where
  continues : ∃ E : Set ℂ, E.Finite ∧
    ∀ {a z : ℂ} (γ : Path a z), 1/2 < a.re →
      (∀ t, γ t ∈ Chart.region (1/2) \ E) → ∃ F, Branch L γ F
  arrives : ∃ ε : ℝ, 0 < ε ∧
    ∀ {a z : ℂ} (γ : Path a z) (F : I → ℂ → ℂ),
      1/2 < a.re → z ∈ ball 0 ε → z ≠ 0 → Branch L γ F →
      ∃ u, AnalyticOnNhd ℂ u (ball 0 ε) ∧ (∀ w ∈ ball 0 ε, u w ≠ 0) ∧ ‖u 0‖ = b ∧
        F 1 =ᶠ[𝓝 z] (fun w => w^m * u w)

variable {L : ℂ → ℂ} {m : ℤ} {b : ℝ}

private lemma of_clear {k r : ℕ} (hr : (r : ℤ) = k + m)
    (h : Arriving (fun z => z^k * L z) (1/2) r b) :
    Landing L m b where
  continues := by
    obtain ⟨E,hE,-,hc⟩ := h.continues
    refine ⟨insert 0 E, hE.insert _, ?_⟩
    intro a z γ ha hp
    obtain ⟨F,hF⟩ := hc γ ha (fun t => ⟨(hp t).1, fun hz => (hp t).2 (.inr hz)⟩)
    have hn (t) : γ t ≠ 0 := fun hz => (hp t).2 (.inl hz)
    refine ⟨fun t z => F t z / z^k, ?_, ?_, ?_⟩
    · have na : a ≠ 0 := by simpa using hn 0
      filter_upwards [hF.start,eventually_ne_nhds na] with w hw hw'
      rw [hw, mul_div_cancel_left₀ _ (pow_ne_zero k hw')]
    · exact fun t => (hF.analytic t).div (analyticAt_id.pow _) (pow_ne_zero k (hn t))
    · intro t
      filter_upwards [hF.coherent t] with u hu
      exact hu.div .rfl
  arrives := by
    obtain ⟨ε,hε,he⟩ := h.arrives
    refine ⟨ε,hε,?_⟩
    intro a z γ F ha hz hz0 hF
    have hF' : Branch (fun z => z^k * L z) γ (fun t w => w^k * F t w) :=
      ⟨.mul .rfl hF.start, fun t => (analyticAt_id.pow _).mul (hF.analytic t),
        fun t => (hF.coherent t).mono (fun _ h => .mul .rfl h)⟩
    obtain ⟨u,hu,hn,hb,e⟩ := he γ _ ha hz hF'
    refine ⟨u,hu,hn,hb,?_⟩
    filter_upwards [e,eventually_ne_nhds hz0] with w hw hw0
    rw [← zpow_natCast w r,hr,zpow_add₀ hw0,zpow_natCast,mul_assoc] at hw
    exact mul_left_cancel₀ (pow_ne_zero k hw0) hw

private lemma signed_of_clear {k r : ℕ} (hr : (r : ℤ) = k + m)
    (h : Arriving (fun z => z^k * L z) (1/2) r b) (hz : ZeroFree L)
    (hp : ∀ x : ℝ, 1/2 < x → 0 < L x) :
    HasLead L m b := by
  have hz' : ZeroFree (fun z => z^k * L z) := by
    obtain ⟨F,hF,hn,e⟩ := hz
    exact ⟨fun z => z^k * F z, (analyticOnNhd_id.pow _).mul hF, fun z hz =>
      mul_ne_zero (pow_ne_zero _ (Complex.ne_zero_of_re_pos hz)) (hn _ hz),
      fun z hz => by simp only [e hz]⟩
  obtain ⟨u,hu,e,hb⟩ := h.positive hz' (fun x hx =>
    mul_pos (pow_pos (show 0 < (x : ℂ) from by simpa using (show 0 < x by linarith)) k) (hp x hx))
  refine ⟨u,hu,fun z hz => ?_,hb⟩
  have hz' : z ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
  apply mul_left_cancel₀ (pow_ne_zero k hz')
  dsimp only at e
  rw [e z hz,hr,zpow_add₀ hz',zpow_natCast,mul_assoc]

/-! ## Cleared products of potentials -/

private def half : Set ℂ := {z | 1/2 < z.re}

private def Good (L : ℂ → ℂ) (m : ℤ) (b : ℝ) : Prop :=
  0 < b ∧ AnalyticOnNhd ℂ L half ∧ (∀ z ∈ half, L z ≠ 0) ∧
  ∃ P, Atomic P ∧ AEOn P (fun z => log ‖L z‖) half ∧
    residue P 0 = m ∧ regular P 0 = log b

private lemma Good.mul {L' m' b'} (h : Good L m b) (g : Good L' m' b') :
    Good (fun z => L z * L' z) (m+m') (b*b') := by
  obtain ⟨hb,ha,hn,P,hp,e,r,s⟩ := h
  obtain ⟨hb',ha',hn',Q,hq,e',r',s'⟩ := g
  refine ⟨mul_pos hb hb', ha.mul ha', fun z hz => mul_ne_zero (hn z hz) (hn' z hz),
    P+Q,hp.add hq,?_,?_,?_⟩
  · have op : IsOpen half := Chart.isOpen_half _
    filter_upwards [e,e',MeasureTheory.ae_restrict_mem op.measurableSet] with z hu hv hz
    rw [Pi.add_apply,hu,hv,norm_mul,
      log_mul (norm_ne_zero_iff.mpr (hn z hz)) (norm_ne_zero_iff.mpr (hn' z hz))]
  · rw [(hp 0 trivial).residue_add (hq _ trivial), r, r', Int.cast_add]
  · rw [(hp 0 trivial).regular_add (hq _ trivial), s, s', log_mul hb.ne' hb'.ne']

private lemma Good.zpow (h : Good L m b) (n : ℤ) :
    Good (fun z => L z ^ n) (m*n) (b^n) := by
  obtain ⟨hb,ha,hn,P,hp,e,r,s⟩ := h
  refine ⟨zpow_pos hb _, ha.zpow hn, fun z hz => zpow_ne_zero _ (hn z hz),
    (n : ℝ) • P,hp.smul _,?_,?_,?_⟩
  · filter_upwards [e] with z hu
    rw [Pi.smul_apply,smul_eq_mul,hu,norm_zpow,log_zpow]
  · rw [(hp 0 trivial).residue_smul, r, Int.cast_mul, mul_comm]
  · rw [(hp 0 trivial).regular_smul, s, log_zpow]

private lemma good_id : Good (fun z => z) 1 1 := by
  refine ⟨one_pos, analyticOnNhd_id, ?_, _, ?_, .refl .., ?_, ?_⟩
  · intro z (hz : 1/2 < z.re)
    exact Complex.ne_zero_of_re_pos (by linarith)
  · simpa using atomic_log_norm_sub 0
  · simpa using (AtomicAt.log_norm_sub (z := 0)).2.1
  · simpa using (AtomicAt.log_norm_sub (z := 0)).2.2

private lemma Good.clear (h : Good L m b) :
    ∃ (k r : ℕ), (r : ℤ) = k + m ∧ Arriving (fun z => z^k * L z) (1/2) r b := by
  let k := (-m).toNat
  let r := m.toNat
  have e : (r : ℤ) = k + m := by unfold k r; omega
  have g := (good_id.zpow k).mul h
  simp [← e] at g
  obtain ⟨hb,a,n,P,p,l,r₀,s₀⟩ := g
  exact ⟨k,r,e,Base.arriving ⟨p,a,n,l,r₀,s₀,hb⟩⟩

private lemma good_prod {ι : Type*} {f : ι → ℂ → ℂ} {m : ι → ℤ} {b : ι → ℝ}
    (s : Finset ι) (h : ∀ i, Good (f i) (m i) (b i)) :
    Good (fun z => ∏ i ∈ s, f i z) (∑ i ∈ s, m i) (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using good_id.zpow 0
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i).mul ih

/-! ## Quotient formula -/

variable (B : Basin) {ι : Type*} [Fintype ι] (t : ι → Item)

private lemma good_quotient (h : Balanced B t) :
    Good (quotient t) (ord t) (predicted t) := by
  rw [← predict B t h]
  refine good_prod (f := fun i z => (t i).A.euler.L z ^ (t i).n)
    Finset.univ fun i => Good.zpow ?_ (t i).n
  obtain ⟨P,H⟩ := core B (t i).A
  exact ⟨H.pos,H.analytic,H.nonzero,P,H.atomic,H.match_ae,
    by rw [H.residue_zero]; simp,H.regular_zero⟩

lemma quotient_pos (x : ℝ) (hx : 1/2 < x) : 0 < quotient t x :=
  Finset.prod_pos fun i _ => zpow_pos
    ((t i).A.eulerCompatible.good.L_pos (t i).A.eulerCompatible.isReal (by linarith)) _

/-- Laurent leading modulus, on *every* arrival of the quotient. -/
theorem quotient_landing (h : Balanced B t) :
    Landing (quotient t) (ord t) (predicted t) := by
  obtain ⟨_,_,e,a⟩ := (good_quotient B t h).clear
  exact of_clear e a

/-- If the quotient itself has zerofree continuation, the positive branch. -/
theorem quotient_zeroFree (h : Balanced B t) (hz : ZeroFree (quotient t)) :
    HasLead (quotient t) (ord t) (predicted t) := by
  obtain ⟨_,_,e,a⟩ := (good_quotient B t h).clear
  exact signed_of_clear e a hz (quotient_pos t)

end BSD.P5.Quotients

end OAI.NumberTheory.BirchSwinnertonDyer
