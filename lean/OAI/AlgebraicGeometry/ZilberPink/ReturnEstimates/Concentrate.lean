module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ParameterChoice
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ProjectionCost
import all OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration.Probes
import all OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration.PolynomialMeasure
import all OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration.SimultaneousLimits

/-!
# Explicit concentration cost

Adapted directly from OpenAI release MapConcentration Probe, Measure, Plant.
See credits throughout, including Shared.Grid and Arith.AlgHeight.GridInterpolation.
We expose parameter dependence, keeping some absolute constants
dependent on the complex field but on no other inputs (we'll be
applying this over the model's ℂ).
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodBounds MapConcentration
open scoped MvPolynomialNorm
open MvPolynomial

public def gridC (E : Type) [NontriviallyNormedField E] : ℝ :=
  (basisTree E).choose

public lemma gridC_nn : 0 ≤ gridC ℂ :=
  zero_le_one.trans (basisTree ℂ).choose_spec.1

@[expose] public def probeC (E : Type) [NontriviallyNormedField E] (n : ℕ) : ℝ :=
  4^n * (4^n * gridC E ^ n)

open Grid Finset in
theorem probes' (ι E : Type) [Fintype ι] [NontriviallyNormedField E] :
    ∃ M, M = probeC E (Fintype.card ι) ∧ 1 ≤ M ∧ ∀ d : ℕ, 0 < d →
      ∃ (J : Type) (_ : Fintype J) (u : J → ι → E),
        (Fintype.card J : ℝ) ≤ M ^ d ∧ (∀ j i, ‖u j i‖ ≤ 1/2) ∧
        ∀ P : MvPolynomial ι E, P.totalDegree ≤ d →
          ∀ b : ℝ, 0 ≤ b → (∀ j, ‖eval (u j) P‖ ≤ b) → ‖P‖ ≤ M ^ d * b := by
  classical
  let M := gridC E
  have cert := (basisTree E).choose_spec
  have hM : 1 ≤ M := cert.1
  have H := cert.2
  let s : ℝ := 4 ^ Fintype.card ι
  let t : ℝ := M ^ Fintype.card ι
  have hs : 1 ≤ s := one_le_pow₀ (by norm_num)
  have ht : 1 ≤ t := one_le_pow₀ hM
  have hst : 1 ≤ s * t := one_le_mul_of_one_le_of_one_le hs ht
  have hss : s ≤ s * (s * t) := le_mul_of_one_le_right (by positivity) hst
  refine ⟨s * (s*t), rfl, hs.trans hss, fun d hd => ?_⟩
  obtain ⟨I, iI, z, hdI, hI, hz, hzi, hL⟩ := H d hd
  have h4 : (Fintype.card I : ℝ) ≤ 4 ^ d := by
    have : Fintype.card I ≤ 4 ^ d := calc
      _ ≤ 2 * d := hI
      _ ≤ 2 ^ d * 2 ^ d :=
        Nat.mul_le_mul (le_self_pow₀ (by decide) hd.ne') Nat.lt_two_pow_self.le
      _ = _ := (mul_pow 2 2 d).symm
    exact_mod_cast this
  have hc : (Fintype.card (ι → I) : ℝ) ≤ s ^ d := by
    unfold s
    rw [Fintype.card_fun, Nat.cast_pow, pow_right_comm]
    exact pow_le_pow_left₀ (by positivity) h4 _
  refine ⟨ι → I, inferInstance, fun j i => z (j i),
    hc.trans (pow_le_pow_left₀ (by positivity) hss _), fun j i => hz _, ?_⟩
  intro P hP b hb hval
  rw [← mvL_interp (fun _ => hzi)
    (fun i => ((degreeOf_le_totalDegree P i).trans hP).trans_lt hdI)]
  rw [mul_pow, mul_assoc]
  apply sum_bound (by positivity) hc
  intro j
  rw [mul_comm _ b]
  refine (norm_mul_le ..).trans (mul_le_mul ?_ ?_ (norm_nonneg _) hb)
  · rw [norm_C]; exact hval j
  rw [mvL, mul_pow]
  have hc' : (Fintype.card (ι → Fin (Fintype.card I)) : ℝ) ≤ s ^ d := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using hc
  apply sum_bound (by positivity) hc'
  intro e
  unfold t
  rw [norm_monomial, norm_prod, pow_right_comm,
    ← card_univ (α := ι), ← prod_const]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => hL ..

open ReturnBounds Budget
open Real (exp)

public def paletteD : ℕ := (palette ℂ).choose

@[expose] public def lossC (n D : ℕ) (R : ℝ) : ℝ :=
  max (((6 * (n + 1 : ℝ)) ^ n) * 6 * D * R * (n+1)) (5000*R)

@[expose] public def probeR (n : ℕ) : ℝ := max 6 (probeC ℂ n)

@[expose] public def depth (n : ℕ) : ℕ := ⌈300 * probeR n * (n+1)⌉₊

@[expose] public def start (n : ℕ) : ℝ :=
  max (max (probeR n) (tintCost (depth n) n)) ((3^depth n : ℕ) : ℝ)

@[expose] public def lossA (n : ℕ) : ℝ := lossC n paletteD (probeR n)

variable {ι : Type} [Fintype ι]

local notation "h" => Fintype.card ι

section
variable {E G : Type} [NormedField G]

open OAI.NumberTheory.Transcendence.Arith.GridInterpolation BoundedPolynomials

theorem measure' [NontriviallyNormedField E] [Algebra E G]
    (iso : ∀ c : E, ‖algebraMap E G c‖ = ‖c‖)
    (a : ι → E) :
    ∃ M, M = probeC E (Fintype.card ι) ∧ 1 ≤ M ∧
    ∀ {ξ K : ℝ} {B : Budget} {D d n L : ℕ} {R : ℝ} {r : E},
      BallBound (algebraMap E G ∘ a) ξ K →
      Stable B a r d → B.Palette E D →
      (h + 1) * n ≤ d →
      M ≤ R → (∀ i, ‖a i‖ + 1 ≤ R) → exp (-(2 * K)) ≤ ‖r‖ * R → R ^ d ≤ B 1 →
      (d : ℝ) ≤ B.rate → B.rate ≤ d * K ^ ξ →
      0 < L → B (4 - L) ≤ exp (-(d * K ^ (1 - ξ))) →
      ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I),
        (n : ℝ) ^ (h + 1) ≤ L * (Fintype.card I * (D * B.rate)) ∧
        Fleet B a r d I := by
  classical
  obtain ⟨M, heq, hm, probe⟩ := probes' ι E
  refine ⟨M, heq, hm, ?_⟩
  intro ξ K B D d n L R r ball s pal hd hmr ha hr hR low high hL last
  have sR := hm.trans hmr
  have hM := (pow_le_pow_left₀ (by positivity) hmr d).trans hR
  obtain ⟨J, iJ, u, hc, hu, see⟩ := probe d s.pos
  let f (x : CoefficientTable ι n) j := eval (u j) (zoom a r (polynomial x))
  let g (x y : CoefficientTable ι n) := polynomial x - polynomial y
  have delta x y j : f x j - f y j = eval (u j) (zoom a r (g x y)) := by
    simp [g, f]
  have h₀ x y j : B.OK 2 (f x j - f y j) := by
    obtain ⟨gd, cost⟩ := diff_cost hd low x y
    rw [delta]
    refine (norm_eval_le (fun i => (hu j i).trans (by norm_num)) _).trans ?_
    exact (norm_zoom_pow sR
      (fun i => (add_le_add le_rfl s.high).trans (ha i)) gd).trans
        ((mul_le_mul cost.le hR (by positivity) (B.pos _).le).trans_eq (B.add ..).symm)
  have h₁ x y (close : ∀ j, B.OK (2 - L) (f x j - f y j)) : x = y := by
    obtain ⟨gd, cost⟩ := diff_cost hd low x y
    apply polynomial_injective
    apply sub_eq_zero.mp
    refine distinguish iso ball s.pos sR hr hR high last gd cost ?_
    refine (see _ ((deg_zoom ..).trans gd) _ (B.pos _).le
      (fun j => (delta x y j) ▸ (close j).le)).trans ?_
    rw [show (3 - L : ℤ) = 1 + (2 - L) by omega, B.add]
    exact mul_le_mul_of_nonneg_right hM (B.pos _).le
  have : Nonempty (CoefficientTable ι n) := ⟨fun _ => ⟨0, by positivity⟩⟩
  obtain ⟨I, iI, dI, small, many, χ, -, x, y, row, c, tiny, cheap, e⟩ :=
    exists_interpolable_rows s.scalars pal (hc.trans hM) f hL h₀ h₁
  have gd i := diff_cost hd low (x i) y
  have normed i j :
      χ * (f (x i) j - f y j) = eval (u j) (C χ * zoom a r (g (x i) y)) := by
    rw [delta, map_mul, eval_C]
  simp_rw [normed] at tiny e
  refine ⟨I, iI, dI, ?_, small, (u ∘ row), (fun l => hu _), χ, (fun i => g (x i) y), c,
    (fun i => (gd i).1), (fun i => (gd i).2.mono (by decide)), ?_, cheap, e⟩
  · rw [val, Int.cast_natCast, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      ← Nat.card_eq_fintype_card] at many
    exact Real.exp_le_exp.mp (exp_le_card.trans many)
  · intro i
    exact (see _ ((deg_C_mul ..).trans ((deg_zoom ..).trans (gd i).1)) 1 zero_le_one
      (tiny i)).trans ((mul_one _).trans_le hM)

end

theorem loss' (D : ℕ) {R : ℝ} (hR : 6 ≤ R) :
    ∃ M, M = lossC h D R ∧ 0 < M ∧
    ∀ {B : Budget} {S : ℝ} {n d L m : ℕ},
      B.rate = d * R → d = (h + 1) * n → 0 < n → 1 ≤ S → L ≤ 6 * S →
      (n : ℝ) ^ (h + 1) ≤ L * (m * (D * B.rate)) →
      ∀ {t : MapConcentration.Tree ι}, t.D = 6 * d → (∀ i, B.OK 5000 (t.f i)) →
      0 < m ∧ (t.D : ℝ) ^ Nat.card ι ≤ M * S * m ∧ t.Light M := by
  have p : 0 < R := by linarith
  let W : ℝ := (6 * (h + 1 : ℝ)) ^ h
  let M := W * 6 * D * R * (h + 1)
  refine ⟨max M (5000 * R), rfl, lt_of_lt_of_le (by positivity) (le_max_right ..), ?_⟩
  intro B S n d L m b dn pn s ls many t td cheap
  refine ⟨?_, ?_, ?_⟩
  · by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad, Nat.cast_zero, zero_mul, mul_zero] at many
    exact (not_lt_of_ge many) (by positivity)
  · rw [Nat.card_eq_fintype_card, td, dn]
    push_cast
    rw [← mul_assoc, mul_pow]
    refine le_of_mul_le_mul_right ?_ (show 0 < (n : ℝ) by positivity)
    rw [mul_assoc, ← pow_succ]
    have : 0 ≤ B.rate := by linarith [B.large]
    calc
      _ ≤ W * ((6 * S) * (m * (D * B.rate))) := mul_le_mul_of_nonneg_left
          (many.trans (by gcongr)) (by positivity)
      _ = M * S * m * n := by
        rw [b, dn]
        push_cast
        unfold M
        ring
      _ ≤ _ := by gcongr; exact le_max_left ..
  · intro i a
    refine (norm_coeff_le ..).trans ((cheap i).le.trans ?_)
    rw [val, Real.exp_le_exp, b, td]
    push_cast
    rw [mul_comm (d : ℝ), ← mul_assoc]
    exact mul_le_mul (le_max_right ..) (by linarith) (by positivity) (by positivity)

private theorem concentrate
    {ξ : ℝ} (hx : ξ ∈ Set.Ioo (0 : ℝ) 1)
    {a : ι → ℂ} (little : ‖a‖ ≤ 3) (clr : ∃ i, 1 ≤ (a i).im)
    {K : ℝ} (big : start h ≤ K) (rich : start h ≤ K ^ ξ)
    (ball : BallBound a ξ K) :
    0 < lossA h ∧
    ∃ (t : MapConcentration.Tree ι) (m : ℕ), 0 < m ∧
      (t.D : ℝ) ^ Nat.card ι ≤ lossA h * K ^ (1 - ξ) * m ∧
      t.Light (lossA h) ∧ t.Hits (omega a (2 * K)) m := by
  let R := probeR h
  have lux : R ≤ start h := (le_max_left ..).trans (le_max_left ..)
  have KR := lux.trans big
  have slack := lux.trans rich
  have hR : 6 ≤ R := le_max_left ..
  have aR : ‖a‖ + 1 ≤ R := by linarith only [little,hR]
  have cR : ‖(2 : ℂ)‖ ≤ R := (by norm_num : ‖(2 : ℂ)‖ ≤ 6).trans hR
  have hc : 1 < ‖(2 : ℂ)‖ := by norm_num
  have iso : ∀ c : ℂ, ‖algebraMap ℂ ℂ c‖ = ‖c‖ := fun _ => rfl

  have pal : ∀ B : Budget, B.Palette ℂ paletteD := (palette ℂ).choose_spec
  obtain ⟨_, rfl, -, prep⟩ := measure' iso a
  have MR : probeC ℂ h ≤ R := le_max_right ..
  obtain ⟨i, hi⟩ := clr
  obtain ⟨⟨-, Kc⟩, Kj⟩ := (show (_ ∧ _) ∧ _ from
    ⟨max_le_iff.mp (max_le_iff.mp big).1, (max_le_iff.mp big).2⟩)
  obtain ⟨_, rfl, pos, enough⟩ := loss' (ι := ι) paletteD hR
  refine ⟨pos, ?_⟩
  obtain ⟨B, d, n, b, dn, pn, Kd, low, size, pow, zoom0, tiny⟩ := scales KR hR h
  have one : 1 ≤ R := (by norm_num : (1 : ℝ) ≤ 6).trans hR
  have s := Real.one_le_rpow (one.trans KR) (sub_nonneg.mpr hx.2.le)
  obtain ⟨L, pL, LS, last⟩ := stages low s
  obtain ⟨r, -, hr, rr⟩ := scalar hc (Real.exp_pos (-(2 * K)))
  have rR := rr.trans (mul_le_mul_of_nonneg_left cR (norm_nonneg _))
  have rp : ‖r‖ ≤ 1 := hr.le.trans (Real.exp_le_one_iff.mpr (by linarith only [one, KR]))
  have pay : K ≤ B 1 := Kd.trans
    ((le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)).trans size)
  have center (i : ι) : ‖a i‖ + 1 ≤ R := (add_le_add (norm_le_pi_norm a i) le_rfl).trans aR
  have st : Stable B a r d :=
    { scalars := B.scalars hc (cR.trans (KR.trans pay))
      center := fun i => (le_add_of_nonneg_right zero_le_one).trans
        ((center i).trans (KR.trans pay))
      low := le_of_mul_le_mul_right (zoom0.trans rR) (by positivity)
      high := rp
      pos := dn ▸ Nat.mul_pos (Nat.succ_pos _) pn
      size := by push_cast; exact size }
  have tintOK := paint a i hi ((norm_le_pi_norm a i).trans little) (depth h)
     (Nat.cast_le.mp (Kj.trans Kd)) (Kc.trans pay) rp
    ((pow_le_pow_left₀ (norm_nonneg _) hr.le _).trans tiny) one center pow (scaledIntegerApprox_real B)
  obtain ⟨I, iI, dI, many, fleet⟩ := prep ball st (pal B) dn.ge MR center rR pow low
    (b.trans_le (mul_le_mul_of_nonneg_left slack (Nat.cast_nonneg _))) pL last
  obtain ⟨t, td, cheap, hits⟩ := harvest iso st (graft st tintOK fleet) hr
  obtain ⟨p, count, light⟩ := enough b dn pn s LS many td cheap
  exact ⟨t, _, p, count, light, hits⟩

@[expose] public def fare (n : ℕ) := fee (lossA n) n * lossA n

public theorem heavy
    {ξ : ℝ} (hx : ξ ∈ Set.Ioo (0 : ℝ) 1)
    {a : ι → ℂ} (little : ‖a‖ ≤ 3) (clr : ∃ i, 1 ≤ (a i).im)
    {K : ℝ} (big : start h ≤ K) (rich : start h ≤ K ^ ξ)
    (ball : BallBound a ξ K) :
    ∃ ρ ∈ Set.Ioc (0 : ℝ) 1, ∃ H ≥ (1 : ℝ),
      Packets (omega a (2 * K)) H ρ ∧ H ≤ fare h * K^(1 - ξ) * ρ := by
  obtain ⟨_,t,m,pos,cheap,light,hits⟩ := concentrate hx little clr big rich ball
  obtain ⟨hc,win⟩ := window' (ι := ι) (lossA h)
  obtain ⟨ρ,hρ,H,hH,w,e⟩ := win _ _ _ pos light hits
  refine ⟨_,hρ,_,hH,w,?_⟩
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α:=ℝ) |>.mpr pos)
  apply e.trans
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cheap hc.le) hρ.1.le).trans ?_
  rw [fare,Nat.card_eq_fintype_card]
  exact le_of_eq (by ring)

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
