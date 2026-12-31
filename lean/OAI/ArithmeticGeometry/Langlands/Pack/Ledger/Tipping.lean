module

public import OAI.ArithmeticGeometry.Langlands.Pack.Ledger
public import OAI.ArithmeticGeometry.Langlands.Pack.Batch
public import OAI.ArithmeticGeometry.Langlands.Pack.Spill
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Spill forces year costs cheap

If denominator LCM costs grow exponentially in year windows,
look in a narrow piece with comparably high cost and still comparable
cost in the wide window. Batch selection and conversion produce a spill.
-/

public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Pack.Ledger

open Analysis.Langlands NumberTheory.Langlands

open Real Filter Finset

/-- Amplify locally to avoid overspending due to wide-window costs. -/
private theorem tilt (W : ℝ → ℝ) (T : ℝ) (ht : 100 ≤ T) (hi : exp 1 ≤ W T)
    (hu : ∀ X ∈ Set.Icc (T/2) (2*T), W X ≤ exp (8*T)) :
    ∃ X : ℝ, W T ≤ W X * exp 1 ∧
      ∀ x ∈ Set.Icc (X-10) (X+10), T/2 ≤ x ∧ x ≤ 2*T ∧ W x ≤ W X * exp 1001 := by
  let S := Set.Icc (T/2) (2*T) ∩ {x | 0 < W x}
  let f x := log (W x) - 100*|x-T|
  have top (x : ℝ) (hx : x ∈ S) : log (W x) ≤ 8*T :=
    (log_le_iff_le_exp hx.2).mpr (hu x hx.1)
  have ts : T ∈ S := ⟨⟨by linarith, by linarith⟩, (exp_pos _).trans_le hi⟩
  have ub : BddAbove (f '' S) := by
    refine ⟨8*T, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (sub_le_self _ (by positivity)).trans (top x hx)
  obtain ⟨_, ⟨X,hX,rfl⟩, hf⟩ :=
    exists_lt_of_lt_csSup (show (f '' S).Nonempty from ⟨_,T,ts,rfl⟩)
      (sub_lt_self _ zero_lt_one)
  have xp : 0 < W X := hX.2
  have best x (h : x ∈ S) := (le_csSup ub ⟨x,h,rfl⟩).trans
    (le_of_lt (sub_lt_iff_lt_add.mp hf))
  have b := best T ts
  simp only [f, sub_self, abs_zero, mul_zero, sub_zero] at b
  have pay x c (hp : 0 < W x) (j : log (W x) ≤ log (W X)+c) : W x ≤ W X * exp c := by
    simpa only [exp_add, exp_log xp] using (log_le_iff_le_exp hp).mp j
  have gap : |X-T| ≤ T/10 := by
    linarith [(le_log_iff_exp_le ts.2).mpr hi, top X hX]
  refine ⟨X, pay T 1 ts.2 (by linarith [abs_nonneg (X-T)]), ?_⟩
  rintro x ⟨lx,ux⟩
  rw [abs_le] at gap
  have xr : x ∈ Set.Icc (T/2) (2*T) := ⟨by linarith, by linarith⟩
  refine ⟨xr.1,xr.2,?_⟩
  rcases le_or_gt (W x) 0 with h|h
  · exact h.trans (by positivity)
  have bx := best x ⟨xr,h⟩
  unfold f at bx
  apply pay x _ h
  linarith only [bx, abs_sub_le x X T,
    show |x-X| ≤ 10 from abs_le.mpr ⟨by linarith, by linarith⟩]

variable {J Λ : Type} [Fintype J] {L : Ledger J Λ} {B : ℝ → ℝ}

private theorem focus (fit : L.Fit B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in atTop,
      exp 1 ≤ L.price (window T) →
      ∃ x : ℝ, ∃ j : J,
        let K := L.low (band x (x+1/100)) j
        T/2 ≤ x ∧ x ≤ 2*T ∧ L.price (window T) ≤ C*K ∧ L.price (window x) ≤ C*K := by
  let D : ℝ := 2001 * Fintype.card J + 1
  have dp : 0 < D := by unfold D; positivity
  refine ⟨exp 1001 * D, by positivity, ?_⟩
  obtain ⟨t,hu⟩ := eventually_atTop.mp fit.crude
  filter_upwards [eventually_ge_atTop 100, eventually_ge_atTop (2*t)] with T ht ht' hi
  let W x := L.price (window x)
  obtain ⟨X,hX,wide⟩ := tilt W T ht hi (by
    rintro x ⟨xl,xu⟩
    exact (hu (x+10) (by linarith) _).trans (exp_le_exp.mpr (by linarith)))
  have wp : 0 < W X := pos_of_mul_pos_left
    (((exp_pos _).trans_le hi).trans_le hX) (exp_pos _).le
  obtain ⟨grid,c,hg,covers⟩ := band_grid (by norm_num : (0:ℝ) < 1/100) (X-10) (X+10)
  have c' : (grid.card : ℝ) ≤ 2001 := c.trans (max_le (by norm_num) (by linarith))
  let P x := band x (x+1/100)
  have split : ∃ x ∈ grid, ∃ j, W X/D ≤ L.low (P x) j := by
    by_contra! hh
    apply lt_irrefl (W X)
    refine (L.cover grid P covers).trans_lt ((sum_le_card_nsmul grid _ _ (fun x hx =>
      L.price_le _ _ (fun j => (hh x hx j).le))).trans_lt ?_)
    rw [nsmul_eq_mul, ← mul_assoc]
    have small : (grid.card:ℝ) * Fintype.card J < D :=
      (mul_le_mul_of_nonneg_right c' (by positivity)).trans_lt (lt_add_one _)
    rwa [← mul_div_assoc, div_lt_iff₀ dp, mul_comm (W X), mul_lt_mul_iff_of_pos_right wp]
  obtain ⟨x,hx,j,hj⟩ := split
  obtain ⟨xl,xu,cost⟩ := wide x (hg x hx)
  have budget : W X * exp 1001 ≤ exp 1001 * D * L.low (P x) j := by
    rw [mul_assoc, mul_comm (W X), mul_comm D]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ dp).mp hj) (exp_pos _).le
  exact ⟨x,j,xl,xu,hX.trans ((mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by norm_num)) wp.le).trans budget), cost.trans budget⟩

variable {I : Type} {U : UFrame I} {T : I → ℝ}

/-- Subexponential if all fixed exponential bounds hold. -/
theorem subexponential {g : I → ℝ} (ht : Huge (U.cls T))
    (pos : ∀ᶠ i in U.f, 0 ≤ g i)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, g i ≤ exp (ε*T i)) :
    Subpower (U.cls T).exp (U.cls g) := by
  have he : Huge (U.cls T).exp := by growth [ht]
  apply he.subpower_iff.mpr
  intro n
  growth [ht, pos, h (1/(n+1)) (by positivity)]

variable {F : Type} [NormedField F]

/-- Ability to convert batches into spills. The roster lets us ask
for long letters in the number case. -/
@[expose] def CanSpill (L : Ledger J Λ) (B : ℝ → ℝ)
    (b : PhaseBase F) (s : Seq F) :=
  ∃ D : ℝ, 0 < D ∧ ∀ T ε : ℝ, 1 ≤ ε*T →
    ∃ (A : ℝ) (R : Finset Λ),
      1 ≤ A ∧ (R.card:ℝ) ≤ exp (ε*T) ∧ (∀ x, x ∉ R → A ≤ L.r.rate x) ∧
      ∀ j (c : Batch Λ), c.Valid L.r (L.bill j) T ε A →
      ∀ M, D ≤ M → T^2 ≤ M → B (T+10) ≤ M → L.price (window T) ≤ M →
      c.amount L.r ≤ M →
      ∃ a : Spill F, a.Valid b s T ε ∧
        |a.depth / a.total| ≤ D*M / c.amount L.r

variable {b : PhaseBase F} {s : Seq F}

private theorem fire (fit : L.Fit B) (yes : L.CanSpill B b s) (no : NoSpill b s)
    (ht : Huge (U.cls T)) (j : I → J)
    (C : ℝ) (cp : 0 < C) (wide : ∀ᶠ i in U.f,
      L.price (window (T i)) ≤ C * L.low (band (T i) (T i + 1/100)) (j i)) :
    Subpower (U.cls T).exp (U.cls (fun i => L.low (band (T i) (T i + 1/100)) (j i))) := by
  let K i := L.low (band (T i) (T i + 1/100)) (j i)
  let H i := B (T i + 10)
  apply subexponential (g := K) ht (Eventually.of_forall fun i => L.r.nonneg _)
  intro r rp
  by_contra contra
  have big : ∀ᶠ i in U.f, exp (r*T i) < K i := by growth [contra]

  obtain ⟨D, dp, convert⟩ := yes
  let ε := r/2
  let z i := K i ^ (-0.95:ℝ)
  have ht' : Huge (U.cls (fun i => T i + 10)) := by growth [ht]
  have hm : Moderate (U.cls T) (U.cls H) := by
    growth [ht, fit.poly.moderate (fun t => zero_le_one.trans (fit.one t)) ht']
  have ho : ∀ᶠ i in U.f, 1 ≤ H i := Eventually.of_forall fun _ => fit.one _
  have one : ∀ᶠ i in U.f, 1 ≤ T i := by growth [ht]
  have band_mod : Moderate (U.cls T)
      (U.cls fun i => mass (band (T i - 1) (T i + 1))) := by
    have bd : ∀ᶠ i in U.f, 0 ≤ mass (band (T i - 1) (T i + 1)) ∧
        mass (band (T i - 1) (T i + 1)) ≤ exp 2 * (T i + 1) := by
      filter_upwards [one] with i hi
      rw [show (2:ℝ) = T i + 1 - (T i - 1) by ring]
      exact ⟨mass_nonneg _, band_mass (by linarith)⟩
    growth [bd,ht]
  have light : ∀ᶠ i in U.f, 2*H i*z i ≤ K i^(-0.9:ℝ) := by
    growth [hm, ht, big, rp]
  have discard : ∀ᶠ i in U.f,
      (exp (ε*T i) + 2*H i*mass (band (T i - 1) (T i + 1))/z i)*H i ≤ K i/2 := by
    growth [hm, ht, big, rp, band_mod, ho]
  have many : ∀ᶠ i in U.f, (1+2*log (H i))*(exp (ε*T i)*H i) ≤ K i/2 := by
    growth [hm, ho, ht, big, rp]
  have roomD : ∀ᶠ i in U.f, D ≤ K i := by growth [ht, big, rp]
  have roomT : ∀ᶠ i in U.f, T i ^ 2 ≤ K i := by growth [ht, big, rp]
  have roomH : ∀ᶠ i in U.f, H i ≤ K i := by growth [hm, ht, big, rp]

  have spills : ∀ᶠ i in U.f, ∃ (a : Spill F) (n : ℝ), a.Valid b s (T i) ε ∧
      (0 < n ∧ K i/2 ≤ (1+2*log (H i))*n ∧
        |a.depth/a.total| ≤ D*L.price (window (T i))/n) := by
    have long : ∀ᶠ i in U.f, 1 ≤ ε*T i := by growth [ht, rp]
    filter_upwards [one, ho, light, discard, many, roomD, roomT, roomH, long]
      with i hi hh low dis many d t h long
    obtain ⟨A,R,ha,rc,ra,make⟩ := convert _ _ long
    have zp : 0 < z i := rpow_pos_of_pos (dp.trans_le d) _
    have yb : ∀ p ∈ band (T i - 1) (T i + 1), L.r.cost (L.bill (j i) p) ≤ H i :=
      fun p hp => (fit.bound _ p).trans (fit.mono ((band_bounds hp).2.trans (by linarith)))
    obtain ⟨c,v,lo,amt⟩ :=
      Batch.find _ _ _ _ _ _ _ _ hi rfl hh yb ha R ra zp
        ((mul_le_mul_of_nonneg_right (add_le_add rc le_rfl)
          (zero_le_one.trans hh)).trans dis) low many
    have le : K i ≤ L.price (window (T i)) :=
      (L.low_le _ _).trans (L.price_mono (band_mono (by linarith) (by linarith)))
    obtain ⟨a,va,ratio⟩ :=
      make _ _ v _ (d.trans le) (t.trans le) (h.trans le) le_rfl (lo.trans le)
    exact ⟨a,_,va,v.positive,amt,ratio⟩
  obtain ⟨a,ha⟩ := witness spills
  obtain ⟨n,hn⟩ := witness ha
  obtain ⟨valid,bounds⟩ := eventually_and.mp hn
  refine no _ U T a ht ?_ ε (half_pos rp) valid
  growth [bounds, wide, hm, ho, dp, cp, ht]

theorem CanSpill.cheap (yes : L.CanSpill B b s) (fit : L.Fit B) (no : NoSpill b s) :
    L.Cheap Set.univ := by
  intro I U T ht
  simp only [masked_univ]
  have pos := Eventually.of_forall (f := U.f) fun i => L.nonneg (window (T i))
  by_contra contra
  have hi : ∀ᶠ i in U.f, exp 1 ≤ L.price (window (T i)) := by growth [contra, pos]
  obtain ⟨C,cp,step⟩ := focus fit
  obtain ⟨X,hX⟩ := witness (((at_large ht step).and hi).mono fun i h => h.1 h.2)
  obtain ⟨j,hj⟩ := witness hX
  obtain ⟨xl,hj⟩ := eventually_and.mp hj
  obtain ⟨xu,hj⟩ := eventually_and.mp hj
  obtain ⟨old,wide⟩ := eventually_and.mp hj
  have hx : Huge (U.cls X) := by growth [ht, xl]
  apply contra
  growth [fire fit yes no hx j C cp wide, ht, xl, xu, pos, old]

end OAI.ArithmeticGeometry.Langlands.Pack.Ledger
