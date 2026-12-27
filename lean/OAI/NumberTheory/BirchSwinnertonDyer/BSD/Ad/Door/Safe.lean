module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Pier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Slice

/-!
# Scalar arithmetic gate theorem

For precision N in base units, truncate each endpoint primitive into a
Laurent polynomial ("slip") with
* fixed field of coefficients and cost controlled at all places;
* upon conjugation and small-circle evaluation, precise approximation
  of geometric endpoint primitive (with known deck change).

One has to specify:
* a finite menu of piers **before** the tile,
* a finite palette of functions on the stock **after**.
All constants are uniform in jet index.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open Sample Real Filter _root_.Topology Topology

lemma billAt_mono {a b b' : Bill} (hb : b ≤ b') (N j) :
    billAt a b N j ≤ billAt a b' N j := add_le_add_left hb _

lemma billAt_index {a b : Bill} (ha : 0 ≤ a) (N : ℕ) {i j : ℕ} (h : i ≤ j) :
    billAt a b N i ≤ billAt a b N j :=
  add_le_add_right (smul_le_smul_of_nonneg_right (by gcongr) ha) _

lemma billAt_nonneg {a b : Bill} (ha : 0 ≤ a) (hb : 0 ≤ b) (N j) :
    0 ≤ billAt a b N j := add_nonneg hb (smul_nonneg (by positivity) ha)

lemma far_le {a : Bill} (ha : 0 ≤ a) : a far ≤ fee a := by
  suffices a far • spike ≤ a from by simpa using fee_mono this
  intro v
  cases v with
  | finite => simpa using ha _
  | infinite v => rw [Subsingleton.elim v ratInf]; simp [far]

namespace Stock
variable {B : Latch} {t : Tip B.U} (S : Stock B t)

@[expose] def slip (k N : ℕ) (P : Pier B t) (s : S.Knob) (j : ℕ) : Sample.Poly :=
  slice ((S.size:ℕ)*(N:ℕ)) (S.chip k P s j)

lemma slip_zero (k N) (P : Pier B t) (j) :
    S.slip k N P (some 0) j = 0 := by rw [slip,S.chip_zero,slice_zero]

lemma norm_note (τ : ℂ) (n : ℤ) :
    ‖S.note τ n‖ = exp (-(2 * π * τ.im)/(S.size:ℕ)) := by
  rw [note,norm_qexp]
  simp [neg_div,mul_div_assoc]

structure Safe (k : ℕ) (L : ℝ) (K : Till) (a b : Bill)
    (P : Pier B t) (s : S.Knob) : Prop where
  price N j : Deposit K (billAt a b N j) (S.slip k N P s j)
  error N j (τ : ℂ) (h : 2 * π * τ.im = L) (g : B.G)
      (hp : P.Still (signet g.1)) (n : ℤ) :
    ‖ev g.1 (S.note τ n) (S.slip k N P s j) -
      S.tap (P.loc k τ) (S.tune (S.toll g n P) s) j‖ ≤
        exp (billAt a b N j far - L * N)

private lemma safe_one (P : Pier B t) :
    ∀ᶠ L in atTop, ∀ (S : Stock B t) k K a, spike ≤ a → fee a + 1 ≤ L →
      ∀ s, Ribbon S.size a (S.chip k P s) →
        (∀ j, Minted K (S.chip k P s j)) →
        ∀ᶠ b in atTop, S.Safe k L K a b P s := by
  obtain ⟨δ,hδ,hreg⟩ := chip_region P
  obtain ⟨Y,hy⟩ := eventually_high.mp (chip_note P)
  filter_upwards [eventually_gt_atTop (2*π*Y), eventually_gt_atTop (-(log δ))]
    with L hY hD S k K a ha hfee s hr hm
  obtain ⟨hmero,c,-,hc⟩ := hr
  filter_upwards [eventually_ge_atTop (billLeak S.size c)] with b hb
  constructor
  · exact fun N j => (hc.deposit ha N j (hmero j) (hm j)).mono (billAt_mono hb N j)
  intro N j τ hτ g hp n
  have hτ' : Y < τ.im := by
    rw [← hτ] at hY
    exact lt_of_mul_lt_mul_left hY (by positivity)
  rw [← hy τ hτ']
  have haL : a far + 1 ≤ L := (add_le_add_left
    (far_le (spike_nonneg.trans ha)) 1).trans hfee
  have hz := S.norm_note τ n
  rw [hτ] at hz
  have he : 0 < ((S.size:ℕ):ℝ) := by positivity
  have hz' : ‖S.note τ n‖ < exp (log δ / (S.size:ℕ)) := by
    rw [hz,exp_lt_exp, div_lt_div_iff_of_pos_right he]; linarith only [hD]
  refine (hc.error N j (hmero j) (hm j) g.1 (S.chip_mero ..)
    (S.coeff_chip_map k P (g := g) (charter_signet _) hp s j) haL ?_ hz hz').trans
      (exp_le_exp.mpr (sub_le_sub_right (billAt_mono hb N j far) _))
  intro y hn h
  have hy := pow_lt_pow_left₀ h (norm_nonneg _) S.size.ne_zero
  rw [← exp_nat_mul, mul_div_cancel₀ _ he.ne', exp_log hδ] at hy
  exact hreg _ _ _ _ _ hn hy

private lemma minted_menu (k : ℕ) {M : Set (Pier B t)} (hf : M.Finite) :
    ∃ K : Till, FiniteDimensional ℚ K ∧
      ∀ P ∈ M, ∀ s j, Minted K (S.chip k P s j) := by
  obtain ⟨K,hk,h⟩ := hush_field ((eventually_all_finite hf).mpr
    (fun P _ => S.hush_chip k P))
  exact ⟨K,hk,fun P hp s j n => h _ (fun _ h => h P hp s j n)⟩

/-- Joint price/approximation contract for endpoint primitives.
Uniform over a stock tower, finite menu of piers, arbitrary
truncations and short quills; the phase height must beat
a threshold logarithmic in the stock size plus polylog k. -/
lemma vault (T : Stock B t) {M : Set (Pier B t)} (hf : M.Finite) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (k : ℕ) (S : Stock B t), S.Over T →
      ∀ L ≥ C * (S.weight + log (k+2)^2),
        ∀ R : Set S.Knob, R.Finite →
          ∃ (K : Till) (a b : Bill), FiniteDimensional ℚ K ∧
            spike ≤ a ∧ fee a ≤ C * (S.weight + log (k+2)^2) ∧
            0 ≤ b ∧ ∀ P ∈ M, ∀ s ∈ R, S.Safe k L K a b P s := by
  obtain ⟨c,hc⟩ := chip_budget T hf
  obtain ⟨d,hd⟩ := eventually_atTop.mp ((eventually_all_finite hf).mpr
    (fun P _ => safe_one P))
  obtain ⟨C,h1,h2,h3⟩ : ∃ C, 1 ≤ C ∧ c+1 ≤ C ∧ d ≤ C :=
    ⟨max 1 (max (c+1) d), by simp⟩
  refine ⟨C,h1,fun k S hs L hL R hr => ?_⟩
  obtain ⟨a,ha,hfee,h⟩ := hc k S hs
  obtain ⟨K,hk,hm⟩ := S.minted_menu k hf
  have hw : 1 ≤ S.weight + log (k+2)^2 :=
    S.weight_one.trans (le_add_of_nonneg_right (sq_nonneg _))
  have hf' : fee a + 1 ≤ C * (S.weight + log (k+2)^2) := by
    linarith only [mul_le_mul_of_nonneg_right h2 (zero_le_one.trans hw), hfee, hw]
  have hl := (h3.trans (le_mul_of_one_le_right (zero_le_one.trans h1) hw)).trans hL
  have hev : ∀ᶠ b in atTop, ∀ P ∈ M, ∀ s ∈ R, S.Safe k L K a b P s :=
    (eventually_all_finite hf).mpr fun P hp =>
      (eventually_all_finite hr).mpr fun s _ =>
        hd L hl P hp S k K a ha (hf'.trans hL) s (h P hp s) (hm P hp s)
  obtain ⟨b,hb,he⟩ := ((eventually_ge_atTop 0).and hev).exists
  exact ⟨K,a,b,hk,ha,(le_add_of_nonneg_right zero_le_one).trans hf',hb,he⟩

end Stock
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
