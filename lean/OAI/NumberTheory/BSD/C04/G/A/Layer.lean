module

public import OAI.NumberTheory.BSD.C04.G.A.Flow
public import OAI.NumberTheory.BSD.C04.G.A.Spend

/-!
One replacement: deriving the finite row inequalities.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Move

open HeckeWeil.AR Finset

/-- Rank-normalized data at a position on a moving-comparison path. -/
structure Layer (L : Type*) where
  J : ℝ → L
  test : ℝ → L
  a : ℝ

namespace Layer

variable {L : Type*} [RankLat L]

structure Good (X : Layer L) : Prop where
  pos : 0 < X.a
  antiJ : Antitone X.J
  antiTest : Antitone X.test

def mass (X : Layer L) (z : ℝ) := len (X.J z) / X.a

def score (X : Layer L) (z u : ℝ) := len (X.J z ⊓ X.test u) / X.a

lemma mass_sub_score (X : Layer L) (z u : ℝ) :
    X.mass z - X.score z u = gap (X.J z) (X.test u) / X.a := by
  rw [mass, score, ← sub_div, gap_eq]

variable {D : ℕ}

def row (xs : Fin (D+1) → Layer L) : Row D where
  m i := (xs i).mass
  t i := (xs i).score

lemma row_good {xs : Fin (D+1) → Layer L} (h : ∀ i, (xs i).Good) : (row xs).Good where
  nonneg i _ _ := div_nonneg (len_nonneg _) (h i).pos.le
  bound i _ _ := div_le_div_of_nonneg_right (len_mono inf_le_left) (h i).pos.le
  anti_u i _ _ _ huv := div_le_div_of_nonneg_right
    (len_mono (inf_le_inf le_rfl ((h i).antiTest huv))) (h i).pos.le
  anti_z i _ _ _ hzz := div_le_div_of_nonneg_right
    (len_mono (inf_le_inf ((h i).antiJ hzz) le_rfl)) (h i).pos.le
  anti_gap i _ _ _ hzz := by
    simp only [row, mass_sub_score]
    exact div_le_div_of_nonneg_right (gap_mono_left ((h i).antiJ hzz) _) (h i).pos.le

/-- Finite estimates used to charge one replacement `X` → `Y`, at cost budget `B`.
The grid of old levels starts at `z` and has `n` steps of size `h`.
`e` is the allowed error in mass units; `d` an error budget per comparison. -/
structure Step (X Y : Layer L) (w : ℝ) (n : ℕ) (z h e : ℝ) (B : Wallet L)
    (K d : ℝ) : Prop where
  posK : 0 < K
  pos : 0 < Y.a
  ratio : X.a = K * Y.a
  err_nonneg : 0 ≤ d
  small :
    (3 + n) * d + n * ((1-e) * h / K * len (Y.J z)) ≤ e * Y.a
  old : ∀ j : ℕ, j < n →
    B.Pays (Y.J z) (X.J (z + (j+1 : ℝ) * h)) ((j+1 : ℝ) * ((1-e)*h/K)) d
  new_join : B.Pays ⊥ (Y.J z) (-1) d
  cheap : ∀ u, B.can (X.test u) d
  credit : ∀ u, B.Credit (Y.J z) (X.test u)
    ((1-e) * (∫ s in (0:ℝ)..1, len (Y.J z ⊓ Y.test (u + s*w))) - d -
      len (Y.J z ⊓ X.test u))

variable {X Y : Layer L} {w z h e K d : ℝ} {n : ℕ} {B : Wallet L}

lemma Step.gaps (H : Step X Y w n z h e B K d)
    (hh : 0 ≤ h) (he : e ≤ 1) {c : ℝ} (U : L)
    (cost : B.can (Y.J z ⊔ U) (len (Y.J z) + 3*d - c)) :
    (1-e) * steps n z h (fun r => gap (X.J r) U / X.a) ≤ Y.mass z + e - c / Y.a := by
  let r := (1-e) * h / K
  have hr : 0 ≤ r := div_nonneg (mul_nonneg (sub_nonneg.mpr he) hh) H.posK.le
  apply le_of_mul_le_mul_right _ H.pos
  rw [sub_mul (_+e), add_mul, div_mul_cancel₀ _ H.pos.ne',
    mass, div_mul_cancel₀ _ H.pos.ne', steps, mul_sum, sum_mul]
  have g := Wallet.pays_grid hr H.old U le_sup_left cost
  apply le_trans _ (g.trans _)
  · exact sum_le_sum fun j _ => le_of_eq (by rw [H.ratio]; dsimp [r]; field_simp [H.posK.ne', H.pos.ne'])
  · have g0 : gap (Y.J z ⊔ U) U ≤ len (Y.J z) := by
      rw [gap_eq_sup, sup_assoc, sup_idem, ← gap_eq_sup, gap_eq]
      exact sub_le_self _ (len_nonneg _)
    linear_combination H.small + (n : ℝ) * (mul_le_mul_of_nonneg_left g0 hr)

lemma Step.flows {xs : Fin (D+1) → Layer L} {v : Fin D → ℝ} {i : Fin D}
    (H : Step (xs i.castSucc) (xs i.succ) (v i) n z h e B K d)
    (hh : 0 ≤ h) (he : e ≤ 1) :
    (row xs).Flows v i n z h e where
  rank := by
    have cost : B.can ((xs i.succ).J z ⊔ ⊥)
        (len ((xs i.succ).J z) + 3*d - 0) := by
      rw [sup_bot_eq, sub_zero]
      exact B.mono H.new_join.upper (by cash only [H.err_nonneg])
    simpa [gap_eq_sup, row, mass] using! H.gaps hh he _ cost
  test u := by
    have cost := H.new_join.join (H.cheap u) (H.credit u)
    simp only [row, mass_sub_score]
    simp only [score, intervalIntegral.integral_div]
    rw [← mul_div_assoc]
    exact H.gaps hh he _ (B.mono cost (le_of_eq (by ring)))

end Layer
end OAI.NumberTheory.BSD.C04.G.Move
