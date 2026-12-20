module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Surface.Scale
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Random.Eval
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Surface.Upper

/-!
# Asymptotic upper bound for slices

At strike t, estimate all slices starting with index ⌊(t+k)·vol⌋. Use
random evaluation in the horizontal direction and compare vertical
ranks to unamplified data via the deck transformation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet SectCode C11EC OAI.NumberTheory.HeckeWeil.AR Rand Filter

variable {C : Sheet} [C.Linear KB] [C.Length] [C.Complete] [C.Reg] {V : C.Ob}
  {I J Λ : Type} [Fintype I] [Fintype J] [Fintype Λ]
  (p : SitePlane I J) (g : Grid V I Λ) (A : Atlas I Λ)
  [CodeFacts]

namespace Grid

/-- High twist through rank bounded by trial at base scale -/
private theorem trial_through {y} (T : Trial A y)
    (k : ℤ) (hk : T.H.deg + 4 ≤ k) (Y : C.Cut)
    (m : ℕ) [NeZero m] (G : Twist) (hd : G.deg = (m : ℤ)^2 * k) :
    len ((g.sec A (m • y) G).through Y) ≤
      (m : ℝ)^2 * (T.score g Y + k * len Y) := by
  let U := Twist.std (T.H.deg + 2)
  have rich : A.Rich y U.deg := by intro i; have := T.rich i; rw [Twist.deg_std]; omega
  have mm : 1 ≤ (m : ℤ)^2 := one_le_pow₀ (by exact_mod_cast (NeZero.pos m : 1 ≤ m))
  have hi : (U.up m).deg + 2 ≤ G.deg := by
    rw [Twist.deg_up, Twist.deg_std, hd]
    linarith only [mul_le_mul_of_nonneg_left hk (sq_nonneg (m : ℤ)), mm]
  have h : g.rate A (m • y) G Y ≤ (m : ℝ)^2 * T.score g Y :=
    (g.rate_anti A _ hi Y).trans ((g.rate_up_le A y m rich (H := T.H) le_rfl Y).trans
      (mul_le_mul_of_nonneg_left (g.rate_le_pay ..) (sq_nonneg _)))
  rw [rate_def, hd] at h
  push_cast at h
  linarith only [h]

/-- Uniform finite tests at amplification -/
private theorem scaled_tests (y : I → ℤ) (d : ℝ) (Y : C.Cut) {ε} (hε : 0 < ε) :
    ∃ η > 0, ∀ (m : ℕ) [NeZero m] (G : Twist), (G.deg : ℝ) ≤ d * (m : ℝ)^2 →
      ∃ S : Finset Γ, S.card * η + (g.sec A (m • y) G).loss S Y V.full ≤
        (m : ℝ)^2 * ε := by
  obtain ⟨U,rich,du⟩ := ((A.high_rich y).and (Twist.high_ge ⌈d + 2⌉)).exists
  let H := Twist.std (U.deg + 2)
  have pos := half_pos hε
  obtain ⟨K,hK⟩ := (((g.sec A y H).tendsto_loss Y V.full).eventually
    (ge_mem_nhds pos)).exists
  let η := ε/2 / (K.card + 1)
  have hp : 0 < η := by unfold η; positivity
  have small : K.card * η ≤ ε/2 := by
    have eq : (K.card + 1) * η = ε/2 := mul_div_cancel₀ _ (by positivity)
    linarith only [eq,hp]
  refine ⟨η,hp,?_⟩
  intro m _ G hd
  have mm : 1 ≤ (m : ℝ)^2 := one_le_pow₀ (by exact_mod_cast (NeZero.pos m : 1 ≤ m))
  have high : G.deg + 2 ≤ (U.up m).deg := by
    rw [Twist.deg_up, ← Int.cast_le (R := ℝ)]
    push_cast
    linarith only [mm,hd,
      mul_le_mul_of_nonneg_right (Int.ceil_le.mp du) (sq_nonneg (m : ℝ))]
  obtain ⟨S,e,s⟩ := nsmul_sites m K
  refine ⟨S,?_⟩
  rw [e,s,Nat.cast_mul,Nat.cast_pow,mul_assoc]
  refine (add_le_add le_rfl ((g.boost_loss _ _ high _ _ _).trans
    (g.loss_up_le A y m rich (G := H) le_rfl ..))).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left ((add_le_add small hK).trans_eq (add_halves _)) (sq_nonneg _)

end Grid
namespace SitePlane
open Grid

variable (F : J → C.Cut) (a : J → ℝ)

/-- Upper-bound integrand with real weights -/
def cap (T : Trial A p.y) (Y : C.Cut) : ℝ :=
  T.score g Y + (∑ j, a j * (p.r j : ℝ)^2 * len (Y ⊓ F j)) + p.k * len Y

omit [C.Reg] [CodeFacts] [Fintype Λ] in
lemma cap_mono (ha : ∀ j, 0 ≤ a j)
    (T : Trial A p.y) (hk : T.H.deg ≤ p.k) :
    Monotone (p.cap g A F a T) := by
  intro X Y h
  rw [cap, cap, add_right_comm, add_right_comm (T.score g Y)]
  apply add_le_add
  · rw [Trial.score, pay, pay]
    have hh := len_mono ((g.sec A p.y T.H).via_mono (T.J : Set Γ) h)
    have coef : 0 ≤ (p.k : ℝ) - T.H.deg := sub_nonneg.mpr (by exact_mod_cast hk)
    linarith only [hh, mul_le_mul_of_nonneg_left (len_mono h) coef]
  · exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (len_mono (inf_le_inf h le_rfl)) (mul_nonneg (ha j) (sq_nonneg _))

variable {a}
local notation "P" => p.amplify a

omit [Fintype I] [CodeFacts] in
private lemma r_sum (ha : ∀ j, 0 ≤ a j) (n) (f : J → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ∑ i, ((P n).r i : ℝ)^2 * f i.1 ≤
      vol n * ∑ j, a j * (p.r j : ℝ)^2 * f j := by
  simp only [amplify_r]
  rw [sum_batch _ _ (fun j ↦ (p.r j : ℝ)^2 * f j), Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦
    (mul_le_mul_of_nonneg_right (count_le (ha j) n) (mul_nonneg (sq_nonneg _) (hf j))).trans_eq
      (by ring)

lemma eventually_strip [Clamp] (ha : ∀ j, 0 ≤ a j)
    (T : Trial A p.y) (hk : T.H.deg + 4 ≤ p.k) (t : ℝ) {ε} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i ≥ count (t+p.k) n,
      p.strip g A F a n i ≤ p.cap g A F a T (((g.delta A p.x).addCuts F a).hi t) + ε := by
  let Y := ((g.delta A p.x).addCuts F a).hi t
  let d := p.k + ∑ j, a j * (p.r j : ℝ)^2
  obtain ⟨η,pos,test⟩ := scaled_tests g A p.y d Y hε
  filter_upwards [g.eventually_seen_high A p.x F ha t pos] with n h i hi
  obtain ⟨S,hS⟩ := test (amp n) ((P n).column (axis i)) (by
    rw [deg_column, Int.cast_add, amplify_k_real, ← vol_eq, mul_comm d]
    unfold d
    rw [mul_add, add_le_add_iff_left]
    push_cast
    simpa only [mul_one] using p.r_sum ha n (fun _ ↦ 1) (fun _ ↦ zero_le_one))
  rw [← vol_eq] at hS
  rw [strip, div_le_iff₀' (vol_pos n)]
  refine ((P n).upper g A _ i Y η _ ?_ (trial_through g A T _ hk Y (amp n)) S).trans ?_
  · intro H hd
    refine h ?_ (axis i)
    rw [hd]
    push_cast
    rw [amplify_k_real]
    have l := total_le ha n
    unfold Rand.total at l
    have l' : (count (t+p.k) n : ℝ) ≤ i := by exact_mod_cast hi
    linarith only [lt_count (t+p.k) n, l, l']
  refine (add_le_add (add_le_add le_rfl
    (p.r_sum ha n (fun j ↦ len (Y ⊓ F j)) (fun _ ↦ Cut.len_nonneg _))) hS).trans_eq ?_
  rw [← vol_eq, ← mul_add, ← mul_add, add_right_comm (Trial.score ..)]
  rfl

end SitePlane
end OAI.NumberTheory.BSD.RADCOM.C11
