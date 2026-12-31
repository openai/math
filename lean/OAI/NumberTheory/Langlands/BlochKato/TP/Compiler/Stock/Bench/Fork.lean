module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Bench.Issue

/-!
# Split pivot

Apply a raw split at the pivot amount. Each summand factors (up to
Twin) into two proxy terms and an additional small residual. Buy the
residual, absorbing unit corrections there. Thus the pivot is paid if
the common branch price including bonus, paid proportionally to the
two fractions, leaves room for one more driver.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Bench
open Binomial MPoly

variable {g : Speed} {ι R : Type} [CommRing R] {B : Bench g ι R}
    {X : Label} {F F' J J' : ℝ} {a : ℚ} {d : ℕ}

lemma room (hx : 0 ≤ X) (ha : 0 ≤ a) (hf' : 0 ≤ F')
    (deg : a*F' + 1 ≤ a*F)
    (bonus : J ≤ (1 - gap d)*J') (b : Bool) (i : Fin (d+1)) :
    ((a * front i : ℚ) : ℝ) • B.tag X F' J' b +
      ((a * back i : ℚ) : ℝ) • B.tag X F' J' b + count 1 ≤
      (a:ℝ) • B.tag X F J b := by
  have ha' : 0 ≤ (a:ℝ) := Rat.cast_nonneg.mpr ha
  have h : (a:ℝ)*(1-gap d) ≤ a :=
    mul_le_of_le_one_right ha' (sub_le_self _ (Rat.cast_nonneg.mpr (gap_pos _).le))
  rw [← add_smul,← Rat.cast_add,← mul_add,
    (eq_sub_of_add_eq (whole i)),Rat.cast_mul,Rat.cast_sub,Rat.cast_one]
  refine ⟨(add_zero _).trans_le
      (smul_le_smul_of_nonneg_right h (env_nonneg _ hx)),
      (add_le_add (mul_le_mul_of_nonneg_right h hf') le_rfl).trans deg,?_⟩
  cases b
  · simp [tag,count]
  · change a*(1-gap d)*(-J')+0 ≤ (a:ℝ)*(-J)
    rw [add_zero,mul_neg,mul_neg,neg_le_neg_iff,mul_assoc]
    exact mul_le_mul_of_nonneg_left bonus ha'

variable {P : Goal ι R} {f₁ f₂ : Film} {r : ℝ} {k : ℕ}

public theorem fork (h : B.Ready (f₁+f₂) X F) (hj : 0 ≤ J)
    (h₁ : Integral f₁) (h₂ : Integral f₂)
    (ha : 0 < a) (ha' : a ≤ 1) (hk : B.Match a k) (hd : 1 ≤ d)
    (left : ∀ i : Fin (d+1), B.Proxy P f₁ (a * front i) X F' J')
    (right : ∀ i : Fin (d+1), B.Proxy P f₂ (a * back i) X F' J')
    (tiny : env B.read (tailFee f₁ f₂ a d, tailWidth f₁ f₂ a d) ≤ pad g.err)
    (hf' : 0 ≤ F') (deg : a*F' + 1 ≤ a*F)
    (bonus : J ≤ (1 - gap d)*J')
    (hr : 1 ≤ r) (leak : (a:ℝ)*J ≤ r*g.pulse) :
    B.shop.Earn (d+1+r) P (B.row (f₁+f₂) X F J) := by
  classical
  obtain ⟨t,ht,eq⟩ := B.v.split _ _ h₁ h₂ _ ha _ hd
  obtain ⟨c,_,hc,_,_,eq'⟩ := (hk.twin h.integral).symm
  let summand (i : Fin (d+1)) :=
    B.v.write f₁ (a * front i) * B.v.write f₂ (a * back i) * t i * c
  rw [eq,Finset.sum_mul] at eq'
  change _ = ∑ i, summand i at eq'
  let cst b := (a:ℝ) • B.tag X F J b
  have claim (i : Fin (d+1)) :
      ∃ e, B.shop.small e ∧
        ∀ b W, P b W → W.has e (count 1) → W.has (summand i) (cst b) := by
    obtain ⟨y,hy,py⟩ := left i
    obtain ⟨z,hz,pz⟩ := right i
    obtain ⟨u,_,hu,_,_,he⟩ := hy.mul hz
    refine ⟨u*t i*c, ?_, ?_⟩
    · exact B.r.laws.mono (B.r.laws.mul (B.r.laws.mul hu (ht i)) hc) (by simpa)
    · intro b W hp pe
      unfold summand
      rw [he,mul_assoc (y*z),mul_assoc (y*z)]
      exact W.mono (W.mul (W.mul (py _ _ hp) (pz _ _ hp)) pe)
        (room h.nonneg ha.le hf' deg bonus b i)
  choose e he pe using claim
  have buy : B.shop.Earn (d+1) P (.buy (B.token (f₁+f₂) ^ k) cst) := by
    apply Shop.earn_drivers (Finset.univ.image e)
    · apply le_trans (Nat.cast_le (α := ℝ) |>.mpr Finset.card_image_le)
      simp
    · intro _ hm
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
      exact he i
    · rw [eq']
      exact fun b W _ hi hp => W.sum fun i h' =>
        pe i _ _ hp (hi _ (Finset.mem_image_of_mem e h'))
  exact buy.trans (issue h hj ha ha' hk hr leak fun _ _ _ hp => hp)

end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Bench
