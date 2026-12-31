module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Duration
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Away
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Pixel: uniform coin rent

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

set_option linter.unusedSectionVars false

open Real TimeGroup Set Filter _root_.Topology
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open Studio


open Light

def rent (a : ℝ) := 1 + 10 * (2*a*a*(4*a) + a)

variable {l : LieQuotient K} {v : Place ℚ} {a x y z L : ℝ} {F G : Profile K}
    {i j : ℕ} {p : Seam K}

lemma rent_one (h : 1 ≤ a) : 1 ≤ rent a := by
  unfold rent
  apply le_add_of_nonneg_right
  have := zero_le_one.trans h
  positivity

lemma rent_nonneg (h : 1 ≤ a) (hz : 1 ≤ z) : 0 ≤ rent a * z :=
  mul_nonneg (zero_le_one.trans (rent_one h)) (zero_le_one.trans hz)

private lemma debt_rent (h : 1 ≤ a) (t : v.period ≤ a)
    (hz : 1 ≤ z) (hx : x ≤ z) :
    debt (-log a) (log a) (2*a*a) v x ≤ rent a * z := by
  have o := zero_lt_one.trans_le h
  rw [debt,neg_neg, exp_log o]
  calc
    _ ≤ 10 * (2*a*a*(4*a*z) + z*a) := by
      gcongr
      exact le_trans (by linarith [log_le_sub_one_of_pos o])
        (le_mul_of_one_le_right (show 0 ≤ 4*a by positivity) hz)
    _ = 10 * (2*a*a*(4*a) + a) * z := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (zero_le_one.trans hz)


variable [HaveSpray]

lemma covers_rent (f : Bound l a a L F) (g : Gentle G) (m : G ≤ F)
    (t : v.period ≤ a) (n : 0 ≤ x) (hz : 1 ≤ z) (hx : x ≤ z)
    (hy : rent a * z ≤ y) :
    Covered G (coin K v x) (coin K v y) := by
  refine coupon g ?_ (smul_nonneg n (Pin.base_nonneg _))
    (smul_nonneg ((rent_nonneg f.one_le hz).trans hy) (Pin.base_nonneg _))
    (Toll.single ((debt_rent f.one_le t hz hx).trans hy))
  have e (z) : G.dual z ≤ F.dual z := by
    rw [Profile.dual_apply,Profile.dual_apply]
    exact div_le_div_of_nonneg_right (m _) (scale_pos z).le
  exact ⟨neg_le_self (log_nonneg f.one_le), f.dual.height_nonneg,
    G.dual.nonneg, fun z => (e z).trans (f.dual.height z),
    fun z h => abs_le.mp ((le_log_iff_exp_le (zero_lt_one.trans_le f.one_le)).mpr
      (f.dual.region z (h.trans_le (e z))))⟩

lemma eligible_coin (ij : i ≠ j) (g : Print p F) (n : 0 ≤ x) (u : 0 ≤ y)
    (c : Covered F (coin K v x) (coin K v y)) :
    Eligible (seam i j p) (mark i (coin K v x)) (mark j (coin K v y)) :=
  ⟨_,_,ij,_,_,_,g.ticket,.left (coin_nonneg n), .right (coin_nonneg u), c⟩


lemma table (f : Gentle F) (S : Finset (Place ℚ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ G : Profile K, Gentle G → G ≤ F → ∀ v ∈ S, ∀ x y z,
      0 ≤ x → 1 ≤ z → x ≤ z → C * z ≤ y →
      Covered G (coin K v x) (coin K v y) := by
  obtain ⟨_,h⟩ := (web_bound f).exists
  have w : ∀ᶠ a in atTop, ∀ v : S, v.val.period ≤ a :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨_,b,t⟩ := (h.and w).exists
  exact ⟨_,rent_one b.one_le,fun _ g m v s _ _ _ => covers_rent b g m (t ⟨v,s⟩)⟩

lemma some_coin (f : Gentle F) (v : Place ℚ) (n : 0 ≤ x) :
    ∃ y, 0 ≤ y ∧ Covered F (coin K v x) (coin K v y) := by
  obtain ⟨_,o,h⟩ := table f {v}
  exact ⟨_,mul_nonneg (zero_le_one.trans o) (n.trans (le_max_left ..)),
    h _ f le_rfl v (by simp) _ _ _ n (le_max_right ..) (le_max_left ..) le_rfl⟩

omit [HaveSpray] in
lemma coin_dry {w : Place ℚ} (h : v ≠ w) (n : 0 ≤ x) (m : 0 ≤ y) :
    coin K v x ⊓ coin K w y = 0 :=
  Off.coin_of (coin_nonneg m) (by intros; simp [coin, *]) n

omit [HaveSpray] in
lemma place_pair : ∃ v w : Place ℚ, v ≠ w :=
  ⟨Place.finite (FinPlace.ratEquiv.symm ⟨2,Nat.prime_two⟩),
    .infinite (Classical.ofNonempty), nofun⟩

lemma coin_pass (ij : i ≠ j) (g : Print p F)
    (b : ℝ) : ∃ a c d e : Pole K,
      a ⊓ c = 0 ∧ d ⊓ e = 0 ∧ b ≤ Pole.width a ∧ b ≤ Pole.width c ∧
      Eligible (seam i j p) (mark i a) (mark j d) ∧
      Eligible (seam i j p) (mark i c) (mark j e) := by
  obtain ⟨v,w,h⟩ := place_pair
  have n : 0 ≤ max b 0 := le_max_right ..
  obtain ⟨_,a,c⟩ := some_coin g.gentle v n
  obtain ⟨_,d,e⟩ := some_coin g.gentle w n
  refine ⟨_,_,_,_,coin_dry h n n,coin_dry h a d,?_,?_,
    eligible_coin ij g n a c,eligible_coin ij g n d e⟩ <;> simp [coin_width]

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
