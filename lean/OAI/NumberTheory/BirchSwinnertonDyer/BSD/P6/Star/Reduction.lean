module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.StarTwist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Elliptic.Elliptic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Tamagawa
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Minimal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.CubicProper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Height

/-!
# Star curves: reduction and component numbers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star

open Common Common.Cubic

open WeierstrassCurve

namespace Reduction
variable {p : ℕ} [Fact p.Prime]

lemma ppos : 0 < ‖(p : ℚ_[p])‖ :=
  norm_pos_iff.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

lemma drop {z : ℚ_[p]} (h : ‖z‖ < 1) : ‖z‖ ≤ ‖(p : ℚ_[p])‖ := by
  simpa [Padic.norm_p] using
    (Padic.norm_lt_pow_iff_norm_le_pow_sub_one z 0).mp (by simpa)

lemma unit {n : ℕ} (h : ¬ p ∣ n) : ‖(n : ℚ_[p])‖ = 1 :=
  Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr h)

lemma norm_sf {n : ℕ} (hs : Squarefree n) (h : p ∣ n) :
    ‖(n : ℚ_[p])‖ = ‖(p : ℚ_[p])‖ := by
  obtain ⟨b, rfl⟩ := h
  rw [Nat.cast_mul, norm_mul, unit (n := b), mul_one]
  exact fun hb => Nat.squarefree_iff_prime_squarefree.mp hs p Fact.out
    (mul_dvd_mul_left p hb)

lemma norm_lower {n : ℕ} (hs : Squarefree n) :
    ‖(p : ℚ_[p])‖ ≤ ‖(n : ℚ_[p])‖ := by
  by_cases h : p ∣ n
  · exact (norm_sf hs h).ge
  · rw [unit h]; exact Padic.norm_p_lt_one.le

lemma psq : ‖(p : ℚ_[p])‖^2 < ‖(p : ℚ_[p])‖ := by
  nlinarith [mul_pos (ppos (p:=p)) (sub_pos.mpr (Padic.norm_p_lt_one (p:=p)))]

lemma p_eq_two {d : ℕ} (hs : Squarefree d) {z : ℚ_[p]} (hz : ‖z‖ < 1)
    (h : ‖2 * (d : ℚ_[p])‖ ≤ ‖z‖^2) :
    p = 2 ∧ ‖(d : ℚ_[p])‖ = ‖(p : ℚ_[p])‖ ∧ ‖z‖ = ‖(p : ℚ_[p])‖ := by
  have dz := drop hz
  have pos : 0 < ‖(p : ℚ_[p])‖ := ppos
  rw [norm_mul] at h
  have hd := norm_lower (p := p) hs
  have h₂ : ‖(2 : ℚ_[p])‖ ≤ ‖(p : ℚ_[p])‖ := by
    apply le_of_mul_le_mul_right _ pos
    rw [← sq]
    calc
      _ ≤ ‖(2 : ℚ_[p])‖ * ‖(d : ℚ_[p])‖ := by gcongr
      _ ≤ _ := h.trans (by gcongr)
  have hp : p = 2 :=
    (Nat.prime_dvd_prime_iff_eq Fact.out (by decide)).mp (Padic.norm_natCast_lt_one_iff.mp
      (by simpa using h₂.trans_lt Padic.norm_p_lt_one))
  rw [show (2 : ℚ_[p]) = (p : ℚ_[p]) by simp [hp]] at h
  have ed := le_of_mul_le_mul_left (h.trans (by rw [← sq]; gcongr)) pos
  rw [ed.antisymm hd, ← sq] at h
  exact ⟨hp, ed.antisymm hd, dz.antisymm (le_of_pow_le_pow_left₀ (by decide) (by positivity) h)⟩

lemma half : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 2))

lemma not_four (V : WeierstrassCurve ℤ_[2]) :
    ‖((algebraMap ℤ_[2] ℚ_[2]) V.c₄)‖ ≠ 1/4 := by
  let i := algebraMap ℤ_[2] ℚ_[2]
  let y := V.a₁^2 * V.a₂ + 2 * V.a₂^2 - 3 * V.b₄
  have eq : V.c₄ - V.a₁^4 = 2^3*y := by
    unfold y c₄ b₂; ring
  intro h
  have a : ‖i V.c₄ - i V.a₁^4‖ < ‖i V.c₄‖ := by
    rw [← map_pow, ← map_sub, eq, map_mul, map_pow, map_ofNat, norm_mul, norm_pow, half, h]
    linarith [show ‖i y‖ ≤ 1 from y.property]
  have e := Padic.norm_eq_of_norm_sub_lt_left a
  rw [h, norm_pow] at e
  have b : ‖i V.a₁‖ < 1 := by
    by_contra! he
    linarith [one_le_pow₀ (n := 4) he]
  have c := pow_le_pow_left₀ (norm_nonneg _) (drop b) 4
  rw [← e, Padic.norm_p] at c
  norm_num at c

lemma minimal (d : ℕ) [NeZero d] (hs : Squarefree d) :
    ((W d).map (algebraMap ℚ ℚ_[p])).IsMinimal ℤ_[p] := by
  rw [Comparator.Elliptic.minimal_iff]
  refine ⟨⟨modelR d ℤ_[p], (modelR_eq d _).symm⟩, ?_⟩
  -- Like Three89.Minimal; here a discriminant and c₄ test.
  rintro c ⟨⟨V, e⟩⟩
  let z := (c.u : ℚ_[p])
  suffices 1 ≤ ‖z‖ by
    exact ⟨⟨z⁻¹, by rw [norm_inv]; exact inv_le_one_of_one_le₀ this⟩, rfl⟩
  unfold baseChange at e
  by_contra! hz
  have h : (2 * (d : ℚ_[p]))^6 = z^12 * (algebraMap ℤ_[p] ℚ_[p]) V.Δ := by
    rw [← map_Δ, ← e, variableChange_Δ, ← mul_assoc, ← mul_pow]
    simp [z]
    ring
  obtain ⟨rfl, ed, ez⟩ := p_eq_two hs hz (by
    apply le_of_pow_le_pow_left₀ (n := 6) (by decide) (sq_nonneg _)
    rw [← norm_pow, h, norm_mul, norm_pow, ← pow_mul]
    exact mul_le_of_le_one_right (by positivity) V.Δ.property)
  apply not_four V
  have c4 : (W d).c₄ = 2^4 * 3 * d^2 := by simp [c₄, b₂, b₄]; ring
  have unit : ‖(3 : ℚ_[2])‖ = 1 := by simpa using (unit (show ¬2 ∣ 3 by decide))
  rw [← map_c₄, ← e, variableChange_c₄, map_c₄, c4]
  dsimp only [z] at ez
  simp only [map_mul, map_pow, map_ofNat, map_natCast, Units.val_inv_eq_inv_val,
    norm_mul, norm_pow, norm_inv, ed, ez, unit, Nat.cast_ofNat, half]
  norm_num

end Reduction

theorem minimal (d : ℕ) [NeZero d] (hs : Squarefree d) : BSDSpec.Elliptic.Minimal (W d) :=
  fun _ => Reduction.minimal _ hs

theorem exists_dt_basis (d : ℕ) [NeZero d] (hs : Squarefree d) :
    ∃ b : Module.Basis Unit ℚ (E d).Lie, dt (W d) (b ()) = 1 ∧ (E d).IsNeronBasis b := by
  obtain ⟨b, hb, h⟩ := Comparator.Elliptic.basis_global (minimal d hs)
  exact ⟨b, by erw [hb, map_neg, dt_dg, neg_neg], h⟩

open CategoryTheory in
set_option backward.isDefEq.respectTransparency false in
-- As in Three89.Local via good_of_cubic
theorem goodAt (d : ℕ) [NeZero d] (p : Nat.Primes) (h : ¬ p.val ∣ 2*d) :
    (E d).GoodAt (ratPlace p) := by
  have := elliptic_modelR d (R := ℤ_[p])
    (by
      rw [PadicInt.isUnit_iff]
      simpa using (PadicInt.norm_natCast_eq_one_iff (p := p.val)).mpr
        (p.prop.coprime_iff_not_dvd.mpr h))
  apply good_of_cubic (F := ℚ_[p]) (modelR d ℤ_[p]) ((E d).locAV _)
  change grp ((modelR d ℤ_[p]).map (algebraMap ℤ_[p] ℚ_[p])) ≅
    grp ((W d).map (algebraMap ℚ ℚ_[p]))
  exact Change.iso 1 (by rw [one_smul]; exact (modelR_eq d _).symm)

namespace Reduction

variable {d : ℕ} [NeZero d]
variable {p : ℕ} [Fact p.Prime]
local notation "K" => ℚ_[p]

def Regular (P : (E d).pts K) : Prop :=
  P ≠ 0 → ‖x P‖ ≤ 1 → ‖y P‖ ≤ 1 →
    ‖2 * y P‖ = 1 ∨ ‖3 * x P ^ 2 - d ^ 2‖ = 1

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
lemma component (d : ℕ) [NeZero d] (hs : Squarefree d) (q : Nat.Primes) :
    ∃ G : Type, ∃ _ : AddCommGroup G, Nat.card G = (E d).tamagawa (ratPlace q) ∧
      ∃ f : (E d).pts ℚ_[q] →+ G, Function.Surjective f ∧ ∀ P, f P = 0 ↔ Regular P := by
  obtain ⟨h, h'⟩ := Comparator.Elliptic.component (Star.minimal d hs) q
  let e := ofPt (W d) (algebraMap ℚ ℚ_[q])
  let s := BSDSpec.Elliptic.smoothSubgroup (W d) q
  refine ⟨_, _, h', (QuotientAddGroup.mk' s).comp e.symm.toAddMonoidHom,
    (QuotientAddGroup.mk'_surjective s).comp e.symm.surjective, ?_⟩
  rintro P
  obtain ⟨Q, rfl⟩ := e.surjective P
  change ((e.symm (e Q) : _) : _ ⧸ s) = 0 ↔ _
  rw [e.symm_apply_apply, QuotientAddGroup.eq_zero_iff]
  refine (h _).trans ?_
  cases Q
  · exact iff_of_true trivial (fun h => (h (map_zero e)).elim)
  simp [BSDSpec.Elliptic.nonsingular, e, Regular, baseChange, ofPt_some,
    ← sub_eq_add_neg]
  rw [norm_sub_rev]
  exact ⟨fun k _ => k, fun k => k (aff_ne_zero _ _ _ _)⟩

lemma nat_bound (n : ℕ) : ‖(n : K)‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p:=p) n

lemma sub_small {a b : K} {r : ℝ} (ha : ‖a‖ < r) (hb : ‖b‖ < r) : ‖a-b‖ < r := by
  rw [sub_eq_add_neg]
  exact (Padic.nonarchimedean a (-b)).trans_lt (by simpa using And.intro ha hb)

lemma sub_le {a b : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a-b‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact (Padic.nonarchimedean ..).trans (max_le ha (by simpa))

lemma mul_small {a b : K} (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1) : ‖a*b‖ < 1 := by
  rw [norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg a) hb) ha

lemma singular {P : (E d).pts K} (h : ¬ Regular P) (hd : p ∣ 2*d) :
    P ≠ 0 ∧ ∀ z : K, ‖z‖ ≤ 1 → z^2 = d^2 → ‖x P - z‖ < 1 := by
  unfold Regular at h
  push Not at h
  obtain ⟨hne, hx, hy, h₂, h₃⟩ := h
  refine ⟨hne, fun z hz ez => ?_⟩
  have hd' : ‖2 * (d : K)‖ < 1 := by simpa using Padic.norm_natCast_lt_one_iff.mpr hd
  have a : ‖2 * y P‖ < 1 := by
    refine lt_of_le_of_ne ?_ h₂
    rw [norm_mul]; exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) (by simpa using nat_bound (p:=p) 2)) hy
  have b : ‖(3*x P^2-d^2) + (2*d)*d‖ < 1 := by
    refine (Padic.nonarchimedean ..).trans_lt (max_lt
      (lt_of_le_of_ne ?_ h₃) (mul_small hd' (nat_bound _)))
    apply sub_le
    · rw [norm_mul, norm_pow]
      exact _root_.le_trans (_root_.mul_le_of_le_one_left (by positivity) (by simpa using nat_bound (p:=p) 3))
        (pow_le_one₀ (norm_nonneg _) hx)
    · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (nat_bound d)
  by_contra! hl
  have h3 := one_le_pow₀ (n:=3) hl
  rw [← norm_pow, show (x P-z)^3 = ((3*x P^2-d^2)+(2*d)*d)*(x P-z) - (2*y P)*y P by
    linear_combination 2 * eqnE P + (3*x P - z) * ez] at h3
  exact h3.not_gt (sub_small (mul_small b (sub_le hx hz)) (mul_small a hy))

local notation "r" => ‖(p : K)‖

lemma translate_bound {P Q : (E d).pts K} (hQ : Q ≠ 0) (hy : y Q = 0)
    (h : ∀ R : (E d).pts K, ¬ Regular R → R ≠ 0 ∧ ‖x R - x Q‖ < 1)
    (hP : ¬ Regular P) (hT : ¬ Regular (P+Q)) :
    ‖x P-x Q‖ ≤ r ∧ ‖3*x Q^2-d^2‖ ≤ ‖x P-x Q‖ * r := by
  obtain ⟨ne, lt⟩ := h _ hP
  obtain ⟨hne, hlt⟩ := h _ hT
  refine ⟨drop lt, ?_⟩
  have hx : x P ≠ x Q := by
    rw [Ne, x_eq_iff ne hQ]
    rintro (rfl|rfl)
    · exact hne ((dup_zero_E _).mpr hy)
    · exact hne (neg_add_cancel _)
  rw [x_add_root ne hQ hy hx, add_sub_cancel_left] at hlt
  have b := drop hlt
  rw [norm_div, div_le_iff₀' (norm_pos_iff.mpr (sub_ne_zero.mpr hx))] at b
  exact b

lemma bound_root {P Q : (E d).pts K} (hQ : Q ≠ 0) (hy : y Q = 0)
    (le : ‖x Q‖ ≤ 1) (e : x Q^2 = d^2) (hP : ¬ Regular P)
    (hT : ¬ Regular (P+Q)) (hd : p ∣ 2*d) :
    ‖x P-x Q‖ ≤ r ∧ ‖2*(d:K)^2‖ ≤ ‖x P-x Q‖ * r := by
  rw [show 2*(d:K)^2 = 3*x Q^2-d^2 by rw [e]; ring]
  exact translate_bound hQ hy
    (fun _ hr => ⟨(singular hr hd).1, (singular hr hd).2 _ le e⟩) hP hT

lemma two_smooth (hs : Squarefree d) (hd : p ∣ d) (P : (E d).pts K) :
    ∃ Q : (E d).pts K, Q+Q=0 ∧ Regular (P+Q) := by
  have hd' := norm_sf hs hd
  have m : p ∣ 2*d := dvd_mul_of_dvd_right hd _
  by_contra! h
  have hP := h 0 (add_zero _)
  rw [add_zero] at hP
  have h' Q (hy : y Q = 0) := h Q ((dup_zero_E _).mpr hy)
  have b0 := translate_bound (D_ne d K) (y_D ..) (by
    intro R hR
    obtain ⟨hne, a⟩ := singular hR m
    rw [x_D, sub_zero]
    refine ⟨hne, ?_⟩
    rw [← sub_add_cancel (x R) d]
    exact (Padic.nonarchimedean ..).trans_lt (max_lt (a _ (nat_bound _) rfl)
      (hd'.trans_lt Padic.norm_p_lt_one))) hP (h' _ (y_D ..))
  rw [x_D] at b0
  rw [sub_zero, show (3:K)*0^2-d^2 = -(d:K)^2 by ring, norm_neg, norm_pow, hd', sq] at b0
  have ex := b0.1.antisymm (le_of_mul_le_mul_right b0.2 ppos)
  have lo (Q : (E d).pts K) (hn : Q ≠ 0) (hy : y Q = 0) (hl : ‖x Q‖ ≤ 1) (he : x Q^2 = d^2) :
      ‖2*(d:K)‖ ≤ ‖x P-x Q‖ := by
    apply le_of_mul_le_mul_right _ (ppos (p:=p))
    refine le_trans (le_of_eq ?_) (bound_root hn hy hl he hP (h' Q hy) m).2
    rw [sq, ← mul_assoc, norm_mul (2 * (d:K)), hd']
  have a := lo _ (Dplus_ne d K) (y_Dplus ..) (by rw [x_Dplus]; apply nat_bound) (by simp)
  have b := lo _ (Dminus_ne d K) (y_Dminus ..) (by rw [x_Dminus, norm_neg]; apply nat_bound) (by simp)
  rw [x_Dplus] at a
  rw [x_Dminus, sub_neg_eq_add] at b
  have e : ‖x P-d‖ = ‖x P+d‖ := by
    apply le_antisymm
    · rw [show x P-d = x P+d + -(2*d) by ring]
      exact (Padic.nonarchimedean ..).trans (max_le le_rfl (by rwa [norm_neg]))
    · rw [show x P+d = x P-d + 2*d by ring]
      exact (Padic.nonarchimedean ..).trans (max_le le_rfl a)
  let z := y P / (x P-d)
  have hz : ‖z‖^2 = r := by
    have pos : 0 < ‖x P-d‖ := (norm_pos_iff.mpr
      (mul_ne_zero two_ne_zero (dne d K))).trans_le a
    unfold z
    rw [norm_div, div_pow, div_eq_iff (by positivity),
      ← norm_pow, eqnE_fact, norm_mul, norm_mul, ex, e, sq, mul_assoc]
  have lt : ‖z‖ < 1 := by
    by_contra! h'
    exact Padic.norm_p_lt_one.not_ge (hz ▸ one_le_pow₀ h')
  exact psq.not_ge (hz.ge.trans (pow_le_pow_left₀ (norm_nonneg z) (drop lt) 2))

lemma root_singular {Q : (E d).pts K} (hne : Q ≠ 0) (hy : y Q = 0)
    (hx : ‖x Q‖ ≤ 1) (h : ‖3 * x Q^2 - d^2‖ < 1) : ¬Regular Q := by
  intro reg
  rcases reg hne hx (by simp [hy]) with l|l
  · simp [hy] at l
  · exact h.ne l

omit [NeZero d] in
lemma root_lt (hd : p ∣ 2*d) (z : K) (e : z^2 = d^2) :
    ‖3*z^2-d^2‖ < 1 := by
  rw [e, show 3*(d:K)^2-d^2 = (2*d)*d by ring]
  exact mul_small (by simpa using Padic.norm_natCast_lt_one_iff.mpr hd) (nat_bound _)

lemma plus_singular (hd : p ∣ 2*d) : ¬ Regular (Dplus d K) :=
  root_singular (Dplus_ne d K) (y_Dplus ..) (by rw [x_Dplus]; apply nat_bound)
    (root_lt hd _ (by simp))

lemma two_regular (hd : p ∣ d) {Q : (E d).pts K} (h : Q+Q = 0) (rQ : Regular Q) : Q = 0 := by
  have hd' : p ∣ 2*d := dvd_mul_of_dvd_right hd _
  rcases (two_E Q).mp h with rfl|rfl|rfl|rfl
  · rfl
  · refine (root_singular (D_ne d K) (y_D ..) (by simp) ?_ rQ).elim
    rw [x_D]
    simpa [sq] using mul_small (Padic.norm_natCast_lt_one_iff.mpr hd) (nat_bound d)
  · exact (plus_singular hd' rQ).elim
  · exact (root_singular (Dminus_ne d K) (y_Dminus ..)
      (by rw [x_Dminus, norm_neg]; apply nat_bound)
      (root_lt hd' _ (by simp)) rQ).elim

variable {G₀ : Type} [AddCommGroup G₀] (f : (E d).pts ℚ_[p] →+ G₀)
  (surj : Function.Surjective f) (reg : ∀ P, f P = 0 ↔ Regular P)

include f surj reg

lemma card_four (hs : Squarefree d) (hd : p ∣ d) : Nat.card G₀ = 4 := by
  rw [← two_card d K, ← Nat.card_coe_set_eq]
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun P => f P.1) ⟨?_, ?_⟩)
  · rintro ⟨P, hp : _ + _ = 0⟩ ⟨Q, hq : _ + _ = 0⟩ (h : f P = f Q)
    have hz : P-Q+(P-Q) = 0 := by rw [sub_add_sub_comm, hp, hq, sub_self]
    obtain rfl := sub_eq_zero.mp (two_regular hd hz ((reg _).mp (by rw [map_sub, h, sub_self])))
    rfl
  · rintro g
    obtain ⟨P, hP⟩ := surj (-g)
    obtain ⟨Q, hQ, hr⟩ := two_smooth hs hd P
    rw [← reg, map_add, hP, neg_add_eq_zero] at hr
    exact ⟨⟨Q, hQ⟩, hr.symm⟩

lemma card_two (hd : ¬ p ∣ d) (hd' : p ∣ 2*d) : Nat.card G₀ = 2 := by
  let Q := Dplus d K
  have hn : f Q ≠ 0 := mt (reg _).mp (plus_singular hd')
  have all (g : G₀) : g = 0 ∨ g = f Q := by
    obtain ⟨P, hP⟩ := surj (-g)
    by_contra! h
    have ba : ¬ Regular P := by
      rw [← reg, hP, neg_eq_zero]
      exact h.1
    have bb : ¬ Regular (P+Q) := by
      rw [← reg, map_add, hP, neg_add_eq_zero]
      exact h.2
    have c := bound_root (Dplus_ne d K) (y_Dplus ..)
      (by rw [x_Dplus]; apply nat_bound) (by simp) ba bb hd'
    have hp : p = 2 := (Nat.prime_dvd_prime_iff_eq Fact.out (by decide)).mp
      (((Fact.out : p.Prime).dvd_mul.mp hd').resolve_right hd)
    rw [norm_mul, norm_pow, unit hd, one_pow, mul_one,
      show (2:K)=(p : K) by simp [hp]] at c
    exact psq.not_ge (c.2.trans (by rw [sq]; gcongr; exact c.1))
  have eq : ({0, f Q} : Set _) = Set.univ := Set.eq_univ_of_forall (fun g => all g)
  rw [← Set.ncard_univ, ← eq, Set.ncard_pair hn.symm]

end Reduction

/-- Exact Tamagawa factors. -/
theorem tamagawa {d : ℕ} [NeZero d] (hs : Squarefree d) (p : Nat.Primes) :
    (E d).tamagawa (ratPlace p) =
      if p.val ∣ d then 4 else if p.val = 2 then 2 else 1 := by
  obtain ⟨G, _, h, f, s, t⟩ := Reduction.component d hs p
  split_ifs with hd hp
  · exact h.symm.trans (Reduction.card_four f s t hs hd)
  · exact h.symm.trans (Reduction.card_two f s t hd (by rw [hp]; exact dvd_mul_right ..))
  · exact (goodAt d p (fun hx => hp
      ((Nat.prime_dvd_prime_iff_eq p.prop (by decide)).mp
        ((p.prop.dvd_mul.mp hx).resolve_right hd)))).tamagawa_eq_one

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
