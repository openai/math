module
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Green
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Height
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Contact

/-!
# Estimates on circles near the origin

In particular a lower bound with sharp leading constant for the
Green value at infinite places on $|x|=r^{-2}$. Use the chordal identity
with a second point selected by approximate extremization of an
auxiliary function.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve
open OAI.NumberTheory.RankCircuits.EC Real

variable (E : Curve)


section

variable (σ : Emb KB none)

local notation "d" => E.deltaV σ.av
local notation "u" => E.arch σ
local notation "C" => (E.geo.Cgeo : ℝ)
local notation "v" => σ.av

private theorem d_x (Q : E.Point KB) :
    d Q ^ 2 * (v).abs Q.x ≤ C := by
  rcases eq_or_ne Q 0 with rfl|hq
  · simpa only [deltaV_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul] using zero_le_one.trans E.Cgeo_ge
  rw [← E.greenV_of_ne _ hq]
  exact (mul_le_mul_of_nonneg_left (le_max_right ..) (sq_nonneg _)).trans
    (E.greenV_x v Q).2

public theorem arch_circle {r : ℝ} (hr : 0 ≤ r) {P : E.Point KB}
    (hx : (v).abs P.x * r ^ 2 = 1) :
    ‖u P‖ ≤ C ^ 2 * r := by
  have hc := E.Cgeo_ge
  rw [sq, mul_assoc]
  refine (E.arch_bound σ P).2.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hc))
  apply (sq_le_sq₀ (E.deltaV_nonneg ..) (by positivity)).mp
  calc
    _ = d P ^ 2 * (v).abs P.x * r ^ 2 := by rw [mul_assoc, hx, mul_one]
    _ ≤ C ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_right
      ((E.d_x σ P).trans (le_self_pow₀ hc (by decide))) (sq_nonneg _)
    _ = _ := (mul_pow ..).symm

private theorem barrier {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ Q : E.Point KB, 1 ≤ (4*C^3) * d Q ∧
      ∀ P : E.Point KB, ‖u P‖ ≤ C^2*r → d Q ≤ d (Q+P) + (4*C^4+1)*r := by
  have hc := E.Cgeo_ge
  let f (Q : E.Point KB) := 4*C^2 * ‖u Q‖ - d Q
  have bdd : BddAbove (Set.range f) := by
    refine ⟨4*C^2 * (1/2), ?_⟩
    rintro _ ⟨Q, rfl⟩
    exact (sub_le_self _ (E.deltaV_nonneg ..)).trans
      (mul_le_mul_of_nonneg_left (Pt.norm_le _) (by positivity))
  have peak : 3 ≤ ⨆ Q, f Q := by
    obtain ⟨Q,hq,xq⟩ := E.affine_exists 0
    have h := (E.greenV_x v Q).1
    rw [xq, map_zero, max_eq_left zero_le_one, mul_one, E.greenV_of_ne _ hq,
      div_le_iff₀ (by positivity)] at h
    have hd := E.deltaV_nonneg v Q
    have h' : 1 ≤ C * d Q := by
      apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
      rw [one_pow, mul_pow, mul_comm]
      exact h.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hc (by decide)) (sq_nonneg _))
    refine le_trans ?_ (le_ciSup bdd Q)
    unfold f
    nlinarith only [hc, h', hd, mul_le_mul_of_nonneg_left (E.arch_bound σ Q).1
      (zero_le_one.trans hc)]
  obtain ⟨Q,hQ⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ Q, f Q) hr)
  have bound (P) : f P ≤ f Q + r := (le_ciSup bdd P).trans (sub_le_iff_le_add.mp hQ.le)
  refine ⟨Q, ?_, ?_⟩
  · have hf : 2 ≤ f Q := by linarith
    unfold f at hf
    linarith only [hf, E.deltaV_nonneg v Q, mul_le_mul_of_nonneg_left
      (E.arch_bound σ Q).2 (sq_nonneg C)]
  intro P hp
  have hnorm : ‖u Q‖ ≤ ‖u (Q+P)‖ + C^2*r :=
    calc
      _ = ‖u (Q+P) - u P‖ := by rw [map_add, add_sub_cancel_right]
      _ ≤ _ := (norm_sub_le ..).trans (add_le_add le_rfl hp)
  have h := bound (Q+P)
  unfold f at h
  linarith only [h, mul_le_mul_of_nonneg_left hnorm (sq_nonneg C)]

private theorem rel_bound {s t M e : ℝ} (hM : 0 ≤ M)
    (he : 0 ≤ e) (hsmall : M * e ≤ 1/2) (hs : 1 ≤ M * s) (h : s ≤ t + e) :
    s ≤ t * exp (2 * M * e) := by
  have ht : (1:ℝ)/2 ≤ M * t := by linarith [mul_le_mul_of_nonneg_left h hM]
  have ht' := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ M*t)
    (show 0 < M by contrapose! ht; rw [le_antisymm ht hM, zero_mul]; norm_num)
  calc
    s ≤ t * (2 * M * e + 1) := by linarith [mul_le_mul_of_nonneg_right ht he]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) ht'

end

open Filter Topology
local notation "C" => (E.geo.Cgeo : ℝ)

private theorem exists_gc :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ σ : Emb KB none, ∀ P : E.Point KB,
      σ.av.abs P.x * r^2 = 1 → r ≤ E.greenV σ.av P * exp (k*r) := by
  have hc := E.Cgeo_ge
  let D := 4*C^3
  let K := 4*C^4 + 1
  let X := D^2 * C
  have hD : 0 < D := by unfold D; positivity
  have hK : 0 < K := by unfold K; positivity
  have hX : 0 < X := by unfold X; positivity
  refine ⟨X/2 + 2*D*K, by positivity, ?_⟩
  have ev : ∀ᶠ r in 𝓝[>] (0:ℝ), D*(K*r) ≤ 1/2 :=
    ((tendsto_nhdsWithin_of_tendsto_nhds ((tendsto_id.const_mul K).const_mul D)).eventually
      (ge_mem_nhds (by norm_num)))
  filter_upwards [ev, Ioc_mem_nhdsGT zero_lt_one] with r hr0 hr'
  obtain ⟨hr,hr'⟩ := hr'
  intro σ P hp
  let v := σ.av
  let d := E.deltaV v
  have pne : P ≠ 0 := by rintro rfl; simp at hp
  rw [E.greenV_of_ne _ pne]
  obtain ⟨Q,hq,h⟩ := E.barrier σ hr hr'
  change 1 ≤ D * d Q at hq
  have dq : 0 < d Q := pos_of_mul_pos_right (zero_lt_one.trans_le hq) hD.le
  have qne : Q ≠ 0 := by rintro rfl; simp [d] at dq
  have xq : v.abs Q.x ≤ X :=
    calc
      _ ≤ (D * d Q)^2 * v.abs Q.x :=
        le_mul_of_one_le_left (v.abs.nonneg _) (one_le_pow₀ hq)
      _ = D^2 * (d Q ^ 2 * v.abs Q.x) := by ring
      _ ≤ X := mul_le_mul_of_nonneg_left (E.d_x σ Q) (sq_nonneg _)
  have hqp : v.abs (Q.x - P.x) * r^2 ≤ exp (X*r) :=
    calc
      _ ≤ (X + v.abs P.x) * r^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        rw [sub_eq_add_neg]
        exact (v.abs.add_le ..).trans (add_le_add xq (v.abs.map_neg _).le)
      _ ≤ X*r+1 := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (by nlinarith) hX.le) hp.le
      _ ≤ _ := add_one_le_exp _
  let f := exp (2 * D * (K*r))
  have hf : 0 < f := exp_pos _
  have hu := E.arch_circle σ hr.le hp
  have h₁ : d Q ≤ d (Q+P) * f :=
    rel_bound hD.le (by positivity) hr0 hq (h _ hu)
  have h₂ : d Q ≤ d (Q-P) * f :=
    rel_bound hD.le (by positivity) hr0 hq (by rw [sub_eq_add_neg]; exact h _ (by simpa))
  have h₃ : d Q^2 ≤ d Q^2 * d P^2 * v.abs (Q.x-P.x) * f^2 := by
    have ch : d Q^2 * d P^2 * v.abs (Q.x-P.x) = d (Q+P) * d (Q-P) :=
      E.deltaV_chord _ qne pne
    rw [ch, sq (d Q), sq f, mul_mul_mul_comm]
    exact mul_le_mul h₁ h₂ dq.le (dq.le.trans h₁)
  rw [mul_assoc, mul_assoc] at h₃
  have h₄ : 1 ≤ d P^2 * (v.abs (Q.x-P.x) * f^2) :=
    le_of_mul_le_mul_left (by rw [mul_one]; exact h₃) (sq_pos_of_pos dq)
  apply (sq_le_sq₀ hr.le (mul_nonneg (E.deltaV_nonneg ..) (exp_pos _).le)).mp
  calc
    _ ≤ (d P^2 * (v.abs (Q.x-P.x) * f^2)) * r^2 :=
      le_mul_of_one_le_left (sq_nonneg _) h₄
    _ = d P^2 * ((v.abs (Q.x-P.x) * r^2) * f^2) := by ring
    _ ≤ d P^2 * (exp (X*r) * f^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hqp (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by
      rw [mul_pow (E.deltaV _ _) _ 2]
      congr 1
      dsimp [f]
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
      congr 1
      push_cast
      ring

public theorem arch_green_circle :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ σ : Emb KB none, ∀ P : E.Point KB,
      σ.av.abs P.x * r^2 = 1 → r ≤ E.greenV σ.av P * exp (k*r) :=
  E.exists_gc

private theorem x_large_circle {r X : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hx : X*r^2 = 1) : 1 < X :=
  lt_of_mul_lt_mul_right (by rw [hx, one_mul]; nlinarith) (sq_nonneg r)

public theorem arch_y_circle :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ σ : Emb KB none, ∀ P : E.Point KB,
      σ.av.abs P.x * r^2 = 1 → 1 ≤ (σ.av.abs P.y * r^3) * exp (k*r) := by
  let A : ℝ := |(E.a : ℝ)|
  let B : ℝ := |(E.b : ℝ)|
  have hB : 0 ≤ B := abs_nonneg _
  have hm : 0 ≤ A+B := add_nonneg (abs_nonneg _) hB
  refine ⟨A+B, hm, ?_⟩
  have ev : ∀ᶠ r in 𝓝[>] (0:ℝ), 1*((A+B)*r) ≤ 1/2 :=
    (tendsto_nhdsWithin_of_tendsto_nhds ((tendsto_id.const_mul (A+B)).const_mul 1)).eventually
      (ge_mem_nhds (by norm_num))
  filter_upwards [ev, Ioo_mem_nhdsGT zero_lt_one] with r hr0 hr'
  obtain ⟨hr,hr'⟩ := hr'
  intro σ P hx
  let v := σ.av
  have x1 := (x_large_circle hr hr' hx).le
  have pne : P ≠ 0 := by rintro rfl; simp at hx
  have err : v.abs (E.a*P.x+E.b) ≤ (A+B) * v.abs P.x := by
    have ha : v.abs E.a = A := by simp [v,A]
    have hb : v.abs E.b = B := by simp [v,B]
    refine (v.abs.add_le ..).trans ?_
    rw [map_mul, ha, hb, add_mul]
    exact add_le_add le_rfl (le_mul_of_one_le_right hB x1)
  have hd : 1 ≤ (v.abs P.y*r^3)^2 + (A+B)*r :=
    calc
      _ = v.abs (P.x^3) * r^6 := by
        rw [map_pow, show r^6 = (r^2)^3 by ring, ← mul_pow, hx, one_pow]
      _ ≤ (v.abs P.y ^ 2 + (A+B)*v.abs P.x) * r^6 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [← map_pow]
        nth_rw 1 [show P.x^3 = P.y^2 + -(E.a*P.x+E.b) by rw [Point.on pne]; ring]
        exact (v.abs.add_le ..).trans (add_le_add le_rfl ((v.abs.map_neg _).le.trans err))
      _ = (v.abs P.y*r^3)^2 + (A+B)*((v.abs P.x*r^2)*r^4) := by ring
      _ ≤ _ := by
        rw [hx, one_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (pow_le_of_le_one hr.le hr'.le (by decide)) hm)
  apply (sq_le_sq₀ zero_le_one
    (mul_nonneg (mul_nonneg (v.abs.nonneg _) (by positivity)) (exp_pos _).le)).mp
  rw [one_pow, mul_pow, ← exp_nat_mul]
  simpa using rel_bound zero_le_one (mul_nonneg hm hr.le) hr0 (by norm_num) hd

public theorem fin_circle {p : Nat.Primes} (v : Abs (some p)) {r : ℝ}
    (hr : 0 < r) (hr' : r < 1) {P : E.Point KB} (hx : v.abs P.x * r^2 = 1) :
    E.greenV v P = r ∧ v.abs P.y * r^3 = 1 := by
  have x1 := x_large_circle hr hr' hx
  have he : exp (E.contact v P) * r = 1 := by
    apply (sq_eq_sq₀ (by positivity) zero_le_one).mp
    rw [mul_pow, one_pow, ← exp_nat_mul, contact, max_eq_right x1.le]
    push_cast
    rw [mul_div_cancel₀ _ (by norm_num), exp_log (zero_lt_one.trans x1), hx]
  constructor
  · apply (sq_eq_sq₀ (E.greenV_pos ..).le hr.le).mp
    have h := E.greenV_x_exact v P (.inr x1)
    rw [max_eq_right x1.le, mul_comm] at h
    exact mul_left_cancel₀ (zero_lt_one.trans x1).ne' (h.trans hx.symm)
  · have e : max 1 (v.abs P.y) * r^3 = 1 := by
      rw [← E.contact_y, show (3:ℝ) = (3:ℕ) by norm_num, exp_nat_mul, ← mul_pow, he, one_pow]
    rcases le_total 1 (v.abs P.y) with h|h
    · rwa [max_eq_right h] at e
    rw [max_eq_left h, one_mul] at e
    exact ((pow_lt_one₀ hr.le hr' (by decide)).ne e).elim

end OAI.NumberTheory.BSD.RADCOM.Curve
