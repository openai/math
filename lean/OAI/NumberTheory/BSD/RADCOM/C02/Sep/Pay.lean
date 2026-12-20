module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Swap

/-!
# Paying for lowering all tail columns

Track gain along a trajectory, with small cost per step even for
large powers. Estimate the paired-swap bound using convexity and
rapid decay of volume excess; amortize the subgradient drop by a
small potential.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Fare
open Real

noncomputable section

/-- Small tail bound on volume excess before taking powers. -/
@[expose] public def Decay (v : ℝ → ℝ) : Prop :=
  ∀ q : ℝ, -1 ≤ q → (2 + q)^4 * v q ≤ 10^(-8 : ℤ)

namespace Pay

/-- Potential inputs. m ≥ 1 is power, b ∈ [√m,2√m]. -/
private structure Law (m : ℝ) (v k : ℝ → ℝ) : Prop where
  one_le : 1 ≤ m
  nn (q) : 0 ≤ v q
  decay : Decay v
  cv : ConvexOn ℝ Set.univ v
  anti : Antitone v
  step (q d : ℝ) :
    k (q+d) ≤ k q + 0.0002 + 2*m*(v q + v (q+d) - 2*v (q + d/2 + 1000*d^2))

namespace Law

variable {m : ℝ} {v k : ℝ → ℝ} (l : Law m v k)

private def p (_l : Law m v k) (q : ℝ) : ℝ :=
  -sSup ((fun x => (v q - v x)/(q - x)) '' Set.Iio q)

private lemma subgrad (q t : ℝ) : v q - (t-q) * l.p q ≤ v t := by
  let s := (fun x => (v q - v x)/(q - x)) '' Set.Iio q
  have hb (y) (hy : q < y) : (v y - v q)/(y-q) ∈ upperBounds s := by
    rintro _ ⟨x,(hx : x < q),rfl⟩
    exact l.cv.slope_mono_adjacent trivial trivial hx hy
  change v q - (t-q) * -sSup s ≤ v t
  rcases lt_trichotomy t q with h|rfl|h
  · have hm : (v q - v t)/(q-t) ≤ sSup s :=
      le_csSup ⟨_,hb _ (lt_add_one q)⟩ ⟨_,h,rfl⟩
    rw [div_le_iff₀ (sub_pos.mpr h)] at hm
    linarith
  · simp
  · have hm : sSup s ≤ (v t - v q)/(t-q) :=
      csSup_le ((Set.nonempty_Iio).image _) (fun _ hx => hb _ h hx)
    rw [le_div_iff₀ (sub_pos.mpr h)] at hm
    linarith

private lemma pnn (q : ℝ) : 0 ≤ l.p q := by
  linarith [l.subgrad q (q+1), l.anti (le_add_of_nonneg_right (a := q) zero_le_one)]

private lemma panti : Antitone l.p := by
  intro x y h
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
    linear_combination l.subgrad x y + l.subgrad y x

private lemma pdecay {q : ℝ} (h : 0 ≤ q) :
    (1+q)^4 * l.p q ≤ 0.00000001 := by
  have he := l.decay (q-1) (by linarith)
  rw [show 2 + (q-1) = 1 + q by ring] at he
  have hv : l.p q ≤ v (q - 1) := by linarith [l.subgrad q (q-1), l.nn q]
  exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans (he.trans (by norm_num))

private def pot (b q : ℝ) : ℝ :=
  4*b*(1+q)^2 * l.p q

private lemma pay_step {b q d : ℝ} (hb : 0 ≤ b) (hm : m ≤ b^2)
    (hq : 0 ≤ q) (hd : 0 ≤ d) (he : b*d ≤ 2*(1+q)^2) :
    k (q+d) + l.pot b (q+d) ≤ k q + l.pot b q + 0.0004 := by
  have hm0 : 0 ≤ m := zero_le_one.trans l.one_le
  have hd2 : m * d^2 ≤ 4*(1+q)^4 := calc
    _ ≤ b^2 * d^2 := by gcongr
    _ ≤ _ := by
      rw [← mul_pow, show 4*(1+q)^4 = (2*(1+q)^2)^2 by ring]
      gcongr
  have hd1 : m * d ≤ 2*b*(1+q)^2 := by
    linear_combination d * hm + b * he
  have hpay₁ : m * d^2 * l.p q ≤ 4 * 0.00000001 :=
    (mul_le_mul_of_nonneg_right hd2 (l.pnn q)).trans (by
      rw [mul_assoc]; gcongr; exact l.pdecay hq)
  have hpay₂ := mul_le_mul_of_nonneg_right hd1 (sub_nonneg.mpr
    (l.panti (show q ≤ q+d by linarith)))
  have hpay₃ : b * ((1+(q+d))^2 - (1+q)^2) * l.p (q+d) ≤ 4 * 0.00000001 := by
    have hp : 1 ≤ 1+(q+d) := by linarith
    have he' : b*d ≤ 2 * (1+(q+d))^2 := he.trans (by gcongr; linarith)
    have hs : 2*(1+q) + d ≤ 2 * (1+(q+d))^2 := by nlinarith
    calc
      _ = b*d * (2*(1+q) + d) * l.p (q+d) := by ring
      _ ≤ 2 * (1+(q+d))^2 * (2 * (1+(q+d))^2) * l.p (q+d) :=
        mul_le_mul_of_nonneg_right (mul_le_mul he' hs (by positivity) (by positivity)) (l.pnn _)
      _ ≤ _ := by linear_combination 4*l.pdecay (add_nonneg hq hd)
  unfold pot
  linear_combination l.step q d + 4*m*l.subgrad q (q + d/2 + 1000*d^2)
    + 2*m*l.subgrad (q+d) q + 4000*hpay₁ + 2*hpay₂ + 4*hpay₃

private lemma ladder {b : ℝ} (hb : 0 ≤ b) (hm : m ≤ b^2)
    (n : ℕ) (hn : n+1 ≤ b) :
    k (b-1) ≤ k (b/(n+1)-1) + l.pot b (b/(n+1)-1) + n * 0.0004 := by
  induction n with
  | zero =>
    have : 0 ≤ l.pot b (b-1) := by
      unfold pot
      exact mul_nonneg (by positivity) (l.pnn _)
    simpa using this
  | succ n ih =>
    push_cast at hn ⊢
    let q := b/(n+1+1)-1
    let d := b/((n+1)*(n+1+1))
    have hq : 0 ≤ q := sub_nonneg.mpr ((one_le_div (by positivity)).mpr hn)
    have he : b*d ≤ 2*(1+q)^2 := by
      rw [show 1+q = b/(n+1+1) by unfold q; ring]
      unfold d
      have : 0 < b := by linarith
      field_simp
      linarith
    have eq : q+d = b/(n+1)-1 := by unfold q d; field_simp; ring
    have hs := l.pay_step hb hm hq (by unfold d; positivity) he
    rw [eq] at hs
    change k (b-1) ≤ k q + l.pot b q + _
    linear_combination ih (by linarith) + hs

include l in
private lemma close : ∃ q, k q + m * v q ≤ k 0 + 0.001 * √m := by
  let n := ⌊√m⌋₊
  let b := (n:ℝ)+1
  have hb : 0 < b := by unfold b; positivity
  have hn : (n:ℝ) ≤ √m := Nat.floor_le (by positivity)
  have hm : m ≤ b^2 := (sqrt_le_iff.mp (Nat.lt_floor_add_one _).le).2
  have hs : 1 ≤ √m := by simpa using sqrt_le_sqrt l.one_le
  have hk := l.ladder hb.le hm n le_rfl
  rw [show b / (n+1) - 1 = 0 by rw [div_self hb.ne', sub_self]] at hk
  have hv : m * v (b-1) ≤ 0.00000001 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (l.nn _))
      ((l.decay _ (by linarith)).trans (by norm_num))
    rw [show 2 + (b - 1) = b + 1 by ring]
    exact hm.trans ((sq_le_sq' (by linarith) (by linarith : b ≤ b+1)).trans
      (pow_le_pow_right₀ (by linarith) (by norm_num)))
  have hp : l.pot b 0 ≤ 4*b * 0.00000001 := by
    unfold pot
    linear_combination 4*b*l.pdecay le_rfl
  refine ⟨b-1, ?_⟩
  linarith

end Law
end Pay

open OAI.NumberTheory.HeckeWeil T QBox Filter

variable (f : Fare) [Price.ScoreRules] [WidthAPI] [VolAPI]

private lemma replace_tail {A E : Type} [Finite A] [Finite E] [Nonempty A]
    {u : QBox A E} (hu : u.Full) (hw : f.w u = 0)
    (v : QBox A E) (hh : f.h ≤ 0.00001)
    (hd : Decay (fun q => f.w (trail u v q))) (p : A ≃ A)
    (J : Type) [Fintype J] [Nonempty J] :
    let x := u.concat v
    f.gain (u.power J) ((u.perm p).power J) ≤
      f.w ((x.power J).concat ((x.perm p).power J)) - Fintype.card J * f.w x +
        0.002 * √(Fintype.card J) := by
  intro x
  have hm : (1:ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos
  have law : Pay.Law (Fintype.card J) (fun q => f.w (trail u v q)) (f.costAt u v J p) := by
    refine ⟨hm, fun q => ?_, hd, f.trail_convex u v hu, f.trail_anti u v hu, fun q d => ?_⟩
    · exact hw.symm.le.trans (f.w_mono hu (le_concat_left ..))
    · refine (f.step_raw u v hu p q d).trans (add_le_add ?_ le_rfl)
      linarith
  obtain ⟨q,hq⟩ := law.close
  have hx := f.bound_bare (J := J) u v hu p q
  rw [hw, sub_zero] at hx
  refine hx.trans (hq.trans ?_)
  have hf : x.Full := hu.concat v
  have hs : 1 ≤ √(Fintype.card J) := by simpa using sqrt_le_sqrt hm
  simp only [costAt, gain, trail_zero]
  rw [w_power _ hf]
  linarith [f.w_tag_le (hf.power J) ((x.perm p).power J)]

/-- The crossed lower bound survives adding a tail of rapid cost decay. -/
public lemma power_pay [Prism.WireAPI] [Gen.GetsRules]
    {E R : Type} [Fintype E] [Nonempty E] [Fintype R] [Nonempty R]
    (v : QBox (R × E × E) E)
    (he : f.h * √(log (Fintype.card E)) = 0.5)
    (hh : f.h ≤ 0.00001)
    (hd : Decay (fun q => f.w (trail ((band E E).repeatOn R) v q))) :
    let x := ((band E E).repeatOn R).concat v
    let y := x.perm ((Equiv.refl R).prodCongr (.prodComm E E))
    ∀ᶠ m : ℕ in atTop, ∀ (J : Type) [Fintype J] [Nonempty J], Fintype.card J = m →
      m * f.w x + 0.1 * √m ≤ f.w ((x.power J).concat (y.power J)) := by
  intro x y
  filter_upwards [f.gain_big_swap E R he] with m hm J _ _ e
  subst m
  have h := (hm J rfl).trans (f.replace_tail
    ((full_band E E).repeatOn _) ((f.w_repeat (full_band ..) _).trans (f.w_band ..))
    v hh hd _ _)
  linarith [sqrt_nonneg (Fintype.card J)]

end
end OAI.NumberTheory.BSD.RADCOM.Sep.Fare
