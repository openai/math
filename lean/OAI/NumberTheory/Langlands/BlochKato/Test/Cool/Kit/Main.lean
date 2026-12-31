module

public import OAI.NumberTheory.Langlands.Layout

/-!
# Zero-weight primary experiment

One run with a clip for each status of the high band.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Test.Cool.Kit

open Set

variable {P : Type} {i : Input P} (u : Kit i) (p : P)

def surcharge := u.k^2 * (1+u.e) / u.e

def zone : Set ℝ :=
  u.span .L ∩ u.s.core ∩
  (fun x => u.q p - x) ⁻¹' u.span .H ∩
  (fun x => x + u.q p) ⁻¹' u.s.core

def strip : Set ℝ := (fun x => u.q p - x) ⁻¹' u.s.core

def mainClip (j : Bool) : Clip Tag Bar where
  move := .square j .H .L .D .X .x
  region := u.zone p ∩ (if j then u.strip p else (u.strip p)ᶜ)
  ask :=
    { a := u.k/u.e
      b := if j then u.k/u.e * i.d p else 0
      c := -((1+u.e)*(u.k/u.e))
      charge := 1 + u.surcharge * i.d p }

def mainRun : Run P Tag Bar Bool := ⟨u.ν, u.mainClip⟩

/-- Debt interval on D. -/
def owes : Set ℝ := Ico 6 (7+2*u.e)

lemma mem_zone (x) : x ∈ u.zone p ↔
    x ∈ Ico 1 (1+u.e) ∧ x ∈ u.s.core ∧
    u.q p - x ∈ Ico 4 5 ∧ x + u.q p ∈ u.s.core := by
  simp only [zone, mem_inter_iff, and_assoc]
  rfl

lemma mem_main (j : Bool) (x) : x ∈ (u.mainClip p j).region ↔
    x ∈ u.zone p ∧ (j = true ↔ x ∈ u.strip p) := by
  cases j <;> simp [mainClip]

lemma measurable_zone : MeasurableSet (u.zone p) :=
  ((measurableSet_Ico.inter u.s.measurableSet_core).inter
    (measurableSet_Ico.preimage (by fun_prop))).inter
    (u.s.measurableSet_core.preimage (by fun_prop))

lemma measurable_strip : MeasurableSet (u.strip p) :=
  u.s.measurableSet_core.preimage (by fun_prop)

lemma measurable_main (j : Bool) : MeasurableSet (u.mainClip p j).region := by
  cases j
  · exact (u.measurable_zone p).inter (u.measurable_strip p).compl
  · exact (u.measurable_zone p).inter (u.measurable_strip p)

private def ρ := u.k*(1+u.e)/(u.e*u.s.T)

variable {u p}

lemma debt_zone {x} (hx : x ∈ u.zone p) : x + u.q p ∈ u.owes := by
  obtain ⟨⟨xl,xu⟩,-,⟨ql,qu⟩,-⟩ := (u.mem_zone p x).mp hx
  constructor <;> linarith

namespace Good

variable (h : u.Good)
include h

lemma debt_range : u.owes ⊆ u.span .D :=
  Ico_subset_Ico (show (1:ℝ) ≤ 6 by norm_num) (show 7+2*u.e ≤ 16 by linarith only [h.eu])

lemma d_nonneg (p : P) : 0 ≤ i.d p := ((h.hi.zeroWeight h.hw).d_range p).1

lemma surcharge_pos : 0 < u.surcharge := by
  have := h.kp
  have := h.ep
  unfold surcharge; positivity

private lemma lower : u.s.B 1 < u.ρ := by
  rw [ρ, lt_div_iff₀ (mul_pos h.ep h.Tpos)]
  calc
    _ = u.e * (u.s.B 1 * u.s.T) := by ring
    _ ≤ u.e := mul_le_of_le_one_right h.ep.le h.far
    _ < _ := by nlinarith only [h.ep, h.k.1]

private lemma upper : u.ρ ≤ u.e := by
  rw [ρ, div_le_iff₀ (mul_pos h.ep h.Tpos)]
  calc
    _ ≤ 2*2 := mul_le_mul h.k.2 (by linarith only [h.eo])
      (by linarith only [h.ep]) (by norm_num)
    _ ≤ _ := by linarith only [h.tiny]

omit h in private lemma split_q (x : ℝ) :
    u.s.B (u.q p) = u.s.B (u.q p - x) * u.s.B x := by
  rw [← Scale.B_add, sub_add_cancel]

private lemma quartic (x : ℝ) (sep : u.s.B (u.q p - x) ≤ u.s.B 1 * u.s.B x)
    {w : ℝ} (hw : 1/u.e/u.s.T * u.s.B x ≤ w) :
    8 * ((1+u.e) * (u.k*u.d₁ p)^2) ≤ u.d₀ p * w^2 := by
  have := h.ep
  have := h.kp
  have := h.Tpos
  have := u.s.B_pos 1
  have := u.s.B_pos x
  have den : 8 * (1+u.e) * u.k^2 * u.s.B 1 ≤ 1 := calc
    _ ≤ 8 * 2 * 2^2 * ((1:ℝ)/100) := by
        gcongr
        · linarith only [h.eo]
        · exact h.k.2
        · exact h.fast.trans h.eu.le
    _ ≤ 1 := by norm_num
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw 2)
    (h.d₀p _).le)
  unfold d₁ d₀
  have := u.s.B_pos (u.q p)
  field_simp
  rw [split_q x]
  calc
    _ ≤ 8*(1+u.e)*u.k^2*(u.s.B 1*u.s.B x*u.s.B x) := by gcongr
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right den (sq_nonneg (u.s.B x))]

private lemma square (j : Bool) {x : ℝ} {H L Z R : Temp}
    (hH : u.g.Valid .H j (u.q p - x) H)
    (hL : u.g.Valid .L true x L)
    (hZ : u.g.Valid .D true (x + u.q p) Z)
    (hR : u.g.Valid .X true x R) :
    ∃ s y b, SquareAt (u.mainClip p j).ask (u.d₀ p) u.surcharge (i.d p)
      (u.s.S (u.q p - x)) (u.s.S x) (u.s.S (x + u.q p)) H L Z R (u.bar .x p) s y b := by
  have := h.ep
  have := h.kp
  have τL : L.τ = 1 := plateau hL
  have τZ : Z.τ = 1+2*u.e := plateau hZ
  have τC : (u.bar .x p).τ = 1+u.e := rfl
  have hτ : H.τ ∈ Icc 0 1 := valid_τ hH
  have xl : 1 ≤ x := hL.span.1
  have xh : x ≤ 1+u.e := hL.span.2
  have qx : 4 ≤ u.q p - x := hH.span.1
  have sep : u.s.B (u.q p - x) ≤ u.s.B 1 * u.s.B x := by
    rw [← Scale.B_add]
    exact h.hs.B_anti.antitone (by linarith only [qx, xh, h.eo])
  have rise : u.s.B (u.q p - x) < u.ρ * u.s.B x :=
    sep.trans_lt (mul_lt_mul_of_pos_right h.lower (u.s.B_pos _))
  let s := H.τ + u.ρ * u.s.B x
  have start : u.s.B (u.q p - x) < s := rise.trans_le (le_add_of_nonneg_left hτ.1)
  have spos : 0 < s := (u.s.B_pos _).trans start
  have su : s ≤ 1+u.e :=
    add_le_add hτ.2 ((mul_le_mul_of_nonneg_right h.upper (u.s.B_pos _).le).trans
      (mul_le_of_le_one_right h.ep.le (h.hs.B_le_one (zero_le_one.trans xl))))
  have rise_pos := (u.s.B_pos _).trans rise
  have diff : s * L.τ - H.τ = u.ρ * u.s.B x := by rw [τL]; dsimp only [s]; ring
  let y := u.s.S x / 2
  have sy : s < y := su.trans_lt (by dsimp [y]; linarith only [h.S_big xl,h.eo])
  have yp := spos.trans sy
  have yu : y < u.s.S x := half_lt_self (u.s.S_pos _)
  let b := u.k * u.d₁ p
  have bpos := mul_pos h.kp (h.d₁p p)
  have cap : (1+u.e) * b ≤ u.m p := by
    unfold b
    rw [← mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_right (by nlinarith only [h.ep,h.eo,h.k.2])
      (h.d₁p _).le) (h.capacity' p)
  have sb := mul_le_mul_of_nonneg_right su bpos.le
  refine ⟨s, y, b, spos, sy, yu, ?_, yu.trans (h.hs.S_mono ?_), bpos,
    by rw [τL]; exact one_pos, by rw [τC]; positivity,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [one_div, ← Scale.B_eq]
  · linarith only [xl,qx]
  · rw [diff]
    refine sb.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (h.wle hH) rise_pos.le))
    unfold d₁ d₀ ρ
    rw [split_q x]
    dsimp only [target]; ring
  · have prod : b * (1 - s/y) ≤ (1+u.e)*b := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith only [h.ep, div_pos spos yp]) bpos.le
    refine (prod.trans cap).trans ?_
    rw [← one_mul (relay ..)]
    refine h.relay_safe one_pos (h.room hR 0 ?_ ?_) (h.axis_room _ _ le_rfl) ?_
    · linarith only [qx]
    · rw [Scale.S_zero]; norm_num
    · rw [τC,τL]; linarith only [h.ep]
  · refine (sb.trans cap).trans (h.safe (h.room hZ x le_rfl le_rfl) ?_)
    rw [τZ,τC]; linarith only [h.ep]
  · apply le_of_eq; dsimp only [mainClip, b, d₁]; ring
  · dsimp only [mainClip]
    split
    · rename_i hj
      subst j
      have : H.τ = 1 := plateau hH
      have one : 1 ≤ s := this ▸ le_add_of_nonneg_right rise_pos.le
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (h.d_nonneg _)
      refine le_trans (le_of_eq ?_) (le_mul_of_one_le_left bpos.le one)
      unfold b d₁; ring
    · rw [mul_zero]
      exact mul_nonneg (mul_pos spos bpos).le (h.d_nonneg _)
  · refine le_trans (le_of_eq ?_) (neg_le_neg sb)
    dsimp only [mainClip, d₁]
    ring
  · rw [diff]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h.wle hL)
      (mul_pos (h.d₀p _) h.surcharge_pos).le)
    dsimp only [b, d₁, ρ, surcharge, target]
    ring
  · dsimp only [mainClip]
    rw [add_sub_cancel_right, mul_one]
    exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right su (sq_nonneg _))
      (by norm_num)) (h.quartic x sep (h.wle hL))

lemma main_ok : u.mainRun.Good u.g 1 := by
  refine ⟨one_pos, fun p _ => h.νp p, ?_, ?_⟩
  · refine fun p hp j => ⟨u.measurable_main p j, ?_, ?_⟩
    · intro x hx
      obtain ⟨hx,hj⟩ := (u.mem_main p j x).mp hx
      obtain ⟨xl,xc,xh,xz⟩ := (u.mem_zone p x).mp hx
      have xu : x < 16 := xl.2.trans (by linarith only [h.eo])
      exact ⟨⟨xh, hj.mp⟩, ⟨xl, fun _ => xc⟩, ⟨h.debt_range (debt_zone hx), fun _ => xz⟩,
        ⟨⟨xl.1, xu⟩, fun _ => xc⟩⟩
    · intro _
      dsimp only [mainRun]
      rw [h.demand, div_one]
      exact ⟨h.hw, rfl, rfl, rfl, rfl, by decide, u.surcharge,
        fun _ _ _ _ _ hH hL hZ hR => ⟨plateau hR, h.square j hH hL hZ hR⟩⟩
  · intro p hp j x hx k y hy
    change |-x - -y| < u.q p ∧ (-x = -y → j = k)
    obtain ⟨hx,hj⟩ := (u.mem_main p j x).mp hx
    obtain ⟨hy,hk⟩ := (u.mem_main p k y).mp hy
    constructor
    · obtain ⟨xl,xh⟩ := ((u.mem_zone p x).mp hx).1
      obtain ⟨yl,yh⟩ := ((u.mem_zone p y).mp hy).1
      rw [abs_lt]
      constructor <;> linarith only [xl,xh,yl,yh,h.eo,(h.q_mem p hp).1]
    · intro e
      obtain rfl := neg_injective e
      exact Bool.eq_iff_iff.mpr (hj.trans hk.symm)

end Good

end OAI.NumberTheory.Langlands.BlochKato.Test.Cool.Kit
