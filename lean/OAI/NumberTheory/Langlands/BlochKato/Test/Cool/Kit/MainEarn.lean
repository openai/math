module

public import OAI.NumberTheory.Langlands.BlochKato.Test.Cool.Kit.Main

/-!
# Main experiment earnings

Wallet at H and core L, with debt on D.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Test.Cool.Kit

open MeasureTheory Set
open scoped Classical

variable {P : Type}

section

variable {D : Finset P} {q w : P → ℝ}

lemma earn_mass (E : Set ℝ) {F : P → ℝ} (k : ℝ)
    (onE : ∀ p ∈ D, q p ∈ E → k * w p ≤ F p)
    (off : ∀ p ∈ D, q p ∉ E → 0 ≤ F p) :
    k * mass D q w E ≤ ∑ p ∈ D, F p := by
  rw [mass, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  split
  · exact onE p hp ‹_›
  · rw [mul_zero]
    exact off p hp ‹_›

lemma earn_loss {E : Set ℝ} {b : ℝ} (hb : mass D q w E ≤ b)
    (k : ℝ) (kn : 0 ≤ k) {F : P → ℝ}
    (onE : ∀ p ∈ D, -k * w p ≤ F p)
    (off : ∀ p ∈ D, q p ∉ E → 0 ≤ F p) :
    -(k * b) ≤ ∑ p ∈ D, F p :=
  calc
    _ ≤ -k * mass D q w E := by
      rw [neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left hb kn
    _ ≤ _ := earn_mass E _ (fun p hp _ => onE p hp) off

variable {s : Scale} {d ψ : ℝ}

lemma earn_lower (cl : Clean D q w s d ψ)
    (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 10)
    (f g : ℝ → ℝ) (hf : Scale.Expands f) (hg : Scale.Expands g)
    (k : ℝ) (kn : 0 ≤ k) {F : P → ℝ} (hn : ∀ p ∈ D, 0 ≤ F p)
    (onE : ∀ p ∈ D, q p ∈ Ioo a b → f (q p) ∉ s.rim → g (q p) ∉ s.rim →
      k * w p ≤ F p) :
    k * (d*(b-a) - ψ) ≤ ∑ p ∈ D, F p := by
  let E := {x | x ∈ Ioo a b ∧ f x ∉ s.rim ∧ g x ∉ s.rim}
  have m := cl.lower E a b ha hab hb f g hf hg (fun x hx hf hg => ⟨hx,hf,hg⟩)
  exact le_trans (mul_le_mul_of_nonneg_left m kn)
    (earn_mass E _ (fun p hp e => onE p hp e.1 e.2.1 e.2.2) (fun p hp _ => hn p hp))

lemma in_core {x : ℝ} (hx : x ∉ s.rim) (hr : x ∈ Icc 1 20) : x ∈ s.core :=
  by_contra fun h => hx ⟨hr, h⟩

end

variable {i : Input P} (u : Kit i)

def mainPay (r : Tag) (x : ℝ) :=
  match r with
  | .H => u.k*(1-u.e^3)
  | .L => if x ∈ u.s.core then u.k/u.e*(2-u.e^4) else 0
  | .D => if x ∈ u.owes then -((1+u.e)*u.k*(1+u.e^3)) else 0
  | _ => 0

private def mainMarginal (p : P) (r : Tag) (x : ℝ) :=
  match r with
  | .H => if u.q p - x ∈ u.zone p then u.k/u.e else 0
  | .L => if x ∈ u.zone p ∧ x ∈ u.strip p then u.k/u.e * i.d p else 0
  | .D => if x - u.q p ∈ u.zone p then -((1+u.e)*(u.k/u.e)) else 0
  | _ => 0

private lemma marginal (r : Tag) (x : ℝ) : u.mainRun.band u.g r x =
    ∑ p ∈ u.D, u.ν p * u.mainMarginal p r x := by
  refine Finset.sum_congr rfl fun p _ => congrArg (u.ν p * ·) ?_
  change ∑ j, (u.mainClip p j).band (u.q p) r x = _
  have aux (z c : ℝ) :
      (if z ∈ u.zone p ∩ u.strip p then c else 0) +
      (if z ∈ u.zone p ∩ (u.strip p)ᶜ then c else 0) =
      if z ∈ u.zone p then c else 0 := by
    by_cases h : z ∈ u.strip p <;> simp [h]
  cases r <;>
    simp [Clip.band, Clip.part, mainClip, mainMarginal, indicator, -mem_inter_iff, aux]
  simp

namespace Good

variable {u} (h : u.Good)

private lemma zone_sub (u : Kit i) (p : P) :
    u.zone p ⊆ Ico 1 (1+u.e) := fun x hx => ((u.mem_zone p x).mp hx).1

private lemma charge_p (u : Kit i) (p : P) :
    (∑ j, (u.mainClip p j).charge) =
      (1+u.surcharge*i.d p) * volume.real (u.zone p) := by
  simp [Clip.charge, Clip.length, mainClip, ← mul_add]
  left
  exact measureReal_inter_add_sdiff (u.measurable_strip p)
    (measure_ne_top_of_subset (zone_sub u p) (by simp))

include h

private lemma main_charge : u.mainRun.charge u.g ≤ Cool.cost u.k u.e := by
  let E := Icc 5 (6+u.e)
  have width : 5 ≤ 6+u.e := by linarith only [h.ep]
  trans u.e * mass u.D u.q u.ν E +
    u.e * u.surcharge * mass u.D u.q (fun p => u.ν p*i.d p) E
  · simp only [mass, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    change u.ν p * ∑ j, (u.mainClip p j).charge ≤ _
    rw [charge_p]
    split
    · have ch := add_nonneg zero_le_one (mul_nonneg h.surcharge_pos.le (h.d_nonneg p))
      have len : volume.real (u.zone p) ≤ u.e := by
        simpa [Real.volume_real_Ico, h.ep.le] using
          measureReal_mono (μ:=volume) (zone_sub u p) (by simp)
      refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left len ch) (h.νp _).le) ?_
      exact le_of_eq (by ring)
    · rename_i hq
      have : u.zone p = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun x hx => hq ?_
        obtain ⟨⟨a,b⟩,-,⟨c,d⟩,-⟩ := (u.mem_zone p x).mp hx
        constructor <;> linarith only [a,b,c,d]
      simp [this]
  · have a := h.one.upper E _ _ width Subset.rfl
    have b := h.two.upper E _ _ width Subset.rfl
    refine (add_le_add (mul_le_mul_of_nonneg_left a h.ep.le)
      (mul_le_mul_of_nonneg_left b (mul_pos h.ep h.surcharge_pos).le)).trans (le_of_eq ?_)
    rw [surcharge, Cool.cost, mul_div_cancel₀ _ h.ep.ne']
    ring

private lemma high {x} (hx : x ∈ u.span .H) :
    u.mainPay .H x ≤ u.mainRun.band u.g .H x := by
  change x ∈ Ico 4 5 at hx
  obtain ⟨xl,xu⟩ := hx
  rw [marginal]
  dsimp only [mainPay, mainMarginal]
  have kpos := div_pos h.kp h.ep
  trans u.k/u.e * (1 * (x+1+u.e - (x+1)) - u.e^4)
  · apply le_of_eq
    have := h.ep
    field_simp
    ring
  refine earn_lower h.one _ _ (by linarith) (by linarith only [h.ep]) (by linarith [h.eo])
    (fun q => q-x) (fun q => q-x+q) ?_ ?_ _ kpos.le ?_ ?_
  · intro a b
    rw [show a-x-(b-x) = a-b by ring]
  · intro a b
    rw [show (a-x+a)-(b-x+b) = 2*(a-b) by ring, abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (by norm_num)
  · exact fun p _ => mul_nonneg (h.νp _).le (by split <;> [exact kpos.le; exact le_rfl])
  · rintro p hp ⟨a,b⟩ f g
    rw [ite_eq_left, mul_comm]
    refine (u.mem_zone p _).mpr ⟨?_, in_core f ?_, ?_, in_core g ?_⟩
    all_goals constructor <;> linarith only [a,b,xl,xu,h.eo]

private lemma low {x} (hx : x ∈ u.span .L) :
    u.mainPay .L x ≤ u.mainRun.band u.g .L x := by
  rw [marginal]
  dsimp only [mainPay, mainMarginal]
  let F (p : P) := u.ν p *
    (if x ∈ u.zone p ∧ x ∈ u.strip p then u.k/u.e * i.d p else 0)
  have kpos := div_pos h.kp h.ep
  have hn : ∀ p ∈ u.D, 0 ≤ F p := by
    refine fun p _ => mul_nonneg (h.νp _).le ?_
    split
    · exact mul_nonneg kpos.le (h.d_nonneg _)
    · exact le_rfl
  split
  swap; exact Finset.sum_nonneg hn
  rename_i core
  change x ∈ Ico 1 (1+u.e) at hx
  have xl := hx.1
  have xu := hx.2
  rw [show (2:ℝ) = 2 * (x+5 - (x+4)) by ring]
  refine earn_lower h.two _ _ (by linarith) (by linarith) (by linarith [h.eo])
    (fun q => q-x) (fun q => x+q) ?_ ?_ _ kpos.le hn ?_
  · intro a b; rw [show a-x-(b-x) = a-b by ring]
  · intro a b; rw [show x+a-(x+b) = a-b by ring]
  · rintro p hp ⟨a,b⟩ f g
    rw [ite_eq_left]
    · exact le_of_eq (by ring)
    · refine ⟨(u.mem_zone p _).mpr ⟨hx,core,?_,in_core g ?_⟩, in_core f ?_⟩
      all_goals constructor <;> linarith only [a,b,xl,xu,h.eo]

private lemma debt (x) : u.mainPay .D x ≤ u.mainRun.band u.g .D x := by
  rw [marginal]
  dsimp only [mainPay, mainMarginal]
  split
  · let E := Icc (x-1-u.e) (x-1)
    have hb := h.one.upper E (x-1-u.e) (x-1) (by linarith only [h.ep]) Subset.rfl
    have hk : 0 ≤ (1+u.e)*(u.k/u.e) :=
      mul_nonneg (by linarith only [h.ep]) (div_pos h.kp h.ep).le
    refine le_trans (le_of_eq ?_) (earn_loss hb _ hk ?_ ?_)
    · have := h.ep
      field_simp
      ring
    · intro p hp
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (h.νp p).le
      split
      · exact le_rfl
      · exact neg_nonpos_of_nonneg hk
    · intro p hp hE
      rw [ite_eq_right, mul_zero]
      intro hx
      obtain ⟨a,b⟩ := ((u.mem_zone p _).mp hx).1
      exact hE ⟨by linarith only [a,b], by linarith only [a,b]⟩
  · rename_i hx
    refine Finset.sum_nonneg fun p _ => ?_
    rw [ite_eq_right, mul_zero]
    exact fun hy => hx (by simpa using debt_zone hy)

lemma main_earn : Earn u.g 1 (Cool.cost u.k u.e) u.mainPay 0 := by
  refine (Earn.run h.main_ok).relax h.main_charge ?_ ?_
  · intro r x hx
    cases r
    · exact h.high hx
    · exact h.low hx
    · exact h.debt x
    all_goals simp [marginal, mainPay, mainMarginal]
  · intro b p _
    simp [Run.axis, mainRun, mainClip, Clip.axis]

end Good

end OAI.NumberTheory.Langlands.BlochKato.Test.Cool.Kit
