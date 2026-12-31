module

public import OAI.CategoryTheory.Langlands.ReductionTail
import OAI.CategoryTheory.Langlands.GenRedGap

/-!
# Through cuts versus windows

For one PP-pair, the relative errors coincide and decrease to zero.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open scoped Ac
open Filter Topology

universe u
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]
    [LengthComplete C] [GenericSeed.{u}] {A B : FB C}

structure Junction (A B : FB C) where
  f : Mor A B
  x : Sb (gen C A)
  y : Sb (gen C B)

namespace Junction

open CategoryTheory.Langlands

variable (J : Junction A B)

def plus := ((gen C).map J.f).push J.x ⊔ J.y
def minus := J.x ⊓ ((gen C).map J.f).pull J.y
def join (d : ℝ) := ((win d).map J.f).push (genRed d J.x) ⊔ genRed d J.y
def meet (d : ℝ) := genRed d J.x ⊓ ((win d).map J.f).pull (genRed d J.y)

def cost := gap (((gen C).map J.f).push J.x) J.y
def rate (d : ℝ) := gap (((win d).map J.f).push (genRed d J.x)) (genRed d J.y) / d
def loss (d : ℝ) := J.cost - J.rate d

lemma mono : Monotone J.rate := mono_gap_push_genRed ..
lemma lim : Tendsto J.rate atTop (𝓝 J.cost) := tendsto_gap_push_genRed ..
lemma loss_anti : Antitone J.loss := fun _ _ h => sub_le_sub_left (J.mono h) _
lemma loss_zero : Tendsto J.loss atTop (𝓝 0) := sub_self J.cost ▸ tendsto_const_nhds.sub J.lim

lemma join_le (d : ℝ) : J.join d ≤ genRed d J.plus :=
  sup_le ((push_genRed_le ..).trans (genRed_mono _ le_sup_left)) (genRed_mono _ le_sup_right)

lemma le_meet (d : ℝ) : genRed d J.minus ≤ J.meet d :=
  le_inf (genRed_mono _ inf_le_left) ((genRed_mono _ inf_le_right).trans (genRed_le_pull ..))

variable {d e : ℝ}

lemma join_down (h : d ≤ e) : (down _ h).push (J.join e) = J.join d := by
  rw [join,Mor.push_sup, ← Mor.seq_push, ← down_nat, Mor.seq_push,genRed_down,genRed_down, join]

lemma meet_up (h : d ≤ e) : (up _ h).pull (J.meet e) = J.meet d := by
  rw [meet,Mor.pull_inf, ← Mor.seq_pull, up_nat, Mor.seq_pull,genRed_up,genRed_up,meet]

lemma error_plus (hd : 0 < d) : rdist (genRed d J.plus) (J.join d) = J.loss d * d := by
  rw [rdist_comm,rdist_of_le (J.join_le d),loss,cost,rate,gap_eq,gap_eq,
    sub_mul, div_mul_cancel₀ _ hd.ne', rk_genRed,rk_genRed,max_eq_left hd.le,plus,join]
  ring

lemma error_minus (hd : 0 < d) : rdist (genRed d J.minus) (J.meet d) = J.loss d * d := by
  rw [rdist_of_le (J.le_meet d),loss,cost,rate,Mor.gap_gc,Mor.gap_gc,gap,gap,
    sub_mul, div_mul_cancel₀ _ hd.ne', rk_genRed,rk_genRed,max_eq_left hd.le,minus,meet]
  ring

end Junction
end OAI.NumberTheory.Langlands.ArithmeticShtukas
