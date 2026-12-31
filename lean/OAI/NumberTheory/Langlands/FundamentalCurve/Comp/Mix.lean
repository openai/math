module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Till
import OAI.Combinatorics.Langlands.GapSup
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessCompact

/-! Independent systems of arrows. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

open Combinatorics.Langlands
open ArithmeticIntersections Arith
open scoped Ac

variable {ι : Type} [Fintype ι]
section
variable {C : Ac} [Abel C] {X : ι → C} {Y : C}
variable (f : ∀ i, Mor (X i) Y)

abbrev mix (U : ∀ i, Sb (X i)) := Finset.univ.sup fun i => (f i).push (U i)

lemma mix_le {U Z} (h : ∀ i, (f i).push (U i) ≤ Z) : mix f U ≤ Z :=
  Finset.sup_le fun i _ => h i
lemma le_mix (U i) : (f i).push (U i) ≤ mix f U := Finset.le_sup (f:=fun i => (f i).push (U i)) (Finset.mem_univ i)

lemma mix_mono {U V} (h : ∀ i, U i ≤ V i) : mix f U ≤ mix f V :=
  mix_le f fun i => ((f i).push_mono (h i)).trans (le_mix ..)

lemma mix_sup (U V) : mix f (fun i => U i ⊔ V i) = mix f U ⊔ mix f V := by
  apply le_antisymm (mix_le f fun i => ?_)
    (sup_le (mix_mono f fun _ => le_sup_left) (mix_mono f fun _ => le_sup_right))
  rw [Mor.push_sup]
  exact sup_le_sup (le_mix ..) (le_mix ..)

lemma mix_bot : mix f (fun _ => ⊥) = ⊥ :=
  bot_unique (mix_le f fun _ => (Mor.push_bot _).le)


lemma mix_seq {Z : C} (g : Mor Y Z) (U) :
    mix (fun i => f i ≫ₐ g) U = g.push (mix f U) := by
  apply le_antisymm (mix_le _ fun i => by rw [Mor.seq_push]; exact g.push_mono (le_mix ..))
  rw [Mor.push_le_iff]
  exact mix_le f fun i => Mor.push_le_iff.mp (by rw [←Mor.seq_push]; exact le_mix (fun i => f i ≫ₐ g) U i)

variable [Ranked (Sb Y)] [∀ i, Ranked (Sb (X i))]

structure Plumb : Prop where
  size U : rk (mix f U) = ∑ i, rk (U i)

lemma plumb_of_full (gc : ∀ i U V, gap ((f i).push U) ((f i).push V) ≤ gap U V)
    (top : rk (mix f (fun _ => ⊤)) = ∑ i, rk (⊤ : Sb (X i)))
    (bot : rk (⊥ : Sb Y) = ∑ i, rk (⊥ : Sb (X i))) :
    Plumb f := by
  have dist U V : gap (mix f U) (mix f V) ≤ ∑ i, gap (U i) (V i) :=
    (gap_sup ..).trans (Finset.sum_le_sum fun i _ => gc i _ _)
  constructor
  intro U
  have a := dist (fun _ => ⊤) U
  have b := dist U (fun _ => ⊥)
  rw [mix_bot] at b
  rw [gap,inf_of_le_right (mix_mono f fun _ => le_top),top] at a
  simp only [gap,top_inf_eq,inf_bot_eq,Finset.sum_sub_distrib] at a b
  linarith


variable {f}

lemma Plumb.meet (h : Plumb f) (U V) :
    mix f U ⊓ mix f V = mix f (fun i => U i ⊓ V i) := by
  symm
  apply eq_of_le_of_rk_ge (le_inf (mix_mono f fun _ => inf_le_left)
    (mix_mono f fun _ => inf_le_right))
  have e := rk_sup_add_rk_inf (mix f U) (mix f V)
  have j := Finset.sum_congr (rfl : Finset.univ = _) (fun i _ => rk_sup_add_rk_inf (U i) (V i))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at j
  rw [←mix_sup,h.size,h.size,h.size] at e
  rw [h.size]
  linarith only [e,j]
end

section
variable {B : Base} [Venue B] {A : ι → B.R.Bundle} {D : B.R.Bundle}
variable (f : ∀ i, Mor (A i).obj D.obj)


lemma plumb_gmix (h : mix (fun i => (A i).map D (f i)) (fun _ => ⊤) = ⊤)
    (r : D.rank = ∑ i, (A i).rank) : Plumb (fun i => (A i).map D (f i)) :=
  plumb_of_full _ (fun _ => Mor.gap_push _)
    (by rw [h]; simp only [Sb.rk_top]; exact r) (by simp)

lemma plumb_smix (s : Span B) (h : mix (fun i => s.red.map (f i)) (fun _ => ⊤) = ⊤)
    (r : D.rank = ∑ i, (A i).rank) : Plumb (fun i => s.red.map (f i)) := by
  have top (E) : rk (⊤ : s.cuts E) = s.time * E.rank := by
    rw [←s.top E,s.size,Sb.rk_top]; rfl
  refine plumb_of_full _ (fun _ => B.R.gap_push _) ?_ (by simp)
  rw [h,top D,r,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (top (A i)).symm

lemma sp_mix (s : Span B) (g : Plumb (fun i => (A i).map D (f i)))
    (p : Plumb (fun i => s.red.map (f i))) (U) :
    s.sp D (mix (fun i => (A i).map D (f i)) U) =
      mix (fun i => s.red.map (f i)) (fun i => s.sp (A i) (U i)) := by
  symm
  refine eq_of_le_of_rk_ge (mix_le _ fun i => s.move (le_mix (fun j => (A j).map D (f j)) U i)) ?_
  rw [s.size,g.size,p.size,Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => (s.size ..).ge

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
