module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bill
import OAI.NumberTheory.Langlands.Finset.Direct

/-!
# Graph billing
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections
open Arith (Coherent)
open Audit
open scoped Ac
variable {R : Arith} {A B : R.Bundle}

structure Shuttle (A B : R.Bundle) where
  graph : (A.bip B).Cut
  rational : (A.bip B).Rational graph
  fst : bip.fst.push graph = ⊤
  ker : graph ⊓ bip.fst.ker = ⊥

namespace Shuttle

open Langlands

variable (s : Shuttle A B)

def row (x : A.Cut) := s.graph ⊓ bip.fst.pull x

def run (x : A.Cut) : B.Cut := bip.snd.push (s.row x)

def pole (x : A.Cut) := charge (A.bip B) (s.row x) - charge A x


variable {x y : A.Cut} {u : B.Cut}

lemma fst_row (x) : bip.fst.push (s.row x) = x := by
  rw [row,Mor.push_inf_pull,s.fst,top_inf_eq]

lemma row_fst {z} (h : z ≤ s.graph) : s.row (bip.fst.push z) = z := by
  rw [row,Mor.pull_push,sup_comm,← inf_sup_assoc_of_le _ h,s.ker,bot_sup_eq]

lemma row_mono : Monotone s.row :=
  fun _ _ h => inf_le_inf le_rfl (bip.fst.pull_mono h)

lemma gc : GaloisConnection s.run (fun u => bip.fst.push (s.graph ⊓ bip.snd.pull u)) := by
  intro x u
  rw [run,Mor.push_le_iff]
  constructor
  · intro h
    exact (s.fst_row x).ge.trans (bip.fst.push_mono (le_inf inf_le_left h))
  · intro h
    have p := s.row_mono h
    rw [s.row_fst inf_le_left] at p
    exact p.trans inf_le_right

lemma row_rat (h : A.Rational x) : (A.bip B).Rational (s.row x) :=
  s.rational.inf (int_pull (fst_int A B) h)

lemma pole_mono (h : A.Rational x) (k : A.Rational y) (l : x ≤ y) :
    s.pole x ≤ s.pole y := by
  have e := exchange (fst_int A B) (s.row_rat k) h
  have r : s.row y ⊓ bip.fst.pull x = s.row x := by
    rw [row, row,inf_assoc,inf_eq_right.mpr (bip.fst.pull_mono l)]
  rw [s.fst_row,sup_eq_left.mpr l,r] at e
  unfold pole
  linarith only [e]

lemma pole_nn (h : A.Rational x) : 0 ≤ s.pole x := by
  apply le_trans _ (s.pole_mono A.rational_bot h bot_le)
  rw [pole,row,Mor.pull_bot,s.ker,charge_bot,charge_bot,sub_zero]

lemma upper (d : Debit A) (h : A.Rational x) :
    s.pole x ≤ charge (A.bip B) s.graph := by
  apply (s.pole_mono h A.rational_top le_top).trans
  rw [pole,row,Mor.pull_top,inf_top_eq]
  exact sub_le_self _ (d.nn _)

lemma price (d : Debit A) (e : Debit B) (h : A.Rational x) :
    Bill B (s.run x) (charge A x + s.pole x) :=
  (bill_push (snd_int A B) (d.bip e) (bill (s.row_rat h))).weaken (by
    rw [pole,add_sub_cancel])

lemma leak (h : A.Rational x) (k : B.Rational u) (l : y ≤ x) (m : s.run y ≤ u) :
    ∃ z, A.Rational z ∧ y ≤ z ∧ z ≤ x ∧ charge B (u ⊔ s.run x) ≤
      charge B u + charge A x - charge A z + (s.pole x - s.pole z) := by
  let w := s.row x ⊓ bip.snd.pull u
  refine ⟨bip.fst.push w, int_push (fst_int A B)
    ((s.row_rat h).inf (int_pull (snd_int A B) k)), ?_, ?_, ?_⟩
  · exact (s.fst_row y).ge.trans (bip.fst.push_mono (le_inf (s.row_mono l) (Mor.push_le_iff.mp m)))
  · exact (bip.fst.push_mono inf_le_left).trans (s.fst_row x).le
  rw [pole,pole,s.row_fst (z:=w) (inf_le_left.trans inf_le_left),run,sup_comm]
  linarith only [exchange (snd_int A B) (s.row_rat h) k]

variable [Coherent R] {ι : Type*} [Fintype ι]

lemma assemble {a : ι → A.Cut} {p : ι → ℝ} {f : ι → Mor A.gen B.gen}
    (d : Debit A) (e : Debit B) (full : ⨆ i, a i = ⊤)
    (mass : ∑ i, rk (a i) ≤ rk (⊤ : A.Cut)) (hf : ∀ i, A.Integral B (f i))
    (cost : ∀ i, Bill A (a i) (p i)) :
    ∃ s : Shuttle A B, charge (A.bip B) s.graph ≤ ∑ i, p i ∧
      ∀ i x, x ≤ a i → s.run x = (f i).push x := by
  let g i := bip.lift (aid A.gen) (f i)
  let part i := (g i).push (a i)
  let G := ⨆ i, part i
  have fst i x : bip.fst.push ((g i).push x) = x := by
    unfold g
    rw [← Mor.seq_push,bip.lift_fst,Mor.aid_push]
  have int i : A.Integral (A.bip B) (g i) := by
    obtain ⟨h,w⟩ := hf i
    exact ⟨bip.lift (aid _) h, by rw [A.map_lift,w,A.map_aid]⟩
  have c := bill_iSup (d.bip e) fun i => bill_push (int i) d (cost i)
  have full' : bip.fst.push G = ⊤ := by
    refine top_unique (full.ge.trans (iSup_le fun i => ?_))
    exact (fst i _).ge.trans (bip.fst.push_mono (le_iSup part i))
  have size : rk G ≤ rk (⊤ : A.Cut) := by
    have h := Finset.univ.rk_sup_sub_le part
    simp only [Finset.sup_univ_eq_iSup,Sb.rk_bot,sub_zero] at h
    exact h.trans ((Finset.sum_le_sum fun i _ => (len _).sb_push_le (g i) (a i)).trans mass)
  have ker : G ⊓ bip.fst.ker = ⊥ := by
    have k : rk (bip.fst.push G) + rk (G ⊓ bip.fst.ker) = rk G :=
      (len _).sb_push_add _ _
    rw [full'] at k
    exact (eq_of_le_of_rk_ge bot_le (by rw [Sb.rk_bot]; linarith only [k,size])).symm
  let s : Shuttle A B := ⟨G,c.rat,full',ker⟩
  refine ⟨s,c.bound,fun i x hx => ?_⟩
  have k := s.row_fst (((g i).push_mono hx).trans (le_iSup part i))
  rw [fst] at k
  rw [run,k,← Mor.seq_push,bip.lift_snd]

end Shuttle
end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
