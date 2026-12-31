module

public import OAI.NumberTheory.Langlands.ED.Code.Payment
public import OAI.NumberTheory.Langlands.ED.Torsion.TorsionBasic

/-!
# Matrices of sections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

open scoped Ac

namespace StarProof

variable {n I J K : Type} [Fintype n]

/-- Table of sections (indices output then input). -/
abbrev Grid (n J I : Type) := (n → P) → Matrix J I K0

abbrev Word (n : Type) := (n → P) → K0

open scoped Classical in
def cash (I : Type) (s : Word n) : Grid n I I :=
  fun x => s x • (1 : Matrix I I K0)

omit [Fintype n] in
lemma cash_apply [DecidableEq I] (s : Word n) (x) :
    cash I s x = s x • (1 : Matrix I I K0) := by
  ext i j
  by_cases h : i = j <;> simp [cash, one_apply, h]

variable [Division] [TorsionData]

def Reg (W : Width n) (f : Grid n J I) : Prop :=
  ∀ j i, (fun x => f x j i) ∈ gamma W

variable {f : Grid n J I} {g : Grid n K J} {U W V : Width n}

lemma Reg.to (hf : Reg W f) (e : V = W) : Reg V f := e.symm ▸ hf

lemma Reg.sub (hf : Reg W f) {g} (hg : Reg W g) : Reg W (f-g) :=
  fun j i => (gamma W).sub_mem (hf j i) (hg j i)

lemma cashReg (I : Type) {s} (hs : s ∈ gamma W) : Reg W (cash I s) := by
  intro j i
  by_cases h : j = i
  · simp [cash,h,hs]
  · simp only [cash, Matrix.smul_apply, one_apply, h, ite_false, smul_zero]
    exact (gamma W).zero_mem

lemma Reg.seq [Fintype J] [TorsionLaws] (hf : Reg (V-W) f) (hg : Reg (U-V) g) :
    Reg (U-W) (fun x => g x * f x) := by
  intro k i
  have h (j) := gamma_mul (hg k j) (hf j i)
  rw [sub_add_sub_cancel] at h
  have h' := (gamma _).sum_mem (t := Finset.univ) (fun j _ => h j)
  convert h' using 1
  funext x; simp [mul_apply]

/-- A left splitting upon paying a section of a fixed width. -/
structure LM (W D : Width n) [Fintype J] (f : Grid n J I) : Prop where
  reg : Reg W f
  pay {s} (hs : s ∈ gamma D) :
    ∃ a : Grid n I J, Reg (D-W) a ∧ ∀ x, a x * f x = cash I s x

structure RE (W D : Width n) [Fintype J] (g : Grid n K J) : Prop where
  reg : Reg W g
  pay {s} (hs : s ∈ gamma D) :
    ∃ b : Grid n J K, Reg (D-W) b ∧ ∀ x, g x * b x = cash K s x

lemma LM.transpose [Fintype J] (hf : LM W V f) : RE W V (fun x => (f x)ᵀ) := by
  refine ⟨fun i j => hf.reg j i, ?_⟩
  intro s hs
  obtain ⟨a,h,e⟩ := hf.pay hs
  exact ⟨fun x => (a x)ᵀ, fun j i => h i j, fun x => by
    rw [← transpose_mul, e]
    simp [cash]⟩

variable [Fintype I] [Fintype J] [Fintype K] {C : Ac.{0}}

/-- Action of a table. -/
def run (A : Diagram n C) (W V : Width n) (f : Grid n J I) :
    Mor (copies I (A W)) (copies J (A V)) :=
  bipro.matrix (fun j i => A.act W V (fun x => f x j i))

lemma runs {A : Diagram n C} : BySections A (run A W V f) := by
  intro j i
  rw [run, bipro.entry_matrix]
  exact ⟨_,rfl⟩

variable {T : Target C} {A : Diagram n C} (h : IsPencil T Set.univ A)
include h

lemma run_sub (W V) (f g : Grid n J I) :
    run A W V (f-g) = run A W V f - run A W V g := by
  apply bipro.ext
  intro j i
  simp only [bipro.entry_sub, run, bipro.entry_matrix]
  exact h.act_sub ..

lemma run_zero (W V) :
    run A W V (0 : Grid n J I) = 0 := by
  simpa using run_sub h W V (0 : Grid n J I) 0

lemma run_cash (I : Type) [Fintype I] (W V) (s) :
    run A W V (cash I s) = repMap I (A.act W V s) := by
  apply bipro.ext
  intro j i
  rw [run, bipro.entry_matrix, repMap]
  by_cases e : j = i
  · simp [e,cash]
  · rw [bipro.entry_map_ne _ e]
    simp only [cash, Matrix.smul_apply, one_apply, e, ite_false, smul_zero]
    exact h.act_zero ..

variable [TorsionLaws]

lemma run_seq (hf : Reg (V-W) f) (hg : Reg (U-V) g) :
    run A W V f ≫ₐ run A V U g = run A W U (fun x => g x * f x) := by
  apply bipro.ext
  intro k i
  simp only [bipro.entry_seq, run, bipro.entry_matrix]
  rw [Finset.sum_congr rfl (fun j _ => (h.act_mul (hf j i) (hg k j)).symm), ← h.act_sum]
  congr 1
  funext x
  simp [mul_apply, mul_comm]

lemma LM.paid {p} (hf : LM (V-W) (twice p) f) : PaidMono A (run A W V f) := by
  refine ⟨runs,p,?_⟩
  intro U hu r
  have hr := arEval_mem r
  rw [hu] at hr
  obtain ⟨a,ha,e⟩ := hf.pay hr
  rw [← hu, sub_sub_sub_cancel_right] at ha
  refine ⟨run A V U a,runs,?_⟩
  rw [run_seq h hf.reg ha, funext e, run_cash h, A.act_arEval]

lemma RE.paid {p} (hg : RE (V-W) (twice p) g) : PaidEpi A (run A W V g) := by
  refine ⟨runs,p,?_⟩
  intro U hu r
  have hr := arEval_mem r
  rw [hu] at hr
  obtain ⟨b,hb,e⟩ := hg.pay hr
  rw [← hu, sub_sub_sub_cancel_left] at hb
  refine ⟨run A U W b,runs,?_⟩
  rw [run_seq h hb hg.reg, funext e, run_cash h, A.act_arEval]

end StarProof

end OAI.NumberTheory.Langlands.ED.Code
