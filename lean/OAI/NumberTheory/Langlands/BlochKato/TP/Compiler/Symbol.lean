module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Pool
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Source
public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Reactor

/-!
# Formulas on a pool
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler
open Spec AddMonoidAlgebra

structure Site (ι R A : Type) [CommRing R] [Ring A] (N : ℕ) extends Reactor ι R N where
  showMap : R →+* AddMonoidAlgebra A (ι → ℤ)
  step (z) : showMap (move z) = .single z 1
  support (x b) : shift x b →
    ∀ z ∈ (showMap x).coeff.support, post N z ≤ b + pad (1/N)

variable {ι R A : Type} [CommRing R] [Ring A] {N : ℕ}

namespace Pool

section
variable {R : Type}

abbrev Code (p : Pool R) (ι : Type) := Laurent ι p.Atom

def zp (p : Pool R) (z : ι → ℤ) : p.Code ι := single (z,0) 1

lemma zp_zero (p : Pool R) : p.zp (ι := ι) 0 = 1 := rfl

lemma zp_add (p : Pool R) (z z' : ι → ℤ) :
    p.zp (z+z') = p.zp z * p.zp z' := by
  simp [zp, single_mul_single]

lemma zp_comm (p : Pool R) (z : ι → ℤ) (f : p.Code ι) : Commute (p.zp z) f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact Commute.zero_right _
  | add _ _ h k => exact h.add_right k
  | single y n =>
    simp [Commute,SemiconjBy,zp,single_mul_single]
    congr 1
    exact Prod.ext (add_comm ..) ((zero_add _).trans (add_zero _).symm)

end

variable (p : Pool R)

open Classical in
def symbol (x : R) : p.Code ι :=
  if h : x ∈ p.actors ∧ x ≠ 0 then
    single (0, .ofMul (FreeMonoid.of ⟨x,h.1⟩)) 1
  else 0

lemma symbol_zero : p.symbol (ι := ι) 0 = 0 := by simp [symbol]

variable (S : Site ι R A N)

def script {T : Type} (u : T → R) (F : T → p.Code ι) : Script ι T p.Atom A where
  passenger := p.passenger
  act := fun x => S.showMap x.1
  letter := S.showMap ∘ u
  formula := F

/-- Evaluation of a code on stage actors. -/
def Reads (f : p.Code ι) (x : R) : Prop :=
  ∀ ev, (p.script S (fun _ : Unit => 0) 0).IsEvaluation ev → ev f = S.showMap x

lemma reads_zero : p.Reads S 0 0 := fun _ _ => by rw [map_zero,map_zero]

lemma reads_one : p.Reads S 1 1 := fun _ _ => by rw [map_one,map_one]

lemma reads_zp (z) : p.Reads S (p.zp z) (S.move z) := by
  intro e he
  rw [zp,he,S.step]
  simp

lemma reads_symbol {x : R} (hx : x ∈ p.actors) : p.Reads S (p.symbol x) x := by
  by_cases hz : x = 0
  · rw [hz,symbol_zero]
    exact p.reads_zero S
  intro e he
  rw [symbol,dite_eq_left ⟨hx,hz⟩,he]
  simp [script]
  exact one_mul _

variable {p S} {f g : p.Code ι} {x y : R}

lemma Reads.add (hf : p.Reads S f x) (hg : p.Reads S g y) : p.Reads S (f+g) (x+y) :=
  fun _ he => by rw [map_add,map_add,hf _ he,hg _ he]

lemma Reads.mul (hf : p.Reads S f x) (hg : p.Reads S g y) : p.Reads S (f*g) (x*y) :=
  fun _ he => by rw [map_mul,map_mul,hf _ he,hg _ he]

lemma Reads.neg (hf : p.Reads S f x) : p.Reads S (-f) (-x) :=
  fun _ he => by rw [map_neg,map_neg,hf _ he]

lemma Reads.sub (hf : p.Reads S f x) (hg : p.Reads S g y) : p.Reads S (f-g) (x-y) :=
  fun _ he => by rw [map_sub,map_sub,hf _ he,hg _ he]

lemma reads_sum {J : Type*} {s : Finset J} {L : J → p.Code ι} {v : J → R}
    (h : ∀ j ∈ s, p.Reads S (L j) (v j)) :
    p.Reads S (∑ j ∈ s, L j) (∑ j ∈ s, v j) := by
  intro _ he
  rw [map_sum,map_sum]
  exact Finset.sum_congr rfl (fun j hj => h j hj _ he)

end Pool
end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler
