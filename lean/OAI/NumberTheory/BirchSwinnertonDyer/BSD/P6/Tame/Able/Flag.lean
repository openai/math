module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able.Eye
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Capstan.Onto
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PuncturedImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LawsImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Genus

/-!
# Theta product calculus
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able

open Common CategoryTheory
open Filter hiding principal

open Sch Cartier EC.Capstan
open scoped LocalNorm

attribute [local instance] integral_curve proper_curve smooth_dim_curve

abbrev Pool (q : Nat.Primes) := AlgebraicClosure ℚ_[q]

variable (E : EC ℚ) (q : Nat.Primes)
abbrev Keel := E.toGS.bc (algebraMap ℚ (Pool q))
abbrev Deck := (Keel E q).space
abbrev Post := (Keel E q).pts (Pool q)

instance : (Deck E q).IsCurve := inferInstanceAs (E.space.bc (algebraMap ℚ (Pool q))).IsCurve

lemma genus : g (Deck E q) = 1 :=
  (LineBundle.genus_ac (X := E.space) (algebraMap ℚ (Pool q))).trans (E.genus_eq_one)

variable {E q}

/-- Any choices of lifts (no need for normalization). -/
structure Pennant (C : E.Capstan q) where
  v : Post E q → Pool q
  ne : ∀ P, v P ≠ 0
  lift : ∀ P, C.t (v P) = P

lemma pennant_exists (C : E.Capstan q) : Nonempty (Pennant C) := by
  choose v h k using C.onto
  exact ⟨⟨v,h,k⟩⟩

namespace Pennant
variable {C : E.Capstan q} (w : Pennant C)


open scoped Classical

/-- Use 1 in place of zero to work multiplicatively. -/
def thread (u : Pool q) (P : Post E q) : Pool q :=
  let a := fan C.q (u / w.v P)
  if a = 0 then 1 else a

lemma thread_ne (u : Pool q) (P : Post E q) : w.thread u P ≠ 0 := by
  unfold thread
  dsimp only
  split <;> simp_all

lemma thread_eq {u : Pool q} (hu : u ≠ 0) {P : Post E q} (hp : C.t u ≠ P) :
    w.thread u P = fan C.q (u / w.v P) := by
  apply _root_.ite_eq_right
  rw [fan_eq_zero C.small C.q_ne (div_ne_zero hu (w.ne P)),
    ← C.div_iff hu (w.ne P), w.lift]
  exact hp

def cloth (u : Pool q) (D : (Deck E q).Cartier) : Pool q :=
  (toWeil D).prod fun P n => w.thread u P ^ n

variable (u : Pool q) (D D' : (Deck E q).Cartier)

lemma cloth_ne : w.cloth u D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ =>
  zpow_ne_zero _ (w.thread_ne _ _)

@[simp] lemma cloth_zero : w.cloth u 0 = 1 := by simp [cloth]

lemma cloth_add : w.cloth u (D + D') = w.cloth u D * w.cloth u D' := by
  unfold cloth
  rw [map_add]
  exact Finsupp.prod_add_index (fun _ _ => zpow_zero _)
    (fun _ _ _ _ => zpow_add₀ (w.thread_ne _ _) _ _)

lemma cloth_sub : w.cloth u (D - D') = w.cloth u D / w.cloth u D' := by
  rw [eq_div_iff (w.cloth_ne _ _),←cloth_add,sub_add_cancel]

lemma cloth_neg : w.cloth u (-D) = (w.cloth u D)⁻¹ := by simpa using w.cloth_sub u 0 D

lemma cloth_point (P : (Deck E q).pts (Pool q)) :
    w.cloth u (point P) = w.thread u P := by
  rw [cloth,toWeil_point,Finsupp.prod_single_index (zpow_zero _),zpow_one]

lemma cloth_eq (hu : u ≠ 0) (hd : D.coeff (C.t u) = 0) :
    w.cloth u D = (toWeil D).prod (fun P n => fan C.q (u / w.v P) ^ n) := by
  refine Finset.prod_congr rfl fun P hP => ?_
  dsimp only
  rw [thread_eq _ hu]
  rintro rfl
  exact (Finsupp.mem_support_iff.mp hP) hd

end Pennant

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able
