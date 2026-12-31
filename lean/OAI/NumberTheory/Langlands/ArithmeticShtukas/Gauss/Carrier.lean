module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Ignition
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Studio

/-!
# A receiver that catches short dynamic lines
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
open EN Digit ArithmeticIntersections.Meters

namespace Cable

variable [ShellAPI] {p : ℕ} [Fact p.Prime] {Z : Type} {T : ℝ}

lemma band_valid (C : Cable p Z T) (D : Type) [AddCommGroup D] [Finite D] [PPower p D]
    (r : Z → AinfC p) (z : Z) {a b : ℝ} (ha : -logP p ≤ a) (hb : b ≤ 0) :
    IsShell (band T (fun z _ => scale p D (r z)) a b z) ∧
      Box T (band T (fun z _ => scale p D (r z)) a b z) := by
  have L := C.const (f:=scale p D (r z)) (fun x hx => (base p D).smul_mem _ hx)
  constructor
  · refine ShellFacts.concat (c:=a) ?_ (ShellFacts.concat (c:=b) ?_ ?_)
    · exact isShellOn_std.congr (fun _ h => (ite_eq_right (fun hh => not_lt_of_ge h.2 hh.1)).symm)
    · exact ((C.valid L z).subset (Set.Ioc_subset_Ioc ha hb)).congr
        (fun _ h => (ite_eq_left h).symm)
    · exact isShellOn_std.congr (fun _ h => (ite_eq_right (fun hh => not_lt_of_ge hh.2 h.1)).symm)
  · intro u hu
    unfold band
    split
    · exact C.box L z hu
    · exact betweenOn_std le_rfl C.time hu

end Cable

namespace Receiver

open LatticeModifications

variable {I J Z : Type} {U : Ultrafilter I} {V : Ultrafilter J}
variable {G : Geo finiteKit} {P : Pool G U} {p : Nat.Primes}
variable {S : Receiver.{0} P V Z} {M : PhysicalModel p G}
variable {r : ℕ → Z → AinfC p}

def Loud (S : Receiver.{0} P V Z) (M : PhysicalModel p G)
    (r : ℕ → Z → AinfC p) : Prop :=
  ∀ n, ∀ {m : ℕ}, 0 < m → ∀ {T a b : ℝ}, 0 < T → -logP p ≤ a → a < b → b ≤ 0 →
    b-a ≤ Real.log 2 →
    S.Pass (fun z => read M (Cable.band T (fun x _ => Cable.scale p
      (Cable.Cell p m) (r n x)) a b z))

open Matrix Fr Period

variable [ShellAPI] [Fr.API p] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {g b : GL ι ℚ_[p]} {x : Z → ℝ → Fr p ι} {w T : ℝ}

lemma Loud.panel [PPower p (Period.Rel g b)] (h : S.Loud M r)
    (v : M.Valid w) (pack : Panel r g b x T) {t : ℝ} (ht : 0 < t) (ht' : t ≤ T) :
    S.Pass (fun z => read M (path g b (x z) t)) := by
  let c := S.cable v (fires v) ht.le
  have sent : c.Good (fun z => path g b (x z) t) := by
    refine pack.send ht' fun n m pos => Cable.of_short
      (Real.log_pos (by norm_num : (1:ℝ) < 2)) ?_
    intro a b ha lt hb len
    exact ⟨fun z => (c.band_valid _ (r n) z ha hb).1,
      fun z => (c.band_valid _ (r n) z ha hb).2, h n pos ht ha lt hb len⟩
  exact sent.pass

end Receiver
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
