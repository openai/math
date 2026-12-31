module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.Dock
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Desk

/-!
# Literal page transaction with no duplications

In dock criteria we can choose to append just the new records/demands
of Q in addition to new oscillators (prefix page P is already installed
and need not be duplicated).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
open Catalogue Oscillator Literal OC

namespace Ferry

variable {o : Bool} {s : Scale} {p : ℕ} [Fact p.Prime] {N L M : Type}

def tail (P Q : Page s p N L) : Page s p N L :=
  { Q with recs := Q.recs.drop P.recs.length, wants := Q.wants.drop P.wants.length }

lemma append_tail {P Q : Page s p N L} (hs : P.Sub Q) : P.append (tail P Q) = Q := by
  obtain ⟨a,ha⟩ := hs.recs
  obtain ⟨b,hb⟩ := hs.wants
  simp only [Page.append, tail, hs.osc.union_left, ← ha, ← hb, List.drop_left]
  rw [ha,hb]

namespace Dock

open Narrow

variable {c : LocalScene p N} {P : Page c.s p N L} (u : Dock c o P) (S : Sale o c.s p N L)
variable {Q : Page c.s p N L} {e : Equiv.Perm Var}

lemma tail_price (hp : P.Good) (hroot : S.page.Sub P) (hs : P.Sub Q) (hf : u.Fresh Q e) :
    u.price S (u.add (tail P Q) e) = u.price S (u.add Q e) := by
  have eQ : (P.kit c.frame).union ((tail P Q).kit c.frame) = Q.kit c.frame := by
    rw [← Page.kit_append, append_tail hs]
  rw [price_add, price_add, ← eQ, (u.tests hp hroot hf.1).after_union]

lemma tail_good (hp : P.Good) (hq : Q.Good) (hs : P.Sub Q) (hf : u.Fresh Q e) :
    (u.add (tail P Q) e).Good := by
  have g := u.add_good hp hq hs hf
  refine ⟨g.valid.mono ?_, fun d hd => g.legit d ?_⟩
  · intro _ _ _ h r hr
    have he : Q.recs = P.recs ++ (tail P Q).recs :=
      congrArg Page.recs (append_tail hs).symm
    simp only [add, Page.append, Page.pull, Page.rename] at hr
    rw [he,List.map_append, ← List.append_assoc] at hr
    apply h r
    rcases List.mem_append.mp hr with h1 | h1
    · refine List.mem_append_left _ ?_
      exact (List.mem_append.mp h1).elim id fun hr => u.sub.recs.subset hr
    · exact List.mem_append_right _ h1
  · have he : Q.wants = P.wants ++ (tail P Q).wants :=
      congrArg Page.wants (append_tail hs).symm
    simp only [add, Page.append, Page.pull, Page.rename] at hd ⊢
    rw [he,List.map_append,List.map_append]
    exact (List.mem_append.mp hd).elim (List.mem_append_left _) fun h =>
      List.mem_append_right _ (List.mem_append_right _ h)

end Dock

end Ferry
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
