module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Graph

/-!
# Restrict the amplified original-console desks to constant centers
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump

open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open SharedCat FM Marker Common.Hodge
attribute [-simp] End.one_def End.mul_def

section
variable {K R : Type*} [Zero K] [One K] [Inv K] [Ring R]
  {u : Pitch} (k : Console (ℕ → K) R u)

def Console.constant : Console K R u where
  stereo := ⟨k.stereo.proj, fun b c => k.stereo.repl b (fun _ => c)⟩
  good c := k.good (fun _ => c)
  one := k.one
  rev := k.rev
  laws := {
    proj_eq := k.laws.proj_eq
    proj_span := k.laws.proj_span
    proj_flip := k.laws.proj_flip
    tay_zero := k.laws.tay_zero
    tay_absorb b c := k.laws.tay_absorb b (fun _ => c)
    proj_repl {b c} := k.laws.proj_repl (b := b) (c := fun _ => c)
    repl_proj {b c} := k.laws.repl_proj (b := b) (c := fun _ => c)
    repl_tay {b c} := k.laws.repl_tay (b := b) (c := fun _ => c)
    tay_repl {b c} := k.laws.tay_repl (b := b) (c := fun _ => c)
    repl_flip {b c} := k.laws.repl_flip (b := b) (c := fun _ => c)
    tay_absorb' b c := k.laws.tay_absorb' b (fun _ => c)
  }

lemma Console.constant_ring : k.constant.ring ≤ k.ring :=
  (k.constant.ring_le _).mpr fun c => k.rewrite_mem (fun _ => c)

lemma Console.Central.constant {k : Console (ℕ → K) R u} {a} (h : k.Central a) :
    k.constant.Central a :=
  fun b hb => h b (k.constant_ring hb)

end

namespace Window
variable {p : Nat.Primes} {C : Type*} [Category* C] [Abelian C] [Length C]
  [Length.Complete C] (W : Window p C)

/-- With constant centers; this desk only has operations amplified
from the primary window. -/
def fixed (u : Ori) : Console (Cp p) (End W.room) u := (W.desk u).constant

lemma fixed_sized (u) : (W.fixed u).Sized := W.pad_sized (orig u)

end Window
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump
