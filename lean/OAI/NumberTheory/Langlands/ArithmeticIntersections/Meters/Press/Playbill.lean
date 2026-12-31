module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press
public import OAI.NumberTheory.Langlands.Degree.HN2
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSun
public import OAI.NumberTheory.Langlands.LMS.PullMore

/-!
# The press menu. Paths can be totalized in any way, provided they are eventually the issued grants.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {p : Nat.Primes}

open Node
variable [Full B.R] {E : Finset Nat.Primes}

namespace Press

variable (d : Press B)

variable [VerticalSystem] [HaveSun] (S : Story.Schedule)

abbrev Generic (B : Base) [Full B.R] : LMS B.R.Bs :=
  B.R.generic.pull B.R.bs.inclR

abbrev listener (i : d.c.Sky p) := (d.c.harp i).ear.listener
abbrev mark (n) (i : d.c.Sky p) := (d.w n i).mark (d.k n i)

def path (E) {s : (d.raw E).stack} (g : Grant s) : (d.raw E).Path s :=
  fun _ n i M t => d.mark n i (s n) (g n (d.listener i) M t)

def Echoes {s : (d.raw E).stack} (x : (d.raw E).Path s) (g : Grant s) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∃ m : ℝ, ∀ᶠ n in d.U.f, ∀ (p : E) (i : d.c.Sky p) M, m ≤ M →
    x p n i M t = d.path E g p n i M t

@[instance_reducible] def menu (E) : (d.raw E).Menu where
  gen := Generic B
  ray p := (B.prime p).canSun.pull B.R.bs.inclR
  hn A := A.asB.ofScore A.asB.bdl.degree.hn2
  cap s x b := ∃ g : Grant s,
    d.Echoes x g ∧ g.Paid E S d.U.f b ∧ ∃ v, g.Sailed E d.U.f v


lemma offered {s : (d.raw E).stack} (g : Grant s) {v b : ℝ}
    (hs : g.Sailed E d.U.f v) (hp : g.Paid E S d.U.f b) :
    (d.menu S E).cap s (d.path E g) b :=
  ⟨g, (fun _ _ => ⟨0, .of_forall fun _ _ _ _ _ => rfl⟩), hp, v, hs⟩

end Press
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
