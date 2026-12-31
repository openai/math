module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cases

/-!
# Geometry of generic missions

An excursion specifies

* a donor,
* a turn (small turns suffice for changing from a kernel-shift to a
  Frobenius displacement),
* a pre-motion, allowed to vary along the frame.

It can be followed by specialization at any sufficiently separated
lag `k` after each year. Motion and clocks in that case:

* specialize with motion pre times F^k
  (= `curr` times F^(k-n) with n the turn),
* use k high turns. Folded clocks thus equal initial clocks
  shifted by pre (and don't depend on k!).

For arithmetic missions via kernel-offsets it matters that `curr`
(pre-motion times F^n) projects trivially on the splitter.
For motion comparison it matters that offsets differing by nonkernel
motions can be arranged. The small turn itself restores letters.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {J : Type}

variable (g K) (s : Stage g.d.N) (I : Type)

/-- Generic mission layout. -/
@[ext] structure Excursion where
  d : Donor K
  n : s.Packet → ℤ
  pre : I → s.Packet → TimeGroup K

variable {g K s I}

namespace Excursion

variable (e : Excursion g K s I)

/-- Kernel-offset for CM. -/
def curr (i : I) : s.Packet → TimeGroup K := e.pre i * e.d.frobs e.n

/-- Motion with specialization to a lag. -/
def roll (i : I) (k : s.Packet → ℤ) : s.Packet → TimeGroup K :=
  e.pre i * e.d.frobs k

/-- Folded clocks. -/
def hue (i : I) (t : g.clock.Color) : g.clock.Color :=
  g.clock.shift (g.lag s (e.pre i)) t

structure OK (S : Finset Nat.Primes) (U : UFrame I) : Prop where
  prime : e.d.p ∉ S
  stabilizes : g.Stabilizes s (e.d.frobs e.n)
  kernel : ∀ᶠ i in U.f, ∀ a, g.frob (e.curr i a) = 1
  lim : ∃ z, Tendsto e.pre U.f (𝓝 z)

def Color (U : UFrame I) (t : I → g.clock.Color) : Prop :=
  ∃ c, Tendsto (fun i => e.hue i (t i)) U.f (𝓝 c) ∧
    g.d.Range g.clock e.d.P c

/-- Excursion eligibility. -/
structure Eligible (S : Finset Nat.Primes) (U : UFrame I) (x : Ramp g.clock I) : Prop
    extends Variegated (e.Color U) x where
  ok : e.OK S U

def map (f : J → I) : Excursion g K s J :=
  ⟨e.d, e.n, e.pre ∘ f⟩

variable (g s I)

/-- No turn, identity motion. -/
def straight (d : Donor K) : Excursion g K s I :=
  ⟨d, 0, 1⟩

end Excursion
end OAI.NumberTheory.Langlands.ArithmeticShtukas
