module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Stipend
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Extra
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.ClaimRepeat
import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Slip.SlipRepeat

/-!
# Fresh-lag extension principle
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {L : Ac.{0}} [Tensor L]

variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {R : RGov g K L} {G : GGov g L}

variable {P : Nat.Primes} {D : Depot L}

namespace Service

variable (Q : Service g.setup L P)

open Rush.Film Lab

variable {y : ℕ → g.setup.QuakeShape}
variable {r : Q.RHitch R} {h : Q.GHitch K G s}

variable {Q} {a : Q.film.Tariff D} {A B : Face} {v : ℝ}
variable [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [BookLaw]

namespace Stipend

variable {d : Donor K} {α : h.Guide} (u : Q.Stipend d α a)
    {b : U.Branch V} {k : J → s.Packet → ℤ} {p : Spark g} {i : G.Pad U}
include u

omit [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [BookLaw] in
lemma draw (hp : p.Short) (hi : G.GApt (p.ramp I) i) (hk : Lags.Fresh b k)
    (c : J → Multiplier) :
    ∃ r, Q.GSlip α a b (fun j => d.frobs (k j)) c p.face p.face
      (fun j => g.plainLag Q.scope (k j ∘ s.pack) p.colors) i r :=
  u hp hi hk (Eventually.of_forall (Draw.tendsto V c))

variable (l : D.Law)
include l

lemma repeats (hp : p.Short) (hi : G.GApt (p.ramp I) i) (c : I → Multiplier) :
    Lags.Extra (fun {_ _} b k => Q.straight d h a c p i b k) := by
  intro J J' V V' b b' k z hk br
  let f : V'.Reindex V := ⟨z, br.tendsto tendsto_id⟩
  obtain ⟨r, t⟩ := u.draw hp hi hk (c ∘ b.base)
  obtain ⟨r', t'⟩ := u.draw hp hi (hk.bridges br) ((c ∘ b.base) ∘ z)
  simp only [straight]
  have e : c ∘ b'.base = (c ∘ b.base) ∘ z :=
    funext fun j => congrArg c (br.base j).symm
  rw [e]
  exact (t.repeat_gClaim_here l (z := f) br t').symm

lemma trial (s : Q.Step d h a) : Q.Trial d h a := by
  intro _ _ _ _ c _ _ _ _ hp hi hk
  exact (s c hp hi).fresh_eq (u.repeats l hp hi c) _ hk

lemma extra_eq {M : Type} {Y : UFrame M} (hp : p.Short) (hi : G.GApt (p.ramp I) i)
    (hk : Lags.Fresh b k) (c : I → Multiplier) (n : (Draw.frame V).Branch Y) :
    Q.extra d h a c p i b k n = Q.straight d h a c p i b k := by
  let z := Draw.after V
  have far : z.Far (Draw.width (c ∘ b.base)) := Eventually.of_forall (Draw.tendsto _ _)
  obtain ⟨r, t⟩ := u hp hi hk far
  obtain ⟨r', t'⟩ := u hp hi hk (far.post n)
  have br : z.Bridges (z.trans n) id n.base := ⟨fun _ => rfl, fun _ => n.tendsto_after _⟩
  exact t.repeat_here l (z := n.reindex) ((UFrame.Branch.Bridges.refl b).seq br) t'

end Stipend
end Service
end OAI.NumberTheory.Langlands.ArithmeticShtukas
