module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Sleigh
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Mirrors
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Cruise.Berth

/-!
# The horizontal endpoint
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open _root_.CategoryTheory LatticeModifications Supply Emission Rush Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {s : Stage g.d.N} {P : Nat.Primes}
  {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}

variable {E : Costumer L} {σ : Seal.Mode}

namespace Sleigh

variable {d : Donor K} {q : Haven g E P σ} {G : Hull g E}
variable {x : Sleigh d q G s}

variable [Theme.GrowLaw] [CableKit] [BareLaw] [TicketKit]

section
variable {r : Line s U V} {c : I → Multiplier} {p : Spark g} {i : G.gov.Pad U}

lemma wageSounds (hx : x.Ready) (hr : r.Realizes c) (hp : p.Short)
    (hi : G.gov.GApt (p.ramp I) i) :
    Nonempty (Sounding q.plate (x.helix r) q.a p.face (r.T q.scope p) i (x.wage r p i)) := by
  obtain ⟨ho, e⟩ := hx.rides hr
  have h := hx.stove.receipt hr hp hi
  unfold wage Line.charge
  rw [← e] at h ⊢
  exact (x.cruise r).direct ho h

lemma tipsSound (hx : x.Ready) (ht : x.Trial) (hr : r.Realizes c) (hp : p.Short)
    (hi : G.gov.GApt (p.ramp I) i) :
    Nonempty (Sounding q.plate (x.helix r) q.a p.face (r.T q.scope p) i
      (x.tips.read c p i)) := by
  have he : x.tips.read c p i = x.wage r p i := hx.stove.agrees ht hr hp hi
  rw [he]
  exact wageSounds hx hr hp hi

variable {I' : Type} {U' : UFrame I'} {S' : Theme I'} {z : Deck E S' U'} {b : U'.Branch U}
variable [Lab.BookLaw]

lemma pullTipsSound (hx : x.Ready) (ht : x.Trial) (hr : r.Realizes c) (hp : p.Short)
    {k : Helix z b (G.deck U)}
    {j : S'.Pad U'} {m : (G.script.theme I).Records}
    {F' : ((z.reload j.data).venue σ p.face).C ⟶
      (G.gov.hub (bareDepot L σ) p.face (j.roll b m)).C}
    (hh : (k.reload j.data m).Hoist σ p.face F')
    (hi : G.gov.GApt (p.ramp I) (j.roll b m)) :
    Nonempty (Sounding q.plate (k.trans (x.helix r)) q.a p.face (r.T q.scope p) j
      (F'.pull (x.tips.read c p (j.roll b m)))) := by
  obtain ⟨ho, e⟩ := hx.rides hr
  have h := hx.stove.receipt hr hp hi
  unfold tips
  rw [hx.stove.agrees ht hr hp hi]
  unfold Line.charge
  rw [← e] at h ⊢
  exact (x.cruise r).via ho hh h

end

def Pairs (x : Sleigh d q G s) : Prop :=
  ∀ {I J : Type} {U : UFrame I} {V : UFrame J}
    (t : Twin s U V) {p : Spark g} {i : G.gov.Pad U},
    t.Good → p.Short → G.gov.GApt (p.ramp I) i →
    TwinPay q.plate (x.helix (t.line false)) (x.helix (t.line true)) q.a p.face
      ((t.line false).T q.scope p) ((t.line true).T q.scope p) i

theorem step (hx : x.Ready) (h : x.Pairs) : q.service.Step d x.h q.a :=
  Mirrors.step fun t _ _ ht hp hi => h t ht hp hi
    (wageSounds hx (ht.realizes _) hp hi)
    (wageSounds hx (ht.realizes _) hp hi)

end Sleigh
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
