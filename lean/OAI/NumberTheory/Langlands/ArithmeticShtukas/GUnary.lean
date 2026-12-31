module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RayLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Unary
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Variegated.GAppoint
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.FaceValue.Terminal

/-!
# Generic unary nominality
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology Supply Emission Rush

variable {F : Type} [Field F] [NumberField F]
variable {L : Ac.{0}} [Tensor L]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {R : RGov g K L} {G : GGov g L}
variable [Theme.GrowLaw] [CableKit] [Lab.BookLaw]
variable {D : Depot L} {q : Fuel} {I : Type} {U : UFrame I}

lemma generic_unary [HasDonors g K] {S : Finset Nat.Primes} (l : D.Law)
    (days : ∀ d : Donor K, d.p ∉ S →
      ∃ (Q : Service g.setup L d.p) (h : Q.GHitch K G s),
      Q.Standing d q ∧ Q.GOvation d S h ∧ Q.FaceValue g D) :
    G.Unary D U (g.district s I) := by
  intro i x m col hx hm hp
  have hx' : g.Variegated s U x.toRamp := hx.eligible
  obtain ⟨J,V,b,e,k,_,he,rfl,M,Z,c,W,z,w,hz,h⟩ := hx'.appoint K S
  obtain ⟨Q,_,_,o,y⟩ := days _ he.eligible.ok.prime
  have f := o.finale he rfl hz w
  refine y.returns l hp hx.stars hx.slots hx'.nonempty hm f (h _).2 w.lim ?_
  have t : ∀ᶠ j in V.f, ∀ a, 0 ≤ k j a :=
    b.eventually_iff.mpr (he.escapes.mono fun _ u => u.eventually_nonneg)
  filter_upwards [c.tendsto.eventually t] with j hj
  exact ⟨_,_,(fun a => hj (s.pack a)),rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas
