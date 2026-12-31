module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Room
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Scenery.Stamp

/-!
# Exact pairing criterion for canonical stamps

The criterion is syntactic. For the horizontal slots here, the paired
itinerary with the exact reference-lag motion enables exact agreement
of the payments, not just asymptotic rate agreement. Thus override and
switching are not needed on those stamps.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications Supply PIT Emission _root_.CategoryTheory DG Filter Galley
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}

namespace Room

variable (a : Room K r)

abbrev stamp (F : Face) : Stamp a.bow.M :=
  a.raw.scenery.stamp a.recd F

/-- Requested auxiliary payment, at the tray marker. -/
abbrev post (F : Face) (i : a.I) : ℚ :=
  (a.recd.scale i).payment (a.recd.mark F i)

/-- Year spectator chosen for payment comes from a common global wire. -/
def Sources (aux : ℚ → K) : Prop :=
  ∀ i q, (a.raw i).stampAux q = (a.raw i).wires (aux q)

lemma Sources.slot {a : Room K r} {aux : ℚ → K} (h : a.Sources aux) (F : Face) (i : a.I) :
    (a.stamp F).aux i = (a.raw i).wires (aux (a.post F i)) := h _ _

end Room

namespace Link

variable {a o : Room K r} (e : Link a o)

/-- Matched **canonical** stamp packets at the record. -/
def Matches (F : Face) : Prop :=
  ∀ᶠ i in a.U.f, ∀ good, ∃ b : (e.scope.foot i good).lens.Pkt Grade,
    b.left = (a.stamp F).batch i ∧ ∀ᶠ j in (e.b.over i).f, b.right j = (o.stamp F).batch j

def Alike (F : Face) : Prop :=
  ∀ᶠ j in o.U.f, o.post F j = a.post F (e.b.base j)

lemma matches_of_alike {aux : ℚ → K} (left : a.Sources aux) (right : o.Sources aux)
    (link : e.k.Links a.recd o.recd) {F : Face} (h : e.Alike F) : e.Matches F := by
  filter_upwards [e.b.eventually_iff.mp link.tray, e.b.eventually_iff.mp h] with i u v
  intro good
  refine ⟨.single ((e.scope.foot i good).atom
    ⟨deg ((a.stamp F).mark i).word, aux (a.post F i)⟩), ?_, ?_⟩
  · exact congrArg (Pkt.atom (deg ((a.stamp F).mark i).word)) (left.slot F i).symm
  filter_upwards [u, v, e.b.back i] with j uj vj back
  subst i
  have eq : (o.stamp F).mark j = (a.stamp F).mark (e.b.base j) :=
    congrArg (fun t : Tray => t.mark F) uj
  refine Eq.symm (congrArg₂ Pkt.atom
    (congrArg (fun z : Marker => deg z.word) eq) ?_)
  have slot := right.slot F j
  rw [vj] at slot
  exact slot

end Link
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
