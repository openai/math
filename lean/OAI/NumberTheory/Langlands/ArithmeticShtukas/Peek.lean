module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Day
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Punctual

/-!
# Compatible credential readings at a subindex
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {W : Type} {L : Ac.{0}} [Tensor L]

namespace District

def row (d : District g W I) (f : J → I) : District g W J where
  page := d.page ∘ f
  r := d.r ∘ f
  color _ _ := True

end District

lemma Bureau.pull_patch {P : Script} (B : Bureau g W P)
    (d : District g W I) (x) (f : J → I) :
    (B.patch d x).pull f = B.patch (d.row f) (x.reindex f) :=
  rfl

def readback (f : J → I) (x : Ramp g.clock I) (y : Ramp g.clock J) : Prop :=
  ∀ a ∈ x.shape, x.col a ∘ f = y.col a

namespace Gov

/-- A slice at any map of year sets which remembers requested commitments,
possibly making new ones. Palettes aligned literally through the slice. -/
structure Peek (H : Gov g W L) (d : District g W I) (e : District g W J)
    (V : UFrame J) (f : J → I) : Prop where
  lets (x) : H.bureau.Lets V e (d.row f) x
  agrees : e.r =ᶠ[V.f] d.r ∘ f

lemma Peek.ok {q : Fuel} {H : Gov g W L} {d : District g W I} {e : District g W J}
    {f : J → I} {x : Ramp g.clock I} {y}
    (p : H.Peek d e V f) (n : H.Noon V q e)
    (hx : readback f x y) (hy : e.Eligible V y) (eq : x.shape = y.shape) :
    (H.bureau.patch e y).Up ((H.bureau.patch d x).pull f) V y.shape := by
  have h : e.Eligible V (x.reindex f) :=
    { nonempty := eq.symm ▸ hy.nonempty
      all := fun a ha => by
        change e.color V (x.col a ∘ f)
        rw [hx a ha]
        exact hy.all a (eq ▸ ha) }

  have le : Ramp.LE V.f y (x.reindex f) :=
    ⟨eq.symm.subset, Eventually.of_forall fun _ a ha =>
      (congrFun (hx a (eq.symm ▸ ha)) _).symm⟩
  rw [Bureau.pull_patch]
  exact fun {_} u {_} o => p.lets _ (u.mono le.sub) ((n.settled.ext hy h le u).mp o)

lemma Peek.generic {G : GGov g L} {s t} {f : J → I} :
    G.Peek (g.district s I) (g.district t J) V f where
  lets _ _ _ _ o := o
  agrees := EventuallyEq.rfl

lemma Peek.regular {R : RGov g K L} {c : County g K I} {e : County g K J} {f : J → I}
    (r : R.bureau.RCharter) (h : ∀ᶠ j in V.f, (e.acre j).DropsTo (c.acre (f j))) :
    R.Peek c.district e.district V f where
  lets := r.drop h
  agrees := h.mono fun _ a => a.ref

end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas
