module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Charter
public import OAI.NumberTheory.Langlands.LatticeModifications.PrismPalette

/-!
# Component-to-assembly transfer

In a sample, component campaigns may be stronger than the
assembled one. For regular samples it suffices for visit lists
to drop commitments (at the same reference), almost everywhere.
Column-by-column matching ignores colors outside the shape, and
gives connectedness in the unary prism.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
open Supply

variable {W : Type} {s : Script}

namespace Bureau

/-- Flat palette and row palette have literally the same
color sequence at each name. (Shape coincidence is separate.) -/
abbrev Tied (f : J → I) (x : Ramp g.clock I) (y : Ramp g.clock J) : Prop :=
  Ramp.Weld (fun a b => a ∘ f = b) x y

lemma Tied.reindex (f : J → I) (x : Ramp g.clock I) :
    Tied f x (x.reindex f) := fun _ _ => rfl

/-- A row campaign can feed an assembly. -/
structure Funds (B : Bureau g W s) (f : J → I)
    (d : District g W I) (V : UFrame J) (e : District g W J) : Prop where
  refs : ∀ᶠ j in V.f, d.r (f j) = e.r j
  post {x y} {D : Deck V} {m} : e.Eligible V y → Tied f x y → x.shape = y.shape →
    D.Under y.shape → (B.patch e y).OK D m →
    Theme.Patch.OK (S := s.theme J) (fun j => B.patch d x (f j)) D m

private abbrev rebased (f : J → I) (d : District g W I) (e : District g W J) :
    District g W J :=
  ⟨d.page ∘ f, d.r ∘ f, e.color⟩

variable {f : J → I}

private lemma funds {B : Bureau g W s}
    {d : District g W I} {e : District g W J}
    (se : B.Settled V e)
    (hr : ∀ᶠ j in V.f, d.r (f j) = e.r j)
    (h : ∀ y, B.Lets V e (rebased f d e) y) :
    B.Funds f d V e where
  refs := hr
  post {x y D _} hy ht he hu hm := by
    have H : ∀ a ∈ x.shape, (x.reindex f).col a = y.col a := ht
    have hx : e.Eligible V (x.reindex f) :=
      ⟨(he.symm ▸ hy.nonempty : x.shape.Nonempty),
        fun a ha => H a ha ▸ hy.all a (he.subset ha)⟩
    have le : Ramp.LE V.f (x.reindex f) y :=
      ⟨he.subset, .of_forall fun j a ha => congrFun (H a ha) j⟩
    have hu' : D.Under x.shape := he ▸ hu
    exact h _ hu' ((se.ext hx hy le hu').mpr hm)

lemma GCharter.funds {B : Bureau g Unit s} {a : Stage g.d.N} (h : B.GCharter a) (f : J → I) :
    B.Funds f (g.district a I) V (g.district a J) :=
  Bureau.funds (h.settled V) (.of_forall fun _ => rfl) fun _ _ _ _ hm => hm

lemma RCharter.funds {B : Bureau g (Acre g K) s} (h : B.RCharter)
    {d : County g K I} {e : County g K J} (he : e.OK V)
    (hf : ∀ᶠ j in V.f, (e.acre j).DropsTo (d.acre (f j))) :
    B.Funds f d.district V e.district :=
  Bureau.funds (h.settled _ _ he) (hf.mono fun _ hi => hi.ref.symm) (h.drop hf)

end Bureau
end OAI.NumberTheory.Langlands.ArithmeticShtukas
