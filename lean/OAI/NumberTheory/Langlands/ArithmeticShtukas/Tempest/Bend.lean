module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Manager
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Entering
public import OAI.NumberTheory.Langlands.LatticeModifications.Awl

/-!
# Westward at the knot

Bind the Ketch path through specialization, assuming pad ticket promotion (Tier).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open ArithmeticIntersections
open LatticeModifications Supply Costume Filter
open scoped Ac

open Emission

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable {W : Hanger g} {S : Finset Nat.Primes} {h : Stage g.d.N} {hs : h.size < g.d.N}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Bend
variable {s : Stage g.d.N} (μ : (W.gsys S s).Spec (W.gsys S h))

def Tier : Prop :=
  ∀ {p : Spark g} (_ : p.Short)
    {I : Type} {U : UFrame I} {D : Deck U} (_ : D.Under p.face) {m},
    ((W.G S s).workPatch p p.face).OK D m →
    ((W.G S h).workPatch p p.face).OK D (Tender.promote μ m)

@[instance_reducible] def hull (W : Hanger g) (S : Finset Nat.Primes) (s : Stage g.d.N) :
    Ketch.Hull g W.foundry.costumer where
  script := (W.G S s).script
  bureau := (W.G S s).bureau
  actor := W.hall.actor (W.glook S s)
  view := (W.glook S s).v

@[instance_reducible] def awl : Awl μ where
  y := (W.glook S h).y
  twist v := ((W.glook S h).y.special v).comp μ.op

abbrev prow (U : UFrame I) : (hull W S s).Front U :=
  (awl μ).source W.shop U (fun _ => ()) (fun _ => default)

/-- Twist is literally fixedTwist: relation p = y i. -/
def west (U : UFrame I) :
    Ketch.WestPath (hull W S h) (prow μ U) (.id U) :=
  ⟨fun i => Ketch.fixedTwist _ i⟩

lemma west_valid (U : UFrame I) (i : I) :
    ((west μ U).twist i).Valid ((UFrame.Branch.id U).over i) :=
  Ketch.fixedTwist_valid ..

def Knot : Prop :=
  ∀ {p : Spark g} (_ : p.Short) {I : Type} (U : UFrame I) (σ : Seal.Mode),
    Ketch.Loops (west μ U) σ p

variable {μ} {p : Spark g}

lemma Tier.loop [AwlLaw] (t : Tier μ) (hp : p.Short)
    (north : (awl μ).x.Key W.shop)
    (home : (W.glook S h).y.Key W.shop)
    (src : (prow μ U).years.Dawn U (prow μ U).buttons g.dimensions
      ((W.G S s).workPatch p p.face) p.face)
    (tgt : ((W.G S h).years I).Dawn U ((W.G S h).coupon I) g.dimensions
      ((W.G S h).workPatch p p.face) p.face)
    (σ : Seal.Mode) :
    Ketch.Loops (west μ U) σ p := by
  intro i hi
  let D : Deck U := {i.card}
  have pal : p.face ⊆ i.card.shape ∧ i.card.shape ⊆ p.face := hi.pal
  have ne := src.nonempty
  have u : D.Under p.face := by
    refine ⟨hi.valid, Finset.singleton_nonempty _, ?_, ?_⟩
    · intro a ha
      obtain rfl := Finset.mem_singleton.mp ha
      exact ne.mono pal.1
    · intro a ha
      obtain rfl := Finset.mem_singleton.mp ha
      exact pal.2
  have cover : D.Covers p.face := by
    intro a ha
    obtain rfl := Finset.mem_singleton.mp ha
    exact pal.1
  have ok : ((W.G S s).workPatch p p.face).OK D i.data := hi.works
  have ok' := t hp u ok
  refine ⟨Tender.promote μ i.data, ?_, ?_⟩
  · unfold Theme.Pad.roll
    rw [Tempo.roll_id]
    exact ⟨⟨hi.pal, hi.valid, hi.time, hi.small, hi.top⟩, ok'⟩
  · have tied : (awl μ).Tied W.shop := ⟨fun _ => rfl, north, home⟩
    have hook := AwlLaw.hooked (m := i.data) (v := fun _ : I => ()) σ tied
      (src.age u ok ne cover) (tgt.age u ok' ne cover)
    exact ⟨_, hook.pulls, hook.pass⟩

end Bend
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
