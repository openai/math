module

public import OAI.NumberTheory.Langlands.BlochKato.Energy
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Reinforced energy assumptions for iterating an engine
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.Engine

open EN Lab Filter _root_.MeasureTheory TimeGroup Topology

variable {A : Lab finiteKit}

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {E : Engine B} {p : Nat.Primes} {M : Mesh}
  {s : Script B.D A}


open HS
open scoped RealInnerProductSpace

/-- Fixed Hilbert space to receive energy fields. -/
structure Rail (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (F : Fan) (L : Lottery) where
  H : Type
  [add : NormedAddCommGroup H]
  [inner : InnerProductSpace ℝ H]
  [complete : CompleteSpace H]
  test : Pickup G F L → H

attribute [instance] Rail.add Rail.inner Rail.complete

variable (E)

/-- Field law, on a fixed rail with a fixed reading map. -/
def Feeds (P : Plan E.remote A) {F : Fan} (t : Tilts G F P.both A)
    (R : Rail G F P.both) : Prop :=
  ∃ W : State E.X A → R.H, Trace (E.obj P) W (E.net P t) ∧ W 0 = 0 ∧
    ∀ v : Pickup G F P.both, v.Valid B t →
      ‖R.test v‖ ^ 2 ≤ v.charge B ∧
      ∀ x ∈ (E.free A).dom, ⟪W x, R.test v⟫ = E.background v x + E.signal P t v x

/-- Free field on one slope. -/
def Solo (A : Lab finiteKit) (p : Nat.Primes) (r : ℝ) : Prop :=
  ∃ w : State E.X A → Lp ℝ 2 (legMeasure G p),
    Trace (E.free A) w 0 ∧ w 0 = 0 ∧
    ∀ x ∈ (E.free A).dom, E.dark p r x =ᵐ[legMeasure G p] (Real.sqrt r • w x : Lp ℝ 2 _)

/-- Energy source hypotheses: supply stage energy and iterate to replica energy. -/
structure Source : Prop where
  relOnly {A : Lab finiteKit} (s : Script B.D A) : E.w s.relOnly = E.w s
  spectral {A : Lab finiteKit} {s : Script B.D A} (hs : s.Valid) {x} (hx : x ∈ (E.free A).dom)
      {f} (hf : B.score.Test f) :
    ⟪E.w s x - E.w 0 x, B.score.vec f⟫ = E.spectral s f x
  trace {A : Lab finiteKit} (P : Plan E.remote A) (hp : P.Valid) :
    Trace (E.obj P) (E.w P.rel) (E.cost P)
  zero {A : Lab finiteKit} {s : Script B.D A} (hs : s.Valid) : E.w s 0 = 0
  solo {p : Nat.Primes} (hp : p ∈ B.good) {r} (hr : 0 < r) (A : Lab finiteKit) : E.Solo A p r
  rails (F : Fan) : ∃ R : ∀ L, Rail G F L,
    ∀ {A : Lab finiteKit} (P : Plan E.remote A) (t : Tilts G F P.both A),
      P.Valid → E.Allows P t → E.Feeds P t (R _)

variable {E}

lemma Feeds.field {P : Plan E.remote A} {F : Fan} {t : Tilts G F P.both A}
    {R} (h : E.Feeds P t R) : E.Field P t :=
  let ⟨W,ht,_,hw⟩ := h
  ⟨R.H,R.add,R.inner,W,ht,fun v hv => ⟨_,hw v hv⟩⟩


lemma Solo.mem {r} (h : E.Solo A p r) {x} (hx : x ∈ (E.free A).dom) :
    MemLp (E.dark p r x) 2 (legMeasure G p) :=
  let ⟨_,_,_,hw⟩ := h
  (Lp.memLp _).ae_eq (hw x hx).symm

lemma Source.energy (h : E.Source) : E.Energy where
  ordinary := h.trace
  spectral := h.spectral
  field P hp F t ht :=
    let ⟨_,hr⟩ := h.rails F
    (hr P t hp ht).field
  dark hp _ hr _ _ hx := ((h.solo hp hr _).mem hx).integrable (by norm_num)

end OAI.NumberTheory.Langlands.BlochKato.Engine
