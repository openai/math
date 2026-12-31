module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Tactus.Service
public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Giant
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Orchestra.Flex

/-!
# Well equipped venues
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Set Filter Scale Amp Concerto
open scoped NNReal

namespace Gait.Orchestra

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {E : Point}

/-- The orchestral venue is well equipped: instances for every
epoch and batch, with laws. In the application supplied via
the composed Gait API, not postulated. -/
structure Equipped (O : Orchestra K E) (d : Desk K) : Prop where
  steady : (O.tactus d).Steady
  gives : ∀ {t} [Epoch t] (I : Batch), ∃ (T : Zoom E) (F : Cascade O.standard T I),
    F.Mighty (O.tactus d) ∧ O.Flex d F

namespace Equipped

variable {O : Orchestra K E} {d : Desk K} (q : O.Equipped d)

include q

theorem prepared : (O.tactus d).Prepared where
  toSteady := q.steady
  popcorn := by
    intro t _
    obtain ⟨T,F,g,_⟩ := q.gives theater
    exact ⟨T,F,g.toFlowing⟩

theorem service (p : Tactus.Provider) : (O.tactus d).Service :=
  p q.prepared

variable {x y : ℕ} {r : ℝ≥0} {l s : Label K}
variable (a : (O.tactus d).Service)
include a

theorem shape_ball (ne : x ≠ y) (l' : l.Valid) (s' : s.Valid)
    (b : Band) {u v} (hu : u ∈ (O.glove b x).ball r)
    (hv : v ∈ (O.glove b y).ball r)
    (h : O.Eqn x y l u v) :
    (s.e ≤ l.e → O.Eqn x y s u v) ∧
    (s.e = l.e.flip → O.Eqn y x s v u) := by
  constructor
  · intro le
    apply a.audit b (O.ok d ne s') hu hv
    intro tick _
    obtain ⟨T,F,_,f⟩ := q.gives theater
    exact ⟨T,F,f.toFlowing,fun _ p =>
      f.shrink ne l' s' le b hu hv p
        (a.enhanced f.toFlowing b (O.ok d ne l') hu hv h p)⟩
  · intro eq
    apply a.audit b (O.ok d ne.symm s') hv hu
    intro tick _
    obtain ⟨T,F,_,f⟩ := q.gives theater
    exact ⟨T,F,f.toFlowing,fun _ p =>
      f.reverse ne l' s' eq b hu hv p
        (a.enhanced f.toFlowing b (O.ok d ne l') hu hv h p)⟩

/-- Single-equation shrinkage and reversal, at any band. -/
theorem shape (ne : x ≠ y) (l' : l.Valid) (s' : s.Valid)
    (b : Band) {u v} (hu : u ∈ (O.glove b x).tame)
    (hv : v ∈ (O.glove b y).tame)
    (h : O.Eqn x y l u v) :
    (s.e ≤ l.e → O.Eqn x y s u v) ∧
    (s.e = l.e.flip → O.Eqn y x s v u) := by
  have bounded := (a.horizontal_local b (O.ok d ne l') hu hv).mp h
  constructor
  · intro le
    apply (a.horizontal_local b (O.ok d ne s') hu hv).mpr
    filter_upwards [bounded] with _ ⟨hm,r,bx,by'⟩
    exact ⟨(q.shape_ball a ne l' s' b bx by' hm).1 le,r,bx,by'⟩
  · intro eq
    apply (a.horizontal_local b (O.ok d ne.symm s') hv hu).mpr
    filter_upwards [bounded] with _ ⟨hm,r,bx,by'⟩
    exact ⟨(q.shape_ball a ne l' s' b bx by' hm).2 eq,r,by',bx⟩
