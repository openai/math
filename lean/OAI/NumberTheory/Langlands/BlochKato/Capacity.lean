module

public import OAI.NumberTheory.Langlands.BlochKato.CapacityAPI
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Output
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Procurement
public import OAI.NumberTheory.Langlands.BlochKato.Cal.PrimedReplica
import OAI.NumberTheory.Langlands.BlochKato.ReplicaBasic

/-!
# Theater capacity

Heat fixes rate; rotating gates prime the replica engines.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open Analysis.Langlands

open Lab EN Section Mark Cal

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]

lemma Cart.Valid.hasRate [Fam.SweepAPI] [StabilizeAPI] {C : Cart F} (h : C.Valid) (speed : C.Fueled)
    (places : ∀ A : Lab finiteKit, Nonempty (Mark.Place A)) :
    HasRate C.X 1 := by
  intro A
  rw [one_mul]

  obtain ⟨p⟩ := places A
  rw [rate_eq, ← h.dist_draw p, h.draw_zero, h.draw_anchor]
  change dist (C.hom.mapCentered _) 0 ^ 2 = _
  rw [← C.hom.mapCentered_zero, (C.hom.isometry_mapCentered rfl).dist_eq, speed p]

variable [ReplicaAPI] [ReplicaFamilyAPI] [ReplicaGradesAPI] [FlipAPI]

lemma Engine.primed {E : Engine B} {d : PosReal}
    (core : E.CoreLaw) (swap : Swap E.X)
    (it : E.Iterated d) (fine : (E.repl d).Fine)
    (rate : HasRate (E.repl d).X ((d : ℝ) ^ 2)) :
    Primed (E.repl d) := by
  have := core.cone
  exact {
    cone := it.works.cone
    split := fine.split
    physical := ⟨_,rate⟩
    stock := stock_repl d swap core.free
    eyes := ⟨flipRotor d E.X, flipRotor_law d swap core.free,
      ⟨fine.law_rel, fine.prism_rel, it.rel.δ_flipLeft⟩,
      fun i p hp => ⟨fine.law_axis i hp, fine.prism_axis i hp, (it.axis i p).δ_flipLeft⟩,
      fun p hp s hs => ⟨fine.law_ray hp hs, fine.prism_ray hp hs, (it.ray hp hs).δ_flipLeft⟩⟩ }

variable [Fam.SweepAPI] [StabilizeAPI] [Kit.OutputAPI]
variable [SecondCountableTopology G] [T2Space G]

lemma Engine.Staged.equipped (places : ∀ A : Lab finiteKit, Nonempty (Mark.Place A))
    {d : PosReal} {E : Engine B} (rich : Age.Rich G) (h : Engine.Staged d E) :
    HasRate E.X ((d : ℝ) ^ 2) ∧ Primed E ∧ E.Fine ∧ E.flip.Fine ∧ E.SplitOK := by
  obtain @⟨_,_,_,K,hv,speed⟩ := h
  have o := hv.output rich
  have rate : HasRate (replica d K.X) ((d : ℝ) ^ 2) := by
    intro A
    rw [rate_replica, hv.cart.hasRate speed places, one_mul]
  exact ⟨rate, Engine.primed o.core o.swap (o.iterated d) (o.fine d) rate,
    o.fine d, o.flip d, (o.iterated d).split⟩

end

theorem Theater.capacity
    [Fam.SweepAPI] [StabilizeAPI]
    [ReplicaAPI] [ReplicaFamilyAPI] [ReplicaGradesAPI] [FlipAPI]
    [Kit.OutputAPI] [Procurement]
    (places : ∀ A : Lab finiteKit, Nonempty (Mark.Place A))
    (power : ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
      [SecondCountableTopology G] [T2Space G] {B : Surface G}
      {E : Engine B} {d : PosReal}, Engine.Staged d E → Pump.Power E) :
    Theater.CapacityAPI where
  good {K} _ _ _ {C S D r d} quality budget hr scales R stage := by
    have h k := (stage k).equipped places (C.score_valid S k).rich
    have rate (k : ℕ) (hk : 0 < k) : (R k).X.rate (ofFinite (D.W k)) = r :=
      ((h k).1 _).trans (scales k hk)
    exact ⟨{
      quality := quality
      budget := budget
      pos := hr
      rate := rate _
      fine := fun k => (h k).2.2.1
      flip := fun k => (h k).2.2.2.1
      acquire := Procurement.acquire quality budget
        (fun k => (h k).2.1) (fun k => power (stage k)) hr rate _
    }, fun k => (h k).2.2.2.2⟩

end OAI.NumberTheory.Langlands.BlochKato
