module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Whistle
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Barometer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carriage
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.LandDefs
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trip
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic

/-!
# Excursion ledger shift
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Excursion

open Filter _root_.Topology LatticeModifications FieldSetup

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I : Type} {U : UFrame I} {x : Ramp g.clock I}
variable {s : Stage g.d.N} {e : Excursion g K s I}
  {l : g.setup.Scope e.d.p} {w : I → s.Packet → Idele g.E}

lemma rig_reads (he : g.Stabilizes s (e.d.frobs e.n))
    (hl : l.theta = g.frob e.d.F) (i) :
    (e.rig l w).Reads (g.stageMaple s) i := by
  apply g.stageRig_reads
  have : l.perm = g.perm e.d.F := by
    unfold Scope.perm
    rw [hl]
    rfl
  simp_rw [this]
  have e' : e.d.frobs (e.n ∘ s.pack) = (e.d.frobs e.n) ∘ s.pack := rfl
  exact congrFun ((g.fixes_frobs_iff _ (e.n ∘ s.pack)).mp (by rw [e']; exact he))

lemma rig_time (i)
    (h : ∀ j, -(Idele.time _ (w i j)).toAdd = (e.curr i j).1.toAdd) :
    ((g.stageMaple s).ink 1).time (w i) = g.lag s (e.curr i) := by
  funext a
  cases a with
  | inl a =>
    rw [g.lag_inl]
    change -(Idele.time _ 1).toAdd = 0
    simp
  | inr a => exact h (s.pack a)

lemma rig_shear (i) (side)
    (h : ∀ j, -(Idele.time _ (w i j)).toAdd = (e.curr i j).1.toAdd) :
    ((g.stageMaple s).ink 1).shear ((e.rig l w).stop i side) = g.lag s (e.pre i) := by
  change ((g.stageMaple s).ink 1).time (w i) - g.d.highLag e.d.p (e.n ∘ s.pack) = _
  rw [rig_time i h,curr,g.lag_mul,g.lag_frobs]
  simp

variable {S : Finset Nat.Primes} {r : TimeGroup K → Idele g.E → Prop}

lemma Eligible.barometer (he : e.Eligible S U x) (hl : l.theta = g.frob e.d.F)
    (hw : e.Lift U r w) (time : g.RoundTrip r) :
    ∀ᶠ i in U.f, ∀ z, (g.stageMaple s).Barometer (e.rig l w) i x.shape (x.colors i)
      (g.plain l z (e.hue i ∘ x.colors i)) := by
  filter_upwards [hw.rep,he.range_year] with i hi range z
  refine ⟨rig_reads he.ok.stabilizes hl i, ?_, ?_, ?_⟩
  · exact fun c h => ⟨(range c h).regular.strict,(range c h).spread⟩
  · intro c h
    rw [rig_shear]
    · rfl
    · intro j; rw [time.time (hi j)]; rfl
  · intro c h
    apply Ledger.trimmed_of_shift _ (g.lag s (e.pre i))
    · rintro (a|a) h
      · rfl
      · contradiction
    · exact (range c h).regular.pos

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Excursion
