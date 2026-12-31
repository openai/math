module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Assignment
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Current
import OAI.NumberTheory.Langlands.ArithmeticShtukas.ExposureOps
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Appointment boarding and drift
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology
variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {M : Type} {Z : UFrame M}

namespace Excursion

variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {e : Excursion g K s I} {b : U.Branch V} {k : J → s.Packet → ℤ}
variable {x : Ramp g.clock I} {y : Ramp g.clock J}

lemma Exposure.board (h : e.Exposure S b k x y) (c : V.Branch Z) :
    e.Exposure S (b.trans c) (k ∘ c.base) x (y.reindex c.base) where
  eligible := h.eligible
  redo := h.redo.trans (redo_reindex c y)
  escapes := h.escapes.mono fun _ s => s.reindex ⟨_, c.tendsto_after _⟩

lemma Exposure.lagCurrent (h : e.Exposure S b k x y)
    {z} (hz : Tendsto e.pre U.f (𝓝 z))
    {p : Nat.Primes} (l : g.setup.Scope p) :
    Current b x.shape (settlementSchedule 0 x)
      (fun j => (g.lagSites l k y j).sched) (g.lag s z) := by
  refine h.current (fun _ _ => Eventually.of_forall fun _ => ?_) hz
  unfold Schedule.relative
  change g.clock.shift (-0) _ = _
  rw [neg_zero, ClockData.shift_zero]
  rfl

end Excursion

namespace County.Port

variable {c : County g K I} {p : c.Port}
variable {d : Donor K} {l : g.setup.Scope d.p} {y : ℕ → g.setup.QuakeShape}
variable {x : Ramp g.clock I} {b : U.Branch V} {T : J → Terrain l y}

lemma Arrives.board (h : p.Arrives d b x T) (w : V.Branch Z) :
    p.Arrives d (b.trans w) x (T ∘ w.base) :=
  ⟨h.eligible,h.donor,w.tendsto.eventually h.matches_ae⟩

lemma Arrives.current (h : p.Arrives d b x T)
    {δ} (hd : Tendsto p.offset U.f (𝓝 δ)) :
    Current b x.shape (settlementSchedule c.r x) (fun j => (T j).sched) δ := by
  refine Current.visit (l := fun i => (p.stop i).l.lag p.d.p) hd ?_
  intro a _
  filter_upwards [h.matches_ae] with j hj
  unfold Schedule.relative
  change g.clock.shift (-0) ((T j).colors a) = _
  rw [neg_zero, ClockData.shift_zero, h.donor]
  exact congrArg (fun t : Sigma (Terrain l) => t.2.colors a) hj

lemma limit (p : c.Port) (ok : c.OK U) :
    ∃ δ, Tendsto p.offset U.f (𝓝 δ) := by
  cases p with
  | @absolute p v mem => exact ⟨p.vista.r - v.l.lag v.d.p, tendsto_const_nhds⟩
  | long v mem =>
    change LongPlan.OK _ _ at ok
    exact ok.ref _ mem

end County.Port

end OAI.NumberTheory.Langlands.ArithmeticShtukas
