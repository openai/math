module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flag.Flown.Active
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Concert

/-!
# Batch replay

Given a bench, our played columns on such a batch admit matching threads.
Accepts follows by the active-page comparison at every active axis and fine
depth. Thus we meet the replay criterion: in singleton batches we also have
the shrinkage clause thanks to bench independence.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner

open Studio Gait
open Amp
open Scale
open scoped TargetRingTC

set_option autoImplicit false

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {D : Cadre K} {dye : D.Pigment} {B : Braid D dye} {W : D.Swivel dye}
variable {R : Rates K} {ℓ : LieQuotient K} {S : Finset (Place ℚ)}
  {T : TanShift D.E}
variable {epochIndex : Unit} [epoch : Epoch epochIndex] {U : Zoom T.target} {I : Batch}
  {bat : Battery (W.aura (T.zoom U)) R ℓ S I}

open Flight
namespace Flag.Flown

variable {act : Finset ℕ} {d : Type} {f : Flag D S d}
variable (h : f.Flown B)

local notation "base" => D.baseline S

variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] {rot : Rotor K p J}
variable {H : Type} [Fintype H] {y : H → Bard K d J}

variable (valid : (D.baseline S).Valid)
  (dig : B.Performing T U W R bat.a.toShines)
  (per : (D.baseline S).Performs B T U bat rot)
  (bench : f.Bench B bat rot act y)
  (r : Echo.Radar K J)
include valid dig per

lemma replay
    (i : H) {x : Source (B := B) T U I}
    (hx : input (lamp B T) U I x ∈ U.ice (tray I fun _ => lamp B T) room)
    {t} (pack : Packed x t) (s) {k} (hk : swift k) :
    (base).peek s k (bench.col i t s) = (base).emit B T U W R I s k
        (h.flight.readout T act U I r (y i) x s k) ∧
      h.flight.readout T act U I r (y i) x s k ∈ U.ice ((base).rack B T I J s k) room := by
  by_cases hs : s ∈ act
  · exact h.active valid dig per r hx hs (bench.read i t hs) pack hk
  · rw [h.flight.readout_off T act U I r _ _ hs, bench.off i t hs, map_zero]
    exact ⟨(per.zero s hk).symm, Submodule.zero_mem _⟩

include bench in
lemma echoes (nonempty : act.Nonempty) :
    Echoes act (fun i => h.flight.column T act r (y i))
      ((base).cascade B T U W R r (bat.fleet.roll rot)) := by
  intro x hx
  choose t pack shrink using (fun i => packing (hx i))
  have accept := fun i => h.replay valid dig per bench r i (hx i) (pack i)
  refine ⟨fun i => bench.col i (t i), ?_, ?_, ?_, ?_⟩
  · exact fun i => ⟨bench.lines i _, fun _ hs => bench.off i _ hs⟩
  · exact fun i s _ hk => (accept i s hk).1
  · exact fun i s _ hk => (accept i s hk).2
  · intro single zero i
    obtain ⟨s, hs⟩ := nonempty
    refine shrink i (bench.indep single hs t ?_ i)
    rw [← Finset.sum_apply]
    exact congrFun zero s

end Flag.Flown
end OAI.NumberTheory.Langlands.BlochKato.TP.Banner
