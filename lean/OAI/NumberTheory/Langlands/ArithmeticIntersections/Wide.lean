module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochWire.Criteria

/-!
# Epoch wires good uniformly in labels

An optional stronger criterion to use for passing to quotient labels.
The two strengthenings replace `Cell.Fine` (all sufficiently small cells)
by `Cell.FinePitch` (all sufficiently short cells).
See also `Down`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter Packet
open scoped Topology

variable {R : Arith} {P : PrimePlaces R}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace Packet.Cell

open Langlands

/-- Every sufficiently short cell (locally uniformly in pitch). -/
def FinePitch (p : Cell G → Prop) : Prop :=
  ∀ t : ℝ, ∃ U ∈ 𝓝 t, ∀ c : Cell G, (∀ x ∈ closure c.set, x.1.toAdd ∈ U) → p c

theorem FinePitch.fine {p : Cell G → Prop} (h : FinePitch p) : Fine p := by
  intro x
  obtain ⟨U,hu,h⟩ := h x.1.toAdd
  exact ⟨_, continuous_fst.toAdd.continuousAt.preimage_mem_nhds hu,
    fun c hc => h c (fun _ hz => hc hz)⟩

end Packet.Cell

namespace EpochWire

variable (Q : EpochWire R G)

/-- Like `Tiny`, using `Cell.FinePitch`. -/
def TinyPitch (w : ℝ) : Prop :=
  Cell.FinePitch fun c : Cell G =>
    ∀ ε : ℝ, 0 < ε → ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t : ℝ, ∃ Y : Q.bundle.Cut,
      Q.shift t (c.strip a) ≤ Y ∧
      w * R.rank Y.obj ≤ Q.bundle.rank * ((c.strip a).mass + a * ε) ∧
      -Q.bundle.d Y ≤ ((Q.bundle.rank * Real.exp t *
        ((c.strip a).moment + a * ε) : ℝ) : EReal)

/-- Like `Close`, using `Cell.FinePitch`. -/
def ClosePitch (m : PrimeMotion P G) : Prop :=
  ∀ M : ℝ, ∃ adm : Cell G → Prop, Cell.FinePitch adm ∧
    ∀ x y : Strip G, x.age ≤ M → y.age ≤ M → adm x.cell → adm y.cell →
    ∀ (b : Cell G) (d : ℝ), 0 < d →
      let early := fun n t => Q.shift (t - n) x.profile
      let late := fun (_ : ℝ) t => Q.shift t y.profile
      (MatchEarly x y b d → Q.Budget m b d early late) ∧
      (MatchLate y x b d → Q.Budget m b d late early)

variable {Q} {m : PrimeMotion P G} {w : ℝ}

theorem TinyPitch.tiny (h : Q.TinyPitch w) : Q.Tiny w :=
  Cell.FinePitch.fine h

theorem ClosePitch.close (h : Q.ClosePitch m) : Q.Close m := by
  intro M
  obtain ⟨p,hp,h⟩ := h M
  exact ⟨p, hp.fine, h⟩

/-- Strengthened criterion. -/
structure Wide (Q : EpochWire R G) (m : PrimeMotion P G) (w : ℝ) : Prop extends Q.Good m w where
  tinyPitch : Q.TinyPitch w
  closePitch : Q.ClosePitch m

theorem Ready.wide (h : Q.Ready w) (ht : Q.TinyPitch w) (hc : Q.ClosePitch m) :
    Q.Wide m w :=
  ⟨⟨h, hc.close⟩, ht, hc⟩

end EpochWire
end OAI.NumberTheory.Langlands.ArithmeticIntersections
