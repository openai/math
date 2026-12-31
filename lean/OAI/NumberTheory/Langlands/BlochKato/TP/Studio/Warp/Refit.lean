module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Merit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp.WarpProbe
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp.WarpFlat
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.ForestBound
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Forest
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LoomTree
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamTools
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RouteOps

/-!
# Refit the fabric after a unary warp surgery

Only the level-one price matters for the rug. We use propagation
of bounds through vertical flatness, itself supplied by the peek,
veil and decoding operations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp

open Local
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] {R : Type} [Ring R]

variable {p : ℕ} [Fact p.Prime] {t : Bed (Pole K) (Seam K) ℝ}
  {X Y : Warp R (Paint K)}

/-- Assembly lemma via level - one inertia. -/
theorem Repair.rebuild (m : X.Repair p t)
    (tr : X.Traces Y)
    (flat : Y.Flat p)
    (pos : ∀ n, (Y.F n).Pos)
    (reg : ∀ n, ∀ ⦃L⦄, Forest (shortRoad K) L → (Y.F n).Reg L)
    {x : ℕ} {v : ℝ} (hv : 0 ≤ v)
    (b : (Y.F 1).Boost (t.bump x v) (shortRoad K)) :
    Y.Repair p (t.bump x v) := by
  have fs {L} (h : Forest (shortRoad K) L) :=
    flat.slot h.finite (fun n => reg n h)
  have boost (n) : (Y.F n).Boost (t.bump x v) (shortRoad K) := by
    constructor
    · intro l hl d I hI hc i hi
      exact (fs hl.forest d).van_of_one i (b.lower hl I hI hc i hi) n
    · intro l hl d I hI hc i hi
      exact (fs hl.forest d).van_of_one i (b.upper hl I hI hc i hi) n
  have paddle (n) := ((tr n).paddle (m.paddle n)).bump x v
  refine ⟨⟨flat, fun n => ?_, boost⟩, paddle, fun n => (tr n).cotuned (m.cotuned n)⟩
  have ok := (m.loom n).ok.bump x hv
  have cv := (tr n).covered (m.loom n).covered
  apply Fabric.Woods.makeLoom (reg n) ok (pos n) (boost n) cv
  apply (paddle n).passes ok cv
  intro i j e ne he hc a ha
  exact (tr n).monic (seam_nonneg he)
    ((LoomTree.edge ne he hc (Seam.compact_flip hc)).monic_mark (m.loom n) i ha)

namespace Probe.OK

variable {x : ℕ} {b : ℕ → ℝ}
    {w : X.Probe Y (timer p (tack K x)) b}

theorem traces (s : w.OK) (m : X.Repair p t) : X.Traces Y :=
  fun n => (s.good n).traces (m.loom n) (m.cotuned n)

theorem repair (s : w.OK) (m : X.Repair p t)
    {v : ℝ} (hv : 0 ≤ v) (fee : t.shift (timer p (tack K x) (b 1)) x ≤ v) :
    Y.Repair p (t.bump x v) := by
  have he : Fabric.PinAt (timer p (tack K x)) x := fun _ => ⟨_, rfl⟩
  exact m.rebuild (s.traces m) (s.flat m.flat) (fun n => s.pos n (m.loom n).pos)
    (fun n => (s.good n).woods he (m.loom n).woods) hv
    ((s.good 1).boost he (m.loom 1).woods (m.boost 1) hv fee)

end Probe.OK
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp
