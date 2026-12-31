module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Shine
public import OAI.NumberTheory.Langlands.BlochKato.Mira

/-!
# Oriented leg wiring at a lantern

If the lantern plays a leg, its circuit records the operator,
its inverse and the color changes in oriented meter codes.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

variable {I : Type} {U : UFrame I}

namespace Lantern
variable (l : Lantern T U)

/-- Supply leg-table entries to the circuit in orientation `o`. -/
def Timbre (o : Bool) : LegList B.C l.k :=
  l.list.orient o

lemma rewind (o : Bool) :
    (l.Timbre o).orient o = l.list := by
  cases o
  · rfl
  · funext g z; simp [Timbre, LegList.orient, LegList.check]

lemma wires (o : Bool) :
    T.wires U l.i o (l.Timbre o) = l.circuit := by
  unfold Screen.wires
  rw [l.rewind]

theorem level (b j s t) :
    l.circuit (kit n b j s).stack (kit n b j t).stack 1 1 := by
  rw [←l.wires false]
  exact T.wire_level _ _ _ _ _ _ _ _

theorem fixed (b j s t) (a : B.D.R) :
    l.circuit (kit n b j s).stack (kit n b j t).stack
      (fun i => B.D.red (l.k i) a • 1) (B.D.active a • 1) := by
  rw [←l.wires false]
  exact T.wire_fixed _ _ _ _ _ _ _ _ _

theorem picked (b j s t) {u : I → ℂ} {z}
    (hu : Tendsto u U.f (𝓝 z)) :
    l.circuit (kit n b j s).stack (kit n b j t).stack
      (fun i => T.pick (l.i i) (u i) • 1) (z • 1) := by
  rw [←l.wires false]
  exact T.wire_pick _ _ _ _ _ _ _ _ hu

namespace Timbre
variable {l} {o : Bool} {g : ∀ i, T.Label (l.i i)} {z : TimeGroup B.C.base.G}
  (h : l.Timbre o g z)

include h

theorem op (j s t) :
    l.circuit (portKit n o false j s).stack (portKit n o true j t).stack
      (fun i => T.V (l.i i) (g i)) (T.audio z) := by
  rw [←l.wires o]
  exact T.wire_op U l.i o h j s t

theorem inv (j s t) :
    l.circuit (portKit n o true j s).stack (portKit n o false j t).stack
      (fun i => T.V (l.i i) (g i)⁻¹) (T.audio z⁻¹) := by
  rw [←l.wires o]
  exact T.wire_inv U l.i o h j s t

theorem tate (b j j' s t) :
    l.circuit (portKit n o b j s).stack (portKit n o b j' t).stack
      (fun i => ((B.F.omega _ (g i)) ^ (j'.val-j.val)).val • 1)
      ((Real.exp (-((j'.val-j.val:ℤ) : ℝ)*z.1.toAdd) : ℂ) • 1) := by
  rw [←l.wires o]
  exact T.wire_tate U l.i o h b j j' s t

end Timbre
end Lantern

namespace Rig
variable {p : Rig T U} {z : TimeGroup B.C.base.G}

lemma Good.timbre (h : p.Good) (o) {v}
    (hit : Hits T.U (fun i => TimeGroup.kappa (T.Gr i)) U p.i v)
    (hz : B.C.paint z.2 = 1)
    (l : Tendsto (fun i => T.blur (p.i i) (v i)) U.f (𝓝 z)) :
    (p.legAt o v).Timbre o (fun i => T.record (p.i i) (v i)) z := by
  have a := (continuous_fst.tendsto z).comp l
  change Tendsto (fun i => (v i).1.toAdd) U.f (𝓝 z.1.toAdd) at a
  have w := h.run.hears_rel o hit ⟨_,a.abs.eventually
    (ge_mem_nhds (lt_add_one _))⟩
  have m : LegList.atPos U p.k v _ z := ⟨rfl,hz,l⟩
  cases o
  · exact w.leg m
  · exact w.leg (T.chk p.i m)

abbrev position (p : Rig T U) (k : ℤ) (i : p.FaceIx) :=
  T.blur (p.i i.1) (T.leg (p.i i.1) k i.2)

lemma Resonant.timbre (h : p.Resonant) (o) {s} (hs : 0 < s)
    {f} {w : p.FaceSpot f} {k}
    (hz : B.C.paint z.2 = 1)
    (l : Tendsto (p.position k) w.u.f (𝓝 z)) :
    (p.ray o s w).Timbre o (fun i => T.record (p.i i.1) (T.leg (p.i i.1) k i.2)) z := by
  have b := (h.rayTests o hs w).2 k
  cases o
  · exact b (Set.mem_univ _) hz l
  have v : Tendsto (fun i => T.blur (p.i i.1) (p.note true k i)) w.u.f (𝓝 z⁻¹) := by
    simpa only [note, ite_true, map_inv] using l.inv
  have e : (fun i : p.FaceIx => T.record (p.i i.1) (p.note true k i)) =
      fun i : p.FaceIx => (T.record (p.i i.1) (T.leg (p.i i.1) k i.2))⁻¹ := by
    funext i
    simp [note]
  have a := b (Set.mem_univ _) (by simp [hz]) v
  rw [e] at a
  exact a

end Rig
end OAI.NumberTheory.Langlands.BlochKato.SR
