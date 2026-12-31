module

public import OAI.NumberTheory.Langlands.BlochKato.HoriPure.Straight
public import OAI.NumberTheory.Langlands.BlochKato.HoriPure.Optic

/-!
# Amplified comparison relation

In a room's common horizontal packet, compare cuts via the optic.
Closure under lattice operations in the setting we need.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.HoriPure

open Section Square ArithmeticIntersections.Packet

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
  {S : Space} {B : Surface G} {F : Fam B.D} [Scene F] {A : Slots G ι S}
  {i : Bool} {q : Chart G ι} {r : Room A i q} {V : Viewer A F} {J : Set F}

namespace Optic

variable (o : Optic r)

def D (k : ZIdx) : Cut S := amp r.I (o.seam k)
def L (k : ZIdx) : Cut S := amp r.I (o.left k)
def M (k : ZIdx) : Cut S := amp r.I (o.right k)

theorem M_eq (k) : o.M k = r.P.slot A (!i) (o.gauge k) :=
  (r.slot_v _).symm

private theorem deficiency_amp : Negligible (fun k => r.I.hi.gap (o.D k ⊔ o.L k)) := by
  refine (o.deficiency.mul r.I.rk).mono (fun _ => Cut.gap_nonneg ..) (fun k => le_of_eq ?_)
  rw [← amp_unit, D, L, ← (o.passive_seam k).map_sup (o.passive_left k)]
  exact Passive.unit.map_gap ((o.passive_seam k).sup (o.passive_left k))

/-- The seam compared modulo left and right gauges relates x into y,
up to negligible error. -/
def Compares (x y : Cut S) : Prop :=
  Negligible (fun k => spill (o.D k) (o.L k) (o.M k) x y)

namespace Compares

variable {x y u v : Cut S}

theorem same (hx : r.I.Has x) (hp : Apart x r.p) (hq : Apart x q) : o.Compares x x :=
  (o.compare_zero.mul r.I.rk).mono (fun _ => Cut.gap_nonneg ..) (fun k =>
    (o.passive_seam k).self_le (o.passive_left k) hx (o.passive_right k)
      (o.d_seam hp hq k) (o.d_left hq k))

theorem slot_pair (X) : o.Compares (amp r.I (A.slot r.p X)) (amp r.I (A.slot q X)) :=
  ((o.compare X).mul r.I.rk).mono (fun _ => Cut.gap_nonneg ..) (fun k =>
    ((o.passive_seam k).map_spill (o.passive_left k) (o.passive_right k)
      (r.passive_p X) (r.passive_q X)).le)

variable {o}

theorem sup (xu : o.Compares x u) (yv : o.Compares y v)
    (hx : r.I.Has x) : o.Compares (x ⊔ y) (u ⊔ v) := by
  unfold Compares at *
  exact (o.deficiency_amp.add (xu.add yv)).mono (fun _ => Cut.gap_nonneg ..)
    (fun k => spill_sup_le hx.2 (o.passive_seam k).mapped.2 (o.passive_left k).mapped.2)

theorem inf [Infinite ι] [T2Space G] (H : Straight V i J)
    (xu : o.Compares x u) (yv : o.Compares y v)
    (hu : Seen V J r.P u) (hv : Seen V J r.P v) :
    o.Compares (x ⊓ y) (u ⊓ v) := by
  unfold Compares at *
  refine (xu.add yv).mono (fun _ => Cut.gap_nonneg ..) (fun k => spill_inf_le ?_)
  rw [M_eq]
  exact r.distribute H hu hv (o.gauge_le k)

end Compares

end Optic

end OAI.NumberTheory.Langlands.BlochKato.HoriPure
