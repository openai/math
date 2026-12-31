module

public import OAI.NumberTheory.Langlands.BlochKato.HoriPure.Room
public import OAI.NumberTheory.Langlands.BlochKato.HoriPure.Negligible.Small
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Trim
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPAllot

/-!
# Optics for unit-pair seam comparison

Fix a lens (thin-band geometry) and a mass-one profile to serve as gauge for
both slots. We delay amplification, working on the unit instead.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.HoriPure

open Langlands

open Section Square Langlands.ArithmeticIntersections.Packet

open _root_.Filter
open scoped Topology

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
  {S : Space} {A : Slots G ι S}
  {i : Bool} {q : Chart G ι}

/-- A choice of thin geometry and gauge for a room. -/
structure Optic (_r : Room A i q) where
  band : Lens G
  full : MP G ι
  mass_full : full.mass = 1

namespace Optic

theorem exists_optic [Infinite ι] [T2Space G] [SecondCountableTopology G] [ZoomGeometry]
    (r : Room A i q) : Nonempty (Optic r) := by
  obtain ⟨u, f, -⟩ := MP.allot (G := G) (ι := ι) Set.infinite_univ (fun _ : Unit => ∅)
    (fun _ => 1) (fun _ => zero_le_one)
  exact ⟨⟨lens G, u (), (f ()).1⟩⟩

variable {r : Room A i q} (o : Optic r)

def gauge : ZIdx → MP G ι := trim o.full

def seam (k : ZIdx) : Cut S := A.tri r.p q (o.band.f k)

def left (k : ZIdx) : Cut S := A.slot q (o.gauge k)
def right (k : ZIdx) : Cut S := A.slot r.p (o.gauge k)

private theorem box (r : Room A i q) : A.box r.p q = Ivl.unit := by
  rw [Slots.box, r.up.obj, r.uq.obj, Ivl.tensor_unit]

theorem d_seam {x : Cut S} (hp : Apart x r.p) (hq : Apart x q) (k) :
    Apart x (o.seam k) :=
  Apart.tri r.seams.mobile hp hq _

theorem d_left {x : Cut S} (hq : Apart x q) (k) : Apart x (o.left k) :=
  r.seams.mobile.apart_slot hq _

theorem passive_seam (k) : Passive r.I (o.seam k) where
  has := box r ▸ A.has_tri ..
  d := Apart.tri r.seams.mobile
    (r.seams.mobile.apart_obj r.hp.symm).symm
    (r.seams.mobile.apart_obj r.hq.symm).symm _

theorem passive_left (k) : Passive r.I (o.left k) := r.passive_q _

theorem passive_right (k) : Passive r.I (o.right k) := r.passive_p _

theorem gauge_mass (k) : (o.gauge k).mass = 1 - zMass k := by
  rw [gauge, trim, MP.mass_smul, o.mass_full, mul_one, div_one,
    Real.coe_toNNReal _ (sub_nonneg.mpr (zMass_le_one k))]

theorem gauge_le (k) : (o.gauge k).mass ≤ 1 := by
  rw [o.gauge_mass]
  exact sub_le_self _ (zMass_pos k).le

theorem rk_left (k) : (o.left k).rk = 1 - zMass k := by
  have h := r.seams.mds.size_slot q (o.gauge k)
  rw [r.uq.width, r.uq.obj, Ivl.size_ivl, max_eq_left zero_le_one,
    min_eq_right (o.gauge_le k), o.gauge_mass] at h
  exact h

private theorem d (r : Room A i q) : r.p.wire ≠ q.wire :=
  Chart.apart_iff.mp r.pq

private theorem wp (r : Room A i q) : 0 < r.p.width := r.up.width.trans_gt zero_lt_one

private theorem wq (r : Room A i q) : 0 < q.width := r.uq.width.trans_gt zero_lt_one

private theorem kernel (k X Y) :
    A.kernel r.p q (o.band.f k) X Y =
      o.seam k ⊓ (A.slot r.p X ⊔ A.slot q Y) := by
  rw [Slots.kernel, Slots.box_cut_lo, r.up.obj, r.uq.obj]
  change _ ⊓ (_ ⊗ᵤ Cut.unit ⊔ Cut.unit ⊗ᵤ _) = _
  rw [Cut.tensor_unit, Cut.unit_tensor]
  rfl

private theorem half : HalfKnee 1 o.gauge o.full :=
  HalfKnee.trimmed zero_lt_one o.mass_full

private theorem knee {X : MP G ι} (h : X.mass < 1) :
    Knee thinU.f 1 zMass r.p.width q.width (fun _ => X) o.gauge X o.full := by
  rw [r.up.width, r.uq.width]
  exact (HalfKnee.const h).knee o.half

private theorem knee' {X : MP G ι} (h : X.mass < 1) :
    Knee thinU.f 1 zMass r.p.width q.width o.gauge (fun _ => X) o.full X := by
  rw [r.up.width, r.uq.width]
  exact o.half.knee (HalfKnee.const h)

private theorem slot_zero_p (r : Room A i q) : A.slot r.p 0 = ⊥ := by
  rw [Slots.slot_zero, r.up.obj]
  rfl

private theorem lim_size :
    Tendsto (fun k => (o.seam k).rk / zMass k) thinU.f (𝓝 (1 + 1)) := by
  have h := r.seams.band_size o.band.band (d r) (wp r) (wq r)
  simp only [box, Ivl.size_ivl, r.up.width, r.uq.width, TimeGroup.scale_one, mul_one] at h
  exact h

private theorem lim_inf :
    Tendsto (fun k => (o.seam k ⊓ o.left k).rk / zMass k) thinU.f (𝓝 1) := by
  have h := r.seams.kernel_size o.band.band (d r) (wp r) (wq r)
    (o.knee (X := 0) (by simp))
  simp only [kernel, slot_zero_p, bot_sup_eq, box, Ivl.size_ivl, MP.mass_zero,
    TimeGroup.scale_one, one_mul, zero_add, o.mass_full] at h
  exact h

/-- Deficiency of the left projection (mod the q-side gauge). -/
theorem deficiency : Negligible (fun k => Cut.unit.gap (o.seam k ⊔ o.left k)) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (o.lim_size.sub o.lim_inf)
  rw [add_sub_cancel_right, sub_self] at h
  refine h.congr (fun k => ?_)
  have le : o.seam k ⊔ o.left k ≤ Cut.unit :=
    sup_le (o.passive_seam k).has.2 (o.passive_left k).has.2
  dsimp only
  rw [Cut.gap_of_ge le,
    Cut.rk_unit, Cut.rk_sup, o.rk_left]
  conv_lhs => rw [← div_self (zMass_pos k).ne', ← sub_div, ← sub_div]
  congr 1
  abel

theorem slot_full (r : Room A i q) {X : MP G ι} (h : 1 ≤ X.mass) :
    A.slot q X = Cut.unit := by
  rw [(r.seams.mds.slot_full q).mpr (r.uq.width.trans_le h), r.uq.obj]
  rfl

/-- Comparing each fixed vertical slot. -/
theorem compare (X : MP G ι) :
    Negligible (fun k =>
      spill (o.seam k) (o.left k) (o.right k) (A.slot r.p X) (A.slot q X)) := by
  rcases lt_or_ge X.mass 1 with h | h
  · have small := r.seams.kernel_gap o.band.band (d r) (wp r) (wq r) (o.knee h) (o.knee' h)
      (by rw [inv_one, MP.zoom_one, MP.zoom_one, add_comm, tsub_self, MP.mass_zero])
    simp only [kernel] at small
    refine Negligible.mono small (fun _ => Cut.gap_nonneg ..) (fun k => ?_)
    exact Cut.gap_anti_right (inf_le_right.trans (sup_comm ..).le) _
  · refine Negligible.zero.mono (fun _ => Cut.gap_nonneg ..) (fun k => ?_)
    apply le_of_eq
    rw [spill, Cut.gap_eq_zero, slot_full r h]
    exact inf_le_left.trans ((o.passive_seam k).has.2.trans le_sup_left)

theorem compare_zero :
    Negligible (fun k => (o.seam k ⊓ o.left k).gap (o.right k)) := by
  have z : A.slot q 0 = ⊥ := by
    rw [Slots.slot_zero, r.uq.obj]
    rfl
  simpa only [spill, slot_zero_p, z, bot_sup_eq] using o.compare 0

end Optic

end OAI.NumberTheory.Langlands.BlochKato.HoriPure
