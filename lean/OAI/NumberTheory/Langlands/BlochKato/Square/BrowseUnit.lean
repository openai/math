module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Viewer.Browser
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotPack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutAxis
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutCylinder
import OAI.NumberTheory.Langlands.BlochKato.Square.Post.PostNames

/-!
# Browsing on one packet

On posts with unit vertical packet (uncut, single coordinate),
the box is literally the horizontal chart object. The horizontal
slot and external constraints read as expected there.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section ArithmeticIntersections.Packet

namespace Post

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]

def VUnit (P : Post G ι) : Prop :=
  P.v.pack.width = 1 ∧ P.v.base = 0

/-- Any internal horizontal chart can be used. -/
theorem exists_vUnit {L : Chart G ι} (hi : Inside L) :
    ∃ P : Post G ι, Inside P ∧ P.h = L ∧ P.VUnit := by
  obtain ⟨n, hn, he⟩ : ∃ n, levelWidth n = 1 ∧ L.pack.level ≠ n := by
    by_cases h : L.pack.level = 0
    · exact ⟨1,rfl,by simp [h]⟩
    · exact ⟨0,rfl,h⟩
  let p : Pack := ⟨n,default⟩
  let P := Post.pair L p.chart
    (fun e => he (Sum.inl.inj (congrArg Wire.tag e)))
  obtain ⟨g,hg,h⟩ := hi.move P.supported
  exact ⟨g • P,h,hg,hn,rfl⟩

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

/-- Internal horizontal charts at all widths. -/
theorem exists_inside_chart [T2Space G] [Nonempty ι] (a : ℝ) :
    ∃ L : Chart G ι, Inside L ∧ L.width = a := by
  obtain ⟨P,h⟩ := exists_w G ι (fun _ => a)
  obtain ⟨g,e⟩ := pkt.exists_act_eq P.supported
  have k := Inside.act P.supported
  rw [e] at k
  exact ⟨(g • P).h, k.map Post.h (fun _ => rfl), congrFun h false⟩

variable {S : Space} {A : Slots G ι S}
variable {P : Post G ι} (hv : P.VUnit)
include hv

theorem VUnit.width : P.w true = 1 := by
  change P.v.width = 1
  simp only [Chart.width, Pack.size, hv.1, hv.2, MP.mass_zero, sub_zero, Nat.cast_one]

theorem VUnit.obj (m : A.MDS) : A.obj P.v = Cut.unit.ivl := by
  have keys : P.v.pack.keys = {0} := by simp [Pack.keys,hv.1]
  apply Ivl.ext
  · rw [Slots.obj_lo, hv.2, m.atPack_zero]; rfl
  · rw [Slots.obj_hi, keys, Cut.axis_singleton_zero]; rfl

theorem VUnit.box (m : A.MDS) : P.box A = A.obj P.h := by
  rw [Post.box, Slots.box, hv.obj m, Ivl.tensor_unit]

end Post

namespace Viewer

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {S : Space} {B : Surface G} {A : Slots G ι S} {F : Fam B.D} [Scene F]
variable (V : Viewer A F) {P : Post G ι}

theorem browse_horizontal (m : A.MDS) (hv : P.VUnit) (X) :
    V.browse P (V.slot false X) = A.slot P.h X := by
  rw [V.browse_slot]
  change (A.obj P.h).cyl (A.obj P.v) (A.slot P.h X) = _
  rw [hv.obj m, Ivl.cyl_unit (m.has_slot ..)]

end Viewer
end OAI.NumberTheory.Langlands.BlochKato.Square
