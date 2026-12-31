module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Flicker
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.LensVisibility
import OAI.NumberTheory.Langlands.Profile.Maximal

/-!
# The subslot rule
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots

open Set _root_.Filter TimeGroup
open scoped Topology

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space} {A : Slots G ι S}
variable [T2Space G] [SecondCountableTopology G] [Zoom] [ZoomGeometry]
variable [Infinite ι] [A.DetectionLaws] [A.DivisorLaws] [Replay S 1] [A.DivisorAlgebra]

namespace Stations

open Langlands

lemma edge (h : A.Stations) (D : A.Divisor) (j : ι) (F : Profile G) :
    (lens G).Edge F (fun x => D.dew (.single j x)) (fun x => D.dry (.single j x)) := by
  intro H _
  let slot := Finsupp.single j (M := Profile G)
  let E := D - A.slotDivisor (slot H)
  obtain ⟨P,p⟩ := Chart.exists_width G ι (F.mass + E.deg + 1)
  obtain ⟨Q,q,d⟩ := P.supported.external G ι (E.deg + 1)
  have lp : F.mass + E.deg < P.width := by rw [p]; exact lt_add_one _
  have lq : E.deg < Q.width := by rw [q]; exact lt_add_one _
  have t : A.Tower P Q :=
    ⟨h,(add_nonneg F.mass_nonneg E.nonneg).trans_lt lp,E.nonneg.trans_lt lq,d.symm⟩
  have fit {X : MP G ι} (le : X ≤ slot F) : X.mass + E.deg < P.width := by
    have e := MP.mass_le_mass le
    rw [MP.mass_single] at e
    exact (add_le_add_left e _).trans_lt lp
  refine ⟨fun i x => E.flicker P Q i (slot x - slot H),
    fun x _ le => t.flicker (fit (tsub_le_self.trans (Finsupp.single_le_single.mpr le))) lq,?_⟩
  filter_upwards [tendsto_zMass.eventually (ge_mem_nhds (sub_pos.mpr lq))]
    with i m Y C lo le s u test cs um
  let X := slot Y - slot H
  have e : slot H + X = slot Y := add_tsub_cancel_of_le (Finsupp.single_le_single.mpr lo)
  have add : slot (Y+C) = slot H + (X + slot C) := by
    rw [← add_assoc,e]
    exact Finsupp.single_add ..
  have pc := (fit (X := X + slot C) (le_add_self.trans
    (add.ge.trans (Finsupp.single_le_single.mpr le)))).le
  have mu : (slot u.profile).mass ≤ zMass i := by rwa [MP.mass_single]
  have k := E.spark h.toScene t.ne i pc (le_sub_iff_add_le.mp (mu.trans m)) mu
    ((Ivl.rect_mono _ _ (h.mds.slot_mono _ (Finsupp.single_le_single.mpr cs)) le_rfl).trans
      (A.tile_le_tri _ _ j test))
  rw [D.dew_shift h.mds, D.dew_shift h.mds, D.dry_shift h.mds, ← add,e,sub_sub_sub_cancel_right,
    ← Finsupp.single_add, MP.mass_single, MP.mass_single] at k
  rw [show slot (Y+C) - slot H = X + slot C by rw [add,add_tsub_cancel_left]]
  exact k

variable [LensVisibility]

lemma subslot_one (h : A.Stations) (D : A.Divisor) (j : ι) (B : Profile G) :
    ∃ X : Profile G, X ≤ B ∧
      A.slotDivisor (.single j X) = A.slotDivisor (.single j B) ⊓ D := by
  let w := fun X => D.dew (.single j X)
  have a : Potential w := D.dew_potential h.mds j
  obtain ⟨X,l,e,m⟩ := Profile.mass_minimal (B := B) (P := fun Y => w B ≤ w Y) le_rfl (by
    intro f x _ p g _ t
    rw [← sub_nonpos]
    have r := ((Profile.continuous_mass.tendsto _).comp t).sub_const x.mass
    rw [sub_self] at r
    exact ge_of_tendsto' r fun n => (sub_le_sub (p n) le_rfl).trans (a.lip (g n)))
  have grow (Y : Profile G) (g : Y ≤ X) (s : Y.mass < X.mass) : w Y < w X :=
    lt_of_not_ge fun u => s.not_ge (m Y g (e.trans u))
  have dry := LensVisibility.zero a (D.dry_potential h.mds j) grow (h.edge D j X)
  let Z := A.slotDivisor (.single j X) ⊓ D
  have eq {U} (l : Z ≤ U) (s : U.deg ≤ Z.deg) : Z = U :=
    by_contra fun k => (Divisor.deg_strictMono (l.lt_of_ne k)).not_ge s
  refine ⟨X,l,(eq inf_le_left ?_).symm.trans
    (eq (inf_le_inf_right D (h.mds.slotDivisor_mono (Finsupp.single_le_single.mpr l))) e)⟩
  rw [A.deg_slotDivisor,← D.dew_add_dry,dry,add_zero]
  exact le_rfl

lemma subslot_inf (h : A.Stations) (D : A.Divisor) (B : MP G ι) :
    ∃ X, X ≤ B ∧ A.slotDivisor X = A.slotDivisor B ⊓ D := by
  induction B using Finsupp.induction with
  | zero =>
    exact ⟨_,le_rfl, (inf_of_le_left (show A.slotDivisor 0 ≤ D from bot_le)).symm⟩
  | single_add j B C n _ ih =>
    rw [add_comm,MP.add_single_sup (Finsupp.notMem_support_iff.mp n)]
    obtain ⟨Y,hy,ey⟩ := ih
    obtain ⟨X,hx,ex⟩ := h.subslot_one D j B
    refine ⟨_,sup_le_sup hy (Finsupp.single_le_single.mpr hx),?_⟩
    rw [h.mds.slotDivisor_sup,h.mds.slotDivisor_sup,ey,ex,inf_sup_right]

end Stations

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots
