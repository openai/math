module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DeltaRaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seams
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SlotIn

/-!
# Knee formulas at magnification
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Filter

namespace Slots

open Langlands

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable {A : Slots G ι S}
variable [T2Space G] [SecondCountableTopology G]
variable [Zoom] [ZoomGeometry]
variable {k : ℕ}
variable {P Q : Chart G ι} {X F : MP G ι}

/-- A kernel on a seam, parameterized by the sum of the two limiting
cut profiles (swaps trivial since band centered at 1). -/
def Fold (A : Slots G ι S) (P Q : Chart G ι) (X : MP G ι) (x : Cut (zoom S 1)) : Prop :=
  ∃ Y Z Y₀ Z₀,
    HalfKnee P.width Y Y₀ ∧ HalfKnee Q.width Z Z₀ ∧ X = Y₀ + Z₀ ∧
    x.ZRep (fun i => A.kernel P Q ((lens G).f i) (Y i) (Z i))

section
variable {x y : Cut (zoom S 1)}
variable (h : A.Seams) (hne : P.wire ≠ Q.wire) (hp : 0 < P.width) (hq : 0 < Q.width)
include h hne hp hq

lemma Fold.size (hx : A.Fold P Q X x) :
    (A.delta 1 P Q).size x = ZRank.lead 1 X.mass := by
  obtain ⟨_,_,_,_,hf,hg,rfl,hx⟩ := hx
  have hs := h.kernel_size (lens G).band hne hp hq (hf.knee hg)
  have hr := A.zRep_delta 1 P Q
  rw [hr.size hx,ZRank.cls_eq_lead_iff (hr.bdd_size hx)]
  simpa using! hs

lemma Fold.mono (hx : A.Fold P Q X x) (hy : A.Fold P Q F y)
    (hle : X ≤ F) : x ≤ y := by
  obtain ⟨_,_,_,_,hf,hg,rfl,hx⟩ := hx
  obtain ⟨_,_,_,_,hf',hg',rfl,hy⟩ := hy
  have hs := h.kernel_gap (lens G).band hne hp hq (hf.knee hg) (hf'.knee hg')
    (by simp [tsub_eq_zero_of_le hle])
  rw [← Cut.gap_eq_zero,hx.gap hy,ZRank.cls_eq_zero_iff (hx.bdd_gap hy)]
  simpa using hs

lemma Fold.uniq (hx : A.Fold P Q X x) (hy : A.Fold P Q X y) : x = y :=
  le_antisymm (hx.mono h hne hp hq hy le_rfl) (hy.mono h hne hp hq hx le_rfl)

lemma Seams.rk_delta : (A.delta 1 P Q).rk = ZRank.lead 1 (P.width + Q.width) := by
  have hs := h.band_size (lens G).band hne hp hq
  have hr := A.zRep_delta 1 P Q
  rw [hr.rk,ZRank.cls_eq_lead_iff hr.bdd_rk]
  have hr' (i) : (A.bandObj P Q i).rk =
      (A.box P Q).size (A.tri P Q ((lens G).f i)) := by
    rw [Ivl.rk, A.hi_bandObj]
    rfl
  simpa [hr'] using hs

end

variable (k) (P Q)

lemma has_deltaSlot (A : Slots G ι S) (k : ℕ) (P Q X) :
    (A.delta k P Q).Has (A.deltaSlot k P Q X) :=
  ⟨le_inf (A.delta k P Q).le
    (show ((A.box P Q).lo).map (zStd k) ≤ _ from
      Cut.map_mono _ (A.has_slotIn P (A.obj Q) X).1),
    inf_le_left⟩

lemma MDS.deltaSlot_zero (h : A.MDS) :
    A.deltaSlot k P Q 0 = (A.delta k P Q).lo := by
  rw [deltaSlot,h.slotIn_zero]
  exact inf_of_le_right (A.delta k P Q).le

lemma MDS.deltaSlot_mono (h : A.MDS) : Monotone (A.deltaSlot k P Q) :=
  fun _ _ hle => inf_le_inf le_rfl (Cut.map_mono _ (h.slotIn_mono _ _ hle))

lemma MDS.zRep_deltaSlot (h : A.MDS) (X) :
    (A.deltaSlot k P Q X).ZRep (fun i => A.kernel P Q ((lens G).f i) X 0) := by
  simp only [deltaSlot,kernel,Q.cut_zero,h.slotIn_eq]
  exact (A.zRep_hi_delta k P Q).inf (.std ..)

variable {P Q}

lemma MDS.fold_deltaSlot (h : A.MDS) (hq : 0 < Q.width) (hx : X.mass < P.width) :
    A.Fold P Q X (A.deltaSlot 1 P Q X) :=
  ⟨_,_,_,_,HalfKnee.const hx,HalfKnee.zero hq,(add_zero X).symm,h.zRep_deltaSlot ..⟩

lemma MDS.fold_tab (h : A.MDS) (hq : 0 < Q.width)
    (hf : F.mass = Q.width) (hx : X.mass < P.width) :
    A.Fold P Q (X + F)
      ((A.delta 1 P Q).hi ⊓ (A.obj P).ampSub (A.zTab 1 Q F) (A.slot P X)) := by
  refine ⟨_,_,_,_,HalfKnee.const hx,HalfKnee.trimmed hq hf,rfl,?_⟩
  refine ((A.zRep_hi_delta ..).inf ((A.zRep_zTab ..).ampSub ..)).congr ?_
  exact .of_forall fun i => congrArg (A.tri P Q ((lens G).f i) ⊓ ·) (h.slotIn_eq P (A.tab Q F i) X)

lemma Seams.size_deltaSlot (h : A.Seams) (hne : P.wire ≠ Q.wire) (hq : 0 < Q.width)
    (hx : X.mass < P.width) :
    (A.delta 1 P Q).size (A.deltaSlot 1 P Q X) = ZRank.lead 1 X.mass :=
  (h.mds.fold_deltaSlot hq hx).size h hne ((MP.mass_nonneg X).trans_lt hx) hq

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
