module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FrameSum.FrameFold
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FrameTransport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FrameSum.FrameCompose
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FrameWrap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FrameSum.FrameAxis
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSupports

/-!
# Support of frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

variable {A : Type} [CommRing A] [LinearOrder A] {S : MobilePP A}
variable {s : Set Wire} {κ η : Type} {F F' : FrameSum S κ}

open FrameSum
namespace Supports

private theorem wrapAux {R : Cut S} {I J : Ivl S} (h : Supports s R)
    (hi : Supports s I) (hj : Supports s J) : Supports s (R.wrap I J) := by
  rw [Cut.wrap_eq]
  exact hi.identK.seqK (h.seqK hj.identK)

theorem finset_supK {ι : Type*} {f : ι → Cut S} {t : Finset ι}
    (h : ∀ i ∈ t, Supports s (f i)) :
    Supports s (t.sup f) :=
  fun g hg => (Cut.smul_finset_sup ..).trans
    (Finset.sup_congr rfl fun i hi => h i hi g hg)

theorem frame_reindex (h : Supports s F) (e : η → κ) : Supports s (F.reindex e) :=
  (supports_iff _).mpr ⟨fun i => h.frameInc (e i), fun i => h.frameProj (e i)⟩

theorem frame_comp (h : Supports s F) {G : κ → FrameSum S η}
    (k : ∀ i, Supports s (G i)) :
    Supports s (F.comp G) :=
  (supports_iff _).mpr ⟨fun p => ((k p.1).frameInc p.2).seqK (h.frameInc p.1),
    fun p => (h.frameProj p.1).seqK ((k p.1).frameProj p.2)⟩

theorem frame_axial {e : κ → Key} {v : Finset Key}
    (he : ∀ i, e i ∈ Key.zone s) (hv : ↑v ⊆ Key.zone s) :
    Supports s (axial (S := S) e v) :=
  (supports_iff _).mpr ⟨fun i => Cut.supports_axTo (he i), fun _ => Cut.supports_axFrom hv _⟩

variable [Fintype κ] {J : κ → Ivl S} {X Y : κ → Cut S}

theorem zipK (h : Supports s F) (x : ∀ i, Supports s (X i)) : Supports s (F.zip X) :=
  finset_supK fun i _ => (h.frameInc i).imageK (x i)

theorem zipRelK (h : Supports s F) (h' : Supports s F') (x : ∀ i, Supports s (X i)) :
    Supports s (F.zipRel F' X) :=
  finset_supK fun i _ => ((h.frameInc i).revK.seqK (x i)).seqK (h'.frameInc i)

theorem zipIvlI (h : Supports s F) (j : ∀ i, Supports s (J i)) :
    Supports s (F.zipIvl J) :=
  (Ivl.supports_iff _).mpr ⟨h.zipK fun i => (j i).loK, h.zipK fun i => (j i).hiK⟩

theorem frame_wrap (h : Supports s F) (j : ∀ i, Supports s (J i)) :
    Supports s (F.wrap J) :=
  (supports_iff _).mpr
    ⟨fun i => (h.frameInc i).wrapAux (j i) (h.zipIvlI j),
      fun i => (h.frameProj i).wrapAux (h.zipIvlI j) (j i)⟩

theorem mergeK (x : ∀ i, Supports s (X i)) (y : ∀ i, Supports s (Y i)) :
    Supports s (merge X Y) :=
  finset_supK fun i _ => (x i).revK.seqK (y i)

theorem foldK (h : Supports s F) (x : ∀ i, Supports s (X i)) : Supports s (F.fold X) :=
  mergeK h.frameInc x

theorem frame_ofInc (j : ∀ i, Supports s (J i)) (x : ∀ i, Supports s (X i)) :
    Supports s (ofInc J X) := by
  refine (supports_iff _).mpr ⟨x, fun k => mergeK x fun i => ?_⟩
  by_cases h : i = k
  · subst i; rw [delta_self]; exact (j k).identK
  · rw [delta_ne _ h]; exact (j i).zeroK (j k)

end Supports
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
