module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.ColumnDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Pivot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ComplexCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Quotient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Precision.Lattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl.Apply


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ
open _root_.CategoryTheory CategoryTheory Limits Vol Jensen Precision

variable {S : Probe} [S.Saturated] (i : Index) (B : Disk)
  {X : Entire (Ban ℂ S)} {f : X ⟶ X} {W : Ban ℝ S}

lemma tame_complex_ι (K : W.Space) : Tame K.ι.complex :=
  Tame.of_ocost_zero (show ocost K.ι.complex 0 = 0 from (Ban.ocost_complex_zero_iff ..).mpr K.ocost_ι)

variable (hn : NSeries (f - 𝟙 X)) (hu : ∃ z, ld f z ≠ ⊥)
  (hW : W.Finite) (h : Entire.of W.complex ⟶ X)
include hn hu hW

/-- The real kernel gives exactly the kernel on real constants,
for every precision ultrafilter. -/
theorem asSub_colKer :
    asSub i (colKer f h B) =
      kernelSubobject (asOfRe i W ≫ const i B (Entire.of W.complex) ≫
        (O i B).map h ≫ cokernel.π ((O i B).map f)) := by
  exact (show Impl.Main f from ⟨hn, hu⟩).kernel_asSub i B hW h

/-- All germs in the complexified real kernel are sent to the image
of the pivot. -/
theorem colKer_zero :
    (O i B).map (Entire.const (tame_complex_ι (colKer f h B))) ≫
      (O i B).map h ≫ cokernel.π ((O i B).map f) = 0 := by
  exact (show Impl.Main f from ⟨hn, hu⟩).kernel_zero i B hW h _

theorem rank_colKer :
    (colKer f h B).quot.rank ≤ Potential.riesz (ld f) B.set := by
  exact (show Impl.Main f from ⟨hn, hu⟩).kernel_rank B hW h

/-- Continuity for decreasing disks (cf. `colKer_antitone`). -/
theorem colKer_iSup {J : Type*} [Nonempty J] {D : J → Disk}
    (hd : Directed (· ≥ ·) D) (he : (⋂ j, (D j).set) = B.set) :
    colKer f h B = ⨆ j, colKer f h (D j) := by
  exact (show Impl.Main f from ⟨hn, hu⟩).kernel_disks B hW h hd he

theorem colKer_inside :
    colKer f h B = ⨆ D, ⨆ (_ : B.Inside D), colKer f h D := by
  let D (P : Charts B) := P.val.disk
  have hd : Directed (· ≥ ·) D := by
    intro P Q
    obtain ⟨R,h₁,h₂⟩ := exists_ge_ge P Q
    exact ⟨R,Idx.disk_le h₁,Idx.disk_le h₂⟩
  have he : (⋂ P, (D P).set) = B.set := by
    apply Set.Subset.antisymm _ (Set.subset_iInter (fun P =>
      Disk.le_iff_subset.mp P.2.inside.le))
    intro z hz
    rw [Disk.mem]
    refine le_of_forall_gt_imp_ge_of_dense (fun a ha => ?_)
    obtain ⟨P,hp,hc,hr,-⟩ := Idx.exists_near B ha 0
    have hz := Disk.mem.mp (Set.mem_iInter.mp hz ⟨P,hp⟩)
    simpa only [D, hc, hr] using hz
  apply le_antisymm
  · exact (colKer_iSup B hn hu hW h hd he).le.trans
      (iSup_le (fun P => le_iSup₂_of_le (D P) P.2.inside le_rfl))
  · exact iSup₂_le (fun _ g => colKer_antitone f h g.le)

/-- Uniqueness at any precision. -/
theorem colKer_unique {T : W.Space} (e : asSub i T = kernelSubobject (realCol i B f h)) :
    T = colKer f h B :=
  (asSub_injective i) (e.trans (asSub_colKer i B hn hu hW h).symm)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ
