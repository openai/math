module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Parcel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Color
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Alpha
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zone

/-!
# Arch record

Betti projection after effective insertion has arch label given
by the corrected rotation. Proved on each zone of constancy
of the entry.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
open _root_.CategoryTheory CategoryTheory P2 P4 Pin SharedCat

abbrev weightCut (t : ℝ) : Cut ℝ := ⟨max t 0,le_max_right ..⟩

variable {C : Context} (b : Cabin C) (p : Nat.Primes) (n : ℕ) (a : Spokes)
variable (t : ℝ) (A : Primary) (c : ℝ) (i j : A.obj.ι)

abbrev arcOp := WOp.prismRow A (b.axis a.root) c (weightCut t) j

abbrev arcParcel :
    b.Parcel p n a arch t (phrase A c) 1 :=
  ((b.arcOp a t A c j).eval (b.radio p n) (b.notes p a arch t)).relax (by
    simp [arcOp,WOp.prismRow])

abbrev hoop : b.Parcel p n a arch t 1 1 :=
  ((b.insParcel p n a arch t A c i).comp (b.arcParcel p n a t A c j)).relax
    (add_zero _).le

abbrev arcLocal (D : Sheet C) :
    (D.music a (phrase A c) p n).band arch ⟶ (D.music a 1 p n).band arch :=
  Ribbon.freezeLocal p n (Ribbon.betaRow C (D.ribbon a) A c j)

section
variable {b a} {D : Sheet C} (h : b.Covers D a)

lemma Covers.arcRelay (k l : ℝ) :
    h.Relay h (phrase A c) 1 p n l l (dialB arch k l).cap (dialB arch k l).cap
      (arcLocal p n a A c j D) (b.arcOp a (l-k) A c j) :=
  h.relay_betaRow p n l A c j _

include h in
lemma Covers.arc_admits :
    (b.arcOp a t A c j).Admits (b.radio p n) (b.notes p a arch t) := by
  rw [← sub_zero t]
  exact (h.arcRelay p n A c j 0 t).performs.admits

lemma Covers.recorded_arc :
    h.Recorded (fun t => post (b.arcParcel p n a t A c j)) (arcLocal p n a A c j D) where
  fits := by
    rw [Wide.Band.Hom.fits_one_iff]
    intro k
    exact (h.arcRelay p n A c j k k).start
  played k l := (h.arcRelay p n A c j k l).performs.says_eval

lemma Covers.recorded_hoop :
    h.Recorded (fun t => post (b.hoop p n a t A c i j))
      ((h.chime A c p n i).localMap arch ≫ arcLocal p n a A c j D) := by
  simp only [hoop,post_comp]
  exact (h.recorded_chime A c i).comp (h.recorded_arc p n A c j)
end

variable (U : Zones arch)

private abbrev pinZone : WZone b.I :=
  .pin (b.axis a.root) arch (part arch U t)

private lemma pin_wf : (b.pinZone a t U).WFAt p :=
  ⟨(by intro h; cases h), weightCut t, part_le arch U t⟩

private lemma pin_res :
    (b.radio p n).Restr ((b.pinZone a t U).scuts p) (b.soloNotes p a arch t U) :=
  (b.radio p n).restr (by
    rw [pinZone,WZone.scuts_pin,← patch_ord]
    intro _ h
    obtain rfl := List.mem_singleton.mp h
    exact List.mem_cons_self)

private lemma pin_fits :
    (b.pinZone a t U).Fits (.pin (b.axis a.root) arch (weightCut t)) :=
  WZone.fits_of_le (WZone.Under.pin (part_le arch U t))

open Classical in
private lemma pin_loc (g : b.I → GQ) (hg : (b.pinZone a t U).Labels g) :
    (g (b.axis a.root)) • PlaceOver.origin arch ∈ U := by
  by_contra h
  change 0 < max t 0 * Pole.sector arch U (PlaceOver.lab (g _ • PlaceOver.origin arch)) at hg
  simp [Pole.sector_lab,h] at hg

private lemma ins_shows :
    (b.radio p n).Shows (b.pinZone a t U).Fits
      (b.insParcel p n a arch t A c i)
      ((Keys.colOp A (b.axis a.root) c i).testMat p n) := by
  have s := Keys.single_col A (b.axis a.root) c i
  have r := Keys.ready_col (b.radio p n) A (b.axis a.root) c i
  erw [insParcel,ins,Keys.col,Sat.relax_qslot,(s.admits_glob r).qslot_eval]
  exact ((s.admits_glob r).shows (s.fits WZone.fits_glob)).relax _

private abbrev hoopMat (g : b.I → GQ) :=
  (b.arcOp a t A c j).testMat p n g *
    (Keys.colOp A (b.axis a.root) c i).testMat p n g

private lemma hoop_shows {D} (h : b.Covers D a) :
    (b.radio p n).Shows (b.pinZone a t U).Fits
      (b.hoop p n a t A c i j)
      (b.hoopMat p n a t A c i j) := by
  have s : (b.arcOp a t A c j).Single (.pin (b.axis a.root) arch (weightCut t)) :=
    WOp.single_bettiPost _ _ _ _ _ _
  have s' : (b.radio p n).Shows (b.pinZone a t U).Fits (b.arcParcel p n a t A c j)
      ((b.arcOp a t A c j).testMat p n) :=
    ((h.arc_admits p n t A c j).shows (s.fits (b.pin_fits a t U))).relax _
  exact ((b.ins_shows p n a t A c i U).comp s').relax _

abbrev auric (s : rainbow) :=
  Frost.column A.obj p n i ≫ alpha A.obj p n s ≫ Frost.row A.obj p n j

private lemma hoop_entry (g) :
    b.hoopMat p n a t A c i j g () () =
      entry (unit₀ p n) (auric p n A i j (g (b.axis a.root) • PlaceOver.origin arch)) := by
  have eq : (Keys.colOp A (b.axis a.root) c i).testMat p n g = Coord.col _ i :=
    Coord.map_col (PadicInt.toZModPow _) _
  rw [auric,alpha_rc,sector_origin,hoopMat,eq]
  simp [Matrix.mul_apply,Coord.col_apply,arcOp,WOp.testMat,WOp.mat_prismRow,red]

lemma Covers.hoop_unison {D} (h : b.Covers D a)
    (d : ℕ) (e : ∀ s ∈ U, auric p n A i j s = d • 𝟙 _) :
    Unison U (post (b.hoop p n a t A c i j)) (d • 𝟙 _) := by
  rw [← post_id, ← post_nsmul]
  apply post_unison
  have ok := (b.radio p n).accurate_zone (b.pin_wf p a t U) (b.pin_res p n a t U)
  refine ok.eq ((b.hoop_shows p n a t A c i j U h).descend (b.restrict_patch p n a arch t U))
    ((Sense.Shows.id.nsmul d).descend (b.restrict_patch p n a arch t U)) ?_
  intro g hg
  ext ⟨⟩ ⟨⟩
  rw [hoop_entry,e _ (b.pin_loc a t U g hg), map_nsmul,entry_id]
  simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
