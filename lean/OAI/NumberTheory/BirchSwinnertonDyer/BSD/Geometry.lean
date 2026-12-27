module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rings
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Volume
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Flexible

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Boxes as lattices

Inclusion arrows and the rectangular lattice diagram.
-/

namespace BSD.Probe.Stone.Privacy
open P3.Vol RAb

variable {P : Probe.{0}} {B : P.Stone} {q S T : B.Privacy}

lemma RRead.mono {U : P.C} {x : B.RL U} (hx : S.RRead x) (h : S ≤ T) : T.RRead x :=
  fun _ _ k => hx _ _ (k.anti h)

@[gcongr]
lemma RGroup_mono (h : S ≤ T) : S.RGroup q ≤ T.RGroup q := by
  rw [← Subobject.part_le_iff]
  intro U x
  rw [RGroup_apply,RGroup_apply]
  exact fun k => k.mono (by rintro _ _ ⟨w,a,b⟩; exact ⟨w,a.mono h,b⟩)

lemma incl_natural (q : B.Privacy) (h : S ≤ T) :
    Subobject.ofLE _ _ (group_mono h) ≫ T.incl q =
      S.incl q ≫ Subobject.ofLE _ _ (RGroup_mono h) := by
  rw [← cancel_mono (T.RGroup q).arrow]
  simp

variable [P.Saturated]

def archMap (h : S ≤ T) (e : q ≤ S) : S.arch e ⟶ T.arch (e.trans h) :=
  Ban.homOf (Subobject.ofLE _ _ (RGroup_mono h))

lemma archMap_hom (h : S ≤ T) (e : q ≤ S) :
    (archMap h e).hom = Subobject.ofLE _ _ (RGroup_mono h) := rfl

lemma archMap_ball (h : S ≤ T) (e : q ≤ S) (r : ℝ) :
    ((T.arch (e.trans h)).ball r).preimage (archMap h e).hom = (S.arch e).ball r := by
  rw [arch_ball, arch_ball, archMap_hom]
  change (q.Rball r).preimage (Subobject.ofLE _ _ (RGroup_mono h) ≫ (T.RGroup q).arrow) = _
  rw [Subobject.ofLE_arrow]

lemma archMap_ocost (h : S ≤ T) (e : q ≤ S) : ocost (archMap h e) 0 = 0 := by
  rw [Ban.ocost_eq_zero_iff, Real.exp_zero, Part.image_le_iff_le_preimage, archMap_ball]

variable {s t : ℝ} (h : S ≤ T) (e : q ≤ S) (hs : S.Quantized q s) (ht : T.Quantized q t)

def latticeMap : S.lattice e hs ⟶ T.lattice (e.trans h) ht :=
  Lat.ofDisc _ _ (archMap h e) (Subobject.ofLE _ _ (group_mono h)) (incl_natural q h)

lemma latticeMap_arch : (latticeMap h e hs ht).arch = archMap h e := rfl

lemma latticeMap_integral : (latticeMap h e hs ht).Integral :=
  Lat.integral_ofDisc ..

lemma latticeMap_disc :
    (latticeMap h e hs ht).disc (latticeMap_integral ..) =
      Subobject.ofLE _ _ (group_mono h) :=
  Lat.ofDisc_disc ..

lemma latticeMap_id : latticeMap le_rfl e hs hs = 𝟙 _ :=
  Lat.hom_ext (Ban.hom_ext (Subobject.ofLE_refl _))

lemma latticeMap_comp {u} {U : B.Privacy} (k : T ≤ U) (hu : U.Quantized q u) :
    latticeMap h e hs ht ≫ latticeMap k (e.trans h) ht hu = latticeMap (h.trans k) e hs hu :=
  Lat.hom_ext (Ban.hom_ext (Subobject.ofLE_comp_ofLE _ _ _ (RGroup_mono h) (RGroup_mono k)))

end BSD.Probe.Stone.Privacy

namespace BSD.P2.Realization

open Box Probe.Stone P3 P3.Vol

variable (R : Realization)

instance : Positive R.ref := ⟨by simpa using R.b_pos⟩

lemma vol_volume (D : R.Rect) : R.vol D = D.volume := by simp [vol,volume,ratio]

@[instance_reducible]
def VDiagram : R.Rect ⥤ Lat R.sat where
  obj := R.V
  map {D E} f := Privacy.latticeMap (R.field_mono f.le) (R.q_le_field D)
    (R.rect_quantized D) (R.rect_quantized E)
  map_id _ := Privacy.latticeMap_id ..
  map_comp f g := (Privacy.latticeMap_comp (R.field_mono f.le) _ _ _ (R.field_mono g.le) _).symm

variable {D E F : R.Rect}

lemma VDiagram_obj (D : R.Rect) : R.VDiagram.obj D = R.V D := rfl

lemma VDiagram_integral (f : D ⟶ E) : (R.VDiagram.map f).Integral :=
  Privacy.latticeMap_integral ..

lemma VDiagram_disc (f : D ⟶ E) :
    (R.VDiagram.map f).disc (R.VDiagram_integral f) = (R.labelDiagram EW.Z).map f :=
  Privacy.latticeMap_disc ..

lemma VDiagram_arch (f : D ⟶ E) :
    (R.VDiagram.map f).arch.hom = Subobject.ofLE _ _ (Privacy.RGroup_mono (R.field_mono f.le)) := rfl

lemma VDiagram_ocost (f : D ⟶ E) : ocost (R.VDiagram.map f).arch 0 = 0 :=
  Privacy.archMap_ocost (R.field_mono f.le) _

lemma VDiagram_tame (f : D ⟶ E) : (R.VDiagram.map f).IsTame :=
  Lat.Hom.IsTame.of_integral (Tame.of_ocost_zero (R.VDiagram_ocost f))
    (R.VDiagram_integral f)

/-- Core splitting conclusions. -/
structure RectSplit : Prop where
  binaryV : Binary R.VDiagram
  binaryLabel (M : ModuleCat ℤ) : Binary (R.labelDiagram M)
  proj_disc {i D E F} (h : Split i D E F) :
    letI := binaryV
    letI := binaryLabel EW.Z
    Lat.HasDisc _ _ (h.proj R.VDiagram).arch (h.proj (R.labelDiagram EW.Z))
  proj_cost {i D E F} (h : Split i D E F) (t : ℝ) :
    letI := binaryV
    ocost (h.proj R.VDiagram).arch t ≤
      ENNReal.ofReal (E.volume * Real.log (1 + Real.exp (-t)))
  proj_tame {i D E F} (h : Split i D E F) :
    letI := binaryV
    (h.proj R.VDiagram).IsTame

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
