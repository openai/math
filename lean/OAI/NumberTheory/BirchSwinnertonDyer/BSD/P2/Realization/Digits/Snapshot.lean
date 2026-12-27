module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Hub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.CoeffMod.AdicIso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.LatRel

/-!
# Connecting reduced graphs
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits

open BSD BSD.P3
open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open Probe Probe.RAb P3 P3.Vol P3.Support SharedCat
open scoped ENNReal ERankMetric
attribute [-simp] End.one_def End.mul_def

variable (R : Realization)

def mode (m : ℕ) : Adic.Red m R.W.disc ≅ R.Wmod m :=
  CoeffMod.adicIso (R.label .base) m

@[reassoc]
lemma mk_mode (m : ℕ) : Adic.mk m R.W.disc ≫ (mode R m).hom = R.trans (dvd_zero m) :=
  CoeffMod.mk_adicIso (R.label .base) m

@[reassoc]
lemma restrict_mode {m n : ℕ} (h : m ∣ n) :
    Adic.Red.restrict h R.W.disc ≫ (mode R m).hom =
      (mode R n).hom ≫ R.trans h :=
  CoeffMod.restrict_adicIso (R.label .base) h

variable {R} {m : ℕ}
variable (f : Word R)

/-- Projection to first coordinate (target presented as `Wmod 0`). -/
def spineLeft : f.asHom.Dom ⟶ R.Wmod 0 := f.asHom.left

/-- Second coordinate. -/
def spineRight : f.asHom.Dom ⟶ R.Wmod 0 := f.asHom.right

instance : Mono (spineLeft f) :=
  inferInstanceAs (Mono f.asHom.left)

lemma spinePullback : IsPullback (spineLeft f) (spineRight f)
    (R.wincl ≫ (arch R f).asHom.hom) R.wincl := f.asHom.isPullback

/-- Embed the integral graph. -/
def spine : f.asHom.Dom ⟶ Power (R.Wmod 0) Bool :=
  biproduct.lift (fun | false => spineLeft f | true => spineRight f)

@[reassoc (attr := simp)]
lemma spine_fst : spine f ≫ biproduct.π _ false = spineLeft f := by simp [spine]

@[reassoc (attr := simp)]
lemma spine_snd : spine f ≫ biproduct.π _ true = spineRight f := by simp [spine]

instance : Mono (spine f) := mono_of_mono_fac (spine_fst f)

lemma image_le_disc_iff {X : R.sat.RAb} (g : X ⟶ Power (R.Wmod 0) Bool) :
    imageSubobject g ≤ disc f ↔
      (g ≫ biproduct.π _ false) ≫ R.wincl ≫ (arch R f).asHom.hom =
        (g ≫ biproduct.π _ true) ≫ R.wincl := by
  rw [disc, ← Subobject.push_le_iff_le_pull, ← Subobject.image_comp, image_le_graphRel]
  simp

lemma disc_eq : disc f = imageSubobject (spine f) := by
  apply le_antisymm
  · have h0 : imageSubobject (disc f).arrow = disc f := by
      rw [← Subobject.push_top, Subobject.push_arrow_top]
    rw [← h0]
    have sq := (image_le_disc_iff _ _).mp h0.le
    let l := (spinePullback f).lift _ _ sq
    have k : l ≫ spine f = (disc f).arrow := by
      apply biproduct.hom_ext
      rintro (_|_) <;> simp [l]
    rw [← k, Subobject.image_comp]
    exact Subobject.push_le_image _ _
  · rw [image_le_disc_iff, spine_fst, spine_snd]
    exact (spinePullback f).w

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits
