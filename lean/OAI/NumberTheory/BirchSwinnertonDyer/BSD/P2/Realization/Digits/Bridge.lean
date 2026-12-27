module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Snapshot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Viewport.RedGraph
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Red
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Graph
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rings

/-!
# Relating snapshots to graph relations
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD BSD.P3
open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open Probe Probe.RAb P3 P3.Vol P3.Support SharedCat
open scoped ENNReal ERankMetric
attribute [-simp] End.one_def End.mul_def

variable (R : Realization)

open Viewport

variable {R}

theorem snap_eq (m : ℕ) (f : Word R) :
    snap m f = (redGraph (fun _ => R.W) f.asHom m).push (powerMap Bool (mode R m).hom) := by
  have e : spine f ≫ powerMap Bool (R.trans (dvd_zero m)) =
      Adic.mk m f.asHom.Dom ≫ redLeg (fun _ => R.W) f.asHom m ≫
      powerMap Bool (mode R m).hom := by
    apply biproduct.hom_ext
    rintro (_|_) <;> simp
    · erw [redLeg_fst_assoc, Adic.Red.mk_map_assoc, mk_mode]; rfl
    · erw [redLeg_snd_assoc, Adic.Red.mk_map_assoc, mk_mode]; rfl
  rw [snap, disc_eq, redGraph, ← Subobject.image_comp, ← Subobject.image_comp, e,
    Subobject.image_comp_epi]

theorem size_snap_impl (m : ℕ) [NeZero m] (f : Word R) :
    esize (snap m f) = weight m := by
  rw [snap_eq, esize_push_of_mono, redGraph, esize_imageSubobject, erk_of_mono]
  have d : f.asHom.domLat.dim = 1 := R.W_dim
  have h := Lat.elen_red f.asHom.domLat m (Nat.pos_of_ne_zero (NeZero.ne m))
  rw [d, one_mul] at h
  exact h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits
