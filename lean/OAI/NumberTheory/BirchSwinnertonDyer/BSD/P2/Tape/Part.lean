module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Score
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Good
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Choir.Stage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Face
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Kernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Saturation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ArithBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass

/-!
# Slot laws for echoed profiles
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter MeasureTheory
open scoped Topology

namespace BSD.P2.Tape
open H
variable {A : Arith}

variable [Shifts A] [H.Good A] {T : Tape A} [T.Good] {p q t : Profile} {w v u : ℝ}

namespace Echo
open Choir

variable (hp : T.Echo p)
include hp

private lemma laws : Laws (arrangement T) p :=
  Classical.epsilon_spec (exists_arrangement T) p hp

lemma mass_slot (w) : mass (T.slot w p) = p.mu :=
  hp.laws.rank w

lemma deg_slot_ge (w) : w * p.nu + T.overtone p ≤ deg (T.slot w p) :=
  hp.laws.degree_ge w

lemma deg_slot (hw : 0 ≤ w) : deg (T.slot w p) = w * p.nu + T.overtone p :=
  hp.laws.degree hw

lemma mono_toSlot (w) : Mono (T.toSlot w p) :=
  hp.laws.mono_ι w

lemma mono_slotRadix (r) (h : w ≤ v) : Mono (T.slotRadix r w v p) :=
  hp.laws.mono_φ r h

lemma slotRadix_self (r w) : T.slotRadix r w w p = 𝟙 _ :=
  hp.laws.self r w

@[reassoc] lemma slotRadix_comp (r) (h : w ≤ v) (k : v ≤ u) :
    T.slotRadix r w v p ≫ T.slotRadix r v u p = T.slotRadix r w u p :=
  hp.laws.comp r h k

@[reassoc] lemma slotRadix_comm (r s) {v'} (h : w ≤ v) (k : v ≤ u) (e : v-w = u-v') :
    T.slotRadix r w v p ≫ T.slotRadix s v u p =
      T.slotRadix s w v' p ≫ T.slotRadix r v' u p :=
  hp.laws.commute r s h k e

@[reassoc] lemma toSlot_slotRadix (r) (h : w ≤ v) :
    T.toSlot w p ≫ T.slotRadix r w v p =
      faceMap (T.radix r w v) _ _ ≫ T.toSlot v p :=
  hp.laws.face r h

lemma slotRestrict_self (w) : T.slotRestrict w p p = 𝟙 _ :=
  hp.laws.res_self w

@[reassoc] lemma slotRestrict_comp (hq : T.Echo q) (ht : T.Echo t)
    (le1 : q ≤ᵐ[volume] p) (le2 : t ≤ᵐ[volume] q) (w) :
    T.slotRestrict w p q ≫ T.slotRestrict w q t = T.slotRestrict w p t :=
  hp.laws.res_comp hq ht le1 le2 w

@[reassoc] lemma slotRestrict_slotRadix (hq : T.Echo q)
    (le : q ≤ᵐ[volume] p) (r) (h : w ≤ v) :
    T.slotRestrict w p q ≫ T.slotRadix r w v q =
      T.slotRadix r w v p ≫ T.slotRestrict v p q :=
  hp.laws.res_φ hq le r h

@[reassoc] lemma toSlot_restrict (hq : T.Echo q) (le : q ≤ᵐ[volume] p) (w) :
    T.toSlot w p ≫ T.slotRestrict w p q =
      faceMap (𝟙 _) _ _ ≫ T.toSlot w q :=
  hp.laws.res_face hq le w

@[reassoc] lemma eval_slotRadix (r) (h : w ≤ v) :
    T.eval w p ≫ T.slotRadix r w v p = T.radix r w v ≫ T.eval v p := by
  rw [eval, Category.assoc, hp.toSlot_slotRadix r h, faceπ_faceMap_assoc (hp.rational _)]
  · rfl
  rw [pushCut_le_iff, T.pull_radix_kernel r h hp.nonneg]

@[reassoc] lemma eval_restrict (hq : T.Echo q) (le : q ≤ᵐ[volume] p) (w) :
    T.eval w p ≫ T.slotRestrict w p q = T.eval w q := by
  rw [eval, Category.assoc, hp.toSlot_restrict hq le, faceπ_faceMap_assoc (hq.rational _)]
  · rw [Category.id_comp]
    rfl
  rw [pushCut_id]
  exact T.kernel_anti_ae _ hq.nonneg hp.nonneg le

lemma pull_eval_bot (w) : pullCut (T.eval w p) ⊥ = T.kernel w p := by
  have := hp.mono_toSlot w
  rw [eval, pullCut_comp, pullCut_bot_of_mono, (hp.rational w).pull_faceπ_bot]

lemma iso_generic_slotRadix (r) (h : w ≤ v) :
    IsIso (A.η.map (T.slotRadix r w v p)) := by
  have := hp.mono_slotRadix r h
  apply SharedCat.isIso_of_mono_of_len_le
  change mass _ ≤ mass _
  rw [hp.mass_slot, hp.mass_slot]

omit [Shifts A] [H.Good A] [T.Good] in
lemma mass_face [T.Base] (hw : p.mu ≤ w) : mass (face (T.kernel w p)) = p.mu :=
  hp.toTuned.mass hw

lemma iso_generic_toSlot (hw : p.mu ≤ w) : IsIso (A.η.map (T.toSlot w p)) := by
  have := hp.mono_toSlot w
  apply SharedCat.isIso_of_mono_of_len_le
  change mass _ ≤ mass _
  rw [hp.mass_face hw, hp.mass_slot]

lemma iso_toSlot (hw : p.mu ≤ w)
    (he : -cutDeg (T.kernel w p) = w * p.nu + T.overtone p) : IsIso (T.toSlot w p) := by
  have := hp.mono_toSlot w
  apply isIso_of_mono_of_deg_le
  · rw [hp.mass_face hw, hp.mass_slot]
  · rw [deg_face, he, hp.deg_slot ((Profile.mu_nonneg hp.nonneg).trans hw)]

lemma tendsto_loss_toSlot :
    Tendsto (fun w => deg (T.slot w p) - deg (face (T.kernel w p))) atTop (𝓝 0) := by
  have h := hp.tendsto.const_sub (T.overtone p)
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with w hw
  rw [hp.deg_slot hw, deg_face]
  abel

end Echo

/-- Kernel cost is exactly affine above mass. (Used for identification
of slot with saturated quotient.) Parameter `e` is the extension of the
affine function to the mass threshold. -/
structure AffineSlot (T : Tape A) (p : Profile) (e : ℝ) : Prop extends T.Tuned p where
  affine {w : ℝ} : p.mu < w → -cutDeg (T.kernel w p) = (w - p.mu) * p.nu + e

namespace AffineSlot

variable {e : ℝ} (hp : T.AffineSlot p e)
include hp

section
omit [Shifts A] [H.Good A] [T.Good]

lemma tendsto :
    Tendsto (fun w => -cutDeg (T.kernel w p) - w * p.nu) atTop (𝓝 (e - p.mu * p.nu)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop p.mu] with w hw
  rw [hp.affine hw]
  ring

lemma echo : T.Echo p where
  toTuned := hp.toTuned
  limit := ⟨_, hp.tendsto⟩

lemma overtone : T.overtone p = e - p.mu * p.nu := hp.tendsto.limUnder_eq

end

lemma iso_toSlot (hw : p.mu < w) : IsIso (T.toSlot w p) :=
  hp.echo.iso_toSlot hw.le (by rw [hp.affine hw, hp.overtone]; ring)

lemma epi_eval (hw : p.mu < w) : Epi (T.eval w p) := by
  have := hp.iso_toSlot hw
  unfold eval
  infer_instance

end AffineSlot

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
