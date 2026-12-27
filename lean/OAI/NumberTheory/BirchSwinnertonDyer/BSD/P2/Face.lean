module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.KernelDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient

/-!
# Saturated slot (face), radial maps
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2
open H SharedCat
variable {A : Arith}

namespace H
variable {X Y Z : A.C} {s : Cut X} {t : Cut Y} {u : Cut Z} {f : X ⟶ Y} {g : Y ⟶ Z}

theorem Rational.bundle_face (hs : Rational s) : Bundle (face s) :=
  hs.saturated.bundle

theorem Rational.mass_face (hs : Rational s) :
    mass (face s) = mass X - size s := by
  rw [face, mass_quot, ← size_liftCut, hs.liftCut_sat]

theorem deg_face [Neutral X] (s : Cut X) :
    deg (face s) = -cutDeg s := by rw [face, deg_quot, deg_eq_zero, zero_sub]; rfl

theorem Rational.pull_faceπ_bot (hs : Rational s) :
    pullCut (faceπ s) ⊥ = s := (pullCut_proj_bot _).trans hs.liftCut_sat

theorem Rational.size_push_faceπ (hs : Rational s) (r : Cut X) :
    size (pushCut (faceπ s) r) = dirDist r s := by
  rw [size_pushCut, hs.pull_faceπ_bot]; rfl

theorem Rational.push_sat_le_sat (ht : Rational t) (h : pushCut f s ≤ t) :
    (sat s).push f ≤ sat t := by
  rw [ht.le_sat_iff, liftCut_push]; exact (pushCut_mono f (liftCut_sat_le s)).trans h

private theorem faceMap_eq_quotMap (ht : Rational t) (h : pushCut f s ≤ t) :
    faceMap f s t = Subobject.quotMap f (ht.push_sat_le_sat h) :=
  faceMap_eq f (Subobject.proj_quotMap f _)

@[reassoc] theorem faceπ_faceMap (ht : Rational t) (h : pushCut f s ≤ t) :
    faceπ s ≫ faceMap f s t = f ≫ faceπ t := by
  rw [faceMap_eq_quotMap ht h]; exact Subobject.proj_quotMap _ _

theorem mono_faceMap (ht : Rational t) (h : pullCut f t = s) : Mono (faceMap f s t) := by
  rw [faceMap_eq_quotMap ht (pushCut_le_iff.mpr h.ge), Subobject.mono_quotMap_iff,
    ← ht.sat_pull, h]

theorem iso_generic_faceMap (ht : Rational t) (h : pullCut f t = s)
    (mass_le : mass (face t) ≤ mass (face s)) : IsIso (A.η.map (faceMap f s t)) := by
  have := mono_faceMap ht h
  exact isIso_of_mono_of_len_le _ mass_le

theorem epi_faceMap (ht : Rational t) (h : pushCut f s ≤ t) [Epi f] : Epi (faceMap f s t) := by
  rw [faceMap_eq_quotMap ht h]; infer_instance

theorem faceMap_comp (ht : Rational t) (hu : Rational u) (hf : pushCut f s ≤ t)
    (hg : pushCut g t ≤ u) :
    faceMap (f ≫ g) s u = faceMap f s t ≫ faceMap g t u := by
  apply faceMap_eq
  rw [faceπ_faceMap_assoc ht hf, faceπ_faceMap hu hg, Category.assoc]

@[simp] theorem faceMap_id (s : Cut X) : faceMap (𝟙 X) s s = 𝟙 _ :=
  faceMap_eq _ (by simp)

end H

namespace Tape
variable (T : Tape A) [T.Base] {w v u : ℝ} {P Q : Pole}

theorem mass_face_cut (w : ℝ) (hQ : 0 ≤ Q) :
    mass (face (T.cut w Q)) = min w⁺ Q.width := by
  rw [(T.rational_cut _ hQ).mass_face, T.mass_obj, T.size_cut _ hQ, posPart_def, posPart_def]
  have h := Pole.width_nonneg hQ
  rcases le_total Q.width w with hw|hw
  · rw [sup_eq_left.mpr (h.trans hw), sup_eq_left.mpr (sub_nonneg.mpr hw), min_eq_right hw]
    abel
  · rw [sup_eq_right.mpr (sub_nonpos.mpr hw), min_eq_left (sup_le hw h), sub_zero]

theorem mass_face_cut_of_le (hQ : 0 ≤ Q) (hw : Q.width ≤ w) :
    mass (face (T.cut w Q)) = Q.width := by
  rw [T.mass_face_cut w hQ, min_eq_right (hw.trans (le_posPart _))]

/-- Change of width on a face. For `P.Drop w v`. -/
def inclFace (w v : ℝ) (P Q : Pole) : face (T.cut w Q) ⟶ face (T.cut v Q) :=
  faceMap (T.incl w v P) _ _

@[reassoc] theorem faceπ_inclFace (h : P.Drop w v) (hQ : 0 ≤ Q) :
    faceπ _ ≫ T.inclFace w v P Q = T.incl w v P ≫ faceπ _ :=
  faceπ_faceMap (T.rational_cut _ hQ) (T.push_incl_cut_le h hQ)

theorem mono_inclFace (h : P.Drop w v) (hQ : 0 ≤ Q) (disj : P ⊓ Q = 0) :
    Mono (T.inclFace w v P Q) :=
  mono_faceMap (T.rational_cut _ hQ) (by exact T.pull_incl_cut_disjoint h hQ disj)

theorem iso_generic_inclFace (h : P.Drop w v) (hQ : 0 ≤ Q) (disj : P ⊓ Q = 0)
    (hw : Q.width ≤ w) : IsIso (A.η.map (T.inclFace w v P Q)) := by
  apply iso_generic_faceMap (T.rational_cut _ hQ) (T.pull_incl_cut_disjoint h hQ disj)
  rw [T.mass_face_cut_of_le hQ hw, T.mass_face_cut_of_le hQ (hw.trans h.le)]

theorem inclFace_comp {P' : Pole} (h : P.Drop w v) (k : P'.Drop v u) (hQ : 0 ≤ Q) :
    T.inclFace w v P Q ≫ T.inclFace v u P' Q = T.inclFace w u (P + P') Q := by
  unfold inclFace
  rw [← faceMap_comp (T.rational_cut v hQ) (T.rational_cut u hQ)
    (T.push_incl_cut_le h hQ) (T.push_incl_cut_le k hQ), T.incl_comp h k]

@[simp] theorem inclFace_zero (w : ℝ) (Q : Pole) : T.inclFace w w 0 Q = 𝟙 _ := by
  rw [inclFace, T.incl_zero, faceMap_id]

variable (p : Nat.Primes)

/-- Radial map on the face. For `w ≤ v`. -/
def radial (w v : ℝ) (Q : Pole) : face (T.cut w Q) ⟶ face (T.cut v Q) :=
  faceMap (T.radix p w v) _ _

@[reassoc] theorem faceπ_radial (h : w ≤ v) (hQ : 0 ≤ Q) :
    faceπ _ ≫ T.radial p w v Q = T.radix p w v ≫ faceπ _ :=
  T.faceπ_inclFace (Pole.radix_drop p h) hQ

theorem mono_radial (h : w ≤ v) (hQ : 0 ≤ Q) (aQ : Q.IsAnchor) : Mono (T.radial p w v Q) :=
  T.mono_inclFace (Pole.radix_drop p h) hQ ((Pole.radix_drop p h).inf_anchor hQ aQ)

theorem iso_generic_radial (h : w ≤ v) (hQ : 0 ≤ Q) (aQ : Q.IsAnchor) (hw : Q.width ≤ w) :
    IsIso (A.η.map (T.radial p w v Q)) :=
  T.iso_generic_inclFace (Pole.radix_drop p h) hQ ((Pole.radix_drop p h).inf_anchor hQ aQ) hw

theorem radial_comp (h : w ≤ v) (k : v ≤ u) (hQ : 0 ≤ Q) :
    T.radial p w v Q ≫ T.radial p v u Q = T.radial p w u Q := by
  rw [← cancel_epi (faceπ _), T.faceπ_radial_assoc p h hQ, T.faceπ_radial p k hQ,
    T.faceπ_radial p (h.trans k) hQ, ← Category.assoc, T.radix_comp p h k]

@[simp] theorem radial_self (w : ℝ) (Q : Pole) : T.radial p w w Q = 𝟙 _ := by
  rw [radial, T.radix_self, faceMap_id]

end Tape
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
