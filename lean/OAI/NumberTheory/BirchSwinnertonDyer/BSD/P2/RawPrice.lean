module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SlotSh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.IsFrame.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen.LocalLenOf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen.SectionLen

/-!
# Slot prices

Convenient packaging of the numerical RR conclusion, with
accessors on sheaf sections (Γ, including on regular slots).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P2
open SharedCat

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C]
variable {D : Type*} [Category* D] [Abelian D] [LengthInf D]

namespace LocalLen

abbrev gauge (D : Type*) [Category* D] [Abelian D] [LengthInf D] : LocalLen D :=
  finite (LengthInf.std D)

lemma gauge_faithful : (gauge D).Faithful :=
  faithful_finite _ LengthInf.faithful

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

abbrev weigh := finite ((LengthInf.std D).precomp F)

end LocalLen

variable {I P : Type*} [Fintype I] [LinearOrder I]
variable [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [Apart P] [Mass P ℝ] [Controls P] [HasOrdinary P] [RefinesPole P]

structure Priced (X : Sh I (Twist I P Seam) C) (L : LocalLen C) (c : ℝ) : Prop where
  frame : IsFrame 0 0 FrameRule (RΓ X)
  works : L.WorksOn (RΓ X)
  agrees : (L.slotStat (RΓ X)).Agrees Finset.univ [] c

namespace Priced

variable {X : Sh I (Twist I P Seam) C} {L : LocalLen C} {c : ℝ}

theorem of_rectangle
    (hf : IsFrame 0 0 FrameRule (RΓ X))
    (hw : ∀ D : Twist I P Seam, D.Wide → L.ok ((Γ X).obj D))
    (p : I → P) (hp : ∀ i, 0 < mass (p i))
    (he : L.len ((Γ X).obj (Twist.rectangle p)) = c * ∏ i, mass (p i)) :
    Priced X L c := by
  have hw' := hf.worksOn L fun D hd =>
    L.ok.prop_of_iso (Γzero X D).symm (hw D hd)
  exact ⟨hf, hw', hf.agrees_rectangle hw' c p hp ((L.iso (Γzero ..)).trans he)⟩

section
omit [Apart P] [Mass P ℝ] [Controls P] [HasOrdinary P] [RefinesPole P]

-- Keep pricing hypothesis for uniform API.

lemma ok [Apart P] [Mass P ℝ] [Controls P] [HasOrdinary P] [RefinesPole P]
    {X : Sh I (Twist I P Seam) C} {L : LocalLen C} {c : ℝ}
    (h : Priced X L c) (D) : L.ok ((Γ X).obj D) :=
  h.works.ok D

lemma len [Apart P] [Mass P ℝ] [Controls P] [HasOrdinary P] [RefinesPole P]
    {X : Sh I (Twist I P Seam) C} {L : LocalLen C} {c : ℝ} :
    (h : Priced X L c) → (D : Twist I P Seam) →
    L.len ((Γ X).obj D) = (L.slotStat (RΓ X)).betti [] D 0 :=
  fun _ D => L.len_sections _ D

lemma len_of_concentrated [Apart P] [Mass P ℝ] [Controls P] [HasOrdinary P] [RefinesPole P]
    {X : Sh I (Twist I P Seam) C} {L : LocalLen C} {c : ℝ} :
    (h : Priced X L c) → {D : Twist I P Seam} → (hc : Concentrated X D) →
    L.len ((Γ X).obj D) = (L.slotStat (RΓ X)).euler [] D :=
  fun _ {_} hc => L.len_of_concentrated hc

lemma ok_cohom_slot [Apart P] [Mass P ℝ] [Controls P] [HasOrdinary P] [RefinesPole P]
    {X : Sh I (Twist I P Seam) C} {L : LocalLen C} {c : ℝ}
    (h : Priced X L c) {ps : List (Cut (Twist I P Seam))}
    (hr : QSlot.Regular X ps) (D k) :
    L.ok (((RΓ (QSlot X ps)).obj D).homology k) :=
  h.works.ok_cohom_slot hr D k

lemma ok_slot [Apart P] [Mass P ℝ] [Controls P] [HasOrdinary P] [RefinesPole P]
    {X : Sh I (Twist I P Seam) C} {L : LocalLen C} {c : ℝ}
    (h : Priced X L c) {ps : List (Cut (Twist I P Seam))}
    (hr : QSlot.Regular X ps) (D) :
    L.ok ((Γ (QSlot X ps)).obj D) :=
  h.works.ok_slot hr D

lemma len_cohom_slot [Apart P] [Mass P ℝ] [Controls P] [HasOrdinary P] [RefinesPole P]
    {X : Sh I (Twist I P Seam) C} {L : LocalLen C} {c : ℝ} :
    (h : Priced X L c) → {ps : List (Cut (Twist I P Seam))} →
    (hr : QSlot.Regular X ps) → (D : Twist I P Seam) → (k : ℤ) →
    L.len (((RΓ (QSlot X ps)).obj D).homology k) =
    (L.slotStat (RΓ X)).betti ps D k :=
  fun _ {_} hr D k => L.len_cohom_slot hr D k

lemma len_slot [Apart P] [Mass P ℝ] [Controls P] [HasOrdinary P] [RefinesPole P]
    {X : Sh I (Twist I P Seam) C} {L : LocalLen C} {c : ℝ} :
    (h : Priced X L c) → {ps : List (Cut (Twist I P Seam))} →
    (hr : QSlot.Regular X ps) → (D : Twist I P Seam) →
    L.len ((Γ (QSlot X ps)).obj D) =
    (L.slotStat (RΓ X)).betti ps D 0 :=
  fun _ {_} hr D => L.len_sections_slot hr D

lemma len_slot_of_concentrated
    [Apart P] [Mass P ℝ] [Controls P] [HasOrdinary P] [RefinesPole P]
    {X : Sh I (Twist I P Seam) C} {L : LocalLen C} {c : ℝ} :
    (h : Priced X L c) → {ps : List (Cut (Twist I P Seam))} →
    (hr : QSlot.Regular X ps) → {D : Twist I P Seam} → (hc : Concentrated (QSlot X ps) D) →
    L.len ((Γ (QSlot X ps)).obj D) =
    (L.slotStat (RΓ X)).euler ps D :=
  fun _ {_} hr {_} hc => L.len_slot_of_concentrated hr hc

end

variable (h : Priced X L c)
include h
variable {ps : List (Cut (Twist I P Seam))}

lemma len_null {D : Twist I P Seam} (hn : D.Null) :
    L.len ((Γ X).obj D) = c * ∏ i, max (D.width i) 0 :=
  (h.len D).trans <| h.agrees.betti_zero_null (SeamTuple.Null.nullOn hn _)

lemma len_rectangle (p : I → P) (hp : ∀ i, 0 ≤ mass (p i)) :
    L.len ((Γ X).obj (Twist.rectangle p)) = c * ∏ i, mass (p i) := by
  rw [h.len]
  symm
  simpa using (h.agrees.at_null_univ (.rectangle p) (by simpa)).betti.symm

lemma concentrated_iff_slot (hL : L.Faithful) (hr : QSlot.Regular X ps) {D} :
    Concentrated (QSlot X ps) D ↔
      ∀ k : ℤ, 0 < k → (L.slotStat (RΓ X)).betti ps D k = 0 := by
  rw [concentrated_iff, Kle_iff]
  apply forall₂_congr
  intro k _
  rw [← h.len_cohom_slot hr]
  exact ⟨L.zero, hL (h.ok_cohom_slot hr D k)⟩

omit h in
theorem of_weigh {Y : Sh I (Twist I P Seam) D}
    (hy : IsFrame 0 0 FrameRule (RΓ Y))
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (h : Priced X (LocalLen.weigh F) c)
    (e : ∀ D : Twist I P Seam, D.Wide → Nonempty (F.obj ((Γ X).obj D) ≅ (Γ Y).obj D)) :
    Priced Y (LocalLen.gauge D) c := by
  let p : I → P := fun _ => ordinary P (Pole.bandRay 0 1)
  have hp : ∀ i, 0 < mass (p i) := by simp [p]

  refine of_rectangle hy
    (fun D' hd => (LocalLen.gauge D).ok.prop_of_iso (e D' hd).some (h.ok D')) p hp ?_
  have hw : (Twist.rectangle (S := Seam) p).Wide :=
    (Twist.wide_rectangle _).mpr (fun i => (hp i).le)
  exact ((LocalLen.gauge D).iso ((e _ hw).some).symm).trans
    (h.len_rectangle p (fun i => (hp i).le))

omit h

section Weigh

variable {F : C ⥤ D} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable (p : Priced X (LocalLen.weigh F) c)
include p

theorem finite (d) : elen (F.obj ((Γ X).obj d)) ≠ ∞ := p.ok d

theorem finite_slot (hr : QSlot.Regular X ps) (d) :
    elen (F.obj ((Γ (QSlot X ps)).obj d)) ≠ ∞ := p.ok_slot hr d

theorem elen_slot (hr : QSlot.Regular X ps) (d) :
    elen (F.obj ((Γ (QSlot X ps)).obj d)) =
      ENNReal.ofReal (((LocalLen.weigh F).slotStat (RΓ X)).betti ps d 0) := by
  rw [← p.len_slot hr]
  exact (ENNReal.ofReal_toReal (p.finite_slot hr d)).symm

theorem elen (d) :
    elen (F.obj ((Γ X).obj d)) =
      ENNReal.ofReal (((LocalLen.weigh F).slotStat (RΓ X)).betti [] d 0) := by
  rw [← p.len]
  exact (ENNReal.ofReal_toReal (p.finite d)).symm

end Weigh
end Priced
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
