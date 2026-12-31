module

public import OAI.NumberTheory.Langlands.DG.Db.IntegerShows
public import OAI.NumberTheory.Langlands.Cuts.PanelProbe
import OAI.NumberTheory.Langlands.StableFF
import OAI.NumberTheory.Langlands.TriCat.StableImage
import OAI.NumberTheory.Langlands.Cuts.HeartGeneration
import OAI.NumberTheory.Langlands.Cuts.IntegralEuler
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Projectives and orthogonally split prices

Criterion for equivalence without a split assumption, via effaceability.
Criterion for an equivalence with an orthogonally split target, without
checking effaceability separately.

In a measured heart where all objects are projective we get an
orthogonally split Db. In general, projective modules are projective
detectors: maps out of them are detected on H.
-/

public section

namespace OAI.NumberTheory.Langlands.DG.Db

open CategoryTheory Limits
open scoped Ac

variable [Law] {A : Ac.{0}} [QLinear A] [Abel A]

section

variable {D : DGCat.{0}} [Stable D]

lemma equiv_realize {P : Cuts D.triCat} {p} {f : AF A (P.heart p)}
    (w : f.IsEquiv) (h : Effaces (D := D) (Cuts.into f))
    {F : Enh (Db A) D} (e : up A ⋙ F.h = Cuts.into f) :
    F.h.IsEquivalence := by
  obtain ⟨full, faithful⟩ := ff_realize w.full w.faithful h e
  let s := TriCat.Exact.stable_essImage F.exact
  refine ⟨faithful,full,⟨P.heart_induction p ?_ (fun _ _ t => (s.susp t).symm)
    (fun _ _ _ _ u => s.mid u.ext)⟩⟩
  intro X
  obtain ⟨Y,⟨i⟩⟩ := w.essSurj X
  exact ⟨(up A).obj Y, ⟨(eqToIso e).app Y ≪≫ i.unheart⟩⟩

omit [Law] [QLinear A] in
lemma effaces_split {P : Price D.triCat} (s : P.OrthoSplit)
    {p} (f : AF A (P.heart p)) : Effaces (D := D) (Cuts.into f) := by
  intro n hn X Y k
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  exact ⟨X,aid X,(by intro x; exact ⟨x,by simp⟩),
    s (f X).2.2 (P.high_mono ((P.high_shift_int n).mpr (f Y).2.1) (by linarith)) _⟩

lemma equiv_split {P : Price D.triCat} (s : P.OrthoSplit)
    {p} {f : AF A (P.heart p)} (w : f.IsEquiv)
    {F : Enh (Db A) D} (e : up A ⋙ F.h = Cuts.into f) :
    F.h.IsEquivalence :=
  equiv_realize w (effaces_split s f) e

lemma port_realize [Measured A] {P : Cuts D.triCat} {p} {f : AF A (P.heart p)}
    (full : f.Full) (faithful : f.Faithful)
    {F : Enh (Db A) D} (e : up A ⋙ F.h = Cuts.into f) :
    (price A).PortLink (-1/2) P p F.h := by
  let t := tExact_realize e
  refine ⟨t.exact,t.band,fun _ => t.high1,fun _ => t.low,?_⟩
  intro X Y x y
  obtain ⟨X',⟨i⟩⟩ := lifts_unit (A := A) ⟨X,x⟩
  obtain ⟨Y',⟨j⟩⟩ := lifts_unit (A := A) ⟨Y,y⟩
  apply (bijHom_iso F.h i j).mp
  have b : BijHom (up A ⋙ F.h) X' Y' := by
    rw [e]
    exact ⟨fun _ _ z => faithful z, fun z => full (X := X') (Y := Y') z⟩
  have a : Function.Bijective ((up A).map (X := X') (Y := Y')) :=
    ⟨fun _ _ z => (seed A).faithful z, fun z => (seed A).full (X := X') (Y := Y') z⟩
  exact (a.of_comp_iff F.h.map).mp b

end

/-- Every epi onto X splits. -/
@[expose] def Lifts (X : A) : Prop :=
  ∀ (Y : A) (p : Mor Y X), p.Epic → ∃ s, s ≫ₐ p = aid X

lemma positive_zero {X Y : A} (h : Lifts X) (n : ℤ) (hn : 0 < n)
    (k : (up A).obj X ⟶ (Db A).triCat.shift ((up A).obj Y) n) : k = 0 := by
  obtain ⟨T,p,e,z⟩ := effaces A n hn X Y k
  obtain ⟨s,t⟩ := h T p e
  have st : (up A).map s.cat ≫ (up A).map p.cat = 𝟙 _ := by
    rw [← (up A).map_comp, show s.cat ≫ p.cat = 𝟙 _ from t, (up A).map_id]
  rw [← Category.id_comp k, ← st, Category.assoc,z,comp_zero]

variable [Measured A]

theorem split (h : ∀ X : A, Lifts X) : (price A).OrthoSplit :=
  (priced A).split fun n hn X _ => positive_zero (h X) n hn

theorem projective {X : A} (h : Lifts X) :
    (price A).ProjectiveDetector (-1/2) (unit A X) := by
  intro Y y
  refine (price A).by_high (R := fun Z => ∀ f : (up A).obj X ⟶ Z, f = 0)
    (-1/2) 1 ?_ (fun _ z _ => z.eq_of_tgt _ _) ?_ (by simpa using y)
  · intro n hn Z T e f
    obtain ⟨W,⟨i⟩⟩ := lifts_unit Z
    let d := (TriCat.shift_iso (C := (Db A).triCat) i n).some ≪≫ e
    rw [← cancel_mono d.inv, zero_comp]
    exact positive_zero h n (by omega) _
  · intro p B Y C t b c f
    obtain ⟨_,_,w⟩ := t.ext
    exact w.lift_zero b (c _)

end OAI.NumberTheory.Langlands.DG.Db
