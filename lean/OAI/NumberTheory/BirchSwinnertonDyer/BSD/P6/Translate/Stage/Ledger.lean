module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Certificate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Partial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceCochain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Fast
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Realize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Face
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.PartialCell
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Generated
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Matrices

/-!
# Telescope in lengths

Given a `Ledger`, i.e. splitting data for the marker cuts of the unit
and Tate words on the spectator axis (all integer indices),
combine with a `Certificate` to deduce the translation law
for spark cohomology lengths on a finite star block, in additive
realization to a complete partial-length abelian category.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate.Stage

open _root_.CategoryTheory CategoryTheory Limits SharedCat Log P2 P4 Depth P3 P3.Vol P3.Stars
open scoped ENNReal
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- Auxiliary splitting data. `T j` are the marked Tate terms,
`U j` the unmarked terms at arch-shifted twist. -/
structure Ledger (X : Stage) where
  d : ℤ → (X.specWX Bgt.spark.u).T
  T : ℤ → X.Specs
  U : ℤ → X.Specs
  rep (j : ℤ) : RepAt (X.specSlot Bgt.spark.u true) (d j) (T j)
  unit (j : ℤ) : RepAt (X.specSlot Bgt.spark.u false) (d j) (vunit _)
  split (j : ℤ) : Nonempty (U j ⊞ vunit _ ≅ U (j - 1) ⊞ T j)

variable {E : Type*} [Category* E] [Abelian E]
section Length

/-! Any additive image of a spectator object has finite length
if so for the unit spectator. -/

open Log.Proj in
private theorem generated_proj {R : Unit → Type*} [∀ i, Ring (R i)]
    {C : Control R} [C.Exact] (x : Log.Proj C) : Generated x (vunit _) := by
  refine Generated.trans (Y := x.ambient)
    ⟨Unit, inferInstance, fun _ => x.inclusion, fun _ => x.projection, by simp⟩ ?_
  let u := vunit (Log.Proj C)
  let pick (j : x.n ()) (_ : Unit) (_ : Unit) := j
  let f (j) : x.ambient ⟶ u :=
    project _ _ (MF.select R (@pick j)) (C.good_select u.size x.size _)
  let g (j) : u ⟶ x.ambient :=
    project _ _ (MF.insert R (@pick j)) (C.good_insert u.size x.size _)
  refine ⟨x.n (), inferInstance, f, g, ?_⟩
  have entry (a b : x.n ()) :
      (Hom.mat (∑ j, f j ≫ g j)) () a b = ∑ j, (Hom.mat (f j ≫ g j)) () a b :=
    map_sum (AddMonoidHom.mk' (fun h : x.ambient ⟶ x.ambient => Hom.mat h () a b)
      (by intros; rw [Hom.mat_add]; rfl)) _ _
  refine Hom.ext ?_
  ext i a b
  rw [entry, Hom.mat_id]
  simp only [Hom.mat_comp,f,g,mat_project]
  have eu : u.e = 1 := rfl
  have ex : x.ambient.e = 1 := rfl
  simp only [eu, ex, MF.one_mul, MF.mul_one, MF.mul_apply, Matrix.mul_apply,
    MF.one_apply, Matrix.one_apply]
  change (∑ j : x.n (), ∑ _ : Unit,
    (if j = a then 1 else 0) * (if j = b then 1 else (0 : R ()))) = _
  simp
  split_ifs <;> first | rfl | exact False.elim (by symm_saturate; contradiction)

variable [PartialLength E]

private theorem finite_of_generated {M N : E} (h : Generated M N) (hN : FinLen N) :
    FinLen M := by
  obtain ⟨ι, _, s, r, e⟩ := h
  have w : FinLen (⨁ fun _ : ι => N) := by
    rw [FinLen, plen_biproduct, ENNReal.sum_ne_top]
    exact fun _ _ => hN
  exact w.retract ⟨biproduct.lift s, biproduct.desc r,
    by rw [biproduct.lift_desc]; exact e⟩

private theorem telescope {X : Stage} (L : X.Ledger)
    (F : X.Specs ⥤ E) [F.Additive] (a b : ℝ≥0∞)
    (ha : ∀ j, plen (F.obj (L.T j)) = a)
    (hb : plen (F.obj (vunit _)) = b) (hb' : b ≠ ∞) :
    a = b := by
  let u (j) := plen (F.obj (L.U j))
  have hb'' : FinLen (F.obj (vunit _)) := hb.trans_ne hb'
  have hu : u 0 ≠ ∞ := finite_of_generated ((generated_proj _).map F) hb''
  have h : (⨅ j, u j) ≠ ∞ := ne_top_of_le_ne_top hu (iInf_le _ 0)
  apply (ENNReal.add_right_inj h).mp
  rw [ENNReal.iInf_add, ENNReal.iInf_add, ← (Equiv.subRight (1:ℤ)).iInf_comp
    (g := fun j => u j + a)]
  refine iInf_congr fun j => ?_
  have := preservesBinaryBiproducts_of_preservesBinaryProducts F
  have e := (F.mapBiprod (L.U j) (vunit _)).symm ≪≫
    F.mapIso (L.split j).some ≪≫ F.mapBiprod _ _
  change u (j - 1) + a = _
  simpa only [plen_biprod, ha, hb] using plen_iso e.symm

end Length

/-! ## Spectator action on cohomology -/

section

variable {D : Type*} [Category* D] [Preadditive D] {s : Finset ℝ}
    (A : D ⥤ Epoch.Short s ⥤ E)
    (F : ∀ x, FaceLimit (A.obj x))

private def induce : D ⥤ Finset ℝ ⥤ E where
  obj x := (F x).diagram
  map f := (F _).map (F _) (A.map f)
  map_id _ := by rw [A.map_id, FaceLimit.map_id]
  map_comp _ _ := by rw [A.map_comp, ← FaceLimit.map_comp]

private theorem induce_additive [A.Additive] : (induce A F).Additive where
  map_add := by
    intros
    simp only [induce, A.map_add, FaceLimit.map_add]

end

/-- The star category's evaluation target. -/
abbrev Hall (X : Stage) := FKar (EntCat (Ban ℝ X.C.R.P.up))

variable {X : Stage}

/-- Recenter a realization. -/
abbrev east (X : Stage) (H : X.Hall ⥤ E) : X.Hall ⥤ E :=
  FKar.map (EntCat.center (1:ℝ) 1) ⋙ H

open Functor

private abbrev focus (c : X.Certificate) (H : X.Hall ⥤ E) :
    X.Specs ⥤ Epoch.Short X.s ⥤ E :=
  c.pair.flip.toFunctor ⋙
    (whiskeringRight ..).obj (PCat.evalEntire _ () ⋙ east X H) ⋙
    (whiskeringLeft ..).obj (X.spark true)

private theorem focus_subdivision (c : X.Certificate) (H : X.Hall ⥤ E) [H.Additive]
    (x : X.Specs) : Subdivision ((focus c H).obj x) :=
  ((X.target.spark_fast12 X.starZone _ _).abs12.map
    (c.pair.right x ⋙ PCat.evalEntire _ () ⋙ east X H)).toSubdivision

private theorem forget_spectator (c : X.Certificate) (i : Bool) :
    Nonempty (X.spark i ⋙ c.pair.right (vunit _) ⋙ PCat.evalEntire _ () ≅
      X.spark i ⋙ PCat.evalEntire _ ()) :=
  ⟨isoWhiskerLeft (X.spark i) c.unit.some⟩

omit [Abelian E] in
private theorem focus_T (c : X.Certificate) (L : X.Ledger) (H : X.Hall ⥤ E) (j : ℤ) :
    Nonempty ((focus c H).obj (L.T j) ≅ X.spark false ⋙ PCat.evalEntire _ () ⋙ H) :=
  ⟨isoWhiskerRight ((c.shift (L.unit j) (L.rep j)).some.symm ≪≫
    (forget_spectator c false).some) H⟩

omit [Abelian E] in
private theorem focus_unit (c : X.Certificate) (H : X.Hall ⥤ E) :
    Nonempty ((focus c H).obj (vunit _) ≅ X.spark true ⋙ PCat.evalEntire _ () ⋙ east X H) :=
  ⟨isoWhiskerRight (forget_spectator c true).some (east X H)⟩

variable [PartialLength E]

/-- The cohomology in degree n, in realization H, has length r. -/
def Bill (X : Stage) (i : Bool) (H : X.Hall ⥤ E) (n : ℤ) (r : ℝ≥0∞) : Prop :=
  ∀ (Y : Epoch.Short X.s ⥤ E),
    (Y ≅ X.spark i ⋙ PCat.evalEntire _ () ⋙ H) →
      ∀ (F : FaceLimit Y), plen (((faceCochain 0 X.s).obj F.diagram).homology n) = r

theorem compare_bills [HasLimitsOfSize.{0,0} E]
    (c : X.Certificate) (L : X.Ledger) (H : X.Hall ⥤ E) [H.Additive]
    {n : ℤ} {a b : ℝ≥0∞}
    (ha : X.Bill false H n a)
    (hb : X.Bill true (east X H) n b) (hb' : b ≠ ∞) :
    a = b := by
  let F (x) := FaceLimit.chosen (.short _ Epoch.horizon_pos) (focus_subdivision c H x)
  have := induce_additive (focus c H) F
  have : (faceCochain (C := E) 0 X.s).Additive := by unfold faceCochain; infer_instance
  exact telescope L (induce (focus c H) F ⋙ faceCochain 0 X.s ⋙
    HomologicalComplex.homologyFunctor _ _ n) _ _
    (fun j => ha _ (focus_T c L H j).some (F _))
    (hb _ (focus_unit c H).some (F _)) hb'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate.Stage
