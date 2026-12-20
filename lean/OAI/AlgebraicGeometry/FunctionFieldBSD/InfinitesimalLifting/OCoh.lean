module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Cup

/-! # Structure sheaf cohomology and functoriality -/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {X Y Z W : Scheme.{0}} {R : Type} [CommRing R]

abbrev OH (X : Scheme.{0}) := X.𝒪.self.H

abbrev org (X : Scheme.{0}) := (X.𝒪.self.ab.single 0).Rsections

def ohOne (X : Scheme.{0}) : X.OH 0 :=
  X.𝒪.self.hZero (1 : X.𝒪.Sections)

abbrev Hom.osc (f : X ⟶ Sp R) := X.𝒪.self.scalar f.spSections

namespace Hom

abbrev oarrow (f : X ⟶ Y) :=
  f.map𝒪.toMod.arrow.single 0

lemma oarrow_id :
    (𝟙 X : X ⟶ X).oarrow = .id _ := by
  unfold oarrow
  rw [map𝒪_id]
  erw [show (RingSh.Map.topId X.𝒪).toMod.arrow = .id _ from
    AbSh.Arrow.ext TopSite.map_id (fun _ => HEq.rfl)]
  simp

lemma oarrow_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).oarrow = f.oarrow.comp g.oarrow := by
  unfold oarrow
  rw [map𝒪_comp]
  erw [show (f.map𝒪.topComp g.map𝒪).toMod.arrow =
    f.map𝒪.toMod.arrow.comp g.map𝒪.toMod.arrow from
    AbSh.Arrow.ext (TopSite.map_comp g.cts f.cts) (fun _ => HEq.rfl)]
  rw [AbSh.Arrow.single_comp]

def opull (f : X ⟶ Y) : Y.org ⟶ₖ X.org := f.oarrow.rg

lemma opull_id : (𝟙 X : X ⟶ X).opull = .id _ := by
  simp [opull, oarrow_id]

lemma opull_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).opull = f.opull.comp g.opull := by
  simp [opull, oarrow_comp, CxSh.Arrow.rg_comp]

lemma opull_linear {f : X ⟶ Y} {g : Y ⟶ Sp R} {h : X ⟶ Sp R} (w : f ≫ g = h) :
    letI := g.osc
    letI := h.osc
    f.opull.Linear R := by
  let := g.osc
  let := h.osc
  have l : f.map𝒪.LiesOver (.id R) g.spSections h.spSections :=
    liesOver_spSections (by rw [w, Sp.map_id, Category.comp_id])
  exact ((f.map𝒪.toMod.semilinear_arrow l).single 0).rg

def pullO (f : X ⟶ Y) (i : ℤ) : Y.OH i →+ X.OH i := f.opull.H i

lemma pullO_id (i : ℤ) : (𝟙 X : X ⟶ X).pullO i = .id _ := by
  simp [pullO, opull_id]

lemma pullO_comp (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℤ) :
    (f ≫ g).pullO i = (f.pullO i).comp (g.pullO i) := by
  simp [pullO, opull_comp]

lemma pullO_smul {f : X ⟶ Y} {g : Y ⟶ Sp R} {h : X ⟶ Sp R}
    (w : f ≫ g = h) {i : ℤ} (r : R) (x : Y.OH i) :
    letI := g.osc
    letI := h.osc
    f.pullO i (r • x) = r • f.pullO i x := by
  let := g.osc
  let := h.osc
  exact (opull_linear w).H_smul r x

lemma pullO_hZero (f : X ⟶ Y) (s : Y.𝒪.Sections) :
    f.pullO 0 (Y.𝒪.self.hZero s) = X.𝒪.self.hZero (f.map𝒪.sections s) :=
  f.map𝒪.toMod.H_hZero s

@[simp] lemma pullO_ohOne (f : X ⟶ Y) :
    f.pullO 0 Y.ohOne = X.ohOne := by
  rw [ohOne,pullO_hZero,map_one,ohOne]

lemma pullO_cup (f : X ⟶ Y) {i j k : ℤ} (e : i+j=k) (x : Y.OH i) (y : Y.OH j) :
    f.pullO k (Y.𝒪.self.cup e x y) =
      X.𝒪.self.cup e (f.pullO i x) (f.pullO j y) :=
  f.map𝒪.toMod.H_cup e x y

lemma pullO_bijective (f : X ⟶ Y) [IsIso f] (i : ℤ) :
    Function.Bijective (f.pullO i) := by
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨(inv f).pullO i, fun x => ?_, fun y => ?_⟩ <;>
    rw [← AddMonoidHom.comp_apply, ← pullO_comp] <;> simp [pullO_id]

lemma opull_qiso (f : X ⟶ Y) [IsIso f] : f.opull.Qiso := f.pullO_bijective

lemma opull_maps (f : X ⟶ Y) :
    Y.𝒪.self.cupPair.rg.Maps X.𝒪.self.cupPair.rg f.opull f.opull f.opull :=
  (Y.𝒪.self.cupPair.mapsArrow_single X.𝒪.self.cupPair
    f.map𝒪.toMod f.map𝒪.toMod f.map𝒪.toMod (fun t x y =>
      (f.map𝒪 t).map_mul y x)).rg

end Hom

def ocross (p : Z ⟶ X) (q : Z ⟶ Y) : X.org.Pairing Y.org Z.org :=
  Z.𝒪.self.cupPair.rg.pre p.opull q.opull

lemma ocross_H (p : Z ⟶ X) (q : Z ⟶ Y)
    {i j k : ℤ} (e : i+j=k) (x : X.OH i) (y : Y.OH j) :
    (ocross p q).H e x y = Z.𝒪.self.cup e (p.pullO i x) (q.pullO j y) := by
  unfold ocross
  rw [Cx.Pairing.pre_H_apply]
  rfl

lemma ocross_bilinear {f : X ⟶ Sp R} {g : Y ⟶ Sp R} {h : Z ⟶ Sp R}
    {p : Z ⟶ X} {q : Z ⟶ Y} (hp : p ≫ f = h) (hq : q ≫ g = h) :
    letI := f.osc
    letI := g.osc
    letI := h.osc
    (ocross p q).Bilinear R := by
  let := f.osc
  let := g.osc
  let := h.osc
  exact (Z.𝒪.self.cupPair.bilinear_single h.spSections).rg.pre
    (Hom.opull_linear hp) (Hom.opull_linear hq)

lemma ocross_maps_left {p : Z ⟶ X} {q : Z ⟶ Y}
    {X' Z' : Scheme.{0}} {p' : Z' ⟶ X'} {q' : Z' ⟶ Y}
    {i : X' ⟶ X} {j : Z' ⟶ Z} (hp : j ≫ p = p' ≫ i) (hq : j ≫ q = q') :
    (ocross p q).Maps (ocross p' q') i.opull (.id _) j.opull := by
  intro k l m e x y
  unfold ocross
  rw [Cx.Pairing.pre_f_apply, Cx.Pairing.pre_f_apply, j.opull_maps]
  change (Z'.𝒪.self.cupPair.rg.f e)
    ((j.opull.comp p.opull).f k x) ((j.opull.comp q.opull).f l y) = _
  rw [← Hom.opull_comp, ← Hom.opull_comp, hp, hq, Hom.opull_comp]
  rfl

end AlgebraicGeometry.Scheme
