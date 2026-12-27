module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Bichain.Quasi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiSES
public import OAI.NumberTheory.BirchSwinnertonDyer.LongExact
public import OAI.NumberTheory.BirchSwinnertonDyer.MapIso

/-!
# Range comparison by truncating rows before totaling

In a first-quadrant bicomplex, comparison through horizontal cohomological degree
`N` gives comparison through total degree `N`. Thus if also the columns resolve
something, comparison through degree `N` on the resolved objects.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex
open BSD.SharedCat

namespace Total
open Bichain

attribute [local instance] Abelian.hasFiniteBiproducts
variable {C : Type*} [Category* C] [Abelian C]

class Quadrant (X : Bichain C) : Prop where
  support (i j : ℤ) : i < 0 ∨ j < 0 → IsZero ((X.X i).X j)

variable {X Y : Bichain C}

scoped instance [Quadrant X] : Lower X := ⟨⟨0,0,Quadrant.support⟩⟩

lemma of_mono (f : X ⟶ Y) [Mono f] [Quadrant Y] : Quadrant X where
  support i j h := .of_mono ((f.f i).f j) (Quadrant.support _ _ h)

lemma of_epi (f : X ⟶ Y) [Epi f] [Quadrant X] : Quadrant Y where
  support i j h := .of_epi ((f.f i).f j) (Quadrant.support _ _ h)

/-! Truncate horizontally; total the subquotient sequence. -/
variable (X) [Quadrant X] (N : ℤ)

abbrev lo : Bichain C := CochainComplex.truncLE X N
abbrev rem : Bichain C := (CochainComplex.shortComplexTruncLE X N).X₃
abbrev hi : Bichain C := CochainComplex.truncGE X (N+1)

abbrev submap : lo X N ⟶ X := CochainComplex.ιTruncLE X N
abbrev quotmap : X ⟶ rem X N := (CochainComplex.shortComplexTruncLE X N).g

omit [Quadrant X] in
lemma ses : IsSES (submap X N) (quotmap X N) :=
  let h := CochainComplex.shortComplexTruncLE_shortExact X N
  ⟨⟨(CochainComplex.shortComplexTruncLE X N).zero, h.exact⟩, h.mono_f, h.epi_g⟩

local instance : Quadrant (lo X N) :=
  have := (ses X N).mono
  of_mono (submap X N)

local instance : Quadrant (rem X N) :=
  have := (ses X N).epi
  of_epi (quotmap X N)

local instance : Quadrant (hi X N) :=
  of_epi (πTruncGE X (ComplexShape.embeddingUpIntGE (N+1)))

lemma hi_exact (n) (hn : n ≤ N) : (hi X N).tot.ExactAt n := by
  refine .of_isZero (((hi X N).parts n).isZero_iff.mpr ?_)
  rintro ⟨⟨i,j⟩, hij⟩
  by_cases hj : j < 0
  · exact Quadrant.support i j (.inr hj)
  · change i + j = n at hij
    exact (eval C _ j).map_isZero
      (CochainComplex.isZero_of_isStrictlyGE (hi X N) (N+1) i (by omega))

lemma rem_exact (n) (hn : n ≤ N) : (rem X N).tot.ExactAt n := by
  let π : rem X N ⟶ hi X N := CochainComplex.shortComplexTruncLEX₃ToTruncGE X N (N+1)
  have := quasiIso_horizontal π (by unfold π; infer_instance)
  exact (exactAt_iff_of_quasiIsoAt (map π) n).mpr (hi_exact X N n hn)

lemma qi_submap (n) (hn : n ≤ N) : QuasiIsoAt (map (submap X N)) n :=
  (mapSES (ses X N)).les.quasiIsoAt_f n (rem_exact X N _ (by omega)) (rem_exact X N n hn)

variable {X} [Quadrant Y]

lemma compare_horizontal (f : X ⟶ Y) (hf : ∀ i, i ≤ N → QuasiIsoAt f i)
    (n) (hn : n ≤ N) : QuasiIsoAt (map f) n := by
  let g : lo X N ⟶ lo Y N := CochainComplex.truncLEMap f N
  have e : g ≫ submap Y N = submap X N ≫ f := CochainComplex.ιTruncLE_naturality f N
  have := quasiIso_horizontal g ((CochainComplex.quasiIso_truncLEMap_iff ..).mpr hf)
  have := qi_submap X N n hn
  have := qi_submap Y N n hn
  rw [← quasiIsoAt_iff_comp_left (map (submap X N)), ← map_comp, ← e, map_comp]
  infer_instance

end Total

namespace Total

/-! Comparing column resolutions via totalizing the vertical augmentation. -/
open Bichain Category
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C : Type*} [Category* C] [Abelian C]

/-- A bicomplex whose columns resolve the terms of a complex A. -/
structure Resolves (A : CochainComplex C ℤ) (X : Bichain C) where
  aug (i) : A.X i ⟶ (X.X i).X 0
  comm (i j) : aug i ≫ (X.d i j).f 0 = A.d i j ≫ aug j
  mono (i) : Mono (aug i)
  zero (i) : aug i ≫ (X.X i).d 0 1 = 0
  kernel (i) {T : C} (g : T ⟶ (X.X i).X 0) :
    g ≫ (X.X i).d 0 1 = 0 → ∃ a, a ≫ aug i = g
  acyclic (i j) : 0 < j → (X.X i).ExactAt j

namespace Resolves

abbrev one := single C (.up ℤ) 0
abbrev strip : CochainComplex C ℤ ⥤ Bichain C := one.mapHomologicalComplex _

variable {A B : CochainComplex C ℤ} {X Y : Bichain C}

abbrev e (A : CochainComplex C ℤ) (i) : ((strip.obj A).X i).X 0 ≅ A.X i :=
  singleObjXSelf _ _ _

lemma strip_d (i j) :
    ((strip.obj A).d i j).f 0 = (e A i).hom ≫ A.d i j ≫ (e A j).inv :=
  single_map_f_self _ _ _

variable (u : Resolves A X)

def col (i) : (strip.obj A).X i ⟶ X.X i :=
  mkHomFromSingle (u.aug i) (by rintro _ rfl; exact u.zero i)

lemma col_f (i) : (u.col i).f 0 = (e A i).hom ≫ u.aug i :=
  mkHomFromSingle_f _ _

def rowMap : strip.obj A ⟶ X where
  f := u.col
  comm' i j _ := by
    apply from_single_hom_ext
    rw [comp_f, comp_f, col_f, col_f, strip_d]
    simp only [assoc, Iso.inv_hom_id_assoc, comm]

variable [Quadrant X]

include u in
lemma quad : Quadrant (strip.obj A) := by
  constructor
  intro i j h
  by_cases hj : j = 0
  · subst j
    have := u.mono i
    exact .of_mono ((e A i).hom ≫ u.aug i) (Quadrant.support i _ h)
  · exact isZero_single_obj_X _ _ _ _ hj

omit [Quadrant X] in
lemma cycles (i) : IsIso (cyclesMap (u.col i) 0) := by
  let r := ((strip.obj A).X i).iCycles 0 ≫ (e A i).hom
  have := isIso_iCycles ((strip.obj A).X i) 0 1 (by simp) rfl
  have hr : IsIso r := by unfold r; infer_instance
  obtain ⟨a, ha⟩ := u.kernel i ((X.X i).iCycles 0) (by simp)
  have := u.mono i
  have e : cyclesMap (u.col i) 0 ≫ (X.X i).iCycles 0 = r ≫ u.aug i := by
    rw [cyclesMap_i, col_f, ← assoc]
  refine ⟨a ≫ inv r, ?_, ?_⟩
  · rw [← cancel_mono (r ≫ u.aug i), assoc, assoc, IsIso.inv_hom_id_assoc, ha, e, id_comp]
  · rw [← cancel_mono ((X.X i).iCycles 0), assoc, e, assoc, IsIso.inv_hom_id_assoc, ha, id_comp]

lemma col_qi (i) : QuasiIso (u.col i) := by
  have neg (j) (h : j < 0) : IsZero ((X.X i).X j) := Quadrant.support i j (.inr h)
  constructor
  intro j
  by_cases hj : j = 0
  · subst j
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have := u.cycles i
    have := isIso_homologyπ ((strip.obj A).X i) (-1) 0 (by simp) rfl
    have := isIso_homologyπ (X.X i) (-1) 0 (by simp) ((neg _ (by decide)).eq_of_src ..)
    have : IsIso (((strip.obj A).X i).homologyπ 0 ≫ homologyMap (u.col i) 0) := by
      rw [homologyπ_naturality]; infer_instance
    exact IsIso.of_isIso_comp_left (((strip.obj A).X i).homologyπ 0) _
  · rw [quasiIsoAt_iff_exactAt (u.col i) j (.of_isZero (isZero_single_obj_X _ _ _ _ hj))]
    exact (lt_or_gt_of_ne hj).elim (fun h ↦ .of_isZero (neg j h)) (u.acyclic i j)

section
variable (A) [Quadrant (strip.obj A)]

def inc : A ⟶ (strip.obj A).tot where
  f i := (e A i).inv ≫ (strip.obj A).ι i 0 i (add_zero _)
  comm' := by
    rintro i _ rfl
    have h : ((strip.obj A).X i).d 0 (0+1) = 0 := rfl
    rw [assoc, ι_d, h, zero_comp, smul_zero, add_zero, strip_d]
    simp only [assoc, Iso.inv_hom_id_assoc]

instance inc_iso : IsIso (inc A) := by
  have hi (i) : IsIso ((inc A).f i) := by
    have : IsIso ((strip.obj A).ι i 0 i (add_zero _)) := by
      refine ⟨(strip.obj A).π i 0 i (add_zero _), ι_π .., ι_ext _ ?_⟩
      intro p q hp
      by_cases h : q = 0
      · subst q
        obtain rfl := (add_zero p).symm.trans hp
        simp
      · have : IsZero (((strip.obj A).X p).X q) := isZero_single_obj_X _ _ _ _ h
        exact this.eq_of_src ..
    dsimp only [inc]
    infer_instance
  exact Hom.isIso_of_components _

end

def lift : A ⟶ X.tot :=
  have := u.quad
  inc A ≫ map u.rowMap

instance : QuasiIso u.lift :=
  have := u.quad
  have := quasiIso_vertical u.rowMap u.col_qi
  inferInstanceAs (QuasiIso (inc A ≫ map u.rowMap))

lemma lift_f (i) : u.lift.f i = u.aug i ≫ X.ι i 0 i (add_zero _) := by
  have := u.quad
  rw [lift, comp_f]
  dsimp only [inc]
  rw [assoc, ι_map]
  dsimp only [rowMap]
  rw [col_f, assoc, Iso.inv_hom_id_assoc]

end Resolves

variable {X Y : Bichain C}

lemma qi_of_rows (f : X ⟶ Y) (i) (hf : ∀ j, QuasiIsoAt ((row j).map f) i) :
    QuasiIsoAt f i := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h (j) : IsIso ((homologyMap f i).f j) := by
    let F := eval C (.up ℤ) j
    have : QuasiIsoAt ((F.mapHomologicalComplex _).map f) i := hf j
    have : IsIso ((X.mapHomologyIso F i).hom ≫ F.map (homologyMap f i)) := by
      rw [← mapHomologyIso_hom_naturality]; infer_instance
    exact IsIso.of_isIso_comp_left (X.mapHomologyIso F i).hom (F.map (homologyMap f i))
  exact Hom.isIso_of_components _

theorem compare [Quadrant X] [Quadrant Y] {A B : CochainComplex C ℤ}
    (u : Resolves A X) (v : Resolves B Y) (f : X ⟶ Y) (g : A ⟶ B)
    (comm : ∀ i, u.aug i ≫ (f.f i).f 0 = g.f i ≫ v.aug i)
    (N : ℤ) (hf : ∀ i, i ≤ N → ∀ j, QuasiIsoAt ((row j).map f) i)
    (n) (hn : n ≤ N) : QuasiIsoAt g n := by
  have c : u.lift ≫ map f = g ≫ v.lift := by
    ext i
    rw [comp_f, comp_f, u.lift_f, v.lift_f, assoc, ι_map, ← assoc, comm, assoc]
  rw [← quasiIsoAt_iff_comp_right g v.lift, ← c, quasiIsoAt_iff_comp_left]
  exact compare_horizontal N f (fun i hi ↦ qi_of_rows f i (hf i hi)) n hn

end Total

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck
