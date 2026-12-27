module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Category
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Hom.BandStrict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PackDiag

/-! Chosen finite sums. -/

@[expose] public section
noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4.Wide

variable {V : Type} {C : Type u} [Category.{v} C] [Preadditive C]
variable (P : Pack C) {I : Type} [Finite I]

section ses

variable {X Y Z : I → C} {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}

theorem SES.diag (h : ∀ i, SES (f i) (g i)) : SES (P.diag f) (P.diag g) where
  zero := by have e i := (h i).zero; simp [P.diag_comp, e]
  mono := by have _ i := (h i).mono; infer_instance
  epi := by have _ i := (h i).epi; infer_instance
  kernel a e := by
    choose b hb using fun i => (h i).kernel (a ≫ P.π Y i)
      (by simpa using e =≫ P.π Z i)
    exact ⟨P.lift b, P.π_ext (by simp [hb])⟩
  cokernel a e := by
    choose b hb using fun i => (h i).cokernel (P.ι Y i ≫ a)
      (by simpa using P.ι X i ≫= e)
    exact ⟨P.desc b, P.ι_ext (by simp [hb])⟩


@[instance_reducible] def Splitting.diag (s : ∀ i, Splitting (f i) (g i)) :
    Splitting (P.diag f) (P.diag g) where
  r := P.diag fun i => (s i).r
  s := P.diag fun i => (s i).s
  zero := (SES.diag P fun i => (s i).ses).zero
  i_r := by simp [P.diag_comp, i_r]
  s_p := by simp [P.diag_comp, s_p]
  total := by simp [P.diag_comp, ← P.diag_add, total]

end ses

namespace Band

variable (X : I → Band C)

@[instance_reducible] def sum : Band C where
  B k l := P.sum fun i => (X i).B k l
  tr hk hl := P.diag fun i => (X i).tr hk hl
  empty h := by
    rw [Limits.IsZero.iff_id_eq_zero]
    apply P.π_ext
    intro i
    exact ((X i).empty h).eq_of_tgt _ _
  tr_refl _ _ := by simp
  tr_tr _ _ _ _ := by simp [P.diag_comp]
  concat _ _ _ hk hl := SES.diag P fun i => (X i).concat hk hl

@[instance_reducible] def Frame.sum {X : I → Band C} (F : ∀ i, (X i).Frame) :
    (sum P X).Frame where
  split hk hl := Splitting.diag P fun i => (F i).split hk hl

@[simp] theorem sum_B (k l) : (sum P X).B k l = P.sum (fun i => (X i).B k l) := rfl

@[simp] theorem sum_tr {k l k' l'} (hk : k' ≤ k) (hl : l' ≤ l) :
    (sum P X).tr hk hl = P.diag (fun i => (X i).tr hk hl) := rfl


namespace sum
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Hom
variable (i : I)

def ι : X i ⟶ sum P X :=
  (Rep.strict (fun k l => P.ι (fun j => (X j).B k l) i) (by simp)).hom

def π : sum P X ⟶ X i :=
  (Rep.strict (fun k l => P.π (fun j => (X j).B k l) i) (by simp)).hom

theorem ι_fits : (ι P X i).Fits 1 := Rep.strict_fits _ _

theorem π_fits : (π P X i).Fits 1 := Rep.strict_fits _ _

@[reassoc (attr := simp)]
theorem ι_app (k l) :
    (ι P X i).app ((ι_fits _ _ _).refl k) ((ι_fits _ _ _).refl l) =
      P.ι (fun j => (X j).B k l) i := Rep.strict_app _ _ _ _

@[reassoc (attr := simp)]
theorem π_app (k l) :
    (π P X i).app ((π_fits _ _ _).refl k) ((π_fits _ _ _).refl l) =
      P.π (fun j => (X j).B k l) i := Rep.strict_app _ _ _ _

@[reassoc (attr := simp)]
theorem ι_π_self : ι P X i ≫ π P X i = 𝟙 _ := by
  have a := ι_fits P X i
  have b := π_fits P X i
  refine ext_strict (a.trans b) (Fits.id _) fun k l => ?_
  rw [← app_app (a.refl k) (a.refl l) (b.refl k) (b.refl l)]
  simp


@[reassoc (attr := simp)]
theorem ι_π_ne {i j : I} (h : i ≠ j) : ι P X i ≫ π P X j = 0 := by
  have a := ι_fits P X i
  have b := π_fits P X j
  refine ext_strict (a.trans b) (Fits.zero _ _ _) fun k l => ?_
  rw [← app_app (a.refl k) (a.refl l) (b.refl k) (b.refl l)]
  simp [h]

theorem total [Fintype I] : ∑ i, π P X i ≫ ι P X i = 𝟙 _ := by
  have a := π_fits P X
  have b := ι_fits P X
  have h i := (a i).trans (b i)
  refine ext_strict (Fits.sum _ _ h) (Fits.id _) fun k l => ?_
  rw [app_sum _ _ (fun i => (h i).refl k) (fun i => (h i).refl l), app_id_self]
  refine Eq.trans ?_ (P.total (fun i => (X i).B k l))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← app_app ((a i).refl k) ((a i).refl l) ((b i).refl k) ((b i).refl l)]
  simp

end sum
end Band

variable {X : I → Wide V C} {a b : Pole V}

theorem high_ciSup (ha : (⨆ i, (X i).ceil) ≤ deg a) (i : I) : (X i).High a :=
  (le_ciSup (Set.finite_range _).bddAbove i).trans ha

theorem low_ciInf (ha : deg a ≤ ⨅ i, (X i).floor) (i : I) : (X i).Low a :=
  ha.trans (ciInf_le (Set.finite_range _).bddBelow i)

variable (X)

@[instance_reducible] def sum : Wide V C where
  ceil := ⨆ i, (X i).ceil
  floor := ⨅ i, (X i).floor
  localData v := (Band.sum P fun i => (X i).band v).toBandData
  E a := P.sum fun i => (X i).E a
  inc ha ab := P.diag fun i => (X i).inc (high_ciSup ha i) ab
  read v _ l _ ha hk := P.diag fun i => (X i).read v l (high_ciSup ha i) hk
  inc_refl _ := by simp
  inc_inc _ _ _ := by simp [P.diag_comp]
  inc_read _ _ _ _ _ _ := by simp [P.diag_comp]
  read_tr v _ _ _ _ _ ha hk hk' hl := by simp [P.diag_comp]
  exact := {
    band v := (Band.sum P fun i => (X i).band v).concat
    bump ha h := SES.diag P fun i => (X i).exact.bump (high_ciSup ha i) h
    detect ha hb h :=
      have _ i := (X i).exact.detect (low_ciInf ha i) (high_ciSup hb i) h
      P.diag_mono _
  }


@[simp] theorem sum_ceil : (sum P X).ceil = ⨆ i, (X i).ceil := rfl
@[simp] theorem sum_floor : (sum P X).floor = ⨅ i, (X i).floor := rfl
@[simp] theorem sum_localData (v) :
    (sum P X).localData v = (Band.sum P fun i => (X i).band v).toBandData := rfl
@[simp] theorem sum_band (v) : (sum P X).band v = Band.sum P (fun i => (X i).band v) := rfl
@[simp] theorem sum_E (a) : (sum P X).E a = P.sum (fun i => (X i).E a) := rfl

variable {P X}

theorem Data.High.part (ha : (sum P X).High a) (i : I) : (X i).High a := high_ciSup ha i

theorem Data.Low.part (ha : (sum P X).Low a) (i : I) : (X i).Low a := low_ciInf ha i

@[simp] theorem sum_inc (ha : (sum P X).High a) (ab : a ≤ b) :
    (sum P X).inc ha ab = P.diag (fun i => (X i).inc (ha.part i) ab) := rfl

@[simp] theorem sum_read (v) {k} (l) (ha : (sum P X).High a) (hk : k ≤ -a v) :
    (sum P X).read v l ha hk = P.diag (fun i => (X i).read v l (ha.part i) hk) := rfl

variable (P)
@[instance_reducible] def Frame.sum (F : ∀ i, (X i).Frame) : (sum P X).Frame where
  localBasis v := Band.Frame.sum P fun i => (F i).band v
  bump ha h := Splitting.diag P fun i => (F i).bump (ha.part i) h
  detect ha hb h := P.diagSplitMono fun i => (F i).detect (ha.part i) (hb.part i) h


namespace sum
open Hom
variable (X) (i : I)

theorem intertwines_ι (ha : (sum P X).High a) :
    Intertwines (fun v => Band.sum.ι P (fun j => (X j).band v) i) (ha.part i) ha
      (P.ι (fun j => (X j).E a) i) where
  allows v := (Band.sum.ι_fits P (fun j => (X j).band v) i).refl _
  test v l := ⟨l,(Band.sum.ι_fits P (fun j => (X j).band v) i).refl _, by simp⟩

theorem intertwines_π (ha : (sum P X).High a) :
    Intertwines (fun v => Band.sum.π P (fun j => (X j).band v) i) ha (ha.part i)
      (P.π (fun j => (X j).E a) i) where
  allows v := (Band.sum.π_fits P (fun j => (X j).band v) i).refl _
  test v l := ⟨l,(Band.sum.π_fits P (fun j => (X j).band v) i).refl _, by simp⟩


def π : sum P X ⟶ X i where
  localMap v := Band.sum.π P (fun j => (X j).band v) i
  fee := ⟨1,fun v => Band.sum.π_fits P (fun j => (X j).band v) i⟩
  preserves ha := ⟨_,_,_,intertwines_π P X i ha⟩

@[simp] theorem π_localMap (v) :
    (π P X i).localMap v = Band.sum.π P (fun j => (X j).band v) i := rfl

theorem π_fits : (π P X i).Fits 1 := fun v => Band.sum.π_fits P (fun j => (X j).band v) i

variable [Nonempty V]

def ι : X i ⟶ sum P X where
  localMap v := Band.sum.ι P (fun j => (X j).band v) i
  fee := ⟨1,fun v => Band.sum.ι_fits P (fun j => (X j).band v) i⟩
  preserves {a} ha :=
    let ⟨_,hb,ab⟩ := (sum P X).exists_high_ge a
    ⟨_,hb,_,(intertwines_ι P X i hb).pre ha ab⟩

@[simp] theorem ι_localMap (v) :
    (ι P X i).localMap v = Band.sum.ι P (fun j => (X j).band v) i := rfl

theorem ι_fits : (ι P X i).Fits 1 := fun v => Band.sum.ι_fits P (fun j => (X j).band v) i


@[reassoc (attr := simp)] theorem ι_onE (ha : (sum P X).High a) :
    (ι P X i).onE (ha.part i) ha ((ι_fits _ _ _).refl a) =
      P.ι (fun j => (X j).E a) i :=
  (intertwines ..).unique (intertwines_ι P X i ha)

@[reassoc (attr := simp)] theorem π_onE (ha : (sum P X).High a) :
    (π P X i).onE ha (ha.part i) ((π_fits _ _ _).refl a) =
      P.π (fun j => (X j).E a) i :=
  (intertwines ..).unique (intertwines_π P X i ha)

@[reassoc (attr := simp)] theorem ι_π_self : ι P X i ≫ π P X i = 𝟙 _ :=
  Hom.ext _ _ fun v => Band.sum.ι_π_self P (fun j => (X j).band v) i

@[reassoc (attr := simp)] theorem ι_π_ne {i j : I} (h : i ≠ j) : ι P X i ≫ π P X j = 0 :=
  Hom.ext _ _ fun v => Band.sum.ι_π_ne P (fun j => (X j).band v) h

theorem total [Fintype I] : ∑ i, π P X i ≫ ι P X i = 𝟙 _ :=
  Hom.ext _ _ (by simp [Band.sum.total])

end sum
end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
