module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Band.Matrix
public import OAI.NumberTheory.Transcendence.Groups.RSys.Biprod

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.Band
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard Matrix OAI.NumberTheory.Transcendence.Groups

section
variable [M : World]

@[implicit_reducible] def inl (K : Band) (i j : Ix) :
    Hom (K.wire i) (K.wire (i.sum j)) := K.mapZ ✧(matInl i.α j.α ℤ)
@[implicit_reducible] def inr (K : Band) (i j : Ix) :
    Hom (K.wire j) (K.wire (i.sum j)) := K.mapZ ✧(matInr i.α j.α ℤ)
@[implicit_reducible] def fst (K : Band) (i j : Ix) :
    Hom (K.wire (i.sum j)) (K.wire i) := K.mapZ ✧(matFst i.α j.α ℤ)
@[implicit_reducible] def snd (K : Band) (i j : Ix) :
    Hom (K.wire (i.sum j)) (K.wire j) := K.mapZ ✧(matSnd i.α j.α ℤ)

@[implicit_reducible] def merge (K : Band) (i j : Ix) :
    Hom ((K.wire i).prod (K.wire j)) (K.wire (i.sum j)) :=
  (K.inl i j).coprod (K.inr i j)

@[implicit_reducible] def part (K : Band) (i j : Ix) :
    Hom (K.wire (i.sum j)) ((K.wire i).prod (K.wire j)) :=
  (K.fst i j).prod (K.snd i j)

end

open DigitWindows

theorem copZ_zero (K : Region) {I J : Type} [Fintype I] :
    copZ K (0 : Matrix J I ℤ) = 0 :=
  (left_eq_add.mp ((congrArg (copZ K) (zero_add _).symm).trans (copZ_add ..)))

class MergeKit (M : World) [Arith M] : Prop extends MatrixKit M where
  mapP_matInl (K : Band) (i j : Ix) :
    K.mapP ✧(matInl i.α j.α ℤ_[2]) = K.inl i j
  mapP_matInr (K : Band) (i j : Ix) :
    K.mapP ✧(matInr i.α j.α ℤ_[2]) = K.inr i j
  mapP_matFst (K : Band) (i j : Ix) :
    K.mapP ✧(matFst i.α j.α ℤ_[2]) = K.fst i j
  mapP_matSnd (K : Band) (i j : Ix) :
    K.mapP ✧(matSnd i.α j.α ℤ_[2]) = K.snd i j
  fst_inl (K : Band) (i j : Ix) : (K.fst i j).comp (K.inl i j) = .id _
  fst_inr (K : Band) (i j : Ix) : (K.fst i j).comp (K.inr i j) = 0
  snd_inl (K : Band) (i j : Ix) : (K.snd i j).comp (K.inl i j) = 0
  snd_inr (K : Band) (i j : Ix) : (K.snd i j).comp (K.inr i j) = .id _
  split_id (K : Band) (i j : Ix) :
    (K.inl i j).comp (K.fst i j) + (K.inr i j).comp (K.snd i j) = .id _

theorem MergeKit.event : ∀ᵂ M, MergeKit M := by
  eventually M =>
  refine' { toMatrixKit := ‡MatrixKit.event, .. }
  all_goals transfer
  all_goals intros; unfold rawZ
  · rw [← copP_int,map_matInl]; rfl
  · rw [← copP_int,map_matInr]; rfl
  · rw [← copP_int,map_matFst]; rfl
  · rw [← copP_int,map_matSnd]; rfl
  · rw [← copZ_mul,matFst_mul_matInl,copZ_one]
  · rw [← copZ_mul,matFst_mul_matInr,copZ_zero]
  · rw [← copZ_mul,matSnd_mul_matInl,copZ_zero]
  · rw [← copZ_mul,matSnd_mul_matInr,copZ_one]
  · rw [← copZ_mul,← copZ_mul,← copZ_add,matInl_mul_matFst_add,copZ_one]

export MergeKit (
  mapP_matInl mapP_matInr mapP_matFst mapP_matSnd fst_inl fst_inr snd_inl snd_inr split_id)

attribute [simp] fst_inl fst_inr snd_inl snd_inr

variable [M : World] [Arith M] [MergeKit M] (K : Band) (i j : Ix)

theorem twines_inl : BandPairing (fun K => K.inl i j) := twines_mapZ _
theorem twines_inr : BandPairing (fun K => K.inr i j) := twines_mapZ _
theorem twines_fst : BandPairing (fun K => K.fst i j) := twines_mapZ _
theorem twines_snd : BandPairing (fun K => K.snd i j) := twines_mapZ _

@[simp] theorem merge_part : (K.merge i j).comp (K.part i j) = .id _ := by
  rw [← split_id]
  ext
  simp [merge,part]

@[simp] theorem merge_inl : (K.merge i j).comp (.inl ..) = K.inl i j := Hom.coprod_inl ..
@[simp] theorem merge_inr : (K.merge i j).comp (.inr ..) = K.inr i j := Hom.coprod_inr ..
@[simp] theorem fst_part : (Hom.fst ..).comp (K.part i j) = K.fst i j := Hom.fst_prod ..
@[simp] theorem snd_part : (Hom.snd ..).comp (K.part i j) = K.snd i j := Hom.snd_prod ..

@[simp] theorem part_merge : (K.part i j).comp (K.merge i j) = .id _ := by
  apply Hom.ext_prod
  intro x y
  simp [part,merge]
  simp [← Hom.comp_apply]

theorem merge_bij : (K.merge i j).Bij := Hom.bij_of_inverse (part_merge ..) (merge_part ..)
theorem part_bij : (K.part i j).Bij := Hom.bij_of_inverse (merge_part ..) (part_merge ..)

@[simp] theorem part_inl : (K.part i j).comp (K.inl i j) = .inl .. :=
  by rw [← merge_inl,← Hom.comp_assoc,part_merge,Hom.id_comp]

@[simp] theorem fst_merge : (K.fst i j).comp (K.merge i j) = .fst .. :=
  by rw [← fst_part,Hom.comp_assoc,part_merge,Hom.comp_id]

theorem inl_inj : (K.inl i j).Inj := Hom.inj_of_leftInverse (fst_inl ..)
theorem fst_surj : (K.fst i j).Surj := Hom.surj_of_rightInverse (fst_inl ..)

@[simp] theorem part_inr : (K.part i j).comp (K.inr i j) = .inr .. :=
  by rw [← merge_inr,← Hom.comp_assoc,part_merge,Hom.id_comp]

@[simp] theorem snd_merge : (K.snd i j).comp (K.merge i j) = .snd .. :=
  by rw [← snd_part,Hom.comp_assoc,part_merge,Hom.comp_id]

theorem inr_inj : (K.inr i j).Inj := Hom.inj_of_leftInverse (snd_inr ..)
theorem snd_surj : (K.snd i j).Surj := Hom.surj_of_rightInverse (snd_inr ..)

theorem ses_inl_snd : Hom.SES (K.inl i j) (K.snd i j) := by
  refine ⟨inl_inj K i j, ?_, snd_surj K i j⟩
  intro p
  constructor
  · intro h
    have e := congrArg (fun f => f p) (split_id K i j)
    exact ⟨K.fst i j p, by simpa [h] using e⟩
  · rintro ⟨q,rfl⟩
    simp [← Hom.comp_apply]

theorem ses_inr_fst : Hom.SES (K.inr i j) (K.fst i j) := by
  refine ⟨inr_inj K i j, ?_, fst_surj K i j⟩
  intro p
  constructor
  · intro h
    have e := congrArg (fun f => f p) (split_id K i j)
    exact ⟨K.snd i j p, by simpa [h] using e⟩
  · rintro ⟨q,rfl⟩
    simp [← Hom.comp_apply]

end OAI.AlgebraicGeometry.ZilberPink.Grid.Band
