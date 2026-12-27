module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FlagBan.Cost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ComplexCost

/-!
# Complexification of flags
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol

open Probe Probe.RAb

variable {P : Probe}

namespace Ban

variable {X Y : Ban ℝ P} {f : X ⟶ Y}

theorem Isometric.complex (h : Isometric f) : Isometric f.complex := by
  intro r
  ext V x
  rw [Part.preimage_apply, complex_ball, complex_ball]
  simp_rw [← Hom.apply_scalar]
  exact forall_congr' fun _ => forall_congr' fun _ => h.iff

-- Lift the real and imaginary parts separately for the factor 2 in `P6.Koszul.Strict.complex`.
theorem Fills.complex (h : Fills f 1) : Fills f.complex 2 := by
  intro r s hr hs
  refine (Y.complex_ball_le _).trans ?_
  nth_rw 1 [← show 2*(s/2) = s by ring]
  refine le_trans ?_ (Part.image_mono _ (X.le_complex_ball _))
  change (Y.ball r).prod (Y.ball r) ≤
    ((X.ball _).prod (X.ball _)).image (RAb.prodMap f.hom f.hom)
  rw [Part.image_prodMap]
  exact Part.prod_mono (h hr (by linarith)) (h hr (by linarith))

end Ban

namespace FlagBan

variable [P.Saturated]

@[instance_reducible]
def complex (X : FlagBan ℝ P) : FlagBan ℂ P where
  obj := X.obj.complex
  flag := {
    A := X.A.complex
    Y := X.Y.complex
    ι := X.ι.complex
    π := X.π.complex
    isometric := X.isometric.complex
    ocost_π := (Ban.ocost_complex_zero_iff ..).mpr X.ocost_π
    fills := by
      convert Ban.Fills.complex X.tight_real using 1
      norm_num }

variable {X Y : FlagBan ℝ P}

def Hom.complex (f : X ⟶ Y) : X.complex ⟶ Y.complex where
  hom := f.hom.complex
  restr := f.restr.complex
  minor := f.minor.complex
  sqι := congrArg Ban.Hom.complex f.sqι
  sqπ := congrArg Ban.Hom.complex f.sqπ

@[instance_reducible]
def complexify (P : Probe) [P.Saturated] : FlagBan ℝ P ⥤ FlagBan ℂ P where
  obj W := W.complex
  map f := f.complex
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (complexify P).Additive where
  map_add := by intros; rfl

instance : (complexify P).Linear ℝ where
  map_smul := by intros; exact hom_ext (Ban.smul_complex ..)

instance : (complexify P).Faithful where
  map_injective h := hom_ext ((Ban.complexify P).map_injective (congrArg Hom.hom h))

theorem complexify_U : complexify P ⋙ U ℂ P = U ℝ P ⋙ Ban.complexify P := rfl
theorem complexify_Q : complexify P ⋙ Q ℂ P = Q ℝ P ⋙ Ban.complexify P := rfl
theorem complexify_triv : triv ℝ P ⋙ complexify P = Ban.complexify P ⋙ triv ℂ P := rfl

theorem Pres.complex {f : X.obj ⟶ Y.obj} (h : X.Pres Y f) :
    X.complex.Pres Y.complex f.complex :=
  h.lift.complex.pres

end FlagBan

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
