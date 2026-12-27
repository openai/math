module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Convolution
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Convolution
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Algebra

/-!
Distance convolution `HasConv` gives exact convolution.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud
open H2
variable {e : Env} [HasConv e] {A B : Slot} [Live A] [Live B]

theorem isTensorFactor :
    IsTensorFactor (ten : Cloud e A → Cloud e B → _) where
  massX := mass_eq
  massY := mass_eq
  mono := ten_mono
  shiftL t _ _ := shift_ten t
  shiftR t _ _ := ten_shift t
  dist_sq := dist_sq_ten

theorem disp_ten (x : Cloud e A) (y : Cloud e B) (x' : Cloud e A) (y' : Cloud e B) :
    disp (x.ten y) (x'.ten y') = (disp x x').conv (disp y y') :=
  isTensorFactor.convolution x y x' y'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud
