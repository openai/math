module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open H2

class HasConv (e : Env) : Prop where
  dist_sq_ten {A B : Slot} [Live A] [Live B] (x : Cloud e A) (y : Cloud e B)
      (x' : Cloud e A) (y' : Cloud e B) :
    dist (x.ten y) (x'.ten y') ^ 2 =
    dist x x' ^ 2 + dist y y' ^ 2 + 2 * (vol x - vol x') * (vol y - vol y')

theorem Cloud.dist_sq_ten {e : Env} [HasConv e] {A B : Slot} [Live A] [Live B]
    (x : Cloud e A) (y : Cloud e B) (x' : Cloud e A) (y' : Cloud e B) :
    dist (x.ten y) (x'.ten y') ^ 2 =
    dist x x' ^ 2 + dist y y' ^ 2 + 2 * (vol x - vol x') * (vol y - vol y') :=
  HasConv.dist_sq_ten x y x' y'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
