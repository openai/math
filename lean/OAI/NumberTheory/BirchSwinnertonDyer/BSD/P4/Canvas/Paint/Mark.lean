module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.Port
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatricesCanvas
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Paint.MarkImpl

/-!
# The mark column

Given by a class in the extended port,
lifting the negative stroke columns.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Canvas

open Rect SharedCat

universe v
variable {p : Cfg} {M : Type} {C D : Type*} [Category.{v} C] [Category.{v} D]
    [Abelian C] [Abelian D]

namespace Paint

lemma valid {s} (X : Paint p M s C) (c) : Valid (X.ink.pigment c) :=
  X.sound.imp fun _ h => (h.stable c).toStrong

variable [fl : Flooring p]

abbrev V {s} (X : Paint p M s C) : Finset ℝ ⥤ PIP C :=
  (X.valid .main).V

variable (X : Paint p M ∅ C) (Y : Paint p M ∅ D)

noncomputable def mark (m : M) (i : ℝ) : PIP.const.obj X.ink.paper ⟶ X.V.obj {i} :=
  by exact X.dot m i

lemma mark_level (m : M) (i j : ℝ) (h : i < j) :
    (X.mark m i ≫ X.V.map FaceBig.fst : _ ⟶ X.V.obj {i, j}) =
      X.mark m j ≫ X.V.map FaceBig.snd := by
  exact X.dot_level m i j h

lemma mark_nat (F : Tunnel C D) (f : X.ink.post F.base ⟶ Y.ink)
    (m : M) (i : ℝ) :
    F.pip.map (X.mark m i) ≫
      ((X.valid .main).vmap (Y.valid .main) F (f.pigment .main)).app {i} =
      ((F.basePIP.app X.ink.paper).hom ≫ PIP.const.map (f.app .base)) ≫ Y.mark m i :=
    by exact X.dot_nat Y m i F f

end Paint
end BSD.P4.Canvas

end OAI.NumberTheory.BirchSwinnertonDyer
