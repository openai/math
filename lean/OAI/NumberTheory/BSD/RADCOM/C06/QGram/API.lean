module
public import OAI.NumberTheory.BSD.RADCOM.C06.QGram.Rows

public section

namespace OAI.NumberTheory.BSD.RADCOM.Eul
open scoped Quaternion
open QMat (unitRow)

class GramTheory : Prop where
  /-- Determinantal Casimir. The two fresh sets of tests correspond via labels.
  In fact only disjointness within each pair is needed. -/
  casimir {J s P} : Tensorial J s P → Test J →
    ∀ {W : HMat ℕ}, W.On s →
    ∀ {c d} {x x' y y' : QRow ℕ},
      x.RealRay c s → x'.RealRay c s → y.RealRay d s → y'.RealRay d s →
    ∀ {e f : Fin 4 → Edge},
      (∀ i, Disjoint s (e i).supp) → (∀ i, Disjoint s (f i).supp) →
      (∀ i, Disjoint (e i).supp (f i).supp) →
      (∀ i, color (e i).a = c) → (∀ i, color (e i).b = d) →
      (∀ i, color (f i).a = c) → (∀ i, color (f i).b = d) →
      Orthonormal ℝ (fun i => (e i).q) → (∀ i, (e i).q = (f i).q) →
      -2 * ((bra x x' * bra y y') • P ∅) W =
        ∑ i, ((bra x (unitRow (e i).a) * bra y (unitRow (e i).b)
            * (bra x' (unitRow (f i).a) * bra y' (unitRow (f i).b))) • P {e i,f i}) W

  /-- Read out via any fresh compatible test. -/
  gram_single {J s P} : Tensorial J s P → Test J →
    ∀ {W : HMat ℕ}, W.On s →
    ∀ {e : Edge}, Disjoint s e.supp →
    ∀ {x y : QRow ℕ}, x.RealRay (color e.a) s → y.RealRay (color e.b) s →
      ((bra x (unitRow e.a) * bra y (unitRow e.b)) • P {e}) W =
        -2 * (e.q * (gram s P W).rowPair x y).re

  /-- Empty path. -/
  gram_bra {J s P} : Tensorial J s P → Test J →
    ∀ {W : HMat ℕ}, W.On s →
    ∀ {x y : QRow ℕ} {c}, x.RealRay c s → y.RealRay c s →
      (bra x y • P ∅) W = -2 * ((gram s P W).rowPair x y).re

  /-- Two-edge path. -/
  gram_pair {J s P} : Tensorial J s P → Test J →
    ∀ {W : HMat ℕ}, W.On s →
    ∀ {e f : Edge}, Disjoint s e.supp → Disjoint s f.supp → Disjoint e.supp f.supp →
    color e.b = color f.a →
    ∀ {x y : QRow ℕ}, x.RealRay (color e.a) s → y.RealRay (color f.b) s →
      ((bra x (unitRow e.a) * br e.b f.a * bra y (unitRow f.b)) • P {e,f}) W =
        -2 * (f.q * e.q * (gram s P W).rowPair x y).re

  /-- Positivity. -/
  gram_nonneg {J s P} : Tensorial J s P → Test J →
    ∀ {W : HMat ℕ}, PositiveAt s P W → 0 ≤ gram s P W

  /-- Linking realizes the given quaternion factor on the left.
  The formula holds at **all** old-supported base widths as long as we have
  positivity somewhere. -/
  gram_link {J s P} : Tensorial J s P → Test J →
    ∀ {U}, PositiveAt s P U →
    ∀ {W : HMat ℕ}, W.On s →
    ∀ {e : Edge}, Disjoint s e.supp →
    ∀ {x : QRow ℕ}, x.RealRay (color e.a) s →
      gram (s ∪ e.supp) (P.link e x) W =
        (gram s P W).push (e.matrix s x)

namespace Tensorial
export GramTheory (casimir gram_single gram_bra gram_pair gram_nonneg gram_link)
end Tensorial

end OAI.NumberTheory.BSD.RADCOM.Eul
