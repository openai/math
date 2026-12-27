module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.AVWeil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DualExistsImpl

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace AV

variable {K L : Type} [Field K] [Field L] [IsAlgClosed L]
  (A : AV K) {f : K →+* L} {n : ℕ}

theorem weil_nondeg_right (hn : (n : L) ≠ 0)
    {y : A.dual.pt f} (hy : n • y = 0)
    (e : ∀ x, n • x = 0 → A.weil f n x y = 1) : y = 0 := by
  exact A.weil_nondeg_right_impl hn hy e

theorem weil_nondeg_left (hn : (n : L) ≠ 0)
    {x : A.pt f} (hx : n • x = 0)
    (e : ∀ y, n • y = 0 → A.weil f n x y = 1) : x = 0 := by
  apply (GS.isoPt A.bidual f).injective
  rw [map_zero]
  exact A.dual.weil_nondeg_right hn (by rw [← map_nsmul,hx,map_zero])
    (fun y hy => (A.weil_bidual hx hy).trans (by rw [e y hy, inv_one]))

end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
