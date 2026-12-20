module
public import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Theory

/-! Take a limit of single pens, preserving product ranks against a copy. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Ori
open Sheet Filter Topology

class SingleClosure : Prop where
  realize [UPTheory] {T : Tower} [T.Laws] {C : Sheet}
    [C.Ab] [C.Linear KB] [C.Tensor] [C.Rectangle] [C.Compatible KB] [C.Biexact]
    [C.Length] [C.ProductLength] [C.Sat]
    (U : Ultrafilter ℕ)
    {e f : Face} (s : f.shape = e.shape) (d : Disjoint e.supp f.supp)
    {F : ℕ → Pen T C} (h : ∀ i, Single e (F i)) :
    ∃ A : Pen T C, Single e A ∧
      ∀ W : HMat ℕ, W.PD (e.supp ∪ f.supp) →
        Tendsto (fun i => (((F i).prod (place (F i) e f)).obj W).rk) U
                (𝓝 (((A.prod (place A e f)).obj W).rk))

end OAI.NumberTheory.BSD.RADCOM.Ori
