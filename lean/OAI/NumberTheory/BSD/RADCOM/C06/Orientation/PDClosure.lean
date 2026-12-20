module
public import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.PDEuler
public import OAI.NumberTheory.BSD.RADCOM.Cat.Saturation.Defs

/-! Take limit of PD pens, while also testing jointly with one fixed pen. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Ori
open Sheet Filter Topology

class PDClosure : Prop where
  realize [UPTheory] {T : Tower} [T.Laws] {C : Sheet}
    [C.Ab] [C.Linear KB] [C.Tensor] [C.Rectangle] [C.Compatible KB] [C.Biexact]
    [C.Length] [C.ProductLength] [C.Sat]
    {s t : Finset ℕ} {F : ℕ → Pen T C} {G : Pen T C}
    (hf : ∀ i, (F i).PD s) (hg : G.PD t) (d : Disjoint s t)
    (p q : HMat ℕ → ℝ)
    (h : ∀ W, W.On s → Tendsto (fun i => (F i).ep Ob.rk W) atTop (𝓝 (p W)))
    (k : ∀ W, W.On (s ∪ t) → Tendsto (fun i => ((F i).prod G).ep Ob.rk W) atTop (𝓝 (q W))) :
    ∃ A : Pen T C, A.PD s ∧
      (∀ W, W.On s → A.ep Ob.rk W = p W) ∧
      (∀ W, W.On (s ∪ t) → (A.prod G).ep Ob.rk W = q W)

end OAI.NumberTheory.BSD.RADCOM.Ori
