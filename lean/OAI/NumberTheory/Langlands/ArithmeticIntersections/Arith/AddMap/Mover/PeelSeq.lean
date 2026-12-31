module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Pairing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map

/-! Composition of peeling -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Mover

open scoped Ac

variable {R S T : Arith} {W : Ac} [Tensor W]
    {F : TFun W R.B} {G : TFun W S.B} {H : TFun W T.B}
    {m : AddMap R S} {n : AddMap S T}
    (M : m.Mover F G) (N : n.Mover G H)

theorem seq_gen (A : R.Bundle) (P : W) :
    (M.seq N).gen A P = n.g.map (M.gen A P) ≫ₐ N.gen (m.bundle A) P := by
  unfold gen
  rw [← n.bundle_map, Bundle.map_seq_map]
  let U := A.tensor (F.bundle P)
  let f := (M.seq N).app A.obj P
  exact congrArg₂ (fun i j =>
    show Mor (n.g (m.g U.gen)) (n.g (m.g A.gen) ⊗ₒ (H.bundle P).gen) from
    ({ n.bundle (m.bundle U) with iso := i } : T.Bundle).map
      (({ n.bundle (m.bundle A) with iso := j } : T.Bundle).tensor (H.bundle P)) f)
    (m.seq_bundle_iso n U) (m.seq_bundle_iso n A)

variable {M N}

def Peel.seq (L : M.Peel) (J : N.Peel) : (M.seq N).Peel where
  map X P := n.g.map (L.map X P) ≫ₐ J.map (m.g X) P
  nat f P := by
    simp only [seq_g, AF.seq_map]
    rw [← Mor.seq_assoc, ← AF.map_seq, L.nat,
      AF.map_seq, Mor.seq_assoc, J.nat]
    exact (Mor.seq_assoc ..).symm
  gen A P := by rw [seq_gen, L.gen, ← J.gen (m.bundle A)]; rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Mover
