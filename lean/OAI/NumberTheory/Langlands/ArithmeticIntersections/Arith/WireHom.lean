module

public import OAI.NumberTheory.Langlands.ArithmeticIntersectionsResolutionLift
public import OAI.NumberTheory.Langlands.TensorDense
public import OAI.NumberTheory.Langlands.DensityExtension

/-! Generic part of based lifts -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {C : Ac.{0}} [Tensor C] {R S : Arith}

public theorem extend_wire_hom
    [TensorExtension.{0}] [HasDenseExtensions.{0}]
    (F : TFun C R.B) (G : TFun C S.B) (hd : (F.seq R.genT).SubquotDense)
    (h : (R.wireOver F).Hom (S.wireOver G))
    (hcmp : (R.wireOver F).ten.Compat (S.wireOver G).ten h) :
    ∃ (H : TFun R.G S.G) (i : TI ((F.seq R.genT).seq H) (G.seq S.genT)), H.Exact ∧
      ∀ {X} (p : (R.wireOver F).pred X), (i.app X).hom.push (H.sub p) = h p := by
  obtain ⟨H,hH,i,hi⟩ := hd.exists_extension (G := (G.seq S.genT).toAF) h
  obtain ⟨m,hm,hu⟩ := TensorExtension.monoidal (F.seq R.genT) (G.seq S.genT) hd hH i (by
    intro Y X p; rw [hi, hi]
    exact hcmp Y p)
  let j : TI ((F.seq R.genT).seq m.promote) (G.seq S.genT) :=
    ⟨⟨i, fun X Y => by rw [← hm]; exact Mor.seq_assoc ..⟩, by rw [← hu]; exact Mor.seq_assoc ..⟩
  exact ⟨_,j,hH,hi⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
