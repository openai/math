module

public import OAI.NumberTheory.BSD.C09.Center.API

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C09.Numerics

class TriSlot (N : Numerics) : Prop where
  tri_slot (N) (D : QHerm (Unit ⊕ Unit)) (q : QCol (Unit ⊕ Unit))
      (hy : 0 < N.width D (.inl ())) (hx : 0 < N.width D (.inr ()))
      {s T : ℝ} (hs : 0 ≤ s) (hT : 0 < T) :
    let E := D + .diagonal (Pi.single (Sum.inr ()) (s / N.a))
    N.V 0 (N.aug E q T) - N.V 0 (N.aug D q T) ≤
      ((N.V 0 E - N.V 0 D) / N.width D (.inl ())) *
        N.V 0 (N.aug (D.submatrix Sum.inl) (q.submatrix Sum.inl id) T)

export TriSlot (tri_slot)

class Rigid (N : Numerics) : Prop where
  V_zero_aug_affine (N) {ι : Type} [Fintype ι] {D : QHerm ι} {x : QCol ι} {t : ℝ}
      (h : 0 ≤ N.aug D x t) {s : ℝ} (hs : 0 ≤ s) :
    N.V 0 (N.aug D x (t + s)) = N.V 0 (N.aug D x t) + s * N.V 0 D
  V_zero_ones (N) (ι : Type) [Fintype ι] :
    N.V 0 (QHerm.rankOne (QCol.ofFun (fun _ : ι => 1))) = N.a.descFactorial (Fintype.card ι)

export Rigid (V_zero_aug_affine V_zero_ones)

end OAI.NumberTheory.BSD.C09.Numerics
