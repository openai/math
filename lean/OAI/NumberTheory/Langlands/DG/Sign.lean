module

public import OAI.NumberTheory.Langlands.DG.Shape

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


theorem Gr.signs_add (G : Gr) (m n) (x) :
    G.signs (m+n) x = G.signs m (G.signs n x) := by
  induction x using G.induction with
  | pure i x hx =>
    rw [G.signs_apply _ hx,G.signs_apply n hx,map_smul,G.signs_apply _ hx,
      add_mul,sign_add,mul_smul,smul_comm]
  | add _ _ h k => rw [map_add,map_add,map_add,h,k]

theorem Chain.map_signs {A B : Ch} (f : Chain A B) (n) (x) :
    f (A.signs n x) = B.signs n (f x) := by
  induction x using Gr.induction with
  | pure i x hx => rw [Gr.signs_apply _ hx,map_smul,Gr.signs_apply _ (f.deg hx)]
  | add _ _ h k => rw [map_add,map_add,map_add,map_add,h,k]

theorem PreShape.signs_join (K : PreShape) (n) {i j k}
    (a : K.edge j k) (b : K.edge i j) :
    (K.duo i k).signs n (K.join a b) =
      K.join ((K.edge _ _).signs n a) ((K.edge _ _).signs n b) := by
  induction a using Gr.induction with
  | pure p a ha =>
    induction b using Gr.induction with
    | pure q b hb =>
      have hd : Deg (p+q) (K.join a b) :=
        Gr.deg_joinDuo _ ha hb
      rw [Gr.signs_apply _ hd,Gr.signs_apply _ ha,Gr.signs_apply _ hb,mul_add,sign_add]
      rw [map_smul,map_smul,LinearMap.smul_apply,smul_smul,mul_comm (sign (n*p))]
    | add _ _ h k => rw [map_add,map_add,map_add,map_add,h,k]
  | add _ _ h k =>
    rw [map_add,LinearMap.add_apply,map_add,map_add,map_add,LinearMap.add_apply,h,k]

end OAI.NumberTheory.Langlands.DG
