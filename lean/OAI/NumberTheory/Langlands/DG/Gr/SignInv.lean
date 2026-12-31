module

public import OAI.NumberTheory.Langlands.DG.Sign

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

theorem Gr.signs_zero (G : Gr) (x) : G.signs 0 x = x := by
  induction x using Gr.induction with
  | add _ _ h h' => rw [map_add,h,h']
  | pure _ _ h => rw [Gr.signs_apply _ h,zero_mul,sign_zero,one_smul]

theorem Gr.signs_signs (G : Gr) (n) (x) : G.signs n (G.signs n x) = x := by
  induction x using Gr.induction with
  | add _ _ h h' => rw [map_add,map_add,h,h']
  | pure _ _ h =>
    rw [Gr.signs_apply _ h,map_smul,Gr.signs_apply _ h,smul_smul,sign_sq,one_smul]

end OAI.NumberTheory.Langlands.DG
