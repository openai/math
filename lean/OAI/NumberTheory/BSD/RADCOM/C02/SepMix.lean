module
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Mat
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.ColsJoin
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Mtrx
public import OAI.NumberTheory.BSD.RADCOM.C02.SepJoin
public import OAI.NumberTheory.BSD.RADCOM.C02.SepMap

/-!
# Flattening the row layout; mixers are isomorphisms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep

open Sheet

variable {C : Sheet} [C.Linear ℚ] (A : C.Ob) {k D : ℕ}

theorem rowMix_block (g : Mixer k D) (i j : Fin k) (a b : Fin D) :
    ((row A D).pr a ⊚ (rows A k D).pr i) ⊚ rowMix A g ⊚
        (rows A k D).inc j ⊚ (row A D).inc b =
      A.sca (g (Pi.single (j,b) 1) (i,a)) := by
  rw [Arr.comp_assoc, ← Arr.comp_assoc (rowMix ..), ← Arr.comp_assoc ((rows ..).pr _)]
  unfold rowMix
  rw [Stack.pr_mat_inc _ _ (fun _ _ => Stack.mat_on ..), Stack.pr_mat_inc]
  · simp [Arr.qsmul_rat]
  · simp [Arr.qsmul_rat, row]

theorem colsJoin_rowMix (g : Mixer k D) :
    A.colsJoin (Fin k) (Fin D) ⊚ rowMix A g =
      A.mtrx (LinearMap.toMatrix' g.toLinearMap) ⊚ A.colsJoin (Fin k) (Fin D) := by
  unfold Ob.colsJoin
  refine Stack.compare_square _ _ _ _ rfl rfl (rowMix_on ..) (Ob.mtrx_on ..) ?_
  rintro ⟨i,a⟩ ⟨j,b⟩
  rw [Ob.pr_mtrx_inc, LinearMap.toMatrix'_apply]
  exact rowMix_block ..

def rowBridge (k D : ℕ) : RowBridge A k D where
  arr := A.colsJoin _ _
  on := A.colsJoin_on _ _
  iso := A.iso_colsJoin _ _
  inc := A.colsJoin_inc _ _
  mix := colsJoin_rowMix A

theorem mixer_isUnit (g : Mixer k D) :
    IsUnit (LinearMap.toMatrix' g.toLinearMap) := by
  refine ⟨⟨_, LinearMap.toMatrix' g.symm.toLinearMap, ?_, ?_⟩, rfl⟩ <;>
    rw [← LinearMap.toMatrix'_comp] <;> simp

theorem rowMix_iso (g : Mixer k D) : (rowMix A g).Iso := by
  have h := A.iso_colsJoin (Fin k) (Fin D)
  have h' : (A.colsJoin (Fin k) (Fin D) ⊚ rowMix A g).Iso := by
    rw [colsJoin_rowMix]
    exact (A.iso_mtrx (mixer_isUnit g)).comp h rfl
  have hh := h.inv.comp h' (by simp)
  rw [← Arr.comp_assoc, h.inv_comp, Arr.id_comp] at hh
  · exact hh
  · exact (rowMix_on A g).tgt

end OAI.NumberTheory.BSD.RADCOM.Sep
