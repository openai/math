module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LeadingCoefficient.ProbeLES
import Mathlib.Tactic.Abel

/-!
# Changing Frobenius coherently

At a derived level n, twist Frobenius by 1+n. There is a shear chain
isomorphism connecting this with the untwisted Weil complex.
The sense of the shear matters: the Bockstein on the twisted side
applied to an arithmetic Kummer class becomes cup with the
constant-field class on the untwisted side.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Index

open Function OAI.NumberTheory.Transcendence Cx Sel

abbrev Wt (F : Frame) (z : ℕ) := fiber (Hom.id _ - z • F.Φ)

namespace Kummer

open fiber

private def shear (F : Frame) (n : ℕ) : F.W.mf n ⟶ₖ (Wt F (1+n)).mf n where
  f i := {
    toFun := fun x =>
      mk (mk (fst (fst x)) (snd (fst x) - F.Φ.f _ (fst (snd x))))
        (mk (fst (snd x)) (snd (snd x)))
    map_zero' := by ext <;> simp
    map_add' := by intros; ext <;> simp; abel }
  comm _ _ := by
    ext <;> simp [add_smul,smul_sub] <;> abel

private lemma qiso_shear (F : Frame) (n : ℕ) : (shear F n).Qiso := by
  refine Hom.qiso_of_bijective _ fun i => ?_
  let g (x : ((Wt F (1+n)).mf n).E i) : (F.W.mf n).E i :=
    mk (mk (fst (fst x)) (snd (fst x) + F.Φ.f _ (fst (snd x))))
      (mk (fst (snd x)) (snd (snd x)))
  refine ⟨LeftInverse.injective (g := g) ?_, RightInverse.surjective (g := g) ?_⟩ <;>
    intro x <;> ext <;> simp [g,shear]


theorem compare {F : Frame} (hF : F.Good) (n : ℕ) [NeZero n] :
    ∃ e : ∀ i, (F.ar.mf n).H i ≃+ ((Wt F (1+n)).mf n).H i,
      ∀ a : F.ar.H 0, β _ _ (e 1 (δ _ (show 0+1=1 from rfl) a)) =
        e 2 (Frame.cupMod hF n (show 0+2=2 from rfl) a) := by
  refine ⟨fun i => AddEquiv.ofBijective _ ((qiso_shear F n).comp (hF n) i),fun a => ?_⟩
  have ha : (F.hs.mf n).H 2 (Frame.cupMod hF n (show 0+2=2 from rfl) a) =
      δ _ (show 1+1=2 from rfl) (δ _ (show 0+1=1 from rfl) (F.res.H _ a)) :=
    (AddEquiv.ofBijective _ (hF n 2)).apply_symm_apply _
  rw [AddEquiv.ofBijective_apply, AddEquiv.ofBijective_apply, Hom.comp_H (i:=2),
      AddMonoidHom.comp_apply,ha,β,AddMonoidHom.neg_apply, AddMonoidHom.comp_apply,
      ← AddMonoidHom.comp_apply ((π _).H 1), ← Hom.comp_H]
  obtain ⟨x,hx,rfl⟩ := cl_surj a
  rw [δ_cl _ hx, Hom.H_cl _ (cycle_δ_mk _ hx),
      δ_cl _ ((cycle_δ_mk _ hx).map _), ← cl_neg (cycle_δ_mk _ ((cycle_δ_mk _ hx).map _))]
  rw [Hom.H_cl _ hx, δ_cl _ (hx.map _), δ_cl _ (cycle_δ_mk _ (hx.map _)),
      Hom.H_cl _ (cycle_δ_mk _ (cycle_δ_mk _ (hx.map _)))]
  have eq : F.Φ.f 0 (F.res.f 0 x) = F.res.f 0 x := congrArg (fun f => f.f 0 x) F.comm
  congr 1
  ext
  · exact neg_zero
  · change -(0 : F.geo.E 1) = 0 - F.Φ.f 1 (-0)
    simp
  · change - - (F.res.f 1 0) = -0
    simp
  · change - - (0 - F.Φ.f 0 (F.res.f 0 (-x))) = - - F.res.f 0 x
    simp [eq]
  all_goals rfl

end Kummer
end OAI.AlgebraicGeometry.FunctionFieldBSD.Index
