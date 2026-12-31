module

public import OAI.NumberTheory.Langlands.DG.Deg

public import OAI.NumberTheory.Langlands.DG.Vec.FF

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Vec

open CategoryTheory Limits

variable {X Y Z : vec.Obj}

theorem isIso (f : X ⟶ Y) (h : ∀ n, Function.Bijective (H n f)) : IsIso f := by
  let e n := LinearEquiv.ofBijective (H n f) (h n)
  obtain ⟨g,hg⟩ := full (fun n => (e n).symm.toLinearMap)
  refine ⟨⟨g,hom_ext (fun n => ?_),hom_ext (fun n => ?_)⟩⟩
  · rw [H_comp,H_id,hg]
    exact LinearMap.ext (e n).symm_apply_apply
  · rw [H_comp,H_id,hg]
    exact LinearMap.ext (e n).apply_symm_apply

theorem realize (T : ℤ → Type) [∀ n, AddCommGroup (T n)] [∀ n, Module ℚ (T n)] :
    ∃ X : vec.Obj, Nonempty (∀ n, X.H n ≃ₗ[ℚ] T n) := by
  let G n := Gr.pure n (T n)
  let X : vec.Obj := (Gr.pi G).triv
  have sz n (x : G n) : Deg n x := rfl
  have b n : Function.Bijective (X.π n) := by
    refine ⟨(injective_iff_map_eq_zero _).mpr ?_,hsur X n⟩
    intro x e
    obtain ⟨y,_,d⟩ := (X.π_eq_zero_iff n x).mp e
    exact Subtype.ext d.symm
  let p n : X.cycles n →ₗ[ℚ] G n := Gr.proj n ∘ₗ (X.cycles n).subtype
  have c n : Function.Bijective (p n) := by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x e
      refine Subtype.ext (Gr.pi_ext (fun i => ?_))
      refine Eq.trans ?_ (map_zero (Gr.proj (G := G) i)).symm

      have d : Deg n (Gr.proj (G := G) i x.1) := Gr.deg_pi_iff.mp x.2.1 i
      by_contra nz
      cases d.unique (sz i _) nz
      exact nz e
    · intro t
      let v : ∀ i, G i := Pi.single n t
      have hv : ∀ i, Deg n (v i) := by
        intro i
        by_cases h : i = n
        · subst i; exact sz _ _
        · rw [show v i = 0 from Pi.single_eq_of_ne h _]
          exact Deg.zero ..
      exact ⟨⟨Gr.piMk v n hv,Gr.deg_piMk ..,rfl⟩,Pi.single_eq_same ..⟩
  exact ⟨X,⟨fun n => (LinearEquiv.ofBijective _ (b n)).symm.trans
    (LinearEquiv.ofBijective _ (c n))⟩⟩

end Vec
end OAI.NumberTheory.Langlands.DG
