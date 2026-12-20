module
public import OAI.NumberTheory.BSD.C09.Vol.ArenaAPI
import OAI.NumberTheory.BSD.C03.Nary
import OAI.NumberTheory.BSD.Cat.Grid.Cyl

/-! # Arenas: all bracketings and permutations are isomorphic -/

noncomputable section
namespace OAI.NumberTheory.BSD.C09
open ShaFiniteness Stage

variable {A : AC} [A.Tensor] {G : PhaseGroup} {T : Kernel A G} {ι : Type} [Finite ι]

namespace Arena

set_option backward.isDefEq.respectTransparency false in
private theorem std_iso_aux {w : ι → ℝ} {X : A.Bundle}
    {c : (i : ι) → (T.tape (w i)).Cut → X.Cut} (h : Valid T w X c) :
    ∃ e : AC.Bundle.tensor (fun i => T.tape (w i)) ≅ᵦ X, ∀ i U,
      e.fiber.hom.map (Obj.cyl (fun i => (T.tape (w i)).fiber) i U) = c i U := by
  induction h with
  | std => exact ⟨.refl _, fun _ _ => by simp⟩
  | single x =>
    refine ⟨AC.Bundle.tensorOne (fun _ : Unit => T.tape x), ?_⟩
    rintro ⟨⟩ U
    rw [AC.Bundle.tensorOne_fiber]
    exact Obj.map_tensorOne_cyl (X := fun _ : Unit => (T.tape x).fiber) U
  | @pair ι κ _ _ w₁ w₂ X₁ X₂ c₁ c₂ _ _ ih₁ ih₂ =>
    obtain ⟨e, he⟩ := ih₁
    obtain ⟨f, hf⟩ := ih₂
    refine ⟨(AC.Bundle.tensorSum (fun k => T.tape (Sum.elim w₁ w₂ k))).trans (e.tens f), ?_⟩
    rintro (i|j) U <;> rw [AC.Bundle.Iso.trans_fiber, AC.Bundle.tensorSum_fiber,
      AC.Bundle.Iso.tens_fiber, Obj.Iso.trans_hom, Obj.Hom.comp_map, Obj.Iso.tens_hom]
    · erw [Obj.map_tensorSum_cyl_inl (X := fun k => (T.tape (Sum.elim w₁ w₂ k)).fiber) i U,
        Obj.Hom.map_tens, he i U, Obj.Hom.map_top, Obj.Iso.range_hom]
    · erw [Obj.map_tensorSum_cyl_inr (X := fun k => (T.tape (Sum.elim w₁ w₂ k)).fiber) j U,
        Obj.Hom.map_tens, hf j U, Obj.Hom.map_top, Obj.Iso.range_hom]
  | @pull ι κ _ _ w X c _ σ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨(AC.Bundle.tensorEquiv σ (fun i => T.tape (w i))).trans e, ?_⟩
    intro i U
    simpa [Obj.Iso.trans_hom, Obj.Hom.comp_map] using he (σ i) U

private theorem std_iso (a : Arena T ι) : Nonempty ((std T a.w).Iso a) := by
  obtain ⟨e, he⟩ := std_iso_aux a.valid
  exact ⟨⟨rfl, e, fun i U => he i (U _)⟩⟩

private theorem cyl_cl (a : Arena T ι) (i) :
    ∃ f : CompleteLatticeHom (T.tape (a.w i)).Cut a.X.Cut, a.cyl i = f := by
  obtain ⟨e, he⟩ := std_iso_aux a.valid
  let g := Obj.cylCL (fun i => (T.tape (a.w i)).fiber) i
  let k := CompleteLatticeHom.OrderIso.toCompleteLatticeHom e.fiber.cut
  exact ⟨k.comp g, funext fun U => (he i U).symm⟩

end Arena

public theorem arenaAPI : ArenaAPI where
  exists_iso a b hw := by
    obtain ⟨e⟩ := a.std_iso
    have hb := b.std_iso
    rw [← hw] at hb
    obtain ⟨f⟩ := hb
    exact ⟨e.symm.trans f⟩
  rank_eq {A _ G T ι _} a := by
    obtain ⟨e⟩ := a.std_iso
    rw [← e.e.rank_eq]
    exact Obj.vol_tensor (fun i => (T.tape (a.w i)).fiber)
  cyl_sInf a i s := by
    obtain ⟨f,hf⟩ := a.cyl_cl i
    rw [hf]
    exact f.map_sInf' s
  cyl_sSup a i s := by
    obtain ⟨f,hf⟩ := a.cyl_cl i
    rw [hf]
    exact f.map_sSup' s

end OAI.NumberTheory.BSD.C09
