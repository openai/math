module

public import OAI.NumberTheory.Langlands.DG.Arity.Basic
public import OAI.NumberTheory.Langlands.TriCat.TriAPI

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Arity

open CategoryTheory Limits

variable {C : TriCat} {X S : C}


/-- Telescope differential. For a constant idempotent, split monic. -/
private theorem mono {j : ℕ → (X ⟶ S)} (s : Sums j)
    {e : X ⟶ X} (he : e ≫ e = e) (d : S ⟶ S)
    (hd : ∀ n, j n ≫ d = j n - e ≫ j (n+1)) :
    ∃ g, d ≫ g = 𝟙 S := by
  -- Need a n - e a (n+1) = j n; choose a n = j n - sum_{k≤n} e j k.
  let b : ℕ → (X ⟶ S) := Nat.rec (j 0) (fun n t => t + j (n+1))
  have hb (n) : b (n+1) = b n + j (n+1) := rfl
  obtain ⟨g,h⟩ := s.desc (fun n => j n - e ≫ b n)
  refine ⟨g,s.ext (fun n => ?_)⟩
  rw [Category.comp_id,← Category.assoc,hd,Preadditive.sub_comp,h,Category.assoc,h,
      Preadditive.comp_sub,← Category.assoc,he,hb,Preadditive.comp_add]
  abel

private theorem cocone (e : X ⟶ X) (he : e ≫ e = e)
    {a : ℕ → (X ⟶ S)} (h : ∀ n, e ≫ a (n+1) = a n) (n) : e ≫ a 0 = a n := by
  have g m : e ≫ a m = a m := by rw [← h m,← Category.assoc,he]
  induction n with
  | zero => exact g 0
  | succ n ih => rw [ih,← h n,g]

theorem split_idem {j : ℕ → (X ⟶ S)} (s : Sums j)
    (e : X ⟶ X) (he : e ≫ e = e) :
    ∃ Y, ∃ (i : Y ⟶ X) (p : X ⟶ Y), i ≫ p = 𝟙 Y ∧ p ≫ i = e ∧ C.ext S S Y := by
  obtain ⟨d,hd⟩ := s.desc (fun n => j n - e ≫ j (n+1))
  obtain ⟨Y,q,t⟩ := C.cone d
  obtain ⟨l,hl⟩ := s.desc (fun _ => e)
  have z : d ≫ l = 0 := s.ext (fun n => by
    rw [← Category.assoc,hd,Preadditive.sub_comp,Category.assoc,hl,hl,he,sub_self,comp_zero])
  obtain ⟨i,rfl⟩ := t.desc z
  refine ⟨Y,i,j 0 ≫ q,?_,by rw [Category.assoc,hl],t.ext⟩
  obtain ⟨u,hu⟩ := t.splits (mono s he d hd)
  have a n : e ≫ j (n+1) ≫ q = j n ≫ q := by
    symm; apply sub_eq_zero.mp
    rw [← Category.assoc,← Preadditive.sub_comp,← hd,Category.assoc,t.comp,comp_zero]
  have k : q ≫ i ≫ j 0 ≫ q = q := s.ext (fun n => by
    rw [← Category.assoc q,← Category.assoc,hl]; exact cocone e he (a := fun n => j n ≫ q) a n)
  rw [← Category.id_comp (i ≫ _),← hu,Category.assoc,k]

theorem split [HasCoproducts.{0} C] (e : X ⟶ X) (he : e ≫ e = e) :
    ∃ Y, ∃ (i : Y ⟶ X) (p : X ⟶ Y), i ≫ p = 𝟙 Y ∧ p ≫ i = e := by
  obtain ⟨_,_,_,u,v,_⟩ := split_idem (sigma_sums (fun _ => X)) e he
  exact ⟨_,_,_,u,v⟩

end Arity
end OAI.NumberTheory.Langlands.DG
