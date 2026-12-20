module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Probe
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.FRepExact

/-!
# Exactness test on short exact sequences
-/

public section
open Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.Probe

open FRep

variable {G : Type} [Group G]

lemma good_of_ses (D : Probe G) (n : ℕ)
    (fin : ∀ {A : FRep G}, Kill n A → Finite (D.obj A))
    (ses : ∀ {A B C : FRep G} {f : A.Hom B} {g : B.Hom C},
      Kill n A → Kill n B → Kill n C → SES f g →
      Injective (D.map f) ∧ Exact (D.map f) (D.map g) ∧ Surjective (D.map g)) :
    D.Good n := by
  have inj {A B : FRep G} (ha : Kill n A) (hb : Kill n B)
      (f : A.Hom B) (hf : Injective f.hom) : Injective (D.map f) := by
    obtain ⟨C,g,h⟩ := f.exists_ses_right hf
    exact (ses ha hb (hb.of_surjective h.surj) h).1
  have surj {A B : FRep G} (ha : Kill n A) (hb : Kill n B)
      (f : A.Hom B) (hf : Surjective f.hom) : Surjective (D.map f) := by
    obtain ⟨C,g,h⟩ := f.exists_ses_left hf
    exact (ses (ha.of_injective h.inj) ha hb h).2.2
  refine ⟨fin,surj,?_⟩
  intro A B C ha hb hc f g h
  obtain ⟨X,p,i,rfl,hp,hi⟩ := f.factor
  obtain ⟨Y,q,j,rfl,hq,hj⟩ := g.factor

  have h' : Exact i.hom q.hom := by
    intro b
    rw [← map_eq_zero_iff _ hj, ← hp.range_comp]
    exact h b
  have hx := ha.of_surjective hp
  have hy := hb.of_surjective hq
  rw [comp,comp]
  intro b
  change D.map j (D.map q b) = 0 ↔ b ∈ Set.range (D.map i ∘ D.map p)
  rw [map_eq_zero_iff _ (inj hy hc _ hj), (surj ha hx _ hp).range_comp]
  exact (ses hx hb hy ⟨hi,h',hq⟩).2.1 b

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.Probe
