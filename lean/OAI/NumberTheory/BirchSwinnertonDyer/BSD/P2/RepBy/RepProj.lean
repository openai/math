module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy.RepDay

/-!
# Carving a projection out of a representative

The subobject presented by a split mono is represented by the image
of the associated projector. The property of representing a particular
subobject survives change of base and exterior products.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy

open _root_.CategoryTheory CategoryTheory Limits SharedCat

universe h

variable {P Q R : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} R]
  [Preadditive P] [Preadditive Q] [Preadditive R]
variable {X X' : Obj P} {Y Y' : Obj Q} {x : P} {y : Q}

/-- e on the representative projects onto the subobject exhibited by i. -/
def Projects (r : RepBy X x) (i : X' ⟶ X) (e : x ⟶ x) : Prop :=
  ∃ p : X ⟶ X', i ≫ p = 𝟙 _ ∧ r.Rel r (p ≫ i) e

lemma exists_projects (r : RepBy X x) (i : X' ⟶ X) [IsSplitMono i] :
    ∃ e, r.Projects i e :=
  ⟨_,retraction i,IsSplitMono.id i,r.rel_send ..⟩

namespace Projects

lemma id (r : RepBy X x) (i : X' ⟶ X) [IsIso i] : r.Projects i (𝟙 _) :=
  ⟨inv i,IsIso.hom_inv_id _, by rw [IsIso.inv_hom_id]; exact Rel.id _⟩

variable {r : RepBy X x} {i : X' ⟶ X} {e : x ⟶ x} (h : r.Projects i e)
include h

lemma idem : e ≫ e = e := by
  obtain ⟨p,m,s⟩ := h
  have a := s.comp s
  rw [Category.assoc, ← Category.assoc i, m, Category.id_comp] at a
  exact a.unique s

lemma eq_id [Epi i] : e = 𝟙 _ := by
  obtain ⟨p,m,s⟩ := h
  have l : p ≫ i = 𝟙 _ := by
    rw [← cancel_epi i, ← Category.assoc,m,Category.id_comp,Category.comp_id]
  rw [l] at s
  exact s.unique (Rel.id _)

lemma id_zero (he : e = 0) : 𝟙 X' = 0 := by
  obtain ⟨p,m,s⟩ := h
  subst e
  have a := s.inject (Rel.zero ..)
  have hp : p = 0 := by
    rw [← Category.comp_id p, ← m, ← Category.assoc,a,zero_comp]
  rw [← m,hp,comp_zero]

lemma split_rep {x' : P} (ι : x' ⟶ x) (π : x ⟶ x')
    (he : π ≫ ι = e) (he' : ι ≫ π = 𝟙 _) :
    ∃ r' : RepBy X' x', r'.Rel r i ι := by
  obtain ⟨p,m,s⟩ := h
  subst e
  let w : RepBy X' x' := ⟨{
    hom := i ≫ r.iso.hom ≫ (reps P).map π
    inv := (reps P).map ι ≫ r.iso.inv ≫ p
    hom_inv_id := by
      simp only [Category.assoc]
      rw [← Functor.map_comp_assoc, s.inv_assoc, Iso.hom_inv_id_assoc,
        ← Category.assoc, ← Category.assoc,m,Category.id_comp,m]
    inv_hom_id := by
      simp only [Category.assoc]
      rw [← Category.assoc p, s.hom_assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp,
        ← Functor.map_comp, Category.assoc, he', Category.comp_id, he',
        CategoryTheory.Functor.map_id] }⟩
  refine ⟨w,?_⟩
  change _ = (i ≫ _ ≫ _) ≫ _
  rw [Category.assoc,Category.assoc,← Functor.map_comp, ← s.hom,
    ← Category.assoc,← Category.assoc,m,Category.id_comp]

lemma change (F : P ⥤ Q) [F.Additive] :
    (r.change F).Projects ((Obj.change F).map i) (F.map e) := by
  obtain ⟨p,m,s⟩ := h
  refine ⟨(Obj.change F).map p, ?_, ?_⟩
  · rw [← Functor.map_comp,m,CategoryTheory.Functor.map_id]
  · rw [← Functor.map_comp]
    exact s.change F

lemma day (μ : BiAdd P Q R) {r' : RepBy Y y} {i' : Y' ⟶ Y} {e' : y ⟶ y}
    (h' : r'.Projects i' e') :
    (r.day r' μ).Projects (μ.day.map i i') (μ.map e e') := by
  obtain ⟨p,m,s⟩ := h
  obtain ⟨q,n,t⟩ := h'
  refine ⟨μ.day.map p q, ?_, ?_⟩
  · rw [← BiAdd.map_comp,m,n,BiAdd.map_id]
  · rw [← BiAdd.map_comp]
    exact s.day μ t

lemma iso {Z Z' : Obj P} {z : P} {r' : RepBy Z z} {i' : Z' ⟶ Z} {e' : z ⟶ z}
    (a : X ≅ Z) (b : X' ≅ Z') (c : x ≅ z) (hc : r.Rel r' a.hom c.hom)
    (hi : i ≫ a.hom = b.hom ≫ i')
    (he : e ≫ c.hom = c.hom ≫ e') : r'.Projects i' e' := by
  obtain ⟨p,m,s⟩ := h
  refine ⟨a.inv ≫ p ≫ b.hom, ?_, ?_⟩
  · rw [← cancel_epi b.hom,← Category.assoc,← hi,Category.assoc,Iso.hom_inv_id_assoc,
      ← Category.assoc,m,Category.id_comp,Category.comp_id]
  · have u := (Rel.symm hc).comp (s.comp hc)
    rw [Category.assoc p,hi,he,Iso.inv_hom_id_assoc] at u
    rw [Category.assoc,Category.assoc]
    exact u

end Projects

/-- Recovering a naturality square on the projected pieces. -/
lemma Rel.via_inclusion {Z Z' : Obj P} {z z' x' : P}
    {r : RepBy X x} {r' : RepBy X' x'}
    {s : RepBy Z z} {s' : RepBy Z' z'}
    {f : X ⟶ Z} {a : x ⟶ z} {f' : X' ⟶ Z'} {a' : x' ⟶ z'}
    {i : X' ⟶ X} {ii : x' ⟶ x} {j : Z' ⟶ Z} {jj : z' ⟶ z} [Mono jj]
    (h : r.Rel s f a) (hi : r'.Rel r i ii) (hj : s'.Rel s j jj)
    (hf : i ≫ f = f' ≫ j) (ha : ii ≫ a = a' ≫ jj) :
    r'.Rel s' f' a' := by
  have p := hi.comp h
  rw [hf, ha] at p
  have u := r'.rel_send s' f'
  rw [← (cancel_mono jj).mp ((u.comp hj).unique p)]
  exact u

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy
