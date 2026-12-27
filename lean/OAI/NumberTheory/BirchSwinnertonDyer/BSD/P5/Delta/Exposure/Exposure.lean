module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.View
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Completion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Place
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.System
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Beacon

/-!
# Viewing formal faces as compatible readings

Interface between `PrefixSystem.completion` and `View`. Suppose,
for a system after realization but before completion, we can
expose finite stages and read the restriction arrows through them.
If the stages agree with the given prefix projections, then on
the completed system we have a view of the formal faces.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
noncomputable section

open CategoryTheory Limits P3.Stars P4.Rope

variable {ι : Type} {k : Schedule ι} {P : Config}

variable {t : Track k}
variable {D E : Type*} [Category* D] [Category* E]

namespace Exposure

variable {C : Type*} [Category* C] {F : C ⥤ D} {L : Ledger k D}
    {X : Test P ⥤ C}

/-- The exposure is for these realized prefixes. -/
def Marked (x : Exposure L t (X ⋙ F)) (s : PrefixSystem C) : Prop :=
  ∀ (A n), x.mark A n = F.map (s.p (X.obj A) n)

variable [HasLimitsOfShape ℕᵒᵖ D]

def glimpse (x : Exposure L t (X ⋙ F)) (s : PrefixSystem C)
    (A n) : (X ⋙ s.completion F).obj A ⟶ L.star (t.place A n) :=
  s.π F (X.obj A) n ≫ x.read A n

variable {x : Exposure L t (X ⋙ F)} {s : PrefixSystem C}
    (mark : x.Marked s) {m n : ℕ} {A B : Test P}

lemma finite : s.FiniteObs F (x.glimpse s A n) :=
  (s.finiteObs_π F _ _).post _

include mark

@[reassoc]
lemma ι_glimpse (A n) : s.ι F (X.obj A) ≫ x.glimpse s A n = x.read A n := by
  erw [glimpse,PrefixSystem.ι_π_assoc,← mark A n,Exposure.mark,Category.assoc,
    split,Category.comp_id]

lemma glimpse_write (A n) :
    x.glimpse s A n ≫ x.write A n = s.π F (X.obj A) n := by
  erw [glimpse,Category.assoc, ← Exposure.mark, mark A n, s.π_p F _ le_rfl]

lemma detect {Z : D} {g h : Z ⟶ (X ⋙ s.completion F).obj A}
    (p : ∀ n, g ≫ x.glimpse s A n = h ≫ x.glimpse s A n) : g = h := by
  refine s.hom_ext F (X:=X.obj A) (fun n => ?_)
  erw [← glimpse_write mark A n, ← Category.assoc,p,Category.assoc]

lemma glimpse_step (f : A ⟶ B) (r : L.admits (t.place A m) (t.place B n)) :
    x.glimpse s A m ≫ L.step r = (X ⋙ s.completion F).map f ≫ x.glimpse s B n := by
  refine (finite.post (L.step r)).ext (finite.pre (X.map f)) ?_
  erw [ι_glimpse_assoc mark, x.square f r, s.ι_map_assoc F, ι_glimpse mark]
  rfl

lemma glimpse_op (α) (β : X ⟶ X)
    (h : x.Compatible α (Functor.whiskerRight β F)) :
    (Functor.whiskerRight β (s.completion F)).app A ≫ x.glimpse s A n =
      x.glimpse s A n ≫ α.star (t.place A n) := by
  refine (finite.pre (β.app A)).ext (finite.post _) ?_
  erw [s.ι_map_assoc F, ι_glimpse mark, ι_glimpse_assoc mark]
  exact h A n

lemma realize {Z : D} (g : ∀ n, Z ⟶ L.star (t.place A n))
    (h : ∀ m n (r : L.admits (t.place A m) (t.place A n)), g m ≫ L.step r = g n) :
    ∃ f : Z ⟶ (X ⋙ s.completion F).obj A,
      ∀ n, f ≫ x.glimpse s A n = g n := by
  let u (n) : Z ⟶ F.obj (X.obj A) := g n ≫ x.write A n
  have step (m n) (r : L.admits (t.place A m) (t.place A n)) :
      u m ≫ F.map (s.p (X.obj A) n) = u n := by
    have sq := x.square (𝟙 A) r
    rw [(X ⋙ F).map_id,Category.id_comp] at sq
    dsimp only [u]
    erw [← mark A n,Exposure.mark,Category.assoc,← sq,Category.assoc,
      x.split_assoc,← Category.assoc,h]
  have coh : ∀ ⦃n m : ℕ⦄, n ≤ m → u m ≫ F.map (s.p (X.obj A) n) = u n := by
    intro n m e
    have often := t.often L x.span (le_refl A)
    obtain ⟨p,a,b⟩ := ((often n).and (often m)).exists
    rw [← step p m b,Category.assoc,← F.map_comp,s.step _ e,step p n a]
  refine ⟨s.lift F _ u coh,fun n => ?_⟩
  erw [glimpse,s.lift_π_assoc F]
  dsimp only [u]
  erw [Category.assoc,x.split,Category.comp_id]

omit mark in
private def beacon (mark : x.Marked s) : Beacon L t (X ⋙ s.completion F) where
  span := x.span
  read := x.glimpse s
  square f _ _ r := glimpse_step mark f r
  detect := detect mark
  realize := realize mark

variable (G : FaceLimit (X ⋙ s.completion F))
variable [HasZeroMorphisms D]

/-- The completed formal faces afford a view. -/
theorem view (sd : Subdivision (X ⋙ s.completion F)) :
    ∃ v : View L t G.diagram,
      ∀ (α : L.Operator) (β : X ⟶ X),
        x.Compatible α (Functor.whiskerRight β F) →
        v.Compatible α (G.map G (Functor.whiskerRight β (s.completion F))) := by
  obtain ⟨v,hv⟩ := (beacon mark).view G sd
  refine ⟨v,fun α β h I S a => ?_⟩
  obtain ⟨A,n,e,rfl⟩ := t.exists_place x.span a
  rw [hv A n a e]
  dsimp only [beacon]
  rw [G.map_app_proj_assoc, glimpse_op mark α β h, Category.assoc]

end Exposure

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
