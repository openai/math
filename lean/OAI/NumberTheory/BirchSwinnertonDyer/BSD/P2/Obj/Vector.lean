module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Change
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd.DayBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCatVector

/-!
# Vectors of universal realizations

Vectors in `Obj` agree with vectors at represented objects. Change and
Day are vectorial if their underlying functors are.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P2.Obj
open SharedCat
universe h

variable {P Q R : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} R]
    [Preadditive P] [Preadditive Q] [Preadditive R]
    [HasVectors P] [HasVectors Q] [HasVectors R]

instance : HasVectors (Obj P) := ⟨(reps P).obj (vunit P)⟩

instance : Vec.Push (reps P) where
  iso := Iso.refl _
  op v := Vec.mk ((reps P).map v.hom)
  law _ := (Category.id_comp _).symm

instance (F : P ⥤ Q) [F.Additive] [Vec.Push F] : Vec.Push (change F) :=
  .ofIso ((reps Q).mapIso (Vec.pushIso F))

instance (μ : BiAdd P Q R) [Vec.Prod μ] : Vec.Prod μ.day :=
  .ofIso ((reps R).mapIso (Vec.prodIso μ))

theorem vec_change_reps (F : P ⥤ Q) [F.Additive] [Vec.Push F] {X : P} (v : Vec X) :
    Vec.push (change F) (Vec.push (reps P) v) = Vec.push (reps Q) (Vec.push F v) := by
  apply Vec.ext
  change _ = (reps Q).map (Vec.push F v).hom
  rw [Vec.hom_push F, Functor.map_comp]
  rfl

theorem vec_day_reps (μ : BiAdd P Q R) [Vec.Prod μ]
    {X : P} {Y : Q} (v : Vec X) (w : Vec Y) :
    Vec.prod μ.day (Vec.push (reps P) v) (Vec.push (reps Q) w) =
      Vec.push (reps R) (Vec.prod μ v w) := by
  apply Vec.ext
  have e := μ.dayReps.naturality v.hom w.hom
  change _ ≫ 𝟙 _ = 𝟙 _ ≫ _ at e
  rw [Category.comp_id, Category.id_comp] at e
  change _ = (reps R).map (Vec.prod μ v w).hom
  rw [Vec.hom_prod μ, Functor.map_comp, ← e]
  rfl

theorem vec_change_id {X : Obj P} (v : Vec X) :
    letI := Vec.pushId P
    Vec.push (change (𝟭 P)) v = v := by
  let := Vec.pushId P
  apply Vec.ext
  change (reps P).map (𝟙 _) ≫ v.hom = v.hom
  rw [(reps P).map_id, Category.id_comp]

theorem vec_change_comp (F : P ⥤ Q) (G : Q ⥤ R)
    [F.Additive] [G.Additive] [Vec.Push F] [Vec.Push G]
    {X : Obj P} (v : Vec X) :
    letI := Vec.pushComp F G
    Vec.push (change (F ⋙ G)) v = Vec.push (change G) (Vec.push (change F) v) := by
  let := Vec.pushComp F G
  apply Vec.ext
  change (reps R).map ((Vec.pushIso G).hom ≫ G.map (Vec.pushIso F).hom) ≫
      (change (F ⋙ G)).map v.hom =
    (reps R).map (Vec.pushIso G).hom ≫
      (change G).map ((reps Q).map (Vec.pushIso F).hom ≫ (change F).map v.hom)
  rw [Functor.map_comp, Functor.map_comp, Category.assoc]
  rfl

variable [VectorSpan P] [VectorSpan Q] [VectorSpan R]

variable {X Y : Obj P}

def VecSpan (s : Set (Vec X)) : Prop :=
  ∃ (A : P) (e : (reps P).obj A ≅ X) (t : Set (Vec A)),
    Vec.Span t ∧ ∀ v ∈ t, (Vec.push (reps P) v).ap e.hom ∈ s

theorem VecSpan.detects [(reps P).Full] [(reps P).Faithful]
    {s : Set (Vec X)} {f g : X ⟶ Y}
    (hx : VecSpan s) (hy : VecSpan (Set.univ : Set (Vec Y)))
    (h : ∀ v ∈ s, v.ap f = v.ap g) : f = g := by
  obtain ⟨A,e,t,ht,hs⟩ := hx
  obtain ⟨B,d,_,hu,_⟩ := hy
  obtain ⟨f',hf⟩ := (reps P).map_surjective (e.hom ≫ f ≫ d.inv)
  obtain ⟨g',hg⟩ := (reps P).map_surjective (e.hom ≫ g ≫ d.inv)
  rw [← cancel_mono d.inv, ← cancel_epi e.hom, ← hf, ← hg]
  congr 1
  apply ht.ext hu.spanned
  intro v hv
  apply Vec.push_injective (reps P)
  rw [← Vec.push_ap, ← Vec.push_ap, hf, hg]
  simp only [Vec.ap_comp, h _ (hs _ hv)]

-- Import the full/faithful instances for `reps` to enable spanning.
variable [(reps P).Full] [(reps P).Faithful] [(reps Q).Full] [(reps Q).Faithful]
  [(reps R).Full] [(reps R).Faithful]

instance : VectorSpan (Obj P) where
  spans := VecSpan
  unit := by
    refine ⟨vunit P, Iso.refl _, _, Vec.span_one, ?_⟩
    rintro _ rfl
    apply Set.mem_singleton_iff.mpr
    apply Vec.ext
    change (reps P).map (𝟙 _) ≫ 𝟙 _ = 𝟙 _
    simp
  mono := by
    rintro _ _ _ ⟨A,e,t,h,k⟩ l
    exact ⟨A,e,t,h,fun v hv => l (k v hv)⟩
  iso := by
    rintro _ _ _ ⟨A,e,t,h,k⟩ d
    refine ⟨A,e ≪≫ d,t,h,fun v hv => ?_⟩
    exact ⟨_,k v hv,(Vec.ap_comp ..).symm⟩
  detect := VecSpan.detects

instance : Vec.SpanPush (reps P) where
  map {A t} h := ⟨A,Iso.refl _,t,h,fun v hv => ⟨v,hv,(Vec.ap_id _).symm⟩⟩

theorem spanned_iff [VectorSpanned P] (X : Obj P) :
    Vec.Spanned X ↔ (reps P).essImage X := by
  constructor
  · rintro ⟨A,e,_⟩; exact ⟨A,⟨e⟩⟩
  · rintro ⟨A,⟨e⟩⟩; exact ⟨A,e,_,Vec.span_univ _,fun _ _ => Set.mem_univ _⟩

instance (F : P ⥤ Q) [F.Additive] [Vec.Push F] [Vec.SpanPush F] :
    Vec.SpanPush (change F) where
  map := by
    rintro X s ⟨A,e,t,h,k⟩
    refine ⟨F.obj A,(change F).mapIso e,_,h.push F,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    refine ⟨_,k v hv,?_⟩
    rw [← Vec.push_ap, vec_change_reps]
    rfl

instance (μ : BiAdd P Q R) [Vec.Prod μ] [Vec.SpanProd μ] :
    Vec.SpanProd μ.day where
  map := by
    rintro X Y s t ⟨A,e,t₁,h,k⟩ ⟨B,d,t₂,h',k'⟩
    refine ⟨μ.obj A B,μ.day.iso e d,_,h.prod h' μ,?_⟩
    rintro _ ⟨v,hv,w,hw,rfl⟩
    refine ⟨_,k v hv,_,k' w hw,?_⟩
    rw [← Vec.prod_ap, vec_day_reps]
    rfl

end BSD.P2.Obj

end OAI.NumberTheory.BirchSwinnertonDyer
