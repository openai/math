module

public import OAI.NumberTheory.Langlands.DG.Whisk

/-!
# Coherence bookkeeping for hub construction

A layer of a dg category is itself or a category of diagrams. We record
compatibility of arrow families along layer steps: vertex evaluation
and pullback along a shape map.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.HubSlice

open CategoryTheory

-- Layer evaluation compares composites through a match.
set_option backward.isDefEq.lazyProjDelta false

abbrev Layer := Option Shape

@[instance_reducible] def layer (C : DGCat.{0}) : Layer → DGCat.{0}
  | none => C
  | some K => K ⤇ C

inductive Step : Layer → Layer → Type 1
  | vertex {K : Shape} (j : K.Obj) : Step (some K) none
  | pull {K L : Shape} (r : K.Hom L) : Step (some L) (some K)

def Step.act {k l} (t : Step k l) (C) : (layer C k).Obj ⥤ (layer C l).Obj :=
  match t with
  | .vertex j => (vert C j).h
  | .pull r => (r.pull C).h

abbrev Fam (C D) := ∀ k, (layer C k).Obj ⥤ (layer D k).Obj

variable {C D E : DGCat.{0}}

@[instance_reducible] def s (F : Strict C D) : Fam C D
  | none => F.h
  | some K => (F.post K).h

@[instance_reducible] def e (F : Enh C D) : Fam C D
  | none => F.h
  | some K => (F.post K).h

lemma s_comp (F : Strict C D) (G : Strict D E) :
    s (G.comp F) = (fun k => s F k ⋙ s G k) := by
  funext k; cases k
  · exact Strict.comp_h ..
  · simp only [s, Strict.comp_post, Strict.comp_h]

lemma e_comp (F : Enh C D) (G : Enh D E) :
    e (G.comp F) = (fun k => e F k ⋙ e G k) := by
  funext k; cases k
  · exact DGCat.Obj.comp_h ..
  · simp only [e, DGCat.Obj.comp_post, DGCat.Obj.comp_h]

lemma e_enh (F : Strict C D) : e F.enh = s F := by
  funext k; cases k <;> simp only [e,s,Strict.enh_post,Strict.enh_h]

lemma step_s (F : Strict C D) {k l} (t : Step k l) :
    t.act C ⋙ s F l = s F k ⋙ t.act D := by
  cases t <;> simp only [s, Step.act, ← Strict.comp_h]
  · rw [Strict.vert_post]
  · rw [Strict.post_pull]

-- Coherence doesn't depend on the functorial action on arrows.
def Coherent (a b : ∀ k, (layer C k).Obj → (layer D k).Obj)
    (h : ∀ k X, a k X ⟶ b k X) : Prop :=
  ∀ (k l) (t : Step k l) (X),
    Aligned (h l ((t.act C).obj X)) ((t.act D).map (h k X))

variable {a b c : ∀ k, (layer C k).Obj → (layer D k).Obj}
    {h : ∀ k X, a k X ⟶ b k X}

lemma Coherent.pre (u : Coherent a b h) (p : Strict E C) :
    Coherent _ _ (fun k X => h k ((s p k).obj X)) := by
  intro k l t X
  beta_reduce
  rw [← Functor.comp_obj, step_s]
  exact u _ _ _ _

lemma Coherent.post (u : Coherent a b h) (p : Strict D E) :
    Coherent _ _ (fun k X => (s p k).map (h k X)) :=
  fun _ _ t X => ((u _ _ t X).map _).trans (Aligned.map_eq (step_s p t) _)

lemma Coherent.comp {i : ∀ k X, b k X ⟶ c k X}
    (u : Coherent a b h) (v : Coherent b c i) :
    Coherent a c (fun k X => h k X ≫ i k X) := by
  intro k l t X
  beta_reduce
  rw [Functor.map_comp]
  exact (u _ _ t X).comp (v _ _ t X)

/-- On layers an enhanced functor induces a functor. -/
private def act (C D : DGCat.{0}) :
    ∀ k, Enh C D ⥤ ((layer C k).Obj ⥤ (layer D k).Obj)
  | none => underlying C D
  | some K => (postFunctor K C D).h ⋙ underlying _ _

private lemma coherent_act {F G : Enh C D} (r : F ⟶ G) :
    Coherent _ _ (fun k X => ((act C D k).map r).app X) := by
  intro k l t X
  have w (K : Shape) (Y : Diag K C) :
      Aligned (((act C D (some K)).map r).app Y) ((Y.pre D).h.map r) :=
    Aligned.of_eq (atV_postFunctor r Y)
  cases t with
  | vertex i =>
    exact ((w _ X).map _ |>.trans (Aligned.of_eq (atV_pre X r i))).symm
  | pull p =>
    refine (w _ _).trans (Aligned.trans ?_ ((w _ X).map _).symm)
    exact Aligned.map_eq (show (((p.pull C).obj X).pre D).h = (X.pre D).h ⋙ (p.pull D).h by
      rw [DGCat.Obj.pull_pre, Strict.comp_h]) _

def Linked (f g : Fam C D) : Prop :=
  ∃ r : ∀ k, f k ≅ g k,
    Coherent _ _ (fun k X => (r k).hom.app X) ∧
    Coherent _ _ (fun k X => (r k).inv.app X)

private lemma act_obj (F : Enh C D) : e F = fun k => (act C D k).obj F := by
  funext k; cases k <;> rfl

lemma linked {F G : Enh C D} (r : F ≅ G) : Linked (e F) (e G) := by
  rw [act_obj,act_obj]
  exact ⟨fun k => (act C D k).mapIso r, coherent_act r.hom, coherent_act r.inv⟩

end OAI.NumberTheory.Langlands.DG.HubSlice
