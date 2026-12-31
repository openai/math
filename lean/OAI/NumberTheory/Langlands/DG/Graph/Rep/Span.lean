module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import OAI.NumberTheory.Langlands.DG.QuiverRep

/-! # Span in a representation -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.DG.Graph.Rep
open CategoryTheory Limits

variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]
variable {G H J : Graph}

/-- Fractional additive span *on indices*: if two vertices realize as equal,
the identity between them needn't be in the span. -/
inductive Span (X : G.Rep C) : {i j : G.Obj} → (X.obj i ⟶ X.obj j) → Prop
  | edge {i j} (e : G.edge i j) : X.Span (X.map e)
  | id (i) : X.Span (𝟙 (X.obj i))
  | zero {i j} : X.Span (0 : X.obj i ⟶ X.obj j)
  | add {i j} {f g : X.obj i ⟶ X.obj j} :
      X.Span f → X.Span g → X.Span (f + g)
  | neg {i j} {f : X.obj i ⟶ X.obj j} :
      X.Span f → X.Span (-f)
  | comp {i j k} {f : X.obj i ⟶ X.obj j} {g : X.obj j ⟶ X.obj k} :
      X.Span f → X.Span g → X.Span (f ≫ g)
  | inv {i j} (p : X.obj i ≅ X.obj j) :
      X.Span p.hom → X.Span p.inv

variable (X : G.Rep C) (u : Map H G)

/-- Every large vertex has a small representative, via a large span iso. And
every large span arrow on the small graph is itself in the small span. -/
structure Resolves : Prop where
  cover (i) : ∃ j, ∃ p : X.obj (u.obj j) ≅ X.obj i, X.Span p.hom
  full {i j} {f : X.obj (u.obj i) ⟶ X.obj (u.obj j)} :
    X.Span f → (X.pre u).Span f


namespace Span

variable {X} {i j : G.Obj} {f : X.obj i ⟶ X.obj j}

lemma inverse (h : X.Span f) [IsIso f] : X.Span (CategoryTheory.inv f) :=
  .inv (asIso f) h

lemma sum {ι : Type*} (s : Finset ι) (g : ι → (X.obj i ⟶ X.obj j))
    (h : ∀ k, X.Span (g k)) : X.Span (∑ k ∈ s, g k) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert a s h' ih =>
    rw [Finset.sum_insert h']
    exact .add (h a) ih

lemma translate {Y : H.Rep C} (r : G.Obj → H.Obj)
    (p : ∀ i, Y.obj (r i) ≅ X.obj i)
    (e : ∀ {i j} (a : G.edge i j),
      Y.Span ((p i).hom ≫ X.map a ≫ (p j).inv))
    (h : X.Span f) : Y.Span ((p i).hom ≫ f ≫ (p j).inv) := by
  induction h with
  | edge a => exact e a
  | id => rw [Category.id_comp, Iso.hom_inv_id]; exact .id _
  | zero => rw [zero_comp, Limits.comp_zero]; exact .zero
  | add _ _ hf hg => rw [Preadditive.add_comp, Preadditive.comp_add]; exact .add hf hg
  | neg _ hf => rw [Preadditive.neg_comp, Preadditive.comp_neg]; exact .neg hf
  | comp _ _ hf hg =>
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using hf.comp hg
  | @inv i j x _ hf =>
    simpa using (inv ((p i) ≪≫ x ≪≫ (p j).symm) hf)

lemma of_pre {i j : H.Obj} {f : X.obj (u.obj i) ⟶ X.obj (u.obj j)}
    (h : (X.pre u).Span f) : X.Span f := by
  simpa using h.translate u.obj (Y := X) (fun _ => Iso.refl _) (fun a => by
    simpa using (edge (X := X) (u.map a)))

lemma post (F : C ⥤ D) [F.Additive] (h : X.Span f) :
    (X.post F).Span (F.map f) := by
  induction h with
  | edge e => exact edge (X := X.post F) e
  | id => rw [F.map_id]; exact id (X := X.post F) _
  | zero => rw [F.map_zero]; exact .zero
  | add _ _ hf hg => rw [F.map_add]; exact hf.add hg
  | neg _ hf => rw [F.map_neg]; exact hf.neg
  | comp _ _ hf hg => rw [F.map_comp]; exact hf.comp hg
  | inv x _ hf => exact inv (X := X.post F) (F.mapIso x) hf

lemma of_post (F : C ⥤ D) [F.Additive] [F.ReflectsIsomorphisms]
    {f : (X.post F).obj i ⟶ (X.post F).obj j}
    (h : (X.post F).Span f) :
    ∃ g, X.Span g ∧ F.map g = f := by
  induction h with
  | edge e => exact ⟨_, .edge e, rfl⟩
  | id => exact ⟨_, .id _, F.map_id _⟩
  | zero => exact ⟨_, .zero, F.map_zero _ _⟩
  | add _ _ hf hg =>
    obtain ⟨f,hf,rfl⟩ := hf
    obtain ⟨g,hg,rfl⟩ := hg
    exact ⟨_, hf.add hg, F.map_add⟩
  | neg _ hf =>
    obtain ⟨f,hf,rfl⟩ := hf
    exact ⟨_, hf.neg, F.map_neg⟩
  | comp _ _ hf hg =>
    obtain ⟨f,hf,rfl⟩ := hf
    obtain ⟨g,hg,rfl⟩ := hg
    exact ⟨_, hf.comp hg, F.map_comp f g⟩
  | inv x _ hf =>
    obtain ⟨f,hf,eq⟩ := hf
    have : IsIso (F.map f) := eq.symm ▸ x.isIso_hom
    have := isIso_of_reflects_iso f F
    refine ⟨_, hf.inverse, ?_⟩
    apply (cancel_epi (F.map f)).mp
    nth_rw 2 [eq]
    rw [← F.map_comp, IsIso.hom_inv_id, F.map_id, x.hom_inv_id]

lemma iso {Y : G.Rep C} (p : X ≅ Y) (h : X.Span f) :
    Y.Span (p.inv.app i ≫ f ≫ p.hom.app j) :=
  h.translate (fun k => k) (fun k => isoAt p.symm k) (fun {i j} a => by
    change Y.Span (p.inv.app i ≫ _ ≫ p.hom.app j)
    rw [p.hom.naturality, ← Category.assoc, ← comp_app, p.inv_hom_id,
      id_app, Category.id_comp]
    exact .edge a)

end Span

lemma resolves_of (r : G.Obj → H.Obj)
    (p : ∀ i, X.obj (u.obj (r i)) ≅ X.obj i)
    (large : ∀ i, X.Span (p i).hom)
    (small : ∀ i, (X.pre u).Span (p (u.obj i)).hom)
    (edge : ∀ {i j} (e : G.edge i j),
      (X.pre u).Span ((p i).hom ≫ X.map e ≫ (p j).inv)) :
    X.Resolves u := by
  refine ⟨fun i => ⟨_, p i, large i⟩, ?_⟩
  intro i j f hf
  have he := hf.translate r (Y := X.pre u) p edge
  simpa using ((Span.inv _ (small i)).comp he).comp (small j)

variable {X u}

lemma Resolves.trans {v : Map J H} (hu : X.Resolves u) (hv : (X.pre u).Resolves v) :
    X.Resolves (v.comp u) := by
  refine ⟨fun i => ?_, fun h => hv.full (hu.full h)⟩
  obtain ⟨j,p,hp⟩ := hu.cover i
  obtain ⟨k,q,hq⟩ := hv.cover j
  exact ⟨k, q ≪≫ p, (hq.of_pre u).comp hp⟩

lemma Resolves.post (h : X.Resolves u) (F : C ⥤ D) [F.Additive] :
    (X.post F).Resolves u := by
  choose r p hp using h.cover
  apply resolves_of _ _ r (fun i => F.mapIso (p i)) (fun i => (hp i).post F)
  · exact fun i => (h.full (hp _)).post F
  · intro i j e
    have := (h.full ((hp i).comp ((Span.edge e).comp (Span.inv _ (hp j))))).post F
    rw [F.map_comp, F.map_comp] at this
    exact this

lemma Resolves.complete (h : X.Resolves u) (Y : H.Rep D)
    (F : D ⥤ C) [F.Additive] [F.ReflectsIsomorphisms]
    (p : Y.post F ≅ X.pre u)
    (faith : ∀ i j, Function.Injective (F.map (X := Y.obj i) (Y := Y.obj j))) :
    ∃ Z : G.Rep D, Nonempty (Z.post F ≅ X) ∧ Nonempty (Z.pre u ≅ Y) := by
  choose r q hq using h.cover
  have lift {i j} {f : X.obj (u.obj i) ⟶ X.obj (u.obj j)} (hf : X.Span f) :
      ∃ g : Y.obj i ⟶ Y.obj j, F.map g = p.hom.app i ≫ f ≫ p.inv.app j := by
    obtain ⟨g,_,hg⟩ := ((h.full hf).iso p.symm).of_post F
    exact ⟨g,hg⟩
  let s (i) : F.obj (Y.obj (r i)) ≅ X.obj i :=
    isoAt p (r i) ≪≫ q i
  have edge : ∀ i j (e : G.edge i j), ∃ g : Y.obj (r i) ⟶ Y.obj (r j),
      F.map g = (s i).hom ≫ X.map e ≫ (s j).inv := by
    intro i j e
    obtain ⟨g,hg⟩ := lift ((hq i).comp ((Span.edge e).comp (Span.inv _ (hq j))))
    refine ⟨g, ?_⟩
    rw [hg]
    simp only [s, Iso.trans_hom, Iso.trans_inv, Category.assoc]
    rfl
  choose z hz using edge
  let Z : G.Rep D := ⟨_, fun e => z _ _ e⟩
  refine ⟨Z, ⟨isoMk s ?_⟩, ?_⟩
  · intro i j e
    change F.map (z i j e) ≫ _ = _
    rw [hz]
    simp
  · have app : ∀ i, ∃ v : Y.obj (r (u.obj i)) ≅ Y.obj i,
        F.map v.hom = (s (u.obj i)).hom ≫ p.inv.app i := by
      intro i
      obtain ⟨g,hg⟩ := lift (hq (u.obj i))
      have hg' : F.map g = (s (u.obj i)).hom ≫ p.inv.app i := by
        rw [hg, ← Category.assoc]
        rfl
      have : IsIso (F.map g) := by rw [hg']; infer_instance
      have := isIso_of_reflects_iso g F
      exact ⟨asIso g,hg'⟩
    choose v hv using app
    refine ⟨isoMk v ?_⟩
    intro i j e
    apply faith (r (u.obj i)) j
    change F.map (z _ _ (u.map e) ≫ _) = _
    rw [F.map_comp, F.map_comp, hz, hv, hv]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact congrArg ((s _).hom ≫ ·) (p.inv.naturality e)

end OAI.NumberTheory.Langlands.DG.Graph.Rep
