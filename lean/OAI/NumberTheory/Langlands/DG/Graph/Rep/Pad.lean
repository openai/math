module

public import OAI.NumberTheory.Langlands.DG.Graph.Rep.Span

/-!
# Finite padding

Variant of `Span`'s extension criterion. In restricting generators to a
subquiver, instead of replacement up to isomorphism, allow retractions
of finite tuples.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.DG.Graph.Rep

open CategoryTheory

variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]

namespace Pad

/-- Coordinate description of `x` as a retract of `r`. -/
structure Frame {ι : Type} [Fintype ι] (r : ι → C) (x : C) where
  put (i : ι) : r i ⟶ x
  get (i : ι) : x ⟶ r i
  total : ∑ i, get i ≫ put i = 𝟙 x

def Splits {ι : Type} [Fintype ι] (r : ι → C) : Prop :=
  ∀ p : ∀ i j, r i ⟶ r j, (∀ i j, ∑ k, p i k ≫ p k j = p i j) →
    ∃ x, ∃ a : Frame r x, ∀ i j, a.put i ≫ a.get j = p i j

namespace Frame

variable {ι : Type} [Fintype ι] {r : ι → C} {x y : C}

def post (a : Frame r x) (F : C ⥤ D) [F.Additive] :
    Frame (fun i => F.obj (r i)) (F.obj x) where
  put i := F.map (a.put i)
  get i := F.map (a.get i)
  total := by simp only [← F.map_comp, ← F.map_sum, a.total, F.map_id]

def pre (a : Frame r x) {s} (p : ∀ i, s i ≅ r i) : Frame s x where
  put i := (p i).hom ≫ a.put i
  get i := a.get i ≫ (p i).inv
  total := by simpa only [Category.assoc, Iso.inv_hom_id_assoc] using a.total

lemma expand_src (a : Frame r x) (f : x ⟶ y) : ∑ i, a.get i ≫ a.put i ≫ f = f := by
  simp only [← Category.assoc, ← Preadditive.sum_comp, a.total, Category.id_comp]

lemma expand_tgt (b : Frame r y) (f : x ⟶ y) : ∑ i, f ≫ b.get i ≫ b.put i = f := by
  rw [← Preadditive.comp_sum, b.total, Category.comp_id]

lemma idempotent (a : Frame r x) (i j) :
    ∑ k, (a.put i ≫ a.get k) ≫ a.put k ≫ a.get j = a.put i ≫ a.get j := by
  simp only [Category.assoc, ← Preadditive.comp_sum, a.expand_src]

lemma ext_src (a : Frame r x) {f g : x ⟶ y}
    (h : ∀ i, a.put i ≫ f = a.put i ≫ g) : f = g := by
  rw [← a.expand_src f, ← a.expand_src g]
  simp only [h]

lemma compare (a : Frame r x) (b : Frame r y)
    (h : ∀ i j, a.put i ≫ a.get j = b.put i ≫ b.get j) :
    ∃ e : x ≅ y, (∀ i, a.put i ≫ e.hom = b.put i) ∧ ∀ i, a.get i = e.hom ≫ b.get i := by
  have step {x y} (a : Frame r x) (b : Frame r y)
      (h : ∀ i j, a.put i ≫ a.get j = b.put i ≫ b.get j) :
      ∃ f, ∀ i, a.put i ≫ f = b.put i := by
    refine ⟨∑ j, a.get j ≫ b.put j, fun i => ?_⟩
    rw [Preadditive.comp_sum]
    simp only [← Category.assoc, h]
    simp only [Category.assoc, b.expand_tgt]
  obtain ⟨f,hf⟩ := step a b h
  obtain ⟨g,hg⟩ := step b a fun i j => (h i j).symm
  have fg : f ≫ g = 𝟙 _ := a.ext_src fun i => by rw [← Category.assoc, hf, hg, Category.comp_id]
  have gf : g ≫ f = 𝟙 _ := b.ext_src fun i => by rw [← Category.assoc, hg, hf, Category.comp_id]
  refine ⟨⟨f, g, fg, gf⟩, hf, fun i => a.ext_src (fun j => ?_)⟩
  rw [h, ← Category.assoc]
  rw [hf]

variable (F : D ⥤ C) [F.Additive]

/-- Lift a finite splitting to a splitting upstairs. -/
lemma lift {s : ι → D} (a : Frame (fun i => F.obj (s i)) x)
    (lift : ∀ i j, ∃ g : s i ⟶ s j, F.map g = a.put i ≫ a.get j)
    (faith : ∀ i j, Function.Injective (F.map (X := s i) (Y := s j)))
    (split : Splits s) :
    ∃ y, ∃ b : Frame s y, ∃ e : F.obj y ≅ x,
      (∀ i, F.map (b.put i) ≫ e.hom = a.put i) ∧
      ∀ i, F.map (b.get i) = e.hom ≫ a.get i := by
  choose p hp using lift
  obtain ⟨y,b,hb⟩ := split p (fun i j => faith _ _ (by
    simp only [F.map_sum, F.map_comp, hp, a.idempotent]))
  obtain ⟨e,he,he'⟩ := (b.post F).compare a fun i j => by
    change F.map (b.put i) ≫ F.map (b.get j) = _
    rw [← F.map_comp, hb, hp]
  exact ⟨y, b, e, he, he'⟩

variable {s : ι → D} {u v : D}

lemma lift_src (a : Frame s u) {f : F.obj u ⟶ F.obj v}
    (lift : ∀ i, ∃ g : s i ⟶ v, F.map g = F.map (a.put i) ≫ f) :
    ∃ g, F.map g = f := by
  choose h hh using lift
  refine ⟨∑ i, a.get i ≫ h i, ?_⟩
  simp only [F.map_sum, F.map_comp, hh]
  exact (a.post F).expand_src f

lemma lift_tgt (a : Frame s v) {f : F.obj u ⟶ F.obj v}
    (lift : ∀ i, ∃ g : u ⟶ s i, F.map g = f ≫ F.map (a.get i)) :
    ∃ g, F.map g = f := by
  choose h hh using lift
  refine ⟨∑ i, h i ≫ a.put i, ?_⟩
  simp only [F.map_sum, F.map_comp, hh, Category.assoc]
  exact (a.post F).expand_tgt f

end Frame

end Pad

open Pad
variable {G H : Graph}

/-- Each vertex in `G` is a retract of a finite tuple of vertices from
the small quiver `H`. Edge matrices and changes on `H` are small spans. -/
def Padded (X : G.Rep C) (u : H.Map G) : Prop :=
  ∃ (n : G.Obj → ℕ) (r : ∀ x, Fin (n x) → H.Obj)
    (a : ∀ x, Frame (fun i => X.obj (u.obj (r x i))) (X.obj x)),
    (∀ x i j, (X.pre u).Span ((a x).put i ≫ (a x).get j)) ∧
    (∀ x y (e : G.edge x y) i j,
      (X.pre u).Span ((a x).put i ≫ X.map e ≫ (a y).get j)) ∧
    ∀ x i, (X.pre u).Span ((a (u.obj x)).put i)

variable {X : G.Rep C} {u : H.Map G}

lemma Padded.post (h : X.Padded u) (F : C ⥤ D) [F.Additive] :
    (X.post F).Padded u := by
  obtain ⟨n,r,a,idem,edge,small⟩ := h
  refine ⟨n, r, fun x => (a x).post F, ?_, ?_, fun x i => (small x i).post F⟩
  · intro x i j
    have := (idem x i j).post F
    rw [F.map_comp] at this
    exact this
  · intro x y e i j
    have := (edge x y e i j).post F
    rw [F.map_comp, F.map_comp] at this
    exact this

lemma Padded.complete (h : X.Padded u) (Y : H.Rep D)
    (F : D ⥤ C) [F.Additive] [F.ReflectsIsomorphisms]
    (p : Y.post F ≅ X.pre u)
    (faith : ∀ i j, Function.Injective (F.map (X := Y.obj i) (Y := Y.obj j)))
    (split : ∀ n (r : Fin n → H.Obj), Splits (fun i => Y.obj (r i))) :
    ∃ Z : G.Rep D, Nonempty (Z.post F ≅ X) ∧ Nonempty (Z.pre u ≅ Y) := by
  obtain ⟨n,r,a,idem,edge,small⟩ := h
  let q (i) : F.obj (Y.obj i) ≅ X.obj (u.obj i) := isoAt p i
  have lift {i j} {f : X.obj (u.obj i) ⟶ X.obj (u.obj j)} (hf : (X.pre u).Span f) :
      ∃ g : Y.obj i ⟶ Y.obj j, F.map g = (q i).hom ≫ f ≫ (q j).inv := by
    obtain ⟨g,_,hg⟩ := (hf.iso p.symm).of_post F
    exact ⟨g,hg⟩
  choose z b t put get using fun x =>
    ((a x).pre (fun i => q (r x i))).lift F
      (fun i j => by
        change ∃ g, F.map g =
          ((q _).hom ≫ (a x).put i) ≫ ((a x).get j ≫ (q _).inv)
        simpa only [Category.assoc] using lift (idem x i j))
      (fun _ _ => faith _ _) (split _ (r x))
  change ∀ x i, F.map _ ≫ _ = (q _).hom ≫ (a x).put i at put
  change ∀ x i, _ = _ ≫ (a x).get i ≫ (q _).inv at get
  have edge' : ∀ x y (e : G.edge x y), ∃ g,
      F.map g = (t x).hom ≫ X.map e ≫ (t y).inv := by
    intro x y e
    apply (b x).lift_src F
    intro i
    rw [← Category.assoc, put]
    apply (b y).lift_tgt F
    intro j
    rw [get]
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using lift (edge x y e i j)
  choose w hw using edge'
  let Z : G.Rep D := ⟨z, fun e => w _ _ e⟩
  refine ⟨Z, ⟨isoMk t ?_⟩, ?_⟩
  · intro x y e
    change F.map (w _ _ e) ≫ _ = _
    rw [hw]
    simp
  have app (i) : ∃ v : z (u.obj i) ≅ Y.obj i,
      F.map v.hom = (t (u.obj i)).hom ≫ (q i).inv := by
    obtain ⟨g,hg⟩ : ∃ g, F.map g = (t (u.obj i)).hom ≫ (q i).inv := by
      apply (b (u.obj i)).lift_src F
      intro j
      rw [← Category.assoc, put, Category.assoc]
      exact lift (small i j)
    have : IsIso (F.map g) := by rw [hg]; infer_instance
    have := isIso_of_reflects_iso g F
    exact ⟨asIso g,hg⟩
  choose v hv using app
  refine ⟨isoMk v ?_⟩
  intro i j e
  change w _ _ (u.map e) ≫ _ = _
  apply (b (u.obj i)).ext_src
  intro k
  apply faith (r _ k) j
  simp only [F.map_comp, hw, hv, Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg (fun g => _ ≫ _ ≫ g) (p.inv.naturality e)

end OAI.NumberTheory.Langlands.DG.Graph.Rep
