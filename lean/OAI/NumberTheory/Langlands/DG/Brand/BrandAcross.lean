module

public import OAI.NumberTheory.Langlands.DG.Brand.BrandWhisk

/-!
# Carrying arrows across isomorphism words
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Brand

open CategoryTheory

section

variable {C D : Type*} [Category* C] [Category* D]
variable {x y x' y' x'' y'' z z' : C} {f : x ⟶ y} {g : x' ⟶ y'} {k : x'' ⟶ y''}

structure Across (a b : Brand C) (f : x ⟶ y) (g : x' ⟶ y') : Prop where
  left : a.Fits x x'
  right : b.Fits y y'
  comm : f ≫ right.iso.hom = left.iso.hom ≫ g

variable {a b a' b' : Brand C}

lemma Fits.eq_iso (h : a.Fits x y) (e : x ≅ y) (he : sig e = a) :
    h.iso = e :=
  injective (h.sig_iso.trans he.symm)

lemma across (e : x ≅ x') (d : y ≅ y') :
    Across (sig e) (sig d) f g ↔ f ≫ d.hom = e.hom ≫ g := by
  constructor
  · rintro ⟨a,b,c⟩
    rwa [a.eq_iso e rfl, b.eq_iso d rfl] at c
  · intro h
    refine ⟨fits e, fits d, ?_⟩
    rwa [(fits e).eq_iso e rfl, (fits d).eq_iso d rfl]

lemma Across.symm (h : Across a b f g) : Across a⁻¹ b⁻¹ g f := by
  have hl := h.left
  rw [←hl.sig_iso, ←h.right.sig_iso, ←sig_symm, ←sig_symm, across]
  simp only [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, h.comm]
  exact (Iso.inv_hom_id_assoc hl.iso _).symm

lemma Across.trans (h : Across a b f g) (i : Across a' b' g k) :
    Across (a*a') (b*b') f k := by
  have hl := h.left
  have il := i.left
  rw [←hl.sig_iso, ←h.right.sig_iso, ←il.sig_iso, ←i.right.sig_iso,
    ←sig_trans, ←sig_trans, across, Iso.trans_hom, Iso.trans_hom,
    ←Category.assoc, h.comm, Category.assoc, i.comm, ←Category.assoc]

lemma Across.refl (f : x ⟶ y) : Across 1 1 f f := by
  have h := (across (f := f) (g := f) (Iso.refl x) (Iso.refl y)).mpr (by simp)
  simpa using h

lemma Across.aligned (h : Aligned f g) : Across 1 1 f g := by
  cases h
  exact .refl _

lemma Across.adapt {u : z ⟶ z'} (h : Across a b f g) (p : Aligned f k)
    (q : Aligned g u) : Across a b k u := by
  cases p; cases q; exact h

lemma Across.unique {g' : x' ⟶ y'} (h : Across a b f g) (i : Across a b f g') :
    g = g' :=
  (cancel_epi _).mp (h.comm.symm.trans i.comm)

lemma Across.comp {c : Brand C} {u : y ⟶ z} {v : y' ⟶ z'}
    (h : Across a b f g) (i : Across b c u v) :
    Across a c (f ≫ u) (g ≫ v) :=
  ⟨h.left, i.right, by rw [Category.assoc,i.comm,←Category.assoc,h.comm,Category.assoc]⟩

lemma Fits.id (h : a.Fits x y) : Across a a (𝟙 x) (𝟙 y) :=
  ⟨h,h,by simp⟩

lemma Across.add [Preadditive C] {u : x ⟶ y} {v : x' ⟶ y'}
    (h : Across a b f g) (i : Across a b u v) : Across a b (f+u) (g+v) :=
  ⟨h.left,h.right,by rw [Preadditive.add_comp, Preadditive.comp_add,h.comm,i.comm]⟩

lemma Across.map (h : Across a b f g) (F : C ⥤ D) :
    Across (Brand.map F a) (Brand.map F b) (F.map f) (F.map g) := by
  have hl := h.left
  rw [←hl.sig_iso, ←h.right.sig_iso, ←sig_map, ←sig_map, across,
    Functor.mapIso_hom,Functor.mapIso_hom, ←F.map_comp, ←F.map_comp,h.comm]

lemma Fits.reach (h : a.Fits x x') (i : b.Fits y y') (f : x ⟶ y) :
    ∃ g : x' ⟶ y', Across a b f g :=
  ⟨h.iso.inv ≫ f ≫ i.iso.hom,h,i,by simp⟩

lemma Fits.source (h : a.Fits x x') (i : b.Fits y y') (g : x' ⟶ y') :
    ∃ f : x ⟶ y, Across a b f g := by
  obtain ⟨f,u⟩ := h.symm.reach i.symm g
  exact ⟨f,by simpa using u.symm⟩

lemma Across.sig_iff (h : a.Fits x x') (i : b.Fits y y') (f : x ≅ y) (g : x' ≅ y') :
    Across a b f.hom g.hom ↔ sig f * b = a * sig g := by
  rw [←h.sig_iso, ←i.sig_iso, across, square]

end

variable {C D E : DGCat.{0}} {K : Shape}

lemma Across.push {a b : Brand C.Obj} {x y x' y'} {f : x ⟶ y} {g : x' ⟶ y'}
    (h : Across a b f g) (F : Enh C D) :
    Across (Brand.push F a) (Brand.push F b) (F.h.map f) (F.h.map g) :=
  h.map F.h

lemma Across.vertex {a b : Brand (Diag K C)} {x y x' y'} {f : x ⟶ y} {g : x' ⟶ y'}
    (h : Across a b f g) (i : K.Obj) :
    Across (Brand.vertex i a) (Brand.vertex i b) (atV f i) (atV g i) :=
  h.map _

lemma Across.post {a b : Brand (Diag K C)} {x y x' y'} {f : x ⟶ y} {g : x' ⟶ y'}
    (h : Across a b f g) (F : Enh C D) :
    Across (Brand.post F a) (Brand.post F b) (postMap F f) (postMap F g) :=
  (h.push (F.post K)).adapt (postMap_aligned F f).symm (postMap_aligned F g).symm

lemma Across.pre {a b : Brand (Enh C D)} {x y x' y'} {f : x ⟶ y} {g : x' ⟶ y'}
    (h : Across a b f g) (w : Diag K C) :
    Across (Brand.pre w a) (Brand.pre w b) (preMap w f) (preMap w g) :=
  (h.map (w.pre D).h).adapt (preMap_aligned w f).symm (preMap_aligned w g).symm

lemma vertex_natural {F G : Enh C D} {a} (ha : Fits a F G)
    {x y : C.Obj} (u : x ⟶ y) :
    Across (vertex x a) (vertex y a) (F.h.map u) (G.h.map u) := by
  obtain ⟨e,rfl⟩ := ha
  rw [←sig_vertex, ←sig_vertex, across]
  exact atV_nat e.hom u

lemma natural_vertex {F G : Enh C D} (f : F ⟶ G)
    {x y} {a : Brand C.Obj} (ha : Fits a x y) :
    Across (push F a) (push G a) (atV f x) (atV f y) := by
  obtain ⟨e,rfl⟩ := ha
  rw [push,push, ←sig_map, ←sig_map, across]
  exact (atV_nat f e.hom).symm

lemma post_natural {F G : Enh C D} {a} (ha : Fits a F G)
    {x y : Diag K C} (u : x ⟶ y) :
    Across (pre x a) (pre y a) (postMap F u) (postMap G u) := by
  obtain ⟨e,rfl⟩ := ha
  rw [←sig_pre, ←sig_pre, across]
  exact post_pre_comm e.hom u

lemma pre_natural {F G : Enh C D} (f : F ⟶ G)
    {x y} {a : Brand (Diag K C)} (ha : Fits a x y) :
    Across (post F a) (post G a) (preMap x f) (preMap y f) := by
  obtain ⟨e,rfl⟩ := ha
  rw [←sig_post, ←sig_post, across]
  exact (post_pre_comm f e.hom).symm

end OAI.NumberTheory.Langlands.DG.Brand
