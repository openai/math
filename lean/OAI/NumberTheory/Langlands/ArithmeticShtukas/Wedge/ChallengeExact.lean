module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Challenge
public import OAI.NumberTheory.Langlands.DG.DGCat.Biprod
import OAI.NumberTheory.Langlands.DG.Cofiber
import OAI.NumberTheory.Langlands.DG.DGCat.PiStable
import OAI.NumberTheory.Langlands.TriSum

/-!
# Test operations and exact sequences

Two exactness results.

* For every arrow of representations we can choose *one* cone representation,
  with an extension also after testing. Use the category of enhanced arrows.
  No need for functorial cones on squares or preservation of a strict choice.
* The sum of two representations tests additively (up to isomorphism).
  Use the exact binary sum functor from a product category.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
open CategoryTheory Limits DG DG.Graph.Rep

variable {G : DG.Graph}

-- Avoid expensive elaborator projection unfolding on DG diagram endpoints
set_option backward.isDefEq.lazyProjDelta false

section Cone

variable {D : DGCat.{0}} [Stable D]
    {x y : G.Rep D.Obj} {q : Challenge G}

lemma Challenge.OK.strict {C : DGCat.{0}} [Stable C] (h : q.OK) (F : Strict D C)
    (x : G.Rep D.Obj) {y : G.Rep C.Obj} (i : x.post F.h ≅ y) :
    Nonempty (F.obj (q.val x) ≅ q.val y) :=
  ⟨(h.post F.h F.exact x).some.symm ≪≫ (h.iso i).some⟩

lemma Challenge.OK.cone (h : q.OK) (f : x ⟶ y) :
    ∃ (z : G.Rep D.Obj) (g : y ⟶ z),
      (∀ i, D.triCat.tri (f.app i) (g.app i)) ∧
      D.triCat.ext (q.val x) (q.val y) (q.val z) := by
  let p i := arrow.mk (f.app i)
  choose w hw hw' using fun i j (e : G.edge i j) =>
    arrow.full (p i) (p j) (x.map e) (y.map e) (by
      rw [arrow.mk_arr, arrow.mk_arr]
      exact (f.naturality e).symm)
  let v : G.Rep (Diag arrow D) := ⟨p,fun e => w _ _ e⟩
  let dom := vert D (K := arrow) false
  let cod := arrow.cod D
  let C := arrow.cofiber D
  let z := v.post C.h
  let a : v.post dom.h ≅ x := isoMk (fun _ => Iso.refl _) (fun e =>
    (Category.comp_id _).trans ((hw _ _ e).trans (Category.id_comp _).symm))
  let b : v.post cod.h ≅ y := isoMk (fun _ => Iso.refl _) (fun e =>
    (Category.comp_id _).trans ((hw' _ _ e).trans (Category.id_comp _).symm))
  let g : y ⟶ z :=
    { app i := (arrow.ι D).app (p i)
      naturality {i j} e := by
        rw [← hw' i j e]
        exact (arrow.ι D).naturality (w i j e) }
  refine ⟨z, g, ?_, ?_⟩
  · intro i
    have t := arrow.cofiber_tri (p i)
    rw [arrow.mk_arr] at t
    exact t
  · exact (arrow.cofiber_tri (q.val v)).ext.of_iso
      (h.strict dom v a).some (h.strict cod v b).some (h.strict C v (.refl _)).some

end Cone

section Pair

variable {A B : Type} [SmallCategory A] [Preadditive A]
    [SmallCategory B] [Preadditive B] {X Y Z : A}

/-- Product via the indicated projections. -/
def Prongs (f : Z ⟶ X) (g : Z ⟶ Y) : Prop :=
  ∃ (i : X ⟶ Z) (j : Y ⟶ Z), i ≫ f = 𝟙 _ ∧ i ≫ g = 0 ∧
    j ≫ f = 0 ∧ j ≫ g = 𝟙 _ ∧ f ≫ i + g ≫ j = 𝟙 _

namespace Prongs
open Preadditive
variable {f : Z ⟶ X} {g : Z ⟶ Y} (p : Prongs f g) {W : A}
include p

lemma map (F : A ⥤ B) [F.Additive] : Prongs (F.map f) (F.map g) := by
  obtain ⟨i,j,a,b,c,d,h⟩ := p
  exact ⟨F.map i,F.map j, by rw [← F.map_comp,a,F.map_id],
    by rw [← F.map_comp,b,F.map_zero], by rw [← F.map_comp,c,F.map_zero],
    by rw [← F.map_comp,d,F.map_id],
    by rw [← F.map_comp, ← F.map_comp, ← F.map_add, h, F.map_id]⟩

lemma lift (s : W ⟶ X) (t : W ⟶ Y) :
    ∃ h : W ⟶ Z, h ≫ f = s ∧ h ≫ g = t := by
  obtain ⟨i,j,a,b,c,d,_⟩ := p
  exact ⟨s ≫ i + t ≫ j, by simp [add_comp,a,c], by simp [add_comp,b,d]⟩

lemma ext {h k : W ⟶ Z} (x : h ≫ f = k ≫ f) (y : h ≫ g = k ≫ g) : h = k := by
  obtain ⟨_,_,_,_,_,_,t⟩ := p
  rw [← Category.comp_id h, ← Category.comp_id k, ← t, comp_add, comp_add]
  simp only [← Category.assoc,x,y]

end Prongs

/-- Product of two representations. -/
def Twin (z x y : G.Rep A) : Prop :=
  ∃ (f : z ⟶ x) (g : z ⟶ y), ∀ i, Prongs (f.app i) (g.app i)

variable {z x y z' x' y' : G.Rep A}

lemma Twin.post (t : Twin z x y) (F : A ⥤ B) [F.Additive] :
    Twin (z.post F) (x.post F) (y.post F) := by
  obtain ⟨f,g,p⟩ := t
  exact ⟨(postF F).map f, (postF F).map g, fun i => (p i).map F⟩

private lemma project {f : z ⟶ x} {g : z ⟶ y} (p : ∀ i, Prongs (f.app i) (g.app i))
    (s : z' ⟶ x) (t : z' ⟶ y) :
    ∃ h : z' ⟶ z, h ≫ f = s ∧ h ≫ g = t := by
  choose h hf hg using fun i => (p i).lift (s.app i) (t.app i)
  refine ⟨⟨h, ?_⟩, hom_ext hf, hom_ext hg⟩
  intro i j e
  apply (p j).ext
  · rw [Category.assoc, hf, Category.assoc, f.naturality, ← Category.assoc, hf, s.naturality]
  · rw [Category.assoc, hg, Category.assoc, g.naturality, ← Category.assoc, hg, t.naturality]

private lemma point_ext {f : z ⟶ x} {g : z ⟶ y}
    (p : ∀ i, Prongs (f.app i) (g.app i)) {h k : z' ⟶ z}
    (x : h ≫ f = k ≫ f) (y : h ≫ g = k ≫ g) : h = k :=
  hom_ext fun i => (p i).ext (congrArg (·.app i) x) (congrArg (·.app i) y)

lemma Twin.iso (t : Twin z x y) (t' : Twin z' x' y') (a : x ≅ x') (b : y ≅ y') :
    Nonempty (z ≅ z') := by
  obtain ⟨f,g,p⟩ := t
  obtain ⟨f',g',p'⟩ := t'
  obtain ⟨h,hf,hg⟩ := project p' (f ≫ a.hom) (g ≫ b.hom)
  obtain ⟨k,kf,kg⟩ := project p (f' ≫ a.inv) (g' ≫ b.inv)
  refine ⟨⟨h,k,point_ext p ?_ ?_,point_ext p' ?_ ?_⟩⟩
  · rw [Category.assoc, kf, ← Category.assoc, hf]; simp
  · rw [Category.assoc, kg, ← Category.assoc, hg]; simp
  · rw [Category.assoc, hf, ← Category.assoc, kf]; simp
  · rw [Category.assoc, hg, ← Category.assoc, kg]; simp

end Pair

section Sum

variable {C D : DGCat.{0}} [Stable C] [Stable D]
    {q : Challenge G}

/-- If two projections of a representation are x and y, project along
the sum as well. Exactness for this functor is where we want Challenge
naturality for general exact functors. -/
private lemma pair_sum (h : q.OK) (w : G.Rep C.Obj) (F L : Strict C D) :
    ∃ z : G.Rep D.Obj, Twin z (w.post F.h) (w.post L.h) ∧
      Nonempty (q.val z ≅ q.val (w.post F.h) ⊞ q.val (w.post L.h)) := by
  let K : C.Obj ⥤ D.Obj :=
    { obj := fun X => F.h.obj X ⊞ L.h.obj X
      map := fun f => biprod.map (F.h.map f) (L.h.map f)
      map_id := by intro X; apply biprod.hom_ext <;> simp
      map_comp := by intro X Y Z f g; apply biprod.hom_ext <;> simp }
  have ex : TriCat.Exact (C := C.triCat) (D := D.triCat) K := by
    intro X Y Z f g t
    exact (F.exact t).biprod_map (L.exact t)
  let f : w.post K ⟶ w.post F.h :=
    ⟨fun _ => biprod.fst, fun _ => biprod.map_fst ..⟩
  let g : w.post K ⟶ w.post L.h :=
    ⟨fun _ => biprod.snd, fun _ => biprod.map_snd ..⟩
  refine ⟨w.post K, ⟨f,g,?_⟩, ⟨(h.post K ex w).some ≪≫ biprod.mapIso
    (h.strict F w (.refl _)).some (h.strict L w (.refl _)).some⟩⟩
  intro i
  exact ⟨biprod.inl,biprod.inr,biprod.inl_fst,biprod.inl_snd,biprod.inr_fst,biprod.inr_snd,biprod.total⟩

omit [Stable D] in
private lemma rep_eq (x : G.Rep D.Obj)
    (m : ∀ {i j}, G.edge i j → (x.obj i ⟶ x.obj j))
    (eq : ∀ {i j} (e : G.edge i j), m e = x.map e) :
    (⟨x.obj,m⟩ : G.Rep D.Obj) = x := by
  have : @m = @x.map := by funext i j e; exact eq e
  subst m
  rfl

omit [Stable D] in
private lemma pair_lift (x y : G.Rep D.Obj) :
    ∃ w : G.Rep (DGCat.pi (fun _ : Bool => D)).Obj,
      w.post (DGCat.piProj _ false).h = x ∧
      w.post (DGCat.piProj _ true).h = y := by
  let v : Bool → G.Rep D.Obj := Bool.rec x y
  let w : G.Rep (DGCat.pi (fun _ : Bool => D)).Obj :=
    { obj := fun i t => (v t).obj i
      map := fun e => DGCat.piHom fun t => (v t).map e }
  have eq t : w.post (DGCat.piProj _ t).h = v t :=
    rep_eq (v t) _ (fun _ => DGCat.proj_piHom ..)
  exact ⟨w,eq false,eq true⟩

lemma Challenge.OK.sum (h : q.OK) (x y : G.Rep D.Obj) :
    ∃ z : G.Rep D.Obj, Twin z x y ∧ Nonempty (q.val z ≅ q.val x ⊞ q.val y) := by
  obtain ⟨w,rfl,rfl⟩ := pair_lift x y
  exact pair_sum h w _ _

end Sum
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
