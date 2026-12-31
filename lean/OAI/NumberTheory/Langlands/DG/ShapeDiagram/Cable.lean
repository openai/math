module

public import OAI.NumberTheory.Langlands.DG.Cable
public import OAI.NumberTheory.Langlands.DG.Has

/-! # Gluing cables at fixed endpoints -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.DG.ShapeDiagram

open CategoryTheory Diag Cable

variable {C : DGCat.{0}} {J : Type} [SmallCategory J] (F : J ⥤ Shape)

lemma unbox {C : DGCat.{0}} (c : Cable C) (x y : C.Obj) (hx : c.x = x) (hy : c.y = y) :
    ∃ val, (⟨x,y,val⟩ : Cable C) = c := by subst x y; exact ⟨_,rfl⟩

variable {F}

lemma cable_unique {c d : Cable ((ofFunctor F).colim ⤇ C)}
    (hx : c.x = d.x) (hy : c.y = d.y)
    (h : ∀ i, c.pull ((ofFunctor F).inc i) = d.pull ((ofFunctor F).inc i)) : c = d := by
  rcases c with ⟨x,y,f⟩
  obtain ⟨g,rfl⟩ := unbox d x y hx.symm hy.symm
  congr 1
  refine hom_ext ?_
  intro a b z
  induction a,b,z using (ofFunctor F).induction with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add _ _ _ _ h k => rw [map_add,map_add,h,k]
  | gen i _ _ z =>
    have hg := Cable.val_inj (h i)
    exact ((ofFunctor F).inc i |>.eval_pull f z).symm.trans
      ((congrArg (fun r => eval r z) hg).trans (Shape.Hom.eval_pull _ _ _))


variable (D : ShapeDiagram)
variable (G : D.Obj → D.Obj → Ch)
variable (u : ∀ i x y, (D.K i).edge x y →ₗ[ℚ] G (D.o i x) (D.o i y))

theorem ofDeg_combine (h : D.LinearGlues G u)
    (n : ℤ) (d : ∀ i x y, OfDeg n (u i x y)) (a b) :
    OfDeg n (@combine D G u h a b) := by
  rw [ofDeg_iff]
  intro z
  induction a,b,z using D.induction with
  | zero => simp
  | add _ _ _ _ hx hy =>
    rw [map_add,map_add,map_add,map_add,smul_add,hx,hy,add_add_add_comm]
  | gen i x y _ =>
    rw [combine_gen,Chain.commWt,combine_gen]
    exact ofDeg_iff.mp (d i x y) _

lemma eval_cable {A : Shape} {c d : Cable (A ⤇ C)} (h : c = d)
    {i j} (z : A.edge i j) : eval c.val z ≍ eval d.val z := by rw [h]

local notation "K" => colim (ofFunctor F)
local notation "r" => inc (ofFunctor F)
local notation "P" i:max => Shape.Hom.pull (r i) C

theorem cable_glue {n : ℤ} (c : ∀ i, Cable (F.obj i ⤇ C))
    (w : ∀ i j (f : i ⟶ j), pull (F.map f) (c j) = c i)
    {X Y : (K ⤇ C).Obj}
    (hx : ∀ i, (c i).x = (P i).obj X)
    (hy : ∀ i, (c i).y = (P i).obj Y)
    (d : ∀ i, (c i).degree n) :
    ∃ b : Cable (K ⤇ C), b.degree n ∧ b.x = X ∧ b.y = Y ∧ ∀ i, pull (r i) b = c i := by
  choose m hm using fun i => unbox _ _ _ (hx i) (hy i)
  let G (a b) := C.hom (X.ob a) (Y.ob b)
  let u (i a b) : (F.obj i).edge a b →ₗ[ℚ] G ((r i).obj a) ((r i).obj b) := eval (m i)
  have h : (ofFunctor F).LinearGlues G u := by
    rintro i ⟨j,f⟩ a b z
    have e := w i j f
    rw [← hm i, ← hm j] at e
    exact (heq_of_eq ((F.map f).eval_pull (m j) z).symm).trans (eval_cable e z)
  have d' i a b : OfDeg n (u i a b) := deg_eval (by
    have := d i
    rw [← hm] at this
    exact this)
  let t : (K ⤇ C).hom X Y :=
    co.symm (Shape.mkCo _ n ((ofFunctor F).ofDeg_combine G u h n d'))
  refine ⟨⟨X,Y,t⟩, ?_, rfl,rfl,fun i => ?_⟩
  · exact deg_co_iff.mp (Shape.deg_co.mpr
      (fun {a b} => (ofFunctor F).ofDeg_combine G u h n d' a b))
  · rw [← hm]
    refine Cable.ext rfl rfl (heq_of_eq (hom_ext ?_))
    exact fun z => ((r i).eval_pull t z).trans ((ofFunctor F).combine_gen G u h i z)

end OAI.NumberTheory.Langlands.DG.ShapeDiagram
