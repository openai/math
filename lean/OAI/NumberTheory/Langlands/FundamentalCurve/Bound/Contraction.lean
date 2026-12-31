module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Stretch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Inclusion

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open CategoryTheory Sites

/-!
A density upgrade. If a subfamily of tests locally covers X and is
stable for regular-preserving base change, it also locally covers
every cartesian enlargement of X along a stretch.
-/

open Limits

variable {k : Type} [CommRing k] {D : Display k} {X Y Z : D.Test}

def Closed (P : D.Test → Prop) : Prop :=
  ∀ ⦃X⦄, P X → ∀ ⦃A⦄ (p : A ⟶ X.base), (IsFlatMap p ∨ Stable p) →
    ∃ (x : D.Obj A) (f : ⟨_,x⟩ ⟶ X),
      P ⟨_,x⟩ ∧ Cartesian f ∧ baseMap f = p

def through (P : D.Test → Prop) (f : X ⟶ Y) : Prop :=
  ∃ Z, P Z ∧ ∃ (r : X ⟶ Z) (s : Z ⟶ Y), r ≫ s = f

def Covered (P : D.Test → Prop) (X : D.Test) : Prop :=
  Locally X fun _ f => through P f

variable {P : D.Test → Prop}

lemma through.comp {f : X ⟶ Y} (h : through P f) (g : Y ⟶ Z) :
    through P (f ≫ g) := by
  obtain ⟨_,t,_,_,rfl⟩ := h
  exact ⟨_,t,_,_,(Category.assoc ..).symm⟩

lemma through.covered (h : through P (𝟙 X)) : Covered P X := by
  obtain ⟨_,t,r,s,w⟩ := h
  exact Locally.all (fun _ a => ⟨_,t,a ≫ r,s, by simp [w]⟩)

lemma Closed.retract (c : Closed P) {f : X ⟶ Y} (hf : VFlat f)
    (h : through P f) : through P (𝟙 X) := by
  obtain ⟨_,t,r,s,w⟩ := h
  have u := IsPullback.of_hasPullback (baseMap s) (baseMap f)
  obtain ⟨_,g,a,hg,e⟩ := c t _ (.inl (hf.flat.baseChange u))
  obtain ⟨l,e',e''⟩ := hf.cartesian.exists_lift (g ≫ s)
    (pullback.snd _ _) (by rw [baseMap_comp,e,u.w])
  have v := isPullback_cartesian hf.cartesian hg e'.symm (by rw [e,e'']; exact u)
  obtain ⟨r,_,w⟩ := v.exists_lift r (𝟙 _) (by simp [w])
  exact ⟨_,a,r,l,w⟩

lemma Closed.interpolate (c : Closed P) (h : through P (𝟙 X))
    {f : Y ⟶ X} (hf : Cartesian f) (s : Stretch (baseMap f)) :
    through P (𝟙 Y) := by
  obtain ⟨_,t,r,g,w⟩ := h
  obtain ⟨_,a,b,q,hq,w₁,w₂,w₃⟩ :=
    s.interpolate (baseMap r) (baseMap g) (by simp [← baseMap_comp,w])
  obtain ⟨_,p,t',hp,e⟩ := c t q (.inr hq)
  obtain ⟨r',r'₁,r'₂⟩ := hp.exists_lift (f ≫ r) a (by simp [e,w₂])
  obtain ⟨g',g'₁,g'₂⟩ := hf.exists_lift (p ≫ g) b (by simp [e,w₃])
  refine ⟨_,t',r',g',hf.ext (by simp [r'₂,g'₂,w₁]) ?_⟩
  rw [Category.assoc,g'₁,← Category.assoc,r'₁,Category.assoc,w]
  simp

lemma Closed.covered [IsSite D] (c : Closed P) (h : Covered P X)
    {f : Y ⟶ X} (hf : Cartesian f) (s : Stretch (baseMap f)) :
    Covered P Y := by
  unfold Covered at h
  refine h.induction (fun Z _ => ∀ {Y} (f : Y ⟶ Z),
    Cartesian f → Stretch (baseMap f) → Covered P Y)
    (fun _ _ hd t _ _ hf' s' => (c.interpolate (c.retract hd t) hf' s').covered)
    ?_ f hf s
  intro Z _ _ d ih Y f hf s
  refine (d.pull f).covering.locally_trans (fun i => ?_)
  have sq := d.square f i
  have sd : Stretch (baseMap (d.snd f i)) := by
    apply s.changeBase ((d.vflat i).base_square sq)
    rcases d.basic with ⟨a,_,q⟩|⟨_,q⟩
    · exact .inl ⟨_,q i⟩
    · exact .inr (q i)
  have cd : Cartesian (d.snd f i) := by
    refine Cartesian.of_comp ?_ (d.cartesian i)
    rw [← sq.w]
    exact ((d.pull f).cartesian i).comp hf
  exact Locally.mono (ih i _ cd sd) (fun _ _ h => h.comp _)

/-- Features of the presentations used to extend comparisons. Good
arrows will be cartesian context-preserving arrows (their comparisons
stay good). Ordinary cofiltered refinement is also assumed. -/
structure Dilates (s : Size) (D : Display k) where
  good : {X Y : D.Test} → (X ⟶ Y) → Prop
  id (X : D.Test) : good (𝟙 X)
  cartesian {X Y : D.Test} {f : X ⟶ Y} : good f → Cartesian f
  join {X Y Z : D.Test} {f : X ⟶ Y} {g : Y ⟶ Z} :
    good f → (good g ↔ good (f ≫ g))
  lift (X : D.Test) {A} (p : A ⟶ X.base) :
    IsFlatMap p ∨ Stable p →
      ∃ (x : D.Obj A) (f : ⟨_,x⟩ ⟶ X), good f ∧ baseMap f = p
  reach {X : D.Test} (Y : (small s D).Test) (f : X ⟶ val Y)
      {A} (p : X.base ⟶ A) : s.ok A →
    ∃ (Z : (small s D).Test) (g : X ⟶ val Z) (j : Z ⟶ Y) (q : Z.base ⟶ A),
      good g ∧ Stretch (baseMap g) ∧ g ≫ valMap j = f ∧ baseMap g ≫ q = p

namespace Dilates

variable {s : Size} (d : Dilates s D) {U V : (small s D).Test}

lemma refit (f : X ⟶ val U) :
    ∃ (Z : (small s D).Test) (g : X ⟶ val Z) (j : Z ⟶ U),
      d.good g ∧ Stretch (baseMap g) ∧ g ≫ valMap j = f := by
  obtain ⟨_,_,_,_,a,b,c,_⟩ := d.reach U f (baseMap f) U.data.property
  exact ⟨_,_,_,a,b,c⟩

variable [Refines s D]

lemma hit (X : D.Test) :
    ∃ (Z : (small s D).Test) (g : X ⟶ val Z),
      d.good g ∧ Stretch (baseMap g) := by
  obtain ⟨_,f,h⟩ := Refines.hit (s := s) X
  obtain ⟨_,_,_,a,b,_⟩ := d.refit (U := cut _ h) f
  exact ⟨_,_,a,b⟩

lemma pair (f : X ⟶ val U) (g : X ⟶ val V) :
    ∃ (Z : (small s D).Test) (a : X ⟶ val Z) (p : Z ⟶ U) (q : Z ⟶ V),
      d.good a ∧ Stretch (baseMap a) ∧ a ≫ valMap p = f ∧ a ≫ valMap q = g := by
  obtain ⟨_,e,p,q,h,rfl,rfl⟩ := Refines.pair f g U.data.property V.data.property
  obtain ⟨_,_,j,a,b,rfl⟩ := d.refit (U := cut _ h) e
  exact ⟨_,_,j ≫ p,j ≫ q,a,b,(Category.assoc ..).symm,(Category.assoc ..).symm⟩

lemma eq (f : X ⟶ val U) (a b : U ⟶ V)
    (w : f ≫ valMap a = f ≫ valMap b) :
    ∃ (Z : (small s D).Test) (g : X ⟶ val Z) (p : Z ⟶ U),
      d.good g ∧ g ≫ valMap p = f ∧ p ≫ a = p ≫ b := by
  obtain ⟨_,g,p,h,rfl,t⟩ := Refines.eq f _ _ U.data.property V.data.property w
  obtain ⟨_,_,j,c,_,rfl⟩ := d.refit (U := cut _ h) g
  exact ⟨_,_,j ≫ p,c,(Category.assoc ..).symm,
    show (valMap j ≫ p) ≫ valMap a = (valMap j ≫ p) ≫ valMap b by
      erw [Category.assoc,t,Category.assoc]; rfl⟩

omit [Refines s D] in
lemma good_of {f : X ⟶ val U} (hf : d.good f)
    {g : X ⟶ val V} (hg : d.good g)
    {a : U ⟶ V} (w : f ≫ valMap a = g) : d.good (valMap a) :=
  (d.join hf).mpr (w.symm ▸ hg)

set_option backward.isDefEq.respectTransparency.types false in
/-- Transport a compatible element of an observable at one good arrow
into a whole cone. “Compatible” is expressed by P; along good transitions
compatible elements lift uniquely. -/
lemma cone (F : (small s D).Test ⥤ Type 1)
    (P : ∀ ⦃V⦄, (X ⟶ val V) → F.obj V → Prop)
    (push : ∀ ⦃V W⦄ ⦃f : X ⟶ val V⦄ (a : V ⟶ W) ⦃x⦄,
      P f x → P (f ≫ valMap a) (F.map a x))
    (pull : ∀ ⦃V W⦄ (f : X ⟶ val V) (a : V ⟶ W), d.good (valMap a) →
      ∀ ⦃y⦄, P (f ≫ valMap a) y → ∃! x, P f x ∧ F.map a x = y)
    (u : X ⟶ val U) (hu : d.good u) (y : F.obj U) (hy : P u y) :
    ∃! z : ∀ ⦃V⦄, (X ⟶ val V) → F.obj V,
      (∀ ⦃V⦄ f, P (V := V) f (z f)) ∧
      (∀ ⦃V W⦄ (f : X ⟶ val V) (a : V ⟶ W), F.map a (z f) = z (f ≫ valMap a)) ∧
      z u = y := by
  let Rel {V} (f : X ⟶ val V) (x : F.obj V) :=
    ∃ (A : (small s D).Test) (g : X ⟶ val A) (a : A ⟶ U) (b : A ⟶ V) (w : F.obj A),
      d.good g ∧ g ≫ valMap a = u ∧ g ≫ valMap b = f ∧
      P g w ∧ F.map a w = y ∧ F.map b w = x
  have ex {V} (f : X ⟶ val V) : ∃ x, Rel f x := by
    obtain ⟨_,g,a,b,hg,_,e,i⟩ := d.pair u f
    obtain ⟨_,⟨h,w⟩,_⟩ := pull g a (d.good_of hg hu e) (e.symm ▸ hy)
    exact ⟨_,_,_,_,_,_,hg,e,i,h,w,rfl⟩
  have vm {A B C} (p : A ⟶ B) (q : B ⟶ C) :
      valMap (s := s) (D := D) (p ≫ q) = valMap p ≫ valMap q := rfl
  have uniq {V} (f : X ⟶ val V) {x x'} (h : Rel f x) (h' : Rel f x') : x = x' := by
    obtain ⟨A,g,a,b,w,hg,e,i,p,j,rfl⟩ := h
    obtain ⟨B,g',a',b',w',hg',e',i',p',j',rfl⟩ := h'
    have both : ∃ (C : (small s D).Test) (k : X ⟶ val C) (l : C ⟶ A) (r : C ⟶ B),
        d.good k ∧ k ≫ valMap l = g ∧ k ≫ valMap r = g' ∧
        l ≫ a = r ≫ a' ∧ l ≫ b = r ≫ b' := by
      obtain ⟨_,k,l,r,_,_,rfl,rfl⟩ := d.pair g g'
      obtain ⟨_,k₁,t,_,rfl,wa⟩ := d.eq k (l ≫ a) (r ≫ a') (by
        rw [vm,vm,← Category.assoc,e,← Category.assoc,e'])
      obtain ⟨_,_,s,hn,rfl,wb⟩ := d.eq k₁ (t ≫ l ≫ b) (t ≫ r ≫ b') (by
        simp only [vm,← Category.assoc,i,i'])
      exact ⟨_,_,s ≫ t ≫ l,s ≫ t ≫ r,hn, by simp [vm], by simp [vm],
        by simp [wa], by simp [wb]⟩
    obtain ⟨_,k,l,r,hk,rfl,rfl,wa,wb⟩ := both
    obtain ⟨z,⟨q,t⟩,_⟩ := pull k l (d.good_of hk hg rfl) p
    have v := pull _ a' (d.good_of hg' hu e') (e'.symm ▸ hy)
    have t' : F.map r z = w' := v.unique
      ⟨push r q, by rw [← Functor.map_comp_apply,← wa,Functor.map_comp_apply,t,j]⟩ ⟨p',j'⟩
    rw [← t,← t',← Functor.map_comp_apply,wb,Functor.map_comp_apply]
  choose z hz using @ex
  refine ⟨@z, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro V f
    obtain ⟨_,_,_,b,_,_,_,rfl,p,_,w⟩ := hz f
    exact w ▸ push b p
  · intro V W f c
    apply uniq _ _ (hz _)
    obtain ⟨_,_,_,b,_,h,e,rfl,p,j,w⟩ := hz f
    exact ⟨_,_,_,b ≫ c,_,h,e,by rw [vm,Category.assoc],p,j, by rw [Functor.map_comp_apply,w]⟩
  · exact uniq _ (hz _) ⟨_,_,𝟙 _,𝟙 _,_,hu,Category.comp_id _,
      Category.comp_id _,hy,by simp,by simp⟩
  · rintro z' ⟨hp,hn,e⟩
    funext V f
    obtain ⟨_,g,a,b,h,_,r,i⟩ := d.pair u f
    exact uniq f ⟨_,_,_,_,_,h,r,i,hp g, by rw [hn,r,e],by rw [hn,i]⟩ (hz f)

end Dilates
end OAI.NumberTheory.Langlands.FundamentalCurve.Bound
