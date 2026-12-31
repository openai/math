module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Raw

/-!
Refinement for the chart category. Pass from raw tests to the model
(after inverting vertical moves) via left Kan extension of presheaves
from raw bounded tests, computing in particular maps to bounded tests.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open CategoryTheory Sites

open Record Record.Chart Opposite

variable {k : Type} [CommRing k] {s : Size}
variable {κ : Cardinal.{0}} {X : Chart κ (Aff k)}

namespace Chart

abbrev loc : X.raw.Test ⥤ X.model.Test where
  obj a := ⟨_,a.data⟩
  map f := gen _ _ f.square
  map_id _ := gen_id _ _
  map_comp f g := by
    rw [gen_comp]
    rfl

lemma iso {a b} {f : a ⟶ b} (h : X.Vertical f) : IsIso (loc.map f) := by
  cases h with
  | @mk S a b m w =>
    have t := w.trans (Category.id_comp _)
    exact inferInstanceAs (IsIso (vgen m t))

abbrev locRes (F : X.model.Psh) := loc.op ⋙ F

/- A raw presheaf inverting the vertical maps, and equipped with
a comparison to a model presheaf. -/
section
variable (P : X.raw.Psh) (h : CanDescend P.rightOp)
  {F : X.model.Psh} (c : P ⟶ locRes F)

def lift : X.model.Psh := (descend P.rightOp h).leftOp

lemma lift_map {a b : X.raw.Test} (f : a ⟶ b) :
    (lift P h).map (loc.map f).op = P.map f.op :=
  congrArg Quiver.Hom.unop (descend_gen P.rightOp h (a := loc.obj a)
    (b := loc.obj b) _ _ f.square)

abbrev comp (a) : (lift P h).obj (op a) ⟶ F.obj (op a) := c.app (op (rawOf a))

def Natural {a b : X.model.Test} (f : a ⟶ b) : Prop :=
  (lift P h).map f.op ≫ comp P h c a = comp P h c b ≫ F.map f.op

lemma natural_loc {a b : X.raw.Test} (f : a ⟶ b) : Natural P h c (loc.map f) := by
  unfold Natural
  -- lift_map codomain defeq; use congr
  exact (congrArg (· ≫ comp P h c (loc.obj a)) (lift_map P h f)).trans
    (c.naturality f.op)

lemma natural_inv {a b : X.model.Test} (f : a ⟶ b) [IsIso f] (e : Natural P h c f) :
    Natural P h c (inv f) := by
  unfold Natural at *
  rw [← cancel_epi ((lift P h).map f.op), ← Category.assoc, ← Category.assoc,
    e,Category.assoc (comp ..),← Functor.map_comp,← Functor.map_comp,← op_comp,IsIso.inv_hom_id]
  simp

lemma natural : ∀ (a b) (f : a ⟶ b), Natural P h c f := by
  refine hom_induction _ (fun a b p m w => ?_) (fun _ a b m w => ?_) ?_
  · exact natural_loc P h c (rawGen a b p m w)
  · exact natural_inv P h c (vgen m w) (natural_loc P h c
      (rawGen (test a) (test b) (𝟙 _) m (w.trans (Category.id_comp _).symm)))
  · intro a b d f g e u
    unfold Natural at *
    rw [op_comp,Functor.map_comp,Functor.map_comp,Category.assoc,e,← Category.assoc,
      u,Category.assoc]

def compare : lift P h ⟶ F where
  app a := comp P h c a.unop
  naturality _ _ f := natural P h c _ _ f.unop

end

open Function

abbrev H (B : X.model.Test) := locRes (yoneda.obj B)

abbrev part (s : Size) (B : X.model.Test) := narrow s (H B)

variable (hk : s.fits k) (hx : s.ok X.obj)
include hk hx

lemma can (B : X.model.Test) :
    CanDescend ((spread s _).obj (part s B)).rightOp := by
  intro a b v hv
  refine (isIso_op_iff (((spread s _).obj (part s B)).map v.op)).mpr
    ((isIso_iff_bijective _).mpr (Raw.invert hk hx (part s B) ?_ hv))
  intro _ _ u h
  have := iso h
  exact (isIso_iff_bijective ((yoneda.obj B).map (loc.map (valMap u)).op)).mp
    inferInstance

variable {B : X.model.Test}

/-- For bounded target the Yoneda presheaf is exactly the spread:
split the comparison by pulling back a lift of id. -/
lemma bij (h : s.ok B.base) (a : X.raw.Test) :
    Bijective ((counit s (H B)).app (op a)) := by
  let P := (spread s _).obj (part s B)
  have hp := can hk hx B
  let Q := lift P hp
  let c : Q ⟶ yoneda.obj B := compare P hp (F := yoneda.obj B) (counit s (H B))
  let b := cut (rawOf B) h
  let i : Q.obj (op B) := (unit (part s B)).app (op b) (𝟙 B)
  let r : yoneda.obj B ⟶ Q := yonedaEquiv.symm i
  have right : r ≫ c = 𝟙 _ := by
    apply yonedaEquiv.injective
    change c.app (op B) (yonedaEquiv r) = 𝟙 B
    rw [show yonedaEquiv r = i from yonedaEquiv.apply_symm_apply _]
    exact counit_unit (H B) (A := b) (𝟙 B)
  have li (d : (small s X.raw).Test) (x : Q.obj (op (loc.obj (val d)))) :
      (c ≫ r).app _ x = x := by
    have inj : Injective (c.app (op (loc.obj (val d)))) :=
      counit_inj (H B) (T := val d) d.data.property
    apply inj
    exact ConcreteCategory.congr_hom (congr_app right _) (c.app _ x)
  let o := op (loc.obj a)
  have left (x : Q.obj o) : (c ≫ r).app _ x = x := by
    obtain ⟨d,f,y,e⟩ := germ_surj (part s B) (X := a) x
    let z : Q.obj (op (loc.obj (val d))) := (unit (part s B)).app (op d) y
    have eq : Q.map (loc.map f).op z = x :=
      (ConcreteCategory.congr_hom (lift_map P hp f) z).trans e
    change (c ≫ r).app (op (loc.obj a)) x = x
    rw [← eq,NatTrans.naturality_apply,li]
  have linv : LeftInverse (r.app o) (c.app o) := left
  exact ⟨linv.injective, fun x =>
    ⟨r.app o x,ConcreteCategory.congr_hom (congr_app right o) x⟩⟩

lemma represent {T} (f : T ⟶ B) (h : s.ok B.base) :
    ∃ (A : (small s X.raw).Test) (a : rawOf T ⟶ val A) (p : loc.obj (val A) ⟶ B),
      loc.map a ≫ p = f := by
  obtain ⟨x,e⟩ := (bij hk hx h (rawOf T)).2 f
  obtain ⟨A,a,p,rfl⟩ := germ_surj (part s B) x
  exact ⟨A,a,p,(counit_germ (H B) a p).symm.trans e⟩

end Chart

namespace Chart

lemma move {a b c : X.raw.Test} (u : a ⟶ b) (v : b ⟶ c) {B}
    (p : loc.obj c ⟶ B) :
    loc.map u ≫ loc.map v ≫ p = loc.map (u ≫ v) ≫ p := by
  rw [Functor.map_comp,Category.assoc]

theorem refines (hk : s.fits k) (hx : s.ok X.obj) : Refines s X.model := by
  have := Raw.refines hk hx
  exact {
    hit T := by
      obtain ⟨a,u,h⟩ := Refines.hit (s := s) (rawOf T)
      exact ⟨loc.obj a,loc.map u,h⟩
    pair {T A B} a b ha hb := by
      obtain ⟨U,u,p,rfl⟩ := represent hk hx a ha
      obtain ⟨V,v,q,rfl⟩ := represent hk hx b hb
      obtain ⟨c,t,i,j,h,rfl,rfl⟩ := Refines.pair u v U.data.property V.data.property
      exact ⟨loc.obj c,loc.map t,loc.map i ≫ p,loc.map j ≫ q,h,move ..,move ..⟩
    eq {T A B} a f g ha hb e := by
      obtain ⟨U,u,p,rfl⟩ := represent hk hx a ha
      have z : germ (part s B) u (p ≫ f) = germ (part s B) u (p ≫ g) := by
        apply (bij hk hx hb _).1
        rw [Category.assoc,Category.assoc] at e
        exact ((counit_germ (H B) u _).trans e).trans (counit_germ (H B) u _).symm
      obtain ⟨C,c,r,rfl,w⟩ := germ_eq_at _ u z
      exact ⟨_,loc.map c,loc.map (valMap r) ≫ p,C.data.property,move .., by
        rw [Category.assoc,Category.assoc]; exact w⟩
  }
