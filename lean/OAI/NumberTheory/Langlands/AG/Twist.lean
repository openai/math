module

public import OAI.NumberTheory.Langlands.AG.Gr.Ac.Quotient
import OAI.NumberTheory.Langlands.AG.SheafBasic

/-! # Associated spaces -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Gr.Ac

open Space

variable {k : Type} [CommRing k] {G P P' X X' Y Y' B B' : Space k} [Gr G]
  (g : Ac G P) (a : Ac G X)
  {A : CommAlgCat.{0} k}

/-- `q : Y → B` is the twist of `X` along a torsor, with explicit trivialization. -/
structure IsTwist (p : P ⟶ B) (q : Y ⟶ B) (t : P ×ₛ X ⟶ Y) : Prop where
  torsor : g.IsTorsor p
  inv : (g.prod a).Invariant t
  pb : IsPullback prod.fst t p q

/-- Associated space. Definitionally a quotient. -/
abbrev twist : Space k := (g.prod a).quot

/-- Associated space over base. -/
def twistMap [Zariski B] (p : P ⟶ B) (hp : g.Invariant p) : g.twist a ⟶ B :=
  (g.prod a).desc (prod.fst ≫ p) (fun _ _ _ => hp _ _)

lemma isTwist [Zariski G] [Zariski P] [Zariski X] [Zariski B]
    {p : P ⟶ B} (h : g.IsTorsor p) :
    g.IsTwist a p (g.twistMap a p h.inv) (g.prod a).proj where
  torsor := h
  inv := (g.prod a).inv_proj
  pb := (h.free.prod a).quot.isPullback h (fun _ _ _ => rfl) ((g.prod a).proj_desc _ _).symm


namespace IsTwist

open Langlands

variable {g a} {p : P ⟶ B} {q : Y ⟶ B} {t : P ×ₛ X ⟶ Y}
  (h : g.IsTwist a p q t)
include h

lemma proj : (g.prod a).IsTorsor t :=
  h.torsor.of_isPullback h.pb (fun _ _ _ => rfl) h.inv

lemma q_app (x : P A) (y : X A) : q.app (t.app (x,y)) = p.app x :=
  (h.pb.w_app (x,y)).symm

lemma inj (x : P A) {y y' : X A} (e : t.app (x,y) = t.app (x,y')) : y = y' :=
  congrArg Prod.snd (h.pb.app_ext (by rfl) e)

lemma exists_coord (x : P A) (z : Y A) (e : p.app x = q.app z) :
    ∃ y : X A, t.app (x,y) = z := by
  obtain ⟨⟨x,y⟩,rfl,e₂⟩ := h.pb.exists_app x z e
  exact ⟨y,e₂⟩

section
variable {g' : Ac G P'} {a' : Ac G X'} {p' : P' ⟶ B'} {q' : Y' ⟶ B'} {t' : P' ×ₛ X' ⟶ Y'}
  (h' : g'.IsTwist a' p' q' t') {f : P ⟶ P'} {k : X ⟶ X'}
  (hf : g.Equivariant g' f) (hk : a.Equivariant a' k)
include h' hf hk

def map [Zariski Y'] : Y ⟶ Y' :=
  h.proj.desc (prod.map f k ≫ t') (by
    rintro _ v ⟨x,y⟩
    simp
    erw [hf, hk]
    exact h'.inv v (f.app x,k.app y))


variable [Zariski Y']

@[reassoc (attr := simp)]
lemma comp_map : t ≫ h.map h' hf hk = prod.map f k ≫ t' :=
  h.proj.comp_desc _ _

@[simp]
lemma map_app (x : P A) (y : X A) :
    (h.map h' hf hk).app (t.app (x,y)) = t'.app (f.app x, k.app y) :=
  congrArg (·.app (x,y)) (h.comp_map h' hf hk)

set_option backward.isDefEq.respectTransparency.types false in
lemma map_q [ZariskiSep B'] {s : B ⟶ B'} (e : f ≫ p' = p ≫ s) :
    h.map h' hf hk ≫ q' = q ≫ s := by
  apply h.proj.surj.hom_ext
  apply Space.hom_ext
  rintro _ ⟨x,y⟩
  simp [h.q_app, h'.q_app]
  exact congrArg (·.app x) e

end


omit h in
lemma _root_.OAI.NumberTheory.Langlands.AG.Space.isPullback_of_local
    {P X Y Z : Space k} [Zariski P] [ZariskiSep X] [ZariskiSep Y]
    {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (comm : p ≫ f = q ≫ g)
    (ext : ∀ ⦃A⦄ ⦃a b : P A⦄, p.app a = p.app b → q.app a = q.app b → a = b)
    (lift : ∀ ⦃A⦄ (x : X A) (y : Y A), f.app x = g.app y →
      ZLocal A fun φ => ∃ a, p.app a = X.map φ x ∧ q.app a = Y.map φ y) :
    IsPullback p q f g := by
  apply isPullback_of_app comm ext
  intro A x y h
  obtain ⟨a,ha⟩ := Zariski.exists_point _
    (by rintro _ _ ψ φ x ⟨e₁,e₂⟩; simp [e₁,e₂])
    (fun h h' => ext (h.1.trans h'.1.symm) (h.2.trans h'.2.symm)) (lift x y h)
  refine ⟨a,LocEq.eq ((lift x y h).mono ?_), LocEq.eq ((lift x y h).mono ?_)⟩
  · rintro _ φ ⟨b,h⟩; rw [← p.naturality, ha φ b h, h.1]
  · rintro _ φ ⟨b,h⟩; rw [← q.naturality, ha φ b h, h.2]


section
variable {g' : Ac G P'} {p' : P' ⟶ B'} {q' : Y' ⟶ B'} {t' : P' ×ₛ X ⟶ Y'}
  (h' : g'.IsTwist a p' q' t')

include h' in
lemma cartesian [Zariski Y] [ZariskiSep B] [ZariskiSep Y']
    {f : P ⟶ P'} {k : Y ⟶ Y'} {s : B ⟶ B'}
    (ef : f ≫ p' = p ≫ s) (ek : k ≫ q' = q ≫ s)
    (et : ∀ ⦃A⦄ (x : P A) (y : X A), k.app (t.app (x,y)) = t'.app (f.app x,y)) :
    IsPullback k q q' s := by
  refine isPullback_of_local ek ?_ ?_
  · intro A y z e₁ e₂
    apply LocEq.eq
    apply (h.torsor.surj (q.app y)).mono
    rintro _ φ ⟨x,hx⟩
    obtain ⟨y',hy⟩ := h.exists_coord x (Y.map φ y) (by rw [q.naturality,hx])
    obtain ⟨z',hz⟩ := h.exists_coord x (Y.map φ z) (by rw [q.naturality,hx,e₂])
    have : y' = z' := h'.inj (f.app x)
      (by rw [← et, ← et, hy, hz, k.naturality, k.naturality, e₁])
    rw [← hy, ← hz, this]
  intro A y z e
  apply (h.torsor.surj z).mono
  rintro _ φ ⟨x,hx⟩
  obtain ⟨w,hw⟩ := h'.exists_coord (f.app x) (Y'.map φ y)
    (by rw [← comp_app,ef,comp_app,hx,s.naturality,q'.naturality,e])

  exact ⟨_, (et x w).trans hw, (h.q_app x w).trans hx⟩

lemma cartesian_map [Zariski Y] [ZariskiSep B] [Zariski Y'] [ZariskiSep B']
    {f : P ⟶ P'} {s : B ⟶ B'}
    (hf : g.Equivariant g' f) (ef : f ≫ p' = p ≫ s) :
    IsPullback (h.map h' hf (.id a)) q q' s :=
  h.cartesian h' ef (h.map_q h' _ _ ef) fun _ _ _ => h.map_app ..

end


section
variable {f : P' ⟶ P} {k : Y' ⟶ Y} {s : B' ⟶ B}
  {p' : P' ⟶ B'} {q' : Y' ⟶ B'}
  (ef : f ≫ p = p' ≫ s) (c : IsPullback k q' q s)

set_option backward.isDefEq.respectTransparency.types false in
include ef c in
def base : P' ×ₛ X ⟶ Y' :=
  c.lift (prod.map f (𝟙 X) ≫ t) (prod.fst ≫ p') (Space.hom_ext (by
    rintro _ ⟨x,y⟩
    simp [h.q_app]
    exact congrArg (·.app x) ef))

@[simp] lemma base_fst (x : P' A) (y : X A) :
    k.app ((h.base ef c).app (x,y)) = t.app (f.app x,y) := by
  erw [base, ← comp_app, c.lift_fst]; rfl

@[simp] lemma base_snd (x : P' A) (y : X A) :
    q'.app ((h.base ef c).app (x,y)) = p'.app x := by
  erw [base, ← comp_app, c.lift_snd]; rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma base_isTwist {g' : Ac G P'} (hf : g'.Equivariant g f) (hp : g'.IsTorsor p') :
    g'.IsTwist a p' q' (h.base ef c) where
  torsor := hp
  inv := by
    rintro _ v ⟨x,y⟩
    apply c.app_ext <;> simp [hf v, hp.inv v]
    exact h.inv v (f.app x,y)
  pb := by
    apply isPullback_of_app
    · exact Space.hom_ext (by rintro _ ⟨x,y⟩; exact (h.base_snd ef c x y).symm)

    · rintro _ ⟨x,y⟩ ⟨x',y'⟩ e he
      change x = x' at e
      subst x'
      apply_fun k.app at he
      rw [base_fst, base_fst] at he
      rw [h.inj _ he]
    · intro _ x z hx
      obtain ⟨y,e⟩ := h.exists_coord (f.app x) (k.app z) (by
        rw [c.w_app,← comp_app,ef,comp_app,hx])
      exact ⟨(x,y),rfl,c.app_ext ((h.base_fst ..).trans e) ((h.base_snd ..).trans hx)⟩

end

end IsTwist
end OAI.NumberTheory.Langlands.AG.Gr.Ac
