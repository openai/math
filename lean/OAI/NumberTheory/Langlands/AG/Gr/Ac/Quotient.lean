module

public import OAI.NumberTheory.Langlands.AG.Gr.Ac.Torsor
public import OAI.NumberTheory.Langlands.SpacePullback
import OAI.NumberTheory.Langlands.AG.Space.Sheafify

/-! # Quotient by a group action (Zariski topology) -/

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Gr.Ac
open Space

variable {k : Type} [CommRing k] {X Y Z : Space k} {G H : Space k} [Gr G] [Gr H]
    (a : Ac G X) {A : CommAlgCat.{0} k}

private def orbit (A : CommAlgCat.{0} k) : Setoid (X A) where
  r x y := ∃ g, a.act g x = y
  iseqv := {
    refl x := ⟨1, a.one_act x⟩
    symm := by rintro x _ ⟨g, rfl⟩; exact ⟨_, a.inv_act g x⟩
    trans := by rintro x _ _ ⟨g,rfl⟩ ⟨h,rfl⟩; exact ⟨_, a.mul_act _ _ _⟩
  }

private def rawQuot : Space k where
  obj A := Quotient (a.orbit A)
  map φ := Quotient.map (X.map φ) (by rintro x _ ⟨g,rfl⟩; exact ⟨_, (a.natural _ _ _).symm⟩)
  map_id := Quotient.ind fun x => congrArg _ (X.map_id x)
  map_comp φ ψ := Quotient.ind fun x => congrArg _ (X.map_comp φ ψ x)

private def rawProj : X ⟶ a.rawQuot where
  app := Quotient.mk _
  naturality _ _ := rfl

public section

/-- Quotient sheaf. -/
def quot : Space k := a.rawQuot.sheafify

instance : Zariski a.quot := inferInstanceAs (Zariski a.rawQuot.sheafify)


/-- Quotient projection. -/
def proj : X ⟶ a.quot := a.rawProj ≫ a.rawQuot.toSheafify

lemma inv_proj : a.Invariant a.proj :=
  fun _ g x => congrArg a.rawQuot.toSheafify.app
    (Eq.symm (show a.rawProj.app x = a.rawProj.app (a.act g x) from Quotient.sound ⟨g,rfl⟩))

lemma surj_proj : ZarSurj a.proj := by
  intro A y
  apply (a.rawQuot.zarEquiv_toSheafify.surj y).mono
  rintro B φ ⟨q,h⟩
  obtain ⟨x,rfl⟩ := Quotient.exists_rep q
  exact ⟨x,h⟩

lemma loc_exists_of_proj {x y : X A} (h : a.proj.app x = a.proj.app y) :
    ZLocal A fun φ => ∃ g, a.act g (X.map φ x) = X.map φ y :=
  (a.rawQuot.zarEquiv_toSheafify.inj
    (x := a.rawProj.app x) (y := a.rawProj.app y) h).mono fun _ he => Quotient.exact he

lemma hom_ext [ZariskiSep Y] {f g : a.quot ⟶ Y} (h : a.proj ≫ f = a.proj ≫ g) : f = g :=
  a.surj_proj.hom_ext h

section
variable [Zariski Y] (f : X ⟶ Y) (hf : a.Invariant f)
include hf

lemma exists_desc : ∃ d : a.quot ⟶ Y, a.proj ≫ d = f := by
  apply a.surj_proj.exists_desc
  intro A x y h
  apply LocEq.eq
  apply (a.loc_exists_of_proj h).mono
  rintro B φ ⟨g,hg⟩
  rw [← f.naturality, ← f.naturality, ← hg, hf]

def desc : a.quot ⟶ Y := (a.exists_desc f hf).choose


@[reassoc (attr := simp)]
lemma proj_desc : a.proj ≫ a.desc f hf = f := (a.exists_desc f hf).choose_spec

@[simp]
lemma desc_app (x : X A) : (a.desc f hf).app (a.proj.app x) = f.app x :=
  congrArg (·.app x) (a.proj_desc f hf)

end
section
variable (b : Ac G Y) (f : X ⟶ Y) (hf : a.Equivariant b f)
include hf

def quotMap : a.quot ⟶ b.quot :=
  a.desc (f ≫ b.proj) (by intro A g x; simp [hf g, b.inv_proj g])

@[reassoc (attr := simp)]
lemma proj_quotMap : a.proj ≫ a.quotMap b f hf = f ≫ b.proj :=
  a.proj_desc _ _

@[simp]
lemma quotMap_app (x : X A) :
    (a.quotMap b f hf).app (a.proj.app x) = b.proj.app (f.app x) :=
  congrArg (·.app x) (a.proj_quotMap b f hf)

end

/-- The action is free on points. -/
@[expose] def Free : Prop := ∀ ⦃A⦄ ⦃g h : G A⦄ ⦃x⦄, a.act g x = a.act h x → g = h

lemma Free.of_equivariant {a : Ac G X} {b : Ac G Y} (hb : b.Free)
    {f : X ⟶ Y} (hf : a.Equivariant b f) : a.Free :=
  fun _ _ _ _ h => hb ((hf _ _).symm.trans ((congrArg f.app h).trans (hf _ _)))


variable {a}

lemma Free.prod (ha : a.Free) (b : Ac G Y) : (a.prod b).Free :=
  fun _ _ _ _ h => ha (congrArg Prod.fst h)

lemma Free.quot [Zariski G] [ZariskiSep X] (ha : a.Free) : a.IsTorsor a.proj where
  inv := a.inv_proj
  surj := a.surj_proj
  unique x y h := by
    have hl := a.loc_exists_of_proj h
    obtain ⟨g,hg⟩ := Zariski.exists_point _ (by
      intro _ _ ψ φ g e; rw [map_comp, map_comp, ← a.natural, e])
      (fun e₁ e₂ => ha (e₁.trans e₂.symm)) hl
    have e : a.act g x = y := by
      apply LocEq.eq
      apply hl.mono
      rintro _ φ ⟨g',e⟩
      rwa [a.natural, hg φ g' e]
    exact ⟨g,e, fun _ h => ha (h.trans e.symm)⟩

namespace IsTorsor

open Langlands

variable {p : X ⟶ Y}

lemma free (t : a.IsTorsor p) : a.Free :=
  fun _ _ _ _ e => (t.unique _ _ (t.inv _ _).symm).unique e rfl

section
variable [Zariski Z] (t : a.IsTorsor p) (f : X ⟶ Z) (hf : a.Invariant f)
include t hf

lemma exists_desc : ∃ d : Y ⟶ Z, p ≫ d = f := by
  apply t.surj.exists_desc
  intro A x y h
  obtain ⟨g,rfl⟩ := (t.unique x y h).exists
  exact (hf g x).symm

def desc : Y ⟶ Z := (t.exists_desc f hf).choose


@[reassoc (attr := simp)]
lemma comp_desc : p ≫ t.desc f hf = f := (t.exists_desc f hf).choose_spec

@[simp]
lemma desc_app (x : X A) : (t.desc f hf).app (p.app x) = f.app x :=
  congrArg (·.app x) (t.comp_desc f hf)

end

lemma isPullback [Zariski X] [ZariskiSep Y] [ZariskiSep Z]
    {W : Space k} {b : Ac G Z} {q : Z ⟶ W} {f : X ⟶ Z} {g : Y ⟶ W}
    (t : a.IsTorsor p) (u : b.IsTorsor q)
    (hf : a.Equivariant b f) (e : f ≫ q = p ≫ g) : IsPullback f p q g := by
  have uniq {A} {x y : X A} (ef : f.app x = f.app y) (ep : p.app x = p.app y) : x = y := by
    obtain ⟨v,rfl⟩ := (t.unique x y ep).exists
    rw [hf] at ef
    rw [u.free (ef.symm.trans (b.one_act _).symm), a.one_act]
  apply isPullback_of_app e (@uniq)
  intro A z y h
  have hl : ZLocal A fun φ => ∃ x, f.app x = Z.map φ z ∧ p.app x = Y.map φ y := by
    apply (t.surj y).mono
    rintro B φ ⟨x,hx⟩
    have : q.app (f.app x) = q.app (Z.map φ z) := by
      rw [← comp_app, e, comp_app, hx, g.naturality, ← h, q.naturality]
    obtain ⟨v,hv⟩ := (u.unique _ _ this).exists
    exact ⟨a.act v x, (hf v x).trans hv, (t.inv v x).trans hx⟩

  obtain ⟨x,hx⟩ := Zariski.exists_point _
    (by rintro _ _ ψ φ x ⟨e₁,e₂⟩; simp [e₁,e₂])
    (fun h h' => uniq (h.1.trans h'.1.symm) (h.2.trans h'.2.symm)) hl
  refine ⟨x, LocEq.eq (hl.mono ?_), LocEq.eq (hl.mono ?_)⟩
  · rintro B φ ⟨x',h'⟩; rw [← f.naturality, hx φ x' h', h'.1]
  · rintro B φ ⟨x',h'⟩; rw [← p.naturality, hx φ x' h', h'.2]

lemma of_isPullback {Z W : Space k} {b : Ac G Z} {q : Z ⟶ W} {f : X ⟶ Z} {g : Y ⟶ W}
    (u : b.IsTorsor q) (s : IsPullback f p q g) (hf : a.Equivariant b f) (hp : a.Invariant p) :
    a.IsTorsor p where
  inv := hp
  unique x y h := by
    obtain ⟨v,hv⟩ := (u.unique (f.app x) (f.app y) (by simp [s.w_app, h])).exists
    refine ⟨v,s.app_ext ((hf _ _).trans hv) ((hp _ _).trans h), fun w hw => ?_⟩
    exact u.free ((hf _ _).symm.trans ((congrArg f.app hw).trans hv.symm))
  surj := by
    intro A y
    apply (u.surj (g.app y)).mono
    rintro B φ ⟨z,hz⟩
    obtain ⟨x,_,hx⟩ := s.exists_app z _ (hz.trans (g.naturality _ _).symm)
    exact ⟨x,hx⟩

end IsTorsor
end
end OAI.NumberTheory.Langlands.AG.Gr.Ac
