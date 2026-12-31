module
import OAI.NumberTheory.Langlands.AG.SpaceZariski

public import OAI.NumberTheory.Langlands.AG.Gr.Ac.Quotient

/-! # Torsor transfer and fiber criteria -/

public section

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Gr.Ac
open Space

variable {k : Type} [CommRing k] {A : CommAlgCat.{0} k}
   {G H K X Y Z : Space k} [Gr G] [Gr H] [Gr K]

namespace IsTorsor

variable {a : Ac G X} {b : Ac H Y} {p : X ⟶ Z} {q : Y ⟶ Z}

lemma viaCover [Zariski H] [ZariskiSep Y] [ZariskiSep Z]
    {π : G ⟶ H} {f : X ⟶ Y}
    (surj : ∀ ⦃A⦄ (h : H A), ∃ g, π.app g = h)
    (t : a.IsTorsor p) (c : ZarSurj f)
    (e : f ≫ q = p)
    (h : ∀ ⦃A⦄ (g : G A) (x : X A), f.app (a.act g x) = b.act (π.app g) (f.app x))
    (inj : ∀ ⦃A⦄ (g g' : G A) (x : X A),
      f.app (a.act g x) = f.app (a.act g' x) → π.app g = π.app g') :
    b.IsTorsor q := by
  subst p
  have free : b.Free := by
    intro A g g' y ey
    apply LocEq.eq
    refine (c y).mono ?_
    rintro B φ ⟨x,hx⟩
    obtain ⟨i,r⟩ := surj (H.map φ g)
    obtain ⟨j,s⟩ := surj (H.map φ g')
    rw [← r,← s]
    exact inj i j x (by rw [h,h,hx,r,s,← natural,← natural,ey])

  constructor
  · intro A g y
    apply LocEq.eq
    refine (c y).mono ?_
    rintro B φ ⟨x,hx⟩
    obtain ⟨i,r⟩ := surj (H.map φ g)
    rw [← Space.Hom.naturality,← Space.Hom.naturality,b.natural,← r,← hx,← h]
    exact t.inv _ _
  · intro A y z d
    have l : ZLocal A fun φ => ∃ g, b.act g (Y.map φ y) = Y.map φ z := by
      refine ((c y).and (c z)).mono ?_
      rintro B φ ⟨⟨x,hx⟩,⟨x',hx'⟩⟩
      obtain ⟨i,r⟩ := (t.unique x x' (by simp [hx,hx',d])).exists
      exact ⟨π.app i,by rw [← hx,← h,r,hx']⟩
    obtain ⟨g,hg⟩ := Zariski.exists_point _
      (by intros; simp only [Y.map_comp,← b.natural]; congr 1)
      (fun e e' => free (e.trans e'.symm)) l
    have e : b.act g y = z := LocEq.eq (l.mono (by
      rintro B φ ⟨i,r⟩; rw [b.natural,hg φ i r,r]))
    exact ⟨g,e,fun _ e' => free (e'.trans e.symm)⟩
  · intro A z; exact (t.surj z).mono (by rintro B φ ⟨x,d⟩; exact ⟨f.app x,d⟩)


end IsTorsor

variable (a : Ac (G ×ₛ H) X)

@[expose] def second : Ac H X where
  act g := a.act (1,g)
  one_act _ := a.one_act _
  mul_act _ _ _ := by erw [← a.mul_act]; exact congrArg (a.act · _) (Prod.ext (one_mul _).symm rfl)
  natural φ g x := by
    erw [a.natural]
    exact congrArg (a.act · _) (Prod.ext (base_one ..) rfl)

variable {a} {p : X ⟶ Z}

/-- Forget the second factor in the band of a torsor. -/
lemma IsTorsor.factor [Zariski G] [Zariski H] [ZariskiSep X] [Zariski Z]
    (t : a.IsTorsor p) :
    ∃ (Y : Space k) (_ : Zariski Y) (f : X ⟶ Y) (q : Y ⟶ Z) (b : Ac G Y),
      ZarSurj f ∧ f ≫ q = p ∧
      (∀ ⦃A⦄ (g : (G ×ₛ H) A) (x), f.app (a.act g x) = b.act g.1 (f.app x)) ∧
      b.IsTorsor q := by
  let Y := a.second.quot
  let f : X ⟶ Y := a.second.proj
  have s : a.second.IsTorsor f :=
    Free.quot (fun _ _ _ _ h => congrArg Prod.snd (t.free h))
  obtain ⟨q,hq⟩ := s.exists_desc p (fun _ _ _ => t.inv _ _)
  let d : (G ×ₛ H) ×ₛ X ⟶ G ×ₛ Y := Space.prod.map Space.prod.fst f
  have sd : ZarSurj d := by
    intro A y
    refine (s.surj y.2).mono ?_
    rintro B φ ⟨x,hx⟩
    exact ⟨((G.map φ y.1,1),x),Prod.ext rfl hx⟩
  obtain ⟨m,hm⟩ := sd.exists_desc (a.mor ≫ f) (by
    rintro A ⟨g,x⟩ ⟨g',x'⟩ e
    obtain ⟨h,rfl⟩ := (s.unique x x' (congrArg Prod.snd e)).exists
    have he : g.1 = g'.1 := by have := congrArg Prod.fst e; exact this
    let u : (G ×ₛ H) A := (1,h)
    let v : (G ×ₛ H) A := (1,g'.2*h*g.2⁻¹)
    have mul : g'*u = v*g := Prod.ext
      ((mul_one _).trans (he.symm.trans (one_mul _).symm)) (inv_mul_cancel_right ..).symm
    change f.app _ = f.app (a.act g' (a.act u x))
    rw [← a.mul_act,mul,a.mul_act]
    exact (s.inv v.2 _).symm)
  have r {A : CommAlgCat.{0} k} (g : (G ×ₛ H) A) (x) :
      m.app (g.1,f.app x) = f.app (a.act g x) :=
    congrArg (fun z => z.app (g,x)) hm
  have nat {A B : CommAlgCat.{0} k} (φ : A ⟶ B) (g : G A) (y : Y A) :
      Y.map φ (m.app (g,y)) = m.app (G.map φ g,Y.map φ y) :=
    (m.naturality φ (g,y)).symm

  let b : Ac G Y := {
    act g y := m.app (g,y)
    one_act y := by
      apply LocEq.eq
      refine (s.surj y).mono ?_
      rintro B φ ⟨x,hx⟩
      rw [nat,base_one,← hx]
      exact (r 1 x).trans (congrArg f.app (a.one_act x))
    mul_act g h y := by
      apply LocEq.eq
      refine (s.surj y).mono ?_
      rintro B φ ⟨x,hx⟩
      rw [nat,nat,nat,base_mul,← hx]
      let i : (G ×ₛ H) B := (G.map φ g,1)
      let j : (G ×ₛ H) B := (G.map φ h,1)
      change m.app ((i*j).1,_) = m.app (i.1,m.app (j.1,_))
      rw [r,r,r,mul_act]
    natural := nat }
  refine ⟨Y,inferInstance,f,q,b,s.surj,hq,fun _ _ _ => (r ..).symm,
    t.viaCover (π := Space.prod.fst) (fun _ h => ⟨(h,1),rfl⟩)
      s.surj hq (fun _ _ _ => (r ..).symm) ?_⟩
  intro A g g' x e
  obtain ⟨h,u⟩ := (s.unique _ _ e).exists
  change a.act _ _ = _ at u
  erw [← mul_act] at u
  exact (one_mul _).symm.trans (congrArg Prod.fst (t.free u))

end OAI.NumberTheory.Langlands.AG.Gr.Ac
