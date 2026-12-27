module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace FrameGrid.Graph
variable {R A B C D X Y : Type} [CommRing R]
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [AddCommGroup X] [AddCommGroup Y]
variable {P : FrameGrid R A B} {Q : FrameGrid R C D} {T : FrameGrid R X Y}
variable {f : A →+ C} {g : D →+ B} {h : C →+ X} {k : Y →+ D}

variable (u : P.Graph Q f g) (v : Q.Graph T h k)

def refl (P : FrameGrid R A B) : P.Graph P (.id _) (.id _) where
  rel := Eq
  fst e := e ▸ rfl
  snd e := e ▸ rfl
  forth x _ t := ⟨x,⟨t,rfl⟩,fun _ p => p.2.symm⟩
  back y _ t := ⟨y,⟨t,rfl⟩,fun _ p => p.2⟩
  smul _ _ _ e := e ▸ rfl
  add_h e e' _ := by rw [e,e']
  add_v e e' _ := by rw [e,e']

def flip : Q.flip.Graph P.flip g f where
  rel y x := u.rel x y
  fst := u.snd
  snd := u.fst
  forth := u.back
  back := u.forth
  smul r _ _ e := u.smul r e
  add_h e e' := u.add_v e e'
  add_v e e' := u.add_h e e'

theorem right_unique {x y z} (hy : u.rel x y) (hz : u.rel x z) (e : Q.snd y = Q.snd z) :
    y = z := (u.forth x _ (u.snd hz)).unique ⟨e,hy⟩ ⟨rfl,hz⟩

theorem left_unique {x y z} (hx : u.rel x z) (hy : u.rel y z) (e : P.fst x = P.fst y) :
    x = y := u.flip.right_unique hx hy e

def trans : P.Graph T (h.comp f) (g.comp k) where
  rel x z := ∃ y, u.rel x y ∧ v.rel y z
  fst := by rintro _ _ ⟨_,s,t⟩; rw [v.fst t,u.fst s]; rfl
  snd := by rintro _ _ ⟨_,s,t⟩; rw [u.snd s,v.snd t]; rfl
  smul := by rintro r _ _ ⟨_,s,t⟩; exact ⟨_,u.smul r s,v.smul r t⟩
  add_h := by
    rintro _ _ _ _ ⟨_,s,t⟩ ⟨_,s',t'⟩ e
    exact ⟨_,u.add_h s s' (by rw [v.snd t,v.snd t',e]),v.add_h t t' e⟩
  add_v := by
    rintro _ _ _ _ ⟨_,s,t⟩ ⟨_,s',t'⟩ e
    exact ⟨_,u.add_v s s' e,v.add_v t t' (by rw [u.fst s,u.fst s',e])⟩
  forth x b e := by
    obtain ⟨y,hy,s⟩ := (u.forth x (k b) e).exists
    obtain ⟨z,hz,t⟩ := (v.forth y b hy).exists
    refine ⟨z,⟨hz,y,s,t⟩,?_⟩
    rintro z' ⟨hz', y',s',t'⟩
    obtain rfl := u.right_unique s s' (by rw [hy,v.snd t',hz'])
    exact v.right_unique t' t (hz'.trans hz.symm)
  back z a e := by
    obtain ⟨y,hy,t⟩ := (v.back z (f a) e).exists
    obtain ⟨x,hx,s⟩ := (u.back y a hy).exists
    refine ⟨x,⟨hx,y,s,t⟩,?_⟩
    rintro x' ⟨hx', y',s',t'⟩
    obtain rfl := v.left_unique t t' (by rw [hy,u.fst s',hx'])
    exact u.left_unique s' s (hx'.trans hx.symm)

end FrameGrid.Graph

open CategoryTheory

namespace Biext
variable {R S : Type} [CommRing R] [CommRing S]
variable {A B C D X Y : GS R} {P : Biext A B} {Q : Biext C D} {T : Biext X Y}
variable {f : A ⟶ C} {g : D ⟶ B} {h : C ⟶ X} {k : Y ⟶ D}

namespace Adjoint
variable (u : P.Adjoint Q f g) (v : Q.Adjoint T h k)

def refl (P : Biext A B) : P.Adjoint P (𝟙 A) (𝟙 B) where
  graph a := .refl (P.obj a)
  naturality _ _ := congrArg _

def flip : Q.flip.Adjoint P.flip g f where
  graph a := (u.graph a).flip
  naturality i e _ _ p := u.naturality i e p

def trans : P.Adjoint T (f ≫ h) (k ≫ g) where
  graph a := (u.graph a).trans (v.graph a)
  naturality i e := by rintro _ _ ⟨_,s,t⟩; exact ⟨_,u.naturality i e s,v.naturality i e t⟩

def bc (a : R →+* S) : (P.bc a).Adjoint (Q.bc a) (f.bc a) (g.bc a) where
  graph b := u.graph (b.comp a)
  naturality i e := u.naturality i (right_whisker a e)

end Adjoint

namespace IsAdjoint

theorem refl (P : Biext A B) : P.IsAdjoint P (𝟙 A) (𝟙 B) := ⟨.refl P⟩

theorem flip (u : P.IsAdjoint Q f g) : Q.flip.IsAdjoint P.flip g f :=
  let ⟨v⟩ := u; ⟨v.flip⟩

theorem trans (u : P.IsAdjoint Q f g) (v : Q.IsAdjoint T h k) :
    P.IsAdjoint T (f ≫ h) (k ≫ g) :=
  let ⟨w⟩ := u; let ⟨z⟩ := v; ⟨w.trans z⟩

theorem bc (u : P.IsAdjoint Q f g) (a : R →+* S) :
    (P.bc a).IsAdjoint (Q.bc a) (f.bc a) (g.bc a) :=
  let ⟨w⟩ := u; ⟨w.bc a⟩

end IsAdjoint
end Biext

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
