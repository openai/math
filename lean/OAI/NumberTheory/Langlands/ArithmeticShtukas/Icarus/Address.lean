module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Pigeon

/-!
# Vertex addresses for DD and EP
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open _root_.Filter LatticeModifications
open scoped Ac

open _root_.CategoryTheory Emission DG

variable {J G H H' : Graph} {C D : Type*} [Category* C] [Category* D]

abbrev hor (u : (H.box J).Rep C) {x y} (a : H.edge x y) (t) :=
  u.map (.horizontal a t)

abbrev ver (u : (H.box J).Rep C) (x) {s t} (k : J.edge s t) :=
  u.map (.vertical x k)

structure Address (p : Pigeon G H) (u : (H.box J).Rep C)
    (q : Pigeon G H') (v : (H'.box J).Rep D) (F : C ⥤ D) where
  iso (x t) : F.obj (u.obj (p.v x,t)) ≅ v.obj (q.v x,t)
  vert (x) {s t} (k : J.edge s t) :
    F.map (ver u (p.v x) k) ≫ (iso x t).hom =
      (iso x s).hom ≫ ver v (q.v x) k

namespace Address
variable {p : Pigeon G H} {u : (H.box J).Rep C}
variable {q : Pigeon G H'} {v : (H'.box J).Rep D} {F : C ⥤ D}
variable (a : Address p u q v F)

def Carries {x y} (t : J.Obj) (m : H.edge (p.v x) (p.v y)) (n : H'.edge (q.v x) (q.v y)) :=
  F.map (hor u m t) ≫ (a.iso y t).hom = (a.iso x t).hom ≫ hor v n t

def Tells :=
  ∀ {x y} (e : G.edge x y) (s : p.paths e) (t : J.Obj),
    ∃ s' : q.paths e, a.Carries t (p.den e s) (q.den e s') ∧
      a.Carries t (p.num e s) (q.num e s')

def Ratios :=
  ∀ {x y} (e : G.edge x y) (s : p.paths e) (t : J.Obj),
    ∃ s' : q.paths e,
    IsIso (hor u (p.den e s) t) → IsIso (hor v (q.den e s') t) →
    ∀ f g, hor u (p.den e s) t ≫ f = hor u (p.num e s) t →
      hor v (q.den e s') t ≫ g = hor v (q.num e s') t →
        F.map f ≫ (a.iso y t).hom = (a.iso x t).hom ≫ g

def transmits (h : a.Tells) : Transmits (p.box J) u (q.box J) v F where
  iso i := a.iso i.1 i.2
  sends
    | .horizontal e t, s => h e s t
    | .vertical x k, _ => ⟨(), by
        change F.map (𝟙 _) ≫ _ = _ ≫ 𝟙 _
        erw [F.map_id,Category.id_comp,Category.comp_id], a.vert x k⟩

def relay (h : a.Ratios) : Relay (p.box J) u (q.box J) v F where
  iso i := a.iso i.1 i.2
  post l r := by
    intro _ _ k
    cases k with
    | horizontal e t =>
      intro s
      obtain ⟨s',w⟩ := h e s t
      refine ⟨s', w (l (.horizontal e t) s) (r (.horizontal e t) s')⟩
    | vertical x e =>
      intro _
      refine ⟨(),fun f g h k => ?_⟩
      change 𝟙 _ ≫ f = _ at h
      change 𝟙 _ ≫ g = _ at k
      rw [Category.id_comp] at h k
      rw [h,k]
      exact a.vert x e

end Address

section

variable {T : Type*} [Category* T]
variable (p : Pigeon G H) (u : Roll (G.box J) T C) (v : Roll (H.box J) T C)

abbrev On (x : G.Obj) (t : J.Obj) (r) :=
  u.live (x,t) r ∧ v.live (p.v x,t) r

abbrev stripeH (w : Roll (G.box J) T C) {x y} (g : G.edge x y) (t r) :=
  w.stroke (.horizontal g t) r

abbrev stripeV (w : Roll (G.box J) T C) (x) {s t} (g : J.edge s t) (r) :=
  w.stroke (.vertical x g) r

structure Stripes where
  iso {x t r} : On p u v x t r → (u.obj (x,t) r ≅ v.obj (p.v x,t) r)
  nav {x t r r'} (g : r ⟶ r') (h h') :
    u.map (x,t) g ≫ (iso h').hom = (iso h).hom ≫ v.map (p.v x,t) g
  ver {x s t} (g : J.edge s t) (r) (h h') :
    stripeV u x g r ≫ (iso h').hom = (iso h).hom ≫ stripeV v (p.v x) g r
  hor {x y} (e : G.edge x y) (s : p.paths e) (t r) (h h') :
    IsIso (stripeH v (p.den e s) t r) ∧
    Emission.Fraction (stripeH u e t r) (iso h) (iso h')
      (stripeH v (p.den e s) t r) (stripeH v (p.num e s) t r)

variable {p u v}

def Stripes.yoke (a : Stripes p u v) : (p.box J).Yoke u v where
  iso _ _ b c := a.iso ⟨b,c⟩
  natural _ _ _ g b c d e := a.nav g ⟨b,c⟩ ⟨d,e⟩
  isIso
    | .horizontal e t,s,r,b,c,d,l => (a.hor e s t r ⟨b,c⟩ ⟨d,l⟩).1
    | .vertical ..,_,_,_,_,_,_ => IsIso.id _
  commute
    | .horizontal e t,s,r,b,c,d,l => (a.hor e s t r ⟨b,c⟩ ⟨d,l⟩).2
    | .vertical x g,_,r,b,c,d,e => by
        change 𝟙 _ ≫ (a.iso _).inv ≫ stripeV u x g r ≫ _ = _
        erw [Category.id_comp,a.ver g r ⟨b,c⟩ ⟨d,e⟩,Iso.inv_hom_id_assoc]
        rfl

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
