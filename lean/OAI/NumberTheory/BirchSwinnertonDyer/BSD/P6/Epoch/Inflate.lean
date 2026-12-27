module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.EpochVia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Link

/-!
# Spectator extension isomorphisms

Extend stars from a zone with a vacuum carrier (`Grows`).
Main: `port` components, `inflate` natural iso.
Respects family reindexing definitionally.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch

open _root_.CategoryTheory CategoryTheory P3.Stars

variable {I J : Type} {s t z : Finset ℝ} (e : Epoch)
variable {u : I → ℝ} {k l m : I → Docking} {q r r' : ℝ → ℝ}
variable {p p' p'' : I → End e.R.W.arch}
variable (hk : (Bgt.basic u).Orb k)
variable (hl : (Bgt.basic u).Orb l)
variable (g : e.Grows s k q t l r p)

@[instance_reducible]
def port (A : Short s) :
    (g.extend u).obj ((e.scheme g.source hk q).obj A) ≅
      (e.scheme g.zone hl r).obj (g.lift A) :=
  (e.porter.bound hk hl g A).gather

theorem point_port (A : Short s) (i : I) :
    (PCat.point _ i).mapIso (e.port hk hl g A) =
      e.porter.port (g.atIndex i) A := rfl

theorem port_trans (hm : (Bgt.basic u).Orb m)
    (h : e.Grows t l r z m r' p')
    (j : e.Grows s k q z m r' p'') (A : Short s) :
    (h.extend u).map (e.port hk hl g A).hom ≫
      (e.port hl hm h (g.lift A)).hom =
    eqToHom (g.extend_obj u h j _) ≫ (e.port hk hm j A).hom := by
  apply PCat.point_ext
  intro i
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map]
  exact e.porter.trans (g.atIndex i) (h.atIndex i) (j.atIndex i) A


private theorem iso_eq {C : Type*} [Category* C]
    (F : C ⥤ C) (h : F = 𝟭 C)
    (X : C) (i : F.obj X ≅ X)
    (e : F.obj (F.obj X) = F.obj X)
    (hi : F.map i.hom ≫ i.hom = eqToHom e ≫ i.hom) :
    i.hom = eqToHom (show F.obj X = X by rw [h]; rfl) := by
  subst h
  exact (cancel_mono i.hom).mp hi

theorem port_refl (h : e.Grows s k q s k q p) (A : Short s) :
    (e.port hk hk h A).hom = eqToHom
      (show (h.extend u).obj ((e.scheme h.source hk q).obj A) =
          (e.scheme h.zone hk q).obj (h.lift A) by
        rw [h.extend_same]; rfl) :=
  iso_eq _ (h.extend_same u) _ _ _ (e.port_trans hk hk h hk h h A)

theorem port_forward (A : Short s) : Forward (e.port hk hl g A).hom :=
  (e.porter.bound hk hl g A).forward_hom

theorem port_forward_inv (A : Short s) : Forward (e.port hk hl g A).inv :=
  (e.porter.bound hk hl g A).forward_inv

theorem porter_links : e.porter.Links := by
  exact porter_links_impl e

@[reassoc] theorem port_natural {A B : Short s} (f : A ⟶ B) :
    (g.extend u).map ((e.scheme g.source hk q).map f) ≫ (e.port hk hl g B).hom =
      (e.port hk hl g A).hom ≫ (e.scheme g.zone hl r).map (homOfLE (leOfHom f :
        g.lift A ≤ g.lift B)) := by
  apply PCat.point_ext
  intro i
  rw [Functor.map_comp, Functor.map_comp]
  exact e.porter_links (g.atIndex i) f


theorem reindex_port (A : Short s) {v : J → ℝ} {j : J → I}
    (hj : (Bgt.basic u).Change (Bgt.basic v) j) :
    (PCat.reindex (hj.can e t)).mapIso (e.port hk hl g A) =
      e.port (hk.reindex hj) (hl.reindex hj) (g.pull j) A := rfl

theorem point_port_eq (A : Short s) (i : I) :
    (PCat.point _ i).mapIso (e.port hk hl g A) =
      e.port (Bgt.orb_const Bgt.spark (k i)) (Bgt.orb_const _ (l i)) (g.atIndex i) A := rfl

@[instance_reducible]
def inflate :
    e.scheme g.source hk q ⋙ g.extend u ≅
      (restrict g.short_le).obj (e.scheme g.zone hl r) :=
  NatIso.ofComponents (e.port hk hl g) (fun f => e.port_natural hk hl g f)

theorem inflate_app (A : Short s) : (e.inflate hk hl g).app A = e.port hk hl g A := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch
