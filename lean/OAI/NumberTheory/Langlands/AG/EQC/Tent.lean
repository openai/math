module

public import OAI.NumberTheory.Langlands.AG.EQC.Basic
public import OAI.NumberTheory.Langlands.AG.Limits

/-! # Partial linearizations via global tests -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [CommRing k] {X Y Z : Space k} {G : GD X}

namespace EQC

/-- Candidate linearization, specified by a single isomorphism
on the arrow space. -/
structure Tent (G : GD X) (M : QC X) where
  iso : (QC.pull G.src).obj M ≅ (QC.pull G.tgt).obj M

namespace Tent
variable {M : QC X} (d : Tent G M)

def act {A} {a : G.arr A} {x y} (h : G.Edge a x y) :
    M.obj x →ₗ[A] M.obj y := by
  rw [← h.src, ← h.tgt]
  exact d.iso.hom.appL a

lemma act_def {A} (a : G.arr A) :
    d.act (a := a) ⟨rfl,rfl⟩ = d.iso.hom.appL a := rfl

lemma map_act {A B} {x y : X A} {x' y' : X B} {a a'} (φ : A ⟶ B)
    (h : G.Edge a x y) (h' : G.Edge a' x' y')
    (hx : X.map φ x = x') (hy : X.map φ y = y') (e : G.arr.map φ a = a')
    (v : M.obj x) : M.map φ hy (d.act h v) = d.act h' (M.map φ hx v) := by
  rcases h with ⟨rfl,rfl⟩
  rcases h' with ⟨rfl,rfl⟩
  exact (d.iso.hom.naturality φ e _).symm

/-- Transport over a test with specified endpoints. -/
def move (a : Y ⟶ G.arr) (x y : Y ⟶ X)
    (h : ∀ ⦃A⦄ (u : Y A), G.Edge (a.app u) (x.app u) (y.app u)) :
    (QC.pull x).obj M ⟶ (QC.pull y).obj M :=
  QC.Hom.mk' (fun u => d.act (h u)) (fun φ e v => by
    cases e; exact (d.map_act φ (h _) (h _) (x.naturality ..).symm
      (y.naturality ..).symm (a.naturality ..).symm v).symm)

def Cocycle : Prop :=
  ∀ {A} {x y z : X A} {a b} (h : G.Edge a x y) (i : G.Edge b y z)
    (v : M.obj x), d.act i (d.act h v) = d.act (h.comp i) v

def build (e : d.Cocycle) : EQC G where
  val := M
  act h := d.act h
  act_bij := by
    rintro A x y a ⟨rfl,rfl⟩
    exact Function.bijective_iff_has_inverse.mpr
      ⟨_,QC.inv_hom_app d.iso a, QC.hom_inv_app d.iso a⟩
  act_act h i j l v := by cases l; exact e h i v
  map_act := d.map_act

end Tent
end EQC
end OAI.NumberTheory.Langlands.AG
