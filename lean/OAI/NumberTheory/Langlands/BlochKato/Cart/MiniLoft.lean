module

public import OAI.NumberTheory.Langlands.BlochKato.Cart.Loft
import OAI.ArithmeticGeometry.Langlands.BareProduct.BareScore
import OAI.NumberTheory.Langlands.ConeContraction
import OAI.NumberTheory.Langlands.ScoreComplete

/-!
# An automatic loft
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato


open Section ArithmeticIntersections.Packet Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]


namespace Cart

variable (C : Cart F) (R : Scope F.Generic F.Model)

def mini (x : Centered C.Ext) : R.Room := R.sun (C.hom.mapCentered x).val

def miniPool : R.Pool where
  set := Set.range (C.mini R)
  gen := Set.range (fun x => (C.hom.mapCentered x).val)
  tensor p q := C.mini R (Function.invFun (C.mini R) p + Function.invFun (C.mini R) q)

namespace Beam

open Langlands

variable {C R} (v : C.Valid) (b : C.Beam R)
include b

theorem mini_iso : Isometry (C.mini R) := Isometry.of_dist_eq fun x y =>
  b.sun_ext.dist_eq x.val y.val

theorem tensor_mini (x y) :
    (C.miniPool R).tensor (C.mini R x) (C.mini R y) = C.mini R (x+y) := by
  simp only [miniPool,Function.leftInverse_invFun b.mini_iso.injective x,
    Function.leftInverse_invFun b.mini_iso.injective y]

theorem sym (g : Sym) (x) : C.mini R (g • x) = g • C.mini R x := by
  rw [mini,mini,C.hom.mapCentered_smul g (C.hom_sym g), Centered.val_smul,b.ren.sun]

theorem supp {x s} (i : Supports s (C.mini R x)) : Supports s x :=
  fun g e => b.mini_iso.injective ((b.sym g x).trans (i g e))

variable [Scope.SunAPI]

theorem mini_zero : C.mini R 0 = 0 := by
  rw [mini, RankHom.mapCentered_zero]
  exact b.valid.sf.sun_zero

include v

theorem pool : (C.miniPool R).Valid where
  mean_zero := by
    rintro _ ⟨x,rfl⟩
    exact (C.hom.mapCentered x).mean_zero
  sun_mem := by
    rintro _ ⟨x,rfl⟩ t
    have i : Isometry C.hom.mapCentered :=
      Isometry.of_dist_eq fun x y => by simp [RankHom.dist_mapCentered]
    exact ⟨dilate t x, by
      rw [mini, i.dilate C.hom.mapCentered_zero, Centered.val_dilate, Score2.dilate_eq]⟩
  zero_mem := ⟨0,b.mini_zero⟩
  closed := b.mini_iso.isClosedEmbedding.isClosed_range
  convex := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ t _ _
    exact ⟨_, b.mini_iso.interp x y t⟩
  hull := by
    rintro _ _ g _ _ _ ⟨x,rfl⟩
    simpa only [← Score2.dilate_eq,one_dilate, mini] using g _ ⟨x,rfl⟩ 1
  symm := by
    rintro g _ ⟨x,rfl⟩
    exact ⟨_,b.sym g x⟩
  gate := by
    rintro g _ ⟨x,rfl⟩
    exact ⟨g • x, by
      rw [mini,mini,C.hom.mapCentered_smul g (v.hom_gate g), Centered.val_smul,b.gate.sun]⟩
  tensor_zero := by
    rintro _ ⟨x,rfl⟩
    rw [← b.mini_zero, b.tensor_mini, add_zero]
  zero_tensor := by
    rintro _ ⟨x,rfl⟩
    rw [← b.mini_zero, b.tensor_mini, zero_add]
  tensor_mem := by
    rintro _ _ _ _ _ _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ _ _
    exact ⟨_,(b.tensor_mini x y).symm⟩
  tensor_dist := by
    rintro _ _ hs ht d _ _ _ _ ⟨x,rfl⟩ ⟨x',rfl⟩ ⟨y,rfl⟩ ⟨y',rfl⟩ i i' j j'
    simp only [b.tensor_mini,b.mini_iso.dist_eq]
    exact v.bare.centered_dist_sq ⟨_,_,hs,ht,
      (b.supp i).prod (b.supp i'),(b.supp j).prod (b.supp j'),d⟩

theorem loft (u : R.Unfolds) : C.Loft R (C.miniPool R) where
  cart := v
  beam := b
  unfold := u
  pool := b.pool v
  bar {s} _ a := ⟨C.heat.line s a,rfl⟩

end Beam
end Cart

end OAI.NumberTheory.Langlands.BlochKato
