module

public import OAI.NumberTheory.Langlands.AG.Wind

/-!
# Ratio stamp in families
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}

namespace Pennon

variable {M : QC X} (s : M.Sec)

def Fills (j : Y ⟶ Pennon M) :=
  ∀ ⦃A⦄ (y : Y A), s.eval (j.app y).1 ∈ (j.app y).2.sub

section
variable {s} {j : Y ⟶ Pennon M} (h : Fills s j)

def Fills.stream : ((flag M).pull j).sheaf.Sec where
  eval x := ⟨_,h x⟩
  naturality φ e := Subtype.ext ((s.pull (j ≫ π M)).naturality φ e)

abbrev Fills.stamp := ((flag M).pull j).toSeal h.stream

include h
lemma Fills.comp {Z} (f : Z ⟶ Y) : Fills s (f ≫ j) := fun _ x => h (f.app x)

lemma Fills.stamp_comp {Z} (f : Z ⟶ Y) : (h.comp f).stamp = h.stamp.pull f := rfl

end
variable {G : GD X} {H : GD Y} {M : EQC G} {j : Y ⟶ Pennon M.val} {s : M.val.Sec}

abbrev eStamp (v : H.Map (action M).gd j) (h : Fills s j)
    (hs : ∀ ⦃A⦄ {x y : X A} {a} (e : G.Edge a x y), M.act e (s.eval x) = s.eval y) :
    EStamp H :=
  BoatSeal ((eflag M).pull v) h.stream (fun _ _ _ _ e =>
    Subtype.ext (hs ((e.push v).push (action M).map)))

end OAI.NumberTheory.Langlands.AG.Pennon
