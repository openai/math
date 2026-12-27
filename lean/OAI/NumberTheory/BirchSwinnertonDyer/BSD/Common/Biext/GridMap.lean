module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrameGrid.Side
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.BiextPt

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace Biext

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {A B : GS R} (P : Biext A B)
  {f : R →+* S} {g : R →+* T} (i : S →+* T) (e : i.comp f = g)
  {ι : Type} [Fintype ι]

def mapSlice (b) :
    (P.obj f).h.Slice b →+ (P.obj g).h.Slice (B.map i e b) :=
  AddMonoidHom.mk'
    (fun u => ⟨P.map i e u.val, by simp⟩)
    (fun _ _ => FrameGrid.Side.Slice.ext (P.map_h i e (by simp)))

theorem mapSlice_val (b u) : (P.mapSlice i e b u).val = P.map i e u.val := rfl

open FrameGrid.Side

@[simp] theorem map_h_zero (b) :
    P.map i e ((P.obj f).h.zero b) = (P.obj g).h.zero (B.map i e b) :=
  congrArg Slice.val (map_zero (P.mapSlice i e b))

@[simp] theorem map_v_zero (a) :
    P.map i e ((P.obj f).v.zero a) = (P.obj g).v.zero (A.map i e a) :=
  P.flip.map_h_zero i e a

@[simp] theorem map_h_neg (x) :
    P.map i e ((P.obj f).h.neg x) = (P.obj g).h.neg (P.map i e x) :=
  by exact congrArg Slice.val (map_neg (P.mapSlice i e ((P.obj f).snd x)) ⟨x,rfl⟩)

@[simp] theorem map_v_neg (x) :
    P.map i e ((P.obj f).v.neg x) = (P.obj g).v.neg (P.map i e x) :=
  P.flip.map_h_neg i e x

@[simp] theorem map_h_mul (n x) :
    P.map i e ((P.obj f).h.mul n x) = (P.obj g).h.mul n (P.map i e x) := by
  simpa only [val_zsmul,mapSlice_val] using
    congrArg Slice.val (map_zsmul (P.mapSlice i e _) n ⟨x,rfl⟩)

@[simp] theorem map_v_mul (n x) :
    P.map i e ((P.obj f).v.mul n x) = (P.obj g).v.mul n (P.map i e x) :=
  P.flip.map_h_mul i e n x

theorem map_h_sum {x : ι → (P.obj f).E} {b}
    (s : ∀ j, (P.obj f).snd (x j) = b) :
    P.map i e ((P.obj f).h.sum b x) =
      (P.obj g).h.sum (B.map i e b) (fun j => P.map i e (x j)) := by
  simpa only [val_sum,mapSlice_val] using
    congrArg Slice.val (map_sum (P.mapSlice i e b) (fun j => ⟨_,s j⟩) Finset.univ)

theorem map_v_sum {x : ι → (P.obj f).E} {a}
    (s : ∀ j, (P.obj f).fst (x j) = a) :
    P.map i e ((P.obj f).v.sum a x) =
      (P.obj g).v.sum (A.map i e a) (fun j => P.map i e (x j)) :=
  P.flip.map_h_sum i e s

theorem map_ratio {x y : (P.obj f).E}
    (h : (P.obj f).fst x = (P.obj f).fst y)
    (k : (P.obj f).snd x = (P.obj f).snd y) :
    Units.map i.toMonoidHom ((P.obj f).ratio x y) =
      (P.obj g).ratio (P.map i e x) (P.map i e y) :=
  (P.obj g).eq_ratio _ (by rw [← P.map_smul,(P.obj f).ratio_smul h k])

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
