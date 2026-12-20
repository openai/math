module

public import OAI.NumberTheory.BSD.C06.XP.Flatten
public import OAI.NumberTheory.BSD.AG.Nary.Distrib
public import OAI.NumberTheory.BSD.AG.VB.Tensor
import OAI.NumberTheory.BSD.Cat.NaryBasic
import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Binary operations on external product structures

Swapping; combining into a product indexed by a sum.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.LexMod.XP₂

open ShaFiniteness Stage AG

variable {C : Stage} [C.Tensor] {R S T : LexChart}
variable {p : AG.Hom T.X R.X} {q : AG.Hom T.X S.X}
variable {F F' : LexMod R C} {G G' : LexMod S C} {H H' : LexMod T C}
variable (x : XP₂ p q F G H)

/-! ## Swapping -/

/-- Exchange the factors. -/
def swap : XP₂ q p G F H where
  iso V U :=
    (x.via U V (.ofVB _) (VB.tensorComm _ _)).trans (Obj.braid _ _)
  naturality V V' U U' g f := by
    have w := x.via_naturality U V (.ofVB _) _ U' V' (.ofVB _) _
      f g _ (VB.tensorComm_natural (g.pull q) (f.pull p))
    exact (Sq.vert ⟨w⟩ (Obj.braid_sq (F.map U U' f) (G.map V V' g))).w

theorem swap_iso (V : S.Obj) (U : R.Obj) :
    x.swap.iso V U =
      (x.via U V (.ofVB _) (VB.tensorComm _ _)).trans (Obj.braid _ _) := rfl

theorem swap_via (V : S.Obj) (U : R.Obj) (W : T.Obj) (e) :
    x.swap.via V U W e = (x.via U V W (e.trans (VB.tensorComm _ _))).trans (Obj.braid _ _) := by
  rw [via, swap_iso, ← Obj.Iso.trans_assoc, ← via_trans]

theorem swap_base : x.swap.base = x.base.trans (Obj.braid _ _) := by
  rw [base, swap_via, ← base_eq_via]
  exact (Line.basePartsFrame₂ ..).iso_isPerm.trans (VB.tensorCommPerm ..).iso_isPerm

@[simp] theorem swap_swap : x.swap.swap = x := by
  apply XP₂.ext
  intro U V
  rw [← via_refl, swap_via, swap_via, ← VB.tensorComm_symm (V.vb.pull q), XP.vb_trans_cancel,
    via_refl]
  exact Obj.Iso.ext fun a => Obj.braid_braid_apply _

section
variable {x} {y : XP₂ p q F' G' H'} {f : F.Hom F'} {g : G.Hom G'} {h : H.Hom H'}

theorem IsMap.swap (w : x.IsMap y f g h) : x.swap.IsMap y.swap g f h := by
  intro V U
  rw [swap_iso, swap_iso]
  exact (Sq.vert ⟨w.via ..⟩ (Obj.braid_sq (f.app U) (g.app V))).w

theorem isMap_swap : x.swap.IsMap y.swap g f h ↔ x.IsMap y f g h :=
  ⟨fun w => by simpa only [swap_swap] using w.swap, IsMap.swap⟩

end

/-! ## Combining -/

section

variable {X Y Z : Space} (p : AG.Hom Z X) (q : AG.Hom Z Y)
variable {U U' : VB X} {V V' : VB Y}

abbrev splitIso (e : U ≃ᵥ U') (d : V ≃ᵥ V') :
    splitVB₂ p q U V ≃ᵥ splitVB₂ p q U' V' :=
  (e.pull p).tensor (d.pull q)

theorem splitIso_isPerm {e : U ≃ᵥ U'} {d : V ≃ᵥ V'} (he : e.IsPerm) (hd : d.IsPerm) :
    (splitIso p q e d).IsPerm :=
  (he.pull p).tensor (hd.pull q)

end

theorem via_splitIso (U : R.Obj) (V : S.Obj) (U' : R.Obj) (V' : S.Obj) (W : T.Obj)
    (a : W.vb ≃ᵥ splitVB₂ p q U.vb V.vb) (e : U.vb ≃ᵥ U'.vb) (d : V.vb ≃ᵥ V'.vb) :
    x.via U' V' W (a.trans (splitIso p q e d)) =
      (x.via U V W a).trans ((F.mapIso U U' e).tens (G.mapIso V V' d)) := by
  have t := x.via_naturality U V W a U' V' W (a.trans (splitIso p q e d))
    e.hom d.hom W.vb.id (by rfl)
  rw [map_id] at t
  exact Obj.Iso.ext fun z => DFunLike.congr_fun t z

variable {ι κ : Type} [Finite ι] [Finite κ]

section

variable (X : ι → Space) {Y Z : Space} (p : AG.Hom Z Y)
variable (u : ∀ i, AG.Hom Y (X i)) (r : ∀ i, AG.Hom Z (X i))
variable (hu : ∀ i, r i = (u i).comp p)

include hu

def pullSplit (U : ∀ i, VB (X i)) :
    splitVB r U ≃ᵥ (splitVB u U).pull p :=
  (XP.splitProjEq (funext hu) U).trans (XP.pullSplit u p U)

theorem pullSplit_isPerm (U : ∀ i, VB (X i)) : (pullSplit X p u r hu U).IsPerm :=
  (XP.splitProjEq_isPerm ..).trans (XP.pullSplit_isPerm ..)

theorem pullSplit_natural {U U' : ∀ i, VB (X i)} (f : ∀ i, U i ⟶ᵥ U' i) :
    (pullSplit X p u r hu U').hom.comp (splitHom r f) =
      ((splitHom u f).pull p).comp (pullSplit X p u r hu U).hom :=
  XP.compose_square (XP.splitProjEq_natural (funext hu) f) (XP.pullSplit_natural u p f)

end

theorem tensor_square {X : Space} {A B A' B' C D C' D' : VB X}
    {e : A ≃ᵥ B} {e' : A' ≃ᵥ B'} {d : C ≃ᵥ D} {d' : C' ≃ᵥ D'}
    {f : A ⟶ᵥ A'} {g : B ⟶ᵥ B'} {i : C ⟶ᵥ C'} {j : D ⟶ᵥ D'}
    (h : e'.hom.comp f = g.comp e.hom) (k : d'.hom.comp i = j.comp d.hom) :
    (e'.tensor d').hom.comp (f.tensor i) = (g.tensor j).comp (e.tensor d).hom := by
  simp only [VB.Iso.tensor_hom, ← VB.Hom.comp_tensor_comp, h, k]

section

variable (X : ι ⊕ κ → Space) {Y Z D : Space} (p : AG.Hom D Y) (q : AG.Hom D Z)
variable (u : ∀ i, AG.Hom Y (X (.inl i))) (v : ∀ j, AG.Hom Z (X (.inr j)))
variable (r : ∀ z, AG.Hom D (X z))
variable (hu : ∀ i, r (.inl i) = (u i).comp p) (hv : ∀ j, r (.inr j) = (v j).comp q)

def splitSum (U : ∀ z, VB (X z)) :
    splitVB r U ≃ᵥ splitVB₂ p q
      (splitVB u fun i => U (.inl i)) (splitVB v fun j => U (.inr j)) :=
  (VB.prodTensorSum _).trans
    ((pullSplit (fun i => X (.inl i)) p u (fun i => r (.inl i)) hu fun i => U (.inl i)).tensor
      (pullSplit (fun j => X (.inr j)) q v (fun j => r (.inr j)) hv fun j => U (.inr j)))

theorem splitSum_isPerm (U : ∀ z, VB (X z)) : (splitSum X p q u v r hu hv U).IsPerm :=
  (VB.prodTensorSum_isPerm _).trans ((pullSplit_isPerm ..).tensor (pullSplit_isPerm ..))

theorem splitSum_natural {U U' : ∀ z, VB (X z)} (f : ∀ z, U z ⟶ᵥ U' z) :
    (splitSum X p q u v r hu hv U').hom.comp (splitHom r f) =
      (splitHom₂ p q (splitHom u fun i => f (.inl i)) (splitHom v fun j => f (.inr j))).comp
        (splitSum X p q u v r hu hv U).hom :=
  XP.compose_square (VB.prodTensorSum_natural fun z => (f z).pull (r z))
    (tensor_square
      (pullSplit_natural (fun i => X (.inl i)) p u _ hu fun i => f (.inl i))
      (pullSplit_natural (fun j => X (.inr j)) q v _ hv fun j => f (.inr j)))

end

variable (x' : XP₂ p q F' G' H')
variable {L : ι ⊕ κ → LexChart}
variable {u : ∀ i, AG.Hom R.X (L (.inl i)).X} {v : ∀ j, AG.Hom S.X (L (.inr j)).X}
variable (r : ∀ z, AG.Hom T.X (L z).X)
variable (M M' : ∀ z, LexMod (L z) C)
variable (y : XP u (fun i => M (.inl i)) F) (z : XP v (fun j => M (.inr j)) G)
variable (y' : XP u (fun i => M' (.inl i)) F') (z' : XP v (fun j => M' (.inr j)) G')
variable (hu : ∀ i, r (.inl i) = (u i).comp p) (hv : ∀ j, r (.inr j) = (v j).comp q)

abbrev midL (L : ι ⊕ κ → LexChart) (R : LexChart) (u : ∀ i, AG.Hom R.X (L (.inl i)).X)
    (U : ∀ t, (L t).Obj) : R.Obj :=
  .ofVB (splitVB u fun i => (U (.inl i)).vb)

abbrev midR (L : ι ⊕ κ → LexChart) (S : LexChart) (v : ∀ j, AG.Hom S.X (L (.inr j)).X)
    (U : ∀ t, (L t).Obj) : S.Obj :=
  .ofVB (splitVB v fun j => (U (.inr j)).vb)

/-- Combine two external products into a product indexed by the sum. -/
def combine : XP r M H where
  iso U :=
    (x.via (midL L R u U) (midR L S v U) (.ofVB _)
      (splitSum (fun t => (L t).X) p q u v r hu hv fun t => (U t).vb)).trans
      (((y.iso fun i => U (.inl i)).tens (z.iso fun j => U (.inr j))).trans
        (Obj.tensorSum fun t => (M t).obj (U t)).symm)
  naturality U U' f := by
    have w := x.via_naturality (midL L R u U) (midR L S v U) (.ofVB _) _
      (midL L R u U') (midR L S v U') (.ofVB _) _
      (splitHom u fun i => f (.inl i)) (splitHom v fun j => f (.inr j)) (splitHom r f)
      (splitSum_natural (fun t => (L t).X) p q u v r hu hv f)
    have s := Sq.tens
      (y.naturality_sq (fun i => U (.inl i)) (fun i => U' (.inl i)) (fun i => f (.inl i)))
      (z.naturality_sq (fun j => U (.inr j)) (fun j => U' (.inr j)) (fun j => f (.inr j)))
    exact (Sq.vert ⟨w⟩ (s.vert
      (Obj.tensorSum_sq fun t => (M t).map (U t) (U' t) (f t)).vinv)).w

theorem combine_iso (U : ∀ t, (L t).Obj) :
    (x.combine r M y z hu hv).iso U =
    (x.via (midL L R u U) (midR L S v U) (.ofVB _)
      (splitSum (fun t => (L t).X) p q u v r hu hv fun t => (U t).vb)).trans
      (((y.iso fun i => U (.inl i)).tens (z.iso fun j => U (.inr j))).trans
        (Obj.tensorSum fun t => (M t).obj (U t)).symm) := rfl

/-- Comparison using chosen representatives at the two intermediate stages. -/
theorem combine_via (U : ∀ t, (L t).Obj) (V : R.Obj) (W : S.Obj) (A : T.Obj)
    (e : V.vb ≃ᵥ splitVB u fun i => (U (.inl i)).vb)
    (d : W.vb ≃ᵥ splitVB v fun j => (U (.inr j)).vb)
    (a : A.vb ≃ᵥ splitVB₂ p q V.vb W.vb) :
    (x.combine r M y z hu hv).via U A
      ((a.trans (splitIso p q e d)).trans
        (splitSum (fun t => (L t).X) p q u v r hu hv fun t => (U t).vb).symm) =
      (x.via V W A a).trans
        (((y.via (fun i => U (.inl i)) V e).tens (z.via (fun j => U (.inr j)) W d)).trans
          (Obj.tensorSum fun t => (M t).obj (U t)).symm) := by
  rw [XP.via, combine_iso, ← Obj.Iso.trans_assoc, ← via_trans, XP.vb_trans_cancel,
    x.via_splitIso V W (midL L R u U) (midR L S v U)]
  unfold XP.via
  rw [Obj.Iso.trans_tens]
  rfl

theorem combine_base :
    (x.combine r M y z hu hv).base =
      x.base.trans ((y.base.tens z.base).trans (Obj.tensorSum fun t => (M t).base).symm) := by
  have b := x.combine_via r M y z hu hv
    (fun t => (L t).baseObj) R.baseObj S.baseObj T.baseObj
    (Line.basePartsFrame u).iso (Line.basePartsFrame v).iso (Line.basePartsFrame₂ p q).iso
  rw [← XP.base_eq_via] at b
  · exact b
  · exact ((Line.basePartsFrame₂ ..).iso_isPerm.trans
      (splitIso_isPerm _ _ (Line.basePartsFrame u).iso_isPerm (Line.basePartsFrame v).iso_isPerm)).trans
        (splitSum_isPerm ..).symm

variable {x x' y z y' z' M M'}

theorem IsMap.combine {f : F.Hom F'} {g : G.Hom G'} {h : H.Hom H'}
    (w : x.IsMap x' f g h) (m : ∀ t, (M t).Hom (M' t))
    (wl : y.IsMap y' (fun i => m (.inl i)) f)
    (wr : z.IsMap z' (fun j => m (.inr j)) g) :
    (x.combine r M y z hu hv).IsMap (x'.combine r M' y' z' hu hv) m h := by
  intro U
  rw [combine_iso, combine_iso]
  exact (Sq.vert ⟨w.via ..⟩
    (((wl.sq fun i => U (.inl i)).tens (wr.sq fun j => U (.inr j))).vert
      (Obj.tensorSum_sq fun t => (m t).app (U t)).vinv)).w

end OAI.NumberTheory.BSD.LexMod.XP₂
