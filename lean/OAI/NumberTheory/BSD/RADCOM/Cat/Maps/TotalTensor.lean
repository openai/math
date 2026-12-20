module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalSub
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp

/-!
# Total variants of the biproduct and tensor API
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

variable {C D : Sheet} (F : C.Map D) [F.Total]
variable {X Y Z W : C.Ob} {U V : C.Cut} {f g : C.Arr}

theorem iso_plus_linkT (X : C.Ob) (Y : C.Ob) : (F.link X ⊞ F.link Y).iso = F.addator X Y :=
  F.iso_plus_link (F.dom_all _) (F.dom_all _)

theorem link_plusT (X : C.Ob) (Y : C.Ob) [F.StrictAdd] : F.link (X ⊞ Y) = F.link X ⊞ F.link Y :=
  F.link_plus (F.dom_all _) (F.dom_all _)

theorem addator_pairT (h : f.src = g.src) :
    F.addator f.tgt g.tgt ⊚ F.arr (f.pair g) = (F.arr f).pair (F.arr g) :=
  F.addator_pair h (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem copair_addatorT (h : f.tgt = g.tgt) :
    (F.arr f).copair (F.arr g) ⊚ F.addator f.src g.src = F.arr (f.copair g) :=
  F.copair_addator h (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem addator_plusT (f : C.Arr) (g : C.Arr) :
    F.addator f.tgt g.tgt ⊚ F.arr (f ⊞ g) = (F.arr f ⊞ F.arr g) ⊚ F.addator f.src g.src :=
  F.addator_plus (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _)

section
variable [F.StrictAdd]

theorem arr_pairT (h : f.src = g.src) : F.arr (f.pair g) = (F.arr f).pair (F.arr g) :=
  F.arr_pair h (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem arr_copairT (h : f.tgt = g.tgt) : F.arr (f.copair g) = (F.arr f).copair (F.arr g) :=
  F.arr_copair h (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem arr_plusT (f : C.Arr) (g : C.Arr) : F.arr (f ⊞ g) = F.arr f ⊞ F.arr g :=
  F.arr_plus (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _)

end

variable [C.Tensor] [D.Tensor]

section
variable [F.Sym]

theorem iso_splitT (X : C.Ob) (Y : C.Ob) : (F.split X Y).Iso :=
  F.iso_split (F.dom_all _) (F.dom_all _)

theorem split_one_mulT (X : C.Ob) : F.unit * (F.ob X).id ⊚ F.split 1 X = (F.ob X).id :=
  F.split_one_mul (F.dom_all _)

theorem split_mul_oneT (X : C.Ob) : (F.ob X).id * F.unit ⊚ F.split X 1 = (F.ob X).id :=
  F.split_mul_one (F.dom_all _)

theorem split_assocT (X : C.Ob) (Y : C.Ob) (Z : C.Ob) :
    F.split X Y * (F.ob Z).id ⊚ F.split (X * Y) Z = (F.ob X).id * F.split Y Z ⊚ F.split X (Y * Z) :=
  F.split_assoc (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem split_natT (f : C.Arr) (g : C.Arr) :
    F.arr f * F.arr g ⊚ F.split f.src g.src = F.split f.tgt g.tgt ⊚ F.arr (f * g) :=
  F.split_nat (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem split_nat_onT (hf : f :ₒ X ⟶ Y) (hg : g :ₒ Z ⟶ W) :
    F.arr f * F.arr g ⊚ F.split X Z = F.split Y W ⊚ F.arr (f * g) :=
  F.split_nat_on hf hg (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem split_nat_srcT (hf : f.src = X) (hg : g.src = Y) :
    F.arr f * F.arr g ⊚ F.split X Y = F.split f.tgt g.tgt ⊚ F.arr (f * g) :=
  F.split_nat_src hf hg (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem split_nat_tgtT (hf : f.tgt = X) (hg : g.tgt = Y) :
    F.arr f * F.arr g ⊚ F.split f.src g.src = F.split X Y ⊚ F.arr (f * g) :=
  F.split_nat_tgt hf hg (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem split_swapT (X : C.Ob) (Y : C.Ob) :
    (F.ob X).swap (F.ob Y) ⊚ F.split X Y = F.split Y X ⊚ F.arr (X.swap Y) :=
  F.split_swap (F.dom_all _) (F.dom_all _)

theorem iso_mul_linkT (X : C.Ob) (Y : C.Ob) : (F.link X * F.link Y).iso = F.split X Y :=
  F.iso_mul_link (F.dom_all _) (F.dom_all _)

section
variable [C.Rectangle] [D.Rectangle] [F.PP]

theorem split_cutT [F.Rect] (u : U ≤ X.full) (v : V ≤ Y.full) :
    (F.split X Y).map (F.cut (U * V)) = F.cut U * F.cut V :=
  F.split_cut (F.dom_all _) (F.dom_all _) u v

end

variable [F.StrictMul]

theorem split_idT (X : C.Ob) (Y : C.Ob) : F.split X Y = (F.ob X * F.ob Y).id :=
  F.split_id (F.dom_all _) (F.dom_all _)

theorem ob_mulT (X : C.Ob) (Y : C.Ob) : F.ob (X * Y) = F.ob X * F.ob Y :=
  F.ob_mul (F.dom_all _) (F.dom_all _)

theorem arr_mulT (f : C.Arr) (g : C.Arr) : F.arr (f * g) = F.arr f * F.arr g :=
  F.arr_mul (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem arr_swapT (X : C.Ob) (Y : C.Ob) : F.arr (X.swap Y) = (F.ob X).swap (F.ob Y) :=
  F.arr_swap (F.dom_all _) (F.dom_all _)

theorem apart_obT (h : X.Apart Y) : (F.ob X).Apart (F.ob Y) :=
  F.apart_ob (F.dom_all _) (F.dom_all _) h

theorem link_mulT (X : C.Ob) (Y : C.Ob) : F.link (X * Y) = F.link X * F.link Y :=
  F.link_mul (F.dom_all _) (F.dom_all _)

end

variable [C.Tag] [D.Tag] [F.StrictTag]

theorem arr_enterT (X : C.Ob) (r : ℝ) : F.arr (X.enter r) = (F.ob X).enter r :=
  F.arr_enter (F.dom_all _) r

theorem ob_tagT (X : C.Ob) (r : ℝ) : F.ob (X.tag r) = (F.ob X).tag r :=
  F.ob_tag (F.dom_all _) r

theorem link_tagT (X : C.Ob) (r : ℝ) : F.link (X.tag r) = (F.link X).tag r :=
  F.link_tag (F.dom_all _) r

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
