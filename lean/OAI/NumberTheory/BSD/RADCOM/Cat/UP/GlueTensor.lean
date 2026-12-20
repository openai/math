module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Glue
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.FubiniTensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.MapTensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.PreStrict

/-!
# Two-level compatibility and tensor
-/

@[expose] public section
noncomputable section
open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP.Glue

variable {ι : Type*} {κ : ι → Type*} {Ω : Type*}
variable {U : Ultrafilter ι} {V : ∀ i, Ultrafilter (κ i)} {z : ∀ i, κ i → Ω}
variable {C : Ω → Sheet} [∀ w, (C w).Length]
variable {X Y : ∀ w, (C w).Ob}
variable {A : ∀ w, (C w).Cut}
variable {f g : ∀ w, (C w).Arr}
variable [UPTheory] [∀ i, Small.{1} (κ i)] [Small.{1} ι] [Small.{1} Ω]
variable [∀ w, (C w).Reg]
local notation "W" => fubiniOn U V z
variable {D : ι → Sheet} [∀ i, (D i).Length]
variable {E : Sheet} (G : (UP U D).Map E)
variable (F : ∀ i, (UP (V i) (fun j => C (z i j))).Map (D i))
variable [∀ i, (F i).Total] [∀ i, (F i).PP] [∀ i, (F i).LengthPreserving]
variable {G F}
variable {l l' : ∀ i, (F i).UPLink} {m m' : G.UPLink} {n n' : (join z C G F).UPLink}
local notation "Src" X:arg " ⇝ " l:arg =>
  ∀ᶠ i in (U : Filter _), ∀ᶠ j in (V i : Filter _), X (z i j) = Map.UPLink.src (l i) j
local notation "H" => Map.comp (map U F) (fubini U V z C)

variable [∀ w, (C w).Tensor] [∀ w, (C w).Rectangle] [∀ w, (C w).ProductLength]
variable [∀ i, (D i).Tensor] [∀ i, (D i).Rectangle] [∀ i, (D i).ProductLength] [∀ i, (D i).Reg]
variable [E.Tensor]
variable [∀ i, (F i).Sym] [G.Sym]

theorem one : Glue z C (fun _ => 1 : ∀ i, (F i).UPLink) (1 : G.UPLink) 1 := by
  have s : Src (fun _ => 1) ⇝ (fun _ => 1 : ∀ i, (F i).UPLink) :=
    .of_forall fun _ => .of_forall fun _ => rfl
  have e : innerLink s fits_one = 1 := by
    apply Map.Link.ext (ob_one W C)
    rw [iso_innerLink, Map.Link.iso_one, Map.comp_unit_strict, map_unit]
    exact arr_congr (.of_forall fun i => Map.Link.iso_one (F i))
  apply of_seq s fits_one
  rw [e, Map.UPLink.toLink_one, Map.UPLink.toLink_one]
  exact .one

theorem mul (h : Glue z C l m n) (k : Glue z C l' m' n') :
    Glue z C (fun i => l i * l' i) (m * m') (n * n') := by
  have s : Src (fun w => n.src w * n'.src w) ⇝ (fun i => l i * l' i) := by
    filter_upwards [h.src,k.src] with i a b
    filter_upwards [a,b] with j x y using congrArg₂ _ x y
  have e : innerLink s (n.fits.mul n'.fits) =
      innerLink h.src n.fits * innerLink k.src n'.fits := by
    apply Map.Link.ext (ob_mul n.fits n'.fits)
    rw [iso_innerLink, Map.Link.iso_mul, iso_innerLink, iso_innerLink,
      Map.comp_split_strict _ _ (Map.dom_all ..) (Map.dom_all ..)]
    change _ = _ ⊚ (map U F).split
      ((fubini U V z C).ob (ob W n.src)) ((fubini U V z C).ob (ob W n'.src))
    have a := fits_iso h.src n.fits
    have b := fits_iso k.src n'.fits
    rw [fubini_ob n.fits, fubini_ob n'.fits, map_split F n.fits.outer n'.fits.outer,
      ← arr_mul a b, ← arr_comp (a.mul b) (fits_split F n.fits.outer n'.fits.outer)]
    apply arr_congr
    filter_upwards [h.src,k.src] with i x y
    rw [ob_congr x,ob_congr y]
    exact Map.Link.iso_mul (l i).toLink (l' i).toLink
  apply of_seq s (n.fits.mul n'.fits)
  rw [e, Map.UPLink.toLink_mul, Map.UPLink.toLink_mul]
  exact h.seq.mul k.seq

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP.Glue
