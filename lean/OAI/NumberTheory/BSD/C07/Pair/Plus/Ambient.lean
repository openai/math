module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Coordinates
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Slot
public import OAI.NumberTheory.BSD.C07.Pair.Board
public import OAI.NumberTheory.BSD.C07.Horiz.Diag
public import OAI.NumberTheory.BSD.C12.BLex.BoxDefs
public import OAI.NumberTheory.BSD.C03.Faithful
import OAI.NumberTheory.BSD.C04.Herm.Order

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07

variable [RFClosed]
variable {S : ArithSys} {E G : Geo} {cv ch : Color}
variable {κ η : Type} [Finite κ] [Finite η] {Y Z J : Scope}
variable (C : Coupled S E G cv ch κ η Y Z J)

namespace Coupled

@[expose] section

/-- The plain system on the horizontal scope. -/
abbrev H (_C : Coupled S E G cv ch κ η Y Z J) :=
  Horiz.plain S.coord E Z

/-- The coupled system. -/
abbrev F :=
  C.V.box J C.H

/-- Corresponding board at the given pair of diagonal widths. -/
abbrev board (a : κ → ℚ) (c : η → ℚ) : Board S G κ η :=
  C.pkt.board C.B C.w (Herm.diag a) c

def zaxis (j : η) : Axis :=
  C.z j

def zwidth (c : η → ℚ) : Width :=
  diagW (c ∘ C.z.symm)

/-- The horizontal comparison. -/
def zMap (c : η → ℚ) :
    C.H.eval (C.zwidth c) ⟶ᵦ horizObj S.coord c :=
  Horiz.diag S.coord E C.zaxis Z c (C.zwidth c)

/-- Vertical comparison. -/
def yMap (a : κ → ℚ) :
    C.V.eval (C.view.wt a) ⟶ᵦ C.pkt.slot (Herm.diag a) C.B C.w :=
  C.marks.slotMap C.B C.w C.view a

end

variable (a : κ → ℚ) (c : η → ℚ)

/-- Splitting map at width W (which should be the fitted weight). -/
def splitMap' (W : Width) :
    C.F.eval W ⟶ᵦ (C.board a c).obj :=
  (C.yMap a ⊗ₕᵦ C.zMap c) ∘ᵦ C.V.boxSplitHom J C.H W _ _

/-- Splitting map. -/
@[expose] def splitMap :
    C.F.eval (C.wt a c) ⟶ᵦ (C.board a c).obj :=
  C.splitMap' a c (C.wt a c)

theorem splitMap'_def (W) :
    C.splitMap' a c W = (C.yMap a ⊗ₕᵦ C.zMap c) ∘ᵦ C.V.boxSplitHom J C.H W _ _ := by rfl

theorem splitMap_def :
    C.splitMap a c = (C.yMap a ⊗ₕᵦ C.zMap c) ∘ᵦ C.V.boxSplitHom J C.H (C.wt a c) _ _ := by rfl

end Coupled

open scoped ComplexOrder

namespace Coupled

theorem wt_eq (a c) : C.wt a c = C.view.wt a + C.zwidth c := rfl

theorem injective_zaxis : Function.Injective C.zaxis :=
  Subtype.val_injective.comp C.z.injective

theorem range_zaxis : Set.range C.zaxis = (Z : Set Axis) := by
  ext x
  constructor
  · rintro ⟨j,rfl⟩; exact (C.z j).property
  · exact fun hx => ⟨C.z.symm ⟨x,hx⟩,congrArg Subtype.val (C.z.apply_symm_apply _)⟩

theorem zwidth_sub {c d} {j} (h : AxisStep j c d) :
    C.zwidth d - C.zwidth c = (C.zaxis j).w (d j - c j) := by
  rw [zwidth, zwidth, (h.comp_symm C.z).diagW_sub, Function.comp_apply,
    Function.comp_apply, Equiv.symm_apply_apply]
  rfl

variable {C} {a : κ → ℚ} {c : η → ℚ}

theorem Fit.herm_pd (h : C.Fit a c) : (Herm.diag a).PD :=
  Herm.pd_diag_iff.mpr h.vert.pos

theorem Fit.board (h : C.Fit a c)
    {m d K} (hp : C.pkt.Valid m d K) : (C.board a c).Valid m :=
  ⟨⟨_,_,hp⟩, m.pd (Herm.isDiag_diag _) h.herm_pd, h.horiz⟩

theorem Fit.zpd (h : C.Fit a c) : (C.zwidth c).PD Z :=
  diagW_pd.mpr (fun _ => h.horiz _)

namespace Valid

variable (h : C.Valid)
include h

theorem exists_board (hf : C.Fit a c) : ∃ m, (C.board a c).Valid m := by
  obtain ⟨_,_,_,hp⟩ := h.packet
  exact ⟨_, hf.board hp⟩

theorem yFits (y : Y) : y.val.Fits cv :=
  h.view.uni.fits y.property

theorem zFits (j : η) : (C.zaxis j).Fits ch :=
  h.uni.fits (C.z j).property

theorem zvalid : Horiz.Valid Z (C.zwidth c) :=
  ⟨⟨_,h.uni⟩, .diagW h.uni.2⟩

theorem zdiag : Horiz.Diag C.zaxis Z c (C.zwidth c) where
  inj := C.injective_zaxis
  range := C.range_zaxis
  unif := ⟨_,h.uni⟩
  sum := by
    let := Fintype.ofFinite η
    rw [finsum_eq_sum_of_fintype, zwidth, diagW]
    refine Fintype.sum_equiv C.z _ _ (fun j => ?_)
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    rfl

theorem zpos (hf : C.Fit a c) : Horiz.Pos Z (C.zwidth c) :=
  ⟨h.zvalid,hf.zpd⟩

theorem goodPD_H [Horiz.PlainAPI] : C.H.GoodPD :=
  fun _ hg hp => (Horiz.plainLaws _ _).good ⟨⟨⟨_,h.uni⟩,hg⟩,hp⟩

theorem zMap_bijective [Horiz.DiagAPI] :
    Function.Bijective (C.zMap c).obj :=
  Horiz.diag_bijective _ _ h.zdiag

omit h in
@[expose] def yIso [VerticalAPI] (h : C.Valid) (ha : C.view.Fit a) :
    C.V.eval (C.view.wt a) ≅ᵦ C.pkt.slot (Herm.diag a) C.B C.w :=
  h.scored.slotIso C.B C.w ha

theorem yIso_hom [VerticalAPI] (ha : C.view.Fit a) :
    (h.yIso ha).hom = C.yMap a := rfl

omit h in
@[expose] def zIso [Horiz.DiagAPI] (h : C.Valid) (c) :
    C.H.eval (C.zwidth c) ≅ᵦ horizObj S.coord c :=
  (C.zMap c).toIso h.zMap_bijective

theorem zIso_hom [Horiz.DiagAPI] :
    (h.zIso c).hom = C.zMap c := rfl

end Valid

end Coupled

structure Coupled.AmbientLaw : Prop where
  linear_H : C.H.IsLinear S.k
  box : BLex.CanBox₂ J C.V C.H
  linear : C.F.IsLinear S.k
  goodPD : C.F.GoodPD
  split {a c} (hf : C.Fit a c) :
    Function.Bijective (C.splitMap a c).obj

class AmbientAPI : Prop where
  ambient {S : ArithSys} {E G : Geo} {cv ch : Color}
    {κ η : Type} [Finite κ] [Finite η] {Y Z J : Scope}
    {C : Coupled S E G cv ch κ η Y Z J} (h : C.Valid) :
    C.AmbientLaw

alias Coupled.Valid.ambient := AmbientAPI.ambient

namespace Coupled.Valid

variable [AmbientAPI] {C} (h : C.Valid)
variable {a : κ → ℚ} {c : η → ℚ}

include h

theorem linear_H : C.H.IsLinear S.k :=
  h.ambient.linear_H

theorem box : BLex.CanBox₂ J C.V C.H :=
  h.ambient.box

theorem linear : C.F.IsLinear S.k :=
  h.ambient.linear

theorem goodPD : C.F.GoodPD :=
  h.ambient.goodPD

theorem good (hf : C.Fit a c) : C.F.Good (C.wt a c) :=
  h.goodPD _ h.good_wt (h.pd hf)

theorem good_gen (hf : C.Fit a c) : C.F.gen.Good (C.wt a c) :=
  BLex.Good.gen (h.good hf)

theorem splitMap_bijective (hf : C.Fit a c) :
    Function.Bijective (C.splitMap a c).obj :=
  h.ambient.split hf

theorem splitMap'_bijective (hf : C.Fit a c) {W} (hw : W = C.wt a c) :
    Function.Bijective (C.splitMap' a c W).obj := by
  subst W
  exact h.splitMap_bijective hf

@[expose] def split (hf : C.Fit a c) :
    C.F.eval (C.wt a c) ≅ᵦ (C.board a c).obj :=
  (C.splitMap a c).toIso (h.splitMap_bijective hf)

theorem split_hom (hf : C.Fit a c) :
    (h.split hf).hom = C.splitMap a c := rfl

@[expose] def split' (hf : C.Fit a c) {W} (hw : W = C.wt a c) :
    C.F.eval W ≅ᵦ (C.board a c).obj :=
  (C.splitMap' a c W).toIso (h.splitMap'_bijective hf hw)

theorem split'_hom (hf : C.Fit a c) {W} (hw : W = C.wt a c) :
    (h.split' hf hw).hom = C.splitMap' a c W := rfl

theorem split'_rfl (hf : C.Fit a c) : h.split' hf rfl = h.split hf := rfl

end Coupled.Valid
end OAI.NumberTheory.BSD.C07
