module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.NeutralSquare
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Diag
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.N
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.MonIso
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Diag
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

/-!
# Neutral diagonal

Coherent monoidal comparison between the diagonal strong extension
restricted to neutral objects, and the neutral ultraproduct on the
diagonal. Also in the constant case.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet Filter

variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V Z : Coh}
variable [∀ i, (W i).Core] [V.Core] [Z.Core]

namespace Diag
variable {L : Ultra U W V} [L.BundleLaws]
variable {F : ∀ i, Z.Strong (W i)} (D : L.Diag F)

theorem n_exists (X : Z.N.Ob) :
    ∃ b : L.neutral.Bind (fun i => (F i).n.ob X) (D.n.ob X),
      L.nSquare.send b.link = D.link (Z.νη.ob X) :=
  exists_nBind (funext fun i => ((F i).νη_ob X).symm)
    (D.blink (Z.bundle_widen X)).pass

def nlink (X : Z.N.Ob) : L.neutral.UPLink :=
  (D.n_exists X).choose.link

@[simp] theorem src_nlink (X) : (D.nlink X).src = fun i => (F i).n.ob X := rfl
@[simp] theorem tgt_nlink (X) : (D.nlink X).tgt = D.n.ob X := rfl

@[simp] theorem nSquare_nlink (X) :
    L.nSquare.send (D.nlink X) = D.link (Z.νη.ob X) :=
  (D.n_exists X).choose_spec

theorem ofNeutral_nlink (X) :
    L.ofNeutral (D.nlink X) = D.blink (Z.bundle_widen X) :=
  BLink.ext rfl rfl (D.nSquare_nlink X)

theorem nlink_arr {X Y f} (hf : f :ₒ X ⟶ Y) :
    (D.nlink X).Arr (D.nlink Y) (fun i => (F i).n.arr f) (D.n.arr f) := by
  rw [ofNeutral_arr, ofNeutral_nlink, ofNeutral_nlink]
  exact D.blink_arr _ _ (Z.NIncl.arr_on hf)

@[simp] theorem nlink_one : D.nlink 1 = 1 := by
  apply L.nSquare.injective_on (funext fun i => (F i).n.ob_one) D.n.ob_one
  simp [Z.νη.ob_one]

@[simp] theorem nlink_mul (X Y) : D.nlink (X * Y) = D.nlink X * D.nlink Y := by
  apply L.nSquare.injective_on (funext fun i => (F i).n.ob_mulT X Y) (D.n.ob_mulT ..)
  simp [Z.νη.ob_mulT]

theorem nlink_cut {X : Z.N.Ob} {A} (h : A ≤ X.full) :
    (D.nlink X).Cut (fun i => (F i).n.cut A) (D.n.cut A) := by
  rw [← Ob.im_incl h]
  simp only [Sheet.Map.cut_imT]
  exact (D.nlink_arr (f := X.incl A) (X := X.sub A) (Y := X) (by wt)).im

@[simp] theorem nlink_zero : D.nlink 0 = 0 := by
  apply L.nSquare.injective_on (funext fun i => (F i).n.ob_zero) D.n.ob_zero
  simp [Z.νη.ob_zero]

@[simp] theorem nlink_plus (X Y) :
    D.nlink (X ⊞ Y) = (D.nlink X).plus (D.nlink Y) := by
  apply L.nSquare.injective_on (funext fun i => (F i).n.ob_plusT X Y) (D.n.ob_plusT ..)
  simp [Z.νη.ob_plusT]

def nViaIso (K : Z.N.Map (UP U (fun i => (W i).N))) [K.Total] [K.Sym] [K.StrictMul]
    (o : ∀ X, K.ob X = UP.ob U (fun i => (F i).n.ob X))
    (a : ∀ f, K.arr f = UP.arr U (fun i => (F i).n.arr f)) :
    (L.neutral.comp K).MonIso D.n where
  dom _ := D.n.dom_all _
  app X := (D.nlink X).iso
  on X := by
    rw [Sheet.Map.comp_ob,o]
    exact (D.nlink X).iso_on
  natural' f _ _ := by
    rw [Sheet.Map.comp_arr,a]
    exact (D.nlink_arr (f := f) ⟨rfl,rfl⟩).square
  isIso X _ := (D.nlink X).isIso
  monoidal := by
    constructor
    · dsimp only
      rwₒ [D.nlink_one, Sheet.Map.StrictMul.unit_one, Sheet.Map.comp_unit,
        Sheet.Map.StrictMul.unit_one (F := K), ← Ob.id_one, ← Ob.id_one,
        Sheet.Arr.id_comp, L.neutral.arr_idT, Sheet.Arr.comp_id]
      rfl
    · intro X Y _ _
      dsimp only
      have t : (D.nlink X * D.nlink Y).iso.tgt = D.n.ob X * D.n.ob Y :=
        (D.nlink X * D.nlink Y).iso_on.tgt
      rwₒ [D.nlink_mul, D.n.split_idT, Sheet.Map.comp_split, K.split_idT,
        Sheet.Arr.id_comp t, L.neutral.arr_idT, Sheet.Arr.comp_id, o, o]
      rw [← Sheet.Map.UPLink.iso_toLink, Sheet.Map.UPLink.toLink_mul, Sheet.Map.Link.iso_mul]
      rfl

/-- Diagonal comparison. -/
def nIso : (L.neutral.comp ((UP.map U (fun i => (F i).n)).comp (UP.diag U Z.N))).MonIso D.n :=
  D.nViaIso _ (fun _ => UP.map_ob _ (.const ..)) (fun _ => UP.map_arr _ (.const ..))

end Diag

namespace Const

variable {L : Ultra U (fun _ => Z) V} [L.BundleLaws]

/-- Constant diagonal comparison. -/
def nConstIso (D : L.Const) : (L.neutral.comp (UP.diag U Z.N)).MonIso D.n :=
  D.nViaIso _ (fun _ => rfl) (fun _ => rfl)

end Const

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
