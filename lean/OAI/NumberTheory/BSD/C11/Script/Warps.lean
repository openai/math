module

public import OAI.NumberTheory.BSD.C09.Chart.SheetTensor
public import OAI.NumberTheory.BSD.C11.Script.Defs
public import OAI.NumberTheory.BSD.Cat.Mat.KLin
import OAI.NumberTheory.BSD.C09.Chart.Follows

/-!
# Tensor-compatible scripts

In addition to covariance under simultaneous position permutations,
assume the tensor rule (Grid) for any concatenation.
The rule tests a probe on the concatenated word against its restrictions.
It is preserved under grouping and change of coordinates.

Also: compatibility with an ambient system of scalars.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open scoped Quaternion

namespace OAI.NumberTheory.BSD.C11.Script

variable {G : Stage} [G.Tensor] [G.Full] {X : G.Obj} {ι κ : Type}

section Tensor
variable [G.TensorFlat] [G.TensorVol]

structure Warps (S : Script X ι) : Prop extends S.Covariant where
  warp (u v : Word X ι) (x : QCol u.axis) (y : QCol v.axis) :
    ColumnChart.Warps
      ((S.col u).probe x) ((S.col v).probe y)
      ((S.col (u.add v)).probe (Matrix.fromRows x y))
      (.refl _)

namespace Warps
variable {S : Script X ι}

theorem grid (h : S.Warps) (u v : Word X ι)
    (x : QCol u.axis) (y : QCol v.axis) :
    (u.obj.rect v.obj).Grid
      ((S.col u).base.probe x) ((S.col v).base.probe y)
      ((S.col (u.add v)).base.probe (Matrix.fromRows x y)) := by
  have he := (h.warp u v x y).base
  rw [(ColumnChart.Follows.refl _).base] at he
  exact he

theorem integral_tens (h : S.Warps) (u v : Word X ι)
    (x : QCol u.axis) (y : QCol v.axis) {f g}
    (hf : ((S.col u).probe x).Integral f)
    (hg : ((S.col v).probe y).Integral g) :
    ((S.col (u.add v)).probe (Matrix.fromRows x y)).Integral (f ⊗ₕ g) :=
  (h.warp u v x y).integral_of_sq hf hg (by ext; rfl)

variable [Word.Coherence]

theorem group (h : S.Warps) (w : Word X ι) : (S.group w).Warps where
  toCovariant := h.toCovariant.group w
  warp u v x y := by
    rw [h.toCovariant.group_add]
    exact h.warp (w.bind u) (w.bind v) x y

variable [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem rebase (h : S.Warps) (M : Matrix ι κ ℍ) : (S.rebase M).Warps where
  toCovariant := h.toCovariant.rebase M
  warp u v x y := by
    rw [h.toCovariant.rebase_add, rebase_col, rebase_col, QColumn.probe_rebase,
      QColumn.probe_rebase]
    exact h.warp _ _ _ _

end Warps
end Tensor

variable {K : Type*} [Semiring K]

def Scalars (S : Script X ι) (c : G.Scalars K) : Prop :=
  ∀ w, (S.col w).Scalars c

variable {S : Script X ι} {c : G.Scalars K}

theorem Scalars.group (h : S.Scalars c) (w : Word X ι) :
    (S.group w).Scalars c :=
  fun v => h (w.bind v)

theorem Scalars.rebase [Fintype ι] [DecidableEq ι] (h : S.Scalars c) (M : Matrix ι κ ℍ) :
    (S.rebase M).Scalars c :=
  fun w => (h (w.rebase ι)).rebase _

theorem Warps.scalars_of_base [Fintype ι] [DecidableEq ι] [G.TensorFlat] [G.TensorVol]
    (h : S.Warps) {k : G.KLin K} (hk : S.base.Scalars k.toScalars) :
    S.Scalars k.toScalars := by
  intro w
  induction w using Word.induction with
  | one => exact hk
  | add u v hu _ =>
    intro r z
    rw [k.map_tens u.obj v.obj, ← Matrix.fromRows_toRows z]
    exact h.integral_tens u v z.toRows₁ z.toRows₂ (hu r _) (Chart.integral_id ..)
  | perm u v e hu =>
    intro r z
    exact ((h.perm u v e z).integral_iff (k.comm _ r)).mp (hu r _)

end OAI.NumberTheory.BSD.C11.Script

namespace OAI.NumberTheory.BSD.C11.Word

variable {G : Stage} [G.Tensor] [G.TensorVol] {X : G.Obj}

theorem obj_vol {ι : Type} (w : Word X ι) :
    w.obj.vol = X.vol ^ Fintype.card w.idx := by
  change (w.rebase Unit).obj.vol = X.vol ^ Fintype.card (w.rebase Unit).idx
  induction w.rebase Unit using Word.induction with
  | one =>
    change X.vol = X.vol ^ Fintype.card Unit
    rw [Fintype.card_unit, pow_one]
  | add u v hu hv =>
    change (u.obj ⊗ₒ v.obj).vol = X.vol ^ Fintype.card (u.idx ⊕ v.idx)
    rw [TensorVol.vol_tens, Fintype.card_sum, pow_add, hu, hv]
  | perm u v e hu =>
    rw [← (u.permObj v e).vol_eq, hu, Fintype.card_congr e]

theorem obj_vol_one {ι : Type} (w : Word X ι) (h : X.vol = 1) : w.obj.vol = 1 := by
  rw [obj_vol, h, one_pow]

end OAI.NumberTheory.BSD.C11.Word
