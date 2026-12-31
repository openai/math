module

public import OAI.NumberTheory.Langlands.Param.IndDefs
public import OAI.NumberTheory.Langlands.Param.FiniteArtinDefs
public import OAI.NumberTheory.Langlands.RootsExpand
public import OAI.NumberTheory.Langlands.UpperRam.RamExtension
import OAI.NumberTheory.Langlands.Param.IndMore
import OAI.NumberTheory.Langlands.Param.EulerPart
import OAI.NumberTheory.Langlands.FRep.SwanOps
import OAI.NumberTheory.Langlands.InertiaInd
import OAI.NumberTheory.Langlands.FRep.SwanInd
import OAI.NumberTheory.Langlands.RootsBase
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Local parameters: induction at finite places
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

open Extensions

open WeilDegree UpperRam

section

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [SeparatelyContinuousMul G]
  (A : Param H) (P : Param (H × SU2))
  {f : H →ₜ* G} (hf : GoodInd f)

include hf

theorem ind_sp (h : ℕ) :
    (A.sp h).ind (f.prodMap (.id SU2)) = (A.ind f).sp h :=
  (A.ind_box hf (sym h)).symm

theorem multSp_ind (h : ℕ) :
    (P.ind (f.prodMap (.id SU2))).multSp h = (P.multSp h).ind f := by
  induction P using sp_induction with
  | zero => simp
  | sp A j _ =>
    rw [ind_sp _ hf, multSp_sp, multSp_sp]
    split <;> simp
  | add _ _ ih jh => simp [ih,jh]

theorem dim_ind_sp :
    (P.ind (f.prodMap (.id SU2))).dim = f.toMonoidHom.range.index * P.dim := by
  induction P using sp_induction with
  | zero => simp
  | sp A j _ => rw [ind_sp _ hf, dim_sp, dim_sp, dim_ind _ hf, mul_assoc]
  | add _ _ ih jh => simp [ih,jh,mul_add]

end

variable {W : Type*} [Group W] [TopologicalSpace W] [WeilDegree W]
  {W' : Type*} [Group W'] [TopologicalSpace W'] [WeilDegree W']
  (P : Param (W' × SU2)) (A : Param W')
  {f : W' →ₜ* W}

section

variable (hf : GoodInd f) (hc : Compatible f.toMonoidHom)

include hc in
private theorem ind_twist (s : ℂ) :
    (A.twist s).ind f = (A.ind f).twist s := by
  refine (twist_ind _ _ (fun x => ?_) _).symm
  have h : deg (f x) = hc.d * deg x := hc.deg_eq x
  rw [time_eq, time_eq, h, hc.q_eq]
  push_cast
  rw [Real.log_pow]
  ring

include hf hc

theorem kerPart_ind :
    (P.ind (f.prodMap (.id SU2))).kerPart = P.kerPart.ind f := by
  induction P using sp_induction with
  | zero => simp
  | sp A j _ => simp [ind_sp _ hf, kerPart_sp, ind_twist _ hc]
  | add _ _ ih jh => simp [ih,jh]

theorem weilPart_ind :
    (P.ind (f.prodMap (.id SU2))).weilPart = P.weilPart.ind f := by
  induction P using sp_induction with
  | zero => simp
  | sp A j _ => simp [ind_sp _ hf, weilPart_sp, ind_twist _ hc]
  | add _ _ ih jh => simp [ih,jh]

private theorem rep_eulerPart_ind [f.toMonoidHom.range.FiniteIndex] :
    (P.ind (f.prodMap (.id SU2))).eulerPart.rep.Iso
      ((P.kerPart.rep.ind f.toMonoidHom).fixed (inertia W)) := by
  rw [eulerPart, kerPart_ind _ hf hc]
  exact (rep_fixed ..).trans ((rep_ind _ hf).fixed _)

theorem dim_eulerPart_ind :
    (P.ind (f.prodMap (.id SU2))).eulerPart.dim = hc.d * P.eulerPart.dim := by
  have := hf.finiteIndex
  rw [← dim_rep, (rep_eulerPart_ind _ hf hc).dim,
    FRep.dim_fixed, FRep.fixedDim_ind_inertia _ hc,
    eulerPart, ← dim_rep, (rep_fixed ..).dim, FRep.dim_fixed]

theorem char_eulerPart_ind (n : ℕ) :
    (P.ind (f.prodMap (.id SU2))).eulerPart.char ((frob W)⁻¹ ^ n) =
      if hc.d ∣ n then hc.d * P.eulerPart.char ((frob W')⁻¹ ^ (n / hc.d)) else 0 := by
  have := hf.finiteIndex
  rw [← char_rep, (rep_eulerPart_ind _ hf hc).char, FRep.char_fixed_ind_inertia _ hc,
    eulerPart, ← char_rep, (rep_fixed ..).char]

theorem euler_ind :
    (P.ind (f.prodMap (.id SU2))).euler = Polynomial.expand ℂ hc.d P.euler := by
  have := hf.finiteIndex
  rw [euler, (rep_eulerPart_ind _ hf hc).euler, FRep.euler_fixed_ind_inertia _ hc,
    euler, eulerPart, (rep_fixed ..).euler]

theorem eulerRoots_ind :
    (P.ind (f.prodMap (.id SU2))).eulerRoots = P.eulerRoots.expandRoots hc.d := by
  have := hf.finiteIndex
  rw [eulerRoots, roots, (rep_eulerPart_ind _ hf hc).roots,
    FRep.roots_fixed_ind_inertia P.kerPart.rep hc,
    eulerRoots, roots, eulerPart, (rep_fixed ..).roots]

theorem unramified_ind (hp : P ≠ 0) :
    (P.ind (f.prodMap (.id SU2))).Unramified ↔
      P.Unramified ∧ inertia W ≤ f.toMonoidHom.range := by
  have := hf.finiteIndex
  have hr : 1 ≤ f.toMonoidHom.range.relIndex (inertia W) :=
    Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  rw [← dim_eulerPart_eq, dim_eulerPart_ind _ hf hc, dim_ind_sp _ hf,
    hc.index_range, mul_comm _ hc.d, mul_assoc, mul_right_inj' hc.d_pos.ne',
    ← dim_eulerPart_eq, ← Subgroup.relIndex_eq_one]
  constructor
  · intro h
    have hd : P.eulerPart.dim = P.dim :=
      P.dim_eulerPart_le.antisymm (by rw [h]; simpa using Nat.mul_le_mul_right P.dim hr)
    refine ⟨hd, mul_right_cancel₀ (show P.dim ≠ 0 from mt P.dim_eq_zero_iff.mp hp) ?_⟩
    rw [← h, one_mul, hd]
  · rintro ⟨h,h'⟩
    rw [h,h',one_mul]

end

variable [UpperRam W] [UpperRam W']
  {g : ℝ ≃o ℝ} {e δ : ℕ} (h : Extension f g e δ)

include h

theorem _root_.OAI.NumberTheory.Langlands.UpperRam.Extension.goodInd : GoodInd f :=
  ⟨h.isOpenEmbedding, h.finiteIndex⟩

theorem swan_ind :
    (A.ind f).swan = h.compatible.d * (A.swan + A.dim * ((δ : ℝ) + 1 - e)) := by
  have := h.finiteIndex
  rw [swan, (rep_ind _ h.goodInd).swan,
    FRep.swan_ind h A.isContinuous_rep.ramFinite, swan, dim_rep]

theorem artin_ind :
    (P.ind (f.prodMap (.id SU2))).artin =
      h.compatible.d * (P.artin + P.dim * δ) := by
  rw [artin, artin, dim_ind_sp _ h.goodInd, h.index,
    dim_eulerPart_ind _ h.goodInd h.compatible, weilPart_ind _ h.goodInd h.compatible,
    swan_ind _ h, dim_weilPart]
  push_cast
  ring

end OAI.NumberTheory.Langlands.Param
