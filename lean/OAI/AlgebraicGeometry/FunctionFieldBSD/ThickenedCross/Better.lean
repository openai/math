module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.Ready
import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.MarginDimension
import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Band

/-!
# Numerical comparison on corners

For matched margins, normalized vertical dimensions agree.
Horizontal dimension is Euler characteristic plus a term determined
by those vertical dimensions and ambient band. For graphs, use defect
computation.
-/

public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Board

open _root_.AlgebraicGeometry BFlag Surf Panel Detection Module

variable {k : Type} [Field k]

private lemma finrank_pair {W ι : Type} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    [Fintype ι] (U V : Submodule k (ι → W)) :
    finrank k U + finrank k V + finrank k ((ι → W) ⧸ (U ⊔ V)) =
      finrank k ↥(U ⊓ V) + Fintype.card ι * finrank k W := by
  rw [← U.finrank_sup_add_finrank_inf_eq, add_comm (finrank k ↥(U ⊔ V)), add_assoc,
    add_comm (finrank k ↥(U ⊔ V)), Submodule.finrank_quotient_add_finrank]
  simp [Module.finrank_pi_fintype]

variable [IsAlgClosed k] {d q A : ℕ} {B : Board k d q}
  (s : B.Symbols A)
  {ι₀ ι : Type} [Fintype ι₀] [Fintype ι]
  {r : ℕ}

lemma Symbols.branchDim (T w : ℕ) (U : Submodule k (ι → Band k (Mark d) (q*A) w))
    (hr : r ≤ q) :
    (s.stage T w).branchDim U r =
      (finrank k (U.map (cutVec (Nat.mul_le_mul_right A hr))) : ℝ) / Fintype.card ι := by
  rw [Stage.branchDim, s.fil_eq T w hr]
  rw [← ((cutVec (Nat.mul_le_mul_right A hr)).quotKerEquivOfSurjective
      (cutVec_surjective _)).finrank_map_eq (U.map _), ← Submodule.map_comp]
  rfl

variable [Nonempty ι₀] [Nonempty ι] {m₀ : ι₀ → ℤ} {m : ι → ℤ}

lemma Symbols.branchDim_vert (T w : ℕ) (mm : Matching m₀ m) (hr : r ≤ q) :
    (s.stage T w).branchDim (vertSide m w) r =
    (s.stage T w).branchDim (vertSide m₀ w) r := by
  rw [s.branchDim T w _ hr, s.branchDim T w _ hr, map_vertSide_cutVec, map_vertSide_cutVec]
  exact mm.ver ..

namespace Ready

variable [DecidableEq ι] [DecidableEq ι₀] [ExpansionLaw] [PrincipalLaw]
  {T b w : ℕ} {c : ℤ} (R : B.Ready (q*A) T c b w)

include R

lemma branch_hor (hm : Margins b m) {E : (B.D (q*A)).TB ι} (e : B.Bounded c E) (hr : r ≤ q) :
    (s.stage T w).branchDim (B.horSide m w E) r =
      B.neuler (B.thin (Nat.mul_le_mul_right A hr) E) +
      (finrank k (Band k (Mark d) (r*A) w) : ℝ) -
      (s.stage T w).branchDim (vertSide m w) r := by
  have hn := Nat.mul_le_mul_right A hr
  have en := B.neutral_thin hn e.neutral
  rw [s.branchDim T w _ hr, s.branchDim T w _ hr, R.map_hor hm e, map_vertSide_cutVec,
    neuler, R.adequate.euler en]
  have h := finrank_pair (B.horSide m w (B.thin hn E)) (vertSide m w)
  rw [R.thin_defect hm e, ← B.range_secTip en ((R.enough.fits hm).thin hn),
    LinearMap.finrank_range_of_inj (R.thin_injective hm e hn), R.adequate.dim_sec en] at h
  have x : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  have h' := congrArg (Nat.cast (R := ℝ)) h
  push_cast at h' ⊢
  field_simp
  linear_combination h'

theorem better
    {E₀ : (B.D (q*A)).TB ι₀} {E : Pos q → (B.D (q*A)).TB ι}
    (hm₀ : Margins b m₀) (mm : Matching m₀ m)
    (e₀ : B.Bounded c E₀) (e : ∀ i, B.Bounded c (E i)) (h : B.Ahead A T E₀ E) :
    Better (s.stage T w) (B.slot T m₀ w E₀) (fun i => B.slot T m w (E i)) := by
  have hm := mm.margins hm₀
  constructor
  · intro i r hr1 hr
    change (s.stage T w).branchDim (B.horSide m w (E i)) r ≤
      (s.stage T w).branchDim (B.horSide m₀ w E₀) r
    rw [R.branch_hor s hm (e i) hr, R.branch_hor s hm₀ e₀ hr, s.branchDim_vert T w mm hr]
    gcongr
    exact h.slot i r hr1 hr
  · exact fun _ _ _ hr => (s.branchDim_vert T w mm hr).le
  · intro i hi
    have hq := B.Q.pos
    have small : (Warp.pair hq).weight ≤ 2*q := by rw [Warp.pair_weight]; omega
    rw [Warp.pair_defect hq (fun _ => B.slot T m₀ w E₀) i,
      Warp.pair_defect hq (fun i => B.slot T m w (E i)) i,
      R.defect _ hm₀ (fun _ => e₀) R.enough.pair small,
      R.defect _ hm (fun _ => e _) R.enough.pair small]
    apply h.graph _ _ small
    simp [Warp.scale, Warp.pairSel, hi]
  · have hq := B.Q.pos
    have small := (Warp.full_weight hq).le
    rw [Warp.full_defect hq _ rfl, Warp.full_defect hq _ rfl,
      R.defect _ hm₀ (fun _ => e₀) R.enough.full small,
      R.defect _ hm e R.enough.full small]
    apply h.graph _ (fun i => i) small
    rw [Fin.sum_univ_succ]
    simp [Warp.scale]

end Ready
end OAI.AlgebraicGeometry.FunctionFieldBSD.Board
