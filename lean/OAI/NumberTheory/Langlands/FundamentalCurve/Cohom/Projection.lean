module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Cut
import OAI.CategoryTheory.Langlands.Projection.QuiverProjection
import OAI.CategoryTheory.Langlands.Arrow.Snake

/-! # Projection formula on H⁰ -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open CategoryTheory.Langlands

open scoped Ac
open Arrow Prolongation

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {V : Ac.{0}} [Tensor V]
  {i : TFun H V} {t : CohomTape H} (c : Cohom i t)

def pf0 (w : ℝ) : Projection i (incT H) (c.H0 w) :=
  (c.pf w).kernels

theorem pf0_move_inc (w X A) :
    ((c.pf0 w).move X A).hom ≫ₐ Arrow.inc _ =
      Arrow.inc (c.Γ w X) ▷ₐ Prolongation.inc H A ≫ₐ src.map ((c.pf w).move X A).hom :=
  (c.pf w).kernels_move_inc ..

namespace Good

variable {c} [Abel V] {used : Set Nat.Primes} (hc : c.Good used)

include hc

theorem leftExact (w) : (c.H0 w).LeftExact :=
  fun _ _ _ _ _ hf hm =>
    ker_leftExact ((hc.exact w).map_exact hf) ((hc.exact w).map_monic hm)

theorem rad0_pf {p u v} (hp : p ∈ used) (h : u ≤ v) :
    (c.pf0 u).Compatible (c.pf0 v) (c.rad0 p u v) :=
  (hc.rad_pf hp h).kernels

theorem read_pf {w : ℝ} (hw : 0 < w) (A B : H) :
    ((incT H).mul (t.T hw ⊗ₒ A) B).hom ≫ₐ (inc H).map (tAssoc _ _ _).hom ≫ₐ
      (hc.read hw (A ⊗ₒ B)).hom =
    (hc.read hw A).hom ▷ₐ inc H B ≫ₐ ((c.pf0 w).move (i A) B).hom ≫ₐ
      (c.H0 w).map (i.mul A B).hom := by
  apply (inc_monic _).cancel.mp
  simp only [Mor.seq_assoc, read_inc, H0, AF.seq_map, ker_map_inc, hc.lift_pf]
  symm
  rw [← Mor.seq_assoc _ (Arrow.inc _), pf0_move_inc, Mor.seq_assoc, ← Mor.seq_assoc,
    tMap_seq_tMap, read_inc, Mor.aid_seq]

end Good

end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
