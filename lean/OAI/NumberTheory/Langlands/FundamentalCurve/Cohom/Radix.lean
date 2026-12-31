module

public import OAI.NumberTheory.Langlands.FundamentalCurve.CohomBasic
import OAI.CategoryTheory.Langlands.Arrow.Snake
import OAI.NumberTheory.Langlands.AFExact

/-! H⁰ radix Koszul pullback lemma. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {V : Ac.{0}} [Tensor V]
  {i : TFun H V} {t : CohomTape H} (c : Cohom i t)

variable {c} {p q : Nat.Primes} {u v w z : ℝ} {X Y : V}

theorem Koszul.rad0 (h : c.Koszul p q) (hv : u ≤ v) (hw : u ≤ w)
    (hz : u + z = v + w) (X) :
    ExactA (bip.lift ((c.rad0 p u v).app X) ((c.rad0 q u w).app X))
      (bip.desc ((c.rad0 q v z).app X) (-((c.rad0 p w z).app X))) ∧
      (bip.lift ((c.rad0 p u v).app X) ((c.rad0 q u w).app X)).Monic := by
  have hh := h hv hw hz X
  obtain ⟨he,hm⟩ := ker_leftExact hh.exact hh.monic
  simp only [Cohom.rad0, AT.post_app]
  constructor
  · apply he.of_iso (.refl _) (ker.bipIso _ _) (.refl _)
    · rw [ker.bipIso_lift,IsoA.refl_hom,Mor.aid_seq]
    · rw [IsoA.refl_hom,Mor.seq_aid, ← ker.map_neg, ← ker.bipIso_desc]
      simp
  · rw [← ker.bipIso_lift]
    exact hm.seq (IsoA.hom_monic _)

namespace Good

variable [Abel V] {used : Set Nat.Primes} (hc : c.Good used)
include hc

theorem rad0_refl (hp : p ∈ used) (u X) : (c.rad0 p u u).app X = aid _ := by
  simp [rad0,H0,hc.rad_refl hp]

theorem rad0_trans (hp : p ∈ used) (hu : u ≤ v) (hv : v ≤ w) (X) :
    (c.rad0 p u v).app X ≫ₐ (c.rad0 p v w).app X = (c.rad0 p u w).app X := by
  simp only [rad0,AT.post_app,← ker.map_seq,hc.rad_trans hp hu hv]

theorem rad0_comm (hp : p ∈ used) (hq : q ∈ used) (hv : u ≤ v) (hw : u ≤ w)
    (hz : u + z = v + w) (X) :
    (c.rad0 p u v).app X ≫ₐ (c.rad0 q v z).app X =
      (c.rad0 q u w).app X ≫ₐ (c.rad0 p w z).app X := by
  simp only [rad0,AT.post_app,← ker.map_seq,hc.rad_comm hp hq hv hw hz]

end Good
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
