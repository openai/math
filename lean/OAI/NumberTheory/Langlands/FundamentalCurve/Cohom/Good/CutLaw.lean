module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Projection
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Radix
import OAI.NumberTheory.Langlands.AFBasic

/-! # Laws for cut sections -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {V : Ac.{0}} [Tensor V]
  {i : TFun H V} {t : CohomTape H} (c : Cohom i t)

namespace Good

variable {c} [Abel V] {used : Set Nat.Primes} (hc : c.Good used) [LengthComplete H]
  {A B : H} {u v w : ℝ}

include hc

theorem cut_range (hw : 0 < w) (S : Sb (i A)) :
    ((inc H).map (c.cut hw S).incl ≫ₐ (hc.read hw A).hom).range = (c.H0 w).sub S := by
  rw [Mor.range_seq, ← AF.sub, hc.cut_read]
  exact (hc.read hw A).hom_epic.push_pull _

/-- The section of a cut as an object. -/
def readCut (hw : 0 < w) (S : Sb (i A)) :
    IsoA (inc H (c.cut hw S).obj) (c.H0 w S.obj) :=
  (((inc_exact H).map_monic (c.cut hw S).incl_monic).seq
    (hc.read hw A).hom_monic).iso ((hc.leftExact w).map_monic S.incl_monic) (hc.cut_range hw S)

theorem readCut_incl (hw : 0 < w) (S : Sb (i A)) :
    (hc.readCut hw S).hom ≫ₐ (c.H0 w).map S.incl =
      (inc H).map (c.cut hw S).incl ≫ₐ (hc.read hw A).hom := Mor.Monic.iso_hom ..

theorem cut_pull (hw : 0 < w) (f : Mor A B) (S : Sb (i B)) :
    c.cut hw ((i.map f).pull S) = (t.T hw ◁ₐ f).pull (c.cut hw S) := by
  apply (inc_faithful H).sub_injective
  rw [hc.cut_read, (hc.leftExact w).sub_pull, ← Mor.seq_pull,
    (inc_exact H).sub_pull, hc.cut_read, ← Mor.seq_pull, hc.read_natural]

theorem cut_inf (hw : 0 < w) (S T : Sb (i A)) :
    c.cut hw (S ⊓ T) = c.cut hw S ⊓ c.cut hw T := by
  apply (inc_faithful H).sub_injective
  rw [hc.cut_read, (hc.leftExact w).sub_inf, Mor.pull_inf,
    (inc_exact H).sub_inf, hc.cut_read, hc.cut_read]

theorem cut_mono (hw : 0 < w) : Monotone (c.cut hw (A := A)) := by
  intro S T h
  rw [← inf_eq_left, ← hc.cut_inf, inf_eq_left.mpr h]

theorem cut_top (hw : 0 < w) (A : H) : c.cut hw (A := A) ⊤ = ⊤ := by
  apply (inc_faithful H).sub_injective
  rw [hc.cut_read, AF.sub_top, Mor.pull_top, AF.sub_top]

theorem cut_bot (hw : 0 < w) (A : H) : c.cut hw (A := A) ⊥ = ⊥ := by
  apply (inc_faithful H).sub_injective
  rw [hc.cut_read, AF.sub_bot,AF.sub_bot]
  simpa using (hc.read hw A).hom_monic.pull_push ⊥

theorem cut_ker (hw : 0 < w) (S : Sb (i A)) :
    (inc H).sub (c.cut hw S) =
      ((hc.read hw A).hom ≫ₐ (c.H0 w).map S.proj).ker := by
  rw [hc.cut_read, Mor.ker_seq, (hc.leftExact w).sub_eq_ker_proj]

theorem cut_pull_rad (S : Sb (i A)) {p} (hp : p ∈ used) (hu : 0 < u) (hv : u ≤ v) :
    (inc H).sub (((t.rad p hu (hu.trans_le hv)) ▷ₐ A).pull (c.cut _ S)) =
      ((hc.read hu A).hom ≫ₐ (c.H0 u).map S.proj ≫ₐ (c.rad0 p u v).app S.quot).ker := by
  rw [(inc_exact H).sub_pull, hc.cut_ker, ← Mor.ker_seq, ← Mor.seq_assoc, hc.read_rad hp hu hv,
    Mor.seq_assoc, ← AT.natural]

theorem rad_cut (S : Sb (i A)) {p} (hp : p ∈ used) (hu : 0 < u) (hv : u ≤ v) :
    ((t.rad p hu (hu.trans_le hv)) ▷ₐ A).Sends (c.cut hu S) (c.cut _ S) := by
  rw [Mor.sends_iff_pull]
  apply (inc_faithful H).sub_le_sub.mp
  rw [hc.cut_ker, hc.cut_pull_rad S hp hu hv, ← Mor.seq_assoc]
  intro x hx
  rw [Mor.mem_ker,Mor.seq_apply]
  exact (congrArg ((c.rad0 _ _ _).app _).act hx).trans (Mor.map_zero _)

theorem cut_pull_rad_pair (S : Sb (i A)) {p q}
    (hp : p ∈ used) (hq : q ∈ used) (h : c.Koszul p q)
    (hu : 0 < u) (hv : u ≤ v) (hw : u ≤ w) :
    ((t.rad p hu (hu.trans_le hv)) ▷ₐ A).pull (c.cut _ S) ⊓
      ((t.rad q hu (hu.trans_le hw)) ▷ₐ A).pull (c.cut _ S) = c.cut hu S := by
  apply (inc_faithful H).sub_injective
  rw [(inc_exact H).sub_inf, hc.cut_pull_rad S hp hu hv, hc.cut_pull_rad S hq hu hw,
    hc.cut_ker, ← bip.ker_lift, ← bip.seq_lift, ← bip.seq_lift, ← Mor.seq_assoc]
  exact (h.rad0 hv hw (add_sub_cancel ..) S.quot).2.ker_seq _

/-- Projection formula in range form. The assumption says that tensoring
by the horizontal preserves the inclusion (no global tensor exactness in V). -/
theorem cut_tensor (hw : 0 < w) (S : Sb (i A)) (B : H) (h : (S.incl ▷ₐ i B).Monic) :
    c.cut hw ((S.incl ▷ₐ i B ≫ₐ (i.mul A B).hom).range) =
      ((c.cut hw S).incl ▷ₐ B ≫ₐ (tAssoc _ _ _).hom).range := by
  apply (inc_faithful H).sub_injective
  rw [hc.cut_read, AF.sub_range_of_monic _ (h.seq (IsoA.hom_monic _)), (inc_exact H).sub_range]
  rw [← (hc.read hw _).hom_monic.pull_push ((inc H).map _).range, ← Mor.range_seq]
  congr 1
  rw [← ((c.pf0 w).move S.obj B).hom_epic.range_seq,
    ← ((hc.readCut hw S).tensor (.refl ((incT H) B))).hom_epic.range_seq]
  symm
  erw [← ((incT H).mul (c.cut hw S).obj B).hom_epic.range_seq
    ((inc H).map _ ≫ₐ (hc.read hw _).hom)]
  congr 1
  rw [AF.map_seq, ← Mor.seq_assoc, ← Mor.seq_assoc]
  erw [← (incT H).mul_nat (c.cut hw S).incl (aid B)]
  have n := (c.pf0 w).natural S.incl (aid B)
  simp only [AF.map_aid] at n
  rw [Mor.seq_assoc, Mor.seq_assoc, hc.read_pf, AF.map_seq,
    ← Mor.seq_assoc _ ((c.H0 w).map (S.incl ▷ₐ i B)), ← n,
    IsoA.tensor_hom, IsoA.refl_hom]
  simp only [← Mor.seq_assoc,tMap_seq_tMap,readCut_incl,AF.map_aid]
  rfl

theorem cut_horizontal (hw : 0 < w) (f : Mor A B) (h : (i.map f).Monic) :
    c.cut hw (i.map f).range = (t.T hw ◁ₐ f).range := by
  apply (inc_faithful H).sub_injective
  rw [hc.cut_read, AF.sub_range_of_monic _ h, (inc_exact H).sub_range]
  rw [← (hc.read hw _).hom_monic.pull_push ((inc H).map _).range, ← Mor.range_seq,
    hc.read_natural, (hc.read hw _).hom_epic.range_seq]

end Good

end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
