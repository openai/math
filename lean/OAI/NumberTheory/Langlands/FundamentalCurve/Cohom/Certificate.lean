module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.RR.RRTail
public import OAI.NumberTheory.Langlands.AF.SubquotDense
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Boundary
import OAI.CategoryTheory.Langlands.ProlongationEmbedding

/-!
# Pencil consequence of RR and density
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

section
variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {V : Ac.{0}} [Abel V] [Tensor V]
  {i : TFun H V} {t : CohomTape H} {c : Cohom i t}

theorem SheafExact.pinned (he : c.SheafExact)
    (hd : i.SubquotDense) {p q} (h : c.Koszul p q) :
    c.Pinned p q := by
  intro η hs hz w X
  obtain ⟨A,Y,m,f,hm,hf⟩ := hd X
  let d u := length H ((c.H0 u).map f).range.quot
  have ht : Tendsto d atTop (𝓝 0) := he.2 _ hf
  apply (faithful H).rk_eq_zero.mp
  have htt := ht.add ht
  rw [add_zero] at htt
  refine le_antisymm (ge_of_tendsto htt ?_) zero_le
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop w] with u hu hw
  have hY : (η u).app Y = 0 :=
    ((he.1 u).map_monic hm).cancel.mp (by
      rw [← (η u).natural, hz u hu, Mor.seq_zero, Mor.zero_seq])
  have hle : (length H).rk ((η u).app X) ≤ d u := by
    rw [Length.rk_eq_quot_ker]
    exact (length H).quot_anti (Mor.range_le_ker_iff.mpr (by
      rw [(η u).natural,hY,Mor.zero_seq]))
  let j := bip.lift ((c.rad0 p w u).app X) ((c.rad0 q w u).app X)
  have hj : j.Monic := (h.rad0 (z := u+u-w) hw hw (by ring) X).2
  have sq : (η w).app X ≫ₐ j =
      j ≫ₐ bip.map ((η u).app X) ((η u).app X) := by
    apply bip.ext_in <;> simp [j] <;> exact (hs _ _ hw _ (by simp) X).symm

  rw [← Length.rk_seq_monic _ _ hj, sq]
  apply ((length H).rk_seq_le_right _ _).trans
  rw [Length.rk_map]
  exact add_le_add hle hle

end

open ArithmeticIntersections Arith

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} {c : Cohom i t}

variable [Coherent R] (hr : c.RR)

include hr

theorem RR.computes (hc : c.Good Set.univ) {p q} (h : c.Koszul p q) :
    c.Computes h where
  natural := h.boundary_natural
  exact := h.boundary_exact
  trans := h.boundary_trans hc
  dense w X ε hε := by
    have ht := (hr.tail X).comp (tendsto_atTop_add_const_left atTop w tendsto_id)
    have htt := ht.add ht
    rw [add_zero] at htt
    exact (htt.eventually (gt_mem_nhds hε)).mono fun u hu h₀ =>
      (h.boundary_bound w X h₀).trans_lt hu

omit [Coherent R] in
private theorem unit_zero (hn : NeutralObj (tUnit R.C)) {w} (hw : w ≤ 0) :
    IsZeroA (c.H0 w (tUnit R.C)) := by
  apply (faithful H).eq_zero.mp
  rw [hr.length0, ENNReal.ofReal_eq_zero]
  exact R.capacity_le fun S => add_nonpos (hn.nonpos S)
    (mul_nonpos_of_nonpos_of_nonneg hw (R.rk_nonneg _))

private theorem unit_length (hn : NeutralObj (tUnit R.C)) {w} (hw : 0 < w) :
    length H (c.H0 w (tUnit R.C)) = ENNReal.ofReal w := by
  rw [hr.length0]
  suffices R.capacity w (tUnit R.C) = w by rw [this]
  let X := tUnit R.C
  have hrk : R.rk X = 1 := by simp [X]
  have hc : R.chi w X = w := by rw [Arith.chi,hrk,hn.deg,mul_one,zero_add]

  refine le_antisymm (R.capacity_le fun S => ?_)
    (hc.ge.trans (R.chi_le_capacity w X))
  have h : R.rk S.obj ≤ 1 := by
    rw [← hrk, R.rk_exact S.short]
    exact le_add_of_nonneg_right (R.rk_nonneg _)
  unfold Arith.chi
  exact (add_le_add (hn.nonpos S) (mul_le_mul_of_nonneg_left h hw.le)).trans (by simp)

omit hr [Serre.Available] in
private theorem desc_monic {C : Ac} [Abel C] {X Y Z : C} (f : Mor X Z) (g : Mor Y Z)
    (h : (bip.desc f (-g)).Monic) : (bip.desc f g).Monic := by
  let e : IsoA Y Y := ⟨-(aid Y),-(aid Y),by simp,by simp⟩
  let u := bip.iso (IsoA.refl X) e
  have : u.hom ≫ₐ bip.desc f (-g) = bip.desc f g := by
    change bip.map (aid X) (-(aid Y)) ≫ₐ _ = _
    apply bip.ext_out <;> simp
  exact this ▸ u.hom_monic.seq h

theorem RR.unitFree (hn : NeutralObj (tUnit R.C)) {p q} (h : c.Koszul p q) :
    c.UnitFree p q := by
  refine ⟨fun _ => unit_zero hr hn,fun u hu v hv =>
    iso_of_monic (desc_monic _ _ ?_) (hr.finite0 _ _) ?_⟩
  · have he := (h.rad0 (z := u+v) hu.le hv.le (zero_add _) (tUnit R.C)).1
    exact he.monic_iff.mpr ((unit_zero hr hn le_rfl).eq_from _)
  · rw [Length.bip, unit_length hr hn (add_pos hu hv),unit_length hr hn hu,
      unit_length hr hn hv,ENNReal.ofReal_add hu.le hv.le]

theorem RR.pencil (hc : c.Good Set.univ)
    (hk : ∀ {p q}, p ≠ q → c.Koszul p q)
    (hn : NeutralObj (tUnit R.C)) (hd : i.SubquotDense) :
    c.PencilCertificate where
  good := hc
  koszul := hk
  exact := hr.sheafExact hc
  faithful := hr.highFaithful hc
  pinned h := (hr.sheafExact hc).pinned hd (hk h)
  computes h := hr.computes hc (hk h)
  unit h := hr.unitFree hn (hk h)

end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
