module
import Mathlib.LinearAlgebra.Matrix.Block
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FiberJets.FiberJets
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Interpolation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Adapt.Base

/-!
# The order filtration
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Adapt

open Filter Matrix Real
open scoped Classical

variable {P : Pencil} {x : P.Point} {d : ℕ}

open Pencil Grid

abbrev Square (P : Pencil) (d : ℕ) := Matrix (P.HMon d) (P.HMon d) Qbar

abbrev Row (P : Pencil) (d : ℕ) := P.HMon d → Qbar

def index (i : P.HMon d) : ℕ := Fintype.equivFin _ i

lemma index_lt (i : P.HMon d) : index i < Fintype.card (P.HMon d) :=
  (Fintype.equivFin _ i).isLt

def van (x : P.Point) (r : ℕ) (c : Row P d) : Prop :=
  ↑r ≤ (assemble P d c).order () x

lemma van_iff {r} {c : Row P d} :
    van x r c ↔ ∀ i < r, P.uJet x i (assemble P d c) = 0 := P.le_order_iff ..

def throughRows (P : Pencil) (d : ℕ) := d * P.deg - P.jetCost

def Hit (x : P.Point) (d : ℕ) (r : ℕ) : Prop :=
  ∃ c : Row P d, (assemble P d c).order () x = ↑r

def hits (x : P.Point) (d : ℕ) : Finset ℕ :=
  (Finset.range (d * P.deg + 1)).filter (Hit x d)

lemma Hit.le {r} (h : Hit x d r) : r ≤ d * P.deg := by
  obtain ⟨c,hc⟩ := h
  have ne : assemble P d c ≠ 0 := by
    intro hh; rw [P.order_unit,hh,map_zero,PowerSeries.order_zero] at hc
    exact (_root_.ENat.natCast_lt_top _).ne hc.symm
  exact Nat.cast_le.mp (hc ▸ (pure_assemble c).order_le ne () x)

lemma mem_hits {r} : r ∈ hits x d ↔ Hit x d r := by
  rw [hits,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
  exact and_iff_right_iff_imp.mpr fun h ↦ h.le

lemma hit_early (h : P.IsFull) (x : P.Point) {r : ℕ} (hr : r < throughRows P d) :
    Hit x d r := by
  obtain ⟨s,hs,hj⟩ := h.interpolate d (Finsupp.single x (r+1))
    (by rw [Finsupp.sum_single_index rfl]; unfold throughRows at hr; omega)
    (fun _ i ↦ if i = r then 1 else 0)
  specialize hj x
  rw [Finsupp.single_eq_same] at hj
  refine ⟨row P d s, ?_⟩
  rw [assemble_row hs,P.order_unit,PowerSeries.order_eq_nat]
  constructor
  · change P.uJet x r s ≠ 0; rw [hj r (by omega),_root_.ite_eq_left rfl]; exact one_ne_zero
  · intro i hi
    change P.uJet x i s = 0
    simpa [hi.ne] using hj i (by omega)


lemma has_hit {c : Row P d} (hc : c ≠ 0) :
    ∃ r ∈ hits x d, (assemble P d c).order () x = ↑r := by
  have ne : assemble P d c ≠ 0 := fun h ↦ hc (by rw [← row_assemble c,h,map_zero])
  have q := ((pure_assemble c).order_le ne () x).trans_lt (_root_.ENat.natCast_lt_top _)
  have e := (_root_.ENat.natCast_toNat q.ne).symm
  exact ⟨_,mem_hits.mpr ⟨c,e⟩,e⟩

lemma card_hits : (hits x d).card = Fintype.card (P.HMon d) := by
  rw [← Module.finrank_pi (R := Qbar)]
  let p := (P.uExpansion x).toLinearMap ∘ₗ assemble P d
  refine Nat.le_antisymm (FiberJets.many_orders p _ (fun i hi ↦ ?_))
    (FiberJets.bounded_orders p _ (fun c hc ↦ ?_))
  · obtain ⟨c,e⟩ := mem_hits.mp hi
    exact ⟨c,(P.order_unit ..).symm.trans e⟩
  · obtain ⟨i,hi,e⟩ := has_hit (x := x) hc
    exact ⟨i,hi,(P.order_unit ..).symm.trans e⟩

def rung (x : P.Point) (i : P.HMon d) : ℕ :=
  (hits x d).orderEmbOfFin card_hits (Fintype.equivFin _ i)

lemma rung_lt {i j : P.HMon d} : rung x i < rung x j ↔ index i < index j :=
  OrderEmbedding.lt_iff_lt _


lemma hit_rung (x : P.Point) (i : P.HMon d) : Hit x d (rung x i) :=
  mem_hits.mp (Finset.orderEmbOfFin_mem ..)

lemma Hit.exists_rung {r} (h : Hit x d r) : ∃ i : P.HMon d, rung x i = r := by
  have : r ∈ ((hits x d : Finset ℕ) : Set ℕ) := mem_hits.mpr h
  rw [← Finset.range_orderEmbOfFin _ card_hits] at this
  obtain ⟨i, hi⟩ := this
  exact ⟨(Fintype.equivFin _).symm i, by rw [rung, Equiv.apply_symm_apply, hi]⟩

lemma index_le_rung (x : P.Point) (i : P.HMon d) : index i ≤ rung x i := by
  by_contra! lt
  let j := (Fintype.equivFin _).symm ⟨rung x i, lt.trans (index_lt i)⟩
  have e : index j = rung x i := by simp [j,index]
  have g : index j < index i := e.trans_lt lt
  exact (rung_lt.mpr g).not_ge (e.symm.trans_le (index_le_rung x j))
termination_by index i

lemma rung_eq (h : P.IsFull) (x : P.Point) (i : P.HMon d) (hi : index i < throughRows P d) :
    rung x i = index i := by
  refine le_antisymm ?_ (index_le_rung ..)
  by_contra! gt
  obtain ⟨j,e⟩ := (hit_early h x hi).exists_rung
  have g : index j < index i := rung_lt.mp (e.trans_lt gt)
  exact g.ne ((rung_eq h x j (g.trans hi)).symm.trans e)
termination_by index i


/-- Square row basis respecting every jet prefix (equivalently: same
kernel as that prefix, on columns). -/
structure Flag (x : P.Point) (J : Square P d) : Prop where
  ker (r c) : van x r c ↔ ∀ i, rung x i < r → (J *ᵥ c) i = 0

variable {J : Square P d}

lemma Flag.ne (hf : Flag x J) : J.det ≠ 0 := by
  intro e
  obtain ⟨c,hc,eq⟩ := exists_mulVec_eq_zero_iff.mpr e
  obtain ⟨r,_,he⟩ := has_hit (x := x) hc
  have := (hf.ker (r+1) c).mpr (fun i _ ↦ congrFun eq i)
  rw [van,he,Nat.cast_le] at this
  omega

lemma Flag.van_iff_rows (hf : Flag x J) (h : P.IsFull)
    {r} (hr : r ≤ throughRows P d) (c) :
    van x r c ↔ ∀ i, index i < r → (J *ᵥ c) i = 0 := by
  rw [hf.ker]
  refine forall_congr' fun i ↦ imp_congr ?_ Iff.rfl
  exact ⟨lt_of_le_of_lt (index_le_rung ..), fun hi ↦
    (rung_eq h x i (hi.trans_le hr)).trans_lt hi⟩


lemma rung_injective (x : P.Point) : Function.Injective (rung x (d := d)) :=
  ((hits x d).orderEmbOfFin card_hits).injective.comp (Fintype.equivFin _).injective

lemma Flag.change (hf : Flag x J) {T} (hl : Lower (rung x) T) (hn : (T*J).det ≠ 0) :
    Flag x (T*J) := by
  rw [det_mul] at hn
  have dT := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hn)
  let := ((isUnit_iff_isUnit_det T).mpr dT).invertible
  have bl : T.BlockTriangular (OrderDual.toDual ∘ rung x) := fun i j ↦ hl i j
  have li : Lower (rung x) T⁻¹ := fun _ _ g ↦ blockTriangular_inv_of_blockTriangular bl g
  refine ⟨fun r c ↦ ?_⟩
  have aux {M : Square P d} (lm : Lower (rung x) M) (z)
      (h : ∀ i, rung x i < r → z i = 0) (i) (hi : rung x i < r) :
      (M *ᵥ z) i = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    change M i j * z j = 0
    rcases le_or_gt (rung x j) (rung x i) with le | gt
    · rw [h j (le.trans_lt hi),mul_zero]
    · rw [lm i j gt,zero_mul]
  rw [hf.ker, ← mulVec_mulVec]
  refine ⟨aux hl _, fun h i hi ↦ ?_⟩
  have e := aux li _ h i hi
  rwa [mulVec_mulVec,nonsing_inv_mul _ dT,one_mulVec] at e


lemma interpolate (h : P.IsFull) {T : Type} [Fintype T]
    {x : T → P.Point} (hx : Function.Injective x)
    {J : T → Square P d} (hf : ∀ i, Flag (x i) (J i)) (r : T → ℕ)
    (hc : ∑ i, r i + P.jetCost ≤ d * P.deg)
    (z : T → Row P d) :
    ∃ b, ∀ i j, index j < r i → (J i *ᵥ b) j = z i j := by
  let w (i) := (J i)⁻¹ *ᵥ z i
  have hw (i) : J i *ᵥ w i = z i := by
    rw [show w i = _ from rfl,mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hf i).ne),one_mulVec]
  let D := (Finsupp.equivFunOnFinite.symm r).embDomain ⟨x,hx⟩
  obtain ⟨s,hs,hj⟩ := h.interpolate d D (by
    unfold D
    rw [Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simpa) (Function.extend x (fun i k ↦ P.uJet (x i) k (assemble P d (w i))) 0)
  let b := row P d s
  refine ⟨b,fun i j hij ↦ ?_⟩
  have v : van (x i) (r i) (b - w i) := by
    rw [van_iff]
    intro k hk
    rw [map_sub,map_sub,assemble_row hs,hj,hx.extend_apply, sub_self]
    change k < D ((⟨x,hx⟩ : T ↪ P.Point) i)
    rw [show D = _ from rfl,Finsupp.embDomain_apply_self]
    simpa
  have hr : r i ≤ throughRows P d :=
    (Finset.single_le_sum (f := r) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
      (Nat.le_sub_of_add_le hc)
  have eq := ((hf i).van_iff_rows h hr _).mp v j hij
  simpa [mulVec_sub,hw,sub_eq_zero] using eq


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Adapt
