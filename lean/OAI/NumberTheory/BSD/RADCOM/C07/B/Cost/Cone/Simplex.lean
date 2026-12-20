module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.Theory
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.Mean
import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.Cone.Horizontal
import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Cost
import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Basic

/-!
# Cost of a horizontal simplex

All packets on a given axis pay (per rank) at most width times the
jet-rate of that axis label. The horizontal simplex through these
fixed labels then pays at most the sum, by staircase.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.CostProof

open Sheet

section
variable {W : Coh}

theorem fee_full {A : W.C.Ob} (ha : W.Bundle A) {F : ℝ} (hf : 0 ≤ F) :
    W.Fee A (W.η.ob A).full F :=
  ⟨ha.reg_full, W.qdeg_full A ▸ hf⟩

theorem fee_bot {A : W.C.Ob} (ha : W.Neutral A) {F : ℝ} (hf : 0 ≤ F) :
    W.Fee A ⊥ F :=
  ⟨ha.bundle.reg_bot, by rw [ha.bundle.qdeg_bot, ha.eq]; exact hf⟩

theorem stair [W.Core] [Coh.FeeTheory]
    {A B : W.C.Ob} (ha : W.Bundle A) (hb : W.Bundle B)
    {ι : Type} [LinearOrder ι] {x y : ι → W.G.Cut} {a b : ℝ}
    (hx : Antitone x) (hy : Monotone y)
    (hxa : 0 ≤ a) (hyb : 0 ≤ b)
    (xfee : ∀ i, W.Fee A (x i) (a * W.r A))
    (yfee : ∀ i, W.Fee B (y i) (b * W.r B)) :
    W.Fee (A * B)
      (meets (W.η.ob A * W.η.ob B).full fun i =>
        (W.η.ob A).cross (W.η.ob B) (x i) (y i))
      ((a + b) * W.r (A * B)) := by
  refine (Coh.FeeTheory.stair ha hb hx hy
    (mul_nonneg hxa (W.r_nonneg A)) (mul_nonneg hyb (W.r_nonneg B)) xfee yfee).mono ?_
  rw [W.r_mul]
  exact le_of_eq (by ring)

end

variable {E : Curve} {C : HMat ℕ} {z : Finset ℕ}

theorem horizontalFee_nn (hc : C.DP z) (τ : ℕ → E.dyadic) : 0 ≤ horizontalFee E C z τ :=
  Finset.sum_nonneg fun _ hi => mul_nonneg (hc.pos hi).le (E.jetRate_nonneg _)

variable (W : Coh) [W.Coords] [Coh.HorizontalAPI] [Coh.HJetAPI] [JetLaw]

theorem unaryFee (hc : C.DP z) (hz : ∀ i ∈ z, color i = .E) {i : ℕ} (hi : i ∈ z)
    (g : E.dyadic) {b : ℝ} (hb : 0 ≤ b) :
    W.Fee (W.horiz E C) (W.hdy E .E C i g b)
      ((C.diagonal i * E.jetRate g) * W.r (W.horiz E C)) := by
  have n := W.neutral_horiz E hc.toPD
  have f := (W.fam_hdy E hc (by exact Finset.Subset.refl _) hz).fan hi
  have nn := mul_nonneg
    (mul_nonneg (hc.pos hi).le (E.jetRate_nonneg g)) (W.r_nonneg (W.horiz E C))
  rcases hb.eq_or_lt with rfl | hb
  · rw [f.zero]
    exact fee_full n.bundle nn
  rcases le_total b (C.diagonal i) with hw | hw
  · rw [mul_comm]
    exact ⟨W.reg_hjet E hc hi (hz _ hi) _ _, W.qdeg_hjet_le E hc hi .E _ hb hw⟩
  rw [eq_bot_iff.mpr ((f.anti g hw).trans_eq (f.full g))]
  exact fee_bot n nn

omit [Coh.HorizontalAPI] [Coh.HJetAPI] [JetLaw] in
private theorem fee_add {A D : HMat ℕ} {i : ℕ}
    (ha : A.DP {i}) (hd : D.DP z) (hi : i ∉ z) (τ : ℕ → E.dyadic) :
    horizontalFee E (A + D) (insert i z) τ =
      A.diagonal i * E.jetRate (τ i) + horizontalFee E D z τ := by
  rw [horizontalFee, horizontalFee, Finset.sum_insert hi,
    HMat.diagonal_add, hd.on.diagonal_eq_zero hi, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have : j ∉ ({i} : Finset ℕ) := by simpa using ne_of_mem_of_not_mem hj hi
  rw [HMat.diagonal_add, ha.on.diagonal_eq_zero this, zero_add]

theorem simplexFee [Coh.FeeTheory] (hc : C.DP z) (hz : ∀ i ∈ z, color i = .E)
    (τ : ℕ → E.dyadic) (e : ℝ) :
    W.Fee (W.horiz E C)
      ((W.η.ob (W.horiz E C)).horizontal (W.hdy E .E C) z τ e)
      (horizontalFee E C z τ * W.r (W.horiz E C)) := by
  induction z using Finset.induction_on generalizing C e with
  | empty =>
    have n := W.neutral_horiz E hc.toPD
    have nn := mul_nonneg (horizontalFee_nn hc τ) (W.r_nonneg (W.horiz E C))
    rw [Ob.horizontal_empty]
    split
    · exact fee_bot n nn
    · exact fee_full n.bundle nn
  | @insert i z hi ih =>
    have dis : Disjoint ({i} : Finset ℕ) z := Finset.disjoint_singleton_left.mpr hi
    rw [← Finset.singleton_union] at hc
    obtain ⟨A,D,ha,hd,rfl⟩ := hc.split dis
    have hs : i ∈ ({i} : Finset ℕ) := Finset.mem_singleton_self _
    have ci := hz i (Finset.mem_insert_self _ _)
    have ca : ∀ j ∈ ({i} : Finset ℕ), color j = .E := by simpa using ci
    have cd : ∀ j ∈ z, color j = .E := fun _ hj => hz _ (Finset.mem_insert_of_mem hj)
    have f := (W.fam_hdy E ha (Finset.Subset.refl _) ca).fan hs
    rw [W.horiz_add E ha.toPD hd.toPD dis, W.η.ob_mulT, fee_add ha hd hi,
      Ob.horizontal_insert (l := W.hdy E .E A i (τ i)) (q := W.hdy E .E D) hi]
    · refine stair (W.neutral_horiz E ha.toPD).bundle
        (W.neutral_horiz E hd.toPD).bundle
        (fun _ _ h => f.anti _ h)
        (fun _ _ h => Ob.horizontal_antitone _ _ _ _ (sub_le_sub_left (Subtype.coe_le_coe.mpr h) _))
        (mul_nonneg (ha.pos hs).le (E.jetRate_nonneg _))
        (horizontalFee_nn hd τ)
        (fun b => unaryFee W ha ca hs _ b.property)
        (fun b => ih hd cd _)
    · exact fun _ => (f.mem ..).2
    · exact fun _ hj _ => W.hjet_le E hd hj (cd _ hj) _ _
    · exact W.hjet_add_left E ha hd dis hs ci _
    · exact fun _ hj => W.hjet_add_right E ha hd dis hj (cd _ hj) _

end OAI.NumberTheory.BSD.RADCOM.Cones.CostProof
