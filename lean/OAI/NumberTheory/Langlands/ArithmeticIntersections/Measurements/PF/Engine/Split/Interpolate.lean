module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Placement

/-!
# Literal interpolation with the product formula

From measured and left placements, how to fund a mid placement as a
blend between a draw and the left placement. Scalar cost offsets are
not part of this lemma; easier to adjust afterwards.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine

open Literal OC Filter
open Tensor (Format)

variable {N I L S : Type} {s : Scale}
variable {A B : Bundle s} {F : Format S I}
variable {f : Oscillator.Frame s}
variable {K : GField}

/-- Raw conditions for interpolation at a mid placement, between a
left placement and a draw against measurements. -/
structure Split (r : Account) (K : GField)
    (δ : ℝ) (x : L → I → Block K A B) (c : (K →+* ℂ) → Bill A B F)
    (M Lft : Placement A B F) (Q : Nat.Primes → Placement A B F) : Prop where
  forward : M.forward
  tin_eq : Lft.tin = M.tin
  tout_eq : Lft.tout = M.tout
  coord_eq : Lft.coord = M.coord
  measured : ∀ p ∈ r.E, (Q p).forward
  tin : r.rate * M.tin = ∑ p ∈ r.E, (Q p).tin
  tout : r.rate * M.tout = ∑ p ∈ r.E, (Q p).tout
  coord (j) : r.rate • M.coord j = ∑ p ∈ r.E, (Q p).coord j
  total : ∀ᶠ k in s.U, ∀ l i b a, x l i k b a ≠ 0 →
    M.total i k b a + δ * Meters.favg (fun σ => (c σ).total i k b a) ≤
      (1 - δ * r.rate) * Lft.total i k b a + δ * ∑ p ∈ r.E, (Q p).total i k b a

namespace Split

private def extend (w a b : ℝ) := w⁻¹ * a + (1 - w⁻¹) * b

private def scores {V : Space s} (w : ℝ) (x y : Scores V) : Scores V where
  val k i := extend w (x.val k i) (y.val k i)
  bound := by
    obtain ⟨a,ha⟩ := x.bound
    obtain ⟨b,hb⟩ := y.bound
    refine ⟨|w⁻¹| * a + |1 - w⁻¹| * b, ?_⟩
    filter_upwards [ha,hb] with k hk hk'
    intro i
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hk i) (abs_nonneg _)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hk' i) (abs_nonneg _)

private lemma extend_score (w) (x y : ∀ i, Scores (A.wire i)) (k a) :
    (A.rescore (fun i => scores w (x i) (y i))).score k a =
      extend w ((A.rescore x).score k a) ((A.rescore y).score k a) := by
  let t i := A.tuple k a i
  change (∑ᶠ i, extend w ((x i).val k (t i)) ((y i).val k (t i))) =
    extend w (∑ᶠ i, (x i).val k (t i)) (∑ᶠ i, (y i).val k (t i))
  let := Fintype.ofFinite A.Slot
  simp only [extend, finsum_eq_sum_of_fintype, Finset.sum_add_distrib, Finset.mul_sum]

variable (M P : Placement A B F)

private def right (w : ℝ) : Placement A B F where
  inp i := scores w (M.inp i) (P.inp i)
  outp i := scores w (M.outp i) (P.outp i)
  score i := extend w (M.score i) (P.score i)
  ok := (M.ok.mul _).add (P.ok.mul _)
  tin := M.tin
  tout := M.tout
  coord := M.coord

private lemma right_total (w i k b a) :
    (right M P w).total i k b a = extend w (M.total i k b a) (P.total i k b a) := by
  simp only [Bill.total, Bill.inputScore, Bill.outputScore, right,
    extend_score (A := A), extend_score (A := B)]
  unfold extend
  ring

private lemma extend_eq {w} (hw : 0 < w) (a b) :
    a = (1 - w) * b + w * extend w a b := by
  unfold extend
  field_simp
  ring

variable {M P}
variable {x : L → I → Block K A B} {c : (K →+* ℂ) → Bill A B F}
variable {Q : Nat.Primes → Placement A B F}
variable {r : Account} {δ : ℝ}

private lemma balance (h : Split r K δ x c M P Q) (hδ : 0 < δ) :
    Balance r K x c (right M P (δ * r.rate)) Q where
  forward := h.forward
  measured := h.measured
  tin := h.tin
  tout := h.tout
  coord := h.coord
  total := by
    filter_upwards [h.total] with k hk
    intro l i b a ne
    rw [right_total]
    apply le_of_mul_le_mul_left _ hδ
    linarith [extend_eq (mul_pos hδ r.rate_pos) (M.total i k b a) (P.total i k b a),
      hk l i b a ne]

private lemma bary {w} (hw : 0 < w) (h : w ∈ Set.Icc 0 1)
    (a) (b : Bool → ℝ) (hb : b true = extend w a (b false)) :
    a = ∑ᶠ j, (Weight.pair w h) j * b j := by
  change a = (Weight.pair w h).bary b
  rw [Weight.pair_bary, hb]
  exact extend_eq hw ..

private lemma constant {w} (h : w ∈ Set.Icc 0 1)
    {V : Type} [AddCommMonoid V] [Module ℝ V]
    (a) (b : Bool → V) (hf : b false = a) (ht : b true = a) :
    (∑ᶠ j, (Weight.pair w h) j • b j) = a := by
  rw [show b = fun _ => a by funext j; cases j <;> assumption]
  exact (Weight.pair w h).bary_const _

variable [Finite I] [Finite L] {X : Framed f N} {R : Regulator X.samples} {q : Nat.Primes}

lemma blend (h : Split r K δ x c M P Q) (hδ : 0 < δ)
    (hw : δ * r.rate ∈ Set.Icc 0 1) (tr : Transfer X R)
    (hc : Credits f r.E q K x c) (i : X.sample q) (a : Apt N) :
    (X.fixed q i).D.Blend (.pair _ hw)
      (X.read K a M x q i)
      (fun b => if b then R.draw r (X.samples.mix fun p => X.read K a (Q p) x) q i
        else X.read K a P x q i) := by
  let T (b : Bool) := if b then right M P (δ * r.rate) else P
  have pos := mul_pos hδ r.rate_pos
  have ht (b) : (T b).forward := by
    cases b
    · change P.tin ≤ P.tout
      rw [h.tin_eq, h.tout_eq]; exact h.forward
    · exact h.forward
  suffices hh : (X.fixed q i).D.Blend (.pair _ hw) (X.read K a M x q i)
      (fun b => X.read K a (T b) x q i) by
    refine hh.mono le_rfl ?_
    rintro (_|_)
    · exact le_rfl
    · exact tr.draw i a hc (h.balance hδ)
  let u (b) : Pose M.input := ⟨fun _ => (T b).tin, (T b).inp⟩
  let v (b) : Pose M.output := ⟨fun _ => (T b).tout, (T b).outp⟩
  let z (b) : TagPose (M.tag a) :=
    ⟨((T b).tag a).fmt, (T b).score, ((T b).tag a).ok⟩
  refine (X.fixed q i).blends.blend (.pair _ hw) u v z ?_ ?_ ?_
    (hc.valid q (X.embed K q i) a h.forward) (fun b => hc.valid _ _ _ (ht b))
  · exact ⟨fun _ => (constant hw _ (fun b => (T b).tin) h.tin_eq rfl).symm,
      fun _ => .of_forall fun _ _ => bary pos hw _ _ rfl⟩
  · exact ⟨fun _ => (constant hw _ (fun b => (T b).tout) h.tout_eq rfl).symm,
      fun _ => .of_forall fun _ _ => bary pos hw _ _ rfl⟩
  · refine ⟨fun _ => bary pos hw _ _ rfl, S,F,fun _ => a, fun b => (T b).coord,
      fun b => (T b).ok, fun _ => rfl, ?_⟩
    change F.map (fun j => a.site (M.coord j)) = _
    refine congrArg (F.map ·) (funext fun j => congrArg a.site ?_)
    exact (constant hw _ (fun b => (T b).coord j) (congrFun h.coord_eq j) rfl).symm

end Split
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine
