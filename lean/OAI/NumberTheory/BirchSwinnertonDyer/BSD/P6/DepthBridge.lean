module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PrefixBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Coord
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Depth

/-!
# From PCat to depth propagation bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol

universe w w' v u₀

namespace BSD.P6

open Depth
variable {I : Type*} {x y : I → RList}


/-- A rapid list as a depth shape (with nonnegative depths). -/
abbrev RList.pShape (l : RList) : Shape where
  ι := l
  d i := l.d i
  finite n := inferInstanceAs (Finite (l.cut n))
  moderate := by
    have h := Moderate.comp (PFormat.const (fun _ : Unit => 0) l)
      (fun n => ((),n))
    simp only [abs_zero, zero_add] at h
    exact h.congr (fun n => congrArg Nat.cast
      (Nat.card_eq_fintype_card (α := l.cut n)).symm)

lemma RList.pShape_nonneg (l : RList) : l.pShape.Nonneg :=
  fun _ => Int.natCast_nonneg _

abbrev RList.pSeq (l : RList) {C : Type*} (W : C) : DSeq C := l.pShape.const W

lemma PFormat.iff_format (u : I → ℝ) (x : I → RList) :
    PFormat u x ↔ Format u (fun i => (x i).pShape) := by
  unfold PFormat Format
  simp_rw [← Nat.card_eq_fintype_card]
  rfl

lemma PFormat.format {u : I → ℝ} (h : PFormat u x) :
    Format u (fun i => (x i).pShape) := (iff_format ..).mp h

namespace PCoord

abbrev equivEntry : PCoord y x ≃ Entry (fun i => (x i).pShape) (fun i => (y i).pShape) where
  toFun e := ⟨e.i,e.col,e.row⟩
  invFun e := ⟨e.i,e.y,e.x⟩
  left_inv _ := rfl
  right_inv _ := rfl


end PCoord

namespace PMatrix

section
variable {C : Type*} [Category* C] {W : C}

abbrev mat (F : PMatrix (End W) y x) (i : I) :
    Mat ((x i).pSeq W) ((y i).pSeq W) := ⟨F i⟩

@[simp] lemma mat_apply (F : PMatrix (End W) y x) (i r c) :
    F.mat i r c = F i r c := rfl

end

end PMatrix

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C]
variable {W : C}

namespace PBase

variable (b : PBase W I) (a : ℝ) {K : ℝ} (hK : 1 ≤ K)

abbrev label (hK : 1 ≤ K) (i : I) : Label :=
  .single a (K * b.rate i) (mul_pos (zero_lt_one.trans_le hK) (b.rate_pos i))

abbrev interval (K : ℝ) (i : I) : ℝᵒᵈ × ℝ := (a, K * b.roof i)


lemma regular_label : Regular b.u (b.label a hK) := by
  refine ⟨Poly.const .., Poly.const .., ?_⟩
  refine ((Moderate.const _ K).mul b.moderate_rate).ell.of_le' (fun i => ?_)
  have h : 1 ≤ K * b.rate i := one_le_mul_of_one_le_of_one_le hK (b.one_le_rate _)
  change |Real.log (K * b.rate i)| ≤ _
  rw [abs_of_nonneg (Real.log_nonneg h)]
  exact Real.log_le_log (by positivity)
    ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))

lemma label_phi (e : PCoord y x) :
    (b.label a hK e.i).phi (e.equivEntry.dx) (e.equivEntry.dy) =
      -PMatrix.drop a e / (K * b.rate e.i) := by
  change (b.label a hK e.i).phi (e.dx : ℤ) (e.dy : ℤ) = _
  push_cast
  simp [Label.phi, Label.s, label, PMatrix.drop, neg_div]

end PBase


namespace PMatrix

variable {F : PMatrix (End (Formal.of W)) y x} {b : PBase W I} {a K : ℝ}

lemma Bound.pmWt (hf : F.Bound b a (drop a) K)
    (hx : PFormat b.u x) (hy : PFormat b.u y) (hK : 1 ≤ K) :
    PMWt b.u (b.label a hK) (b.interval a K) (fun _ => 0) F.mat := by
  refine ⟨hx.format, hy.format, b.regular_label a hK, of_pmweight ?_⟩
  convert! PMWeight.reindex hf PCoord.equivEntry.symm using 1
  exact funext fun e => (zero_add _).trans (b.label_phi a hK (PCoord.equivEntry.symm e))

lemma Bound.of_pmWt (hK : 1 ≤ K)
    (hf : PMWt b.u (b.label a hK) (b.interval a K) (fun _ => 0) F.mat) :
    F.Bound b a (drop a) K := by
  unfold Bound
  convert! hf.entries.pmweight.reindex PCoord.equivEntry using 1
  exact funext fun e => ((zero_add _).trans (b.label_phi a hK e)).symm


variable [CostLinear ℝ C]

lemma Bound.eWt (hf : F.Bound b a (drop a) K)
    (hx : PFormat b.u x) (hy : PFormat b.u y) (hK : 1 ≤ K) :
    EWt b.u (b.label a hK) (fun _ => 0) F.mat :=
  (hf.pmWt hx hy hK).entire (Poly.const ..) ((Poly.const ..).mul b.poly_roof)

lemma Delay.pmBound (hf : F.Delay b a)
    (hx : PFormat b.u x) (hy : PFormat b.u y) (i : I) :
    ∃ l r, a ≤ Label.a l ∧ PMBound l r (F.mat i) := by
  obtain ⟨K,hK,_,h⟩ := hf
  exact ⟨_, _, le_rfl, (h.pmWt hx hy hK).pmbound i⟩

lemma Good.pmBound (hf : F.Good b) (i : I) :
    ∃ l r, PMBound l r (F.mat i) := by
  obtain ⟨a,h⟩ := hf.bounded
  obtain ⟨l,r,_,h⟩ := h.pmBound hf.source hf.target i
  exact ⟨l,r,h⟩

variable {z t : I → RList} {G : PMatrix (End (Formal.of W)) z y}
  {H : PMatrix (End (Formal.of W)) t z}

lemma Good.canMul_impl (hg : G.Good b) (hf : F.Good b) : G.CanMul F := by
  intro i r c
  obtain ⟨_,_,hf'⟩ := hf.pmBound i
  obtain ⟨_,_,hg'⟩ := hg.pmBound i
  exact hf'.pair hg' r c


lemma Good.assoc_impl (hh : H.Good b) (hg : G.Good b) (hf : F.Good b) :
    (H * G) * F = H * (G * F) := by
  refine PMatrix.ext fun i r c => ?_
  obtain ⟨_,_,hf'⟩ := hf.pmBound i
  obtain ⟨_,_,hg'⟩ := hg.pmBound i
  obtain ⟨_,_,hh'⟩ := hh.pmBound i
  exact congrArg (fun p => Mat.ent p r c)
    ((hf'.triple hg' hh').assoc (hf'.pair hg') (hg'.pair hh')).symm

end PMatrix
end BSD.P6

end OAI.NumberTheory.BirchSwinnertonDyer
