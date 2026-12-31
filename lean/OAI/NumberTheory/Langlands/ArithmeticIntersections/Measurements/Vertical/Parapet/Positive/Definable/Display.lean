module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Positive.Definable.Raw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Panel

/-!
# Positive support certificates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet.Positive

open Oscillator Filter
open scoped NNRat
open MvPolynomial (aeval)
variable {p : ℕ} [Fact p.Prime] {N L : Type} [Finite L] {I J : Type}

namespace Definable
open Assembly Model

variable [Engine] [Nontrivial N]
variable (p N)

lemma low (t b d : ℝ) (T : Term I) :
    Definable p N I (fun c X => Low c.w t b d (aeval X T)) := by
  refine ((sight p N (Set.Ici t) T).and
    (all fun k : ℕ => val p N (t+k) (b-k*d) T)).iff ?_
  intro c X
  exact ⟨fun h => ⟨h.1.right h.2,h.1⟩,fun h => ⟨h.2,fun k => by
    simpa using h.1 (t+k) (by simp)⟩⟩

lemma high (t b d : ℝ) (T : Term I) :
    Definable p N I (fun c X => High c.w t b d (aeval X T)) := by
  refine ((sight p N (Set.Iic t) T).and
    (all fun k : ℕ => val p N (t-k) (b+k*d) T)).iff ?_
  intro c X
  exact ⟨fun h => ⟨h.1.left h.2,h.1⟩,fun h => ⟨h.2,fun k => by
    simpa using h.1 (t-k) (by simp)⟩⟩

lemma three (t b : ℝ) (n : ℕ) (T U V : Term I) :
    Definable p N I (fun c X => Three c.w t b n (aeval X T) (aeval X U) (aeval X V)) := by
  refine (and (low p N t b (-radius n) U) <|
    and (high p N t b (-radius n) (T-U)) <|
    and (low p N t b (radius n) V) (high p N t b (radius n) (T-U-V))).iff ?_
  intro c X
  simp only [map_sub]
  exact ⟨by rintro ⟨h,k,l,m⟩; exact ⟨h,k,l,m⟩, by rintro ⟨h,k,l,m⟩; exact ⟨h,k,l,m⟩⟩

omit [Nontrivial N] in
lemma walls (a : Apt N) (C : Cell Plane) (t b : ℝ) (T : Term I) :
    Definable p N I (fun c X => Walls c.w a C t b (aeval X T)) := by
  have sec (f) : Definable p N I
      (fun c X => c.D.rawData.Secured c.w a (aeval X T) f) :=
    read p N _ _ T
  refine (all fun f : (frame C).walls => all fun q : {q : ℚ // 0 ≤ q} =>
    sec (vert t b + (q : ℝ) • f.val)).iff ?_
  simp [Walls]

lemma panel (a : Apt N) (C : Cell Plane) (t b : ℝ) (n : ℕ) (T : Term I) :
    Definable p N I (fun c X => Panel c.w a C t b (aeval X T) n) := by
  let v (i : Bool) : Term (I ⊕ Bool) := MvPolynomial.X (.inr i)
  refine (ex (and (three p N t b n (MvPolynomial.rename Sum.inl T) (v false) (v true))
    (walls p N a C t b (v true)))).iff ?_
  intro c X
  simp only [MvPolynomial.aeval_rename, v, MvPolynomial.aeval_X, Function.comp_def,
    Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨Y,hY⟩; exact ⟨_,_,hY⟩
  · rintro ⟨y,z,k⟩; exact ⟨fun i => cond i z y,k⟩

lemma display (a : Apt N) (C : Cell Plane) (t b : ℝ) (T : Term I) :
    Definable p N I (fun c X => Display c.w a C t b (aeval X T)) := by
  refine (and (val p N t b T) (all fun n => panel p N a C t b n T)).iff ?_
  exact fun _ _ => ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.1,h.2⟩⟩

end Definable

end Parapet.Positive

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
