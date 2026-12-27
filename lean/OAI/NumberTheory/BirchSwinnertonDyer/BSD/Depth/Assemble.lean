module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Depth

/-!
# Assembling series of static propagators

A formal series of static propagators gives a raw depth matrix of
formal series by reordering. Polynomial moment bounds `PMWt` on the
matrix are equivalent to propagation-weight bounds `PWt` on all test
polynomial moments of the series, with log degree as an extra parameter.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.P3.Vol BSD.Bound Polynomial

namespace BSD.Depth

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    {A B : PropCat C}

/-- A formal series of static propagators, as a raw matrix of series. -/
def assemble (f : Series A B) : Mat A.seq.formal B.seq.formal :=
  Mat.of fun y x n => f n y x

lemma assemble_apply (f : Series A B) y x n : assemble f y x n = f n y x := rfl

lemma assemble_zero : assemble (0 : Series A B) = 0 := rfl

lemma assemble_add (f g : Series A B) : assemble (f+g) = assemble f + assemble g := rfl

lemma assemble_sub (f g : Series A B) : assemble (f-g) = assemble f - assemble g := rfl

variable [Linear ℝ C] [CostLinear ℝ C]

lemma moment_assemble (f : Series A B) (p : ℝ[X]) y x :
    moment (assemble f y x) p = moment f p y x := by
  simp [moment_eq_sum, MatSystem.mat_sum, Mat.sum_apply, assemble_apply]

universe w
variable {I : Type w} {A B : I → PropCat C}
    {u w : I → ℝ} {l : I → Label} {r : I → ℝᵒᵈ × ℝ}
    {f : ∀ i, Series (A i) (B i)}

lemma DWt.assemble_test (h : PMWt u l r w (fun i => assemble (f i))) {p : I → ℝ[X]}
    (hp : ∀ i, IsTest (r i).1 (r i).2 (p i))
    (hn : Moderate u (fun i => (p i).natDegree)) :
    PWt u l w (fun i => (moment (f i) (p i)).mat) :=
  ⟨h.source,h.target,h.regular,of_weight <|
    (h.entries.pmweight.test (fun e => hp e.i)
      ((hn.comp Entry.i).mono (Entry.poly u))).congr fun _ => moment_assemble ..⟩

lemma DWt.assemble_test_bound (h : PMWt u l r w (fun i => assemble (f i))) {p : I → ℝ[X]}
    {v : I → ℝ}
    (hp : ∀ i x, x ∈ Set.Icc (α := ℝ) (r i).1 (r i).2 → |(p i).eval x| ≤ Real.exp (v i))
    (hn : Moderate u (fun i => (p i).natDegree)) :
    PWt u l (fun i => v i + w i) (fun i => (moment (f i) (p i)).mat) :=
  ⟨h.source,h.target,h.regular,of_weight <|
    ((h.entries.pmweight.test_bound (fun e => hp e.i)
      ((hn.comp Entry.i).mono (Entry.poly u))).of_le
      (fun _ => (add_assoc ..).symm.le)).congr fun _ => moment_assemble ..⟩

lemma DWt.assemble_of_test
    (h : ∀ (J : Type w) (v : J → ℝ) (e : J → I), Poly v (fun j => u (e j)) →
      ∀ p : J → ℝ[X], (∀ j, IsTest (r (e j)).1 (r (e j)).2 (p j)) →
      Moderate v (fun j => (p j).natDegree) →
      PWt v (fun j => l (e j)) (fun j => w (e j))
        (fun j => (moment (f (e j)) (p j)).mat)) :
    PMWt u l r w (fun i => assemble (f i)) := by
  have h₀ := h I u (fun i => i) (Poly.refl _) (fun _ => 1) (fun _ => IsTest.one)
    (Moderate.const ..)
  refine ⟨h₀.source,h₀.target,h₀.regular,of_pmweight (PMWeight.of_test ?_)⟩
  intro J v e he p hp hn
  have hu : Poly v (fun j => u (e j).i) := ((Entry.poly u).comp e).mono he
  have hx : Moderate v (fun j => (e j).dx) := ((Entry.moderate_x u).comp e).mono he
  have hy : Moderate v (fun j => (e j).dy) := ((Entry.moderate_y u).comp e).mono he
  exact ((h J v (fun j => (e j).i) hu p hp hn).entry
    (fun j => (e j).y) (fun j => (e j).x) hy hx).weight.congr
    (fun _ => (moment_assemble ..).symm)

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
