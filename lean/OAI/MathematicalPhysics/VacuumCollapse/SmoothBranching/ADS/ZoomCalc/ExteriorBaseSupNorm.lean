module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex
public import Mathlib.Analysis.Matrix.Normed

/-!
# Size in raw sup-norm spaces

`Reads.size`: for shapes whose real space has norm given by
the coordinates of `RepsCart`, the size reads that norm.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section
noncomputable section

open Ultra
variable [Zoom]

/-- For the raw spaces used here, the norm comes from the coordinates. -/
class HasSupNorm (A R : Type) [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R] [RepsCart A R] : Prop where
  le_iff (x : R) (r : ℝ) (hr : 0 ≤ r) :
    ‖x‖ ≤ r ↔ ∀ i, |RepsCart.coord (A := A) x i| ≤ r

instance : HasSupNorm K ℝ :=
  ⟨fun _ _ _ => ⟨fun h _ => h, fun h => h ()⟩⟩

section
variable {ι : Type} [Fintype ι] {A R : ι → Type}
  [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)] [∀ i, Prices (A i)]
  [∀ i, Arcs (A i)] [∀ i, Cart (A i)]
  [∀ i, NormedAddCommGroup (R i)] [∀ i, NormedSpace ℝ (R i)]
  [∀ i, Reps (A i) (R i)] [∀ i, RepsCart (A i) (R i)]
  [∀ i, HasSupNorm (A i) (R i)]

instance : HasSupNorm (∀ i, A i) (∀ i, R i) where
  le_iff x r hr := by
    rw [pi_norm_le_iff_of_nonneg hr]
    have c (i : ι) := HasSupNorm.le_iff (A := A i) (x i) r hr
    exact ⟨fun h i => (c _).mp (h _) i.2, fun h i => (c i).mpr fun j => h ⟨i,j⟩⟩

end

variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R] [RepsCart A R] [HasSupNorm A R]
variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [Reps B S] [RepsCart B S] [HasSupNorm B S]

instance : HasSupNorm (A × B) (R × S) where
  le_iff x r hr := by
    rw [Prod.norm_def, max_le_iff, HasSupNorm.le_iff (A := A) _ _ hr,
      HasSupNorm.le_iff (A := B) _ _ hr]
    constructor
    · rintro ⟨a,b⟩ (i|i)
      exact a i
      exact b i
    exact fun h => ⟨fun i => h (.inl i), fun i => h (.inr i)⟩

open scoped Matrix.Norms.Elementwise in
instance {m n : Type} [Fintype m] [Fintype n] :
    HasSupNorm (Matrix m n A) (Matrix m n R) :=
  (inferInstance : HasSupNorm (m → n → A) (m → n → R))

private theorem reads_sup {ι : Type} {a : ι → K} {x : Hy (ι → ℝ)}
    (h : ∀ i, Reads (a i) (x i)) {s : Finset ι} (hs : s.Nonempty) :
    Reads (s.sup' hs a) (s.sup' hs x) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simp only [Finset.sup'_singleton]
    exact h i
  | cons i s hi hs ih =>
    simp only [Finset.sup'_cons hs]
    exact (h i).max ih

/-- Size reads raw norm. -/
theorem Reads.size {a : A} {x : Hy R} (h : Reads a x) :
    Reads (Cart.size a) ‖x‖ := by
  let := Fintype.ofFinite (Cart.Index A)
  let y : Hy (Option (Cart.Index A) → ℝ) :=
    fun [_] i => i.elim 0 (fun j => |RepsCart.coord (A := A) x j|)
  unfold Cart.size
  refine (reads_sup (x := y) ?_ _).congr (.of_forall ?_)
  · rintro (_|i)
    · exact Reads.zero
    · exact (RepsCart.reads_iff.mp h i).abs
  intro u
  refine le_antisymm ((Finset.sup'_le_iff ..).mpr ?_) ?_
  · rintro (_|i) -
    · exact norm_nonneg _
    · exact (HasSupNorm.le_iff (A := A) x _ (norm_nonneg _)).mp le_rfl i
  · have lb (i) := Finset.le_sup' y (Finset.mem_univ i)
    exact (HasSupNorm.le_iff (A := A) x _ (lb none)).mpr fun i => lb (some i)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
