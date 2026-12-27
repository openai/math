module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MIso
public import OAI.NumberTheory.BirchSwinnertonDyer.SimpleFunc

/-! WInt labels from measurable functions, and simple-function matrices. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.MeasureTheory MeasureTheory

namespace BSD.P3.WInt
open Common.Hodge

variable {p : Nat.Primes} {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

@[simp] lemma reduce_algebraMap (h : m ≤ n) (a : ℤ_[p]) :
    reduce h (algebraMap _ (WInt p n) a) = algebraMap _ _ a := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] (AInf p) (WInt p n),
    IsScalarTower.algebraMap_apply ℤ_[p] (AInf p) (WInt p m)]
  exact reduce_map h _

variable (p n) in
lemma lc_algebraMap : IsLocallyConstant (algebraMap ℤ_[p] (WInt p n)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have hp : 0 < (p : ℝ) := by exact_mod_cast p.2.pos
  refine Metric.eventually_nhds_iff.mpr ⟨(p : ℝ)^(-(n:ℤ)), zpow_pos hp _, ?_⟩
  intro y h
  rw [dist_eq_norm] at h
  have d := (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mp h.le
  rw [Ideal.mem_span_singleton] at d
  have := map_dvd (algebraMap ℤ_[p] (WInt p n)) d
  simpa [p_pow_zero, sub_eq_zero] using this

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]

/-- Reduce the composite of a continuous and a measurable function. -/
def simpleComp (n : ℕ) {f : G → ℤ_[p]} (hf : Continuous f)
    {g : Ω → G} (hg : Measurable g) : SimpleFunc Ω (WInt p n) where
  toFun ω := algebraMap _ _ (f (g ω))
  measurableSet_fiber' z :=
    hg ((((lc_algebraMap p n).comp_continuous hf).isOpen_fiber z).measurableSet)
  finite_range' :=
    (lc_algebraMap p n).range_finite.subset (Set.range_comp_subset_range _ _)

@[simp] lemma simpleComp_apply {f : G → ℤ_[p]} (hf : Continuous f)
    {g : Ω → G} (hg : Measurable g) (ω : Ω) :
    simpleComp n hf hg ω = algebraMap _ _ (f (g ω)) := rfl

end BSD.P3.WInt

namespace MeasureTheory.SimpleFunc
open _root_.MeasureTheory.SimpleFunc

variable {Ω m n R S : Type*} [MeasurableSpace Ω] [Semiring R] [Semiring S]

lemma matrix_ext {A B : Matrix m n (SimpleFunc Ω R)}
    (h : ∀ ω, A.map (evalRingHom ω) = B.map (evalRingHom ω)) : A = B := by
  ext i j ω
  exact congrArg (· i j) (h ω)

end MeasureTheory.SimpleFunc

namespace BSD.MIso

open SimpleFunc

variable {Ω m n R S : Type*} [MeasurableSpace Ω] [Semiring R] [Semiring S]
  [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

lemma simple_ext {A B : MIso m n (SimpleFunc Ω R)}
    (h : ∀ ω, A.map (evalRingHom ω) = B.map (evalRingHom ω)) : A = B :=
  ext (matrix_ext fun ω ↦ congrArg val (h ω))

lemma eval_map_simple (A : MIso m n (SimpleFunc Ω R)) (f : R →+* S) (ω : Ω) :
    (A.map (mapRingHom f)).map (evalRingHom ω) =
      (A.map (evalRingHom ω)).map f := rfl

def ofEval (f : Ω → MIso m n R)
    (A : Matrix m n (SimpleFunc Ω R)) (B : Matrix n m (SimpleFunc Ω R))
    (ha : ∀ ω, A.map (evalRingHom ω) = (f ω).val)
    (hb : ∀ ω, B.map (evalRingHom ω) = (f ω).inv) : MIso m n (SimpleFunc Ω R) :=
  ⟨A, B, matrix_ext fun ω ↦ by
      rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (_root_.map_one _), ha, hb]
      exact val_inv _
    , matrix_ext fun ω ↦ by
      rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (_root_.map_one _), hb, ha]
      exact inv_val _⟩

def ofSimple (f : SimpleFunc Ω (MIso m n R)) : MIso m n (SimpleFunc Ω R) :=
  ofEval f
    (Matrix.of fun i j ↦ f.map fun M ↦ M.val i j)
    (Matrix.of fun i j ↦ f.map fun M ↦ M.inv i j)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp] lemma eval_ofSimple (f : SimpleFunc Ω (MIso m n R)) (ω : Ω) :
    (ofSimple f).map (evalRingHom ω) = f ω := rfl

end BSD.MIso

end OAI.NumberTheory.BirchSwinnertonDyer
