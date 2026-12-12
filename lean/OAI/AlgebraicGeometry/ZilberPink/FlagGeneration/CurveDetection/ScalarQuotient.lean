module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.LimitMorphism
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Tensor
import OAI.NumberTheory.Transcendence.Groups.RSys.RectField

/-!
# Scalar quotient at the boundary
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Groups OAI.NumberTheory.Transcendence.MumfordTate.Spec Tangent Coefficients Filter _root_.Topology

variable [Current] {S D U : Hall} {e : Edge D.A U.A} {j : Hom S D}
  {n m k : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  [DecidableEq k] [Fintype k]

local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]

structure ScalarLimit (e : Edge D.A U.A) (j : Hom S D) (N : Coeff U n) where
  dR : Matrix Unit n S.A
  filt (y) : 0 < N.grade y → dR () y = 0
  β (s : S.Mark) (a : MarkedRay U e (j.pt (S.loc s)).toRingHom) : Matrix Unit n ℚ
  nonzero (s a) : β s a ≠ 0
  ar (s t) (a : MarkedRay U e (j.pt (S.loc s)).toRingHom)
      (b : MarkedRay U e (j.pt (S.loc t)).toRingHom) (r) :
    (β t b).map ρ * (N.tr (a.lift 1) (b.lift 1) (a.up b (j.send rfl rfl r))).val =
      (β s a).map ρ
  cmp (s a) :
    Tendsto (fun i => (β s a).map η * (N.P (a.lift i)).val)
      (𝓝[>] 0) (𝓝 (dR.map (S.eval s)))
  turn (s a) :
    (β s a).map ρ * (N.tr (a.lift 1) (a.lift 1) a.inertia).val = (β s a).map ρ

open scoped Kronecker

section Cut
variable {R : Type} [CommRing R]

/-- Contract right tensor by a row. -/
def cutMatrix (m : Type) [DecidableEq m] (A : Matrix Unit n R) : Matrix m (m × n) R :=
  ((1 : Matrix m m R) ⊗ₖ A).submatrix (fun i => (i, ())) id

omit [Current] [DecidableEq n]

omit [Fintype m] [Fintype n] in
lemma cut_apply (A : Matrix Unit n R) (i : m) (j) :
    cutMatrix m A i j = if i = j.1 then A () j.2 else 0 := by
  simp [cutMatrix,Matrix.one_apply]

omit [Fintype m] [Fintype n] in
lemma map_cut {R' : Type} [CommRing R'] (A : Matrix Unit n R) (φ : R →+* R') :
    (cutMatrix m A).map φ = cutMatrix m (A.map φ) := by
  ext
  simp [cut_apply,apply_ite φ]

lemma cut_tensor (A : Matrix Unit n R) (M : Matrix m m R) (B : Matrix n n R) :
    cutMatrix m A * (M ⊗ₖ B) = M * cutMatrix m (A * B) := by
  ext i j
  change (((1 : Matrix m m R) ⊗ₖ A) * (M ⊗ₖ B)) _ _ = _
  rw [← mul_kronecker_mul,one_mul,kroneckerMap_apply]
  symm
  rw [Matrix.mul_apply]
  simp [cut_apply]

lemma cut_surj {A : Matrix Unit n ℚ} (h : A ≠ 0) :
    Function.Surjective (cutMatrix m A).mulVec := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, A () i ≠ 0 := by
    by_contra! w
    exact h (Matrix.ext fun _ => w)
  have t : Function.Surjective A.mulVec := by
    intro v
    refine ⟨Pi.single i (v () / A () i), funext ?_⟩
    rintro ⟨⟩
    simp [mulVec,mul_div_cancel₀ _ hi]
  intro v
  have s : Function.Surjective (((1 : Matrix m m ℚ) ⊗ₖ A)).mulVec :=
    msurj_kronecker msurj_one t
  obtain ⟨u,g⟩ := s (fun i => v i.1)
  exact ⟨u, funext fun i => congrFun g (i, ())⟩

omit [Fintype m] [Fintype n] in
lemma cut_continuous : Continuous (cutMatrix m (n := n) (R := ℂ)) := by
  apply continuous_matrix; intro i j
  simp_rw [cut_apply]
  split
  · exact continuous_id.matrix_elem _ _
  · exact continuous_const

end Cut

def ScalarLimit.pulse {N : Coeff U n} (T : ScalarLimit e j N) (L : Coeff U m) :
    MetricVelocity e j (L.tensor N) L where
  dR := cutMatrix m T.dR
  β s a := cutMatrix m (T.β s a)
  onto s a := cut_surj (T.nonzero s a)
  filt := by
    intro i j h
    rw [cut_apply]
    split
    · rename_i r
      apply T.filt
      change L.grade i - (L.grade j.1 + N.grade j.2) < 0 at h
      rw [r] at h; omega
    · rfl
  ar s t a b r := by
    let p := a.up b (j.send rfl rfl r)
    rw [map_cut,map_cut]
    change _ = (_ : Matrix m _ _) * ((L.tr _ _ p).val ⊗ₖ (N.tr _ _ p).val)
    rw [cut_tensor,T.ar]
  turn s a := by
    rw [map_cut]
    change _ = (_ : Matrix m _ _) * ((L.tr _ _ a.inertia).val ⊗ₖ (N.tr _ _ a.inertia).val)
    rw [cut_tensor,T.turn]
  cmp s a := by
    rw [map_cut,map_cut]
    refine ((cut_continuous.tendsto _).comp (T.cmp s a)).congr fun i => ?_
    change _ = (_ : Matrix m _ _) * ((L.P (a.lift i)).val ⊗ₖ (N.P (a.lift i)).val)
    rw [Matrix.mul_assoc,cut_tensor, ← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul]
    rfl
