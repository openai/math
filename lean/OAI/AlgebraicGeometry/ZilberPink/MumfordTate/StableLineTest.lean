module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.ClosedInvariants
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.WeightJump
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.DyadicAction
import OAI.NumberTheory.Transcendence.GeometricPeriods.GroupDrop.DiskMarks

/-!
# Detecting stable lines

Reduction of dyadic → MT stability to the arithmetic weight test
for a line with normalized flag jump. Dense argument cf. GroupDrop.Pebble
and DriftProof. Twist method as in Zilber–Pink.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

open _root_.Topology Filter AffineSystem

variable {i : FI} {X : AffineSystem i} {Z : Hall} {f : Pass Z X.H} {e : TensorExpr}

local notation "up" => GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2])

variable (X f e) in
def StableLine (v : e.idx X.n → ℤ) : Prop :=
  ∀ t, ∃ c : ℚ_[2],
    (up (gammaOn X f e t)).val *ᵥ (Int.cast ∘ v) = c • (Int.cast ∘ v)

variable (X f e) in
def Bright (s : X.H.Mark) : Prop :=
  ∀ v, StableLine X f e v → ∀ g ∈ (X.V.fiber s).mt,
    ∃ c : ℂ, (e.eval g).val *ᵥ (Int.cast ∘ v) = c • (Int.cast ∘ v)

variable (X f e) in
def RigidLines : Prop :=
  ∀ s : Z.Mark, X.Here (f.lift s) →
    (∀ a, Z.loc s a ∈ algebraicClosure ℚ ℂ) →
    ∀ v, StableLine X f e v →
    JumpBound ((X.V.fiber (f.lift s)).eval e).F 0 (Int.cast ∘ v) →
    FixesTensor (X.V.fiber (f.lift s)).mt e v

lemma StableLine.tateTwist {v} (c : StableLine X f e v) (h : X.Good) {k}
    (sk : ∀ s t r, ScalarCoordinate (X.V.tr s t r).val k (X.H.chi 2 r).val)
    {a : ℤ} {d} (le : a.natAbs ≤ d) :
    StableLine X f (e.tens (tateExpression d)) (tie v (tip k d a)) := by
  intro t
  obtain ⟨y,m⟩ := c t
  rw [gammaOn, MonoidHom.comp_apply, TensorExpr.map_eval] at *
  obtain ⟨x,sx⟩ : ∃ x : ℚ_[2]ˣ, ScalarCoordinate (up (gamma X f t)).val k x.val := by
    rw [gamma_up h]
    exact ⟨Units.map (algebraMap ℤ_[2] ℚ_[2]).toMonoidHom (X.H.chi 2 _), sk _ _ _⟩
  refine ⟨y * (x^a).val, ?_⟩
  rw [TensorExpr.eval_tens, glTens_val, cast_tie, kronecker_mulVec_vecTensor, m,
      solo_hit (solo_tip sx le), vecTensor_smul_left, map_smul, smul_smul]

lemma untie {v : e.idx X.n → ℤ} (ne : (Int.cast ∘ v : _ → ℂ) ≠ 0)
    {g : GL X.n ℂ} {b : TensorExpr} {j : b.idx X.n}
    (h : ((e.tens b).eval g).val *ᵥ (Int.cast ∘ tie v j) = Int.cast ∘ tie v j) :
    ∃ c : ℂ, (e.eval g).val *ᵥ (Int.cast ∘ v) = c • (Int.cast ∘ v) := by
  rw [TensorExpr.eval_tens, glTens_val, cast_tie, kronecker_mulVec_vecTensor] at h
  let z := ((b.eval g).val *ᵥ Pi.single j 1) j
  have q : z • ((e.eval g).val *ᵥ (Int.cast ∘ v)) = Int.cast ∘ v := by
    ext i
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]
    simpa only [vecTensor_apply, Pi.single_eq_same, mul_one] using congrFun h (i,j)
  refine ⟨z⁻¹, (inv_smul_eq_iff₀ (show z ≠ 0 from ?_) |>.mpr q.symm).symm⟩
  intro e
  rw [e,zero_smul] at q
  exact ne q.symm

theorem RigidLines.bright (h : X.Good) (t : X.HasTate) (a : RigidLines X f (bandEnd X e))
    {m} (s : X.Here (f.lift m)) : Bright X f e (f.lift m) := by
  intro v c g hg
  by_cases ne : (Int.cast ∘ v : _ → ℂ) = 0
  · exact ⟨0,by rw [ne,mulVec_zero,smul_zero]⟩
  obtain ⟨k,pk,sk⟩ := t
  let T := fun j => {s | FixesTensor (X.V.fiber (f.lift s)).mt (bandEnd X e) (tie v j)}
  have cl : IsClosed (⋃ j, T j) :=
    isClosed_iUnion_of_finite fun _ => (closed_keeps h ..).preimage f.lift.continuous
  suffices m ∈ ⋃ j, T j by
    obtain ⟨j,w⟩ := Set.mem_iUnion.mp this
    exact untie ne (w g hg)
  apply cl.closure_subset
  have op : ∀ᶠ t in 𝓝 m, X.Here (f.lift t) :=
    ((open_here h).preimage f.lift.continuous).mem_nhds s
  rw [mem_closure_iff_frequently]
  refine ((mem_closure_iff_frequently.mp (GeometricPeriods.GroupDrop.alg m)).and_eventually op).mono ?_
  rintro t ⟨alg,here⟩
  obtain ⟨p,l,b⟩ := break_exists (fits_eval h (f.lift t) e) ne
  exact Set.mem_iUnion.mpr ⟨_,a t here alg _ (c.tateTwist h sk l) (break_tie h (pk _) l b)⟩

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
