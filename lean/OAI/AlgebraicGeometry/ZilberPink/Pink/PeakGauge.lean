module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.PolarCoordinates
public import OAI.AlgebraicGeometry.ZilberPink.Pink.PeakCoefficients
public import OAI.AlgebraicGeometry.ZilberPink.Pink.PureDomainLaws

/-!
# Peak ingredients on a pure seat
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set OAI.NumberTheory.Transcendence.MumfordTate PurePeriod Filter Topology NormedSpace OAI.NumberTheory.Transcendence.Exponential.Flow.Bridge

namespace PointedDomain.OrthogonalGauge
variable {m : PointedDomain} {x : m.dom}

open scoped Matrix.Norms.Operator

lemma rays (s : OrthogonalGauge x) (y) :
    ∃ u : ℕ → m.moves, u 0 • x = y ∧
      Tendsto u atTop (𝓝 1) ∧
      (∀ n, u (n+1) * u (n+1) = u n) ∧
      (∀ n, turn (mirror x) (u n) = u n) := by
  obtain ⟨g,X,c,h,e,z,r⟩ := s.beams
  let a (n : ℕ) := (2⁻¹:ℝ)^n
  refine ⟨(fun n => g (a n,y)),by simp [a,r],?_,?_,?_⟩
  · have t : Tendsto a atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    rw [← z y]
    exact (c.tendsto _).comp (t.prodMk_nhds tendsto_const_nhds)
  · intro n
    apply s.inj
    rw [map_mul,e,e]
    refine Units.ext ((NormedSpace.exp_add_of_commute (Commute.refl (a (n+1) • X y))).symm.trans
      (congrArg exp ?_))
    rw [← add_smul]
    exact congrArg (· • X y) (by unfold a; ring)
  · intro n
    apply s.inj
    rw [turn,← s.ad,e]
    exact Units.ext (IsSelfAdjoint.exp ((IsSelfAdjoint.all _).smul (h y)))

lemma sun [DomainLaws] (s : OrthogonalGauge m.pt) (l : m.PureDomainData)
    (L : FlagLine l.stage) (star : ∀ A, L.R Aᴴ = (L.R A)ᴴ) : Nonempty (PeakCoefficients L) := by
  let T := (WithLp.linearEquiv 2 ℂ (L.m → ℂ)).symm
  let W := T.toLinearMap.comp (L.R s.O.val).mulVecLin
  let P g := L.R (s.f g).val
  have w (g v) : W (travel L g v) = toEuclideanLin (P g) (W v) := by
    rw [toEuclideanLin,toLpLin_apply]
    change T (_ *ᵥ _ *ᵥ _) = T (L.R _ *ᵥ _ *ᵥ _)
    have eq : s.O.val * l.stage.r g = (s.f g).val * s.O.val :=
      congrArg Units.val (inv_mul_cancel_right (s.O * (show m.moves from g).val.val) s.O).symm
    rw [mulVec_mulVec,mulVec_mulVec,← map_mul,← map_mul,eq]
  have j (g) : P (turn (mirror m.pt) g) = (P g)ᴴ :=
    (congrArg (fun z => L.R z.val) (s.ad g).symm).trans (star _)
  have i : Function.Injective W :=
    T.injective.comp (mulVec_injective_of_isUnit (s.O.isUnit.map L.R))
  have pos : 0 < ‖W L.baseGenerator‖ := norm_pos_iff.mpr
    (by rw [← map_zero W]; exact i.ne L.baseGenerator_ne)
  let c := (‖W L.baseGenerator‖ : ℂ)⁻¹
  refine ⟨{
    inj := l.inj
    j := mirror m.pt
    sq := s.prime.sq _
    fix := s.prime.fix _
    unit := fun {g} h => s.inj (((s.ad g).symm.trans (s.unit h)).trans (map_inv s.f g).symm)
    rays := s.rays
    W := c • W
    injects := (smul_right_injective _ (show c ≠ 0 from inv_ne_zero (by exact_mod_cast pos.ne'))).comp i
    adj := ?_
    norm := by simp only [LinearMap.smul_apply,c,norm_smul,norm_inv,Complex.norm_real,
      Real.norm_eq_abs,abs_norm,inv_mul_cancel₀ pos.ne']
  }⟩
  intro g v u
  simp only [LinearMap.smul_apply,inner_smul_left,inner_smul_right,w,j,
    toEuclideanLin_conjTranspose_eq_adjoint,LinearMap.adjoint_inner_right,map_smul]
