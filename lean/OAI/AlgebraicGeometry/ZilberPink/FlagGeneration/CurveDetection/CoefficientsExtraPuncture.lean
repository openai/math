module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsFactors
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.GenericPunctures
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Nonresonance
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsVerticalLoops

/-!
# Clean-puncture test for the central coefficient
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CoefficientConstruction

open Transport Coefficients

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Finite ι]
  {Y : BoundaryPair E ι}

variable {P : Plain E (Option (J ι))} {b c : ℚ}

variable {D : MobiusBoundary P} {H : SeparatedDivisors Y P b c}

variable {A : EvaluationMaps D H} {n : Type} [DecidableEq n] [Fintype n] {N : ℕ}

open LogLattice Filter _root_.Topology Polynomial

private lemma chart {S : Hall} (p : S.Pt) (z u v : ℂ) (L R : S.A[X])
    (sep : L.Separable) (h : ev p z L = 0) (k : ev p z R ≠ 0) (hv : v ≠ 0) :
    ∃ x : ℂ → ℂ, AnalyticAt ℂ x 0 ∧ x 0 = u ∧ deriv x 0 ≠ 0 ∧
      ∀ t, x t = u + v * ev p (z+t) L / ev p (z+t) R := by
  let f (W : S.A[X]) t := ev p (z+t) W
  have an W : AnalyticAt ℂ (f W) 0 :=
    ((W.map p.toRingHom).differentiable.analyticAt _).comp (analyticAt_const.add analyticAt_id)
  have d : HasDerivAt (f L) (ev p z (derivative L)) 0 := by
    simpa [f,ev_apply,derivative_map,Function.comp_def] using
      (((L.map p.toRingHom).hasDerivAt (z+0)).comp 0 ((hasDerivAt_id' (0:ℂ)).const_add z))
  have ef : f L 0 = 0 := by simpa [f]
  have ne : f R 0 ≠ 0 := by simpa [f]
  refine ⟨fun t => u + v * f L t / f R t,
    analyticAt_const.add ((analyticAt_const.mul (an _)).div (an _) ne), by simp [ef], ?_, fun _ => rfl⟩
  rw [(((d.const_mul v).fun_div (an R).differentiableAt.hasDerivAt ne).const_add u).deriv]
  simp [ef,hv,ne,(sep_iff _).mp sep p z h]

variable {p : P.H.Pt} {z : ℂ} {a : ℂ → D.out.total.H.Mark}

private lemma fresh_arc (A : EvaluationMaps D H)
    (e : Over D.out p (fun t => z + q t) a) :
    ∀ᶠ t in high, Clean.coord ((pass A.pureOut).lift (a t)) = H.fresh p (z + q t) ∧
      ev p (z + q t) H.F ≠ 0 := by
  filter_upwards [e] with t ht
  rw [← ht.2, ← ht.1]
  refine ⟨?_, ((A.map.good ..).mp ((D.good ..).mp (D.out.good_coord _)).2).1⟩
  change (Clean.line E c).coord ((Clean.line E c).H.loc _) () = _
  rw [(pass A.pureOut).loc_lift]
  exact A.pureOut_pt _

private lemma pole_power (C : CoefficientFactors A n N)
    (e : Over D.out p (fun t => z + q t) a) (h : ev p z H.F = 0)
    {Q} (m : Meridian C.second.toArithmeticSystem a Q) :
    Q.val ^ N = -1 := by
  obtain ⟨x,an,x₀,d,w⟩ := chart p z 0 (b:ℂ)⁻¹ _ _ H.sepF h (H.patch_F _ _ _ H.b_ne h)
    (inv_ne_zero (by exact_mod_cast H.b_ne))
  refine C.clean.infinity _ _ _ (meridian_pass (pass A.pureOut) m) an x₀ d ?_
  filter_upwards [fresh_arc A e] with t ht
  rw [Function.comp_apply,ht.1,w,zero_add,inv_div]
  have r := H.sub_fresh _ _ ht.2 _ H.b_ne
  rw [Rat.cast_zero,sub_zero,sub_zero] at r
  rw [r]
  field_simp

private lemma finite_unit (C : CoefficientFactors A n N)
    (e : Over D.out p (fun t => z + q t) a)
    (r : ev p z D.full.poly = 0) (h : ev p z H.F ≠ 0)
    {Q} (m : Meridian C.second.toArithmeticSystem a Q) :
    IsUnit (Q.val - 1) := by
  rw [A.map.eq,SeparatedDivisors.g,map_mul,mul_eq_zero,or_iff_right h,map_mul,mul_eq_zero] at r
  obtain ⟨k,hk,bk,r⟩ : ∃ k, (k = 0 ∨ k = c) ∧ b ≠ k ∧ ev p z (H.patch k) = 0 :=
    r.elim (fun g => ⟨_,.inl rfl,H.b_ne,g⟩) (fun g => ⟨_,.inr rfl,H.ne,g⟩)
  obtain ⟨x,an,x₀,d,w⟩ := chart p z k ((b:ℂ)-k) (H.patch k) _ (H.sep k hk) r h
    (sub_ne_zero.mpr (by exact_mod_cast bk))
  refine C.clean.finite _ _ _ (meridian_pass (pass A.pureOut) m) an ?_ d ?_
  · rw [x₀]; exact_mod_cast hk
  filter_upwards [fresh_arc A e] with t ht
  rw [Function.comp_apply,ht.1,w,← H.sub_fresh _ _ ht.2 k bk,add_sub_cancel]

private lemma finite_limit (A : EvaluationMaps D H)
    (e : Over D.out p (fun t => z + q t) a)
    (hz : z ≠ 0) (h : ev p z H.F ≠ 0) :
    ∃ x, Tendsto (fun t => A.main.pt (D.out.total.H.loc (a t))) high (𝓝 x) := by
  refine ⟨Y.open.point _ ((H.safe _ _ h).ok hz), ?_⟩
  rw [Y.open.isOpenEmbedding_coord.isInducing.tendsto_nhds_iff,Y.open.coord_point]
  have g : Tendsto (fun t => z + q t) high (𝓝 z) := by
    simpa using ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_q).const_add z)
  have s : ContinuousAt (H.R.W.here (P.coord p ∘ some)) z := by
    rw [continuousAt_pi]
    intro i; unfold Pole.here
    exact (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).div
      (continuousAt_const.add continuousAt_id) (H.safe _ _ h).denom
  refine (s.tendsto.comp g).congr' ?_
  filter_upwards [e] with t ht
  dsimp only [Function.comp_apply]
  rw [A.main_pt,← ht.2, ← ht.1]
  rfl

lemma CoefficientFactors.puncture (C : CoefficientFactors A n N) (r : ev p z D.full.poly = 0)
    {M} (m : Meridian C.center.toArithmeticSystem a M)
    (e : Over D.out p (fun t => z + q t) a) :
    IsUnit (M.val - 1) := by
  obtain ⟨B,Q,hB,hQ,rfl⟩ :=
    meridian_split (V := C.first.toArithmeticSystem) (W := C.second.toArithmeticSystem) m
  by_cases h : ev p z H.F = 0
  · exact nonresonance (meridian_rational hB) C.two C.large (pole_power C e h hQ)
  · have hz : z ≠ 0 := by rintro rfl; exact D.zero p r
    obtain ⟨x,hx⟩ := finite_limit A e hz h
    exact nonresonance_one (ordinary_pass (pass A.main) C.good hB hx).1 (finite_unit C e r h hQ)
