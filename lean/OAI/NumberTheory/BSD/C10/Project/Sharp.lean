module
public import OAI.NumberTheory.BSD.C10.Stage.Rank
public import OAI.NumberTheory.BSD.C10.Query.W
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

set_option autoImplicit false

@[expose] public section
noncomputable section
open Filter Topology Set MeasureTheory
open scoped Matrix Quaternion Matrix.Norms.Frobenius RealInnerProductSpace
open OAI.NumberTheory.ShaFiniteness Stage Transport OAI.NumberTheory.HeckeWeil.AR
open scoped Transport.External

namespace OAI.NumberTheory.BSD.C10.XStage

variable {I : Idx} {Ω : Sample} {e : Engine} {E F : e.P.External}

/-- Stage rank has derivative d in all positive directions. For any
probe we have an integrable lift-bound averaging to exactly d tested
at the probe. Lift-bounds are jointly lower semicontinuous in sample
and probe. -/
structure Sharp (s : XStage I Ω) (V : Formula e s.cfg E) (d : QHerm I) : Prop where
  deriv {Z : QHerm I} (hZ : 0 ≤ Z) :
    HasDerivWithinAt (fun t : ℝ => s.rho (t • Z) V) ⟪d,Z⟫ (Ici 0) 0
  lift : ∃ σ : Ω → QCol I → ℝ, LowerSemicontinuous (Function.uncurry σ) ∧
    (∀ u, Integrable (fun x => σ x u) Ω.law) ∧
    (∀ u, Ω.mean (fun x => σ x u) = d.eval u) ∧
    ∀ x u, s.p.HasLift (s.X x) (s.B * u) V (σ x u)

namespace Sharp

variable {s : XStage I Ω} {V : Formula e s.cfg E} {d : QHerm I}

theorem cyl (h : s.Sharp V d) (F : e.P.External) :
    s.Sharp (V.cyl F) (F.lim.vol • d) where
  deriv hZ := by
    simp only [rho_cyl, real_inner_smul_left]
    rw [mul_comm F.lim.vol]
    exact (h.deriv hZ).mul_const _
  lift := by
    obtain ⟨σ,hc,hi,hm,hl⟩ := h.lift
    refine ⟨fun x u => σ x u * F.lim.vol, ?_, fun u => (hi u).mul_const _, ?_,
      fun x u => (hl x u).cyl F⟩
    · exact (continuous_id'.mul_const F.lim.vol).comp_lowerSemicontinuous hc
        (fun _ _ e => mul_le_mul_of_nonneg_right e F.lim.vol_nonneg)
    · intro u
      rw [Sample.mean_mul_const, hm, QHerm.eval_smul, mul_comm]

theorem iso (h : s.Sharp V d) (f : E ≅ₓ F) :
    s.Sharp (V.map f.hom) d where
  deriv hZ := by simpa only [rho_iso] using h.deriv hZ
  lift := by
    obtain ⟨σ,hc,hi,hm,hl⟩ := h.lift
    exact ⟨σ,hc,hi,hm, fun x u => (hl x u).iso f⟩

theorem unique_d (h : s.Sharp V d) {d' : QHerm I}
    (hd' : ∀ {Z : QHerm I}, 0 ≤ Z →
      HasDerivWithinAt (fun t : ℝ => s.rho (t • Z) V) ⟪d',Z⟫ (Ici 0) 0) :
    d = d' := by
  refine QHerm.ext_eval fun u => ?_
  rw [← QHerm.inner_rankOne, ← QHerm.inner_rankOne,
    ← (h.deriv (QHerm.rankOne_nonneg u)).derivWithin (uniqueDiffWithinAt_Ici _),
    ← (hd' (QHerm.rankOne_nonneg u)).derivWithin (uniqueDiffWithinAt_Ici _)]

theorem unique (h : s.Sharp V d) {d' : QHerm I} (h' : s.Sharp V d') :
    d = d' :=
  h.unique_d h'.deriv

theorem cyl_of_vol (h : s.Sharp V d) (F : e.P.External)
    {r : ℝ} (hv : (E ⊗ₓ F).lim.vol = E.lim.vol * r) :
    s.Sharp (V.cyl F) (r • d) := by
  rw [← (h.cyl F).unique_d (d' := r • d) ?_]
  · exact h.cyl F
  intro Z hZ
  simp only [rho_cyl, real_inner_smul_left]
  rw [mul_comm r]
  convert! (h.deriv hZ).mul_const r using 1
  funext t
  rw [External.tens_lim, TensorVol.vol_tens] at hv
  rcases mul_eq_mul_left_iff.mp hv with hF | he
  · rw [hF]
  · rw [show s.rho _ V = 0 from le_antisymm ((s.rho_le _ V).trans_eq he)
      (s.rho_nonneg ..), zero_mul, zero_mul]

end Sharp
end OAI.NumberTheory.BSD.C10.XStage
