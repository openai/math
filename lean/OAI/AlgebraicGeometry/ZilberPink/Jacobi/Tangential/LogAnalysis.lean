module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Coinvariant.Unipotent
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Tangential.Descent
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.LogExtension
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.DiskDescent

/-!
# One-variable logarithmic analysis
Uses `HodgeMetric` (and through it Coefficients) for regular singularities.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Groups Matrix Set Filter _root_.Topology

variable {n : Type} [Fintype n] [DecidableEq n]

namespace Stream
open PurePeriod
local notation "M" => Matrix n n ℂ
variable {U : Stream n}

open scoped Matrix.Norms.Elementwise in
private def ew (G : ℂ → M) (x : ℂ) := AnalyticAt ℂ G x

omit [DecidableEq n] in
open scoped Matrix.Norms.Elementwise in
private lemma ewd {G : ℂ → M} {x} :
    ew G x ↔ ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ G z :=
  Complex.analyticAt_iff_eventually_differentiableAt

open scoped Matrix.Norms.Operator

private lemma ewa {G : ℂ → M} {x} : ew G x ↔ AnalyticAt ℂ G x :=
  ewd.trans Complex.analyticAt_iff_eventually_differentiableAt.symm

lemma high_eq : high = comap e (𝓝 0) := by
  apply le_antisymm (high_e.mono_right nhdsWithin_le_nhds).le_comap
  have q : Tendsto e (comap e (𝓝 0)) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_comap,.of_forall e_ne⟩
  apply Tendsto.le_comap
  refine ((tendsto_comap.comp (high_slit false)).comp q).congr (fun z => ?_)
  simp only [Function.comp_apply]
  rw [im_slit false (e_ne z), norm_e, Real.log_exp, neg_neg,
    inv_mul_cancel_left₀ (by positivity)]

structure Seal (U : Stream n) (P : ℂ → M) (G : ℂ → M) : Prop where
  analytic : AnalyticAt ℂ G 0
  unit : IsUnit (G 0)
  on : ∀ᶠ z in high, P z = (U.f z).val * G (e z)

variable {P G : ℂ → Matrix n n ℂ}

lemma Seal.lim (h : U.Seal P G) :
    Tendsto (fun z => (U.f (-z)).val * P z) high (𝓝 (G 0)) := by
  refine (h.analytic.continuousAt.tendsto.comp (high_e.mono_right nhdsWithin_le_nhds)).congr' ?_
  filter_upwards [h.on] with z hz
  rw [hz,neg,← mul_assoc,Units.inv_mul,one_mul]
  rfl

theorem close (T : GL n ℚ)
    (T_eq : T.val.map (algebraMap ℚ ℂ) = (U.f 1).val)
    {A : ℂ → M} (a : AnalyticAt ℂ A 0) (nil : IsNilpotent (A 0))
    (p : ∀ᶠ z in high, IsUnit (P z) ∧ HasDerivAt P (P z * (tatePeriod • A (e z))) z)
    (t : ∀ᶠ z in high, P (z+1) = (U.f 1).val * P z) :
    ∃ G, U.Seal P G ∧ U.N * G 0 = tatePeriod • (G 0 * A 0) := by
  rw [← T_eq] at t
  rw [high_eq] at p t
  obtain ⟨_,_,G,an,u,r,h⟩ := HodgeMetric.logForm (ewa.mpr a) nil p T t
  have n : (nilLog T).map (algebraMap ℚ ℂ) = U.N := by
    rw [← nilLog_map]
    exact congrArg nilLog (Units.ext T_eq)
  rw [n] at r h
  refine ⟨G,⟨?_,u,?_⟩,r.symm⟩
  · exact ewa.mp an
  · simp_rw [high_eq,U.as_exp]
    exact h

lemma Seal.fill (h : U.Seal P G) {r : ℝ}
    (p : ∀ z, ‖e z‖ ≤ r → AnalyticAt ℂ P z ∧ IsUnit (P z) ∧ P (z+1) = (U.f 1).val * P z) :
    ∃ F : ℂ → GL n ℂ, (F 0).val = G 0 ∧
      (∀ z, ‖e z‖ ≤ r → P z = (U.f z).val * (F (e z)).val) ∧
      ∀ q, ‖q‖ < r → AnalyticAt ℂ (fun q => (F q).val) q := by
  classical
  let L z := if m : IsUnit (P z) then m.unit else 1
  have leaf z (m : IsUnit (P z)) : (L z).val = P z := by simp [L,m]
  have eq z (hz : ‖e z‖ ≤ r) := leaf z (p z hz).2.1
  refine (HodgeMetric.descend U.N (P:=L) (r:=r) ?_ ?_ (ewa.mpr h.analytic) h.unit ?_).imp ?_
  · intro z hz
    exact ewa.mpr ((p z hz.le).1.congr (by
      filter_upwards [analyticAt_e.continuousAt.norm.eventually (gt_mem_nhds hz)] with y m
      exact (eq _ (le_of_lt m)).symm))
  · intro z hz
    rw [eq z hz,eq _ (by rw [e_step]; exact hz),(p _ hz).2.2,U.as_exp,one_smul]
  · change ∀ᶠ z in comap e (𝓝 0), _
    rw [← high_eq]
    have u := h.analytic.continuousAt.eventually (Units.isOpen.mem_nhds h.unit)
    filter_upwards [h.on,(high_e.mono_right nhdsWithin_le_nhds).eventually u] with z hz ug
    have m : IsUnit (P z) := hz ▸ (U.f z).isUnit.mul ug
    rw [leaf z m,hz,U.as_exp]
    rfl
  · rintro F ⟨o,f,a⟩
    exact ⟨o,fun z hz => by rw [← eq z hz,U.as_exp]; exact f z hz,
      fun q m => ewa.mp (a q m)⟩

end Stream
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
