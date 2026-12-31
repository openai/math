module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeTrial
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet

-- internal

/-!
# Recentering comparisons by periods
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Extensions

open Set

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {L : ℝ} {k : ℕ∞}

-- Alias; new code can use `exists_cv_mod`.

lemma cv_echo (t : ℋ ℝ) (hL : 0 < L) :
    ∃ (n : ℋ ℤ) (a : ℝ), Cv (t-n*L) a :=
  exists_cv_mod t hL

section

variable {f : X 4 → F}

lemma Periodic.on_pds (hp : Periodic f L) (w : List (Fin 4)) : Periodic (pds w f) L :=
  Function.Periodic.pds hp w

lemma Periodic.on_CAt (hp : Periodic f L) {x y : X 4} (hx : CAt k f x)
    (h : y = x + X.cons L 0) : CAt k f y := by
  have hx' : CAt k f (y - X.cons L 0) := by rwa [h, add_sub_cancel_right]
  have hr : CAt k (fun z => f (z - X.cons L 0)) y :=
    hx'.comp y (contDiffAt_id.sub contDiffAt_const)
  rwa [funext (Function.Periodic.sub_eq hp)] at hr

end

variable {A B : ℋ ℝ}

/-- Recenter by a period. -/
lemma recenter_jet {f : ℋ (X 4 → F)} (hp : Ev (Periodic f B))
    {f₀ : X 4 → F} {x₀ : X 4} {t : ℋ ℝ} {x : ℋ (X 3)}
    (h : CvJet k f (X.cons (t-B) x) f₀ x₀) :
    CvJet k f (X.cons t x) f₀ x₀ := /-impl-/
  (CvJet.periodic_iff hp (by evt []; rw [← X.cons_add, sub_add_cancel, add_zero])).mp h

lemma HorCmp.recenter {h : ℋ Horizon} {h₀ : Horizon} (hh : HorCmp k h A h₀)
    (hp : Ev (Periodic h (B-A))) : HorCmp k h B h₀ := by
  intro t t₀ x x₀ ht hx hne
  apply recenter_jet hp
  exact hh (ht.congr_ev (by evt []; abel)) hx hne

namespace CertCmp
variable {f : ℋ (X 4 → ℝ)} {f₀ : X 4 → ℝ}

lemma recenter (hf : CertCmp k f A f₀) (hp : Ev (Periodic f (B-A))) : CertCmp k f B f₀ := by
  intro t t₀ x x₀ ht hx hm
  apply recenter_jet hp
  exact hf (ht.congr_ev (by evt []; abel)) hx hm

lemma lower (hf : CertCmp k f A f₀) {j : ℕ∞} (hle : j ≤ k) : CertCmp j f A f₀ :=
  fun ht hx hm => (hf ht hx hm).lower hle

lemma constant (hf : COn k f₀ (tube 1)) : CertCmp k f₀ 0 f₀ := by
  intro t t₀ x x₀ ht hx hm
  have h : Cv t t₀ := ht.congr_ev (by evt []; rw [sub_zero])
  exact CvJet.fixed (hf _ (tube_mem_cons.mpr (hx.mem_closed (ball_compact 1).isClosed hm)))
    (Filter.Tendsto.xcons h hx)

end CertCmp

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
