module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HasLead
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.TwistSpec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Twist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TwistAPI

/-!
# Central values of uncompleted L-functions in shifted notation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open BSDSpec.Abelian

/-- Holomorphic and value at center. No condition on zeros. -/
def HasCenter (F : ℂ → ℂ) (x : ℂ) : Prop :=
  ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f {z | 0 < z.re ∨ z = 0} ∧
    (∀ z : ℂ, 1/2 < z.re → f z = F z) ∧ f 0 = x

namespace HasCenter

variable {F G : ℂ → ℂ} {x y : ℂ}

theorem unique (h : HasCenter F x) (k : HasCenter F y) : x = y := by
  obtain ⟨f,hf,e,rfl⟩ := h
  obtain ⟨g,hg,e',rfl⟩ := k
  exact HasLead.eqOn_continuation hf hg (fun z hz => (e z hz).trans (e' z hz).symm)
    (.inr rfl)

theorem mul (h : HasCenter F x) (k : HasCenter G y) :
    HasCenter (fun z => F z * G z) (x*y) := by
  obtain ⟨f,hf,e,rfl⟩ := h
  obtain ⟨g,hg,e',rfl⟩ := k
  exact ⟨_, hf.mul hg, fun z hz => congrArg₂ (· * ·) (e z hz) (e' z hz), rfl⟩

theorem prod {ι : Type*} {F : ι → ℂ → ℂ} {x : ι → ℂ}
    (s : Finset ι) (h : ∀ i ∈ s, HasCenter (F i) (x i)) :
    HasCenter (fun z => ∏ i ∈ s, F i z) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨_, fun _ _ => analyticAt_const, fun _ _ => rfl, rfl⟩
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h _ (by simp)).mul (ih (fun j hj => h j (by simp [hj])))

theorem of_lead {n : ℕ} (h : HasLead F n x) :
    HasCenter F (if n = 0 then x else 0) := by
  obtain ⟨u,hu,e,rfl⟩ := h
  refine ⟨fun z => z^n * u z, fun z hz =>
    (analyticAt_id.pow n).mul (hu z hz).1, fun z hz => ?_, ?_⟩
  · simpa using (e z hz).symm
  · by_cases hn : n = 0 <;> simp [hn]

end HasCenter

variable {K : Type} [Field K] [NumberField K] [Places K]
  {A : AV K} {χ : Galois K →* ℂ}

theorem AV.isTwistValue_iff (ho : IsOpen (SetLike.coe (twistLine χ).ker)) (x : ℂ) :
    A.spec.IsTwistValue χ x ↔ HasCenter (A.twistEuler 1 (twistLine χ)).L x := by
  constructor
  · rintro ⟨D, hD, -, f, hf, e, rfl⟩
    obtain rfl := (P7.isTwist_iff A _ ho _).mp hD
    refine ⟨fun z => f (z+1), fun z hz => (hf _ (by simpa using hz)).comp
      (analyticAt_id.add analyticAt_const), fun z hz => ?_, by simp⟩
    dsimp only
    rw [e _ (by simp; linarith), L_ofCovariant, add_sub_cancel_right]
  · rintro ⟨f, hf, e, rfl⟩
    refine ⟨_, (P7.isTwist_iff A _ ho _).mpr rfl,
      converges_ofCovariant _ (A.twistEuler_good .one ho),
      fun s => f (s-1), fun s hs => (hf _ (by simpa [sub_eq_zero] using hs)).comp
        (analyticAt_id.sub analyticAt_const), fun s hs => ?_, by simp⟩
    rw [L_ofCovariant]
    exact e _ (by simp; linarith)

theorem AV.twistOk_of_center (ho : IsOpen (SetLike.coe (twistLine χ).ker))
    {x : ℂ} (h : HasCenter (A.twistEuler 1 (twistLine χ)).L x) :
    A.spec.TwistOk χ ∧ A.spec.twistValue χ = x := by
  have hv : HasCenter _ (A.spec.twistValue χ) :=
    (isTwistValue_iff ho _).mp <| Classical.epsilon_spec
      ⟨_, (isTwistValue_iff ho _).mpr h⟩
  refine ⟨⟨ho,A.spec_isAV.eulerOk,?_,fun y => ?_⟩, hv.unique h⟩
  · simp_rw [P7.isTwist_iff A _ ho]
    exact existsUnique_eq
  · rw [isTwistValue_iff ho]
    exact ⟨fun hy => hy.unique hv, fun e => e.symm ▸ hv⟩

theorem AV.center_of_twistOk (h : A.spec.TwistOk χ) :
    HasCenter (A.twistEuler 1 (twistLine χ)).L (A.spec.twistValue χ) :=
  (isTwistValue_iff h.openKer _).mp ((h.value_iff _).mpr rfl)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
