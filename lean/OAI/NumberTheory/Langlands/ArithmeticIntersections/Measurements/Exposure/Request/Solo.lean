module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Request
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics

/-!
# A single ordinary request
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure

namespace Request

open Page
open scoped ENNReal

variable {p : ℕ} [Fact p.Prime] {N X : Type} [Finite X]

def solo (a : Apt N) (t : ℝ) (r : Reading p X) (f : Plane → ℝ) :
    Request p N X Unit Unit :=
  ⟨a,t,fun _ => 0,fun _ => r,fun _ q => ENNReal.ofReal (f q)⟩

variable (a : Apt N) (t : ℝ) {r : Reading p X} {f : Plane → ℝ}

theorem valid_solo (hr : r.Valid) (hf : IsDepth f) : (solo a t r f).Valid :=
  ⟨⟨(),rfl⟩,fun _ => hr, fun _ => ExtendedTest.ofReal_lsc.mpr hf⟩

theorem agrees_solo {L : Type} {holds : Book N → Set L → Prop} (S : Spectrum p holds)
    (x : L → X) :
    (solo a t r f).Agrees S x ↔ S.Accepts a t x r f := by
  have e : a.atTime t 0 = (0,t) := by simp [Apt.atTime]
  constructor
  · intro h
    exact ⟨e ▸ h.records (),h.bounds ()⟩
  · intro h
    exact ⟨fun _ => e.symm ▸ h.1,fun _ => h.2⟩

variable [Nontrivial N] [VerticalSystem] [TestAPI]

theorem exact_solo (hr : r.Valid) (hf : IsDepth f) (c : LocalScene p N) :
    (solo a t r f).exactObs c = c.test a t r f := by
  obtain _|_ := isEmpty_or_nonempty X
  · exact Subsingleton.elim ..
  apply eq_of_forall_ge_iff
  intro s
  rw [← ((solo a t r f).exactObs c).pull_id, exact_le _ (valid_solo _ _ hr hf),
    agrees_solo, LocalScene.test_le_iff_id _ hr hf]

theorem managed_patch (hr : r.Valid) (d : Patch) :
    (solo a t r d.depth).Managed := by
  let R := solo a t r d.depth
  let z : R.Snip := ⟨((),d), le_rfl⟩
  refine ⟨valid_solo _ _ hr d.isDepth,fun _ _ => ⟨{z}, fun c => ?_⟩⟩
  rw [exact_solo a t hr d.isDepth]
  refine le_trans (State.gap_eq_zero.mpr ?_).le zero_le
  unfold rough
  rw [Finset.sup_singleton]
  exact le_sup_right

end Request
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure
