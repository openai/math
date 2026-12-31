module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Request
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.BlendBasic

/-!
# Two conventions: AE bounds; choice of vertical origin
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Request

open MeasureTheory
open scoped ENNReal

variable {p : ℕ} [Fact p.Prime] {N X I J : Type} [Finite X]
variable {R : Request p N X I J}

theorem agrees_ae [ProfileAPI] (h : R.Valid) {L : Type}
    {holds : Book N → Set L → Prop} {S : Spectrum p holds} {x : L → X} :
    R.Agrees S x ↔ (∀ j, Bits holds (R.a.atTime R.t (R.v j)) x) ∧
      ∀ i, ∀ᵐ q ∂Λ Plane, R.f i q ≤ S.profile R.a R.t x (R.r i) q := by
  refine ⟨fun g => ⟨g.records, fun i => Λ_ae_ne_zero.mono (g.bounds i)⟩,
    fun g => ⟨g.1, fun i q hq => ?_⟩⟩
  rw [← ExtendedTest.iSup_clip (R.f i) q]
  refine iSup_le fun n =>
    S.profile_glue (h.read i) (ExtendedTest.depth_clip (h.depth i) n) ?_ q hq
  filter_upwards [g.2 i] with z hz
  rw [ExtendedTest.ofReal_clip]
  exact le_trans (min_le_left ..) hz

/-- Raise vertical origin by u. -/
def translate (R : Request p N X I J) (u : ℝ) := {R with t := R.t + u}

lemma Valid.translate (h : R.Valid) (u : ℝ) : (R.translate u).Valid :=
  ⟨h.zero, h.read, h.depth⟩

variable (c : LocalScene p N) (u : ℝ)

lemma translate_recs (R : Request p N X I J) :
    c.D.vertState u (R.recs c) = (R.translate u).recs c := by
  rw [recs, OrderIso.map_iSup, recs]
  refine iSup_congr fun j => ?_
  rw [Scene.vert_record]
  congr 1
  simp [translate, higher, Apt.atTime, add_assoc, add_comm]

variable [Nontrivial N] [VerticalSystem] [TestAPI]

theorem traverse (h : R.Valid) :
    c.D.vertState u (R.exactObs c) = (R.translate u).exactObs c := by
  rw [exactObs, exactObs, map_sup, translate_recs, OrderIso.map_iSup]
  congr 1
  refine iSup_congr fun i => ?_
  rw [LocalScene.etest, OrderIso.map_iSup, LocalScene.etest]
  refine iSup_congr fun n => ?_
  rw [LocalScene.vert_test c (h.read i) (ExtendedTest.depth_clip (h.depth i) n)]
  rfl

lemma translate_rough (h : R.Valid) (T : Finset R.Snip) :
    c.D.vertState u (R.rough c T) = (R.translate u).rough c T := by
  erw [rough, rough, map_sup, translate_recs, map_finset_sup]
  congr 1
  exact Finset.sup_congr rfl fun z _ =>
    c.vert_test (h.read _) z.val.2.isDepth _ _ _

theorem Managed.translate (h : R.Managed) : (R.translate u).Managed := by
  refine ⟨h.toValid.translate _, fun ε he => ?_⟩
  obtain ⟨T, a⟩ := h.approx ε he
  refine ⟨T, fun d => ?_⟩
  rw [← traverse d u h.toValid, ← translate_rough d u h.toValid T, Scene.gap_vertState]
  exact a _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Request
