module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Precision.Exact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Space

/-!
# Closed subspaces at exponential precision
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal NNReal Topology

namespace BSD.P3.Precision
open Probe Probe.RAb Vol

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

variable {X Y : Ban 𝕜 P} [P.Saturated] (i : Index)

/-- The subgroup induced by a closed subspace. -/
def asSub (S : X.Space) : Subobject ((asFunctor i).obj X) :=
  imageSubobject ((asFunctor i).map S.ι)

instance (S : X.Space) : Mono ((asFunctor i).map S.ι) := by
  rw [asFunctor_map]
  exact mono_asMap i _ ⟨1, fun _ _ _ => by rw [one_mul]; exact le_rfl⟩

theorem asSub_real (S : X.Space) : asSub i S.real = asSub i S := rfl

open _root_.CategoryTheory.Subobject CategoryTheory.Subobject

theorem image_map_le {f : X ⟶ Y} {S : Y.Space} (h : Ban.range f ≤ S) :
    imageSubobject ((asFunctor i).map f) ≤ asSub i S := by
  rw [← S.lift_ι f h, Functor.map_comp, image_comp]
  exact push_le_image ..

theorem asSub_mono : Monotone (asSub (X := X) i) :=
  fun _ _ h => image_map_le i (by simpa)

theorem push_asSub_le (S : X.Space) (f : X ⟶ Y) :
    (asSub i S).push ((asFunctor i).map f) ≤ asSub i (S.push f) := by
  rw [asSub, ← image_comp, ← Functor.map_comp]
  exact image_map_le i le_rfl

theorem asSub_pull_le (T : Y.Space) (f : X ⟶ Y) :
    asSub i (T.pull f) ≤ (asSub i T).pull ((asFunctor i).map f) :=
  push_le_iff_le_pull.mp ((push_asSub_le ..).trans (asSub_mono i (T.push_pull_le f)))

@[simp] theorem asSub_bot : asSub i (⊥ : X.Space) = ⊥ := by
  have e : (⊥ : X.Space).ι = 0 := Ban.range_eq_bot_iff.mp (by simp)
  rw [asSub, image_eq_bot_iff, e, Functor.map_zero]

@[simp] theorem asSub_top : asSub i (⊤ : X.Space) = ⊤ := by
  have h := image_map_le i (f := 𝟙 X) le_top
  rw [(asFunctor i).map_id, (image_eq_top_iff (f := 𝟙 ((asFunctor i).obj X))).mpr inferInstance] at h
  exact top_unique h

theorem asSub_ker_le (f : X ⟶ Y) :
    asSub i (Ban.ker f) ≤ kernelSubobject ((asFunctor i).map f) := by
  simpa [pull_bot] using asSub_pull_le i ⊥ f

end BSD.P3.Precision

end OAI.NumberTheory.BirchSwinnertonDyer
