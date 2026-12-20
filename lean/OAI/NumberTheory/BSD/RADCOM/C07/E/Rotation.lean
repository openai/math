module

public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Defs
public import OAI.NumberTheory.BSD.RADCOM.C04.Eval.Base
public import OAI.NumberTheory.BSD.RADCOM.ST.Trace
import OAI.NumberTheory.BSD.RADCOM.ST.RotationFacts

/-!
# Transport of rotations along strong maps
-/

@[expose] public section

open MeasureTheory

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

variable [EvalTheory] {W V : Coh} [W.Here] [V.Here] {P : GoodSet} {G : QGroup}

namespace Rotation

variable (R : Rotation (W.evalBase P) G) (f : W.Strong V) [f.Here]

/-- Extend a rotation system by contracting evaluations. -/
def push : Rotation (V.evalBase P) G where
  h p ω := R.h p (f.eval (some p.val) ω)
  measurable p := (R.measurable p).comp (f.measurable_eval _)

@[simp] lemma push_h (p ω) : (R.push f).h p ω = R.h p (f.eval (some p.val) ω) := rfl

lemma Trace.push {R : Rotation (W.evalBase P) G} {a} (h : R.Trace a)
    (f : W.Strong V) [f.Here] : (R.push f).Trace a :=
  fun p ω => h p (f.eval _ ω)

end Rotation

namespace Coh.Map
variable (F : W.Map V) [F.Here]

/-- Restrict site (prime, evaluation). -/
def site (i : (V.evalBase P).Site) : (W.evalBase P).Site :=
  ⟨i.1, F.eval _ i.2⟩

theorem measurable_site : Measurable (F.site (P := P)) :=
  (V.evalBase P).measurable_iff.mpr fun p =>
    ((W.evalBase P).measurableEmbedding_mk p).measurable.comp (F.measurable_eval _)

theorem map_site : (V.evalBase P).β.map F.site = (W.evalBase P).β := by
  ext s hs
  rw [Measure.map_apply F.measurable_site hs, EvalBase.β_apply, EvalBase.β_apply]
  refine tsum_congr fun p => congrArg (_ * ·) ?_
  let t := Sigma.mk p ⁻¹' s
  have ht : MeasurableSet t := (W.evalBase P).measurableSet_iff.mp hs p
  exact (Measure.map_apply (F.measurable_eval (some p.val)) ht).symm.trans
    (congrArg (fun μ => μ t) (F.map_eval _))

theorem measurePreserving_site :
    MeasurePreserving F.site (V.evalBase P).β (W.evalBase P).β :=
  ⟨F.measurable_site, F.map_site⟩

end Coh.Map

namespace Rotation
variable (R : Rotation (W.evalBase P) G) (f : W.Strong V) [f.Here]

lemma push_α (i) : (R.push f).α i = R.α (f.site i) := rfl
lemma push_θ (n i) : (R.push f).θ n i = R.θ n (f.site i) := rfl

lemma push_window : (R.push f).window = R.window := by
  funext n
  unfold window
  rw [← f.map_site, Measure.map_map (R.measurable_θ n) f.measurable_site]; rfl

lemma push_haar : (R.push f).Haar ↔ R.Haar := by
  rw [Haar, Haar, push_window]

lemma Haar.push {R : Rotation (W.evalBase P) G} (h : R.Haar)
    (f : W.Strong V) [f.Here] : (R.push f).Haar :=
  (R.push_haar f).mpr h

end Rotation
end OAI.NumberTheory.BSD.RADCOM
