module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Render.Watt
public import OAI.NumberTheory.Langlands.BlochKato.SR.Decal
import OAI.NumberTheory.Langlands.BlochKato.SR.Output
import OAI.NumberTheory.Langlands.BlochKato.SR.Stride
import OAI.NumberTheory.Langlands.Surplus
import OAI.NumberTheory.Langlands.BlochKato.AssaySplit
import OAI.NumberTheory.Langlands.BlochKato.Family.WorksBasic

/-!
# Seated words
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab _root_.Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

namespace Screen

variable {Y Z : Lab finiteKit} {o : Bool} {i : T.I}
  (q : (T.view o i).remote.Refs Y) (b : Bool)

theorem held_dom :
    ((T.held o i q).side b).dom = (((T.view o i).free Y).side b).dom := by
  cases b <;> rfl

namespace Running
variable (h : T.Running)
include h

theorem held_join {x y}
    (hx : x ∈ ((T.held o i q).side b).dom)
    (hy : y ∈ (((T.view o i).free Z).side b).dom) :
    (T.held o i ((T.view o i).remote.tens (A' := Z) q 0)).side b (x ⊗ₑ y) =
      (T.held o i q).side b x + ((T.view o i).free Z).side b y := by
  rw [held_dom] at hx
  rw [held_side,held_side]
  have w := (h.sound o i).remote_only b
  simpa only [w.aug_nil] using! w.aug_tens (q b) 0 hx hy

-- As in Assay.AssayMove.
theorem side_slope (o) (a : T.R) (Q) :
    ∀ᶠ i in T.U.f, ∀ b, (((T.view o i).free _).side b).SlopeLe (T.chart i a Q) (T.dust i) := by
  filter_upwards [h.slope o a Q] with i s
  have z := DegreePair.slopeLe_of_mix zero_lt_one zero_lt_one
    (((h.sound o i).free.reserve _).ray zero_lt_one zero_lt_one) s
  simp only [mul_zero,sub_zero,Real.sqrt_sq s.nonneg,div_one] at z
  exact fun | false => z.1 | true => z.2

theorem side_tiny (o b) (a : T.R) (Q) :
    Tendsto (fun i => ((T.view o i).free _).side b (T.chart i a Q)) T.U.f (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (h.dust_tiny a Q)
  filter_upwards [h.side_slope o a Q] with i s
  have w := ((h.sound o i).remote_only b).law
  rw [← Grades.side_obj,Real.norm_of_nonpos (w.nonpos (s b).mem),
    ← zero_sub,← w.zero (markers B (T.k i) a).lab]
  exact (s b).le (w.zero_mem _)

end Running
end Screen

namespace Render
variable {r : Render a} (h : r.A.Good) (v : r.q.Valid)
include h v

theorem score_val (i b x) :
    (r.score i).side b x = (T.held r.o i (r.plan i).rig).side b x + (r.decal i).fire b x :=
  (decal_ok h v i).obj _ b x

theorem printed : ∀ᶠ i in T.U.f, r.Printed i := by
  filter_upwards [h.toRunning.side_slope r.o r.kit (r.cov 0)] with i s
  refine ⟨fun b => r.tune_cont h.beat v b i, fun b x => ?_, fun b x hx => ?_⟩
  · unfold score prev Screen.keep
    rw [Engine.obj_side_dom,Screen.held_dom]
    exact (((h.sound r.o i).remote_only b).adds.dom x (r.arrayZero i)).trans
      (and_iff_left (s b).mem)
  · rw [score_val h v, engage, atFire h v, tune, ← add_assoc _ (r.padFee b i)]
    exact congrArg₂ _ (h.toRunning.held_join (T.house i r.o a) b hx (s b).mem) rfl

end Render
end OAI.NumberTheory.Langlands.BlochKato.SR
