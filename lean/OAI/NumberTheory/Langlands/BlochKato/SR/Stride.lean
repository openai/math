module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Beat
import OAI.NumberTheory.Langlands.BlochKato.SR.PressureInk
import OAI.NumberTheory.Langlands.BlochKato.SR.Sizes
import OAI.NumberTheory.Langlands.BlochKato.Value
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Sharp strides of ordinary slots
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab _root_.Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

open TimeGroup

variable {Y : Lab finiteKit} {i : T.I} {σ : ℝ} {t : T.Label i → Tone Y}

namespace Venue.Good

variable {A : Venue T} (h : A.Good) (o : Bool) (g : ∀ l, (t l).Good)
include h g

theorem int_axis (x) : Integrable
    (fun z => ((T.view o i).axis false A.p).J x (t (T.mark i z)) z)
    (phaseMeasure (T.Gr i) A.p) := by
  have hv := B.C.axisInk_valid S (T.k i) false A.p t h.good g
  have he := B.C.axisInk_axis S (T.k i) false A.p t h.good
  refine (Engine.axis_integrable ((h.sound o i).toCoreLaw.axis false A.p) hv x).congr
    (Eventually.of_forall (fun z => ?_))
  rw [Engine.Jaxis,he]

theorem axis_speed (s : ∀ l, dist ((t l).state (T.E i).X) 0 ≤ σ) :
    BoundSpeed (A.axis o i t) σ := by
  intro x y
  have p : 0 < A.s.P := h.prime.symm ▸ logPrime_pos _
  rw [Venue.axis, Venue.axis, ← sub_div, abs_div, abs_of_pos p, div_le_iff₀ p,
    ← integral_sub (h.int_axis o g x) (h.int_axis o g y), ← Real.norm_eq_abs]
  have : σ * dist x y * A.s.P =
      ∫ _ : Phase (T.Gr i) A.p, dist x y * σ ∂phaseMeasure (T.Gr i) A.p := by
    rw [integral_const, phaseMeasure_real_univ, h.prime, smul_eq_mul]; ring
  rw [this]
  refine norm_integral_le_of_norm_le (integrable_const _) ?_
  filter_upwards [((h.sound o i).toCoreLaw.axis false A.p).lip x y] with z hz
  exact (hz _ (g _)).trans (mul_le_mul_of_nonneg_left (s _) dist_nonneg)

end Venue.Good


namespace Screen.Running

open Analysis.Langlands

variable (h : T.Running) (o b : Bool) {f : Age B.C.base.G} (p : 0 ≤ f)
    (sh : Surface.Short f) (g : ∀ l, (t l).Good)
include h p sh g

theorem int_rel (x) : Integrable
    (fun z => (if b then Age.u z else 1) *
      (T.view o i).rel.J x (f (T.blur i z) • t (T.record i z)) z)
    (kappa (T.Gr i)) := by
  have hv := T.ink_valid i p sh g
  refine (Engine.rel_integrable (h.sound o i).toCoreLaw.rel hv x b).congr
    (Eventually.of_forall (fun z => ?_))
  simp only [Engine.Jrel,Screen.ink_rel]

theorem rel_speed (s : ∀ l, dist ((t l).state (T.E i).X) 0 ≤ σ) :
    BoundSpeed (T.relative o i b f t) (bill b f * σ) := by
  intro x y
  rw [relative, relative, ← integral_sub (h.int_rel o b p sh g x) (h.int_rel o b p sh g y),
    ← Real.norm_eq_abs]
  let w (z : TimeGroup (T.Gr i)) := if b then Age.u z else 1
  have pw z : 0 ≤ w z := by cases b; exact zero_le_one; exact (Age.u_pos z).le
  let u z := w z * T.pull i f z
  have iu : Integrable u (kappa (T.Gr i)) := by
    cases b
    · simpa [u,w] using (T.pull i f).integrable
    · exact Age.integrable_u _
  have eq : (∫ z, u z ∂kappa (T.Gr i)) = bill b f := by
    cases b
    · simp only [u,w,Bool.false_eq_true,↓reduceIte,one_mul]
      exact Age.H_pull (hq := B.C.tr_surjective _) ..
    · exact Age.V_pull (hq := B.C.tr_surjective _) ..
  rw [← eq, ← integral_mul_const, ← integral_mul_const]
  have : IsCone (T.view o i).X := (h.sound o i).cone
  refine norm_integral_le_of_norm_le ((iu.mul_const _).mul_const _) ?_
  filter_upwards [(h.sound o i).toCoreLaw.rel.lip x y] with z hz
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (pw z)]
  have fp : 0 ≤ f (T.blur i z) := p _
  refine ((mul_le_mul_of_nonneg_left (hz _ ((g _).smul fp)) (pw z))).trans ?_
  rw [Tone.state_smul _ (g _) fp, dist_dilate_zero _ fp]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (s _) fp) dist_nonneg) (pw z)).trans_eq ?_
  change w z * (dist x y * (T.pull i f z * σ)) = w z * T.pull i f z * σ * dist x y
  ring

end Screen.Running

theorem Venue.Good.beat {A : Venue T} (h : A.Good) : A.Beat where
  horiz o _ _ g i := h.axis_speed o (g.good i) (g.speed i)
  rel o b _ _ _ p sh g i := h.toRunning.rel_speed o b p sh (g.good i) (g.speed i)
  gauges {a} o r i x y := by
    dsimp only [stakeJ]
    rw [← sub_div, abs_div, abs_of_pos A.s.dpos, div_le_iff₀ A.s.dpos, one_mul, mul_comm]
    have g := h.stake_limited (a := a) o
    refine (h.axis_speed o (g.good i) (g.speed i) _ _).trans_eq ?_
    exact congrArg _ (dist_tens_tens_right ..)

end OAI.NumberTheory.Langlands.BlochKato.SR
