module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinBase
public import Mathlib.Algebra.Ring.Periodic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewBlurPower -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

-- internal

/-!
# Common smoothing of the approximate backgrounds

A final local smoothing to obtain literally smooth representatives,
changing by negligible amounts. Using the same operation throughout
preserves exact agreements away from interfaces. On metrics we narrow
the cone at the same time by adding a tiny positive form.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Dominance

/-- Size of the narrowing. -/
@[expose] def narrowSize [Epoch] : ℋ ℝ := Real.exp (-K.val)

@[expose] def glossRad [Epoch] : ℋ ℝ := narrowSize ^ 2

/-- Local smoothing within radius `glossRad`. -/
def gloss [Epoch] [Cur] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (X 4 → E) → X 4 → E := /-impl-/
  K.blur .omni (glossRad / 2)

/-- Local smoothing with cone narrowing. -/
@[expose] def narrow [Epoch] [Cur] (g : ER.TenF) : ER.TenF :=
  fun x => gloss g x + narrowSize • ER.pack (Mat.one 4)

variable [Epoch] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The cone-narrowing is smaller than every power. -/
theorem narrowSize_negl : K.Negl narrowSize := /-impl-/ by
  intro b c _
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-c) 1 zero_lt_one
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1
    (h.eventually (ge_mem_nhds zero_lt_one))
  evt [K.large a] with hK
  have ht := ha K.val hK
  rw [neg_one_mul, Real.rpow_neg K.pos.le] at ht
  rwa [narrowSize, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← mul_one (K.val ^ c), ← inv_mul_le_iff₀ (Real.rpow_pos_of_pos K.pos c)]

theorem glossRad_negl : K.Negl glossRad := /-impl-/ by
  unfold glossRad
  dominance only [narrowSize_negl]

open Topology

-- begin internal

private def tiny : ℋ ℝ := glossRad / 2

private theorem size_pos [Cur] : 0 < narrowSize := Real.exp_pos _

private theorem tiny_pos [Cur] : 0 < tiny :=
  half_pos (sq_pos_of_pos size_pos)

private theorem tiny_ev : Ev (0 < tiny) := Ev.all tiny_pos

-- end internal

theorem gloss_local [Cur] {f g : X 4 → E} {x : X 4}
    (h : Set.EqOn f g (Metric.ball x glossRad)) :
    gloss f =ᶠ[𝓝 x] gloss g := /-impl-/ by
  apply K.blur_eventuallyEq BlurWindow.omni_valid tiny_pos
  rw [BlurWindow.omni_reads tiny_pos.le]
  exact h.mono (Metric.closedBall_subset_ball (half_lt_self
    (sq_pos_of_pos size_pos)))

theorem gloss_periodic [Cur] {f : X 4 → E} {q : X 4}
    (h : Function.Periodic f q) :
    Function.Periodic (gloss f) q := /-impl-/
  K.blur_periodic .omni tiny h

-- begin internal

open BlurWindow

private theorem tiny_bound {x y : ℋ (X 4)} (hy : Ev (y ∈ omni.reach tiny x)) :
    K.g.Dom (y - x) (narrowSize ^ 2) := by
  have h : Ev (‖y - x‖ ≤ tiny) := by
    evt [hy]
    rwa [omni_reach tiny_pos.le, Metric.mem_closedBall, dist_eq_norm] at hy
  unfold tiny glossRad at h
  dominance only [h]

private theorem tiny_negl {x y : ℋ (X 4)} (hy : Ev (y ∈ omni.reach tiny x)) :
    K.Negl (y - x) := by
  dominance only [tiny_bound hy, narrowSize_negl]

private theorem on_reads {x : ℋ (X 4)} {p : ℋ (X 4 → Prop)}
    (h : ∀ y : ℋ (X 4), K.Negl (y - x) → Ev (p y)) :
    Ev (∀ y ∈ omni.reads tiny x, p y) := by
  rw [Ev.forall_iff]
  exact fun y => Ev.imp_iff.mpr fun hy =>
    h y (tiny_negl (hy.mono fun h => reads_reach h))

-- end internal

theorem gloss_smooth [CompleteSpace E] {f : ℋ (X 4 → E)} {x : ℋ (X 4)}
    (h : ∀ y : ℋ (X 4), K.Negl (y - x) → Ev (ContinuousAt f y)) :
    Ev (CAt ⊤ (gloss f) x) := /-impl-/ by
  evt [on_reads (p := ContinuousAt f) h] with hf
  exact K.blur_cAt omni_valid tiny_pos fun y hy => (hf y hy).continuousWithinAt

-- begin internal

/-- Bound relative even to the narrow size. The oscillation of the input
across the read patch gains width (squared size), while convolution itself
loses only subpowers. -/
private theorem gloss_strong [CompleteSpace E] {f : ℋ (X 4 → E)} {x : ℋ (X 4)}
    (w : List (Fin 4))
    (h : ∀ y : ℋ (X 4), K.Negl (y - x) →
      Ev (CAt (w.length + 1) f y) ∧
        ∀ i, K.Modt (pds (i :: w) f y))
    (a : ℝ) :
    K.g.Dom (pds w (gloss f) x - pds w f x) (narrowSize * K.val ^ a) := by
  have hc : Ev (∀ y ∈ omni.reads tiny x, CAt (w.length + 1) f y) :=
    on_reads fun y hy => (h y hy).1
  have hcont : Ev (ContinuousOn (pds w f) (omni.reads tiny x)) := by
    evt [hc]
    exact fun y hy => ((hc y hy).pds w (l := 1)
      (add_comm .. |>.le)).continuousAt.continuousWithinAt
  let u : ℋ (X 4 → E) := fun y => pds w f y - pds w f x
  have hcu : Ev (ContinuousOn u (omni.reads tiny x)) :=
    hcont.mono fun hc' => hc'.sub continuousOn_const
  have hb (y : ℋ (X 4)) (hy : Ev (y ∈ omni.reads tiny x)) :
      K.g.Dom (u y) (narrowSize * K.val ^ a) := by
    apply Gauge.dom_segment_coord (f := pds w f)
    intro z hz
    obtain ⟨hzc, hzm⟩ := h z (tiny_negl (by evt [hy, hz]; exact ⟨y, hy, hz⟩))
    refine ⟨?_, fun i => ?_⟩
    · evt [hzc]
      exact (hzc.pds w (add_comm .. |>.le)).differentiableAt (by simp)
    · have hb' := (tiny_bound (hy.mono fun h => reads_reach h)).clm (Axes.coord i)
      have hm : K.Modt (pd i (pds w f) z) := hzm i
      dominance! only [hb', hm, narrowSize_negl]
  apply (K.blurry_omni.blur_sym tiny_ev hcu hb).val.congr
  evt [hc, hcont]
  change K.blur omni tiny (fun y => pds w f y - pds w f x) x =
    pds w (K.blur omni tiny f) x - pds w f x
  rw [K.blur_sub omni_valid hcont continuousOn_const, K.blur_const omni_valid,
    K.pds_blur omni_valid tiny_pos w fun y hy => (hc y hy).of_le (by simp)]

-- end internal

theorem gloss_negl [CompleteSpace E] {f : ℋ (X 4 → E)} {x : ℋ (X 4)}
    (w : List (Fin 4))
    (h : ∀ y : ℋ (X 4), K.Negl (y - x) →
      Ev (CAt (w.length + 1) f y) ∧
        ∀ i, K.Modt (pds (i :: w) f y)) :
    K.Negl (pds w (gloss f) x - pds w f x) := /-impl-/ by
  dominance! only [gloss_strong w h 0, narrowSize_negl]

theorem narrow_local [Cur] {f g : ER.TenF} {x : X 4}
    (h : Set.EqOn f g (Metric.ball x glossRad)) :
    narrow f =ᶠ[𝓝 x] narrow g := /-impl-/
  (gloss_local h).add Filter.EventuallyEq.rfl

theorem narrow_periodic [Cur] {f : ER.TenF} {q : X 4}
    (h : Function.Periodic f q) :
    Function.Periodic (narrow f) q := /-impl-/
  fun x => congrArg (· + _) (gloss_periodic h x)

theorem narrow_smooth {f : ℋ ER.TenF} {x : ℋ (X 4)}
    (h : ∀ y : ℋ (X 4), K.Negl (y - x) → Ev (ContinuousAt f y)) :
    Ev (CAt ⊤ (narrow f) x) := /-impl-/
  (gloss_smooth h).mono fun hf => hf.add (CAt.const _)

theorem narrow_negl {f : ℋ ER.TenF} {x : ℋ (X 4)}
    (w : List (Fin 4))
    (h : ∀ y : ℋ (X 4), K.Negl (y - x) →
      Ev (CAt (w.length + 1) f y) ∧
        ∀ i, K.Modt (pds (i :: w) f y)) :
    K.Negl (pds w (narrow f) x - pds w f x) := /-impl-/ by
  let a : ℋ (ER.Ten ℝ) := narrowSize • ER.pack (Mat.one 4)
  have ha : K.Negl a := by
    dsimp only [a]
    dominance only [narrowSize_negl]
  have hc : K.Negl (pds w (fun _ => a) x) := by
    by_cases hw : w = []
    · subst w
      exact ha
    · simp only [pds_const_of_ne_nil w hw]
      dominance only
  apply ((gloss_negl w h).add hc).congr
  have hg := gloss_smooth (fun y hy => (h y hy).1.mono fun hc => hc.continuousAt)
  evt [hg]
  unfold narrow
  rw [pds_add w (hg.of_le (WithTop.coe_le_coe.mpr le_top)) (CAt.const _)]
  exact (add_sub_right_comm ..).symm

omit [Epoch] in
open ER in
/-- A Euclidean boost larger than the error yields a positive definite change. -/
theorem boost_pos {ε : ℋ ℝ} {u t : ℋ (Ten ℝ)} (hε : Ev (0 < ε))
    (h : Cv (ε⁻¹ • (u - t)) 0) :
    Ev (Mat.PosDef (unpack (u + ε • pack (Mat.one 4) - t))) := /-impl-/ by
  have hc : Continuous (unpack (R := ℝ)) :=
    continuous_pi fun i => continuous_pi fun j => continuous_apply _
  have hd := Cv.post (h.add (cv_const (a := pack (Mat.one 4)))) hc.continuousAt
  rw [zero_add, unpack_pack_eq Mat.PosDef.one.symm] at hd
  evt [hd.ev Mat.PosDef.one.eventually, hε] with hp he
  have hp := (hp (unpack_swap _)).smul he
  rw [add_sub_right_comm, ← smul_inv_smul₀ he.ne' (u - t), ← smul_add]
  exact hp

theorem narrow_pos {g : ℋ ER.TenF} {x : ℋ (X 4)}
    (h : ∀ y : ℋ (X 4), K.Negl (y - x) →
      Ev (CAt 1 g y) ∧ ∀ i, K.Modt (pd i g y)) :
    Ev ((ER.tensor (narrow g) x - ER.tensor g x).PosDef) := /-impl-/ by
  have hp : Ev (0 < narrowSize) := Ev.all size_pos
  refine boost_pos (u := gloss g x) (t := g x) hp (Scale.Negl.cv (K := K) fun a => ?_)
  have hd : K.g.Dom (gloss g x - g x) (narrowSize * K.val ^ a) :=
    gloss_strong (f := g) (x := x) [] (by simpa [pds] using h) a
  dominance! only [hd, hp]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
