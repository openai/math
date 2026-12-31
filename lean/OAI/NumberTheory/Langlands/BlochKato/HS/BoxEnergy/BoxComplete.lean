module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Box
import OAI.NumberTheory.Langlands.BlochKato.HS.Replay.ReplayBox
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.MetricSpace.Thickening

/-! # Segment consequence of box energy -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.HS.BoxEnergy

open Langlands

open _root_.Filter
open scoped Topology

variable {X H : Type*} [MetricSpace X] [CAT0 X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {s : Set X} {w : X → H} {f : X → ℝ}

theorem dist_sq (h : BoxEnergy s w (fun x e => f x ≤ e)) (hf : Continuous f)
    {x y} (hx : x ∈ s) (hy : y ∈ s) {e}
    (hseg : ∀ t ∈ Set.Icc (0:ℝ) 1, f (interp x y t) ≤ e) :
    dist (w x) (w y) ^ 2 ≤ dist x y ^ 2 * (2 * e) := by
  have ht : Tendsto (fun e' => dist x y ^ 2 * (2 * e')) (𝓝[>] e) (𝓝 (dist x y ^ 2 * (2 * e))) :=
    ((tendsto_id.const_mul 2).const_mul _).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with e' (he' : e < e')
  have hc := (isCompact_Icc (a := (0:ℝ)) (b := 1)).image
    (show Continuous (interp x y) from continuous_const.interp continuous_const continuous_id)
  obtain ⟨r,hr,htube⟩ := hc.exists_thickening_subset_open
    (isOpen_lt hf (continuous_const (y := e')))
    (by rintro _ ⟨t,ht,rfl⟩; exact (hseg t ht).trans_lt he')
  let v : Box 1 X := fun a => if a 0 then y else x
  have eval p : v.eval p = interp x y (p 0) := by simp [v, Box.eval]
  obtain ⟨L,hL,hL'⟩ := exists_dual_vector'' ℝ (w y - w x)
  rw [dist_comm (w x), dist_eq_norm]
  suffices hs : ∑ _ : Fin 1, ‖w y - w x‖ ^ 2 ≤ dist x y ^ 2 * (2 * e') by simpa using hs
  refine h v (LinearMap.pi (fun _ => L.toLinearMap)) _ _ (fun _ => _)
    (fun a => by unfold v; split <;> assumption) ?_ dist_nonneg ?_ ⟨r,hr,?_⟩
    (fun _ => norm_nonneg _) ?_
  · intro z
    simp
    have hLz : |L z| ≤ ‖z‖ :=
      (L.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
    exact sq_le_sq' (abs_le.mp hLz).1 (abs_le.mp hLz).2
  · intro a i
    have : i = 0 := Subsingleton.elim ..
    simp [v, this]
  · intro p hp z hz
    refine le_of_lt (htube (Metric.mem_thickening_iff.mpr ⟨v.eval p, ?_, hz⟩))
    exact ⟨_, hp 0, (eval p).symm⟩
  · intro i _ p _
    have : i = 0 := Subsingleton.elim ..
    simpa [this, eval] using hL'.ge

end OAI.NumberTheory.Langlands.BlochKato.HS.BoxEnergy

/-!
# Extension of box energy from a dense vertex set

A direct application of replay along a constant system. Only distances play,
so we populate it with trivial degrees.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.HS.BoxEnergy

open _root_.Filter
open scoped Topology

variable {X H : Type} [PseudoMetricSpace X] [CAT0 X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {s : Set X} {w : X → H} {f : X → ℝ}

theorem complete (h : BoxEnergy s w (fun x e => f x ≤ e)) (hs : Dense s)
    (hw : Continuous w) (hf : Continuous f) :
    BoxEnergy Set.univ w (fun x e => f x ≤ e) := by
  cases isEmpty_or_nonempty X
  · intro _ v; exact isEmptyElim (v (fun _ => false))
  let F : Concave X :=
    { dom := Set.univ
      val := fun _ => 0
      nonempty := Set.univ_nonempty
      concave := ⟨fun _ _ _ _ _ _ _ => trivial, by intros; simp⟩
      isClosed := by intro a; by_cases ha : a ≤ 0 <;> simp [ha] }
  let D : DegreePair X := ⟨F,F,by simpa using F.nonempty⟩
  let U := UFrame.omega
  let R : Replay U D (fun _ => D) :=
    { play := fun _ x => x
      r := fun _ => 1
      pos := fun _ => one_pos
      ch := fun _ => 0
      cv := fun _ => 0
      sep := by intros; simp
      mem := fun hx => Eventually.of_forall fun _ => hx
      h := by intros; simp
      v := by intros; simp
      hM := by intros; simp
      vM := by intros; simp
      mixM := by intros; simp }
  have lim {x a} (h : R.Near x a) : Tendsto a U.f (𝓝 x) := by
    exact tendsto_iff_dist_tendsto_zero.mpr (by simpa [Replay.Near, Replay.d, R] using h)
  suffices a : R.Carries w f (fun _ => w) (fun _ => f) (fun _ => s) by
    intro n
    exact a.box
  refine ⟨fun _ => hs, Eventually.of_forall fun _ => h, ?_, ?_⟩
  · intro x a ha e he
    simp only [R, one_pow, mul_one]
    exact ((hf.tendsto x).comp (lim ha) |>.eventually (gt_mem_nhds he)).mono
      fun _ hi => le_of_lt hi
  · intro x y a b ha hb L hL
    have hc : Continuous L := by
      exact (L.mkContinuous 1 (by simpa using hL)).continuous
    simp only [R, one_pow, div_one]
    exact (hc.tendsto _).comp (((hw.tendsto x).comp (lim ha)).sub
      ((hw.tendsto y).comp (lim hb)))

end OAI.NumberTheory.Langlands.BlochKato.HS.BoxEnergy
