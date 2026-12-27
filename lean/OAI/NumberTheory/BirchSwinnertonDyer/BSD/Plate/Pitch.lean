module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MHS.Frames
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MHS.Polydisc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.DLog
import Mathlib.Analysis.Calculus.MeanValue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scores
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GlobPer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CircleMark.Circle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Kunneth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.FiniteType

/-!
# Künneth coordinates for products of two-generator spaces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate

namespace MHS
open Sing Module
open scoped TensorProduct

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {I : Type} [LinearOrder I] {T : Finset I}

/-- Künneth hypothesis needed below. -/
def Knits (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z], ∃ e : Betti X ℂ ⊗[ℂ] Betti Z ℂ ≃ₗ[ℂ] Betti (X × Z) ℂ,
    ∀ a b, e (a ⊗ₜ b) = bOuter X Z ℂ a b


section
variable {J K : Type}

theorem Knits.frames (k : Knits X) {v : J → Betti X ℂ} {w : K → Betti Y ℂ}
    (hv : Frames ℂ v) (hw : Frames ℂ w) :
    Frames ℂ (fun p : J × K => bOuter X Y ℂ (v p.1) (w p.2)) := by
  obtain ⟨e, he⟩ := k Y
  obtain ⟨b, hb⟩ := hv
  obtain ⟨c, hc⟩ := hw
  exact ⟨(b.tensorProduct c).map e, fun p => by
    rw [Basis.map_apply, Basis.tensorProduct_apply', he, hb, hc]⟩

theorem Frames.bPull {v : J → Betti Y ℂ} {w : J → Betti X ℂ}
    (hv : Frames ℂ v) (e : X ≃ₜ Y) (he : ∀ i, Sing.bPull e.continuous ℂ (v i) = w i) :
    Frames ℂ w :=
  hv.map (bPull_linear e.continuous ℂ ℂ).map (pull_qi_homeomorph e ℂ) he

end

variable (C : Type) [TopologicalSpace C]

omit [LinearOrder I] in
theorem rack_eval (T : Finset I) (i : T) :
    Continuous (fun p : Rack T X C => p.1 i) :=
  (continuous_apply _).comp continuous_fst

/-- Künneth monomials in coordinate pulls, in increasing order. -/
def rackCup (T : Finset I) (β : Betti X ℂ) (s : Finset I) : Betti (Rack T X C) ℂ :=
  (s.sort (· ≤ ·)).foldr
    (fun i w => if h : i ∈ T then
      bCup _ ℂ (bPull (rack_eval C T ⟨i,h⟩) ℂ β) w
      else 0)
    (bOne _ ℂ)

theorem rackCup_empty (T : Finset I) (β : Betti X ℂ) :
    rackCup C T β ∅ = bOne _ ℂ := by simp [rackCup]

theorem rackCup_insert (β : Betti X ℂ) {i : I} (h : i ∈ T)
    {s : Finset I} (lt : ∀ j ∈ s, i < j) :
    rackCup C T β (insert i s) =
      bCup _ ℂ (bPull (rack_eval C T ⟨i,h⟩) ℂ β) (rackCup C T β s) := by
  rw [rackCup, Finset.sort_insert _ (fun j hj => (lt j hj).le)
    (fun hi => lt_irrefl _ (lt i hi)), List.foldr_cons, _root_.dite_eq_left h]
  rfl

private theorem drop (β : Betti X ℂ) {a} (h : a ∉ T)
    {s : Finset I} (hs : s ⊆ T) :
    bPull (rackInsert X C h).continuous.snd ℂ (rackCup C T β s)
      = rackCup C (insert a T) β s := by
  induction s using Finset.induction_on_min with
  | empty => rw [rackCup_empty, bPull_bOne, rackCup_empty]
  | insert i s hi ih =>
    rw [Finset.insert_subset_iff] at hs
    rw [rackCup_insert _ _ hs.1 hi,
      rackCup_insert _ _ (Finset.mem_insert_of_mem hs.1) hi,
      bPull_bCup, bPull_bPull, ih hs.2]

private theorem frames_empty (β : Betti X ℂ) [ContractibleSpace C] :
    Frames ℂ (fun s : Petals (∅ : Finset I) => rackCup C ∅ β s.val) := by
  let : Unique (Petals (∅ : Finset I)) :=
    { default := ⟨∅, Finset.empty_subset _⟩
      uniq := fun s => Subtype.ext (petals_empty s) }
  let Z := Rack (∅ : Finset I) X C
  have : ContractibleSpace Z := by unfold Z Rack; infer_instance
  have hb : Frames ℂ (fun _ : Petals (∅ : Finset I) => (1 : ℂ)) :=
    ⟨Basis.singleton _ ℂ, Basis.singleton_apply _ _⟩
  refine hb.map { bCnst Z ℂ with map_smul' := bCnst_smul Z }
    (bCnst_bijective Z ℂ) (fun s => ?_)
  rw [petals_empty s, rackCup_empty]
  rfl

/-- The factor-space hypotheses used in products. -/
structure Twosome (β : Betti X ℂ) : Prop where
  knits : Knits X
  frames : Frames ℂ (fun b : Bool => if b then β else bOne X ℂ)

variable [ContractibleSpace C]

theorem Twosome.rack {β : Betti X ℂ} (h : Twosome β) (T : Finset I) :
    Frames ℂ (fun s : Petals T => rackCup C T β s.val) := by
  induction T using Finset.induction_on_min with
  | empty => exact frames_empty C β
  | insert a T lt ih =>
    have ha : a ∉ T := fun ha => lt_irrefl _ (lt a ha)
    have g : Frames ℂ (fun p : Bool × Petals T =>
        rackCup C (insert a T) β ((petalsInsert ha) p).val) := by
      refine (h.knits.frames h.frames ih).bPull (rackInsert X C ha) ?_
      rintro ⟨b,s⟩
      rw [bPull_bOuter, drop C β ha s.prop]
      cases b
      · simp
      · rw [petalsInsert_true, rackCup_insert _ _ (Finset.mem_insert_self ..)
          (fun _ hj => lt _ (s.prop hj))]
        rfl
    exact g.reindex (petalsInsert ha) (fun _ => rfl)

/-- Recognize any rack by a homeomorphism and a recursive family of
claimed basis elements. No conditions on other factors besides contractibility. -/
theorem Twosome.via {β : Betti X ℂ} (h : Twosome β)
    (e : Y ≃ₜ Rack T X C)
    (w : Petals T → Betti Y ℂ)
    (unit : w ⟨∅, Finset.empty_subset _⟩ = bOne Y ℂ)
    (step : ∀ i : T, ∀ s : Petals T, (∀ j ∈ s.val, i.val < j) →
      w ⟨insert i.val s.val, Finset.insert_subset i.prop s.prop⟩ =
        bCup Y ℂ (bPull ((rack_eval C T i).comp e.continuous) ℂ β) (w s)) :
    Frames ℂ w := by
  refine (h.rack C T).bPull e ?_
  rintro ⟨s,hs⟩
  change bPull _ _ (rackCup _ _ _ s) = _
  induction s using Finset.induction_on_min with
  | empty => rw [rackCup_empty, bPull_bOne, unit]
  | insert i s hi ih =>
    obtain ⟨hiT, hsT⟩ := Finset.insert_subset_iff.mp hs
    rw [rackCup_insert _ _ hiT hi, bPull_bCup, bPull_bPull, ih hsT]
    exact (step ⟨i,hiT⟩ ⟨s,hsT⟩ hi).symm

end MHS

end BSD.Plate

/-!
# The basic log class on a punctured disc

Direct smooth check of nonvanishing.
-/

namespace BSD.Plate

open Set MHS

namespace Stage

variable {X : Type} [TopologicalSpace X] {M : Stage X}
  {f : X → ℂ} {g : ℝ → X} {h : ℝ → ℂ}

/-- Pulling dLog along a path which admits a log lift. -/
theorem Smooth.pull_dLog_df (hf : M.Smooth (Room ℂ) f) (hg : (Room ℝ).Smooth M g)
    (hh : (Room ℝ).Smooth (Room ℂ) h)
    (eq : ∀ t, f (g t) = (h t).exp) :
    (Room ℝ).pull M g (M.dLog f) = (Room ℝ).df h := by
  rw [hg.pull_dLog hf, funext eq]
  exact hh.dLog_cexp


private theorem eq_of_df_zero {u : ℝ → ℂ} (hu : (Room ℝ).Smooth (Room ℂ) u)
    (z : (Room ℝ).df u = 0) (x y) : u x = u y := by
  refine is_const_of_fderiv_eq_zero (hu.contDiff.differentiable (by simp)) (fun t => ?_) x y
  have dv := (hu t).df_eq_zero.mp (congrFun z t)
  rw [dv_room] at dv
  exact ContinuousLinearMap.ext (LinearMap.congr_fun dv)

theorem Smooth.dLog_not_exact (hf : M.Smooth (Room ℂ) f) (hg : (Room ℝ).Smooth M g)
    (hh : (Room ℝ).Smooth (Room ℂ) h)
    (eq : ∀ t, f (g t) = (h t).exp) (loop : g 0 = g 1) (hne : h 0 ≠ h 1)
    {a : M.Form} (ha : ∀ x, M.Good a x) :
    M.d a ≠ M.dLog f := by
  intro e
  have s : M.Smooth (Room ℂ) (M.scalar a) := fun x => (ha x).scalar
  let v := fun t => M.scalar a (g t)
  have sv : (Room ℝ).Smooth (Room ℂ) v := fun t => (hg t).trans (s _)
  have z : (Room ℝ).df (v - h) = 0 := by
    unfold v
    rw [map_sub, ← hg.pull_df s, ← M.part_one_d, e, (M.deg_dLog _).eq, hf.pull_dLog_df hg hh eq, sub_self]
  have p : v 0 - h 0 = v 1 - h 1 := eq_of_df_zero (sv.sub hh) z 0 1
  rw [show v 0 = v 1 from congrArg (M.scalar a) loop] at p
  exact hne (sub_right_inj.mp p)

end Stage

namespace MHS
namespace punctured

open Stage TopologicalSpace

abbrev region (r : ℝ) : Opens ℂ :=
  ⟨punctured r, Metric.isOpen_ball.sdiff isClosed_singleton⟩

def stage (r : ℝ) : Stage (punctured r) :=
  (Room ℂ).cut (region r)

variable {r : ℝ}

theorem smooth : (stage r).Smooth (Room ℂ) Subtype.val :=
  (Room ℂ).smooth_cut (region r)

theorem smooth_into {X : Type} [TopologicalSpace X] (M : Stage X) (q : X → punctured r)
    (hq : M.Smooth (Room ℂ) (fun x => q x)) :
    M.Smooth (stage r) q :=
  (M.smooth_toCut_iff _ _).mpr hq

theorem nz (y : punctured r) : (y : ℂ) ≠ 0 := y.prop.2

private abbrev wave (r t : ℝ) : ℂ :=
  (Real.log (r/2) : ℂ) + t * (2 * Real.pi * Complex.I)

private theorem smooth_wave : (Room ℝ).Smooth (Room ℂ) (wave r) :=
  ((Room ℝ).smooth_const _).add
    ((Room ℝ).smooth_id.ofReal.mul ((Room ℝ).smooth_const _))

private theorem wave_mem (hr : 0 < r) (t) : (wave r t).exp ∈ punctured r := by
  have e : (wave r t).re = Real.log (r/2) := by simp [wave]
  refine ⟨?_, Complex.exp_ne_zero _⟩
  rw [Metric.mem_ball, dist_zero_right, Complex.norm_exp, e, Real.exp_log (half_pos hr)]
  exact half_lt_self hr

theorem not_exact (hr : 0 < r) {a : (stage r).Form} (ha : ∀ y, (stage r).Good a y) :
    (stage r).d a ≠ (stage r).dLog Subtype.val := by
  let g (t) : punctured r := ⟨_, wave_mem hr t⟩
  have hg : (Room ℝ).Smooth (stage r) g :=
    smooth_into _ g smooth_wave.cexp
  refine smooth.dLog_not_exact hg (smooth_wave (r := r)) (fun _ => rfl) ?_ ?_ ha
  · apply Subtype.ext
    simp [g, wave, Complex.exp_add, Complex.exp_two_pi_mul_I]
  · simp [wave, Real.pi_ne_zero]

end punctured
end MHS

end BSD.Plate

/-!
# Log basis via smooth comparison and punctured-disc Betti theory
-/

namespace BSD.Plate

namespace MHS

open Sing Stage

namespace Octave

variable {r : ℝ}
  {X : Type} [TopologicalSpace X] (M : Stage X)

theorem coord : (punctured.stage r).SmoothUnit Subtype.val :=
  ⟨punctured.smooth,punctured.nz⟩

private def beta (r : ℝ) : Betti (punctured r) ℂ :=
  per _ coord.cl

private theorem knits (X : Type) [TopologicalSpace X] (h : FiniteType X) : Knits X := by
  intro Z _
  exact ⟨LinearEquiv.ofBijective _ (h.kunneth_left Z ℂ).bijective_tensor,
    fun a b => TensorProduct.lift.tmul ..⟩

private theorem pitch (r : ℝ) (hr : 0 < r) (b : Betti (punctured r) ℂ)
    (d : (Betti (punctured r) ℂ).Deg 1 b) (n : b ≠ 0) : Twosome b := by
  let c : CircleMark (punctured r) := CircleMark.puncturedDisk (half_pos hr) (half_lt_self hr)
  refine ⟨knits _ c.finiteType,?_⟩
  obtain ⟨w,l,h⟩ := c.exists_basis d n
  refine ⟨w,?_⟩
  rintro (_|_)
  · exact l
  · exact h

private theorem twosome (hr : 0 < r) : Twosome (beta r) := by
  refine pitch _ hr _ ((per _).deg₀ coord.degree) (fun e => ?_)
  have z : (coord (r:=r)).cl = 0 := (per_bijective _).injective (by rw [map_zero]; exact e)
  obtain ⟨a,ha,ea⟩ := coord.cl_zero.mp z
  exact punctured.not_exact hr ha ea

private theorem pull_beta (q : X → punctured r) (c : Continuous q)
    {f} (h : M.SmoothUnit f) (e : ∀ x, (q x : ℂ) = f x) :
    bPull c ℂ (beta r) = M.per h.cl := by
  have s := punctured.smooth_into M q (by rw [funext e]; exact h.smooth)
  rw [beta, ← per_dRPull M _ s, coord.pull_cl s, (coord.pull s).cl_congr h (funext e)]

variable {M} {I : Type} [LinearOrder I] {T : Finset I} {z : I → X → ℂ}

theorem frames (r : Reel T z) (h : M.Score T z) : Frames ℂ h.cl := by
  obtain ⟨r,hr,C,_,_,e,he⟩ := r
  let g := LinearEquiv.ofBijective (M.per_linear).map (M.per_bijective)
  have wh : Frames ℂ (fun s => M.per (h.cl s)) := by
    apply (twosome hr).via C e
    · rw [h.empty, per_one]
    · intro i s hi
      rw [h.step i s hi, per_dRCup, pull_beta M _ ((rack_eval C T i).comp e.continuous) (h.unit i) (he i)]
  exact wh.equiv g.symm (fun s => g.symm_apply_apply _)

open Filter

theorem echo [Fintype I] {Y : Type} [TopologicalSpace Y]
    {N : Stage Y} {j : CMap Y X} {x}
    (hc : ∀ᶠ y in j.up x, N.Climb T (fun i y => z i (j y)) y)
    (hr : Replete j x T z) :
    N.Echo j x T (fun i y => z i (j y)) :=
  echo_reduction (fun _ _ r h => Score.concert h (frames r h)) hc hr

end Octave

end MHS

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
