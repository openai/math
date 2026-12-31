module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Basic
import OAI.Analysis.AsymptoticField.Ultrametric
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.FDeriv.Prod


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.RegularStages
open Analysis.AsymptoticField
open scoped FastCol
variable [Scale]

namespace Arrow
open Set Filter Topology

variable {A W : VS}

structure Feedback (f : A ×ₚ W ⇝ W) (P : A.X → Prop) (L : ℝ) : Prop where
  /-- Open-stage price. -/
  price : f.Reg L
  /-- Restriction on exogenous inputs to feedback. -/
  safe {x y} : P x → ‖y - x‖ ≤ (L^2)⁻¹ → P y
  /-- Output small unconditionally in the wall input (only need Ok). -/
  small {x w} : P x → f.Ok (x, w) → ‖f.out (x, w)‖ ≤ L⁻¹
  /-- Contraction in the wall. -/
  ct {x u w} : P x → f.Ok (x, u) → ‖w - u‖ ≤ L⁻¹ →
    ‖f.out (x, w) - f.out (x, u)‖ ≤ (1/2) * ‖w - u‖

variable (f : A ×ₚ W ⇝ W)

/-- Value given by solving wall equation. -/
def wall (x : A.X) : W.X :=
  Classical.epsilon fun w => f.Ok (x, w) ∧ f.out (x, w) = w

/-- Feedback loop, qualified on the domain where we may start it at zero wall.
Neither output nor tangent needs to know the price of the feedback. -/
def feedback (P : A.X → Prop) : A ⇝ W where
  Ok x := P x ∧ f.Ok (x, 0)
  out := f.wall
  push x v := Classical.epsilon fun w => f.push (x, f.wall x) (v, w) = w

namespace Feedback
variable {f} {L : ℝ} {P : A.X → Prop}

/-! ### Solving -/

private theorem absorb {a b : W.X} {r : ℝ} (h : ‖a - b‖ ≤ r) (k : ‖b‖ ≤ 1/2 * ‖a‖) : ‖a‖ ≤ r := by
  have e := um_eq_rel (x := a - b) (y := a) (r := 1/2) (by norm_num)
    (by rw [sub_sub_cancel_left, norm_neg]; exact k)
  rwa [e] at h

variable (hf : Feedback f P L) {x : A.X}
include hf

theorem ok {w} (hx : (f.feedback P).Ok x) (hw : ‖w‖ ≤ L⁻¹) : f.Ok (x, w) := by
  apply hf.price.safe hx.2
  change max ‖x - x‖ ‖w - 0‖ ≤ _
  exact max_le (by simpa using (norm_nonneg _).trans hw) (by simpa using hw)

theorem solves (hx : (f.feedback P).Ok x) :
    f.Ok (x, f.wall x) ∧ f.out (x, f.wall x) = f.wall x := by
  let D := {w : W.X | ‖w‖ ≤ L⁻¹}
  have zero : 0 ∈ D := norm_zero.trans_le (inv_nonneg.mpr hf.price.nonneg)
  have closed : IsClosed D := isClosed_le continuous_norm continuous_const
  obtain ⟨w, hw, fixed, _⟩ := exists_fix_norm (f := fun w => f.out (x, w)) (k := 1/2)
    closed.isComplete zero (fun _ hw => hf.small hx.1 (hf.ok hx hw)) (by norm_num)
    (fun _ ha _ hb => hf.ct hx.1 (hf.ok hx hb) (um_sub ha hb))
  apply Classical.epsilon_spec (p := fun w => f.Ok (x, w) ∧ f.out (x, w) = w)
  exact ⟨w, hf.ok hx hw, fixed⟩

theorem norm_wall (hx : (f.feedback P).Ok x) : ‖f.wall x‖ ≤ L⁻¹ :=
  (hf.solves hx).2 ▸ hf.small hx.1 (hf.solves hx).1

theorem unique {w} (hp : P x) (hok : f.Ok (x, w)) (eq : f.out (x, w) = w) :
    (f.feedback P).Ok x ∧ f.wall x = w := by
  have hw : ‖w‖ ≤ L⁻¹ := eq ▸ hf.small hp hok
  have hx : (f.feedback P).Ok x := by
    refine ⟨hp, hf.price.safe hok ?_⟩
    change max ‖x - x‖ ‖0 - w‖ ≤ _
    simpa using hw
  have h := hf.ct hp hok (um_sub (hf.norm_wall hx) hw)
  rw [eq, (hf.solves hx).2] at h
  exact ⟨hx, sub_eq_zero.mp (norm_le_zero_iff.mp (absorb (by simp) h))⟩

private theorem radius : (L^2)⁻¹ ≤ L⁻¹ :=
  inv_anti₀ hf.price.pos (le_self_pow₀ hf.price.one (by decide))

theorem safe_loop {y} (hx : (f.feedback P).Ok x) (hy : ‖y - x‖ ≤ (L^2)⁻¹) :
    (f.feedback P).Ok y := by
  refine ⟨hf.safe hx.1 hy, hf.price.safe hx.2 ?_⟩
  change max ‖y - x‖ ‖(0 : W.X) - 0‖ ≤ _
  simpa using hy.trans hf.radius

theorem lip_wall {y} (hx : (f.feedback P).Ok x) (hy : ‖y - x‖ ≤ (L^2)⁻¹) :
    ‖f.wall y - f.wall x‖ ≤ L * ‖y - x‖ := by
  have hy' := hf.safe_loop hx hy
  have ht := hf.ct hy'.1 (hf.ok hy' (hf.norm_wall hx))
    (um_sub (hf.norm_wall hy') (hf.norm_wall hx))
  rw [(hf.solves hy').2] at ht
  refine absorb ?_ ht
  rw [sub_sub_sub_cancel_left]
  have e : ‖((y, f.wall x) : (A ×ₚ W).X) - (x, f.wall x)‖ = ‖y - x‖ := by
    change max ‖y - x‖ ‖f.wall x - f.wall x‖ = _
    simp
  have h := hf.price.lip (hf.solves hx).1 (e.trans_le (hy.trans hf.radius))
  rwa [e, (hf.solves hx).2] at h

/-! ### Picard convergence -/

/-- Open-loop Picard iteration. -/
def iter (f : A ×ₚ W ⇝ W) (x : A.X) : ℕ → W.X
  | 0 => 0
  | n+1 => f.out (x, iter f x n)

theorem norm_iter (hx : (f.feedback P).Ok x) (n : ℕ) : ‖iter f x n‖ ≤ L⁻¹ := by
  induction n with
  | zero => exact norm_zero.trans_le (inv_nonneg.mpr hf.price.nonneg)
  | succ n ih => exact hf.small hx.1 (hf.ok hx ih)

theorem error_iter (hx : (f.feedback P).Ok x) (n : ℕ) :
    ‖f.wall x - iter f x n‖ ≤ (1/2)^n * L⁻¹ := by
  induction n with
  | zero => rw [pow_zero, one_mul, iter, sub_zero]; exact hf.norm_wall hx
  | succ n ih =>
    rw [← (hf.solves hx).2, iter, pow_succ', mul_assoc]
    exact (hf.ct hx.1 (hf.ok hx (hf.norm_iter hx n))
      (um_sub (hf.norm_wall hx) (hf.norm_iter hx n))).trans
      (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem limit : TendstoUniformlyOn (fun n x => iter f x n) f.wall atTop
    {x | (f.feedback P).Ok x} := by
  have h : Tendsto (fun n : ℕ => (1/2)^n * L⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const L⁻¹
  exact squeeze_uniformlyOn h (fun n _ hx => hf.error_iter hx n)

theorem ni : NearlyInternalOn f.wall {x | (f.feedback P).Ok x} := by
  refine niOn_of_tendstoUniformlyOn ?_ hf.limit
  intro n
  induction n with
  | zero => exact NearlyInternalOn.const _
  | succ n ih =>
    exact hf.price.ni.comp (NearlyInternalOn.id.prod ih) (fun _ hx => hf.ok hx (hf.norm_iter hx n))

/-- To prove a relation between wall solutions, preserve it in Picard iteration. -/
theorem rel {y : A.X} (hx : (f.feedback P).Ok x) (hy : (f.feedback P).Ok y)
    {R : W.X → W.X → Prop} (hR : IsClosed {z : W.X × W.X | R z.1 z.2})
    (h0 : R 0 0)
    (step : ∀ u v, f.Ok (x, u) → f.Ok (y, v) → R u v → R (f.out (x, u)) (f.out (y, v))) :
    R (f.wall x) (f.wall y) := by
  refine hR.mem_of_tendsto ((hf.limit.tendsto_at hx).prodMk_nhds
    (hf.limit.tendsto_at hy)) (Eventually.of_forall ?_)
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    exact step _ _ (hf.ok hx (hf.norm_iter hx n)) (hf.ok hy (hf.norm_iter hy n)) ih

/-! ### Tangent solution -/

theorem slope_ct (hx : (f.feedback P).Ok x) (w : W.X) :
    ‖f.d (x, f.wall x) (0, w)‖ ≤ 1/2 * ‖w‖ := by
  have h := (hf.price.hasFDerivAt (hf.solves hx).1).comp (f.wall x)
    (hasFDerivAt_prodMk_right x (f.wall x))
  have hn : ∀ᶠ u in 𝓝 (f.wall x),
      ‖f.out (x, u) - f.out (x, f.wall x)‖ ≤ 1/2 * ‖u - f.wall x‖ := by
    filter_upwards [Metric.closedBall_mem_nhds (f.wall x) (inv_pos.mpr hf.price.pos)] with u hu
    exact hf.ct hx.1 (hf.solves hx).1 (by rw [← dist_eq_norm]; exact hu)
  exact ContinuousLinearMap.le_of_opNorm_le _ (h.le_of_lip' (by norm_num) hn) w

private theorem tangent_ct (hx : (f.feedback P).Ok x) (v : A.X) :
    ContractingWith (1/2) (fun w => f.d (x, f.wall x) (v, w)) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  change ‖f.d (x, f.wall x) (v - v, a - b)‖ ≤ _
  rw [sub_self]
  exact hf.slope_ct hx _

theorem tangent (hx : (f.feedback P).Ok x) (v : A.X) :
    f.d (x, f.wall x) (v, (f.feedback P).push x v) = (f.feedback P).push x v := by
  rw [← hf.price.push (hf.solves hx).1]
  apply Classical.epsilon_spec (p := fun w => f.push (x, f.wall x) (v, w) = w)
  rw [hf.price.push (hf.solves hx).1]
  exact ⟨_, (hf.tangent_ct hx v).fixedPoint_isFixedPt⟩

private theorem tangent_unique (hx : (f.feedback P).Ok x) {v w}
    (h : f.d (x, f.wall x) (v, w) = w) : (f.feedback P).push x v = w :=
  (hf.tangent_ct hx v).fixedPoint_unique' (hf.tangent hx _) h

theorem norm_push (hx : (f.feedback P).Ok x) (v : A.X) :
    ‖(f.feedback P).push x v‖ ≤ L * ‖v‖ := by
  let w := (f.feedback P).push x v
  refine absorb ?_ (hf.slope_ct hx w)
  change ‖w - _‖ ≤ _
  nth_rw 1 [show w = _ from (hf.tangent hx v).symm]
  rw [← map_sub]
  change ‖f.d (x, f.wall x) (v - 0, w - w)‖ ≤ _
  rw [sub_zero, sub_self]
  refine (hf.price.norm_d_apply (hf.solves hx).1 _).trans_eq ?_
  change L * max ‖v‖ ‖(0 : W.X)‖ = _
  simp

private theorem tangent_slope (hx : (f.feedback P).Ok x) :
    ∃ T : A.X →L[𝓡] W.X, (f.feedback P).push x = T ∧ ‖T‖ ≤ L := by
  refine exists_clm A W hf.price.nonneg ?_ ?_ (hf.norm_push hx)
  · intro a b
    apply hf.tangent_unique hx
    change f.d _ ((a, (f.feedback P).push x a) + (b, (f.feedback P).push x b)) = _
    rw [map_add, hf.tangent hx, hf.tangent hx]
  · intro c a
    apply hf.tangent_unique hx
    change f.d _ (c • (a, (f.feedback P).push x a)) = _
    rw [map_smul, hf.tangent hx]

/-! ### Loop rule -/

theorem at_iff {x : Dot A.X} {w : Dot W.X} :
    (f.feedback P).At x w ↔ P x.val ∧ f.At ⦗x, w⦘ w := by
  constructor
  · rintro ⟨hx, rfl⟩
    refine ⟨hx.1, (hf.solves hx).1, Prod.ext (hf.solves hx).2 ?_⟩
    change f.push (_, f.wall _) _ = _
    rw [hf.price.push (hf.solves hx).1]
    exact hf.tangent hx x.vel
  · rintro ⟨hp, hw⟩
    obtain ⟨hx, e⟩ := hf.unique hp hw.ok hw.val
    refine ⟨hx, Prod.ext e (hf.tangent_unique hx ?_)⟩
    rw [← hf.price.push (hf.solves hx).1, e]
    exact hw.vel

theorem reg : (f.feedback P).Reg (L^2) where
  one := one_le_pow₀ hf.price.one
  ni := hf.ni
  safe := hf.safe_loop
  slope hx := by
    obtain ⟨T, e, b⟩ := hf.tangent_slope hx
    exact ⟨T, e, b.trans (le_self_pow₀ hf.price.one (by decide))⟩
  taylor {x y} hx hy := by
    have hy' := hf.safe_loop hx hy
    have h₁ : ‖((y, f.wall y) : (A ×ₚ W).X) - (x, f.wall x)‖ ≤ L⁻¹ :=
      max_le (hy.trans hf.radius) (um_sub (hf.norm_wall hy') (hf.norm_wall hx))
    have h₂ : ‖((y, f.wall y) : (A ×ₚ W).X) - (x, f.wall x)‖ ≤ L * ‖y - x‖ :=
      max_le (le_mul_of_one_le_left (norm_nonneg _) hf.price.one) (hf.lip_wall hx hy)
    let e := f.wall y - f.wall x - (f.feedback P).push x (y - x)
    show ‖e‖ ≤ _
    -- The error in the implicit equation is just the open-stage Taylor error.
    have herr :
        e - f.d (x, f.wall x) (0, e) =
          f.wall y - f.wall x - f.d (x, f.wall x) ((y, f.wall y) - (x, f.wall x)) := by
      have key : ((0, e) : (A ×ₚ W).X) = ((y, f.wall y) - (x, f.wall x)) -
          (y - x, (f.feedback P).push x (y - x)) :=
        Prod.ext (sub_self _).symm rfl
      rw [key, map_sub, hf.tangent hx]
      unfold e
      exact sub_sub_sub_cancel_right _ _ _
    refine absorb ?_ (hf.slope_ct hx e)
    have he := hf.price.taylor_d (hf.solves hx).1 h₁
    rw [(hf.solves hx).2, (hf.solves hy').2, ← herr] at he
    refine he.trans ?_
    rw [sq (L^2), mul_assoc, ← mul_pow L ‖y - x‖]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₂ _) (sq_nonneg _)

end Feedback

end Arrow

/-!
## Exposing taps of a simulation

A script has a transcript type W; `s.Valid w` expresses a qualified solve,
including both base computation and tangent lift. Every transcript names
the input. We want to tap arbitrary outputs as functions of the input.

`s.Exposed` is the client-facing predicate. E.g.,

* If an output is exposed then `s.tap` computes it, with
  all the properties of a regular stage.
* Moreover `s.Playable`: if a solve exists at a given base input,
  we can solve at that input with *any* input velocity.

Here we don't know anything about individual stages. We give
basic API for exposed taps, then a feedback rule.

See Paper IV, in particular the construction and solution of the wall
system and its use through calibration.
-/

/-- Transcripts W for inputs in X. -/
structure Script (X : VS) (W : Type) where
  input : W → Dot X.X
  Valid : W → Prop

namespace Script

variable {X A B : VS} {W : Type}

section
variable (s : Script X W)

/-- A qualified transcript at some velocity exists for base input x. -/
def Enabled (x : X.X) : Prop := ∃ w, s.Valid w ∧ (s.input w).val = x

/-- If enabled, a qualified transcript exists at all velocities. -/
def Playable : Prop :=
  ∀ x : Dot X.X, s.Enabled x.val → ∃ w, s.Valid w ∧ s.input w = x

variable [Nonempty W]

def play (x : Dot X.X) : W :=
  Classical.epsilon fun w => s.Valid w ∧ s.input w = x

/-- Tap of a field (or any function of the transcript).
Qualified at all enabled base inputs. The value is computed from the
rest run at that base input, and the tangent from each corresponding run. -/
def tap (A : VS) (t : W → Dot A.X) : X ⇝ A where
  Ok := s.Enabled
  out x := (t (s.play (.rest x))).val
  push x v := (t (s.play (x, v))).vel

/-- A tap satisfies all stage laws and computes correctly. -/
structure Exposed (A : VS) (t : W → Dot A.X) (L : ℝ) : Prop where
  playable : s.Playable
  reg : (s.tap A t).Reg L
  hit {w} : s.Valid w → (s.tap A t).At (s.input w) (t w)

end

variable {s : Script X W}

theorem enabled {w} (hw : s.Valid w) : s.Enabled (s.input w).val := ⟨w, hw, rfl⟩

variable [Nonempty W]

theorem Playable.spec (h : s.Playable) (x : Dot X.X) (hx : s.Enabled x.val) :
    s.Valid (s.play x) ∧ s.input (s.play x) = x :=
  Classical.epsilon_spec (h x hx)

variable {t : W → Dot A.X} {L M : ℝ}

theorem Exposed.val_eq (h : s.Exposed A t L) {w w'} (hw : s.Valid w) (hw' : s.Valid w')
    (e : (s.input w).val = (s.input w').val) : (t w).val = (t w').val :=
  (h.hit hw).val_eq (h.hit hw') e

theorem Exposed.eq (h : s.Exposed A t L) {w w'} (hw : s.Valid w) (hw' : s.Valid w')
    (e : s.input w = s.input w') : t w = t w' :=
  (h.hit hw).run_eq (h.hit hw') e

theorem Exposed.lip (h : s.Exposed A t L) {w w'} (hw : s.Valid w) (hw' : s.Valid w')
    (hle : ‖(s.input w').val - (s.input w).val‖ ≤ L⁻¹) :
    ‖(t w').val - (t w).val‖ ≤ L * ‖(s.input w').val - (s.input w).val‖ := by
  rw [← (h.hit hw).val, ← (h.hit hw').val]
  exact h.reg.lip (enabled hw) hle

theorem Exposed.mono (h : s.Exposed A t L) (hle : L ≤ M) : s.Exposed A t M :=
  { h with reg := h.reg.mono hle }

/-- To expose an output, give any regular stage computing it.
If its domain is larger, also show stability of script qualification. -/
theorem expose (hs : s.Playable) {f : X ⇝ A} (hf : f.Reg L)
    (run : ∀ w, s.Valid w → f.At (s.input w) (t w))
    (safe : ∀ {x y}, s.Enabled x → ‖y - x‖ ≤ L⁻¹ → s.Enabled y) :
    s.Exposed A t L := by
  have play_runs (x : Dot X.X) (hx : s.Enabled x.val) : f.At x (t (s.play x)) := by
    have k := run _ (hs.spec x hx).1
    rwa [(hs.spec x hx).2] at k
  have ok x (hx : s.Enabled x) : f.Ok x := (play_runs (.rest x) hx).ok
  have eo x (hx : s.Enabled x) : (s.tap A t).out x = f.out x :=
    (play_runs (.rest x) hx).val.symm
  have ep x (hx : s.Enabled x) : (s.tap A t).push x = f.push x :=
    funext fun v => (play_runs (x, v) hx).vel.symm
  refine ⟨hs, ⟨hf.one, ?_, safe, ?_, ?_⟩, ?_⟩
  · exact (hf.ni.mono (fun x => ok x)).congr fun x => eo x
  · intro x hx
    rw [ep x hx]
    exact hf.slope (ok x hx)
  · intro x y hx hy
    rw [ep x hx, eo x hx, eo y (safe hx hy)]
    exact hf.taylor (ok x hx) hy
  · intro w hw
    exact ⟨enabled hw, Prod.ext ((eo _ (enabled hw)).trans (run w hw).val)
      ((congrFun (ep _ (enabled hw)) _).trans (run w hw).vel)⟩

theorem Exposed.pair (h : s.Exposed A t L) {u : W → Dot B.X} (k : s.Exposed B u L) :
    s.Exposed (A ×ₚ B) (fun w => ⦗t w, u w⦘) L :=
  expose h.playable (h.reg.prod k.reg) (fun _ hw => (h.hit hw).prod (k.hit hw)) h.reg.safe

theorem Exposed.l {u : W → Dot (A ×ₚ B).X} (h : s.Exposed (A ×ₚ B) u L) :
    s.Exposed A (fun w => (u w).l) L :=
  expose h.playable h.reg.fst (fun _ hw => Arrow.At.comp ⟨trivial, rfl⟩ (h.hit hw)) h.reg.safe

theorem Exposed.r {u : W → Dot (A ×ₚ B).X} (h : s.Exposed (A ×ₚ B) u L) :
    s.Exposed B (fun w => (u w).r) L :=
  expose h.playable h.reg.snd (fun _ hw => Arrow.At.comp ⟨trivial, rfl⟩ (h.hit hw)) h.reg.safe

omit [Nonempty W] in
theorem ext {s' : Script X W} (e : s.input = s'.input) (h : ∀ w, s.Valid w ↔ s'.Valid w) :
    s = s' := by
  have e' : s.Valid = s'.Valid := funext fun w => propext (h w)
  cases s
  cases s'
  cases e
  cases e'
  rfl

/-! ### Feeding back -/

variable {Y : VS}

section
variable (s : Script (X ×ₚ Y) W)

/-- Feed back one tap into the script as part of the input, imposing
an extra qualification (visibility). -/
def close (P : X.X → Prop) (wall : W → Dot Y.X) : Script X W where
  input w := (s.input w).l
  Valid w := s.Valid w ∧ P (s.input w).l.val ∧ wall w = (s.input w).r

/-- Hypotheses for solving the closed loop.
The price L includes qualification stability. -/
structure Loop (P : X.X → Prop) (wall : W → Dot Y.X) (L : ℝ) : Prop where
  exposed : s.Exposed Y wall L
  feedback : (s.tap Y wall).Feedback P L

/-- Wall update as a function of the exogenous input. -/
def solver (P : X.X → Prop) (wall : W → Dot Y.X) : X ⇝ Y :=
  (s.tap Y wall).feedback P

end

namespace Loop
variable {s : Script (X ×ₚ Y) W} {P : X.X → Prop} {wall : W → Dot Y.X}
variable (h : s.Loop P wall L)
include h

theorem hit {w} (hw : (s.close P wall).Valid w) :
    (s.solver P wall).At (s.input w).l (s.input w).r := by
  refine h.feedback.at_iff.mpr ⟨hw.2.1, ?_⟩
  rw [Dot.pair_l_r, ← hw.2.2]
  exact h.exposed.hit hw.1

theorem lift (x : Dot X.X) (hx : (s.solver P wall).Ok x.val) :
    ∃ w, (s.close P wall).Valid w ∧ (s.close P wall).input w = x := by
  obtain ⟨hp, ht⟩ := h.feedback.at_iff.mp ⟨hx, rfl⟩
  obtain ⟨w, hw, e⟩ := h.exposed.playable _ ht.ok
  have ex : (s.input w).l = x := congrArg Dot.l e
  have k := h.exposed.hit hw
  rw [e] at k
  exact ⟨w, ⟨hw, ex.symm ▸ hp, (k.unique ht).trans (congrArg Dot.r e.symm)⟩, ex⟩

theorem enabled_iff {x} : (s.close P wall).Enabled x ↔ (s.solver P wall).Ok x := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (h.hit hw).ok
  · intro hx
    obtain ⟨w, hw, e⟩ := h.lift (.rest x) hx
    exact ⟨w, hw, congrArg Dot.val e⟩

theorem playable : (s.close P wall).Playable :=
  fun x hx => h.lift x (h.enabled_iff.mp hx)

/-- After closing, any exposed tap remains exposed, paying for the solver. -/
theorem transfer {t : W → Dot A.X} (ht : s.Exposed A t M) :
    (s.close P wall).Exposed A t (M * L^2) := by
  have hr : (s.solver P wall).Reg (L^2) := h.feedback.reg
  refine expose h.playable (ht.reg.comp ((Arrow.reg_id.mono hr.one).prod hr)) ?_ ?_
  · intro w hw
    apply (ht.hit hw.1).comp
    rw [← Dot.pair_l_r (s.input w)]
    exact Arrow.At.prod ⟨trivial, rfl⟩ (h.hit hw)
  · intro x y hx hy
    exact h.enabled_iff.mpr (hr.safe (h.enabled_iff.mp hx) (hy.trans (inv_anti₀ hr.pos
      (le_mul_of_one_le_left hr.nonneg ht.reg.one))))

/-- For comparing two solves: the hypothesis is that, on open-loop
qualified transcripts at the given base inputs, R on wall inputs implies
R on wall outputs. We may then use R on wall inputs in the closed loop.
E.g., a prefix of wall values may be insensitive to input suffixes. -/
theorem rel {v w} (hv : (s.close P wall).Valid v) (hw : (s.close P wall).Valid w)
    {R : Y.X → Y.X → Prop} (hR : IsClosed {p : Y.X × Y.X | R p.1 p.2}) (h0 : R 0 0)
    (step : ∀ v' w', s.Valid v' → s.Valid w' →
      (s.input v').l.val = (s.input v).l.val →
      (s.input w').l.val = (s.input w).l.val →
      R (s.input v').r.val (s.input w').r.val → R (wall v').val (wall w').val) :
    R (s.input v).r.val (s.input w).r.val := by
  rw [← (h.hit hv).val, ← (h.hit hw).val]
  refine h.feedback.rel (h.hit hv).ok (h.hit hw).ok hR h0 ?_
  rintro a b ⟨v', hv', ev⟩ ⟨w', hw', ew⟩ hr
  rw [← ev, ← ew, (h.exposed.hit hv').val, (h.exposed.hit hw').val]
  have ev' := congrArg Prod.fst ev
  have ew' := congrArg Prod.fst ew
  apply step v' w' hv' hw' ev' ew'
  change R (s.input v').val.2 (s.input w').val.2
  rw [ev, ew]
  exact hr

end Loop
end Script

/-!
## Nets of regular stages

To specify a computation we name its input, transcript type, and stage
calls. The latter is for example a structure listing all calls (as triples
of a stage, its input wire, and its output wire) and requiring a given
rule on each of them.

A dry transcript validates all calls without checking qualifications.
An actual transcript additionally records the qualifications.
We require dry simulation for any input.
A compile proof builds responses of all the wires in the net (as arrows
on dry simulation input), typically in some acyclic order.

Main lemma: a compiled net gives a playable script with all wires exposed.
This is used for straight-line staging of a Paper IV slot with walls open.
Later the walls are closed via `Script.close`. Neither step requires any
totality of qualification!
-/

/-- Rule we can require of each stage call in a net on transcripts W. -/
abbrev Rule (W : Type) := {A B : VS} →
  (A ⇝ B) → (W → Dot A.X) → (W → Dot B.X) → Prop

/-- A net of stages. Informally `calls R` says every stage call obeys R.
For example, this predicate can be a structure with named fields, one
for each call. -/
structure StageNetwork (X : VS) (W : Type) where
  input : W → Dot X.X
  calls : Rule W → Prop

namespace StageNetwork
variable {W : Type} {X A B : VS}

section
variable (n : StageNetwork X W)

def Dry (w : W) : Prop := n.calls (fun f a b => f.run (a w) = b w)

def Valid (w : W) : Prop := n.calls (fun f a b => f.At (a w) (b w))

def script : Script X W := ⟨n.input, n.Valid⟩

/-- Church-style occurrence test. E.g., if `calls` is a structure with
a `read` field, `fun _ h => h.read` witnesses that call's occurrence. -/
def Uses (f : A ⇝ B) (a : W → Dot A.X) (b : W → Dot B.X) : Prop :=
  ∀ R, n.calls R → R f a b

/-- To prove `calls R` it suffices to prove R at every call.
Typically this is just using the constructor. -/
def Pointwise : Prop :=
  ∀ (R : Rule W), (∀ {A B} (f : A ⇝ B) a b, n.Uses f a b → R f a b) → n.calls R

/-- A wire responds at depth d (with stage price L) if we can compute its
value on dry runs by an arrow of price L^d, qualified at valid runs. -/
def Responds (L : ℝ) (d : ℕ) (A : VS) (a : W → Dot A.X) : Prop :=
  1 ≤ L ∧ ∃ t : X ⇝ A,
    t.Reg (L^d) ∧
    (∀ w, n.Dry w → t.run (n.input w) = a w) ∧
    (∀ w, n.Valid w → t.At (n.input w) (a w))

/-- A stage is checked when we know it is in the net, can compute its
input, and know its price. -/
structure Checked (L : ℝ) (d : ℕ) (f : A ⇝ B) (a : W → Dot A.X) (b : W → Dot B.X) :
    Prop where
  uses : n.Uses f a b
  enters : n.Responds L d A a
  price : f.Reg L

/-- Compilation at maximum depth of call inputs D. -/
structure Compiled (L : ℝ) (D : ℕ) : Prop where
  one : 1 ≤ L
  pointwise : n.Pointwise
  dry : ∀ x, ∃ w, n.Dry w ∧ n.input w = x
  checks : n.calls (n.Checked L D)

end

variable {n : StageNetwork X W} {L : ℝ} {d e : ℕ}
variable {a : W → Dot A.X} {b : W → Dot B.X} {f : A ⇝ B}

theorem Uses.dry (h : n.Uses f a b) {w} (hw : n.Dry w) : f.run (a w) = b w :=
  h _ hw

theorem Uses.at_valid (h : n.Uses f a b) {w} (hw : n.Valid w) : f.At (a w) (b w) :=
  h _ hw

/-! ### Building checks -/

theorem start (n : StageNetwork X W) (h : 1 ≤ L) : n.Responds L 0 X n.input := by
  refine ⟨h, Arrow.id, ?_, fun _ _ => rfl, fun _ _ => ⟨trivial, rfl⟩⟩
  rw [pow_zero]
  exact Arrow.reg_id

namespace Responds

theorem mono (h : n.Responds L d A a) (le : d ≤ e) : n.Responds L e A a := by
  obtain ⟨one, t, ht, hd, hv⟩ := h
  exact ⟨one, t, ht.mono (pow_le_pow_right₀ one le), hd, hv⟩

theorem pair (ha : n.Responds L d A a) (hb : n.Responds L e B b) :
    n.Responds L (max d e) (A ×ₚ B) (fun w => ⦗a w, b w⦘) := by
  obtain ⟨one, t, ht, hd, hv⟩ := ha.mono (le_max_left d e)
  obtain ⟨-, u, hu, kd, kv⟩ := hb.mono (le_max_right d e)
  exact ⟨one, _, ht.prod hu, fun w hw => congrArg₂ Dot.pair (hd w hw) (kd w hw),
    fun w hw => (hv w hw).prod (kv w hw)⟩

theorem l {a : W → Dot (A ×ₚ B).X} (h : n.Responds L d (A ×ₚ B) a) :
    n.Responds L d A (fun w => (a w).l) := by
  obtain ⟨one, t, ht, hd, hv⟩ := h
  exact ⟨one, _, ht.fst, fun w hw => congrArg Dot.l (hd w hw),
    fun w hw => Arrow.At.comp ⟨trivial, rfl⟩ (hv w hw)⟩

theorem r {a : W → Dot (A ×ₚ B).X} (h : n.Responds L d (A ×ₚ B) a) :
    n.Responds L d B (fun w => (a w).r) := by
  obtain ⟨one, t, ht, hd, hv⟩ := h
  exact ⟨one, _, ht.snd, fun w hw => congrArg Dot.r (hd w hw),
    fun w hw => Arrow.At.comp ⟨trivial, rfl⟩ (hv w hw)⟩

end Responds

theorem check (uses : n.Uses f a b) (ha : n.Responds L d A a) (hf : f.Reg L) :
    n.Checked L d f a b :=
  ⟨uses, ha, hf⟩

theorem Checked.mono (h : n.Checked L d f a b) (le : d ≤ e) :
    n.Checked L e f a b :=
  ⟨h.uses, h.enters.mono le, h.price⟩

/-- A checked stage's output can be computed at the cost of one depth step. -/
theorem Checked.out (h : n.Checked L d f a b) : n.Responds L (d+1) B b := by
  obtain ⟨one, t, ht, hd, hv⟩ := h.enters
  refine ⟨one, f.comp t, ?_, fun w hw => ?_, fun w hw =>
    (h.uses.at_valid hw).comp (hv w hw)⟩
  · rw [pow_succ']
    exact h.price.comp ht
  · exact (congrArg f.run (hd w hw)).trans (h.uses.dry hw)

/-! ### Using compilation -/

namespace Compiled
variable {D : ℕ} (h : n.Compiled L D)
include h

theorem checked (uses : n.Uses f a b) : n.Checked L D f a b :=
  uses _ h.checks

/-- A dry transcript near a valid one is itself valid, regardless of velocity.
Indeed, at each stage we may use regularity of the arrow that computes its
input followed by this stage itself. -/
theorem valid_of_close {v w} (hv : n.Valid v) (hw : n.Dry w)
    (close : ‖(n.input w).val - (n.input v).val‖ ≤ (L^(D+1))⁻¹) : n.Valid w := by
  refine h.pointwise _ ?_
  intro A B f a b u
  obtain ⟨-, ⟨-, t, ht, hd, hok⟩, hf⟩ := h.checked u
  refine ⟨?_, u.dry hw⟩
  rw [← hd w hw]
  rw [pow_succ'] at close
  exact ((hf.comp ht).safe ((u.at_valid hv).comp (hok v hv)).ok close).2

private theorem close_lift (x : Dot X.X) {y} (hy : n.script.Enabled y)
    (close : ‖x.val - y‖ ≤ (L^(D+1))⁻¹) : ∃ w, n.Valid w ∧ n.input w = x := by
  obtain ⟨w, hw, rfl⟩ := h.dry x
  obtain ⟨v, hv, rfl⟩ := hy
  exact ⟨w, h.valid_of_close hv hw close, rfl⟩

theorem playable : n.script.Playable := by
  have hl := zero_le_one.trans h.one
  intro x hx
  exact h.close_lift x hx (by rw [sub_self, norm_zero]; positivity)

variable [Nonempty W]

theorem expose (ha : n.Responds L (D+1) A a) : n.script.Exposed A a (L^(D+1)) := by
  obtain ⟨-, t, ht, -, hv⟩ := ha
  refine Script.expose h.playable ht hv ?_
  intro x y hx close
  obtain ⟨w, hw, e⟩ := h.close_lift (.rest y) hx close
  exact ⟨w, hw, congrArg Dot.val e⟩

theorem expose_input : n.script.Exposed X n.input (L^(D+1)) :=
  h.expose ((n.start h.one).mono (Nat.zero_le _))

theorem expose_out (uses : n.Uses f a b) : n.script.Exposed B b (L^(D+1)) :=
  h.expose (h.checked uses).out

/-- Expose all outputs of calls. -/
theorem exposed :
    n.calls (fun {_ B} _ _ b => n.script.Exposed B b (L^(D+1))) :=
  h.pointwise _ fun _ _ _ => h.expose_out

end Compiled

end StageNetwork
end StableCascade.RegularStages

end

end OAI.MathematicalPhysics.NavierStokes
