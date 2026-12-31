module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Loop.SecondTailLoop
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailCentering -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondFlightAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Petal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor.Flux -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.LocalProof -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.SecondTailIndicial -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor.SecondTailSafety -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor.Secure -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.LocalAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.ShellAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcRounding -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpaceSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcArchBack

-- internal

/-!
# Annulus estimate (proof)

Three results at the end of the file.
Here is some guidance to their proofs.

* `Spot`: event in comoving coordinates on an appropriately centered
  shell, with normalized angular label. In particular we can do the
  annulus bootstrap on spots (including the buffer below). Comoving
  estimates on spacetime derivatives (cost 1) are equivalent to
  anisotropic estimates at the aligned event. See `Centering`, `Petal`.
* We can work on this shell as in `Calyx` (`LoopData.cribs`), taking
  joint derivatives in spacetime and parameter, with estimates through
  one parameter derivative. We work in lab tensor components on both
  charts; `gap` is the input gap converted to lab. Then
  `LoopData.linear` controls the change in the operator over its
  linear approximation, to high order. This already suffices for
  `wave_high` via estimates for the linear part.
* `LoopData.vertical`: the indicial equation on comoving `W` (gap),
  controlling vertical derivative of its transport error `Q`, with
  a gain in the order of decay. `Starts.transport`: integrate from
  below to bound `Q`, including its jets.
* `Starts.gain`: integrate the transport equation for a jet of `W`
  from depth d², using lower jets controlled by induction, and a
  propagator bound by `Source.Secure`. This longer integration pays
  off since our current order already beats the growth threshold by
  a bonus, the same bonus we're gaining. Now iterate to finish the
  annulus argument (`upgrade`).
* For `eik`: apply scaled comoving metric estimates; use the gain
  either from the comoving time derivative or angular weights, or,
  for vertical-vertical term, from vanishing of that coefficient at
  leading order (`Center.eik`). Phase estimates via `Center.OnRig.phase`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Loop

set_option autoImplicit false

noncomputable section
open scoped EvRW

open Set Wedge ER Cyl Gauge Filter Topology

-- begin internal

section
open scoped Dominance
open scoped Accelerate

variable {c : Source.Config}
variable {j : Job c} {L : Scale}
variable {b : ℋ (ℝ → Chord c)} {H : ℋ (ℝ → TenF)}

variable (g : Ground j)

local notation "v₀" => j.root.v
local notation "mask" => Mask.limit 1

/-! ## Comoving shell at normalized angular position -/

/-- Includes a bounded buffer *below* the strip. Stable under following
a characteristic into the past while depth stays inverse-moderate. -/
structure Spot (j : Job c) (L : Scale) extends Center j L.g where
  moderate : ¬ L.Negl toCenter.d

namespace Spot
variable (z : Spot j L)

abbrev test := z.shell 0 (Mask.limit 1 : Mask (Fin 1))

variable [c.Ready]

lemma inside (ha : z.Active) : In j L z.y := by
  refine ⟨?_, ?_, ?_⟩
  · evt [z.strip ha, z.punct] with h h'; exact ⟨h, h'⟩
  · evrw [z.depth_eq ha]; exact z.cold
  · evrw [z.depth_eq ha]; exact z.moderate

end Spot

section
variable [c.Ready]
include g

lemma In.spot {x : ℋ (X 4)} (h : In j L x) :
    ∃ z : Spot j L, ((fun [Cur] => z.y) = @x) ∧ z.Active := by
  obtain ⟨z, e, ha⟩ := g.center h.strip h.cold
  refine ⟨⟨z, ?_⟩, funext @e, ha⟩
  have h₁ : Ev (j.ρ x = z.d) := by simpa only [← e] using z.depth_eq ha
  evrw [← h₁]
  exact h.moderate

end

/-! ## Changing coordinates in the symbol estimates -/

section
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {x : ℋ E} {k : ℋ (ι → ℝ)} {s : ℋ ℝ} {G : Gauge}

set_option backward.isDefEq.respectTransparency.types false in
lemma changeParam {P Q α β : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P α]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [Axes Q β]
    (A : P →L[ℝ] Q) (a : α → β) (ha : ∀ i, A (axis P i) = axis Q (a i))
    {f : ℋ (Q × E → F)}
    (h : G.Sym ⊤ f (0, x) (Sum.elim 1 k) s (mask).left) :
    G.Sym ⊤ (fun z => f (A z.1, z.2)) (0, x) (Sum.elim 1 k) s (mask).left := by
  let B := A.prodMap (ContinuousLinearMap.id ℝ E)
  let σ := fun i => some (Sum.map a (@id ι) i)
  refine Sym.pullAxes (A := B) (d := Sum.elim 1 k) (n := (mask).left) ?_ σ ?_ ?_ ?_
  · simpa [B]
  · exact Ev.all (.of_linear B (by rintro (_|_) <;> simp [B, σ, ha]))
  · rintro (_|_) _ ⟨⟩ <;> exact .refl
  · intro w hw _
    have : (List.filterMap (Sum.elim some (fun _ => none)) (w.filterMap σ)).length =
        (List.filterMap (Sum.elim some (fun _ => none)) w).length := by
      clear hw
      induction w with
      | nil => rfl
      | cons i => cases i <;> simp_all [σ]
    exact this.trans_le hw

lemma xparam {f : ℋ (ℝ × E → F)} :
    G.Sym ⊤ f (0, x) (Sum.elim 1 k) s (mask).left ↔
    G.Sym ⊤ (fun z : X 1 × E => f (z.1 0, z.2)) (0, x) (Sum.elim 1 k) s (mask).left := by
  constructor
  · exact changeParam (P := X 1) (ContinuousLinearMap.proj 0) (fun _ => ())
      (by intro i; fin_cases i; simp)
  · intro h
    exact changeParam (.pi fun _ => .id ℝ ℝ) (fun _ => 0)
      (by intro; ext i; fin_cases i; simp) h

lemma onecap {α β : Type} :
    (Sum.elim 1 1 : α ⊕ β → ℝ) = 1 := by ext (_|_) <;> rfl

lemma param {f : ℋ (ℝ × E → F)} (h : G.Sym ⊤ f (0, x) 1 s (mask).left) :
    G.Sym ⊤ (fun z : X 1 × E => f (z.1 0, z.2)) (0, x) 1 s (mask).left := by
  rw [← onecap] at *
  exact xparam.mp h

end

namespace Spot
variable (z : Spot j L) [c.Ready]

lemma high (ha : z.Active) (n : ℝ) :
    High j L z.y H n ↔ z.test.At ⊤ (fun p => H (p 0)) (z.d^n) := by
  rw [test, ← z.conv]
  unfold High
  evrw [z.cost_eq ha, z.depth_eq ha]
  exact xparam

end Spot

/-! ## Linearization -/

open Petal

section
variable (j b H)

abbrev desk : ℋ (X 1 → Desk c) := fun p => (b (p 0)).desk j
abbrev base : ℋ (X 1 → TenF) := fun p => ((b (p 0)).play j).G

/-- Remainder in lab components. -/
def gap : ℋ (X 1 → TenF) := Center.lab j (fun p => b (p 0)) (fun p => H (p 0))

def lin : ℋ (X 1 → TenF) :=
  fun p => (desk j b p).linF (base j b p) (gap j b H p)

abbrev op : ℋ (X 1 → TenF) := fun p => wave j (b (p 0)) (H (p 0))

end

namespace LoopData
variable (h : LoopData j L b)
include h

lemma calyx (t : ℋ ℝ) : Calyx j L.g (0 : ℋ (X 1)) mask (fun p => b (p 0)) t := by
  refine ⟨fun y hy => param (h.metric _ (by simpa)), fun y hy => h.metric_slice _ (by simpa),
    param (h.slots t), h.slots_slice t, h.pose t, h.temporal t, ?_⟩
  evt [h.velocity t] with hv
  have ht : ContinuousAt (fun z : X 1 × ℝ => (z.1 0, z.2)) (0, t) := by fun_prop
  exact ht.eventually hv

lemma pose_germ (x : ℋ (X 4)) :
    Ev (∀ᶠ z : X 1 × X 4 in 𝓝 (0, x),
      CAt 1 (desk j b z.1).pose (z.2 0) ∧ ((desk j b z.1).pose (z.2 0)).Valid) :=
  (h.calyx _).pose_germ

variable [c.Ready] (z : Spot j L)

lemma cribs : z.test.Cribs (desk j b) (base j b) :=
  (h.calyx z.t).cribs z.g z.cradle

lemma plays : z.test.Plays j.root.L (fun p => (b (p 0)).profile) := by
  refine ⟨⟨j.box, z.g.stage _, ?_⟩, fun x => ?_⟩
  · evt [h.box] with hb
    have ht : ContinuousAt (fun p : X 1 => p 0) 0 := (continuous_apply 0).continuousAt
    exact ht.eventually hb
  · change L.g.Sym _ _ _ (Sum.elim 1 1) _ _
    rw [onecap]
    exact param (h.profile x)

lemma gap_iff (s : ℋ ℝ) :
    z.test.At ⊤ (gap j b H) s ↔ z.test.At ⊤ (fun p => H (p 0)) s :=
  z.lab_iff (h.calyx _)

end LoopData

lemma add_metric (a : Chord c) (u : TenF) (x : X 4)
    (hp : CAt 1 (a.play j).pose (x 0)) (hv : ((a.play j).pose (x 0)).Valid) :
    ((add j a u).play j).G x = (a.play j).G x +
      (a.desk j).cusp (a.play j).G v₀ j.root.L a.profile x +
      toAL (a.play j).pose x (u x) := by
  rewrite [playG (b := add j a u) (j := j) (x := x) hv, playG hv]
  change toAL (a.play j).pose x (a.metric x + a.cusp j x + u x) = _
  rewrite [playC, map_add, map_add, inverseAT hp hv]
  rfl

lemma add_F (a : Chord c) (u : TenF) (x : X 4)
    (hp : CAt 1 (a.play j).pose (x 0)) (hv : ((a.play j).pose (x 0)).Valid) :
    F j (add j a u) x =
      (a.desk j).F ((a.play j).G +
        (a.desk j).cusp (a.play j).G v₀ j.root.L a.profile +
        (fun y => toAL (a.play j).pose y (u y))) x := by
  refine Frozen.F_congr_at ?_ rfl
  have ht : Tendsto (fun y => (a.desk j).psi y 0) (𝓝 ((a.desk j).phi x)) (𝓝 (x 0)) :=
    (continuous_apply 0).continuousAt
  filter_upwards [ht.eventually hp.ev_nat, ht.eventually (hp.continuousAt.eventually hv.eventually)]
    with y hp hv
  exact add_metric _ _ _ hp hv

local notation "N" => Tail.order c
local notation "β" => bonus c

lemma bonus_pos : 0 < bonus c := div_pos c.α_pos (by norm_num)

lemma bonus_le : β ≤ Job.Venue.bonus c := by
  unfold bonus Job.Venue.bonus
  linarith only [c.α_pos]

include g in
lemma margin [c.Ready] : j.m + β ≤ N - 1 := by
  linarith only [(Center.budgets g).2.2.1, bonus_le (c := c)]

abbrev Spot.At (z : Spot j L) (n : ℝ) (u : ℋ (X 1 → TenF)) :=
  z.test.At ⊤ u (z.d^n)

lemma Spot.At.weaken {z : Spot j L} {m n : ℝ} {u} (h : z.At n u) (hmn : m ≤ n) :
    z.At m u := Sym.mono h (z.power hmn)

namespace LoopData
variable [c.Ready] (h : LoopData j L b) (z : Spot j L)
include h

lemma linear (hu : z.At j.m (gap j b H)) :
    z.At N (op j b H - lin j b H) := by
  have h1 := (h.cribs z).linearize z.cradle .refl z.lit (h.plays z) hu
  refine (Sym.mono h1 (z.power (Center.budgets z.g).2.2.2)).congr ?_
  evt [z.test.map_lim, h.pose_germ z.y] with ht hp
  filter_upwards [ht.eventually hp] with w hw
  exact congrArg (fun v => v - F j (b (w.1 0)) (z.test.map w.2) -
    lin j b H w.1 (z.test.map w.2)) (add_F _ _ _ hw.1 hw.2)

lemma lin_bound {n : ℝ} (hu : z.At n (gap j b H)) :
    z.At (n - 1) (lin j b H) := by
  refine Sym.mono ((h.cribs z).linF z.cradle .refl hu) ?_
  change L.g.Dom (z.d ^ n * 1 ^ 2 / z.d) (z.d ^ (n - 1))
  dominance only [z.pos]

end LoopData

/-! ## The indicial equation

`W` is our comoving gap. The linearized operator, to leading
order, sees the vertical derivative of `Q = (∂t - R) W`. -/

abbrev Pair := X 1 × X 4
abbrev Ix := Fin 1 ⊕ Fin 4
abbrev Endom := Ten ℝ →L[ℝ] Ten ℝ

section
variable (j b H)

abbrev axis : ℋ (X 1 → ℝ → Wave.Coeff IdS) :=
  fun p => (desk j b p).eAxis (base j b p)

def R : ℋ (Pair → Endom) :=
  fun z => Source.indicialL v₀ (axis j b z.1 (z.2 0))

def W (τ : ℋ ℝ) : ℋ (Pair → Ten ℝ) :=
  fun z => gap j b H z.1 (com focus v₀ τ z.2)

def Q (τ : ℋ ℝ) : ℋ (Pair → Ten ℝ) :=
  fun z => pd (.inr 0) (W j b H τ) z - R j b z (W j b H τ z)

end

namespace Spot
variable (z : Spot j L)

abbrev pt : ℋ Pair := (0, z.x)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Bound (u : ℋ (Pair → E)) (s : ℋ ℝ) :=
  L.g.Sym ⊤ u z.pt 1 s (mask).left

lemma as_bound {u : ℋ (X 1 → X 4 → E)} {s : ℋ ℝ} :
    z.test.FieldSym u s ↔ z.Bound (Function.uncurry u) s := by
  unfold Bound
  rw [← onecap]
  exact Iff.rfl

lemma Bound.partial' {z : Spot j L} {u : ℋ (Pair → E)} {s} (h : z.Bound u s) (i : Fin 4) :
    z.Bound (pd (.inr i) u) s := by
  simpa using h.pd_mask (m' := (mask).left) (.inr i) (show (⊤ : ℕ∞) + 1 ≤ ⊤ from le_top)
    (fun w hw => (Mask.snoc_left ..).mpr hw)

lemma at_W (s : ℋ ℝ) :
    z.test.At ⊤ (gap j b H) s ↔ z.Bound (W j b H z.τ) s :=
  z.as_bound (u := fun p x => gap j b H p (z.test.map x))

end Spot

namespace LoopData
variable [c.Ready] (h : LoopData j L b) (z : Spot j L)
include h

lemma bound_R : z.Bound (R j b) 1 := by
  have a := (h.cribs z).eWave z.cradle .refl
  have k := (z.as_bound.mp ((a.indicial z.ok).field z.ok))
  let A : (IdS → IdS → ℝ) →ₗ[ℝ] Endom :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.mulVecBilin ℝ ℝ)
  exact k.clm A.toContinuousLinearMap

lemma bound_Q {s : ℋ ℝ} (hw : z.Bound (W j b H z.τ) s) :
    z.Bound (Q j b H z.τ) s :=
  Sym.sub (hw.partial' 0) (by simpa using (h.bound_R z).eval hw)

lemma cross : z.Bound (fun q =>
    depth v₀ z.τ (q.2 0) / Source.crossCoeff (axis j b q.1 (q.2 0))) z.d := by
  have a := (h.cribs z).eWave z.cradle .refl
  obtain ⟨hp, hp', _⟩ := a.positive z.ok
  have hd : z.Bound (fun q => depth v₀ z.τ (q.2 0)) z.d := by
    simpa using! z.as_bound.mp ((show z.test.Ok from z.ok).sym_depth 1)
  simpa using! hd.div (z.as_bound.mp ((a.cross z.ok).field z.ok))
    (hp'.abs_right.of_ordinary) (by evt [hp] with hp; exact hp.1.ne')

lemma vertical {n out : ℝ} (ho : out ≤ n + β) (ho' : out ≤ N)
    (hw : z.Bound (W j b H z.τ) (z.d^n))
    (hf : z.At N (lin j b H)) :
    z.Bound (pd (.inr 1) (Q j b H z.τ)) (z.d^out) := by
  have v1 := z.as_bound.mp ((h.cribs z).linF_mismatch z.cradle (.const _) .refl
    ((z.at_W _).mpr hw))
  have h1 : L.g.Dom (z.d^n * z.test.gain) (z.d^out) := by
    change L.g.Dom (z.d^n * z.d ^ shellGain v₀) _
    dominance only [z.small, z.pos, ho, bonus_le.trans (Center.budgets z.g).1]
  have h2 : L.g.Dom (z.d * z.d^N) (z.d^out) := by
    dominance only [z.small, z.pos, ho']
  have v2 := (h.cross z).smul
    ((z.as_bound (u := fun p x => lin j b H p (z.test.map x))).mp hf)
  refine ((v2.mono h2).sub (v1.mono h1)).congr ?_
  evt [(h.bound_Q z hw).uc.ev_one le_top, hw.uc.ev_one le_top] with hq hw'
  filter_upwards [hq.ev_nat, hw'.ev_nat] with ⟨p, x⟩ hq hw'
  simp only [Function.uncurry, Shell.mismatch]
  erw [pd_inr _ hq.diff1, sub_sub_cancel]
  apply pd_congr
  have ht : ContinuousAt (fun y => (p, y)) x := by fun_prop
  filter_upwards [ht.eventually hw'.ev_nat] with y hy
  simp only [Q, pd_inr _ hy.diff1]
  rfl

end LoopData

def Level (j : Job c) (L : Scale) (b : ℋ (ℝ → Chord c)) (H : ℋ (ℝ → TenF)) (n : ℝ) :=
  ∀ z : Spot j L, z.Bound (W j b H z.τ) (z.d^n)

variable [c.Ready]

namespace Starts
variable (s : Starts j L b H) (h : LoopData j L b)
include s h

lemma zero (z : Spot j L) (hl : Ev (z.v ≤ z.lo)) :
    z.Bound (W j b H z.τ) 0 := by
  rw [← z.at_W, h.gap_iff, ← z.conv]
  apply (xparam (f := Function.uncurry H)).mp
  refine (s.below _ z.near ?_).cost ?_
  · evt [z.punct, z.bar, z.vertical, z.pos, hl] with hp hb hv hd hl
    refine ⟨hp, ?_⟩
    rw [hv, hb.1]
    exact mul_le_mul_of_nonneg_left hl hd.le
  · rintro (i | i)
    · exact .refl
    · exact z.one_cost i

lemma start : Level j L b H (j.m + β) := by
  intro z
  by_cases ha : z.Active
  · rw [← z.at_W, h.gap_iff, ← z.high ha]
    exact s.order _ (z.inside ha)
  · exact (s.zero h z (by evt [Ev.not_iff.mpr ha] with h; exact le_of_not_ge h)).mono .zero

lemma forced (z : Spot j L) (ha : z.Active) :
    z.At N (lin j b H) := by
  have hu : z.At (j.m + β) (gap j b H) := (z.at_W _).mpr (s.start h z)
  have he : z.At N (op j b H) := (z.high ha _).mp (s.error _ (z.inside ha))
  have hu' := hu.weaken (show j.m ≤ _ from le_add_of_nonneg_right bonus_pos.le)
  refine (Sym.sub he (h.linear z hu')).congr ?_
  evt []
  filter_upwards with q
  exact (sub_sub_cancel ..).symm

end Starts

/-! ## Integrating the jets -/

abbrev okWords : Mask Ix := (mask).left

lemma jet_line (w : List Ix) (i : Fin 4) {u : Pair → Ten ℝ}
    {line : ℝ → X 4} {a : ℝ} (hu : CAt (w.length + 1) u (0, line a))
    (hl : HasDerivAt line (StableAttractors.axis (X 4) i) a) :
    HasDerivAt (fun s => pds w u (0, line s)) (pds w (pd (.inr i) u) (0, line a)) a := by
  have h : CAt 1 (pds w u) (0, line a) := hu.pds w (by simp [add_comm])
  have he : pd (.inr i) (pds w u) (0, line a) = pds w (pd (.inr i) u) (0, line a) := by
    rw [← pds_snoc]
    change pds ([Sum.inr i] ++ w) u _ = _
    apply pds_perm List.perm_append_comm (by simpa [add_comm] using hu)
  rw [← he, pd_of _ h.diff1.hasFDerivAt, axis_inr]
  exact h.diff1.hasFDerivAt.comp_hasDerivAt a ((hasDerivAt_const a _).prodMk hl)

namespace Spot
open StableAttractors.Extensions

omit [c.Ready] in
lemma Bound.jet {z : Spot j L} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (Pair → E)} {s} (h : z.Bound f s) {w : List Ix} (hw : w ∈ okWords) :
    L.g.Dom (pds w f z.pt) s := by
  simpa [Pi.one_def] using h.bound w le_top hw

variable (z : Spot j L)

abbrev rise : ℋ (ℝ → X 4) := fun a => X.cons z.t (X.cons a (X.tail (X.tail z.x)))

omit [c.Ready] in
lemma rise_deriv [Cur] (a : ℝ) : HasDerivAt z.rise (StableAttractors.axis (X 4) 1) a := by
  rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl, X.axis_succ]
  exact (hasDerivAt_const a _).xcons (X.hasDerivAt_time a _)

abbrev floor (j : Job c) := j.D.lower - 1

lemma floor_low : Ev (floor j ≤ z.lo) := by
  have hs : Ev (z.d < 1) := z.cv.ev (gt_mem_nhds zero_lt_one)
  evt [hs, z.pos] with hs hp
  exact sub_le_sub_left (Real.rpow_le_one hp.le hs.le z.rates.weights.barrierExp_pos.le) _

def up (a : ℋ ℝ) (ha : Ev (a ∈ Icc (floor j) z.v)) : Spot j L :=
  { z with
    x := z.rise a
    cold := z.cold
    moderate := z.moderate
    angle := z.angle
    lower := by evt [ha] with h; exact h.1
    upper := by evt [ha, z.upper] with h hu; exact h.2.trans hu }

def bottom := z.up (floor j) (by evt [z.lower] with h; exact ⟨le_rfl, h⟩)

end Spot

namespace Starts
variable (s : Starts j L b H) (h : LoopData j L b)
include s h

lemma transport {n out : ℝ} (ho : out ≤ n + β) (ho' : out ≤ N)
    (hn : Level j L b H n) (w : List Ix) (hw : w ∈ okWords) (z : Spot j L) :
    L.g.Dom (pds w (Q j b H z.τ) z.pt) (z.d^out) := by
  have e : Ev (z.pt = (0, z.rise z.v)) := by
    evt []
    simp [Spot.pt, Center.v, Center.t, Spot.rise]
  evrw [e]
  refine Dom.mvt_end (s := Spot.floor j)
    (f := fun a => pds w (Q j b H z.τ) (0, z.rise a))
    ?_ (z.v_dom.sub (.const _)) ?_
  · exact ((h.bound_Q _ (s.zero h z.bottom z.floor_low)).jet hw).trans .zero
  intro a ha
  have ha : Ev (a ∈ Icc (Spot.floor j) z.v) := by
    evt [ha, z.lower] with ha h; rwa [uIcc_of_le h] at ha
  let p := z.up a ha
  have hq := h.bound_Q p (hn p)
  have hd : Ev (HasDerivAt (fun t => pds w (Q j b H z.τ) (0, z.rise t))
      (pds w (pd (.inr 1) (Q j b H p.τ)) p.pt) a) := by
    evt [hq.uc (w.length + 1) le_top] with hq
    rw [Nat.cast_add, Nat.cast_one] at hq
    exact jet_line w 1 hq (z.rise_deriv a)
  have hv : p.Bound (pd (.inr 1) (Q j b H p.τ)) (p.d ^ out) := by
    by_cases hp : p.Active
    · exact h.vertical p ho ho' (hn p) (s.forced h p hp)
    · have low : Ev (p.v ≤ p.lo) :=
        (Ev.not_iff.mpr hp).mono fun h => le_of_not_ge h
      exact ((h.bound_Q _ (s.zero h p low)).partial' 1).mono .zero
  exact ⟨_, hd, hv.jet hw⟩

lemma rhs {n out : ℝ} (ho : out ≤ n + β) (ho' : out ≤ N)
    (hn : Level j L b H n) (w : List Ix) (hw : w ∈ okWords) (z : Spot j L)
    (ih : ∀ u : List Ix, u.length < w.length → u ∈ okWords →
      L.g.Dom (pds u (W j b H z.τ) z.pt) (z.d ^ out)) :
    L.g.Dom (pds w (pd (.inr 0) (W j b H z.τ)) z.pt -
      R j b z.pt (pds w (W j b H z.τ) z.pt)) (z.d ^ out) := by
  have hr := h.bound_R z
  have hv : L.g.Dom ((splits w).tail.map (fun p =>
      pds p.2 (R j b) z.pt (pds p.1 (W j b H z.τ) z.pt))).sum (z.d^out) := by
    refine Dom.list_sum _ fun p hp => ?_
    obtain ⟨he, hn⟩ := splits_tail hp
    have hm := okWords.perm he.symm hw
    have hl : p.1.length < w.length := by
      rw [← he.length_eq, List.length_append]
      simpa using List.length_pos_iff.mpr hn
    simpa using (hr.jet (okWords.sub (List.sublist_append_right ..) hm)).eval
      (ih _ hl (okWords.sub (List.sublist_append_left ..) hm))
  refine ((s.transport h ho ho' hn w hw z).add hv).congr ?_
  evt [(hn z).uc (w.length+1) le_top, hr.uc w.length le_top] with hs hr
  rw [Nat.cast_add, Nat.cast_one] at hs
  unfold Q
  rw [pds_sub w (hs.pd _ le_rfl) (hr.clm_apply (hs.lower le_self_add))]
  have e := pds_bilinear (ContinuousLinearMap.id ℝ Endom).flip w
    (hs.lower le_self_add) hr
  rw [splits_head w] at e
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply,
    List.map_cons, pds_nil, List.sum_cons] at e
  rw [e, sub_add_eq_sub_sub]
  simp

end Starts

namespace Spot
variable (z : Spot j L)

def start : ℋ ℝ := z.t + (z.t - z.τ)
abbrev path : ℋ (ℝ → X 4) := fun s => X.cons s (X.tail z.x)

omit [c.Ready] in
lemma start_d [Cur] : depth v₀ z.τ z.start = z.d * z.d := by
  unfold start Center.d depth
  rw [← Real.exp_add]
  congr 1
  ring

lemma start_le : Ev (z.start ≤ z.t) := by
  evt [show Ev (z.d < 1) from z.cv.ev (gt_mem_nhds zero_lt_one)] with h
  exact add_le_of_nonpos_right (neg_of_mul_neg_right (Real.exp_lt_one_iff.mp h) z.rates.pos.le).le

lemma len : L.g.Dom (z.t - z.start) 1 := by
  have h := (Scale.Bd.zero_iff.mpr z.small).modt.log z.moderate
  simp only [Center.d, depth, Real.log_exp] at h
  simp only [start, sub_add_cancel_left]
  dominance only [h, z.rates.pos]

def window (a : ℋ ℝ) := Ev (a ∈ Icc z.start z.t)

lemma range (a : ℋ ℝ) (ha : z.window a) :
    Ev (depth v₀ z.τ a ∈ Icc (z.d * z.d) z.d) := by
  evt [ha] with ha
  rw [← z.start_d]
  exact ⟨Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ha.1 _) z.rates.pos.le),
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ha.2 _) z.rates.pos.le)⟩

def back (a : ℋ ℝ) (ha : z.window a) : Spot j L :=
  { z with
    x := z.path a
    angle := z.angle
    lower := z.lower
    upper := by
      evt [z.range a ha, z.upper] with hr hu
      exact hu.trans (sub_le_sub_left
        (Real.rpow_le_rpow (depth_pos ..).le hr.2 z.rates.weights.barrierExp_pos.le) _)
    cold := by
      have : Ev (depth v₀ z.τ a ≤ z.d) := (z.range a ha).mono (·.2)
      change ¬ L.g.Dom (1 : ℋ ℝ) (depth v₀ z.τ a)
      dominance only [this, show Ev (0 < depth v₀ z.τ a) from Ev.all (depth_pos ..),
        show ¬ L.g.Dom (1 : ℋ ℝ) z.d from z.cold]
    moderate := by
      have : Ev (z.d * z.d ≤ depth v₀ z.τ a) := (z.range a ha).mono (·.1)
      change ¬ L.Negl (depth v₀ z.τ a)
      dominance only [this, z.pos, show ¬ L.Negl z.d from z.moderate] }

end Spot

abbrev wand (j : Job c) (b : ℋ (ℝ → Chord c)) : ℋ (Source.Conductor c) :=
  Shell.wand j.root.v (desk j b 0) (base j b 0)

namespace LoopData
variable (h : LoopData j L b)
include h

omit [c.Ready] in
lemma near (t : ℋ ℝ) : Source.Conductor.NearStation (wand j b) j.root t := by
  let r : ℋ (Source.Conductor c) := wand j b
  let q : ℋ (Aug.Play c) := (b 0).play j
  have he : Ev (q.g =ᶠ[𝓝 (r.event t)] r.g) := by
    evt [h.pose_germ (r.event t)] with hp
    obtain ⟨hs, hv⟩ := hp.self_of_nhds
    exact lab_germ (q := q) hs.continuousAt hv
  obtain ⟨hs, hg, ha⟩ := h.track t
  have hg' : Cv (tape 1 r.g (r.event t) - tape 1 j.base.g (j.base.ray t)) 0 := by
    refine hg.congr_ev ?_
    evt [he] with he
    exact congrArg (· - _) (tape_congr he)
  exact ⟨j.root.frame t, by simp, hs.post (f := Prod.fst) continuous_fst.continuousAt,
    hg'.post (f := fun x => x ⟨[], by simp⟩) (continuous_apply _).continuousAt,
    hg'.post (f := fun x i => x ⟨[i], by simp⟩)
      (continuous_pi (fun i => continuous_apply _)).continuousAt,
    ha.post (f := fun x i => x ⟨[], by simp⟩ (.a i)) (continuous_pi fun _ =>
      (continuous_apply _).comp (continuous_apply _)).continuousAt⟩

lemma runs (z : Spot j L) :
    Ev ((wand j b).Runs z.t ∧ (wand j b).mu z.t = 0) := by
  evt [(h.cribs z).wand_germ z.cradle] with hw
  have hp : ∀ᶠ u in 𝓝 z.t, (wand j b).Plays u :=
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hw).mono fun _ hh => hh.1
  refine ⟨Source.Conductor.runs_of_plays hp, ?_⟩
  have ha : (wand j b).mu z.t * 1 = 0 :=
    hp.self_of_nhds.amp.unique (hasDerivAt_const _ _)
  simpa using ha

lemma growth (z : Spot j L) (s : ℋ ℝ) (hs : z.window s) :
    Ev (Ode.Coeff (wand j b).axialE s z.t) ∧
    L.g.Dom (Ode.prop (wand j b).axialE s z.t)
      ((z.d / depth v₀ z.τ s)^j.m) := by
  have hst : Ev (s ≤ z.t) := hs.mono (·.2)
  have hr : Ev (∀ u ∈ Icc s z.t, (wand j b).Runs u ∧ (wand j b).mu u = 0) := by
    refine Ev.forall_iff.mpr fun u => Ev.imp_iff.mpr fun hu => ?_
    exact h.runs (z.back u (by evt [hs, hu] with hs hu; exact ⟨hs.1.trans hu.1, hu.2⟩))
  constructor
  · evt [hr, hst] with hr hst
    intro u hu
    rw [uIcc_of_le hst] at hu
    exact (hr u hu).1.cont_axialE
  obtain ⟨a, secure⟩ := Source.Conductor.secure z.g.deck.good hst
    (hr.mono fun hr u hu => (hr u hu).1) (fun t _ => h.near t)
  refine (secure.dom_axialE (hr.mono fun hr u hu => (hr u hu).2)).of_ordinary.congr_right ?_
  evt []
  change Real.exp (j.root.v.κ * j.m * _) = _
  rw [Center.d, depth_div, depth, ← Real.exp_mul]
  congr 1
  ring

end LoopData

namespace Starts
variable (s : Starts j L b H) (h : LoopData j L b)
include s h

/-- Along fixed comoving label, integrate a jet with propagator from depth d². -/
lemma gain {n out : ℝ} (hn : Level j L b H n) (hm : j.m + β ≤ n)
    (hm' : j.m ≤ out) (ho : out ≤ n + β) (ho' : out ≤ N)
    (w : List Ix) (hw : w ∈ okWords) (z : Spot j L) :
    L.g.Dom (pds w (W j b H z.τ) z.pt) (z.d ^ out) := by
  induction w using (measure List.length).wf.induction generalizing z with
  | h w ih =>
    let f : ℋ (ℝ → Ten ℝ) := fun t => Ode.prop (wand j b).axialE t z.t
      (pds w (W j b H z.τ) (0, z.path t))
    have e : Ev (f z.t = pds w (W j b H z.τ) z.pt) := by
      evt []
      simp [f, Spot.pt, Spot.path, Center.t, Ode.prop_self]
    refine (Dom.mvt_end (f := f) ?_ z.len ?_).congr e
    · have hr : z.window z.start := z.start_le.mono (fun h => ⟨le_rfl, h⟩)
      refine ((h.growth z z.start hr).2.eval ((hn (z.back _ hr)).jet hw)).trans ?_
      change L.g.Dom ((z.d / depth v₀ z.τ z.start) ^ j.m * depth v₀ z.τ z.start ^ n) _
      simp only [Spot.start_d]
      dominance only [z.small, z.pos, hm, ho]
    intro t ht
    have ht : z.window t := by
      evt [ht, z.start_le] with ht hs; rwa [uIcc_of_le hs] at ht
    let p := z.back t ht
    obtain ⟨hc, hp⟩ := h.growth z t ht
    have hb := s.rhs h ho ho' hn w hw p (fun u hl hu => ih u hl hu p)
    have hd : Ev (HasDerivAt f (Ode.prop (wand j b).axialE t z.t
        (pds w (pd (.inr 0) (W j b H z.τ)) p.pt - (wand j b).axialE t
          (pds w (W j b H z.τ) p.pt))) t) := by
      evt [hc, (hn p).uc (w.length+1) le_top] with hc hv
      rw [Nat.cast_add, Nat.cast_one] at hv
      rw [map_sub, sub_eq_neg_add]
      exact hc.hasDerivAt_left.clm_apply (jet_line w 0 hv (X.hasDerivAt_time t _))
    refine ⟨_, hd, (hp.eval hb).trans ?_⟩
    have : Ev (p.d ≤ z.d) := (z.range t ht).mono (·.2)
    change L.g.Dom ((z.d / p.d)^j.m * p.d ^ out) _
    dominance only [this, p.pos, z.pos, hm']

lemma finish : Level j L b H N := by
  intro z
  have hp : 0 < β := bonus_pos
  have hmn : j.m + β ≤ N := by linarith only [margin z.g]
  refine arch_up (Level j L b H) hmn hp (s.start h) ?_ z
  intro n out hn hno ho' ho ih p
  have hm : j.m ≤ out := by linarith only [hp, hn, hno]
  refine ⟨(ih p).uc, fun w _ hw => ?_⟩
  simpa [Pi.one_def] using s.gain h ih hn hm ho ho' w hw p

end Starts

end

-- end internal

public section

variable {c : Source.Config} [c.Ready]
variable {j : Job c} {L : Scale}
variable {b : ℋ (ℝ → Chord c)} {H : ℋ (ℝ → TenF)}
variable (hg : Ground j) (hb : LoopData j L b)
include hg hb

variable {x : ℋ (X 4)}

/-- Annulus bootstrap: from low starting order and high residual estimates,
get the high order on the remainder itself. -/
theorem upgrade (hs : Starts j L b H) (hx : In j L x) :
    High j L x H (Tail.order c) := /-impl-/ by
  obtain ⟨z, rfl, ha⟩ := hx.spot hg
  rw [z.high ha, ← hb.gap_iff, z.at_W]
  exact hs.finish hb z

/-- A high order remainder suffices to get a high residual estimate
(one order lower; thanks to cusp cancellation and shell linearization bounds). -/
theorem wave_high (hx : In j L x) (h : High j L x H (Tail.order c - 1)) :
    High j L x (fun y => wave j (b y) (H y)) (Tail.order c - 2) := /-impl-/ by
  obtain ⟨z, rfl, ha⟩ := hx.spot hg
  have h1 : z.At (Tail.order c - 1) (gap j b H) := (hb.gap_iff ..).mpr ((z.high ha _).mp h)
  have hm : j.m ≤ Tail.order c - 1 := le_trans
    (le_add_of_nonneg_right bonus_pos.le) (margin hg)
  have h2 := (hb.linear z (h1.weaken hm)).weaken (show Tail.order c - 2 ≤ _ by linarith only)
  have h3 := (hb.lin_bound z h1).weaken (show Tail.order c - 2 ≤ _ by linarith only)
  apply (z.high ha _).mpr
  refine (Sym.add h2 h3).congr ?_
  evt []
  filter_upwards with w
  exact (sub_add_cancel ..).symm

/-- Eikonal estimate from closeness to background and incident phase bounds. -/
theorem eik {v : j.Venue} (hv : v.Sound) {f : ℋ Image}
    (hp : v.IncPhase L.g univ f.Φ)
    (hx : In j L x) (ho : j.Optic x)
    (hf : L.g.Sym ⊤ (f.slow - (b 0).metric) x (j.cost x) (j.ρ x ^ j.m)) :
    L.g.Sym ⊤ f.eik x (j.cost x) (j.ρ x ^ (bonus c - 1)) := /-impl-/ by
  obtain ⟨z, rfl, ha⟩ := hx.spot hg
  evrw [z.cost_eq ha, z.depth_eq ha] at hf
  evrw [z.cost_eq ha, z.depth_eq ha]
  obtain ⟨i, n, ht⟩ := Job.tubes_ev.mp ho.2.2
  have hr : z.OnRig v i n :=
    ⟨hv, ha, ht.mono fun h => Veil.Beam.tube_mono (by linarith only [hv.pos]) h⟩
  exact (z.eik₀ (hb.calyx _) hf (hr.phase (Ev.all (mem_univ _)) hp)).mono
    (z.power (sub_le_sub_right bonus_le _))

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Loop
