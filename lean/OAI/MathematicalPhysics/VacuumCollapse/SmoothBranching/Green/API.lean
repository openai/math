module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Green.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Compact

/-!
# Dichotomy with a regularity loss: interface

See Ha2 and Hf3 (space of backward solutions, finite unstable part, stable
response). Here is an elementary discrete version that facilitates in
particular the use of non-endpoint estimates. We avoid both smoothing
approximations of the spectrum and any assumption of operator-norm
continuity of a family of wave evolutions.

Background: `p` gauges the state space, `q` a possibly stronger regularity
required of sources. `A` is a monodromy. Rate `s` is logarithmic (growth
forward). All operators are on ambient real vector spaces (totalize on
irrelevant data); `Cx` for complex twists.

* `Fast`: special case when powers of `A` decay (with loss).
  Causal convolution; right inverse on **full** forcing space.
* `Cold`: criterion for past compactness by a decomposition
  into a fast plus a smoothing part.
* `Dichotomy`: from `Clean` (abstract past compactness, etc.)
  to finite-dimensionality, availability of gaps and a
  splitting/Green operator at such gaps.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Green

set_option autoImplicit false
set_option genSizeOf false

public section

noncomputable section

open Real (exp)
open Ultra

variable {E : Type} [AddCommGroup E] [Module ℝ E]
variable {p q : Gauge E} {A : Module.End ℝ E} {r s M : ℝ}

/-- Banach gauge. -/
structure Banach (p : Gauge E) : Prop where
  valid : p.Valid
  sep : p.Separated
  complete : p.Complete

/-! ## Fast operators -/

/-- Exponential estimate, powers with loss from `q` to `p`. -/
@[expose] def Decay (q p : Gauge E) (A : Module.End ℝ E) (r M : ℝ) : Prop :=
  ∀ n : ℕ, q.op p ⇑(A ^ n) (M * weight r n)

theorem Decay.zero (h : Decay q p A r M) : q.op p id M := by simpa using! h 0

theorem Decay.nonneg (h : Decay q p A r M) : 0 ≤ M := h.zero.1

@[expose] def bill (r s M : ℝ) : ℝ := M / (1 - exp (r - s))

/-- Left-handed convolution at time zero:
`∑ n ≥ 0, A ^ n (f (-n))`, summed in `p`. -/
@[expose] def causal (p : Gauge E) (A : Module.End ℝ E) : (ℤ → E) →ₗ[ℝ] E :=
  factorOn (fun z : (ℤ → E) × E =>
    p.Tendsto (fun k => ∑ n ∈ Finset.range k, (A ^ n) (z.1 (-n : ℤ)))
      Filter.atTop z.2)
    (LinearMap.fst ..) (LinearMap.snd ..)

/-- Causal sum with twisted input. -/
@[expose] def resolvent (p : Gauge E) (A : Module.End ℝ E) (z : ℂ) :
    Cx E →ₗ[ℂ] Cx E where
  toFun v := Cx.ofLinear {
    toFun := fun w => causal p A (fun n => (z ^ (n - 1) • v) w)
    map_add' := by
      intro w u
      rw [← map_add]
      exact congrArg _ (funext fun n => (z ^ (n - 1) • v).toLinear.map_add w u)
    map_smul' := by
      intro c w
      rw [RingHom.id_apply, ← map_smul]
      exact congrArg _ (funext fun n => (z ^ (n - 1) • v).toLinear.map_smul _ _)
  }
  map_add' := by
    intro x y; ext w
    simp
    rw [← map_add]
    rfl
  map_smul' := by
    intro c x; ext w
    simp [mul_right_comm]

/-- Consequences of decay from q to p. Only the right inverse results require
an a priori one-step bound on p. -/
structure FastFacts (q p : Gauge E) (A : Module.End ℝ E) (r M s : ℝ) : Prop where
  -- maps
  causal_bound : (past q s).op p (causal p A) (bill r s M)
  resolvent_bound {z : ℂ} (hz : exp s ≤ ‖z‖) :
    q.cx.op p.cx (resolvent p A z) (exp (-s) * bill r s M)
  -- left inverses
  causal_left {x} (hx : (past q s).mem x) :
    causal p A (defect A x) = x 0
  resolvent_left {z : ℂ} (hz : exp s ≤ ‖z‖) {x} (hx : q.cx.mem x) :
    resolvent p A z (z • x - Cx.map A x) = x
  -- compatibility with lower target (weaker gauge)
  causal_down {l : Gauge E} (vl : l.Valid) (sl : l.Separated)
      (h : (p.op l).mem id) {f} (hf : (past q s).mem f) :
    causal l A f = causal p A f
  resolvent_down {l : Gauge E} (vl : l.Valid) (sl : l.Separated)
      (h : (p.op l).mem id) {z : ℂ} (hz : exp s ≤ ‖z‖) {f} (hf : q.cx.mem f) :
    resolvent l A z f = resolvent p A z f
  -- right inverses
  solve (hb : (p.op p).mem A) {f C} (hf : full q s f C) :
    ∃ x, defect A x = f ∧ full p s x (bill r s M * C)
  resolvent_right (hb : (p.op p).mem A) {z : ℂ} (hz : exp s ≤ ‖z‖)
      {f} (hf : q.cx.mem f) :
    z • resolvent p A z f - Cx.map A (resolvent p A z f) = f

class Fast : Prop where
  decay_facts {E : Type} [AddCommGroup E] [Module ℝ E]
    {p q : Gauge E} {A : Module.End ℝ E} {r M s : ℝ}
    (h : Decay q p A r M) (hp : Banach p) (hq : q.Valid) (hrs : r < s) :
    FastFacts q p A r M s

theorem Decay.fast [Fast] (h : Decay q p A r M) (hp : Banach p) (hq : q.Valid)
    (hrs : r < s) : FastFacts q p A r M s :=
  Fast.decay_facts h hp hq hrs

/-- Uniqueness from decay. -/
theorem FastFacts.unique (h : FastFacts q p A r M s)
    {x} (hx : (past q s).mem x) (eqn : defect A x = 0) : x = 0 := by
  have before (n : ℤ) (hn : n ≤ 0) : x n = 0 := by
    obtain ⟨_, hx⟩ := hx
    have hb : (past q s).mem (advance n x) :=
      ⟨_, window_advance hx n fun _ hm => add_nonpos hm hn⟩
    have := h.causal_left hb
    rw [defect_advance, eqn, map_zero, map_zero, advance_apply, zero_add] at this
    exact this.symm
  funext n
  obtain hn | hn := le_total n 0
  · exact before n hn
  lift n to ℕ using hn
  rw [forward_zero eqn, before 0 le_rfl, map_zero]
  rfl

theorem FastFacts.past_bot (h : FastFacts q p A r M s) (hq : q.Valid) :
    Past q A s = ⊥ := by
  refine eq_bot_iff.mpr fun _ hv => ?_
  obtain ⟨x, hx, eqn, rfl⟩ := (mem_past hq).mp hv
  rw [h.unique hx eqn]
  exact Submodule.zero_mem _

/-! ## Criterion for past compactness

Primitive input gauges from weak to strong:
* `l`: lower tier at which we can detect equality;
* `p`: principal tier;
* `q`: input for residuals;
* `h`: enhancement (compactly embeds into `p`);
* `t`: smoothing target.

`p`, `q` are as in `Clean`. Some gauges can coincide.
-/

structure Ladder (l p q h t : Gauge E) : Prop where
  lower : Banach l
  base : Banach p
  input : q.Valid
  higher : Banach h
  top : t.Valid
  low : (p.op l).mem id
  down : (q.op p).mem id
  high : (h.op q).mem id
  compact (C : ℝ) : p.Compact {x | h x C}

/-- Hypotheses on the decomposition into a fast part H and a smoothing
part A - H. -/
structure Chilled (l p q h t : Gauge E) (A H : Module.End ℝ E) (r M : ℝ) : Prop where
  smooth : p.op t ⇑(A - H) M
  weak : Decay p l H r M
  mid : Decay q p H r M
  strong : Decay t h H r M

class Cold : Prop where
  compactPast {E : Type} [AddCommGroup E] [Module ℝ E]
    {l p q h t : Gauge E} {A H : Hy (Module.End ℝ E)} {M : Hy ℝ} {r s : ℝ}
    (lad : Ladder l p q h t) (hr : r < s)
    (chill : Ev (Chilled l p q h t A H r M)) (hM : M ≲ 1) :
    CompactPast p q A s

section

variable {l h t : Gauge E} {H : Module.End ℝ E}

theorem Chilled.clean [Cold] (chill : Chilled l p q h t A H r M)
    (lad : Ladder l p q h t) (hr : r < s)
    (hp : (p.op p).mem A) (hq : (q.op q).mem A) :
    Clean p q A s :=
  ⟨lad.base.valid, lad.input, lad.base.sep, lad.base.complete, lad.down, hp, hq,
    Cold.compactPast lad hr (.of_forall chill) (.const _)⟩

end

/-! ## The dichotomy -/

/-- No eigenvector with eigenvalue `z`. -/
@[expose] def Avoid (p : Gauge E) (A : Module.End ℝ E) (z : ℂ) : Prop :=
  ∀ x, p.cx.mem x → z • x = Cx.map A x → x = 0

/-- Conclusions available at any rate strictly above a clean threshold,
even without a gap there. -/
structure Ancient (p q : Gauge E) (A : Module.End ℝ E) (s : ℝ) : Prop where
  fd : FiniteDimensional ℝ (Past p A s)
  bij : Set.BijOn A ↑(Past p A s) ↑(Past p A s)
  higher : ∀ ⦃x⦄, x ∈ Past p A s → q.mem x
  unique : ∀ ⦃x⦄, (past p s).mem x → defect A x = 0 → x 0 = 0 → x = 0
  eigen {z : ℂ} (hz : exp s ≤ ‖z‖) {x}
    (hx : p.cx.mem x) (e : z • x = Cx.map A x) :
    x ∈ Cx.subspace (Past p A s)
  zero_iff : Past p A s = ⊥ ↔ ∀ z, exp s ≤ ‖z‖ → Avoid p A z
  gap_iff : Gap p A s ↔ ∀ z, exp s = ‖z‖ → Avoid p A z

/-- Splitting, including estimates at the gap rate. -/
structure Split (p q : Gauge E) (A : Module.End ℝ E) (s M : ℝ) : Prop
    extends Ancient p q A s where
  gap : Gap p A s
  green_bound : (full q s).op (full p s) (green p A s) M
  green_solves {f} (hf : (full q s).mem f) :
    defect A (green p A s f) = f
  projects : Projects p A s (proj p A s)
  proj_bound : q.op p (proj p A s) M
  stable {v} (hv : q.mem v) :
    v - proj p A s v ∈ Stable p A s
  comm {v} (hv : q.mem v) :
    proj p A s (A v) = A (proj p A s v)
  stable_bound {v C} (hv : q v C) (n : ℕ) :
    p ((A ^ n) (v - proj p A s v)) (M * C * weight s n)
  backward_bound {x C} (hx : (past p s).mem x) (hom : defect A x = 0)
    (hend : p (x 0) C) :
    past p s x (M * C)
  tilt {z : ℂ} (hz : exp s ≤ ‖z‖) {f C} (hf : q.cx f C) :
    ∃ x ∈ Cx.subspace (Stable p A s),
      z • x - Cx.map A x = f - Cx.map (proj p A s) f ∧ p.cx x (M * C)
  frame : ∃ (n : ℕ) (f : Frame E n), Frames p A s f
  frame_of {n : ℕ} (basis : (Fin n → ℝ) →ₗ[ℝ] E) (hi : Function.Injective basis)
    (hr : basis.range = Past p A s) :
    ∃ f : Frame E n, Frames p A s f ∧ f.emb = basis

/-- Stability of the splitting (including rank, strong continuity
of projections and uniform estimates). -/
structure SplitLimit (p q : Gauge E) (A : Module.End ℝ E) (s : ℝ)
    (A' : Hy (Module.End ℝ E)) (s' : Hy ℝ) : Prop where
  bound : ∃ M : ℝ, Ev (Split p q A' s' M)
  rank : Ev (Module.finrank ℝ (Past p A' s') = Module.finrank ℝ (Past p A s))
  proj_near {v : E} (hv : q.mem v) :
    proj p A' s' v - proj p A s v ≺₀g[p] 1

class Dichotomy : Prop where
  ancient {E : Type} [AddCommGroup E] [Module ℝ E]
    {p q : Gauge E} {A : Module.End ℝ E} {r s : ℝ}
    (hc : Clean p q A r) (hrs : r < s) : Ancient p q A s
  gaps {E : Type} [AddCommGroup E] [Module ℝ E]
    {p q : Gauge E} {A : Module.End ℝ E} {r s t : ℝ}
    (hc : Clean p q A r) (hrs : r ≤ s) (hst : s < t) :
    ∃ u v, s < u ∧ u < v ∧ v < t ∧ Gap p A u ∧ Gap p A v ∧
      Past p A u = Past p A v
  split {E : Type} [AddCommGroup E] [Module ℝ E]
    {p q : Gauge E} {A : Module.End ℝ E} {r s : ℝ}
    (hc : Clean p q A r) (hrs : r < s) (hg : Gap p A s) :
    ∃ M, Split p q A s M
  splitLimit {E : Type} [AddCommGroup E] [Module ℝ E]
    {p q : Gauge E} {A : Module.End ℝ E} {r s : ℝ}
    {A' : Hy (Module.End ℝ E)} {s' : Hy ℝ}
    (hc : CleanLimit p q A r A') (hrs : r < s) (hg : Gap p A s)
    (hs' : s' - s ≺₀ 1) :
    SplitLimit p q A s A' s'

namespace Clean

export Dichotomy (ancient gaps split)

end Clean

namespace CleanLimit

export Dichotomy (splitLimit)

end CleanLimit

/-! ## Conveniences -/

theorem gap_of_zero (h : Past p A s = ⊥) : Gap p A s := by
  rw [Gap, h]
  exact disjoint_bot_left

theorem Split.nonneg (h : Split p q A s M) : 0 ≤ M :=
  h.green_bound.1

theorem Split.green_eq (h : Split p q A s M)
    {f C} (hf : full q s f C) :
    full p s (green p A s f) (M * C) ∧ defect A (green p A s f) = f :=
  ⟨h.green_bound.2 hf, h.green_solves ⟨_, hf⟩⟩

theorem Split.impulse_frame {n} {f : Frame E n} (h : Split p q A s M)
    (hf : Frames p A s f) {v} (hv : q.mem v) :
    f.emb (f.get v) = proj p A s v := by
  have he := hf.kill _ (h.stable hv)
  rw [map_sub, sub_eq_zero] at he
  rw [he]
  exact hf.emb_get (h.projects.mem _)

theorem Clean.limit (h : Clean p q A r) : CleanLimit p q A r A where
  clean := h
  ev := .of_forall h
  bound := by
    obtain ⟨_, hb⟩ := h.bound
    exact ⟨_, .of_forall hb, Budget.bound_base.mpr (.const _)⟩
  near v _ := by
    simp only [sub_self]
    exact ⟨_, .of_forall h.vp.zero, Budget.little_base.mpr .zero⟩
  cp := h.cp

theorem SplitLimit.gap {A' : Hy (Module.End ℝ E)} {s' : Hy ℝ}
    (h : SplitLimit p q A s A' s') : Ev (Gap p A' s') :=
  let ⟨_, he⟩ := h.bound
  he.mono fun h => h.gap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Green
