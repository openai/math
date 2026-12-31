module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Quad
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Secant
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps

/-!
# Pairs of secants of fields

Consider a quadruple `f` of fields (maps, possibly defined only locally). We write
`θ.HasDefectAt k f f₀ d x` if locally around the point `x` (ordinary neighborhood):

* Each field tends to `f₀` in Cᵏ.
* Each of the two difference quotients at scale `θ` has a limit in Cᵏ.
* The discrepancy (defect) between those limits equals `d`.

The case `d = 0` we call `SmoothAt` in analogy with `Quad.Smooth`. Such convergence
is useful for proving C¹ dependence on parameters: one can work with pairs of
secants in the parameter space having matching base and direction at standard
part. Then, in each dependent variable, one aims to kill the defect. For
example, it can often be identified as a solution of a linear homogeneous
equation and hence zero by uniqueness.

* `ascoli`: compactness from one higher derivative; existence of such limits
  (`limitFn` and `deltaFn`).
* `andThen`, `fderiv_right`, `loose`, `eval`: composition, differentiation,
  evaluation at a fixed or moving point, with defect propagation in each case.

Usage:
* `h : θ.FieldBounds (k+1) f x`: absolute bounds and pair increments O(ε)
  through order k+1 in a neighborhood.
* `h.ascoli` with local pointwise proximity at order zero gives
  `θ.HasDefectAt k f (Quad.limitFn f) (θ.deltaFn f) x`.
* `h.smoothAt` with `∀ᶠ y in 𝓝 x, θ.Smooth (fun a => f a y)` gives
  `θ.SmoothAt k f (Quad.limitFn f) x`.
* For `SmoothAt`, dot notation has zero-defect-specialized rules;
  use `.hasDefectAt` to switch back.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Quad

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open Filter SmoothBranching.Ultra Topology SmoothBranching.PRS
open scoped ContDiff

variable (θ : Quad)
  {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def limitFn {X : Type*} (f : Hy (Four → X → F)) (x : X) : F :=
  limit (fun a => f a x)

def secFn {X : Type*} (f : Hy (Four → X → F)) (i : Bool) (x : X) : F :=
  θ.sec (fun a => f a x) i

def deltaFn {X : Type*} (f : Hy (Four → X → F)) (x : X) : F :=
  θ.delta (fun a => f a x)

/-- Local Cᵏ convergence of a pair of secants, with base and defect identified. -/
structure HasDefectAt (k : ℕ) (f : Hy (Four → E → F)) (f₀ d : E → F) (x : E) : Prop where
  germ : ∀ᶠ y in 𝓝 x, ∀ i : Bool,
    SecantAt k uf (@θ.ε) (fun j => @f j (i, false)) (fun j => @f j (i, true)) f₀ (θ.secFn f i) y
  defect : θ.deltaFn f =ᶠ[𝓝 x] d

/-- `HasDefectAt` with zero defect. -/
abbrev SmoothAt (k : ℕ) (f : Hy (Four → E → F)) (f₀ : E → F) (x : E) : Prop :=
  θ.HasDefectAt k f f₀ 0 x

variable {θ} {k m : ℕ} {f : Hy (Four → E → F)} {f₀ d : E → F} {x : E}

lemma step (θ : Quad) : SecantStep uf (@θ.ε) :=
  ⟨θ.pos.mono fun hp => hp.ne', near_zero_iff.mpr θ.small⟩

namespace HasDefectAt
open SmoothBranching.Extensions

variable (hf : θ.HasDefectAt k f f₀ d x)
include hf

lemma eventually : ∀ᶠ y in 𝓝 x, θ.HasDefectAt k f f₀ d y := by
  filter_upwards [eventually_eventually_nhds.mpr hf.germ, eventually_eventually_nhds.mpr hf.defect]
    with _ h h' using ⟨h, h'⟩

lemma of_le (hm : m ≤ k) : θ.HasDefectAt m f f₀ d x :=
  ⟨hf.germ.mono fun _ h i => (h i).of_le (Nat.cast_le.mpr hm), hf.defect⟩

lemma secant (i : Bool) :
    SecantAt k uf (@θ.ε) (fun j => @f j (i, false)) (fun j => @f j (i, true))
      f₀ (θ.secFn f i) x :=
  hf.germ.self_of_nhds i

lemma base (a : Four) : TendsCAt k uf (fun j => @f j a) f₀ x := by
  rcases a with ⟨i, _|_⟩
  · exact (hf.secant i).base
  · exact (hf.secant i).right

lemma cd : ContDiffAt ℝ k f₀ x := (hf.base (false, false)).contDiffAt

lemma near (a : Four) : Near (𝓝 (f₀ x)) (f a x) :=
  (hf.base a).tendsto_apply tendsto_const_nhds

lemma limit_eq : limit (fun a => f a x) = f₀ x :=
  limit_eq_of_near (hf.near _)

lemma limitFn_eq : limitFn f =ᶠ[𝓝 x] f₀ :=
  hf.eventually.mono fun _ h => h.limit_eq

lemma loose : θ.Loose (fun a => f a x) where
  near a := by rw [hf.limit_eq]; exact hf.near a
  secant i := (hf.secant i).tendsto_slope

lemma delta_eq : θ.delta (fun a => f a x) = d x :=
  hf.defect.eq_of_nhds

lemma smooth_iff : θ.Smooth (fun a => f a x) ↔ d x = 0 := by
  rw [← hf.delta_eq]
  exact ⟨fun h => h.zero, fun h => ⟨hf.loose, h⟩⟩

lemma double :
    TendsCAt k uf (fun j y => @θ.slope _ _ _ f true j y - @θ.slope _ _ _ f false j y) d x :=
  ((hf.secant true).slope.sub (hf.secant false).slope).congr (.of_forall fun _ => rfl) hf.defect

lemma cd_defect : ContDiffAt ℝ k d x := hf.double.contDiffAt

lemma congr_lim {g₀ d' : E → F} (h : f₀ =ᶠ[𝓝 x] g₀) (h' : d =ᶠ[𝓝 x] d') :
    θ.HasDefectAt k f g₀ d' x :=
  ⟨by
    filter_upwards [hf.germ, h.eventually_nhds] with y hy h i using (hy i).congr_lim h .rfl,
   hf.defect.trans h'⟩

lemma smoothAt (h : ∀ᶠ y in 𝓝 x, θ.Smooth (fun a => f a y)) :
    θ.SmoothAt k f f₀ x :=
  hf.congr_lim .rfl (by
    filter_upwards [hf.eventually, h] with y hf h using hf.smooth_iff.mp h)

lemma canon : θ.HasDefectAt k f (limitFn f) (θ.deltaFn f) x :=
  hf.congr_lim hf.limitFn_eq.symm hf.defect.symm

omit hf

lemma smooth (hf : θ.HasDefectAt k f f₀ 0 x) : θ.Smooth (fun a => f a x) :=
  hf.smooth_iff.mpr rfl

/-- To show `HasDefectAt` it suffices to identify two candidate slopes locally. -/
lemma of_secant (v : Bool → E → F)
    (h : ∀ᶠ y in 𝓝 x, ∀ i : Bool, SecantAt k uf (@θ.ε)
      (fun j => @f j (i, false)) (fun j => @f j (i, true)) f₀ (v i) y)
    (hd : (fun y => v true y - v false y) =ᶠ[𝓝 x] d) :
    θ.HasDefectAt k f f₀ d x := by
  have eq : ∀ᶠ y in 𝓝 x, ∀ i, θ.secFn f i y = v i y :=
    h.mono fun _ h i => sec_eq_of_near (h i).tendsto_slope
  constructor
  · filter_upwards [h, eventually_eventually_nhds.mpr eq] with y h eq i
    exact (h i).congr_lim .rfl (eq.mono fun _ h => (h i).symm)
  · filter_upwards [eq, hd] with y eq hd
    exact (congrArg₂ (· - ·) (eq true) (eq false)).trans hd

private lemma persist {X : Type*} [TopologicalSpace X] {z : X} {p : UIdx × X → Prop}
    (h : ∀ᶠ z in uf ×ˢ 𝓝 z, p z) :
    ∀ᶠ y in 𝓝 z, ∀ᶠ z in uf ×ˢ 𝓝 y, p z := by
  obtain ⟨_, h₁, _, h₂, h⟩ := eventually_prod_iff.mp h
  exact (eventually_eventually_nhds.mpr h₂).mono fun _ h₂ =>
    eventually_prod_iff.mpr ⟨_, h₁, _, h₂, h⟩

include hf in
lemma congr {g : Hy (Four → E → F)}
    (he : ∀ a, ∀ y : Hy E, Near (𝓝 x) y → Ev (f a y = g a y)) :
    θ.HasDefectAt k g f₀ d x := by
  refine of_secant (θ.secFn f) ?_ hf.defect
  filter_upwards [hf.germ,
    eventually_all.mpr fun a => persist
      ((eventually_prod_near (fun y => f a y = g a y)).mpr (he a))]
    with y hf he i
  exact (hf i).congr_eventually (he _) (he _)

/-! ## Operations -/

lemma fixed (hc : ContDiffAt ℝ k f₀ x) :
    θ.SmoothAt k (fun _ => f₀) f₀ x :=
  of_secant (fun _ _ => 0) ((hc.eventually (by simp)).mono fun _ hc _ => .fixed θ.step hc)
    (.of_forall fun _ => sub_self _)

lemma const {q : Hy (Four → F)} (hq : θ.Loose q) :
    θ.HasDefectAt k (fun a _ => q a) (fun _ => limit q) (fun _ => θ.delta q) x :=
  of_secant (fun i _ => θ.sec q i)
    (.of_forall fun _ i => .const θ.step (hq.near _) (hq.secant i)) .rfl

include hf

lemma prodMk {g : Hy (Four → E → G)} {g₀ d' : E → G} (hg : θ.HasDefectAt k g g₀ d' x) :
    θ.HasDefectAt k (fun a y => (f a y, g a y))
      (fun y => (f₀ y, g₀ y)) (fun y => (d y, d' y)) x :=
  of_secant (fun i y => (θ.secFn f i y, θ.secFn g i y))
    ((hf.germ.and hg.germ).mono fun _ h i => (h.1 i).prodMk (h.2 i))
    ((hf.defect.and hg.defect).mono fun _ h => Prod.ext h.1 h.2)

lemma clm (L : F →L[ℝ] G) :
    θ.HasDefectAt k (fun a y => L (f a y)) (fun y => L (f₀ y)) (fun y => L (d y)) x :=
  of_secant (fun i y => L (θ.secFn f i y))
    (hf.germ.mono fun _ h i => (h i).clm L)
    (hf.defect.mono fun _ h => (map_sub L _ _).symm.trans (congrArg L h))

@[elab_without_expected_type]
lemma andThen [CompleteSpace G] {g : Hy (Four → F → G)} {g₀ d' : F → G}
    (hg : θ.HasDefectAt m g g₀ d' (f₀ x)) (hm : k + 1 ≤ m) :
    θ.HasDefectAt k (fun a y => g a (f a y)) (fun y => g₀ (f₀ y))
      (fun y => fderiv ℝ g₀ (f₀ y) (d y) + d' (f₀ y)) x := by
  refine of_secant (fun i y => fderiv ℝ g₀ (f₀ y) (θ.secFn f i y) + θ.secFn g i (f₀ y)) ?_ ?_
  · filter_upwards [hf.germ, hf.cd.continuousAt.eventually hg.germ] with _ hf hg i
    exact (hf i).andThen (hg i) (by exact_mod_cast hm) (by simp)
  · filter_upwards [hf.defect, hf.cd.continuousAt.eventually hg.defect] with y hf hg
    rw [add_sub_add_comm, ← map_sub]
    exact congrArg₂ _ (congrArg _ hf) hg

@[elab_without_expected_type]
lemma post [CompleteSpace G] {g : F → G} {n : ℕ∞ω}
    (hg : ContDiffAt ℝ n g (f₀ x)) (hn : k + 1 ≤ n) :
    θ.HasDefectAt k (fun a y => g (f a y)) (fun y => g (f₀ y))
      (fun y => fderiv ℝ g (f₀ y) (d y)) x := by
  simpa only [Pi.zero_apply, add_zero] using
    hf.andThen (fixed (hg.of_le (by simpa using hn))) le_rfl

lemma fderiv_right (hm : m + 1 ≤ k) :
    θ.HasDefectAt m (fun a => fderiv ℝ (f a)) (fderiv ℝ f₀) (fderiv ℝ d) x := by
  refine of_secant (fun i => fderiv ℝ (θ.secFn f i))
    (hf.germ.mono fun _ h i => (h i).fderiv_right (by exact_mod_cast hm)) ?_
  filter_upwards [hf.germ, hf.defect.fderiv (𝕜 := ℝ)] with y h hd
  rw [← hd]
  have h' (i) := (h i).slope.contDiffAt.differentiableAt
    (by exact_mod_cast (show k ≠ 0 by omega))
  exact (fderiv_sub (h' true) (h' false)).symm

lemma iteratedFDeriv_right {n : ℕ} (hm : m + n ≤ k) :
    θ.HasDefectAt m (fun a => iteratedFDeriv ℝ n (f a))
      (iteratedFDeriv ℝ n f₀) (iteratedFDeriv ℝ n d) x := by
  refine of_secant (fun i => iteratedFDeriv ℝ n (θ.secFn f i))
    (hf.germ.mono fun _ h i => (h i).iteratedFDeriv_right (by exact_mod_cast hm)) ?_
  filter_upwards [hf.germ, hf.defect.iteratedFDeriv ℝ n] with y h hd
  rw [← hd]
  have h' (i) := (h i).slope.contDiffAt.of_le (Nat.cast_le.mpr (show n ≤ k by omega))
  exact (iteratedFDeriv_sub_apply (h' true) (h' false)).symm

omit hf

@[elab_without_expected_type]
lemma pre {w : G} {g : G → E} (hf : θ.HasDefectAt k f f₀ d (g w)) (hg : ContDiffAt ℝ k g w) :
    θ.HasDefectAt k (fun a y => f a (g y)) (fun y => f₀ (g y)) (fun y => d (g y)) w := by
  refine of_secant (fun i y => θ.secFn f i (g y)) ?_ (hg.continuousAt.eventually hf.defect)
  filter_upwards [hg.continuousAt.eventually hf.germ, hg.eventually (by simp)] with y hf hg i
  exact (hf i).pre hg.tendsCAt

variable {q : Hy (Four → E)}

/-- Standard part of evaluation at moving point. -/
lemma limit_eval (hf : θ.HasDefectAt k f f₀ d (limit q)) (hq : θ.Loose q) :
    limit (fun a => f a (q a)) = f₀ (limit q) :=
  limit_eq_of_near ((hf.base _).tendsto_apply (hq.near _))

section
variable [CompleteSpace F]

private lemma evaluation (hf : θ.HasDefectAt k f f₀ d (limit q)) (hk : 1 ≤ k) (hq : θ.Loose q) :
    θ.HasDefectAt 0 (fun a (_ : ℝ) => f a (q a)) (fun _ => f₀ (limit q))
      (fun _ => fderiv ℝ f₀ (limit q) (θ.delta q) + d (limit q)) 0 :=
  (const hq).andThen hf hk

lemma eval (hf : θ.HasDefectAt k f f₀ d (limit q)) (hk : 1 ≤ k) (hq : θ.Loose q) :
    θ.Loose (fun a => f a (q a)) :=
  (hf.evaluation hk hq).loose

lemma delta_eval (hf : θ.HasDefectAt k f f₀ d (limit q)) (hk : 1 ≤ k) (hq : θ.Loose q) :
    θ.delta (fun a => f a (q a)) =
      fderiv ℝ f₀ (limit q) (θ.delta q) + d (limit q) :=
  (hf.evaluation hk hq).delta_eq

end

end HasDefectAt

namespace SmoothAt

@[elab_without_expected_type]
lemma pre {w : G} {g : G → E} (hf : θ.SmoothAt k f f₀ (g w)) (hg : ContDiffAt ℝ k g w) :
    θ.SmoothAt k (fun a y => f a (g y)) (fun y => f₀ (g y)) w :=
  HasDefectAt.pre hf hg

lemma eval [CompleteSpace F] {q : Hy (Four → E)}
    (hf : θ.SmoothAt k f f₀ (limit q)) (hk : 1 ≤ k) (hq : θ.Smooth q) :
    θ.Smooth (fun a => f a (q a)) := by
  refine ⟨HasDefectAt.eval hf hk hq.toLoose, ?_⟩
  rw [hf.delta_eval hk hq.toLoose, hq.zero, map_zero, zero_add]
  rfl

lemma const {q : Hy (Four → F)} (hq : θ.Smooth q) :
    θ.SmoothAt k (fun a _ => q a) (fun _ => limit q) x := by
  simpa only [hq.zero] using! HasDefectAt.const (k := k) (x := x) hq.toLoose

lemma fixed (hc : ContDiffAt ℝ k f₀ x) :
    θ.SmoothAt k (fun _ => f₀) f₀ x :=
  HasDefectAt.fixed hc

variable (hf : θ.SmoothAt k f f₀ x)
include hf

lemma hasDefectAt : θ.HasDefectAt k f f₀ 0 x := hf

lemma of_le (hm : m ≤ k) : θ.SmoothAt m f f₀ x := HasDefectAt.of_le hf hm

lemma eventually : ∀ᶠ y in 𝓝 x, θ.SmoothAt k f f₀ y :=
  HasDefectAt.eventually hf

lemma congr {g : Hy (Four → E → F)}
    (he : ∀ a, ∀ y : Hy E, Near (𝓝 x) y → Ev (f a y = g a y)) :
    θ.SmoothAt k g f₀ x :=
  HasDefectAt.congr hf he

lemma congr_lim {g₀ : E → F} (h : f₀ =ᶠ[𝓝 x] g₀) :
    θ.SmoothAt k f g₀ x :=
  HasDefectAt.congr_lim hf h .rfl

lemma canon : θ.SmoothAt k f (limitFn f) x := hf.congr_lim hf.limitFn_eq.symm

lemma prodMk {g : Hy (Four → E → G)} {g₀ : E → G} (hg : θ.SmoothAt k g g₀ x) :
    θ.SmoothAt k (fun a y => (f a y, g a y)) (fun y => (f₀ y, g₀ y)) x :=
  HasDefectAt.prodMk hf hg

lemma clm (L : F →L[ℝ] G) :
    θ.SmoothAt k (fun a y => L (f a y)) (fun y => L (f₀ y)) x := by
  simpa only [Pi.zero_apply, map_zero] using! HasDefectAt.clm hf L

@[elab_without_expected_type]
lemma andThen [CompleteSpace G] {g : Hy (Four → F → G)} {g₀ : F → G}
    (hg : θ.SmoothAt m g g₀ (f₀ x)) (hm : k + 1 ≤ m) :
    θ.SmoothAt k (fun a y => g a (f a y)) (fun y => g₀ (f₀ y)) x := by
  simpa only [Pi.zero_apply, map_zero, add_zero] using! HasDefectAt.andThen hf hg hm

@[elab_without_expected_type]
lemma post [CompleteSpace G] {g : F → G} {n : ℕ∞ω}
    (hg : ContDiffAt ℝ n g (f₀ x)) (hn : k + 1 ≤ n) :
    θ.SmoothAt k (fun a y => g (f a y)) (fun y => g (f₀ y)) x :=
  hf.andThen (fixed (hg.of_le (by simpa using hn))) le_rfl

lemma fderiv_right (hm : m + 1 ≤ k) :
    θ.SmoothAt m (fun a => fderiv ℝ (f a)) (fderiv ℝ f₀) x := by
  simpa only [fderiv_zero] using HasDefectAt.fderiv_right hf hm

lemma iteratedFDeriv_right {n : ℕ} (hm : m + n ≤ k) :
    θ.SmoothAt m (fun a => iteratedFDeriv ℝ n (f a)) (iteratedFDeriv ℝ n f₀) x := by
  simpa only [iteratedFDeriv_zero] using HasDefectAt.iteratedFDeriv_right hf hm

end SmoothAt

/-! ## Ascoli -/

/-- Bounds in a neighborhood, including on both secant increments, expressed on the halo.
Note that `ascoli` loses an order: use bounds through `k + 1` for convergence through `k`. -/
structure FieldBounds (θ : Quad) (k : ℕ) (f : Hy (Four → E → F)) (x : E) : Prop where
  base (a) (y : Hy E) : Near (𝓝 x) y →
    Ev (ContDiffAt ℝ k (f a) y) ∧ jnorm k (f a) y ≲ 1
  rate (i) (y : Hy E) : Near (𝓝 x) y →
    jnorm k (f (i, true) - f (i, false)) y ≲ θ.ε

namespace FieldBounds

lemma slope (h : θ.FieldBounds k f x) (i : Bool) (y : Hy E) (hy : Near (𝓝 x) y) :
    Ev (ContDiffAt ℝ k (θ.slope f i) y) ∧ jnorm k (θ.slope f i) y ≲ 1 := by
  have hc := (h.base (i, true) y hy).1.and (h.base (i, false) y hy).1
  refine ⟨hc.mono fun hc => (hc.1.sub hc.2).const_smul _, ?_⟩
  exact (Bound.of_ev_eq (hc.mono fun hc => jnorm_const_smul θ.ε⁻¹ (hc.1.sub hc.2))).trans
    (((Bound.refl _).mul (h.rate i y hy)).trans (.of_ev_eq (θ.pos.mono fun hp => by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne'])))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

private lemma compact (u : Hy (E → F))
    (h : ∀ y : Hy E, Near (𝓝 x) y →
      Ev (ContDiffAt ℝ (k + 1 : ℕ) u y) ∧ jnorm (k + 1) u y ≲ 1) :
    ∃ g : E → F, ∀ᶠ y in 𝓝 x, TendsCAt k uf @u g y := by
  obtain ⟨C, _, s, hs, hb⟩ := uniformizeBound_near (fun _ => True) (jnorm (k + 1) u)
    (fun _ => 1) (fun y hy _ => (h y hy).2)
  have hu : ∀ᶠ z in uf ×ˢ 𝓝 x,
      ContDiffAt ℝ (k + 1) (@u z.1) z.2 ∧ jnorm (k + 1) (@u z.1) z.2 ≤ C := by
    refine (eventually_prod_near (l := 𝓝 x)
      (fun z => ContDiffAt ℝ (k + 1) u z ∧ jnorm (k + 1) u z ≤ C)).mpr fun y hy => ?_
    filter_upwards [(h y hy).1, hb, hy.mem hs] with _ hc hb hs
    rw [Nat.cast_add, Nat.cast_one] at hc
    exact ⟨hc, (le_abs_self _).trans (by simpa using hb y hs trivial)⟩
  exact ⟨_, (HasDefectAt.persist hu).mono fun _ h => .ascoli h⟩

/-- If the bases of both secants agree pointwise at standard part, there is a
common Cᵏ limit and both secant quotient fields converge in Cᵏ as well.
The resulting defect field can be evaluated and differentiated as above. -/
theorem ascoli (h : θ.FieldBounds (k + 1) f x)
    (hc : ∀ᶠ y in 𝓝 x, ‖f (true, false) y - f (false, false) y‖ ≺ 1) :
    θ.HasDefectAt k f (limitFn f) (θ.deltaFn f) x := by
  choose g hg using fun i : Bool => compact _ (h.base (i, false))
  choose v hv using fun i => compact _ (h.slope i)
  have eq : g true =ᶠ[𝓝 x] g false := by
    filter_upwards [hg true, hg false, hc] with y h₁ h₂ hc
    have lim : Near (𝓝 (g true y)) (f (true, false) y) :=
      h₁.tendsto_apply tendsto_const_nhds
    exact (lim.trans_dist (y := f (false, false) y) (by
        simpa only [dist_eq_norm, near_zero_iff] using hc)).unique
      (h₂.tendsto_apply tendsto_const_nhds)
  refine HasDefectAt.canon (f₀ := g false) (d := fun y => v true y - v false y)
    (.of_secant v ?_ .rfl)
  refine eventually_all.mpr fun i => ?_
  filter_upwards [hg i, hv i, eq.eventually_nhds] with y hgv hv he
  exact ⟨θ.step, hgv.congr (.of_forall fun _ => rfl) (by cases i; rfl; exact he), hv⟩

theorem ascoli_of_near (h : θ.FieldBounds (k + 1) f x)
    (hc : ∀ᶠ y in 𝓝 x, ∀ a, Near (𝓝 (f₀ y)) (f a y)) :
    θ.HasDefectAt k f f₀ (θ.deltaFn f) x := by
  refine (h.ascoli (hc.mono fun y hy => ?_)).congr_lim
    (hc.mono fun _ hy => limit_eq_of_near (hy _)) .rfl
  simpa only [sub_self, norm_zero, near_zero_iff] using
    ((hy (true, false)).sub (hy (false, false))).norm

/-- Promoting pointwise smoothness to smoothness in Cᵏ. -/
theorem smoothAt (h : θ.FieldBounds (k + 1) f x)
    (hc : ∀ᶠ y in 𝓝 x, θ.Smooth (fun a => f a y)) :
    θ.SmoothAt k f (limitFn f) x :=
  (h.ascoli_of_near (hc.mono fun _ hy => hy.near)).smoothAt hc

end FieldBounds

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Quad
