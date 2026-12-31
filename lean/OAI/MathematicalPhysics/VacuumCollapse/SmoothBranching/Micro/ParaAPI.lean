module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaDefs

/-!
# Inward operators: main interface

Here ordinary (not hyper) theorems with the main
estimates, assuming the contract `ParaAPI`. Further files:
* `Basic` for elementary lemmas and additional wrappers.
* `Ultra` for hyper estimates.
* `PDOAPI` for symbol comparisons.
* Physical and nonlinear interfaces.

Weights use `sob s` / `vsob s`. Constants in estimates here are uniform, in
particular for moving domains and scales but keeping the stencil fixed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

open Filter Set Topology MeasureTheory
open scoped ComplexConjugate Matrix.Norms.Elementwise

/-- Range for the (true product − paraproduct) error.
Coefficient regularity r; input s, output t, coarse-scale gain σ. -/
structure ParaGain (n : ℕ) (r s t σ : ℝ) : Prop where
  reg : n + 3 ≤ r
  lo : 0 ≤ σ
  hi : σ ≤ 1
  output : 0 ≤ t
  top : t ≤ r - 2 * σ
  gain : t - s + σ ≤ 0.8 * (r - n - 1)

/-- Main estimates for inward operators. -/
class ParaAPI : Prop where
  -- Vanishing
  gone_analyze_iff {n : ℕ} {O : Set (V n)} (hO : TorOpen O)
    {f : V n → ℂ} (hp : TPer f) (hc : Continuous f) :
    Gone O (analyze f) ↔ EqOn f 0 O

  vanish_vanalyze_iff {n : ℕ} {O : Set (V n)} (hO : TorOpen O)
    {I : Type} {f : V n → I → ℂ} (hp : TPer f) (hc : Continuous f) :
    Vanish O (vanalyze f) ↔ EqOn f 0 O

  gone_diff {n : ℕ} {O : Set (V n)} {u : Arr (Λ n)}
    (h : Gone O u) (i : Fin n) : Gone O (diffOp i u)

  vanish_diff {n : ℕ} {O : Set (V n)} {I : Type} {u : FSeq n I}
    (h : Vanish O u) (i : Fin n) : Vanish O (vdiffOp i u)

  -- Geometry
  /-- Prescribe a condition on all sampling displacements. -/
  exists_stencil_cone {n : ℕ} (R : V n → V n → Prop)
    (hshift : ∀ x k y, R (x + grid k) y ↔ R x y)
    (hlocal : ∀ x, ∃ v ∈ 𝓝 x, ∃ c, ∃ r : ℝ, 0 < r ∧
      ∀ z ∈ v, ∀ y ∈ Metric.ball c r, ∀ t ∈ Ioc (0 : ℝ) 1, R z (t • y))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ st : Stencil n, st.Narrow ε ∧ ∀ i, ∀ x ∈ (st.patch i).buffer,
      ∀ y ∈ (st.patch i).dirs, ∀ t ∈ Ioc (0 : ℝ) 1, R x (t • y)

  /-- Simultaneous stencil with arbitrarily narrow cones, given local cone
  criterion. Filter version to also handle e.g. hyperfamilies of domains. -/
  exists_stencil_eventually {n : ℕ} {A : Type} (l : Filter A)
    (R : A → Set (V n) → Set (V n) → Prop)
    (hd : ∀ᶠ a in l, ∀ O U, R a O U →
      TorOpen O ∧ ∀ (x : V n) (k : Λ n), x + grid k ∈ U ↔ x ∈ U)
    (hlocal : ∀ x : V n, ∃ v ∈ 𝓝 x, ∃ c : V n, ∃ r : ℝ, 0 < r ∧
      ∀ᶠ a in l, ∀ O U, R a O U → ∀ z ∈ v ∩ U, ∀ y ∈ Metric.ball c r,
        ∀ t ∈ Ioc (0 : ℝ) 1, z + t • y ∈ O)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ st : Stencil n, st.Narrow ε ∧ ∀ᶠ a in l, ∀ O U, R a O U → st.Samples O U

  -- Smoothing
  component_bd {I J : Type} (K : Type) {w : Wt I} {v : Wt J} {a : Op I J} {r : ℝ}
    (ha : Bd w v a r) :
    Bd w.fiber v.fiber (componentOp (K := K) a) r

  bd_ssmooth {n : ℕ} (st : Stencil n) {s t : ℝ} (h : s ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, Bd (sob s) (sob t) (st.ssmooth k) (C * dyad k ^ (t - s))

  bd_sub_ssmooth {n : ℕ} (st : Stencil n) {s t : ℝ} (h : t ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, Bd (sob s) (sob t)
      (LinearMap.id - st.ssmooth k) (C * dyad k ^ (t - s))

  tendsto_ssmooth {n : ℕ} (st : Stencil n) {s : ℝ} {u : Arr (Λ n)}
    (h : Fits (sob s) u) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, Ball (sob s) (st.ssmooth k u - u) ε

  tendsto_smooth {n : ℕ} (st : Stencil n) {s : ℝ} {I : Type} [Fintype I]
    {u : FSeq n I} (h : Fits (vsob s) u) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, Ball (vsob s) (st.smooth k u - u) ε

  flip_ssmooth {n : ℕ} (st : Stencil n) (k : ℕ) (u : Arr (Λ n)) :
    flipConj (st.ssmooth k u) = st.ssmooth k (flipConj u)

  rapid_ssmooth {n : ℕ} (st : Stencil n) (k : ℕ) {u : Arr (Λ n)}
    (hu : Distr u) : Rapid (st.ssmooth k u)

  rapid_smooth {n : ℕ} (st : Stencil n) (k : ℕ) {I : Type} {u : FSeq n I}
    (hu : VDistr u) : VRapid (st.smooth k u)

  support_ssmooth {n : ℕ} {st : Stencil n} {O U : Set (V n)}
    (h : st.Samples O U) (k : ℕ) {u : Arr (Λ n)} (hu : Gone O u) :
    tsupport (synth (st.ssmooth k u)) ⊆ Uᶜ

  gone_ssmooth {n : ℕ} {st : Stencil n} {O U : Set (V n)}
    (h : st.Samples O U) (k : ℕ) {u : Arr (Λ n)} (hu : Gone O u) :
    Gone U (st.ssmooth k u)

  /-- For inward O, vanishing there pairs to zero with vanishing on its exterior. -/
  pair_gone {n : ℕ} {st : Stencil n} {O : Set (V n)} (h : st.Inward O) {s : ℝ}
    {u v : Arr (Λ n)} (hu : Gone O u) (hv : Gone (closure O)ᶜ v)
    (fu : Fits (sob s) u) (fv : Fits (sob (-s)) v) :
    pair u v = 0

  pair_vanish {n : ℕ} {st : Stencil n} {O : Set (V n)} (h : st.Inward O) {s : ℝ}
    {I : Type} [Fintype I] {u v : FSeq n I} (hu : Vanish O u) (hv : Vanish (closure O)ᶜ v)
    (fu : Fits (vsob s) u) (fv : Fits (vsob (-s)) v) :
    pair u v = 0

  -- Extension
  bd_sextend {n : ℕ} (st : Stencil n) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ O : Set (V n), IsOpen O →
      Bd (sob s) (sob s) (st.sextend O) C

  flip_sextend {n : ℕ} (st : Stencil n) (O : Set (V n)) (u : Arr (Λ n)) :
    flipConj (st.sextend O u) = st.sextend O (flipConj u)

  sextend_zero {n : ℕ} {st : Stencil n} {O : Set (V n)}
    (h : st.Inward O) {u : Arr (Λ n)} (hu : Gone O u) :
    st.sextend O u = 0

  gone_sub_sextend {n : ℕ} {st : Stencil n} {O : Set (V n)}
    (h : st.Inward O) {u : Arr (Λ n)} (hu : Distr u) :
    Gone O (u - st.sextend O u)

  vanish_sub_extend {n : ℕ} {st : Stencil n} {O : Set (V n)}
    (h : st.Inward O) {I : Type} {u : FSeq n I} (hu : VDistr u) :
    Vanish O (u - st.extend O u)

  /-- If the input vanishes even on cone samples from outside,
  extension needs no correction. -/
  sextend_eq {n : ℕ} {st : Stencil n} {O U : Set (V n)}
    (h : st.Samples U Oᶜ) {u : Arr (Λ n)} (hu : Gone U u) :
    st.sextend O u = u

  /-- Weak continuity, including moving domains. -/
  tendsto_sextend {n : ℕ} (st : Stencil n) {A : Type} {l : Filter A} [l.IsCountablyGenerated]
    {Ω : A → Set (V n)} {O : Set (V n)} (hO : IsOpen O) (hΩ : ∀ᶠ a in l, IsOpen (Ω a))
    (hlim : ∀ᵐ x ∂tvol, ∀ᶠ a in l, x ∈ Ω a ↔ x ∈ O)
    {f : A → Arr (Λ n)} {u : Arr (Λ n)} {s r : ℝ}
    (hb : ∀ᶠ a in l, Ball (sob s) (f a) r) (hf : Tendsto f l (𝓝 u)) :
    Tendsto (fun a => st.sextend (Ω a) (f a)) l (𝓝 (st.sextend O u))

  /-- Extend from a function on the domain itself. Only interior
  regularity and bounds required. The synthesized extension recovers f
  pointwise there at sufficiently high levels. -/
  sextend_intrinsic {n : ℕ} (st : Stencil n) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {O}, st.Inward O → ∀ {f : V n → ℂ}, TPer (O.indicator f) →
      ContDiffOn ℝ k f O → ∀ {r : ℝ}, 0 ≤ r → (∀ x ∈ O, ‖f x‖ ≤ r) →
      (∀ x ∈ O, ‖iteratedFDeriv ℝ k f x‖ ≤ r) →
      let u := st.sextend O (analyze (O.indicator f))
      Ball (sob (k - 1 : ℝ)) u (C * r) ∧ (n+2 ≤ k → EqOn (synth u) f O)

  -- Scalar paraproduct
  flip_pconv {n : ℕ} (c : ParaCfg n) (a u : Arr (Λ n)) :
    flipConj (c.pconv a u) = c.pconv (flipConj a) (flipConj u)

  spmul_const {n : ℕ} (c : ParaCfg n) (h : c.coarse) (z : ℂ) :
    c.spmul (fun _ => z) = z • LinearMap.id

  bd_pconv {n : ℕ} (st : Stencil n) {r : ℝ} (hr : n + 3 ≤ r) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : ParaCfg n), c.stencil = st →
      ∀ {a A}, Ball (sob r) a A →
      Bd (sob s) (sob s) (c.pconv a) (C * c.scale ^ |s| * A)

  bd_tail_pconv {n : ℕ} (st : Stencil n) {r : ℝ} (hr : n + 3 ≤ r) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : ParaCfg n), c.stencil = st → c.coarse = false →
      ∀ {a A}, Ball (sob r) a A →
      Bd (sob s) (sob (s - 1)) (c.pconv a) (C * c.scale⁻¹ * A)

  bd_sub_pconv {n : ℕ} (st : Stencil n) {r s t σ : ℝ} (hg : ParaGain n r s t σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : ParaCfg n), c.stencil = st → c.coarse →
      ∀ {a A}, Ball (sob r) a A →
      Bd (sob s) (sob t) (convOp a - c.pconv a) (C * c.scale ^ (-σ) * A)

  /-- Exact locality in either input. -/
  gone_pconv {n : ℕ} (c : ParaCfg n) {O U : Set (V n)} (h : c.stencil.Samples O U)
    {r : ℝ} (hr : n + 3 ≤ r) {a u : Arr (Λ n)}
    (ha : Fits (sob r) a) (hu : Distr u) (hg : Gone O a ∨ Gone O u) :
    Gone U (c.pconv a u)

  gone_convOp {n : ℕ} {st : Stencil n} {O U : Set (V n)} (h : st.Samples O U)
    {r s : ℝ} (hr : n + 3 ≤ r) (hs : -(0.8 * (r - n - 1)) < s)
    {a u : Arr (Λ n)} (ha : Fits (sob r) a) (hu : Fits (sob s) u)
    (hg : Gone O a ∨ Gone O u) :
    Gone U (convOp a u)

  -- Matrix paraproduct
  entry_pmul {n : ℕ} (c : ParaCfg n) {I J : Type} [Fintype I]
    (a : V n → Matrix J I ℂ) (j : J) (i : I) :
    entry (c.pmul a) j i = c.spmul (fun x => a x j i)

  flip_pmul {n : ℕ} (c : ParaCfg n) {I J : Type} [Fintype I]
    (a : V n → Matrix J I ℂ) (u : FSeq n I) :
    vflipConj (c.pmul a u) = c.pmul (fun x => (a x).map conj) (vflipConj u)

  pmul_const {n : ℕ} (c : ParaCfg n) (h : c.coarse)
    {I J : Type} [Fintype I] (M : Matrix J I ℂ) :
    c.pmul (fun _ => M) = mmulOp (fun _ => M)

  /-- Order-zero estimate (with polynomial scale cost). -/
  bd_pmul {n : ℕ} (st : Stencil n) {r : ℝ} (hr : n + 3 ≤ r) (s : ℝ)
    (I J : Type) [Fintype I] [Fintype J] :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : ParaCfg n), c.stencil = st →
      ∀ {a : V n → Matrix J I ℂ} {A}, TorBall (sob r) a A →
      Bd (vsob s) (vsob s) (c.pmul a) (C * c.scale ^ |s| * A)

  /-- Smallness with one derivative loss if omitting the coarse term. -/
  bd_tail_pmul {n : ℕ} (st : Stencil n) {r : ℝ} (hr : n + 3 ≤ r) (s : ℝ)
    (I J : Type) [Fintype I] [Fintype J] :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : ParaCfg n), c.stencil = st → c.coarse = false →
      ∀ {a : V n → Matrix J I ℂ} {A}, TorBall (sob r) a A →
      Bd (vsob s) (vsob (s - 1)) (c.pmul a) (C * c.scale⁻¹ * A)

  /-- Comparison with true multiplication. -/
  bd_sub_pmul {n : ℕ} (st : Stencil n) {r s t σ : ℝ} (hg : ParaGain n r s t σ)
    (I J : Type) [Fintype I] [Fintype J] :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : ParaCfg n), c.stencil = st → c.coarse →
      ∀ {a : V n → Matrix J I ℂ} {A}, TorBall (sob r) a A →
      Bd (vsob s) (vsob t) (vmulOp a - c.pmul a) (C * c.scale ^ (-σ) * A)

  /-- Changing scale or coarse-term choice is smoothing, polynomially in scale. -/
  bd_change_pmul {n : ℕ} (st : Stencil n) {r : ℝ} (hr : n + 3 ≤ r) (s t : ℝ)
    (I J : Type) [Fintype I] [Fintype J] :
    ∃ C : ℝ, 0 < C ∧ ∃ p : ℕ, ∀ (c d : ParaCfg n), c.stencil = st → d.stencil = st →
      ∀ {a : V n → Matrix J I ℂ} {A}, TorBall (sob r) a A →
      Bd (vsob s) (vsob t) (c.pmul a - d.pmul a) (C * (c.scale + d.scale)^p * A)

  /-- Tame version with additional d derivatives. -/
  tame_sub_pmul {n : ℕ} (st : Stencil n) {r s t σ : ℝ} (hg : ParaGain n r s t σ)
    {d : ℝ} (hd : 0 ≤ d) (I J : Type) [Fintype I] [Fintype J] :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : ParaCfg n), c.stencil = st → c.coarse →
      ∀ {a : V n → Matrix J I ℂ} {A A' u B B'},
      TorBall (sob r) a A → TorBall (sob (r + d)) a A' →
      Ball (vsob s) u B → Ball (vsob (s + d)) u B' →
      Ball (vsob (t + d)) (vmulOp a u - c.pmul a u) (C * c.scale ^ (-σ) * (A * B' + A' * B))

  /-- Exact locality in either input. -/
  vanish_pmul {n : ℕ} (c : ParaCfg n) {O U : Set (V n)} (h : c.stencil.Samples O U)
    {r : ℝ} (hr : n + 3 ≤ r) {I J : Type} [Fintype I] [Fintype J]
    {a : V n → Matrix J I ℂ} {A} (ha : TorBall (sob r) a A)
    {u : FSeq n I} (hu : VDistr u) (hg : EqOn a 0 O ∨ Vanish O u) :
    Vanish U (c.pmul a u)

  vanish_vmulOp {n : ℕ} {st : Stencil n} {O U : Set (V n)} (h : st.Samples O U)
    {r s : ℝ} (hr : n + 3 ≤ r) (hs : -(0.8 * (r - n - 1)) < s)
    {I J : Type} [Fintype I] [Fintype J]
    {a : V n → Matrix J I ℂ} {A} (ha : TorBall (sob r) a A)
    {u : FSeq n I} (hu : Fits (vsob s) u) (hg : EqOn a 0 O ∨ Vanish O u) :
    Vanish U (vmulOp a u)

export ParaAPI (gone_analyze_iff vanish_vanalyze_iff exists_stencil_cone exists_stencil_eventually)
alias Gone.diff := ParaAPI.gone_diff
alias Vanish.diff := ParaAPI.vanish_diff
alias Bd.component := ParaAPI.component_bd

namespace ParaCfg

export ParaAPI (flip_pconv spmul_const gone_pconv entry_pmul flip_pmul pmul_const vanish_pmul)

end ParaCfg

namespace Stencil

export ParaAPI (bd_ssmooth bd_sub_ssmooth tendsto_ssmooth tendsto_smooth
  flip_ssmooth rapid_ssmooth rapid_smooth bd_sextend flip_sextend tendsto_sextend
  sextend_intrinsic bd_pconv bd_tail_pconv bd_sub_pconv bd_pmul bd_tail_pmul
  bd_sub_pmul bd_change_pmul tame_sub_pmul)

namespace Samples

export ParaAPI (support_ssmooth gone_ssmooth gone_convOp vanish_vmulOp pair_gone pair_vanish
  sextend_eq sextend_zero gone_sub_sextend vanish_sub_extend)

end Samples

end Stencil

/-! ## Basic consequences -/

variable {n : ℕ}

theorem exists_stencil [ParaAPI]
    (R : Set (V n) → Set (V n) → Prop)
    (hd : ∀ O U, R O U →
      TorOpen O ∧ ∀ (x : V n) (k : Λ n), x + grid k ∈ U ↔ x ∈ U)
    (hlocal : ∀ x : V n, ∃ v ∈ 𝓝 x, ∃ c : V n, ∃ r : ℝ, 0 < r ∧
      ∀ O U, R O U → ∀ z ∈ v ∩ U, ∀ y ∈ Metric.ball c r,
        ∀ t ∈ Ioc (0 : ℝ) 1, z + t • y ∈ O)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ st : Stencil n, st.Narrow ε ∧ ∀ O U, R O U → st.Samples O U := by
  simpa only [eventually_pure] using exists_stencil_eventually (pure ()) (fun _ => R)
    (eventually_pure.mpr hd) (by simpa only [eventually_pure]) hε

theorem TorOpen.shift_closure {O : Set (V n)} (h : TorOpen O) (x : V n) (k : Λ n) :
    x + grid k ∈ closure O ↔ x ∈ closure O := by
  let e := Homeomorph.addRight (grid k)
  have he : e ⁻¹' O = O := Set.ext fun y => h.shift y k
  change x ∈ e ⁻¹' (closure O) ↔ _
  rw [e.preimage_closure, he]

theorem exists_stencil_inward [ParaAPI] (D : Set (Set (V n)))
    (hd : ∀ O ∈ D, TorOpen O)
    (hlocal : ∀ x : V n, ∃ v ∈ 𝓝 x, ∃ c : V n, ∃ r : ℝ, 0 < r ∧
      ∀ O ∈ D, ∀ z ∈ v ∩ closure O, ∀ y ∈ Metric.ball c r,
        ∀ t ∈ Ioc (0 : ℝ) 1, z + t • y ∈ O)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ st : Stencil n, st.Narrow ε ∧ ∀ O ∈ D, st.Inward O := by
  refine (exists_stencil (fun O U => O ∈ D ∧ U = closure O) ?_ ?_ hε).imp
    (fun st ⟨hn, hs⟩ => ⟨hn, fun O h => hs O _ ⟨h, rfl⟩⟩)
  · rintro O _ ⟨h, rfl⟩
    exact ⟨hd O h, (hd O h).shift_closure⟩
  · intro x
    obtain ⟨v, hv, c, r, hr, h⟩ := hlocal x
    refine ⟨v, hv, c, r, hr, ?_⟩
    rintro O _ ⟨hO, rfl⟩
    exact h O hO

theorem Patch.norm_lt_reach (p : Patch n) {y : V n} (hy : y ∈ p.dirs) : ‖y‖ < p.reach := by
  rw [← dist_zero_left, Patch.reach, ← dist_zero_left p.center]
  refine lt_of_le_of_lt (dist_triangle 0 p.center y) ?_
  rw [dist_comm p.center y]
  exact add_lt_add_right (Metric.mem_ball.mp hy) _

theorem Patch.reach_pos (p : Patch n) : 0 < p.reach :=
  add_pos_of_nonneg_of_pos (norm_nonneg _) p.pos

theorem Patch.tsupport_subset_buffer (p : Patch n) : tsupport p.χ ⊆ p.buffer :=
  fun x hx => mem_iUnion₂_of_mem (i := x) hx (Metric.mem_ball_self p.reach_pos)

theorem Patch.cone_subset_ball (p : Patch n) (x : V n) {t : ℝ} (ht : t ≤ 1) :
    p.cone x t ⊆ Metric.ball x p.reach := by
  rintro _ ⟨y, hy, s, hs, rfl⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hs.1.le]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hs.2.trans ht))
    (p.norm_lt_reach hy)

namespace Stencil

theorem exists_narrow [ParaAPI] (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ st : Stencil n, st.Narrow ε := by
  refine (exists_stencil_inward ∅ ?_ ?_ hε).imp (fun _ => And.left)
  · simp
  · exact fun _ => ⟨univ, Filter.univ_mem, 0, 1, one_pos, fun _ h => h.elim⟩

variable {st : Stencil n} {O U Y : Set (V n)}

theorem Narrow.samples {ε : ℝ} (h : st.Narrow ε) (hO : TorOpen O)
    (hu : ∀ x ∈ U, Metric.ball x ε ⊆ O) : st.Samples O U :=
  ⟨hO, fun i x hx _ =>
    ((st.patch i).cone_subset_ball x le_rfl).trans <|
      (Metric.ball_subset_ball (h i).le).trans (hu x hx)⟩

theorem Samples.mono (h : st.Samples O U) (hy : Y ⊆ U) : st.Samples O Y :=
  ⟨h.torOpen, fun i _ hx => h.sub i (hy hx)⟩

theorem Samples.mono_left (h : st.Samples O U) (hy : TorOpen Y) (ho : O ⊆ Y) :
    st.Samples Y U :=
  ⟨hy, fun i _ hx hc => (h.sub i hx hc).trans ho⟩

theorem Samples.self (h : st.Inward O) : st.Samples O O :=
  h.mono subset_closure

variable [ParaAPI]

theorem bd_smooth (st : Stencil n) {s t : ℝ} (h : s ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Type) k,
      Bd (vsob s) (vsob t) (st.smooth (I := I) k) (C * dyad k ^ (t - s)) := by
  obtain ⟨C, hc, hs⟩ := st.bd_ssmooth h
  exact ⟨C, hc, fun I k => (hs k).component I⟩

theorem bd_sub_smooth (st : Stencil n) {s t : ℝ} (h : t ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Type) k,
      Bd (vsob s) (vsob t) (LinearMap.id - st.smooth (I := I) k) (C * dyad k ^ (t - s)) := by
  obtain ⟨C, hc, hs⟩ := st.bd_sub_ssmooth h
  exact ⟨C, hc, fun I k => (hs k).component I⟩

theorem bd_extend (st : Stencil n) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Type) (O : Set (V n)), IsOpen O →
      Bd (vsob s) (vsob s) (st.extend (I := I) O) C := by
  obtain ⟨C, hc, hs⟩ := st.bd_sextend s
  exact ⟨C, hc, fun I O h => (hs O h).component I⟩

variable {I : Type}

theorem flip_smooth (st : Stencil n) (k : ℕ) (u : FSeq n I) :
    vflipConj (st.smooth k u) = st.smooth k (vflipConj u) :=
  funext fun p => congrFun (st.flip_ssmooth k (pr p.2 u)) p.1

theorem flip_extend (st : Stencil n) (O : Set (V n)) (u : FSeq n I) :
    vflipConj (st.extend O u) = st.extend O (vflipConj u) :=
  funext fun p => congrFun (st.flip_sextend O (pr p.2 u)) p.1

theorem Samples.vanish_smooth (h : st.Samples O U) (k : ℕ) {u : FSeq n I}
    (hu : Vanish O u) : Vanish U (st.smooth k u) :=
  fun i => h.gone_ssmooth k (hu i)

theorem Samples.extend_eq (h : st.Samples U Oᶜ) {u : FSeq n I}
    (hu : Vanish U u) : st.extend O u = u :=
  funext fun p => congrFun (h.sextend_eq (hu p.2)) p.1

theorem Samples.extend_zero (h : st.Inward O) {u : FSeq n I}
    (hu : Vanish O u) : st.extend O u = 0 :=
  funext fun p => congrFun (h.sextend_zero (hu p.2)) p.1

theorem Samples.extend_eq_zero_iff (h : st.Inward O) {u : FSeq n I}
    (hu : VDistr u) : st.extend O u = 0 ↔ Vanish O u := by
  refine ⟨fun h0 => ?_, h.extend_zero⟩
  simpa only [h0, sub_zero] using h.vanish_sub_extend hu

theorem Samples.extend_extend (h : st.Inward O) {u : FSeq n I} (hu : VDistr u) :
    st.extend O (st.extend O u) = st.extend O u := by
  have e := h.extend_zero (h.vanish_sub_extend hu)
  rw [map_sub, sub_eq_zero] at e
  exact e.symm

end Stencil

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
