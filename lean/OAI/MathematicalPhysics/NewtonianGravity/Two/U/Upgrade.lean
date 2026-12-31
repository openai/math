module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Full
import OAI.MathematicalPhysics.NewtonianGravity.Two.Transfer
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Patches

/-!
# Upgrading graph access

`upgrade` below supplies the `C^k` graph estimates at the end of the proof
of Lemma U. Compare the auxiliary saddles and inclination arguments of
Umaps, especially the discussion at the beginning of "Connections through
the scalar rescalings". With strip tests carrying access through the
rescalings, we postpone this use of auxiliary saddles until the end and
include them directly in the gate. This file is purely a reduction to
the version with `C¹` graph estimates (still for smooth graphs). It doesn't
need to construct any invariant manifolds for the auxiliary saddles.

Plan:

* `pull` estimates how pulling back through such a saddle improves a graph.
* `expand` enlarges the gate test on one side, arranging for `pull` to apply.
  See "Gate geometry" below for a picture in words.
* Use this twice to add both auxiliary saddles. We use `both` to start with
  a bidirectional version of the weak solution, i.e., the one that gives the
  `C¹` graphs. We thus obtain `upgrade`, with the same witness parameters,
  chart and iterate as the weak solution of the enlarged test.

Idea to make inclination very cheap: we get to *design* the auxiliary
saddle. Use a very strong contraction in each of the two time directions
(strength can depend even on `k`). Then a graph which is under control on
a horizontal scale `r` will be under control at scale `2r` after one pull.

Here "under control" means the vertical movement is of order horizontal
scale, including scaled derivatives through order `k`. Implicit jet estimates
to propagate this could be delicate if we tried to do derivative orders
successively and track the top order term. Instead do all orders at once,
paying crude composition costs (hence need strong contraction). The estimate
is apparently circular since the composition cost is superlinear, but a
pointwise continuation argument closes the bootstrap: dial the scale up
continuously from zero.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Upgrade

open Set Filter Metric
open scoped Topology ContDiff

/-! ## Movement bounds -/

section Bounds

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k : ℕ} {r M N : ℝ} {f g : E → F} {x : E}

/-- Bound on scaled derivatives of *positive* order through `k`. -/
def Moves (k : ℕ) (r : ℝ) (f : E → F) (x : E) (M : ℝ) : Prop :=
  CScaled k r (fun y => f y - f x) x M

namespace Moves

lemma mono (hf : Moves k r f x M) (h : M ≤ N) : Moves k r f x N :=
  CScaled.mono hf h

lemma congr (hf : Moves k r f x M) (he : g =ᶠ[𝓝 x] f) : Moves k r g x M :=
  CScaled.congr hf (he.sub (.of_forall fun _ => he.self_of_nhds))

lemma smul (hf : Moves k r f x M) {a : ℝ} (ha : 0 ≤ a) :
    Moves k r (fun y => a • f y) x (a * M) := by
  simpa only [Moves, smul_sub, abs_of_nonneg ha] using CScaled.const_smul a hf

lemma sub (hf : Moves k r f x M) (hg : Moves k r g x N) :
    Moves k r (fun y => f y - g y) x (M + N) :=
  (CScaled.sub hf hg).congr (.of_forall fun _ => sub_sub_sub_comm ..)

lemma post (hf : Moves k r f x M) {g : F → G} (hg : Moves k M g (f x) N)
    (hm : 0 < M) :
    Moves k r (fun y => g (f y)) x (k.factorial * N) :=
  CScaled.comp' (g := fun z => g z - g (f x)) hg hf hm

lemma graph (hf : Moves k r f x M) (hr : |r| ≤ M) :
    Moves k r (fun y => (y, f y)) x M :=
  (CScaled.sub_id.prodMk hf).mono (max_le hr le_rfl)

lemma slope (hk : 1 ≤ k) (hf : Moves k r f x (M * r)) (hr : 0 < r) :
    ‖fderiv ℝ f x‖ ≤ M := by
  apply le_of_mul_le_mul_right _ hr
  simpa only [fderiv_sub_const, abs_of_pos hr] using CScaled.norm_fderiv_le hf hk

lemma of_bound (hf : CBound k f x M) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    Moves k r f x (M * r) := by
  have hm := hf.nonneg
  have hb := hf.sub_center
  refine ⟨hb.contDiffAt, fun j hj => ?_⟩
  rw [abs_of_nonneg hr]
  by_cases hj0 : j = 0
  · rw [hj0, norm_iteratedFDeriv_zero, sub_self, norm_zero, zero_mul]
    exact mul_nonneg hm hr
  exact mul_le_mul (hb.bound j hj) (pow_le_of_le_one hr hr' hj0) (pow_nonneg hr _) hm

lemma bootstrap (hf : ContDiffAt ℝ k f x)
    (hr : 0 ≤ r) (hm : 0 ≤ M) (h : N < M)
    (hp : ∀ t ∈ Icc 0 r, Moves k t f x M → Moves k t f x N) :
    Moves k r f x N := by
  let c j := ‖iteratedFDeriv ℝ j (fun y => f y - f x) x‖
  let μ (t : ℝ) := (Finset.range (k + 1)).sup' (by simp) (fun j => c j * |t| ^ j)
  have hc : Continuous μ :=
    Continuous.finset_sup'_apply _ fun j _ => continuous_const.mul (continuous_id.abs.pow j)
  have e (t a) : μ t ≤ a ↔ Moves k t f x a := by
    simp only [μ, Finset.sup'_le_iff, Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨hf.sub contDiffAt_const, h⟩, fun h => h.2⟩
  have hz : μ 0 ≤ M := by
    rw [e]
    have hb := of_bound (cBound_jNorm hf) (le_refl 0) zero_le_one
    rw [mul_zero] at hb
    exact hb.mono hm
  apply hp r ⟨hr, le_rfl⟩
  rw [← e]
  by_contra! hlt
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hr hc.continuousOn ⟨hz, hlt.le⟩
  exact h.not_ge (he.ge.trans ((e t N).mpr (hp t ht ((e t M).mp he.le))))

/-- Small jet through an implicit equation. -/
lemma implicit {g : E × F → F}
    (hr : 0 < r) (hm : k.factorial * M < r)
    (hf : ContDiffAt ℝ k f x)
    (hg : Moves k r g (x, f x) M)
    (he : ∀ᶠ y in 𝓝 x, g (y, f y) = f y) :
    Moves k r f x (k.factorial * M) :=
  bootstrap hf hr.le hr.le hm fun _ ht h =>
    ((h.graph ((abs_of_nonneg ht.1).le.trans ht.2)).post hg hr).congr
      (he.mono fun _ h => h.symm)

/-- At sufficiently small scale, movement is controlled if the slope is. -/
lemma at_small_scales {K : Set E} {ι : Type*} {l : Filter ι} {r : ι → ℝ}
    (k : ℕ) (hK : IsCompact K)
    (h : ∀ᶠ x in 𝓝ˢ K, ContDiffAt ℝ ∞ f x ∧ ‖fderiv ℝ f x‖ ≤ 1)
    (hr : Tendsto r l (𝓝 0)) (hr0 : ∀ i, 0 ≤ r i) :
    ∀ᶠ i in l, ∀ᶠ x in 𝓝ˢ K, Moves k (r i) f x (r i) := by
  suffices ∀ᶠ z in l ×ˢ 𝓝ˢ K, Moves k (r z.1) f z.2 (r z.1) from this.curry
  refine hK.mem_prod_nhdsSet_of_forall fun x hx => ?_
  have hm := h.filter_mono (nhds_le_nhdsSet hx)
  have hder : ContDiffAt ℝ k (fderiv ℝ f) x :=
    hm.self_of_nhds.1.fderiv_right (by
      rw [← Nat.cast_add_one]
      exact WithTop.coe_le_coe.mpr (le_top (a := ((k + 1 : ℕ) : ℕ∞))))
  obtain ⟨C, hC⟩ := exists_gt (jNorm k (fderiv ℝ f) x)
  have hb := (cBound_jNorm hder).eventually hC
  have hr' := (hr.const_mul C).eventually_lt_const (show C * 0 < 1 by simp)
  refine (((hr.eventually_lt_const zero_lt_one).and hr').prod_mk
    (hb.and hm.eventually_nhds)).mono ?_
  rintro ⟨i, y⟩ ⟨⟨hr1, hcr⟩, hb, hm⟩
  have hb' : CScaled k (r i) (fderiv ℝ f) y 1 :=
    .of_sub_center ((of_bound hb (hr0 i) hr1.le).mono hcr.le) hm.self_of_nhds.2
  suffices CScaled (k + 1) (r i) (fun z => f z - f y) y (r i) from
    this.of_le k.le_succ
  exact .of_fderiv (hb'.congr (.of_forall fun _ => fderiv_sub_const _))
    (hm.mono fun _ h => (h.1.differentiableAt (by simp)).sub_const _)
    (by rw [sub_self, norm_zero]; exact hr0 i)
    (by rw [abs_of_nonneg (hr0 i), one_mul])

end Moves
end Bounds

/-! ## Parameters and transitions -/

abbrev V := Rn 2
abbrev State := PC 2

/-- Loss on composing through the previous graph. -/
def cost (k : ℕ) (θ : ℝ) := θ * (k.factorial + 1 : ℝ)

/-- The small saddle multiplier must overcome two composition costs. -/
structure Params (G : GateTest 2) (k : ℕ) (M s θ : ℝ) : Prop where
  order : 1 ≤ k
  large : 1 ≤ M
  half : s ≤ 1 / 2
  free : closedBall 0 s ⊆ G.D
  aim : closedBall 0 s ⊆ interior G.A
  strength : 0 < θ
  value : θ * (M + 1) ≤ s
  cheap : cost k θ < 1
  cheap' : k.factorial * cost k θ ≤ s

/--
A transition strongly contracting the free coordinate, and strongly expanding
in the aiming coordinate (factor `θ⁻¹`). Written in local coordinates mapped
to physical via `Y` on the left and `W` on the right.
-/
def Cross (G : GateTest 2) (k : ℕ) (s θ : ℝ) (T Y W : State → State) : Prop :=
  ∃ (n : ℕ) (X E : State → V),
    (∀ z, T^[n] (Y z) = W (X z, θ⁻¹ • z.2 + E z)) ∧
    ∀ᶠ z in 𝓝ˢ (G.D ×ˢ G.A), (ContDiffAt ℝ ∞ X z ∧ CBound k X z s) ∧
      (ContDiffAt ℝ ∞ E z ∧ CBound k E z 1)

/-! ## Pulling a graph through one transition -/

variable {G : GateTest 2} {k : ℕ} {M s θ r ε : ℝ} {T Y W : State → State}

lemma Params.lt (p : Params G k M s θ) : s < 1 :=
  p.half.trans_lt (by norm_num)

lemma rebase {D : Set V} {f g : V → State} (hg : ToSaddle T D g)
    {n : ℕ} {q : V → V} (h : ∀ᶠ x in 𝓝ˢ D, ContinuousAt q x ∧ q x ∈ D ∧
      ∀ᶠ y in 𝓝 x, T^[n] (f y) = g (q y)) :
    ToSaddle T D f := by
  refine h.mono fun _ ⟨hc, hx, he⟩ => ?_
  have ht := Eventually.self_of_nhdsSet hg _ hx
  refine (ht.comp ((tendsto_sub_atTop_nat n).prodMap hc)).congr'
    (((eventually_ge_atTop n).prod_mk he).mono ?_)
  rintro ⟨m, y⟩ ⟨hm, hy⟩
  change T^[m - n] (g (q y)) = T^[m] (f y)
  rw [← hy, ← Function.iterate_add_apply, Nat.sub_add_cancel hm]

/-- Graph at scale r with value bound and movement bound. -/
def Graph (G : GateTest 2) (k : ℕ) (T W : State → State) (r M N : ℝ) : Prop :=
  ∃ g : V → V, ToSaddle T G.D (fun x => W (x, g x)) ∧
    ∀ᶠ x in 𝓝ˢ G.D, ContDiffAt ℝ ∞ g x ∧ ‖g x‖ ≤ M ∧ Moves k r g x N

/-- Estimate the RHS of the implicit equation. -/
lemma rhs (p : Params G k M s θ) (hr : 0 < r) (hr' : r ≤ 1)
    {X E : State → V} {g : V → V} {z : State}
    (hX : CBound k X z s)
    (hE : CBound k E z 1)
    (hg : ‖g (X z)‖ ≤ M)
    (hm : Moves k (r / 2) g (X z) (r / 2)) :
    let f y := θ • (g (X y) - E y)
    ‖f z‖ ≤ s ∧ Moves k r f z (cost k θ * r) := by
  have hh : r / 2 ≤ r := half_le_self hr.le
  have hsr : s * r ≤ r / 2 := by
    simpa only [one_div_mul_eq_div] using mul_le_mul_of_nonneg_right p.half hr.le
  have hw := (((Moves.of_bound hX hr.le hr').mono hsr).post (hm.mono hh) (half_pos hr))
  have he := Moves.of_bound hE hr.le hr'
  constructor
  · rw [norm_smul, Real.norm_of_nonneg p.strength.le]
    exact (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add hg hE.norm_le)) p.strength.le).trans p.value
  · rw [cost, mul_assoc, add_mul]
    exact (hw.sub he).smul p.strength.le

lemma implicitGraph (p : Params G k M s θ) (hr : 0 < r)
    {f : State → V} {x : V}
    (hf : ∀ y ∈ G.A, ContDiffAt ℝ ∞ f (x, y) ∧ ‖f (x, y)‖ ≤ s ∧
      Moves k r f (x, y) (cost k θ * r)) :
    let g := fixed G.A f
    (ContDiffAt ℝ ∞ g x ∧ ‖g x‖ ≤ s ∧ Moves k r g x (s * r)) ∧
      g x ∈ G.A ∧ ∀ᶠ z in 𝓝 x, f (z, g z) = g z := by
  obtain ⟨ha, hc, -, he⟩ := fixed_contraction (k := ∞) (by simp) G.A_compact
    ⟨_, mem_of_mem_nhds G.A_nhds⟩ G.A_convex p.cheap (f := f) (x := x) fun y hy =>
      let ⟨hc, hb, hm⟩ := hf y hy
      ⟨p.aim (mem_closedBall_zero_iff.mpr hb), hc, hm.slope p.order hr⟩
  have hcost : k.factorial * (cost k θ * r) ≤ s * r := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right p.cheap' hr.le
  have hlt := hcost.trans_lt (mul_lt_of_lt_one_left hr p.lt)
  obtain ⟨-, hb, hm⟩ := hf _ ha
  have hk : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top (a := (k : ℕ∞)))
  exact ⟨⟨hc, he.self_of_nhds ▸ hb, (Moves.implicit hr hlt (hc.of_le hk) hm he).mono hcost⟩,
    ha, he⟩

lemma uniform {P : State → Prop}
    (h : ∀ᶠ z in 𝓝ˢ (G.D ×ˢ G.A), P z) :
    ∀ᶠ x in 𝓝ˢ G.D, ∀ y ∈ G.A, P (x, y) :=
  eventually_nhdsSet_iff_forall.mpr fun x hx =>
    G.A_compact.eventually_forall_of_forall_eventually fun y hy =>
      h.filter_mono (nhds_le_nhdsSet (show (x, y) ∈ G.D ×ˢ G.A from ⟨hx, hy⟩))

/-- Pull through one transition. Given the graph on the far side (in W),
solve the implicit equation

    a(d) = θ (g(X(d,a(d))) - E(d,a(d)))

so the orbit starting at Y(d,a(d)) lands on the graph of g.
The scale of control doubles, and we even gain a small factor s. -/
lemma step (p : Params G k M s θ) (hr : 0 < r) (hr' : r ≤ 1)
    (tr : Cross G k s θ T Y W)
    (h : Graph G k T W (r / 2) M (r / 2)) :
    Graph G k T Y r s (s * r) := by
  obtain ⟨g, ht, hg⟩ := h
  obtain ⟨n, X, E, he, htr⟩ := tr
  let f z := θ • (g (X z) - E z)
  let a := fixed G.A f
  let q x := X (x, a x)
  suffices h : ∀ᶠ x in 𝓝ˢ G.D,
      (ContDiffAt ℝ ∞ a x ∧ ‖a x‖ ≤ s ∧ Moves k r a x (s * r)) ∧
      ContinuousAt q x ∧ q x ∈ G.D ∧
      ∀ᶠ z in 𝓝 x, T^[n] (Y (z, a z)) = W (q z, g (q z)) from
    ⟨a, rebase (n := n) (q := q) ht (h.mono fun _ => And.right), h.mono fun _ => And.left⟩
  refine (uniform htr).mono fun x hx => ?_
  have hm y (hy : y ∈ G.A) : X (x, y) ∈ G.D :=
    p.free (mem_closedBall_zero_iff.mpr (hx y hy).1.2.norm_le)
  obtain ⟨hgood, ha, hfix⟩ := implicitGraph p hr (f := f) (x := x) fun y hy =>
    let ⟨⟨hcX, hX⟩, hcE, hE⟩ := hx _ hy
    let ⟨hcg, hgb, hgm⟩ := hg.self_of_nhdsSet _ (hm _ hy)
    ⟨ContDiffAt.const_smul θ ((hcg.comp _ hcX).sub hcE), rhs p hr hr' hX hE hgb hgm⟩
  have hc := (hx _ ha).1.1.comp x (contDiffAt_id.prodMk hgood.1)
  refine ⟨hgood, hc.continuousAt, hm _ ha, hfix.mono fun z hz => ?_⟩
  rw [he]
  have e₁ : θ⁻¹ • a z = g (q z) - E (z, a z) :=
    (congrArg (θ⁻¹ • ·) hz.symm).trans (inv_smul_smul₀ p.strength.ne' _)
  rw [e₁, sub_add_cancel]

/-! ## Iteration from an initially tiny scale -/

def radius (n : ℕ) : ℝ := (1 / 2) ^ (n + 1)

lemma rad_pos (n) : 0 < radius n := pow_pos (by norm_num) _

lemma rad_limit : Tendsto radius atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).comp (tendsto_add_atTop_nat 1)

lemma Graph.iter (p : Params G k M s θ) (tr : Cross G k s θ T W W)
    (n : ℕ) (h : Graph G k T W (radius n) M (radius n)) :
    Graph G k T W (1 / 2) M (1 / 2) := by
  induction n with
  | zero => simpa only [radius, zero_add, pow_one] using h
  | succ n ih =>
    rw [show radius (n + 1) = radius n / 2 by
      unfold radius; rw [pow_succ, mul_one_div]] at h
    have hr : radius n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    obtain ⟨g, ht, hm⟩ := step p (rad_pos n) hr tr h
    exact ih ⟨g, ht, hm.mono fun _ ⟨hc, hb, hd⟩ => ⟨hc, hb.trans (p.lt.le.trans p.large),
      hd.mono (mul_le_of_le_one_left (rad_pos n).le p.lt.le)⟩⟩

lemma start {b : V} (hb : 1 + ‖b‖ ≤ M) (k : ℕ)
    (h : SaddleGraph T (fun z => W (z.1, z.2 + b)) G.D G.A 1 1) :
    ∃ n, Graph G k T W (radius n) M (radius n) := by
  obtain ⟨a, ⟨δ, hδ, hd⟩, hc, ht⟩ := h
  let g x := a x + b
  have hg : ∀ᶠ x in 𝓝ˢ G.D,
      (ContDiffAt ℝ ∞ g x ∧ ‖fderiv ℝ g x‖ ≤ 1) ∧ ‖g x‖ ≤ M :=
    (hd.and hc).mono fun x ⟨hv, _, ha⟩ => ⟨⟨ha.add contDiffAt_const, by
        unfold g
        rw [fderiv_add_const]
        exact (hv.norm_fderiv_le le_rfl).trans hδ.le⟩,
      (norm_add_le _ _).trans ((add_le_add (hv.norm_le.trans hδ.le) le_rfl).trans hb)⟩
  obtain ⟨n, hn⟩ := (Moves.at_small_scales k G.D_compact
    (hg.mono fun _ => And.left) rad_limit (fun n => (rad_pos n).le)).exists
  exact ⟨n, g, ht, (hg.and hn).mono fun _ ⟨hx, hm⟩ => ⟨hx.1.1, hx.2, hm⟩⟩

/-- Upgrade a weak saddle graph (in a shifted auxiliary-saddle box) to a `C^k`
small graph in a box of the original prescription. Use the auxiliary saddle for
as many steps as necessary to accumulate good control of high derivatives at
unit scale, despite having no estimate at all on the high derivatives of the
original graph. -/
theorem pull (p : Params G k M s θ) (hε : s < ε)
    {b : V} (hb : 1 + ‖b‖ ≤ M)
    (cross : Cross G k s θ T Y W)
    (saddle : Cross G k s θ T W W)
    (h : SaddleGraph T (fun z => W (z.1, z.2 + b)) G.D G.A 1 1) :
    SaddleGraph T Y G.D G.A k ε := by
  obtain ⟨n, hn⟩ := start hb k h
  obtain ⟨g, ht, hm⟩ := step p zero_lt_one le_rfl cross (Graph.iter p saddle n hn)
  rw [mul_one] at hm
  exact ⟨g, ⟨_, hε, hm.mono fun _ ⟨_, hv, hd⟩ =>
      cScaled_one.mp (.of_sub_center hd hv)⟩,
    hm.mono (fun _ ⟨hc, hv, _⟩ => ⟨p.aim (mem_closedBall_zero_iff.mpr hv), hc⟩), ht⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Upgrade

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Upgrade

open Set Filter Metric Symp
open scoped Topology ContDiff

/-! ## Gate geometry

We enlarge a gate test in one time direction. Put an auxiliary saddle
at a remote translation, using the same free and aiming ranges `D`, `A`
in all patches added. Let `b` be a displacement, large even on the scale
of the box.

* Old exit box becomes a prescribed patch. In box coordinates the
  prescription is to land on the stable side of the new saddle:
  `(d,a) ↦ (θ • (d+b), θ⁻¹ • a)` in auxiliary coordinates.
* Also prescribe the saddle itself: on its own `D × A` the same
  prescription without displacement.
* Use a box on its unstable side as new exit box: translated by
  `(0,b)` in auxiliary coordinates.

The two new outputs are apart in the free coordinate, and saddle input
and new exit box are apart in the aiming coordinate. Remoteness (measured
after all other scales are fixed) takes care of the other disjointnesses.
-/

variable {G : GateTest 2}

def strip (G : GateTest 2) : Set State := G.D ×ˢ G.A

def remote (c : State) (f : State → State) : State → State :=
  fun z => f z + c

def offset (b : V) : State → State :=
  fun z => (z.1, z.2 + b)

def shoot (θ : ℝ) (b : V) : State → State :=
  fun z => (θ • (z.1 + b), θ⁻¹ • z.2)

lemma strip_id (G : GateTest 2) : PatchEmb (std 2) (strip G) id :=
  patchEmb_id _ G.exit_patch.compact G.exit_patch.convex

lemma remote_patch {K} {f : State → State} (hf : PatchEmb (std 2) K f) (c : State) :
    PatchEmb (std 2) K (remote c f) :=
  { hf with
    smooth := hf.smooth.mono fun _ h => h.add contDiffAt_const
    injOn := fun _ hx _ hy he => hf.injOn hx hy (add_right_cancel he)
    preserves := by unfold remote; simpa only [fderiv_add_const] using hf.preserves }

lemma offset_patch (G : GateTest 2) (b : V) :
    PatchEmb (std 2) (strip G) (offset b) := by
  have e : offset b = remote (0, b) id :=
    funext fun _ => Prod.ext (add_zero _).symm rfl
  rw [e]
  exact remote_patch (strip_id G) _

lemma shoot_smooth (θ : ℝ) (b : V) : ContDiff ℝ ∞ (shoot θ b) :=
  ((contDiff_fst.add contDiff_const).const_smul θ).prodMk (contDiff_snd.const_smul θ⁻¹)

lemma shoot_patch (G : GateTest 2) {θ : ℝ} (hθ : θ ≠ 0) (b : V) :
    PatchEmb (std 2) (strip G) (shoot θ b) where
  compact := (strip_id G).compact
  convex := (strip_id G).convex
  smooth := .of_forall fun _ => (shoot_smooth θ b).contDiffAt
  injOn := by
    intro x _ y _ he
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    exact Prod.ext (add_right_cancel ((smul_right_inj hθ).mp h₁))
      ((smul_right_inj (inv_ne_zero hθ)).mp h₂)
  preserves := Eventually.of_forall fun z u v => by
    have hd := (((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).add_const b).const_smul θ).prodMk
      (hasFDerivAt_snd.const_smul θ⁻¹)
    have hd (w : State) : fderiv ℝ (shoot θ b) z w = (θ • w.1, θ⁻¹ • w.2) :=
      congrArg (fun L : State →L[ℝ] State => L w) hd.fderiv
    rw [hd, hd, std_apply, std_apply, smul_dotProduct, dotProduct_smul,
      smul_inv_smul₀ hθ, smul_dotProduct, dotProduct_smul, smul_inv_smul₀ hθ]

lemma escape {E : Type*} [NormedAddCommGroup E] {K L : Set E}
    (hk : IsCompact K) (hl : IsCompact L) :
    ∀ᶠ c in cocompact E, ∀ x ∈ K, x + c ∉ L := by
  have h := (hl.prod hk).image (continuous_fst.sub continuous_snd)
  exact mem_of_superset h.compl_mem_cocompact (fun c hc x hx he =>
    hc ⟨(x + c, x), ⟨he, hx⟩, add_sub_cancel_left ..⟩)

lemma escape_patch {K L} {f g : State → State}
    (hf : PatchEmb (std 2) K f) (hg : PatchEmb (std 2) L g) :
    ∀ᶠ c in cocompact State, Disjoint (remote c f '' K) (g '' L) :=
  (escape hf.compact_image hg.compact_image).mono fun _ h =>
    disjoint_image_left.mpr (disjoint_left.mpr fun _ hx => h _ (mem_image_of_mem _ hx))

lemma apart_input {b : V} (hb : ∀ a ∈ G.A, a + b ∉ G.A) (c) :
    Disjoint (remote c (offset b) '' strip G) (remote c id '' strip G) := by
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  have h : y.2 = x.2 + b := congrArg Prod.snd (add_right_cancel he)
  exact hb _ hx.2 (h ▸ hy.2)

lemma apart_output {b : V} (hb : ∀ d ∈ G.D, d + b ∉ G.D) {θ : ℝ} (hθ : θ ≠ 0) (c) :
    Disjoint (remote c (shoot θ 0) '' strip G) (remote c (shoot θ b) '' strip G) := by
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  have h : θ • (x.1 + 0) = θ • (y.1 + b) :=
    congrArg Prod.fst (add_right_cancel he.symm)
  rw [smul_right_inj hθ, add_zero] at h
  exact hb _ hy.1 (h ▸ hx.1)

/-- Swap input with output. -/
def dual (G : GateTest 2) : GateTest 2 :=
  { G with
    g := G.h
    h := G.g
    inputs := G.outputs
    outputs := G.inputs
    exit := G.entry
    entry := G.exit
    exit_patch := G.entry_patch
    entry_patch := G.exit_patch
    exit_disjoint := G.entry_disjoint
    entry_disjoint := G.exit_disjoint }

/-- Patch that can be added on input side. -/
structure Fresh (G : GateTest 2) (f : State → State) : Prop where
  patch : PatchEmb (std 2) (strip G) f
  exit : Disjoint (f '' strip G) (G.exit '' strip G)
  inputs : ∀ i, Disjoint (f '' strip G) (G.g i '' G.K i)

lemma fresh (G : GateTest 2) {f : State → State} (hf : PatchEmb (std 2) (strip G) f) :
    ∀ᶠ c in cocompact State, Fresh G (remote c f) :=
  ((escape_patch hf G.exit_patch).and (eventually_all.mpr fun i =>
    escape_patch hf (G.inputs.patch i))).mono fun _ ⟨h, h'⟩ => ⟨remote_patch hf _, h, h'⟩

lemma cons {ι : Type} {K : ι → Set State} {g : ι → State → State} {L} {f : State → State}
    (hf : PatchEmb (std 2) L f)
    (hg : Patches (std 2) K g)
    (hd : ∀ i, Disjoint (f '' L) (g i '' K i)) :
    Patches (std 2) (Option.elim' L K) (Option.elim' f g) where
  patch := Option.forall.mpr ⟨hf, hg.patch⟩
  disjoint := by
    rintro (_ | i) (_ | j) h
    · exact (h rfl).elim
    · exact hd _
    · exact (hd _).symm
    · exact hg.disjoint (fun he => h (congrArg some he))

/-- Enlarge by prescribing two further patches, respectively at the old exit
(output `p`) and the auxiliary saddle (`a` → `w`). New exit `e`. -/
def enlarge (G : GateTest 2) {a e p w : State → State}
    (ha : Fresh G a) (he : Fresh G e)
    (hp : Fresh (dual G) p) (hw : Fresh (dual G) w)
    (hi : Disjoint (e '' strip G) (a '' strip G))
    (ho : Disjoint (w '' strip G) (p '' strip G)) : GateTest 2 :=
  { G with
    ι := Option (Option G.ι)
    finite := inferInstance
    K := Option.elim' (strip G) (Option.elim' (strip G) G.K)
    g := Option.elim' a (Option.elim' G.exit G.g)
    h := Option.elim' w (Option.elim' p G.h)
    inputs := cons ha.patch (cons G.exit_patch G.inputs G.exit_disjoint)
      (Option.forall.mpr ⟨ha.exit, ha.inputs⟩)
    outputs := cons hw.patch (cons hp.patch G.outputs hp.inputs)
      (Option.forall.mpr ⟨ho, hw.inputs⟩)
    exit := e
    exit_patch := he.patch
    exit_disjoint := Option.forall.mpr ⟨hi, Option.forall.mpr ⟨he.exit, he.inputs⟩⟩
    entry_disjoint := Option.forall.mpr
      ⟨hw.exit.symm, Option.forall.mpr ⟨hp.exit.symm, G.entry_disjoint⟩⟩ }

variable {k : ℕ} {ε M s θ : ℝ}

lemma parameters (G : GateTest 2) (hk : 1 ≤ k) (hε : 0 < ε) (hM : 1 ≤ M) :
    ∃ s < ε, 0 < s ∧ ∀ᶠ θ in 𝓝[>] 0, Params G k M s θ := by
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem G.D_nhds
    (interior_mem_nhds.mpr G.A_nhds))
  obtain ⟨s, hs, hs'⟩ := exists_between (lt_min hε (lt_min hr (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨hε', hr'⟩ := lt_min_iff.mp hs'
  obtain ⟨hsr, hhalf⟩ := lt_min_iff.mp hr'
  have hsD := (closedBall_subset_closedBall hsr.le).trans hsub
  refine ⟨s, hε', hs, ?_⟩
  have hmul (c : ℝ) : Tendsto (· * c) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul] using hid.mul_const c
  have hc : Tendsto (cost k) (𝓝[>] 0) (𝓝 0) := hmul _
  have hc' := hc.const_mul (k.factorial : ℝ)
  rw [mul_zero] at hc'
  filter_upwards [self_mem_nhdsWithin, (hmul (M + 1)).eventually_lt_const hs,
    hc.eventually_lt_const zero_lt_one, hc'.eventually_lt_const hs] with θ ht hv h h'
  exact ⟨hk, hM, hhalf.le, hsD.trans inter_subset_left, hsD.trans inter_subset_right,
    ht, hv.le, h, h'.le⟩

lemma small_free (G : GateTest 2) (k : ℕ) (hε : 0 < ε) (b : V) :
    ∀ᶠ θ in 𝓝[>] (0 : ℝ), Small k (strip G) ε (fun z => (shoot θ b z).1) := by
  refine eventually_small (fun z _ => ?_) (strip_id G).compact hε
  have hc : ContDiff ℝ k (fun z : State => z.1 + b) := contDiff_fst.add contDiff_const
  have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (cConv_const ht).smul (fixed_cConv hc z)
  simp only [zero_smul] at h
  exact h

/-! ## Upgrade one side -/

def renorm (T : State → State) (C : State ≃ State) (n : ℕ) : State → State :=
  C.symm ∘ T^[n] ∘ C

lemma cross_of_matches (hs : s / 2 ≤ 1) {T f : State → State} {C : State ≃ State}
    {n : ℕ} {b : V} {c : State}
    (hr : ContDiff ℝ ∞ (renorm T C n))
    (hf : PatchEmb (std 2) (strip G) f)
    (hx : Small k (strip G) (s / 2) (fun z => (shoot θ b z).1))
    (he : Small k (strip G) (s / 2) (renorm T C n ∘ f - remote c (shoot θ b))) :
    Cross G k s θ T (C ∘ f) (C ∘ remote c id) := by
  let R := renorm T C n
  let e z := R (f z) - (shoot θ b z + c)
  refine ⟨n, fun z => (shoot θ b z).1 + (e z).1, fun z => (e z).2, ?_, ?_⟩
  · intro z
    change T^[n] (C (f z)) = C (shoot θ b z + e z + c)
    unfold e
    rw [add_right_comm, add_sub_cancel]
    exact (C.apply_symm_apply _).symm
  obtain ⟨_, ha, hx⟩ := hx
  obtain ⟨_, hb, he⟩ := he
  refine ((hx.and he).and hf.smooth).mono fun z ⟨⟨hx, he⟩, hd⟩ => ?_
  have hy := (shoot_smooth θ b).contDiffAt (x := z)
  have hc : ContDiffAt ℝ ∞ e z :=
    (hr.contDiffAt.comp z hd).sub (hy.add contDiffAt_const)
  exact ⟨⟨hy.fst.add hc.fst,
        (hx.add he.fst).mono ((add_le_add ha.le hb.le).trans (add_halves s).le)⟩,
    hc.snd, he.snd.mono (hb.le.trans hs)⟩

structure Side (G : GateTest 2) (k j : ℕ) (ε : ℝ) (T : State → State) (C : State ≃ State)
    (n : ℕ) : Prop where
  smooth : ContDiff ℝ ∞ (renorm T C n)
  hit : G.Matches k ε (renorm T C n)
  graph : SaddleGraph T (C ∘ G.exit) G.D G.A j ε

lemma weaken {j : ℕ} {δ : ℝ} {D A : Set V} {T Y : State → State}
    (h : SaddleGraph T Y D A k ε)
    (hk : j ≤ k) (hε : ε ≤ δ) : SaddleGraph T Y D A j δ :=
  let ⟨_, hs, hrest⟩ := h
  ⟨_, (hs.of_le hk).mono hε, hrest⟩

/-- Enlarge the test so we can upgrade the exit graph. The extra provisions
(both directions match, and whatever order the *other* graph test had, it keeps)
are so we can use the same lemma a second time in reverse. -/
lemma expand (G : GateTest 2) (hk : 1 ≤ k) (hε : 0 < ε) :
    ∃ (H : GateTest 2) (δ : ℝ), 0 < δ ∧
      (∀ {T C n}, Side H k 1 δ T C n → Side G k k ε T C n) ∧
      (∀ {T C n j}, Side (dual H) k j δ T C n → Side (dual G) k j ε T C n) := by
  obtain ⟨b, hbD, hbA⟩ := ((escape G.D_compact G.D_compact).and
    (escape G.A_compact G.A_compact)).exists
  obtain ⟨s, hsε, hs, hp⟩ := parameters G hk hε (show 1 ≤ 1 + ‖b‖ from
    le_add_of_nonneg_right (norm_nonneg b))
  have hδ := half_pos hs
  have hδε := (half_le_self hs.le).trans hsε.le
  obtain ⟨θ, p, hxb, hx0⟩ := (hp.and ((small_free G k hδ b).and
    (small_free G k hδ 0))).exists
  have hθ := p.strength.ne'
  have hδ1 := (half_le_self hs.le).trans p.lt.le
  have hi := (fresh G (strip_id G)).and (fresh G (offset_patch G b))
  have ho := (fresh (dual G) (shoot_patch G hθ b)).and
    (fresh (dual G) (shoot_patch G hθ 0))
  obtain ⟨c, ⟨ha, he⟩, hpb, hp0⟩ := (hi.and ho).exists
  refine ⟨enlarge G ha he hpb hp0 (apart_input hbA c) (apart_output hbD hθ c),
    s / 2, hδ, fun {T C n} h => ?_, fun {T C n j} h => ?_⟩
  · refine ⟨h.smooth, fun i => (h.hit (some (some i))).mono hδε, ?_⟩
    have tr := cross_of_matches (c := c) hδ1 h.smooth G.exit_patch hxb (h.hit (some none))
    have sa := cross_of_matches (c := c) hδ1 h.smooth ha.patch hx0 (h.hit none)
    exact pull p hsε le_rfl tr sa (weaken h.graph le_rfl hδ1)
  · exact ⟨h.smooth, fun i => (h.hit (some (some i))).mono hδε, weaken h.graph le_rfl hδε⟩

/-! ## Bidirectional matching

To have the upgrade apply also after swapping time directions, we need
a version of the hypothesis (weak specs) with matches in *both* directions.
This already follows by padding and inverting.
-/

structure Pad (G : GateTest 2) (r : ℝ) : Prop where
  patches : Patches (std 2) (fun i => cthickening r (G.K i)) G.g
  disjoint : ∀ i, Disjoint (G.exit '' strip G) (G.g i '' cthickening r (G.K i))

lemma canPad (G : GateTest 2) : ∀ᶠ r in 𝓝 0, Pad G r :=
  ((G.inputs.eventually_cthickening (isSymp_std 2)).and (eventually_all.mpr fun i =>
    G.exit_patch.eventually_disjoint (G.inputs.patch i) (G.exit_disjoint i))).mono
    fun _ ⟨h₁, h₂⟩ => ⟨h₁, fun i => (h₂ i).mono_left
      (image_mono (self_subset_cthickening _))⟩

def padded {r : ℝ} (hg : Pad G r) (hh : Pad (dual G) r) : GateTest 2 :=
  { G with
    K := fun i => cthickening r (G.K i)
    inputs := hg.patches
    outputs := hh.patches
    exit_disjoint := hg.disjoint
    entry_disjoint := hh.disjoint }

lemma both_matches {r : ℝ} {hg : Pad G r} {hh : Pad (dual G) r} (hr : 0 < r)
    {F B : ℕ → State → State}
    (hc : ∀ n, ContDiff ℝ ∞ (F n))
    (hf : ∀ n, (padded hg hh).Matches n (radius n) (F n))
    (hi : ∀ n, Function.LeftInverse (B n) (F n))
    (k : ℕ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, G.Matches k ε (F n) ∧ (dual G).Matches k ε (B n) := by
  have h (i) : CConvOn ∞ atTop (G.K i) (fun n => F n ∘ G.g i) (G.h i) := by
    intro x hx
    refine ⟨cthickening r (G.K i), nhds_le_nhdsSet hx (cthickening_mem_nhdsSet _ hr),
      fun y hy => (hh.patches.patch i).contDiffAt hy,
      .of_forall fun n y hy => (hc n).contDiffAt.comp y ((hg.patches.patch i).contDiffAt hy),
      fun j _ δ hδ => ?_⟩
    exact ((rad_limit.eventually_lt_const hδ).and (eventually_ge_atTop j)).mono
      fun n ⟨h₁, h₂⟩ _ hy => (((hf n i).bound hy).of_le h₂).mono h₁.le
  have hk : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top (a := (k : ℕ∞)))
  exact (GateTest.eventually_matches hε fun i => (h i).of_le hk).and
    (GateTest.eventually_matches hε fun i =>
      (cConvOn_patch_inverse (isSymp_std 2) (G.inputs.patch i) (G.outputs.patch i)
        (h i) hi).of_le hk)

variable {S : Set Fold.Plane}

structure Witness (S : Set Fold.Plane) where
  p : Fold.Plane
  C : State ≃ State
  n : ℕ
  mem : p ∈ S
  saddle : SaddleTests p.1 p.2
  rational : RationalChart C
  chart : ∃ a > 0, IsChart (std 2) (std 2) C a
  pos : 0 < n

namespace Witness

variable (w : Witness S)

def t : State ≃ State := Soft.T w.p.1 w.p.2

def forward : State → State := renorm w.t w.C w.n
def back : State → State := renorm w.t.symm w.C w.n

lemma left : Function.LeftInverse w.back w.forward :=
  (w.C.symm.left_inv.comp (w.t.left_inv.iterate _)).comp w.C.left_inv

lemma smooth {T : State → State} (h : ContDiff ℝ ∞ T) :
    ContDiff ℝ ∞ (renorm T w.C w.n) := by
  have ht (n : ℕ) : ContDiff ℝ ∞ T^[n] := by
    induction n with
    | zero => exact contDiff_id
    | succ _ ih => exact ih.comp h
  obtain ⟨_, _, hc⟩ := w.chart
  exact (hc.symm (isSymp_std _)).contDiff.comp ((ht _).comp hc.contDiff)

lemma sf : ContDiff ℝ ∞ w.forward :=
  w.smooth (Soft.contDiff_T contDiff_const contDiff_const contDiff_id)

lemma sb : ContDiff ℝ ∞ w.back :=
  w.smooth (Soft.contDiff_T_symm contDiff_const contDiff_const contDiff_id)

end Witness

lemma both (h : WeakSpec S) (G : GateTest 2) (k : ℕ) (hε : 0 < ε) :
    ∃ w : Witness S, Side G k 1 ε w.t w.C w.n ∧ Side (dual G) k 1 ε w.t.symm w.C w.n := by
  obtain ⟨r, hr, hg, hh⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
    (((canPad G).and (canPad (dual G))).filter_mono nhdsWithin_le_nhds)).exists
  have hseq (i : ℕ) : ∃ w : Witness S,
      (padded hg hh).Matches i (radius i) w.forward ∧
      SaddleGraph w.t (w.C ∘ G.exit) G.D G.A 1 (radius i) ∧
      SaddleGraph w.t.symm (w.C ∘ G.entry) G.D G.A 1 (radius i) :=
    let ⟨p, hp, hs, C, hrat, ⟨hc, n, hn, hm⟩, hf, hb⟩ :=
      h (padded hg hh) i (radius i) (rad_pos i)
    ⟨⟨p, C, n, hp, hs, hrat, hc, hn⟩, hm, hf, hb⟩
  choose w hm hf hb using hseq
  have he := both_matches hr (fun i => (w i).sf) hm (fun i => (w i).left) k hε
  obtain ⟨i, hi, hf', hb'⟩ := ((rad_limit.eventually_lt_const hε).and he).exists
  exact ⟨w i, ⟨(w i).sf, hf', weaken (hf i) le_rfl hi.le⟩,
    (w i).sb, hb', weaken (hb i) le_rfl hi.le⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Upgrade

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U

open Upgrade

/-- Upgrade graph access to the full form of Lemma U (including `C^k`
bounds on both graphs). Works for any set of allowed parameters. -/
public theorem upgrade {S} (h : WeakSpec S) : FullSpec S := by
  intro G k ε hε
  have hk := k.le_succ
  have hk' := Nat.succ_pos k
  obtain ⟨H, _, hδ, f₁, b₁⟩ := expand G hk' hε
  obtain ⟨J, _, hη, b₂, f₂⟩ := expand (dual H) hk' hδ
  obtain ⟨w, hf, hb⟩ := both h (dual J) (k + 1) hη
  have front := f₁ (f₂ hf)
  have back := b₁ (b₂ hb)
  exact ⟨w.p, w.mem, w.saddle, w.C, w.rational,
    ⟨w.chart, w.n, w.pos, fun i => (front.hit i).of_le hk⟩,
    weaken front.graph hk le_rfl, weaken back.graph hk le_rfl⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.U
