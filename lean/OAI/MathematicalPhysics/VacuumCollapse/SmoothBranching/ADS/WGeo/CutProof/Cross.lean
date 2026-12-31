module

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.ShortAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetPair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# Mirror crossings

We treat any bounded leg whose end is away from the mirror. High-order
estimates hold piecewise at the start, and there is C² regularity even
through the mirror. The key is to decompose into short legs; on each,
split the flow at a mirror hit (which need not be intermediate!). Each
piece thus runs in a single smooth medium. The hitting time estimates
come from the implicit function theorem; this works as the model ray
crosses the mirror transversely.

Here we prove `CrossTheory` and a quantitative version with local flow
estimates by `Tune`. The latter we will use for light cuts.

First we give some calculus for crossings and cuts.

* `Tune`: a map is close in C^k to a model; work with the ultrafilter
  to streamline the proofs of uniform bounds. In particular we give
  an implicit function theorem for such estimates.
* A piecewise smooth solution of a transport equation across a transverse
  hyperplane has some automatic extra smoothness (used for the mirror).
* For a background close to empty (`Media`), `ShortTheory` gives
  the local flow estimates. We also record the inlet transport equation
  and how a ray meets the wall (`Glint`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.CutProof

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

section
open scoped Ultra.Auction

open Set Filter Ultra
open scoped Topology ContDiff
open scoped FastInstances FastInstances.Normed

lemma near_of_tiny {E : Type} [NormedAddCommGroup E] {x y : Hy E} {a : E}
    {b : Budget} (hx : Near (𝓝 a) x) (h : ‖y - x‖ ≺[b] 1) : Near (𝓝 a) y := by
  apply hx.trans_dist
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  change Ev (dist (dist x y) 0 < ε)
  have h' : Ev (‖y - x‖ < ε) := by aprice [h, hε]
  filter_upwards [h'] with i h'
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm, dist_eq_norm]

lemma near_segment {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y z : Hy E} {a : E}
    (hx : Near (𝓝 a) x) (hy : Near (𝓝 a) y) (hz : Ev (z ∈ segment ℝ x y)) :
    Near (𝓝 a) z := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hb := Metric.ball_mem_nhds a hε
  exact ((hx.mem hb).and ((hy.mem hb).and hz)).mono fun e =>
    (convex_ball a ε).segment_subset e.1 e.2.1 e.2.2

variable {E : Type} [TopologicalSpace E] [FirstCountableTopology E] {x₀ : E} {x : Hy E} in
/-- At all points near x₀ suffices; they also test germs there. -/
lemma near_germ {P : Hy (E → Prop)} (hx : Near (𝓝 x₀) x)
    (h : ∀ y : Hy E, Near (𝓝 x₀) y → Ev (P y)) :
    Ev (∀ᶠ z in 𝓝 x, P z) := by
  obtain ⟨s, hs, t, ht, hst⟩ := mem_prod_iff.mp ((eventually_prod_near P).mpr h)
  filter_upwards [hs, hx.tendsto.eventually (eventually_eventually_nhds.mpr ht)] with i hi hx
  filter_upwards [hx] with z hz
  exact hst (show (i, z) ∈ s ×ˢ t from ⟨hi, hz⟩)

/-! ## Quantitative local estimates -/

/-- Error scale tending to zero. -/
structure Rate where
  ε : Hy ℝ
  nn : Ev (0 ≤ ε)
  small : ε ≺[Budget.base] 1

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Local O(ε) comparison in C^k to a smooth model. We work near some
fixed argument `x₀`. Also records C^n regularity (to track smoothness
even as we only ask finite estimates). -/
structure Tune (r : Rate) (k : ℕ) (n : ℕ∞) (x₀ : E) (f₀ : E → F) (f : Hy (E → F)) : Prop where
  model : ContDiffAt ℝ ∞ f₀ x₀
  cd {x : Hy E} : Near (𝓝 x₀) x → Ev (ContDiffAt ℝ n f x)
  pair {x : Hy E} : Near (𝓝 x₀) x → PairAt Budget.base k r.ε f f₀ x x

namespace Tune
open SmoothBranching.Extensions

variable {r : Rate} {k : ℕ} {n : ℕ∞} {x₀ : E} {f₀ : E → F} {f : Hy (E → F)} {x : Hy E}

lemma tends (h : Tune r k n x₀ f₀ f) : TendsCAt k uf @f f₀ x₀ := by
  have hc : ContDiffAt ℝ k f₀ x₀ := h.model.of_le (WithTop.coe_le_coe.mpr le_top)
  refine .of_near_jet hc fun x hx => ⟨(h.pair hx).left.cd, fun l hl => ?_⟩
  refine near_of_tiny (hc.tendsCAt.near_jet hx hl) (((h.pair hx).iter ?_).trans_strict r.small)
  exact_mod_cast hl

lemma near (h : Tune r k n x₀ f₀ f) (hx : Near (𝓝 x₀) x) :
    Near (𝓝 (f₀ x₀)) (f x) :=
  h.tends.near hx

lemma mono {l : ℕ} {m : ℕ∞} (h : Tune r k n x₀ f₀ f) (hl : l ≤ k) (hm : m ≤ n) :
    Tune r l m x₀ f₀ f where
  model := h.model
  cd hx := (h.cd hx).mono fun hc => hc.of_le (WithTop.coe_le_coe.mpr hm)
  pair hx := (h.pair hx).of_le hl

lemma of_pair (hc : ContDiffAt ℝ ∞ f₀ x₀)
    (hp : ∀ x : Hy E, Near (𝓝 x₀) x → PairAt Budget.base k r.ε f f₀ x x) :
    Tune r k k x₀ f₀ f where
  model := hc
  cd hx := by simpa only [WithTop.coe_natCast] using (hp _ hx).left.cd
  pair := hp _

lemma of_jet (hc : ContDiffAt ℝ ∞ f₀ x₀)
    (hj : ∀ x : Hy E, Near (𝓝 x₀) x → JetAt Budget.base k r.ε (f - f₀) x) :
    Tune r k k x₀ f₀ f :=
  of_pair hc fun x hx =>
    .of_right (.of_near (hc.of_le (WithTop.coe_le_coe.mpr le_top)) hx) r.small.bound (hj x hx)

lemma standard_at (hc : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ f₀ x) :
    Tune r k n x₀ f₀ f₀ where
  model := hc.self_of_nhds
  cd hx := hx.tendsto.eventually (hc.mono fun _ h => h.of_le (WithTop.coe_le_coe.mpr le_top))
  pair hx := .refl (.of_near (hc.self_of_nhds.of_le (WithTop.coe_le_coe.mpr le_top)) hx)

lemma standard (hc : ContDiff ℝ ∞ f₀) : Tune r k n x₀ f₀ f₀ :=
  standard_at (.of_forall fun _ => hc.contDiffAt)

lemma via {g₀ : E → F} {g : Hy (E → F)} (h : Tune r k n x₀ f₀ f)
    (e₀ : g₀ =ᶠ[𝓝 x₀] f₀) (e : ∀ x : Hy E, Near (𝓝 x₀) x → Ev (g x = f x)) :
    Tune r k n x₀ g₀ g := by
  have hg (x : Hy E) (hx : Near (𝓝 x₀) x) : Ev (g =ᶠ[𝓝 x] f) :=
    near_germ (P := fun x => g x = f x) hx e
  exact ⟨h.model.congr_of_eventuallyEq e₀, fun hx =>
    ((h.cd hx).and (hg _ hx)).mono fun z => z.1.congr_of_eventuallyEq z.2,
    fun hx => (h.pair hx).congr (hg _ hx) (hx.tendsto.eventually e₀.eventually_nhds)⟩

lemma change {g₀ : E → F} (h : Tune r k n x₀ f₀ f)
    (e₀ : g₀ =ᶠ[𝓝 x₀] f₀) : Tune r k n x₀ g₀ f :=
  h.via e₀ fun _ _ => .of_forall rfl

lemma as {g : Hy (E → F)} (h : Tune r k n x₀ f₀ f)
    (e : ∀ x : Hy E, Near (𝓝 x₀) x → Ev (g x = f x)) : Tune r k n x₀ f₀ g :=
  h.via .rfl e

lemma comp {g₀ : F → G} {g : Hy (F → G)}
    (hg : Tune r k n (f₀ x₀) g₀ g) (hf : Tune r k n x₀ f₀ f) :
    Tune r k n x₀ (fun x => g₀ (f₀ x)) (fun x => g (f x)) where
  model := hg.model.comp _ hf.model
  cd hx := ((hg.cd (hf.near hx)).and (hf.cd hx)).mono fun z => z.1.comp _ z.2
  pair hx := by
    have a := hf.pair hx
    have hy := hf.near hx
    exact a.comp_left ((hg.pair hy).trans (.of_near
      (hg.model.of_le (WithTop.coe_le_coe.mpr le_top)) hy
      (hx.map_nhds hf.model.continuousAt) a.val))

lemma thenDo {g₀ : F → G} {g : Hy (F → G)}
    (hf : Tune r k n x₀ f₀ f) (hg : Tune r k n (f₀ x₀) g₀ g) :
    Tune r k n x₀ (fun x => g₀ (f₀ x)) (fun x => g (f x)) :=
  hg.comp hf

lemma prodMk {g₀ : E → G} {g : Hy (E → G)}
    (hf : Tune r k n x₀ f₀ f) (hg : Tune r k n x₀ g₀ g) :
    Tune r k n x₀ (fun x => (f₀ x, g₀ x)) (fun x => (f x, g x)) where
  model := hf.model.prodMk hg.model
  cd hx := ((hf.cd hx).and (hg.cd hx)).mono fun z => z.1.prodMk z.2
  pair hx := (hf.pair hx).prodMk (hg.pair hx)

lemma map (h : Tune r k n x₀ f₀ f) (g : F → G) (hc : ContDiff ℝ ∞ g) :
    Tune r k n x₀ (fun x => g (f₀ x)) (fun x => g (f x)) :=
  (standard hc).comp h

lemma post (h : Tune r k n x₀ f₀ f) (g : F → G)
    (hc : ∀ᶠ y in 𝓝 (f₀ x₀), ContDiffAt ℝ ∞ g y) :
    Tune r k n x₀ (fun x => g (f₀ x)) (fun x => g (f x)) :=
  (standard_at hc).comp h

lemma const (v : F) : Tune r k n x₀ (fun _ => v) (fun _ => v) := standard contDiff_const

protected lemma id : Tune r k n x₀ id id := standard contDiff_id

lemma add {g₀ : E → F} {g : Hy (E → F)}
    (hf : Tune r k n x₀ f₀ f) (hg : Tune r k n x₀ g₀ g) :
    Tune r k n x₀ (fun x => f₀ x + g₀ x) (fun x => f x + g x) :=
  (hf.prodMk hg).map (fun y => y.1 + y.2) (contDiff_fst.add contDiff_snd)

lemma sub {g₀ : E → F} {g : Hy (E → F)}
    (hf : Tune r k n x₀ f₀ f) (hg : Tune r k n x₀ g₀ g) :
    Tune r k n x₀ (fun x => f₀ x - g₀ x) (fun x => f x - g x) :=
  (hf.prodMk hg).map (fun y => y.1 - y.2) (contDiff_fst.sub contDiff_snd)

/-! ### Inversion -/

lemma invertible [CompleteSpace E] (h : Tune r k n x₀ f₀ f)
    (hk : 1 ≤ k) (hd : (fderiv ℝ f₀ x₀).IsInvertible) (hx : Near (𝓝 x₀) x) :
    Ev ((fderiv ℝ f x).IsInvertible) :=
  hx.index_pair.tendsto.eventually (h.tends.eventually_invertible (by exact_mod_cast hk) hd)

lemma jet_of_tends (ht : TendsCAt k uf @f f₀ x₀) (hx : Near (𝓝 x₀) x) :
    JetAt Budget.base k 1 f x := by
  have h := ((ht.tendsto_jnorm le_rfl).comp hx.index_pair.tendsto).eventually
    (ge_mem_nhds (lt_add_one _))
  exact JetAt.of_bound (.const _) ((ht.ev_contDiffAt hx (by simp)).and h)

private lemma cd_inv [CompleteSpace E] {m : ℕ∞ω} {a : E → F} {b : F → E} {x : E}
    (hc : ContDiffAt ℝ m a x) (hd : (fderiv ℝ a x).IsInvertible)
    (hl : ∀ᶠ y in 𝓝 x, b (a y) = y) (hm : m ≠ 0) : ContDiffAt ℝ m b (a x) := by
  obtain ⟨L, e⟩ := hd
  have h := hc.hasStrictFDerivAt hm
  rw [← e] at h
  exact (hc.to_localInverse h.hasFDerivAt hm).congr_of_eventuallyEq
    (h.localInverse_unique hl)

lemma inverse [CompleteSpace E] (h : Tune r k n x₀ f₀ f)
    (hk : 1 ≤ k) (hn : 1 ≤ n) (hd : (fderiv ℝ f₀ x₀).IsInvertible) :
    ∃ (b₀ : F → E) (b : Hy (F → E)), Tune r k n (f₀ x₀) b₀ b ∧
      (∀ᶠ x in 𝓝 x₀, b₀ (f₀ x) = x) ∧
      (∀ᶠ y in 𝓝 (f₀ x₀), f₀ (b₀ y) = y) ∧
      (∀ x : Hy E, Near (𝓝 x₀) x → Ev (b (f x) = x)) ∧
      ∀ y : Hy F, Near (𝓝 (f₀ x₀)) y → Ev (f (b y) = y) := by
  obtain ⟨b, b₀, ht, hl, hl₀, hr, hr₀⟩ := h.tends.exists_inverse (by exact_mod_cast hk) hd
  change Hy (F → E) at b
  have hl' (x : Hy E) (hx : Near (𝓝 x₀) x) : Ev (b (f x) = x) :=
    hx.index_pair.tendsto.eventually hl
  have hr' (y : Hy F) (hy : Near (𝓝 (f₀ x₀)) y) : Ev (f (b y) = y) :=
    hy.index_pair.tendsto.eventually hr
  refine ⟨b₀, b, ?_, hl₀, hr₀, hl', hr'⟩
  have hb (y : Hy F) (hy : Near (𝓝 (f₀ x₀)) y) : Near (𝓝 x₀) (b y) := by
    simpa only [hl₀.self_of_nhds] using ht.near hy
  have hb₀ := cd_inv h.model hd hl₀ (by simp)
  refine ⟨hb₀, ?_, ?_⟩
  · intro y hy
    have hx := hb y hy
    filter_upwards [hr' y hy, h.cd hx, h.invertible hk hd hx,
      near_germ (P := fun z => b (f z) = z) hx hl'] with i he hc hd hl
    rw [← he]
    exact cd_inv hc hd hl (by exact_mod_cast (zero_lt_one.trans_le hn).ne')
  · intro y hy
    have hx := hb y hy
    have p := (h.pair hx).symm.comp (.refl (jet_of_tends ht hy))
    refine (p.comp_left (.of_near (hb₀.of_le (WithTop.coe_le_coe.mpr le_top))
      (hx.map_nhds h.model.continuousAt) (h.near hx) p.val)).congr ?_ ?_
    · exact near_germ (P := fun z => b z = b₀ (f₀ (b z))) hy fun z hz =>
        (hb z hz).tendsto.eventually (hl₀.mono fun _ he => he.symm)
    · exact near_germ (P := fun z => b₀ z = b₀ (f (b z))) hy fun z hz =>
        (hr' z hz).mono fun he => congrArg _ he.symm

/-- Implicit functions with uniform estimates near a simple model root. -/
lemma implicit [CompleteSpace E] [CompleteSpace F]
    {R₀ : E × F → G} {R : Hy (E × F → G)} {y₀ : F}
    (h : Tune r k n (x₀, y₀) R₀ R) (hk : 1 ≤ k) (hn : 1 ≤ n) (he : R₀ (x₀, y₀) = 0)
    (hd : (fderiv ℝ (fun y => R₀ (x₀, y)) y₀).IsInvertible) :
    ∃ (b₀ : E → F) (b : Hy (E → F)), Tune r k n x₀ b₀ b ∧ b₀ x₀ = y₀ ∧
      (∀ᶠ x in 𝓝 x₀, R₀ (x, b₀ x) = 0) ∧
      ∀ x : Hy E, Near (𝓝 x₀) x → Ev (R (x, b x) = 0) := by
  have hd' : (fderiv ℝ (fun z => (z.1, R₀ z)) (x₀, y₀)).IsInvertible := by
    have hc := h.model.differentiableAt (by simp)
    rw [differentiableAt_fst.fderiv_prodMk hc, fderiv_fst]
    apply invertible_triangular
    rwa [← fderiv_slice2 hc]
  obtain ⟨b₀, b, hb, hl, hr₀, -, hr⟩ := ((standard contDiff_fst).prodMk h).inverse hk hn hd'
  rw [he] at hb hr₀ hr
  have h0 := hl.self_of_nhds
  rw [he] at h0
  have hp : Tune r k n x₀ (fun x => (x, (0 : G))) (fun x => (x, (0 : G))) :=
    standard (contDiff_id.prodMk contDiff_const)
  have solve {a : E × F → G} {z : E × F} {x : E}
      (e : (z.1, a z) = (x, 0)) : a (x, z.2) = 0 := by
    obtain ⟨rfl, h⟩ := Prod.mk.inj e
    exact h
  refine ⟨fun x => (b₀ (x, 0)).2, fun x => (b (x, 0)).2,
    (hp.thenDo hb).map Prod.snd contDiff_snd, congrArg Prod.snd h0, ?_, ?_⟩
  · exact ((continuousAt_id.prodMk continuousAt_const).eventually hr₀).mono fun _ => solve
  · exact fun _ hx => (hr _ (hx.prodMk (.const _))).mono fun e => solve e

end Tune

/-! ## Through a transverse hyperplane -/

/-- Equality on one side near x. -/
def Side (L : E →L[ℝ] ℝ) (x : E) (f g : E → F) : Prop :=
  ∀ᶠ y in 𝓝 x, 0 ≤ L y → f y = g y

namespace Side

variable {L : E →L[ℝ] ℝ} {x : E} {f g : E → F}

section
omit [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma eventually (h : Side L x f g) : ∀ᶠ y in 𝓝 x, Side L y f g :=
  eventually_eventually_nhds.mpr h

lemma at_point (h : Side L x f g) (hx : 0 ≤ L x) : f x = g x :=
  (show ∀ᶠ y in 𝓝 x, 0 ≤ L y → f y = g y from h).self_of_nhds hx

lemma within (h : Side L x f g) : f =ᶠ[𝓝[{y | 0 ≤ L y}] x] g :=
  eventually_nhdsWithin_iff.mpr h

lemma germ (h : Side L x f g) (hx : 0 < L x) : f =ᶠ[𝓝 x] g := by
  filter_upwards [h, L.continuous.continuousAt.eventually (le_mem_nhds hx)]
    with y hy using hy

end

lemma unique (L : E →L[ℝ] ℝ) : UniqueDiffOn ℝ {y | 0 ≤ L y} := by
  refine uniqueDiffOn_convex (convex_halfSpace_ge L.isLinear 0) ?_
  by_cases h : ∃ y, 0 < L y
  · obtain ⟨y, hy⟩ := h
    exact ⟨y, mem_interior_iff_mem_nhds.mpr
      (L.continuous.continuousAt.eventually (le_mem_nhds hy))⟩
  push Not at h
  exact ⟨0, mem_interior_iff_mem_nhds.mpr
    (Eventually.of_forall fun y => by simpa using h (-y))⟩

lemma derivWithin {A : E →L[ℝ] F}
    (h : Side L x f g) (hg : HasFDerivAt g A x) (hx : 0 ≤ L x) :
    HasFDerivWithinAt f A {y | 0 ≤ L y} x :=
  hg.hasFDerivWithinAt.congr_of_eventuallyEq h.within (h.at_point hx)

lemma deriv_eq {A B : E →L[ℝ] F}
    (h : Side L x f g) (hf : HasFDerivAt f A x) (hg : HasFDerivAt g B x)
    (hx : 0 ≤ L x) : A = B :=
  (unique L x hx).eq hf.hasFDerivWithinAt (h.derivWithin hg hx)

lemma diff_near (hf : ContDiffAt ℝ 1 f x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  (hf.eventually (by simp)).mono fun _ hy => hy.differentiableAt one_ne_zero

lemma derivs (h : Side L x f g) (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hg : ContDiffAt ℝ 1 g x) :
    Side L x (fderiv ℝ f) (fderiv ℝ g) := by
  filter_upwards [h.eventually, hf, diff_near hg] with y hy hf hg
  exact hy.deriv_eq hf.hasFDerivAt hg.hasFDerivAt

variable {e : E → F}

lemma cover (L : E →L[ℝ] ℝ) :
    {y | 0 ≤ L y} ∪ {y | 0 ≤ (-L) y} = univ :=
  eq_univ_of_forall fun y => (le_total 0 (L y)).imp_right neg_nonneg.mpr

omit [NormedSpace ℝ F] in
lemma continuous
    (hp : Side L x f g) (hm : Side (-L) x f e)
    (hg : ContinuousAt g x) (he : ContinuousAt e x) :
    ContinuousAt f x := by
  rcases lt_trichotomy 0 (L x) with hx|hx|hx
  · exact hg.congr (hp.germ hx).symm
  · rw [← continuousWithinAt_univ, ← cover L]
    exact (hg.continuousWithinAt.congr_of_eventuallyEq_of_mem hp.within hx.le).union
      (he.continuousWithinAt.congr_of_eventuallyEq_of_mem hm.within (neg_nonneg.mpr hx.ge))
  · exact he.congr (hm.germ (neg_pos.mpr hx)).symm

lemma cd_one
    (hp : Side L x f g) (hm : Side (-L) x f e)
    (hg : ContDiffAt ℝ 1 g x) (he : ContDiffAt ℝ 1 e x)
    (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) : ContDiffAt ℝ 1 f x := by
  have hc : ∀ᶠ y in 𝓝 x, ContinuousAt (fderiv ℝ f) y := by
    filter_upwards [(hp.derivs hd hg).eventually, (hm.derivs hd he).eventually,
      hg.eventually (by simp), he.eventually (by simp)] with y a b hg he
    exact a.continuous b (hg.continuousAt_fderiv one_ne_zero) (he.continuousAt_fderiv one_ne_zero)
  exact contDiffAt_one_iff.mpr ⟨_, _, hc.and hd, fun _ h => h.1.continuousWithinAt,
    fun _ h => h.2.hasFDerivAt⟩

private lemma tangent
    (hp : Side L x f g) (hm : Side (-L) x f e) (hx : L x = 0)
    {A B : E →L[ℝ] F} (hg : HasFDerivAt g A x) (he : HasFDerivAt e B x)
    {v : E} (hv : L v = 0) : A v = B v := by
  let c := fun t : ℝ => x + t • v
  have hc : HasDerivAt c v 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have h0 : c 0 = x := by simp [c]
  rw [← h0] at hg he
  refine (hg.comp_hasDerivAt _ hc).unique
    ((he.comp_hasDerivAt _ hc).congr_of_eventuallyEq ?_)
  have ht : Tendsto c (𝓝 0) (𝓝 x) := by rw [← h0]; exact hc.continuousAt
  filter_upwards [ht.eventually hp, ht.eventually hm] with t hp hm
  have hl : L (c t) = 0 := by simp [c, hx, hv]
  exact (hp hl.ge).symm.trans (hm (neg_nonneg.mpr hl.le))

variable {X : E → E}

private lemma transverse
    (hp : Side L x (fderiv ℝ f) (fderiv ℝ g)) (hx : 0 ≤ L x)
    (hg : ContDiffAt ℝ 2 g x) (hX : DifferentiableAt ℝ X x)
    (he : ∀ᶠ y in 𝓝 x, fderiv ℝ f y (X y) = 0) (v : E) :
    fderiv ℝ (fderiv ℝ g) x (X x) v =
      -fderiv ℝ f x (fderiv ℝ X x v) := by
  have h : Side L x (fun _ => (0:F)) (fun y => fderiv ℝ g y (X y)) := by
    filter_upwards [hp, he] with y hy he using fun hh => by rw [← hy hh, he]
  have hd := h.deriv_eq (hasFDerivAt_const ..)
    (((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.clm_apply
      hX.hasFDerivAt) hx
  rw [(hg.isSymmSndFDerivAt (by simp)), hp.at_point hx]
  exact eq_neg_of_add_eq_zero_right (congrArg (fun B : E →L[ℝ] F => B v) hd.symm)

private lemma transported_diff
    (hp : Side L x (fderiv ℝ f) (fderiv ℝ g))
    (hm : Side (-L) x (fderiv ℝ f) (fderiv ℝ e))
    (hg : ContDiffAt ℝ 2 g x) (he : ContDiffAt ℝ 2 e x)
    (hX : DifferentiableAt ℝ X x) (ht : L (X x) ≠ 0)
    (hf : ∀ᶠ y in 𝓝 x, fderiv ℝ f y (X y) = 0) :
    DifferentiableAt ℝ (fderiv ℝ f) x := by
  have a := ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have b := ((he.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  rcases lt_trichotomy 0 (L x) with hx|hx|hx
  · exact (a.congr_of_eventuallyEq (hp.germ hx)).differentiableAt
  · have hn : 0 ≤ (-L) x := neg_nonneg.mpr hx.ge
    have h : fderiv ℝ (fderiv ℝ g) x = fderiv ℝ (fderiv ℝ e) x := by
      have ht' : fderiv ℝ (fderiv ℝ g) x (X x) = fderiv ℝ (fderiv ℝ e) x (X x) := by
        ext
        rw [hp.transverse hx.le hg hX hf, hm.transverse hn he hX hf]
      apply ContinuousLinearMap.ext
      intro v
      have hs : L (v - (L v / L (X x)) • X x) = 0 := by
        rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ ht, sub_self]
      have := hp.tangent hm hx.symm a b hs
      simpa only [map_sub, map_smul, ht', sub_left_inj] using this
    rw [h] at a
    have hd := (hp.derivWithin a hx.le).union (hm.derivWithin b hn)
    rw [cover, hasFDerivWithinAt_univ] at hd
    exact hd.differentiableAt
  · exact (b.congr_of_eventuallyEq (hm.germ (neg_pos.mpr hx))).differentiableAt

/-- For a transported function across a transverse wall, piecewise
regularity gives full C² regularity. Indeed the two second derivatives
at the wall agree given one tangential argument. The remaining component
is determined by differentiation of the transport equation. -/
lemma transported
    (hp : Side L x f g) (hm : Side (-L) x f e)
    (hc : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 2 g x) (he : ContDiffAt ℝ 2 e x)
    (hX : ContDiffAt ℝ 1 X x) (ht : L (X x) ≠ 0)
    (hf : ∀ᶠ y in 𝓝 x, fderiv ℝ f y (X y) = 0) :
    ContDiffAt ℝ 2 f x := by
  have a := hp.derivs (diff_near hc) (hg.of_le (by norm_num))
  have b := hm.derivs (diff_near hc) (he.of_le (by norm_num))
  refine (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
    ⟨_, ⟨_, diff_near hc, fun _ h => h.hasFDerivAt⟩,
      a.cd_one b (hg.fderiv_right (by norm_num)) (he.fderiv_right (by norm_num)) ?_⟩
  filter_upwards [a.eventually, b.eventually, hg.eventually (by simp), he.eventually (by simp),
    diff_near hX, (L.continuous.continuousAt.comp hX.continuousAt).eventually_ne ht,
    eventually_eventually_nhds.mpr hf] using fun _ => transported_diff

lemma jet {k : ℕ} (h : Side L x f g)
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) (hx : 0 ≤ L x) :
    jnorm k (f - g) x = 0 := by
  have hz : Side L x (f - g) 0 := by
    filter_upwards [h] with y e using fun hy => sub_eq_zero.mpr (e hy)
  refine le_antisymm (jnorm_le_iff.mpr fun i hi => ?_) (jnorm_nonneg ..)
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv (n := i) (f := f - g) (unique L)
      ((hf.sub hg).of_le (by exact_mod_cast hi)) hx,
    hz.within.iteratedFDerivWithin_eq (hz.at_point hx), iteratedFDerivWithin_zero,
    Pi.zero_apply, norm_zero]

lemma jets {k : ℕ} (h : Side L x f g)
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    ∀ᶠ y in 𝓝 x, 0 ≤ L y → f y = g y ∧ jnorm k (f - g) y = 0 := by
  filter_upwards [h.eventually, hf.eventually (by simp), hg.eventually (by simp)] with y a b c hy
  exact ⟨a.at_point hy, a.jet b c hy⟩

end Side

/-! ## Backgrounds and short legs -/

open Ray Matrix
open scoped Real Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix

lemma small_value {g : Ray.Metric} {k : ℕ} {ε : ℝ}
    (h : Small g k ε) (x : ESU) : ‖g x - ESU.eta‖ ≤ ε := by
  have hx : rad (incl x).2 = 1 := rad_eq_one.mpr x.2.2
  simpa only [Pi.sub_apply, lift_incl, empty] using
    (norm_le_jnorm ..).trans (h (incl x) (by rw [hx]; norm_num) (by rw [hx]; norm_num))

lemma small_nonneg {g : Ray.Metric} {k : ℕ} {ε : ℝ} (h : Small g k ε) : 0 ≤ ε :=
  (norm_nonneg _).trans (small_value h (0, 1))

private lemma bounds_zero (k : ℕ) (T r R : ℝ) :
    Bounds 0 k T r R 0 where
  cd _ := contDiffAt_const
  jet _ := le_of_eq jnorm_zero_fun
  lip _ _ := by simp

private lemma estimates_zero {g : Ray.Metric} {k : ℕ} {T r R C δ : ℝ}
    (he : g = empty) (h : Estimates g k T r R C δ) :
    Estimates g k T r R C 0 where
  flow := h.flow
  speed := h.speed
  flow_err s := by rw [he, sub_self]; exact bounds_zero ..
  speed_err s := by rw [he, sub_self]; exact bounds_zero ..

/-- The flow will be studied at this regularity and order of estimate.
We ask one more derivative of the metric than of the flow. -/
structure Media (r : Rate) (k : ℕ) (n : ℕ∞) (g : Hy Ray.Metric) : Prop where
  one : 1 ≤ k
  le : ↑k ≤ n
  regular : Ev (g.Regular ((n:ℕ∞ω)+1))
  small : Ev (Small g (k+1) r.ε)

variable {r : Rate} {k : ℕ} {n : ℕ∞} {g : Hy Ray.Metric}

namespace Media

lemma one' (h : Media r k n g) : (1 : ℕ∞ω) ≤ ↑n := by
  have a : (1:ℕ∞ω) ≤ ↑k := by exact_mod_cast h.one
  exact a.trans (WithTop.coe_le_coe.mpr h.le)

lemma good (h : Media r k n g) : Ev (Good g) := by
  obtain ⟨δ, hδ, p⟩ := near_empty_good
  have ht : Ev (r.ε < δ) := by aprice [r.small, hδ]
  filter_upwards [h.regular, h.small, ht] with i hc hs ht
  exact p g (hc.of_le ((by simpa only [one_add_one_eq_two] using add_le_add_left h.one' 1))) fun x =>
    (small_value hs x).trans_lt ht

lemma mild (hg : Ev (Good g)) (hs : Ev (Small g 2 r.ε)) : Media r 1 1 g :=
  ⟨le_rfl, le_rfl, hg.mono fun h => h.regular, hs⟩

lemma estimates [ShortTheory] (h : Media r k n g) (T a b : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ Ev (Estimates g k T a b C (C*r.ε)) := by
  obtain ⟨C, δ, hC, hδ, p⟩ := ShortTheory.quantitative k h.one T a b ha
  refine ⟨C, hC, ?_⟩
  have ht : Ev (r.ε < δ) := by aprice [r.small, hδ]
  filter_upwards [h.regular, h.small, h.good, r.nn, ht] with i hc hs hg hn ht
  specialize p g hg (hc.of_le (add_le_add_left (WithTop.coe_le_coe.mpr h.le) _))
  rcases eq_or_lt_of_le hn with he|he
  · rw [← he, mul_zero]
    have hp := half_pos hδ
    exact estimates_zero (funext fun x => sub_eq_zero.mp
      (norm_le_zero_iff.mp (he ▸ small_value hs x)))
      (p _ hp (half_lt_self hδ) fun x hx hx' => (hs x hx hx').trans (he ▸ hp.le))
  exact p _ he ht hs

lemma basic (h : Media r k n g) : Media r 1 1 g :=
  mild h.good (h.small.mono fun hs x hx hx' =>
    (jnorm_mono (Nat.add_le_add_right h.one 1) ..).trans (hs x hx hx'))

end Media

/-- A bounded leg, centered at τ. -/
def shift (τ : ℝ) (z : Args) : Args := (τ+z.1, τ+z.2.1, z.2.2)

def leg (g : Ray.Metric) (τ : ℝ) (s : Sense) : Args → Space :=
  joint g s ∘ shift τ

lemma shift_add (τ : ℝ) (z : Args) : shift τ z = (τ, τ, (0:Space)) + z := by
  rcases z with ⟨a, b, x⟩
  change (_, _, _) = (_, _, _ + x)
  rw [zero_add]

lemma valid_near {x : Space} (hx : x ∈ valid) : valid ∈ 𝓝 x :=
  valid_open.mem_nhds hx

lemma band_near {x : Space} (hx : x ∈ valid) :
    ∃ a b, 0 < a ∧ ∀ᶠ y in 𝓝 x, band a b y := by
  obtain ⟨a, ha, hq, hp⟩ : ∃ a, 0 < a ∧ a < rad x.1 ∧ a < rad x.2 := by
    simpa only [lt_min_iff] using
      exists_between (lt_min (rad_pos_iff.mpr hx.1) (rad_pos_iff.mpr hx.2))
  obtain ⟨b, hb⟩ := exists_gt (max (rad x.1) (rad x.2))
  obtain ⟨c, d⟩ := max_lt_iff.mp hb
  refine ⟨a, b, ha, ?_⟩
  filter_upwards [(continuous_rad.comp continuous_fst).continuousAt.eventually
    (Icc_mem_nhds hq c), (continuous_rad.comp continuous_snd).continuousAt.eventually
    (Icc_mem_nhds hp d)] with y h h'
  exact ⟨h, h'⟩

lemma legs_near {z : Args} (hz : z.2.2 ∈ valid) :
    ∃ T a b, 0 < a ∧ ∀ᶠ y in 𝓝 z, ∀ τ, shift τ y ∈ legs T a b := by
  obtain ⟨a, b, ha, hb⟩ := band_near hz
  obtain ⟨T, hT⟩ := exists_gt |z.2.1 - z.1|
  refine ⟨T, a, b, ha, ?_⟩
  filter_upwards [continuous_snd.snd.continuousAt.eventually hb,
    (continuous_snd.fst.sub continuous_fst).abs.continuousAt.eventually (ge_mem_nhds hT)]
    with y hy ht τ
  exact ⟨by simpa only [shift, add_sub_add_left_eq_sub] using! ht, hy⟩

lemma leg_empty [FlowTheory] (τ : ℝ) (s : Sense) {z : Args} (hz : z.2.2 ∈ valid) :
    leg empty τ s z = joint empty s z := by
  unfold leg joint
  simp only [Function.comp_apply, shift, liftFlow_eq]
  rw [flow_empty _ _ _ hz.2, flow_empty _ _ _ hz.2, add_sub_add_left_eq_sub]

lemma cd_empty [FlowTheory] (s : Sense) {z : Args} (hz : z.2.2 ∈ valid) :
    ContDiffAt ℝ ∞ (joint empty s) z :=
  empty_good.cd_joint_of s _ _ (by simp) (by simp) (fun _ _ => contDiffAt_const) hz

lemma Media.tune [FlowTheory] [ShortTheory] (h : Media r k n g) (τ : Hy ℝ)
    (s : Sense) {z : Args} (hz : z.2.2 ∈ valid) :
    Tune r k n z (joint empty s) (leg g τ s) := by
  have hz' := continuous_snd.snd.continuousAt.eventually (valid_near hz)
  refine ⟨cd_empty _ hz, ?_, ?_⟩
  · intro y hy
    filter_upwards [h.good, h.regular, hy.tendsto.eventually hz'] with i hg hc hy
    exact ContDiffAt.comp _ (hg.cd_joint_of s _ _ h.one' (by simp) hc.cd hy)
      ((contDiffAt_const.add contDiffAt_fst).prodMk
        ((contDiffAt_const.add contDiffAt_snd.fst).prodMk contDiffAt_snd.snd))
  · intro y hy
    refine .of_right (.of_near ((cd_empty s hz).of_le (WithTop.coe_le_coe.mpr le_top))
      hy) r.small.bound ?_
    obtain ⟨T, a, b, ha, p⟩ := legs_near hz
    obtain ⟨C, _, he⟩ := h.estimates T a b ha
    have e : JetAt Budget.base k r.ε (joint g s - joint empty s) (shift τ y) := by
      refine .of_bound (B := C*r.ε) (by aprice []) ?_
      filter_upwards [he, hy.tendsto.eventually p] with i g hp
      exact ⟨(g.flow_err s).cd (hp τ), (g.flow_err s).jet (hp τ)⟩
    simp only [shift_add] at e
    refine (e.comp_add_left _).congr ?_
    filter_upwards [hy.tendsto.eventually (eventually_eventually_nhds.mpr hz')] with i hy
    filter_upwards [hy] with z hz
    rw [Pi.sub_apply, ← shift_add, ← leg_empty τ s hz]
    rfl

/-! ## The inlet transport equation -/

def height : Space →L[ℝ] ℝ := (ContinuousLinearMap.proj 3).comp (.fst ..)

def door : Args →L[ℝ] ℝ := (height.comp (.snd ..)).comp (.snd ..)

def tangent (g : Ray.Metric) (τ : ℝ) (s : Sense) (a : ℝ) (x : Space) : Space :=
  field g s (τ+a) (Ray.normalize x)

def inlet (g : Ray.Metric) (τ : ℝ) (s : Sense) (z : Args) : Args :=
  let v := tangent g τ s z.1 z.2.2
  (1, 0, rad z.2.2.1 • v.1, v.2)

lemma normpos (x : Space) (hx : x ∈ valid) :
    rad x.1 • (Ray.normalize x).1 = x.1 := by
  simp [Ray.normalize, pack, unpack, unit_val hx.1]

section

variable {g₁ : Ray.Metric} (hg : Good g₁) (τ : ℝ) (s : Sense)
include hg

lemma inlet_cd {z : Args} (hz : z.2.2 ∈ valid) : ContDiffAt ℝ 1 (inlet g₁ τ s) z := by
  have hd : ContDiffAt ℝ 1 (fun z => tangent g₁ τ s z.1 z.2.2) z :=
    (hg.cd_field s _ (pack_valid (p := unpack z.2.2) hz.2)).comp (f := fun z => (τ+z.1, Ray.normalize z.2.2)) z
      ((contDiffAt_const.add contDiffAt_fst).prodMk
        ((cd_normalize hz.1).comp z contDiffAt_snd.snd))
  exact contDiffAt_const.prodMk (contDiffAt_const.prodMk
    ((((contDiffAt_rad hz.1).comp z contDiffAt_snd.snd.fst).smul hd.fst).prodMk hd.snd))

variable [FlowTheory]

lemma leg_cd {z : Args} (hz : z.2.2 ∈ valid) : ContDiffAt ℝ 1 (leg g₁ τ s) z :=
  ContDiffAt.comp _ (hg.cd_joint _ _ _ hz)
    ((contDiffAt_const.add contDiffAt_fst).prodMk
      ((contDiffAt_const.add contDiffAt_snd.fst).prodMk contDiffAt_snd.snd))

lemma leg_self (a : ℝ) {x : Space} (hx : x ∈ valid) :
    leg g₁ τ s (a, a, x) = Ray.normalize x :=
  hg.liftFlow_self _ _ hx.2

lemma leg_comp (a b c : ℝ) {x : Space} (hx : x ∈ valid) :
    leg g₁ τ s (b, c, leg g₁ τ s (a, b, x)) = leg g₁ τ s (a, c, x) :=
  hg.liftFlow_comp _ _ _ _ hx.2

lemma leg_tangent (a : ℝ) {x : Space} (hx : x ∈ valid) :
    HasDerivAt (fun u => leg g₁ τ s (a, u, x)) (tangent g₁ τ s a x) a := by
  have h := hg.liftFlow_deriv s (τ+a) (τ+a) hx.2
  rw [hg.liftFlow_self s _ hx.2] at h
  exact h.comp_const_add τ a

lemma transported {z : Args} (hz : z.2.2 ∈ valid) :
    fderiv ℝ (leg g₁ τ s) z (inlet g₁ τ s z) = 0 := by
  obtain ⟨a, b, x⟩ := z
  let y := fun u => leg g₁ τ s (a, u, x)
  let c := fun u => ((u, b, rad x.1 • (y u).1, (y u).2) : Args)
  have h0 : c a = (a, b, x) := by
    dsimp only [c, y]
    rw [leg_self hg _ _ _ hz, normpos _ hz]
    rfl
  have hy : HasDerivAt y (tangent g₁ τ s a x) a := leg_tangent hg τ s a hz
  have hc : HasDerivAt c (inlet g₁ τ s (a, b, x)) a :=
    (hasDerivAt_id' a).prodMk ((hasDerivAt_const _ _).prodMk
      ((((ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp_hasDerivAt a hy).const_smul
        (rad x.1)).prodMk ((ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp_hasDerivAt a hy)))
  have e (u : ℝ) : leg g₁ τ s (c u) = leg g₁ τ s (a, b, x) := by
    refine Eq.trans ?_ (leg_comp hg τ s a u b hz)
    change leg _ _ _ _ = leg _ _ _ (_, _, y u)
    simp only [c, leg, Function.comp_apply, joint, shift, liftFlow_eq, unpack,
      unit_smul (rad_pos_iff.mpr hz.1)]
  have h := ((leg_cd hg τ s hz).differentiableAt one_ne_zero).hasFDerivAt
  rw [← h0] at h
  have p := h.comp_hasDerivAt a hc
  rw [h0] at p
  exact p.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq (.of_forall e))

end

/-! ## A transverse hit on the model ray -/

def alt (s : Sense) (a : ℝ) (x : Space) (t : ℝ) : ℝ :=
  height (joint empty s (a, t, x))

/-- A wall hit for a model ray not contained in the wall. -/
structure Glint (s : Sense) (a : ℝ) (x : Space) (c : ℝ) : Prop where
  ok : x ∈ valid
  zero : alt s a x c = 0
  not_all : ∃ b, alt s a x b ≠ 0

lemma unit_height {x : Space} (hx : x ∈ valid) :
    rad x.1 * height (Ray.normalize x) = height x :=
  congrArg reQ (normpos x hx)

variable [FlowTheory] {s : Sense} {a b c t : ℝ} {x : Space}

lemma alt_self (s : Sense) (a) (hx : x ∈ valid) : alt s a x a = height (Ray.normalize x) :=
  congrArg height (empty_good.liftFlow_self s a hx.2)

lemma empty_leg_valid (s : Sense) (a b) (hx : x ∈ valid) :
    joint empty s (a, b, x) ∈ valid := empty_good.liftFlow_valid s a b hx.2

lemma empty_leg_comp (s : Sense) (a b c) (hx : x ∈ valid) :
    joint empty s (b, c, joint empty s (a, b, x)) = joint empty s (a, c, x) :=
  empty_good.liftFlow_comp s a b c hx.2

lemma alt_comp (s : Sense) (a b c) (hx : x ∈ valid) :
    alt s b (joint empty s (a, b, x)) c = alt s a x c :=
  congrArg height (empty_leg_comp s a b c hx)

lemma alt_sine (s : Sense) (a d) (hx : x ∈ valid) :
    ∃ v, ∀ t, alt s a x t =
      Real.cos (t-d)*alt s a x d + Real.sin (t-d)*v := by
  let y := joint empty s (a, d, x)
  have hy : y ∈ valid := empty_leg_valid _ _ _ hx
  refine ⟨reQ (frame (unit y.1).1 (s.val • dir y.2)), fun t => ?_⟩
  rw [← alt_comp s a d t hx, ← alt_comp s a d d hx, alt_self _ _ hy]
  change height (pack (flow empty s d t (unpack y))) = _
  rw [pack_flow_empty (p := unpack y) s _ _ hy.2]
  rfl

lemma alt_pi (s : Sense) (a d) (hx : x ∈ valid) :
    alt s a x (d+π) = -alt s a x d := by
  obtain ⟨_, e⟩ := alt_sine s a d hx
  rw [e]
  simp

namespace Glint

lemma wave (h : Glint s a x c) :
    ∃ v ≠ (0:ℝ), ∀ t, alt s a x t = Real.sin (t-c)*v := by
  obtain ⟨v, e⟩ := alt_sine s a c h.ok
  simp only [h.zero, mul_zero, zero_add] at e
  obtain ⟨b, hb⟩ := h.not_all
  exact ⟨v, fun hv => hb (by rw [e, hv, mul_zero]), e⟩

lemma unit (h : Glint s a x c) : (fderiv ℝ (alt s a x) c).IsInvertible := by
  obtain ⟨v, hv, e⟩ := h.wave
  have hd : HasDerivAt (alt s a x) v c := by
    rw [funext e]
    simpa using ((Real.hasDerivAt_sin _).comp_sub_const c c).mul_const v
  rw [hd.hasFDerivAt.fderiv]
  exact ⟨.unitsEquivAut ℝ (Units.mk0 _ hv), rfl⟩

lemma unique (h : Glint s a x c) (ht : |t - c| < π) (he : alt s a x t = 0) : t = c := by
  obtain ⟨_, hv, e⟩ := h.wave
  rw [e, mul_eq_zero] at he
  rcases lt_trichotomy c t with lt|eq|gt
  · exact ((Real.sin_pos_of_mem_Ioo ⟨sub_pos.mpr lt, (abs_lt.mp ht).2⟩).ne'
      (he.resolve_right hv)).elim
  · exact eq.symm
  · have hp : 0 < Real.sin (-(t-c)) :=
      Real.sin_pos_of_mem_Ioo ⟨neg_pos.mpr (sub_neg.mpr gt),
        neg_lt.mpr (abs_lt.mp ht).1⟩
    rw [Real.sin_neg, he.resolve_right hv, neg_zero] at hp
    exact (lt_irrefl _ hp).elim

lemma restart (h : Glint s a x c) (b : ℝ) : Glint s b (joint empty s (a, b, x)) c where
  ok := empty_leg_valid _ _ _ h.ok
  zero := (alt_comp s a b c h.ok).trans h.zero
  not_all := h.not_all.imp fun t ht => (alt_comp s a b t h.ok).trans_ne ht

end Glint

lemma glint (hx : x ∈ valid) (ht : |b-a| ≤ π) (he : alt s a x b ≠ 0) :
    ∃ c, Glint s a x c ∧ |a-c| < π ∧ |b-c| < π := by
  have hc : Continuous (alt s a x) := by
    obtain ⟨_, e⟩ := alt_sine s a b hx
    rw [funext e]
    fun_prop
  obtain ⟨u, hu, ha, hb⟩ : ∃ u, alt s a x u ≠ 0 ∧ a ∈ Icc u (u+π) ∧ b ∈ Icc u (u+π) := by
    rcases le_total b a with h|h
    · exact ⟨b, he, ⟨h, by linarith only [(abs_le.mp ht).1]⟩,
        le_rfl, le_add_of_nonneg_right Real.pi_pos.le⟩
    · rw [← sub_add_cancel b π, alt_pi s a _ hx, neg_ne_zero] at he
      refine ⟨_, he, ?_, ?_⟩ <;> rw [sub_add_cancel]
      · exact ⟨by linarith only [(abs_le.mp ht).2], h⟩
      · exact ⟨sub_le_self _ Real.pi_pos.le, le_rfl⟩
  have huv := ha.1.trans ha.2
  obtain ⟨c, hc', eq⟩ : 0 ∈ alt s a x '' Ioo u (u+π) := by
    rcases lt_or_gt_of_ne hu with hu|hu
    · apply intermediate_value_Ioo huv hc.continuousOn
      rw [alt_pi _ _ _ hx]
      exact ⟨hu, neg_pos.mpr hu⟩
    · apply intermediate_value_Ioo' huv hc.continuousOn
      rw [alt_pi _ _ _ hx]
      exact ⟨neg_neg_of_pos hu, hu⟩
  have h (d : ℝ) (hd : d ∈ Icc u (u+π)) : |d-c| < π :=
    abs_lt.mpr ⟨by linarith only [hd.1, hc'.2], by linarith only [hd.2, hc'.1]⟩
  exact ⟨c, ⟨hx, eq, b, he⟩, h a ha, h b hb⟩

namespace Media

variable [ShortTheory] {τ α γ : Hy ℝ} {y : Hy Space}

private lemma tendsAlt (h : Media r k n g) (τ : Hy ℝ) (s : Sense)
    (ha : Near (𝓝 a) α) (hx : Near (𝓝 x) y) (hv : x ∈ valid) (u : ℝ) :
    TendsCAt 1 uf (fun i t => height (leg (@g i) (@τ i) s (@α i, t, @y i))) (alt s a x) u :=
  ((tendsCAt_const ha).prodMk (tendsCAt_id.prodMk (tendsCAt_const hx))).andThen
    ((h.basic.tune τ s (z := (a, u, x)) hv).tends.post height.contDiff.contDiffAt)

lemma inlet_transverse (h : Media r k n g) (τ : Hy ℝ) (hg : Glint s a x a)
    (ha : Near (𝓝 a) α) (hx : Near (𝓝 x) y) (β : Hy ℝ) :
    Ev (door (inlet g τ s (α, β, y)) ≠ 0) := by
  have ht := h.tendsAlt τ s ha hx hg.ok a
  filter_upwards [h.good, hx.mem (valid_near hg.ok),
    ha.index_pair.tendsto.eventually (ht.eventually_invertible le_rfl hg.unit)]
    with i h hv hd
  have d := height.hasFDerivAt.comp_hasDerivAt α (leg_tangent h τ s α hv)
  simp only [Function.comp_def] at d
  rw [d.hasFDerivAt.fderiv] at hd
  change rad y.1 * height (tangent g τ s α y) ≠ 0
  refine mul_ne_zero (rad_pos_iff.mpr hv.1).ne' fun e => one_ne_zero (hd.injective ?_)
  rw [map_zero]
  change (1:ℝ) • height (tangent g τ s α y) = 0
  rw [e, smul_zero]

lemma no_second (h : Media r k n g) (hg : Glint s a x c)
    (ha : Near (𝓝 a) α) (hx : Near (𝓝 x) y) (hc : Near (𝓝 c) γ)
    (hz : Ev (height (leg g τ s (α, γ, y)) = 0))
    {β : Hy ℝ} (hb : Near (𝓝 b) β) (hd : |b-c| < π) :
    Ev (∀ u ∈ uIcc γ β, height (leg g τ s (α, u, y)) = 0 → u = γ) := by
  have hdc : Near (𝓝 |b-c|) |β-γ| := (hb.sub hc).norm
  refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ev_imp.mpr fun he => ?_
  have ha' : Ev (|u-γ| ≤ |β-γ|) := hu.mono fun h => abs_sub_left_of_mem_uIcc h
  obtain ⟨v, hv⟩ := exists_near_of_norm_le (x := u-γ) (C := π)
    ((ha'.and (hdc.mem (ge_mem_nhds hd))).mono fun h => h.1.trans h.2)
  have hu' : Near (𝓝 (v+c)) u := by simpa only [sub_add_cancel] using hv.add hc
  have he' : alt s a x (v+c) = 0 :=
    ((h.tendsAlt τ s ha hx hg.ok _).near hu').eq_of_const he
  rw [hg.unique ((((hu'.sub hc).norm).le hdc ha').trans_lt hd) he'] at hu'
  obtain ⟨S, hs, hi⟩ := (h.tendsAlt τ s ha hx hg.ok c).eventually_injOn le_rfl hg.unit
  filter_upwards [hi, he, hz, hu'.mem hs, hc.mem hs] with i hi he hz hu hc
  exact hi hu hc (he.trans hz.symm)

lemma stays (h : Media r k n g) (hg : Glint s a x c)
    (ha : Near (𝓝 a) α) (hx : Near (𝓝 x) y) (hc : Near (𝓝 c) γ)
    (hz : Ev (height (leg g τ s (α, γ, y)) = 0))
    {β : Hy ℝ} (hb : Near (𝓝 b) β) (hd : |b-c| < π) (w : Sense) :
    Ev (0 ≤ w.val * height (leg g τ s (α, β, y)) →
      ∀ u ∈ uIcc γ β, 0 ≤ w.val * height (leg g τ s (α, u, y))) := by
  filter_upwards [h.good, h.no_second hg ha hx hc hz hb hd, hz, hx.mem (valid_near hg.ok)]
    with i hf h2 hz hy hb u hu
  let f := fun u => w.val * height (leg g τ s (α, u, y))
  have hfc : Continuous f := by
    refine continuous_const.mul (height.continuous.comp (continuous_iff_continuousAt.mpr
      fun u => (leg_cd hf τ s (z := (α, u, y)) hy).continuousAt.comp
        (f := fun u => (α, u, y)) (continuousAt_const.prodMk
          (continuousAt_id.prodMk continuousAt_const))))
  by_contra! he
  obtain ⟨v, hv, h0⟩ := intermediate_value_uIcc hfc.continuousOn
    (show 0 ∈ uIcc (f u) (f β) from mem_uIcc.mpr (Or.inl ⟨he.le, hb⟩))
  have he' := h2 v (uIcc_subset_uIcc_right hu hv)
    ((mul_eq_zero.mp h0).resolve_left (abs_pos.mp (by rw [Sense.abs_val]; norm_num)))
  rw [he'] at hv
  have heu : u = γ := by
    rw [mem_uIcc] at hu hv
    grind
  rw [heu, hz, mul_zero] at he
  exact lt_irrefl _ he

end Media

/-! ## Locality on a closed side -/

def bank (w : Sense) (f g : Ray.Metric) : Prop :=
  ∀ x : ESU, 0 ≤ w.val * ESU.z x → f x = g x

section

variable {w : Sense} {f g' : Ray.Metric}

private def sideForm (w : Sense) : ℝ × V 4 →L[ℝ] ℝ :=
  w.val • (ContinuousLinearMap.proj 3).comp (.snd ..)

omit [FlowTheory] in
lemma bank.jet (h : bank w f g') (hf : Good f) (hg : Good g')
    {x : ESU} (hx : 0 ≤ w.val * ESU.z x) : JetEq f g' x := by
  have e : Side (sideForm w) (incl x) (lift f) (lift g') := by
    filter_upwards [continuous_snd.continuousAt.eventually_ne (incl_ne x)] with y hy hn
    apply h
    change 0 ≤ w.val * reQ (unit y.2).1
    rw [unit_val hy, dir, reQ_smul, mul_left_comm]
    exact mul_nonneg (inv_nonneg.mpr (rad_nonneg _)) hn
  exact ⟨h x hx, e.deriv_eq
    ((hf.cd _ (incl_ne x)).differentiableAt (by norm_num)).hasFDerivAt
    ((hg.cd _ (incl_ne x)).differentiableAt (by norm_num)).hasFDerivAt hx⟩

lemma bank.leg (h : bank w f g') (hf : Good f) (hg : Good g')
    (hx : x ∈ valid) {τ : ℝ}
    (path : ∀ u ∈ uIcc a b, 0 ≤ w.val * height (leg f τ s (a, u, x))) :
    leg f τ s (a, b, x) = leg g' τ s (a, b, x) := by
  refine congrArg pack (hf.flow_congr_jet hg s (τ+a) (τ+b) (p := unpack x) hx.2 ?_)
  intro t ht
  obtain ⟨u, rfl⟩ : ∃ u, t = τ + u := ⟨_, (add_sub_cancel ..).symm⟩
  exact h.jet hf hg (path u (by simpa [mem_uIcc] using ht))

end

end

section

open Set Filter Ultra
open scoped Topology ContDiff
open scoped FastInstances FastInstances.Normed

open Ray Matrix
open scoped Real Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix

/-! ## Smooth estimates on crossing legs -/

/-- Rough medium plus smooth continuations on either side. -/
structure Weft (r : Rate) (k : ℕ) (g : Hy Ray.Metric) : Prop where
  basic : Media r 1 1 g
  side (w : Sense) : ∃ f : Hy Ray.Metric, Media r k ⊤ f ∧ Ev (bank w f g)

/-- Smooth estimates continuing from a chosen side at the inlet. -/
def Port (r : Rate) (k : ℕ) (g : Hy Ray.Metric) (τ : Hy ℝ) (s : Sense) (z : Args)
    (w : Sense) : Prop :=
  ∃ F : Hy (Args → Space), Tune r k ⊤ z (joint empty s) F ∧
    ∀ y : Hy Args, Near (𝓝 z) y → Ev (0 ≤ w.val * door y → leg g τ s y = F y)

lemma pick {x : ℝ} (hx : x ≠ 0) : ∃ w : Sense, 0 < w.val * x := by
  rcases lt_or_gt_of_ne hx with h|h
  · exact ⟨.neg, mul_pos_of_neg_of_neg (neg_lt_zero.mpr zero_lt_one) h⟩
  · exact ⟨.pos, mul_pos zero_lt_one h⟩

variable {r : Rate} {k : ℕ} {g : Hy Ray.Metric} {τ : Hy ℝ} {s : Sense}
    {a b c : ℝ} {x : Space} {w : Sense}

section

/-- Splitting a leg at time `d` -/
private def fore (y : Args) (d : ℝ) : Args := (y.1, d, y.2.2)

private def aft (y : Args) (d : ℝ) (m : Space) : Args := (d, y.2.1, m)

variable [FlowTheory]

private lemma splice (hg : Ev (Good g)) (hx : x ∈ valid)
    {F G : Hy (Args → Space)} {d₀ : Args → ℝ} {d : Hy (Args → ℝ)}
    (hf : Tune r k ⊤ (a, c, x) (joint empty s) F)
    (hh : Tune r k ⊤ (c, b, joint empty s (a,c,x)) (joint empty s) G)
    (hd : Tune r k ⊤ (a, b, x) d₀ d) (hc : d₀ (a,b,x) = c)
    (e : ∀ y : Hy Args, Near (𝓝 (a,b,x)) y → Near (𝓝 c) (d y) →
      Near (𝓝 (a,c,x)) (fore y (d y)) →
      Near (𝓝 (joint empty s (a,c,x))) (F (fore y (d y))) →
      Ev (0 ≤ w.val * door y →
        leg g τ s (fore y (d y)) = F (fore y (d y)) ∧
        leg g τ s (aft y (d y) (F (fore y (d y)))) = G (aft y (d y) (F (fore y (d y)))))) :
    Port r k g τ s (a,b,x) w := by
  subst c
  have hd' := (Tune.id.prodMk hd).map (fun p => fore p.1 p.2)
    (contDiff_fst.fst.prodMk (contDiff_snd.prodMk contDiff_fst.snd.snd))
  have hf' := hd'.thenDo hf
  have ha := (Tune.id.prodMk (hd.prodMk hf')).map
    (fun p => aft p.1 p.2.1 p.2.2)
    (contDiff_snd.fst.prodMk (contDiff_fst.snd.fst.prodMk contDiff_snd.snd))
  refine ⟨_, (ha.thenDo hh).change ?_, ?_⟩
  · filter_upwards [continuous_snd.snd.continuousAt.eventually (valid_near hx)] with y hy
    exact (empty_leg_comp s y.1 (d₀ y) y.2.1 hy).symm
  · intro y hy
    filter_upwards [e y hy (hd.near hy) (hd'.near hy) (hf'.near hy), hg,
      hy.snd.snd.mem (valid_near hx)] with i e hg hy he
    refine Eq.trans ?_ (e he).2
    rw [← (e he).1]
    exact (leg_comp hg τ s y.1 (d y) y.2.1 hy).symm

omit [FlowTheory] in
private lemma lined {y : Hy Space} (hy : Near (𝓝 x) y) (hb : 0 < w.val * height x) :
    Ev (0 ≤ w.val * height y) :=
  ((Near.const w.val).mul (hy.map_nhds height.continuous.continuousAt)).mem (le_mem_nhds hb)

private lemma link (hg : Ev (Good g)) (hx : x ∈ valid)
    (hf : Port r k g τ s (a,c,x) w) (hc : alt s a x c ≠ 0)
    (hh : ∀ v, Port r k g τ s (c,b,joint empty s (a,c,x)) v) :
    Port r k g τ s (a,b,x) w := by
  obtain ⟨v, hv⟩ := pick hc
  obtain ⟨F, hf, ef⟩ := hf
  obtain ⟨G, hh, eh⟩ := hh v
  apply splice hg hx hf hh (Tune.const c) rfl
  intro y hy hd h1 h2
  filter_upwards [ef _ h1, eh _ (hd.prodMk (hy.snd.fst.prodMk h2)), lined h2 hv]
    with i ef eh hv he
  exact ⟨ef he, eh hv⟩

variable [ShortTheory] {f : Hy Ray.Metric} {α β γ : Hy ℝ} {y : Hy Space}

/-- Inlet to hit. -/
private lemma before (hg : Ev (Good g)) (hf : Media r k ⊤ f)
    (hw : Ev (bank w f g)) (e : Glint s a x c)
    (ha : Near (𝓝 a) α) (hx : Near (𝓝 x) y) (hc : Near (𝓝 c) γ) (hd : |a-c| < π)
    (hz : Ev (height (leg f τ s (α,γ,y)) = 0)) :
    Ev (0 ≤ w.val * height y → leg g τ s (α,γ,y) = leg f τ s (α,γ,y)) := by
  filter_upwards [hg, hf.good, hw, hf.stays e ha hx hc hz ha hd w, hx.mem (valid_near e.ok)]
    with i hg hf hw hs hx hy
  refine (hw.leg hf hg hx ?_).symm
  rw [uIcc_comm]
  apply hs
  rw [leg_self hf τ s _ hx, ← mul_nonneg_iff_of_pos_left (rad_pos_iff.mpr hx.1), mul_left_comm, unit_height hx]
  exact hy

omit [FlowTheory] [ShortTheory] in
lemma wall_zero (hx : x ∈ valid) (hz : height x = 0) :
    height (Ray.normalize x) = 0 :=
  (mul_eq_zero.mp ((unit_height hx).trans hz)).resolve_left (rad_pos_iff.mpr hx.1).ne'

/-- Hit to outlet. -/
private lemma after (hg : Ev (Good g)) (hf : Media r k ⊤ f)
    (hw : Ev (bank w f g)) (e : Glint s c x c)
    (hb : Near (𝓝 b) β) (hx : Near (𝓝 x) y) (hc : Near (𝓝 c) γ) (hd : |b-c| < π)
    (hz : Ev (height y = 0)) (he : 0 < w.val * alt s c x b) :
    Ev (leg g τ s (γ,β,y) = leg f τ s (γ,β,y)) := by
  have hv := hx.mem (valid_near e.ok)
  have hz' : Ev (height (leg f τ s (γ,γ,y)) = 0) := by
    filter_upwards [hf.good, hv, hz] with i hf hv hz
    rw [leg_self hf τ s _ hv, wall_zero hv hz]
  have he' := lined ((hf.tune τ s (z := (c,b,x)) e.ok).near (hc.prodMk (hb.prodMk hx))) he
  filter_upwards [hg, hf.good, hw, hf.stays e hc hx hc hz' hb hd w, hv, he']
    with i hg hf hw hs hv he
  exact (hw.leg hf hg hv (hs he)).symm

private lemma short (h : Weft r k g) (τ : Hy ℝ)
    (hx : x ∈ valid) (he : alt s a x b ≠ 0) (ht : |b-a| ≤ π) (w : Sense) :
    Port r k g τ s (a,b,x) w := by
  obtain ⟨c, e, ha, hb⟩ := glint hx ht he
  obtain ⟨v, hv⟩ := pick he
  obtain ⟨f, hf, hw⟩ := h.side w
  obtain ⟨p, hp, hv'⟩ := h.side v
  have H := hf.tune τ s (z := (a,c,x)) hx
  have R : ContDiff ℝ ∞ (fun z : Args × ℝ => fore z.1 z.2) :=
    contDiff_fst.fst.prodMk (contDiff_snd.prodMk contDiff_fst.snd.snd)
  obtain ⟨d₀,d,hd,hc,-,hz⟩ :=
    (((Tune.standard (x₀ := ((a,b,x),c)) R).thenDo H).map height height.contDiff).implicit
      hf.one le_top e.zero e.unit
  have e' := e.restart c
  refine splice h.basic.good hx H (hp.tune τ s e'.ok) hd hc ?_
  intro y hy hc _ hm
  rw [← alt_comp _ _ c _ hx] at hv
  filter_upwards [before h.basic.good hf hw e hy.fst hy.snd.snd hc ha (hz _ hy),
    after h.basic.good hp hv' e' hy.snd.fst hm hc hb (hz _ hy) hv]
    with i h1 h2 hy
  exact ⟨h1 hy, h2⟩

lemma Weft.port (h : Weft r k g) (τ : Hy ℝ)
    (hx : x ∈ valid) (he : alt s a x b ≠ 0) (w : Sense) :
    Port r k g τ s (a,b,x) w := by
  obtain ⟨n,hn⟩ := exists_nat_gt (|b-a| / π)
  rw [div_lt_iff₀ Real.pi_pos, ← nsmul_eq_mul] at hn
  induction n generalizing b with
  | zero =>
    simp only [zero_smul] at hn
    exact (hn.not_ge (abs_nonneg _)).elim
  | succ n ih =>
    rcases le_or_gt |b-a| π with ht|ht
    · exact short h τ hx he ht w
    rw [succ_nsmul] at hn
    obtain ⟨c,hc,hc',hd⟩ : ∃ c, alt s a x c ≠ 0 ∧ |c-a| < n • π ∧ |b-c| ≤ π := by
      rcases le_total a b with hl|hl
      · rw [abs_of_nonneg (sub_nonneg.mpr hl)] at ht hn
        rw [← sub_add_cancel b π, alt_pi s a _ hx, neg_ne_zero] at he
        refine ⟨b-π, he, ?_, by rw [sub_sub_cancel, abs_of_pos Real.pi_pos]⟩
        rw [abs_of_pos (by linarith only [ht])]
        linarith only [hn]
      · rw [abs_of_nonpos (sub_nonpos.mpr hl)] at ht hn
        refine ⟨b+π, by rwa [alt_pi _ _ _ hx, neg_ne_zero], ?_, ?_⟩
        · rw [abs_of_neg (by linarith only [ht])]
          linarith only [hn]
        rw [sub_add_cancel_left, abs_neg, abs_of_pos Real.pi_pos]
    refine link h.basic.good hx (ih hc hc') hc ?_
    exact short h τ (empty_leg_valid _ _ _ hx) (by rwa [alt_comp _ _ _ _ hx]) hd

end

variable {z : Args} {y : Hy Args}

lemma Port.small (h : Port r k g τ s z w) (hy : Near (𝓝 z) y) :
    ∃ C : ℝ, Ev (∃ F : Args → Space, ContDiffAt ℝ ∞ F y ∧ jnorm k F y ≤ C ∧
      Side (w.val • door) y (leg g τ s) F) := by
  obtain ⟨F, hf, e⟩ := h
  have he : Ev (Side (w.val • door) y (leg g τ s) F) :=
    near_germ (P := fun v => 0 ≤ w.val * door v → leg g τ s v = F v) hy e
  have hb := ((hf.tends.tendsto_jnorm le_rfl).comp hy.index_pair.tendsto).eventually
    (ge_mem_nhds (lt_add_one _))
  exact ⟨_, ((hf.cd hy).and (hb.and he)).mono fun h => ⟨F, h⟩⟩

lemma Weft.two [FlowTheory] [ShortTheory] (h : Weft r k g) (τ : Hy ℝ)
    (hx : z.2.2 ∈ valid) (he : height (joint empty s z) ≠ 0) (hy : Near (𝓝 z) y) :
    Ev (ContDiffAt ℝ 2 (leg g τ s) y) := by
  have le : (2:ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  by_cases hz : door z ≠ 0
  · obtain ⟨w,hw⟩ := pick hz
    obtain ⟨_, hp⟩ := (h.port τ hx he w).small hy
    have hd : Near (𝓝 (w.val * door z)) ((w.val • door) y) :=
      hy.map_nhds (w.val • door).continuous.continuousAt
    filter_upwards [hp, hd.mem (lt_mem_nhds hw)] with i hp hw
    obtain ⟨_,hc,-,e⟩ := hp
    exact (hc.congr_of_eventuallyEq (e.germ hw)).of_le le
  · have ee : Glint s z.1 z.2.2 z.1 :=
      ⟨hx, (alt_self _ _ hx).trans (wall_zero hx (not_not.mp hz)), z.2.1, he⟩
    have ht := h.basic.inlet_transverse τ ee hy.fst hy.snd.snd y.2.1
    obtain ⟨_,hp⟩ := (h.port τ hx he .pos).small hy
    obtain ⟨_,hn⟩ := (h.port τ hx he .neg).small hy
    rw [show Sense.pos.val = 1 from rfl, one_smul] at hp
    rw [show Sense.neg.val = -1 from rfl, neg_smul, one_smul] at hn
    filter_upwards [hp, hn, ht, hy.snd.snd.mem (valid_near hx), h.basic.good]
      with i hp hn ht hy hg
    obtain ⟨_,hp,-,e⟩ := hp
    obtain ⟨_,hn,-,e'⟩ := hn
    refine e.transported e' (leg_cd hg τ s hy) (hp.of_le le) (hn.of_le le)
      (inlet_cd hg τ s hy) ht ?_
    exact (continuous_snd.snd.continuousAt.eventually (valid_near hy)).mono
      fun _ hv => transported hg τ s hv

/-! ## Uniform crossing conclusions -/

private lemma pack_cross {f : Args → Space} {C : ℝ}
    (h : ContDiffAt ℝ 2 f z)
    (hp : ∀ w : Sense, ∃ F : Args → Space,
      ContDiffAt ℝ ∞ F z ∧ jnorm k F z ≤ C ∧ Side (w.val • door) z f F) :
    Cross f z k C where
  cd := h
  off hz := by
    obtain ⟨w,hw⟩ := pick hz
    obtain ⟨F,hc,hj,e⟩ := hp w
    exact ⟨hc.congr_of_eventuallyEq (e.germ hw), (jnorm_congr (e.germ hw)).trans_le hj⟩
  side w := by
    obtain ⟨F,hc,hj,e⟩ := hp w
    exact ⟨F,hc,hj,e.jets h (hc.of_le (WithTop.coe_le_coe.mpr le_top))⟩

private lemma unshift_cross {g' : Ray.Metric} {τ' C : ℝ}
    (h : Cross (leg g' τ' s) z k C) :
    Cross (joint g' s) (shift τ' z) k C := by
  let sh := shift (-τ')
  have he : sh (shift τ' z) = z := by simp [sh, shift]
  have hc : ContDiff ℝ ∞ sh :=
    (contDiff_const.add contDiff_fst).prodMk
      ((contDiff_const.add contDiff_snd.fst).prodMk contDiff_snd.snd)
  have hj : joint g' s = leg g' τ' s ∘ sh := by
    funext x; simp [leg, sh, shift]
  rw [hj]
  rw [← he] at h
  apply pack_cross (h.cd.comp _ (hc.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)))
  intro w
  obtain ⟨F,hF,hb,e⟩ := h.side w
  refine ⟨_, hF.comp _ hc.contDiffAt, ?_, ?_⟩
  · simpa only [sh, Function.comp_def, shift_add, jnorm_comp_add_left] using hb
  · exact (hc.continuous.continuousAt.eventually e).mono fun _ hz hw => (hz hw).1

lemma ev_sense {P : Hy (Sense → Prop)} (h : ∀ s : Sense, Ev (P s)) : Ev (∀ s : Sense, P s) := by
  filter_upwards [h .pos, h .neg] with i hp hn s
  cases s <;> assumption

private lemma Weft.crossNear [FlowTheory] [ShortTheory]
    (h : Weft r k g) (τ : Hy ℝ) {l : ℕ} {C : Hy ℝ} {δ : ℝ}
    (hl : l ≤ k) (hC : Near atTop C) (hδ : 0 < δ)
    (hx : z.2.2 ∈ valid) (hy : Near (𝓝 z) y)
    (he : Ev (δ ≤ |height (leg g τ s y)|)) :
    Ev (Cross (joint g s) (shift τ y) l C) := by
  have hn := ((h.basic.tune τ s hx).near hy).map_nhds height.continuous.continuousAt
  have hz := abs_pos.mp (hδ.trans_le ((Near.const δ).le hn.norm he))
  have hp : Ev (∀ w : Sense, ∃ F : Args → Space,
      ContDiffAt ℝ ∞ F y ∧ jnorm l F y ≤ C ∧ Side (w.val • door) y (leg g τ s) F) := by
    refine ev_sense fun w => ?_
    obtain ⟨B,hb⟩ := (h.port τ hx hz w).small hy
    filter_upwards [hb, hC.mem (eventually_ge_atTop B)] with i hb hc
    obtain ⟨F,hf,hb,e⟩ := hb
    exact ⟨F,hf,(jnorm_mono hl ..).trans (hb.trans hc),e⟩
  exact ((h.two τ hx hz hy).and hp).mono fun H => unshift_cross (pack_cross H.1 H.2)

/-- Uniform bounds: suffice to test with a hyperlarge constant. -/
lemma large (P : Hy (ℝ → Prop)) (h : ∀ C : Hy ℝ, Near atTop C → Ev (P C)) :
    ∃ C : ℝ, 0 < C ∧ Ev (P C) := by
  obtain ⟨s,hs,t,ht,h⟩ := mem_prod_iff.mp ((eventually_prod_near P).mpr h)
  obtain ⟨C,hC,hC'⟩ := ((eventually_gt_atTop (0:ℝ)).and ht).exists
  exact ⟨C,hC,(eventually_mem_set.mpr hs).mono fun i hi =>
    h (show (i,C) ∈ s ×ˢ t from ⟨hi, hC'⟩)⟩

lemma band_limit {r R : ℝ} {v : Hy Space} (hr : 0 < r) (h : Ev (band r R v)) :
    ∃ x ∈ valid, Near (𝓝 x) v := by
  have hb : Ev (‖v‖ ≤ R) := h.mono fun h =>
    (Prod.norm_def _).trans_le (max_le ((norm_le_rad _).trans h.q.2)
      ((norm_le_rad _).trans h.p.2))
  obtain ⟨x,hx⟩ := exists_near_of_norm_le hb
  refine ⟨x, ⟨rad_pos_iff.mp (hr.trans_le ?_), rad_pos_iff.mp (hr.trans_le ?_)⟩, hx⟩
  · exact (Near.const r).le (hx.fst.map_nhds continuous_rad.continuousAt)
      (h.mono fun h => h.q.1)
  · exact (Near.const r).le (hx.snd.map_nhds continuous_rad.continuousAt)
      (h.mono fun h => h.p.1)

lemma Weft.cross [FlowTheory] [ShortTheory]
    (h : Weft r k g) {l : ℕ} (hl : l ≤ k) (T r₀ R : ℝ) (hr : 0 < r₀) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ Ev (∀ (s : Sense) (v : Args), v ∈ legs T r₀ R →
      δ ≤ |height (joint g s v)| → Cross (joint g s) v l C) := by
  refine large (fun C => ∀ (s : Sense) (v : Args), v ∈ legs T r₀ R →
    δ ≤ |height (joint g s v)| → Cross (joint g s) v l C) fun C hC =>
    ev_sense fun s => ev_forall.mpr fun v => ev_imp.mpr fun hv => ?_
  obtain ⟨x,hx,hv'⟩ := band_limit hr (hv.mono fun h => h.2)
  obtain ⟨d,hd⟩ := exists_near_of_norm_le (x := v.2.1-v.1) (C := T) (hv.mono fun h => h.1)
  have hn := (Near.const (0:ℝ)).prodMk (hd.prodMk hv')
  have e := ev_imp.mpr (h.crossNear (s := s) v.1 hl hC hδ hx hn)
  simpa only [leg, Function.comp_apply, shift, add_zero, add_sub_cancel, Prod.mk.eta] using e

/-! ## Extracting the two smooth media -/

private def sym : Mat 4 4 →L[ℝ] Mat 4 4 :=
  (1/2:ℝ) • (.id ℝ _ + (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap.toContinuousLinearMap)

private lemma sym_eq (A : Mat 4 4) : sym A = (1/2:ℝ) • (A + Aᵀ) := rfl

private lemma sym_bound : ‖sym‖ ≤ 1 := by
  apply sym.opNorm_le_bound zero_le_one
  intro A
  rw [sym_eq, norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith only [norm_add_le A Aᵀ, norm_transpose A]

private lemma sym_fixed {A : Mat 4 4} (h : Aᵀ = A) : sym A = A := by
  rw [sym_eq, h, smul_add, ← add_smul]
  norm_num

private lemma sym_smooth {f : Ray.Metric}
    (h : ∀ x : ℝ × V 4, x.2 ≠ 0 → ContDiffAt ℝ ∞ (lift f) x) :
    Ray.Metric.Smooth (sym ∘ f) where
  symm x := by rw [Function.comp_apply, sym_eq, transpose_smul, transpose_add,
    transpose_transpose, add_comm]
  cd x hx := sym.contDiff.contDiffAt.comp _ (h x hx)

private lemma sym_small {f : Hy Ray.Metric} (hf : CloseSmooth f) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    Ev (Small (sym ∘ f) k ε) := by
  have hs : Ev (∀ j ∈ Iic k, ∀ x : ℝ × V 4, 1/2 ≤ rad x.2 → rad x.2 ≤ 2 →
      ‖iteratedFDeriv ℝ j (lift f - lift empty) x‖ < ε) :=
    (eventually_all_finite (finite_Iic k)).mpr fun j _ => hf.small j ε hε
  filter_upwards [hs, hf.smooth] with i hs hc x hx hx'
  have e : lift (sym ∘ f) - lift empty = fun y => sym ((lift f - lift empty) y) := by
    have h : ESU.etaᵀ = ESU.eta := (empty_good.reg (0,1)).symm
    funext y
    simp only [Pi.sub_apply, map_sub, lift, Function.comp_apply, empty, sym_fixed h]
  have hx'' : x.2 ≠ 0 := rad_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le hx)
  rw [e]
  refine (jnorm_clm_comp_of_le_one sym ?_ sym_bound).trans
    (jnorm_le_iff.mpr fun j hj => (hs j hj x hx hx').le)
  exact ((hc x hx'').of_le (WithTop.coe_le_coe.mpr le_top)).sub contDiffAt_const

lemma rate_exists (P : Hy (ℝ → Prop)) (h : ∀ ε : ℝ, 0 < ε → Ev (P ε)) :
    ∃ r : Rate, Ev (P r.ε) := by
  obtain ⟨N,hN,h⟩ := overspill (fun n => P (1/(n+1))) fun _ => h _ (by positivity)
  have h0 : Near (𝓝 (0:ℝ)) (1/(N+1)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hN.tendsto
  exact ⟨⟨1/(N+1), .of_forall (by intro; positivity), Budget.strict_base.mpr (near_zero_iff.mp h0)⟩, h⟩

/-- Real data we need on the two banks. -/
def Rivers (k : ℕ) (g₀ : Ray.Metric) (ε : ℝ) : Prop :=
  ∀ w : Sense, ∃ f : Ray.Metric, f.Smooth ∧ Small f (k+1) ε ∧ bank w f g₀

lemma weft (hk : 1 ≤ k) (hg : Media r 1 1 g) (h : Ev (Rivers k g r.ε)) :
    Weft r k g := by
  refine ⟨hg, fun w => ?_⟩
  obtain ⟨f,h⟩ := ev_exists.mp (h.mono fun h => h w)
  obtain ⟨hc,h⟩ := ev_and.mp h
  obtain ⟨hs,he⟩ := ev_and.mp h
  exact ⟨f, ⟨hk, le_top, hc.mono fun hc => hc.of_le (by simp), hs⟩, he⟩

private lemma rivers (h : Close g) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    Ev (Rivers k g ε) := by
  unfold Rivers
  refine ev_sense fun w => ?_
  obtain ⟨f,hf,hw⟩ : ∃ f : Hy Ray.Metric, CloseSmooth f ∧ Ev (bank w g f) := by
    cases w
    · simpa only [bank, show Sense.pos.val = 1 from rfl, one_mul] using h.north
    · simpa only [bank, show Sense.neg.val = -1 from rfl, neg_one_mul, neg_nonneg] using h.south
  filter_upwards [hf.smooth, sym_small hf (k+1) ε hε, hw, h.good] with i hc hs hw hg
  refine ⟨_, sym_smooth hc, hs, fun x hx => ?_⟩
  rw [Function.comp_apply, ← hw x hx, sym_fixed (hg.reg x).symm]

lemma weft_close [ShortTheory] (h : Close g) (hk : 1 ≤ k) :
    ∃ r : Rate, Weft r k g := by
  obtain ⟨r,hr⟩ := rate_exists (fun ε => Small g 2 ε ∧ Rivers k g ε)
    fun ε hε => (h.small ε hε).and (rivers h k ε hε)
  obtain ⟨hs,hr⟩ := ev_and.mp hr
  exact ⟨_, weft hk (.mild h.good hs) hr⟩

theorem cross [FlowTheory] [ShortTheory] : CrossTheory where
  crossing h k := by
    obtain ⟨_,hw⟩ := weft_close h (le_max_left 1 k)
    exact hw.cross (le_max_right 1 k)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.CutProof.cross

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.CutProof
