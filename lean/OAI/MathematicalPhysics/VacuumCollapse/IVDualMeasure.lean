module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Return.API
public import OAI.MathematicalPhysics.VacuumCollapse.IVDualSpiral
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Return.DualSeam
public import OAI.MathematicalPhysics.VacuumCollapse.IVDualReverse
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Reflection.DualBridge
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Spectral gap and normalization criteria

## Moving the spectral cut at fixed background
-/

set_option autoImplicit false
noncomputable section
open SmoothBranching

@[expose] public section

open Stabilization.Branching

open Set Filter SmoothBranching.Ultra Stabilization.Branching.Ultra
open scoped Topology

namespace SmoothBranching.Green

variable [Dichotomy] {E : Type} [AddCommGroup E] [Module ℝ E]
variable {p q : Gauge E} {A : Module.End ℝ E} {r s t : ℝ}

theorem Clean.plateau (hc : Clean p q A r) (hrs : r < s) (hg : Gap p A s) :
    ∀ᶠ t in 𝓝 s, Gap p A t ∧ Past p A t = Past p A s := by
  refine eventually_iff_near.mpr fun t ht => ?_
  have ht' : t - s ≺₀ 1 := by
    intro c hc
    simp only [abs_one, mul_one, ← Real.dist_eq]
    exact ht.tendsto.eventually (Metric.closedBall_mem_nhds s hc)
  have hs := hc.limit.splitLimit hrs hg ht'
  obtain ⟨M, hM⟩ := hs.bound
  have := (hc.ancient hrs).fd
  refine (hM.and hs.rank).mono ?_
  rintro _ ⟨h, he⟩
  refine ⟨h.gap, ?_⟩
  have := h.fd
  rcases le_total s t with hst|hts
  · exact Submodule.eq_of_le_of_finrank_eq (past_anti hc.vp hst) he
  · exact (Submodule.eq_of_le_of_finrank_eq (past_anti hc.vp hts) he.symm).symm

theorem Clean.neutral_band (hc : Clean p q A r) (hrt : r ≤ t) (hst : s ≤ t)
    (ht : t < 0) (ha : ∀ v ∈ Past p A s, A v = v) :
    Gap p A t ∧ Past p A t = Past p A s := by
  have hp := hc.vp
  have carry : Past p A s ≤ Past p A 0 := by
    intro v hv
    obtain ⟨C, hC⟩ := past_mem hp hv
    exact (mem_past hp).mpr ⟨fun _ => v, ⟨C, hp.nonneg hC, fun i _ => by simpa [weight]⟩,
      homogeneous_iff.mpr fun _ => (ha v hv).symm, rfl⟩
  obtain ⟨u, _, htu, huv, hv, hg, _⟩ := hc.gaps hrt ht
  exact ⟨hg.mono
    ((past_anti hp hst).trans (carry.trans (past_anti hp (huv.trans hv).le)))
    (stable_mono hp htu.le),
    le_antisymm (past_anti hp hst) (carry.trans (past_anti hp ht.le))⟩

end SmoothBranching.Green

namespace Stabilization.Return

open SmoothBranching.Ha Stabilization.Branching.Ha

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev atCut (x : Return I) (β : ℝ) := {x with β := β}

namespace Frozen

variable [API] {x : Return I} {r s t : ℝ}

theorem clean32 (h : x.Frozen r) :
    ∃ μ < x.rate, Green.Clean (x.X 32) (x.X 32) x.A μ :=
  h.spectral.clean le_rfl
    ((show 32 ≤ Machine.threshold + 1 by norm_num [Machine.threshold]).trans
      (add_le_add_left h.est.level _))

variable [Green.Dichotomy]

theorem plateau (h : x.Frozen r) (hg : x.gap) :
    ∀ᶠ t in 𝓝 x.β, (x.atCut t).gap ∧ (x.atCut t).past = x.past := by
  obtain ⟨_, hm, hc⟩ := h.clean32
  exact (tendsto_id.mul_const x.P).eventually (hc.plateau hm hg)

theorem gap_dense (h : x.Frozen r) (hs : x.β ≤ s) (hst : s < t) :
    ∃ v ∈ Ioo s t, (x.atCut v).gap := by
  obtain ⟨_, hm, hc⟩ := h.clean32
  obtain ⟨u, _, hu, h₁, h₂, hg, _⟩ := hc.gaps
    (hm.le.trans (mul_le_mul_of_nonneg_right hs h.pos.le))
    (mul_lt_mul_of_pos_right hst h.pos)
  refine ⟨u/x.P, ⟨(lt_div_iff₀ h.pos).mpr hu, (div_lt_iff₀ h.pos).mpr (h₁.trans h₂)⟩, ?_⟩
  change Green.Gap (x.X 32) x.A (u/x.P*x.P)
  rw [div_mul_cancel₀ _ h.pos.ne']
  exact hg

theorem neutral_band (h : x.Frozen r) (hs : s ≤ x.β) (ht : x.β < 0)
    (ha : ∀ v ∈ (x.atCut s).past, x.A v = v) :
    x.gap ∧ x.past = (x.atCut s).past :=
  let ⟨_, hm, hc⟩ := h.clean32
  hc.neutral_band hm.le (mul_le_mul_of_nonneg_right hs h.pos.le)
    (mul_neg_of_neg_of_pos ht h.pos) ha

end Frozen
end Stabilization.Return

end

/-!
## Measuring the outer spectrum via two injections

Assume one can inject modes in each direction between one problem and the
literal dual of the other, shifting growth rates by a known amount.
In the semisimple case of interest this transfers both a gap and
the exact action on the past, with multiplicity.
-/

section
namespace Stabilization.Return
open Stabilization.Branching

open Set Filter SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ha Stabilization.Branching.Ha
open scoped Topology SmoothBranching.FastInstances

variable {I : Type} [Fintype I]

local notation "H" => Phase (I → ℝ)
local notation "U" => Ground (I → ℝ)

/-- Pure semisimple past group of known multiplicity. -/
public structure Summit (x : Return I) (d : ℕ) (a : ℝ) : Prop where
  gap : x.gap
  dim : Module.finrank ℝ x.past = d
  scalar : ∀ v ∈ x.past, x.A v = a • v

/-- Partners at a common frozen cut. -/
public structure Duo [DecidableEq I] (x y : Return I) (r : ℝ) : Prop where
  partners : x.Partners y
  left : x.Frozen r
  right : y.Frozen r

/-- Mode injection at a cut. Here the growth shift per step is
`y.rate - x.rate`. -/
@[expose] public def Conveys (x y : Return I) : Prop :=
  x.gap → ∀ {n : ℕ} {R : H →ₗ[ℝ] V n}, x.Reads R →
    ∃ f : V n → U, Spiral y.P (turnBy (y.rate - x.rate) (x.auto R)) f ∧
      (∀ z, y.Global 32 0 (f z)) ∧ Function.Injective f

variable {x x' y y' : Return I} {r s : ℝ} {d : ℕ} {a : ℝ}
variable {R : Phase (I → ℝ) →ₗ[ℝ] V d}

private lemma dim_frame (h : x.FrameFacts r R) : Module.finrank ℝ x.past = d := by
  rw [show x.past = _ from h.frames.range_emb.symm,
    LinearMap.finrank_range_of_inj h.frames.injective, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin]

private lemma scalar_frame (h : x.FrameFacts r R) :
    (∀ v ∈ x.past, x.A v = a • v) ↔ ∀ z, x.auto R z = a • z := by
  rw [show x.past = _ from h.frames.range_emb.symm]
  change _ ↔ ∀ z, (x.frame R).action z = a • z
  constructor
  · intro he z
    apply h.frames.injective
    rw [h.frames.action, map_smul, he _ ⟨_, rfl⟩]
  · rintro he _ ⟨z, rfl⟩
    rw [← h.frames.action, he, map_smul]

variable [DecidableEq I]

public lemma Duo.gap [SeamAPI] (h : x.Duo y r) : x.gap ↔ y.gap :=
  h.partners.gap_iff h.left h.right

public lemma Duo.pair [SeamAPI] (h : x.Duo y r) (g : x.gap) : x.Perfect y :=
  h.partners.perfect h.left h.right g

variable [API]

public lemma summit_iff (hx : x.Frozen r) :
    x.Summit d a ↔ x.gap ∧ ∃ R : H →ₗ[ℝ] V d, x.Reads R ∧ ∀ z, x.action R z = a • z := by
  constructor
  · intro h
    have hf := hx.spectral.atGap h.gap
    obtain ⟨n, R, hR⟩ := hf.reads
    have hr := hf.frame hR
    obtain rfl := h.dim.symm.trans (dim_frame hr)
    exact ⟨h.gap, R, hR, fun z => (hr.auto z).symm.trans ((scalar_frame hr).mp h.scalar z)⟩
  · rintro ⟨hg, R, hR, ha⟩
    have hr := (hx.spectral.atGap hg).frame hR
    exact ⟨hg, dim_frame hr, (scalar_frame hr).mpr fun z => (hr.auto z).trans (ha z)⟩

private lemma compares (hx : x.Frozen r) (hy : y.Frozen s)
    (gx : x.gap) (gy : y.gap) (h : x.Conveys y) :
    Module.finrank ℝ x.past ≤ Module.finrank ℝ y.past ∧
    ((∀ v ∈ y.past, y.A v = Real.exp (y.rate - x.rate) • v) →
      ∀ v ∈ x.past, x.A v = (1 : ℝ) • v) := by
  have h₁ := hx.spectral.atGap gx
  have h₂ := hy.spectral.atGap gy
  obtain ⟨_, R, hR⟩ := h₁.reads
  obtain ⟨_, T, hT⟩ := h₂.reads
  have hr := h₁.frame hR
  have ht := h₂.frame hT
  obtain ⟨f, hf, hg, hi⟩ := h gx hR
  have hs := hr.grows.turned (y.rate - x.rate)
  rw [add_sub_cancel] at hs
  obtain ⟨L, hL, he⟩ := ht.in_modes hs hf hg
  have hli : Function.Injective L := fun _ _ hh => hi (by rw [← he, ← he, hh])
  rw [dim_frame hr, dim_frame ht, scalar_frame ht, scalar_frame hr]
  constructor
  · simpa [V] using LinearMap.finrank_le_finrank_of_injective hli
  · intro ha z
    rw [one_smul]
    apply (smul_right_inj (Real.exp_ne_zero (y.rate - x.rate))).mp
    apply hli
    rw [← turnBy_apply, ← hL, ha, map_smul]

variable [SeamAPI]

private lemma summit_cross (hx : x.Duo x' r) (hy : y.Duo y' s)
    (ha : x.Summit d (Real.exp (x.rate - y.rate))) (gy : y.gap)
    (h : x.Conveys y') (k : y.Conveys x') : y.Summit d 1 := by
  have px := hx.pair ha.gap
  have py := hy.pair gy
  obtain ⟨hle, _⟩ := compares hx.left hy.right ha.gap (hy.gap.mp gy) h
  obtain ⟨hge, he⟩ := compares hy.left hx.right gy (hx.gap.mp ha.gap) k
  rw [← py.rank] at hle
  rw [← px.rank] at hge
  have hr : x'.rate = x.rate := congrArg₂ _ hx.partners.rate hx.partners.period
  rw [hr] at he
  exact ⟨gy, (le_antisymm hge hle).trans ha.dim, he ((px.scalar _).mp ha.scalar)⟩

/-- Transfer a summit to a neutral summit. Note the target cut need not
be known to be a gap. -/
public lemma summit_shift [Green.Dichotomy]
    (x x' y y' : Return I)
    (hP : y.P = x.P)
    {δ t₀ t : ℝ} (lo : t₀ < t) (neg : t < 0)
    (hx : ∀ u ≥ t₀, (x.atCut (u+δ)).Duo (x'.atCut (u+δ)) r)
    (hy : ∀ u ≥ t₀, (y.atCut u).Duo (y'.atCut u) s)
    (h : ∀ u ≥ t₀, (x.atCut (u+δ)).Conveys (y'.atCut u))
    (k : ∀ u ≥ t₀, (y.atCut u).Conveys (x'.atCut (u+δ)))
    (ha : (x.atCut (t+δ)).Summit d (Real.exp (δ * x.P))) :
    (y.atCut t).Summit d 1 := by
  have eh : ∀ᶠ u in 𝓝 t,
      (x.atCut (u+δ)).Summit d (Real.exp (δ * x.P)) := by
    have hf := (tendsto_id.add_const δ).eventually ((hx t lo.le).left.plateau ha.gap)
    refine hf.mono fun u hu => ?_
    change (x.atCut (u+δ)).gap ∧ (x.atCut (u+δ)).past = _ at hu
    exact ⟨hu.1, hu.2 ▸ ha.dim, hu.2 ▸ ha.scalar⟩
  obtain ⟨l, m, ⟨h₁, h₂⟩, hl⟩ := mem_nhds_iff_exists_Ioo_subset.mp eh
  obtain ⟨u, ⟨hu, hut⟩, gy⟩ := (hy t₀ le_rfl).left.gap_dense
    (le_max_left t₀ l) (max_lt lo h₁)
  have h0 := (max_lt_iff.mp hu).1.le
  have hsu : (y.atCut u).Summit d 1 := by
    refine summit_cross (hx _ h0) (hy _ h0) ?_ gy (h _ h0) (k _ h0)
    change (x.atCut _).Summit d (Real.exp ((u+δ) * x.P - u*y.P))
    rw [hP, add_mul, add_sub_cancel_left]
    exact hl ⟨(max_lt_iff.mp hu).2, hut.trans h₂⟩
  obtain ⟨g, e⟩ := (hy t lo.le).left.neutral_band hut.le neg (fun v hv =>
    (hsu.scalar v hv).trans (one_smul ..))
  exact ⟨g, e ▸ hsu.dim, e ▸ hsu.scalar⟩

omit [API] in
/-- Depletion transfers directly between partners at their shared cut. -/
public lemma Duo.depleted (h : x.Duo y r) : x.past = ⊥ ↔ y.past = ⊥ := by
  constructor
  · intro hx
    have px := h.pair (Green.gap_of_zero hx)
    refine bot_unique fun w hw => px.right hw ?_
    intro v hv
    rw [hx] at hv
    rw [show v = 0 from hv, map_zero]
    rfl
  · intro hy
    have px := h.pair (h.gap.mpr (Green.gap_of_zero hy))
    refine bot_unique fun v hv => px.left hv ?_
    intro w hw
    rw [hy] at hw
    rw [show w = 0 from hw, map_zero]

omit [API] [DecidableEq I] [SeamAPI] in
/-- Shrinking the inner chamber relaxes the past problem.
Evolution itself forgets the inner chamber (uses `erase`). -/
public lemma past_relax (x : Return I) (Ω)
    (hsub : Ω 0 ⊆ x.c.inner 0) :
    x.past ≤ ({ x with c := { x.c with inner := Ω } } : Return I).past := by
  let y := { x with c := { x.c with inner := Ω } }
  have lift {f : V 3 → (I → ℝ)} (hf : x.c.Fits 0 f) : y.c.Fits 0 f :=
    ⟨hf.1, fun _ h => hf.2 _ (hsub h)⟩
  intro v hv
  obtain ⟨u, ⟨C, hC, h⟩, he, rfl⟩ := (Green.mem_past Shop.state_valid).mp hv
  exact (Green.mem_past Shop.state_valid).mpr ⟨u, ⟨C, hC, fun i hi =>
    ⟨⟨lift (h i hi).1.1, lift (h i hi).1.2⟩, (h i hi).2⟩⟩, he, rfl⟩

end Stabilization.Return
end

/-!
## Testers on control columns

A full set of controls is seen by any eigenmode of the literal dual.
-/

section
open Stabilization.Branching

open Set SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ha Stabilization.Branching.Ha
open scoped SmoothBranching.FastInstances

public lemma SmoothBranching.Ground.pair_shift_mul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Ground E}
    {P a : ℝ} (h : ∀ t, u (t+P) = a • u t) : u.pair P = a • u.pair 0 := by
  refine Prod.ext (by simpa using h 0) ?_
  change u.dt P = a • u.dt 0
  funext x
  have e : (fun t => u (t+P) x) = a • fun t => u t x := funext fun t => congrFun (h t) _
  rw [dt, ← zero_add P, ← deriv_comp_add_const, e, deriv_const_smul_field]
  rfl

namespace Stabilization.Return

variable {I : Type} [Fintype I] [RunAPI] [LabelAPI]
variable {x y : Return I} {r s a : ℝ}

local notation "U" => Ground (I → ℝ)

private lemma zero (hy : y.Base s)
    {v : U} (hv : y.Global 20 0 v) (ht : ∀ t, v (t+y.P) = a • v t) (ha : a ≠ 0)
    (hz : v.pair 0 = 0) : v = 0 := by
  have ht' t (n : ℕ) : v (t+n*y.P) = a^n • v t := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, ht, ih, smul_smul, pow_succ']
  funext t
  obtain ⟨n, hn⟩ := exists_nat_gt (-t / y.P)
  have h : 0 < t+n*y.P := neg_lt_iff_pos_add'.mp ((div_lt_iff₀ hy.pos).mp hn)
  have he := (hy.post.ready.mono (subset_univ _)).eq_solve h Machine.aligned_zero
    (hv _ _ h) hz (right_mem_Icc.mpr h.le)
  rw [ht', Prod.mk_zero_zero, map_zero] at he
  exact (smul_eq_zero.mp he).resolve_left (pow_ne_zero _ ha)

variable [DecidableEq I] [SeamAPI]

public lemma Partners.observed (p : x.Partners y)
    (hx : x.Base r) (hy : y.Base s) (ha : a ≠ 0)
    {F : Type} (emit : F → U) (he : ∀ c, (x.Y 20).mem (emit c))
    (hc : ∀ h, (x.X 32).mem h →
      ∃ z c, (x.X 32).mem z ∧ a • z - x.A z - x.kick (emit c) = h)
    {v : U} (hv : y.Global 20 0 v) (ht : ∀ t, v (t+x.P) = a • v t)
    (hvv : ∀ c, brickPair 0 x.P v.rev (emit c) = 0) :
    v = 0 := by
  have g := p.exchange hx hy
  have sv := hv _ _ hy.pos
  refine zero hy hv (p.period ▸ ht) ha (g.separates_right
    (sv.pair_mem (left_mem_Icc.mpr hy.pos.le)) ?_)
  intro h hh
  obtain ⟨z, c, hz, rfl⟩ := hc h hh
  let hu := hx.post.ready.mono (subset_univ x.slab)
  obtain ⟨su, e⟩ := hu.solve hx.pos Machine.aligned_zero
    (Shop.state_mem_of_le hz (by norm_num)) (he c)
  have h := g.sol su sv
  have hp : brickPair 0 x.P (emit c) (x.reflect v) = 0 := by
    rw [brickPair_comm, show x.reflect v = a • v.rev from funext fun t => ht (-t)]
    calc
      _ = a • brickPair 0 x.P v.rev (emit c) := by
        simp [brickPair, uncurry, MeasureTheory.integral_const_mul]
      _ = 0 := by rw [hvv, smul_zero]
  have h0 (u : U) : brickPair 0 x.P u (x.reflect 0) = 0 := by
    rw [show x.reflect (0 : U) = 0 from rfl]
    simp [brickPair, uncurry]
  have ep := hu.endpoint hx.pos Machine.aligned_zero su e
  change _ = x.A z + x.kick (emit c) at ep
  rw [hp, h0, zero_add, e, ep, p.period, pair_shift_mul ht, map_smul] at h
  rw [sub_sub, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply]
  exact sub_eq_zero.mpr (sub_eq_zero.mp h.symm).symm

end Stabilization.Return
end

/-!
## Normalizing West tester columns

Starting with independent West dual modes supported in the smaller
chamber, change basis to obtain exactly the responses of `Beam.Tester`.
-/

namespace Stabilization.Reflection
open Stabilization.Branching

open Set Filter SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Cyl SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization.West
open SmoothBranching.Stab.Pole (sun)
open scoped SmoothBranching.FastInstances

local notation "U" => Ground (Ten ℝ)

variable {d : ℕ} {b : Beam d} {P : ℝ}

private lemma pairs_zero [FluxAPI] [ReciprocityAPI] {m : Machine SymIx}
    (hs : m.Shiny P 2) {h z f : U}
    (hc : h.Class 2 univ) (hp : h.Per univ) (ht : ∀ t, h (t+P) = sun P • h t)
    (eq : ∀ t, EqOn (m.raw h t) (f t) ki)
    (zc : z.Class 2 univ) (zp : z.Per univ) (zt : ∀ t, z (t+P) = (sun P)⁻¹ • z t)
    (zi : Inside z) (ez : m.dual.raw z.rev = 0) :
    brickPair 0 P z f = 0 := by
  have hP : 0 < P := zero_lt_one.trans_le hs.one
  have hb := hs.period.delay.aligned
  have cut : Icc 0 P ⊆ univ := subset_univ _
  have e₁ := ReciprocityAPI.dual hs hP Machine.aligned_zero hb (zc.mono cut)
  have e₂ := ReciprocityAPI.pairing hs hP Machine.aligned_zero hb (hc.mono cut)
    (fun t _ => hp t trivial) (zc.mono cut) (fun t _ => zp t trivial)
  rw [ez] at e₁
  have h₁ : brickPair 0 P h (m.formal z) = 0 := by
    calc
      _ = brickPair 0 P h 0 := brickPair_congr fun x hx =>
        congrArg _ (congrFun (e₁.symm hx.1) (sp x))
      _ = 0 := by simp [brickPair, uncurry]
  have hf := FluxAPI.flux_periodic hs.period.lc 0
  rw [zero_add] at hf
  have hn : sun P ≠ 0 := Real.exp_ne_zero _
  rw [h₁, zero_add, hf, pair_shift_mul ht, pair_shift_mul zt, map_smul,
    map_smul, LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ hn, one_smul, sub_self] at e₂
  rw [brickPair_comm]
  refine Eq.trans (brickPair_congr fun x hx => ?_) e₂
  by_cases hx' : rad (sp x) ≤ 0.133
  · exact congrArg (· ⬝ᵥ z.uncurry x) (eq _ hx').symm
  · have hr : radius ≤ rad (sp x) :=
      (show radius ≤ 0.133 by norm_num [radius, rflip]).trans (le_of_not_ge hx')
    simp [zi x hx.2 hr]

private def readout (b : Beam d) (P : ℝ) : U →ₗ[ℝ] V d :=
  -LinearMap.pi fun i => (brickForm 0 P).flip (b.actuator (Pi.single i 1))

private lemma readout_eq (z : U) (c : V d) :
    brickForm 0 P z (b.actuator c) = -(readout b P z ⬝ᵥ c) := by
  have h : c = ∑ i, c i • Pi.single i (1:ℝ) := by ext; simp [Pi.single_apply]
  conv_lhs => rw [h]
  simp [dotProduct, readout, mul_comm]

variable [RunAPI] [LabelAPI] [RegAPI] [Return.SeamAPI] [FluxAPI] [ReciprocityAPI]

public lemma tune {θ g} (hb : b.Valid θ P g) {y} (hy : (b.x P).Partners y)
    {r s} (hx : (b.x P).Base r) (hyb : y.Base s)
    (ho : y.c.out = univ)
    (hs : (b.x P).m.Shiny P 2)
    {v : V d →ₗ[ℝ] U} (hv : ∀ c, y.Global 32 0 (v c))
    (hi : Function.Injective v)
    (ht : ∀ c t, v c (t+P) = sun P • v c t)
    (hu : ∀ c, Inside (v c).rev) :
    ∃ L : V d ≃ₗ[ℝ] V d, Supported P b (fun i => (v (L (Pi.single i 1))).rev) := by
  have hn : sun P ≠ 0 := Real.exp_ne_zero _
  let z : V d →ₗ[ℝ] U := (LinearMap.pi fun t => LinearMap.proj (-t)) ∘ₗ v
  have hp c : Profile (2 : ℕ) (v c) := by
    constructor
    · exact contDiff_iff_contDiffAt.mpr fun x =>
        (hv c _ _ (lt_add_one (x 0))).smooth.at (left_mem_Icc.mpr (lt_add_one (x 0)).le)
    · intro t
      obtain ⟨_, h⟩ := (hv c _ _ (lt_add_one t)).wave
      exact (h.pair _ (left_mem_Icc.mpr (lt_add_one t).le)).1.per
  have zp c : Profile (2 : ℕ) (z c) := (hp c).rev
  have zt c t : z c (t+P) = (sun P)⁻¹ • z c t := by
    change v c _ = _ • v c _
    rw [show -t = -(t+P)+P by ring, ht, inv_smul_smul₀ hn]
  have ez c : (b.x P).m.dual.raw (z c).rev = 0 := by
    rw [← hy.machine, show z c = (v c).rev from rfl, Ground.rev_rev]
    exact funext fun t => funext fun x =>
      ((hv c).as_raw hyb (hp c)).eqn t (ho ▸ mem_univ x)
  have be c : ((b.x P).Y 20).mem (b.actuator c) := by
    have hwp : Profile (↑(20+1 : ℕ)) (b.actuator c) := (hb.profile _).of_le le_top
    exact hwp.slab_force (c := (b.x P).c) (s := 20) (fun _ _ h => False.elim h) (by norm_num) hx.pos
  have bc c (T : Set ℝ) : (b.actuator c).Class 0 T :=
    ((hb.profile _).of_le (j := ↑(0 : ℕ)) le_top).class
  let M := readout b P ∘ₗ z
  have hM : Function.Injective M := by
    refine (injective_iff_map_eq_zero M).mpr fun c hz => hi ?_
    rw [map_zero]
    refine hy.observed hx hyb hn _ be hb.control
      (fun _ _ l => (hv c _ _ l).of_le (by norm_num)) (ht c) ?_
    intro a
    change brickPair 0 P (z c) _ = _
    change readout b P (z c) = 0 at hz
    rw [← brickForm_eq (zp c).class (bc a _), readout_eq, hz, zero_dotProduct, neg_zero]
  let L := (LinearEquiv.ofBijective M ⟨hM, LinearMap.surjective_of_injective hM⟩).symm
  refine ⟨L, ?_⟩
  change Supported P b fun i => z (L (Pi.single i 1))
  refine ⟨⟨fun _ => (zp _).class, fun _ t _ => (zp _).per t, fun _ => zt _, ?_⟩,
    fun _ => ez _, fun _ => hu _⟩
  intro h f c hc hph hth fc _ eq i
  let a := L (Pi.single i 1)
  have ra : readout b P (z a) = Pi.single i 1 := L.symm_apply_apply _
  have e := pairs_zero hs hc hph hth eq (zp a).class (fun _ _ => (zp a).per _)
    (zt a) (hu a) (ez a)
  rw [← brickForm_eq (zp a).class ((fc.mono (subset_univ _)).add (bc c _)),
    map_add, readout_eq, ra, single_dotProduct, one_mul, ← sub_eq_add_neg, sub_eq_zero] at e
  exact (brickForm_eq (zp a).class (fc.mono (subset_univ _))).symm.trans e

end Stabilization.Reflection

end

end OAI.MathematicalPhysics.VacuumCollapse
