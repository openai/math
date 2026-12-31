module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Sob
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gravity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps

/-!
# Weighted gas response on a punctured cone

Cf. the growing solutions and core error prescription of PRS I.G, and
`Render.Gas` for the unweighted renderer (including conventions).

To reuse the spacetime cylinder estimates, we work through the whole
space off zero ("puncture"). There is a subtlety at a regular core:
the damped transport estimates need not hold in the direction of
the puncture! But in our application the metric there is exactly
constant and the launch is off. We can turn the metric around far
in this hole, recovering a background subject to the damping
estimates, with **no change at all** to either the gas output or
its first variation — thanks to the launch slot specifying a
square root.

Another subtlety is the growth weight. The gas response is nonlocal
in physical spacetime. But it is retarded (for propagation either
way from launch), and to evaluate at radius r it suffices to know
the input at radii ≤ C r. Thus in each evaluation window we may
truncate growing inputs to the scale of their weight in the window.
Even Sobolev smoothing transfers to the weighted-variable formulation
by this observation.

* `Haven`: background with a damped auxiliary background.
* `Shoal`: the hole where one may change the metric.
* `OutwardWeight`: growth and regularity of the weight.
* `halo`, `dg`: conjugated brightness response and stress response.
* `GasTheory`: their properties.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll

open Ultra Cyl Set Render Render.Gas
open scoped ContDiff Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

def radius (B : ℝ) (x : V 4) : ℝ :=
  rad x + B * |x 0|

structure SpeedLimit (B : ℝ) (g : Tensor) : Prop where
  nonneg : 0 ≤ B
  bound (x p) : x ≠ 0 → rad p = 1 → rad (Bichar.tang (met g x) p) ≤ B

/-- The auxiliary `f` agrees outside a quiet region. We use radius
`rad+ B |q|` here, tailored for retarded propagation. -/
structure Shoal (B R : ℝ) (d f : Seed) : Prop where
  speed : SpeedLimit B d.1
  speed' : SpeedLimit B f.1
  pos : 0 < R
  flat : ∃ G, ∀ x : V 4, x ≠ 0 → radius B x < R → d.1 x = G
  off (y : V 3) : rad y < R → d.2 y = 0
  agree (x : V 4) : R / 2 < radius B x → d.1 x = f.1 x

structure Haven (k n : ℕ) (d f : Seed) : Prop where
  high : 20 ≤ k
  high' : 20 ≤ n
  base : Base d.1
  src : (srcG 1 n).mem d
  modeled : Damping.Modeled (Damping.Gentle k) f.1
  src' : (srcG 1 n).mem f
  trace : d.2 = f.2
  either : d = f ∨ ∃ B R, Shoal B R d f

/-- Einstein-gas background equation, in normalized variables.
Does not require any damping assumption. -/
def Genuine (d : Seed) : Prop :=
  ∃ U, Sol d.1 (d.2 ^ 2) U ∧ grav d.1 = stressOf d.1 U

structure OutwardWeight (k : ℕ) (Ω : V 4 → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  pos (x) : 0 < Ω x
  reg (x) : x ≠ 0 → ContDiffAt ℝ k Ω x
  bound (x) : x ≠ 0 → cnorm k Ω x ≤ C * Ω x
  inv (x) : x ≠ 0 → cnorm k Ω⁻¹ x ≤ C * (Ω x)⁻¹
  growth (x y) : x ≠ 0 → y ≠ 0 →
    Ω x ≤ Real.exp (C * max 0 (ell x - ell y)) * Ω y

def dress (Ω : V 4 → ℝ) (e : Seed) : Seed :=
  (Ω • e.1, (Ω ∘ tx 0) • e.2)

structure SolRel (Ω : V 4 → ℝ) (d e : Seed) (v : Light) : Prop where
  reg : (phaseGauge 2 1).mem v
  trace (y : V 3) :
    (Ω • v) (tx 0 y) = dInput 1 d.2 (dress Ω e).2 y
  forced (x p) : x ≠ 0 → p ≠ 0 →
    transport (met d.1) (Ω • v) x p = dForceLight d.1 (output 1 d).1 (Ω • e.1) x p

open Classical in
def halo (Ω : V 4 → ℝ) (d e : Seed) : Light :=
  if d.2 = 0 then 0 else epsilon (SolRel Ω d e)

def dg (Ω : V 4 → ℝ) (d e : Seed) : Tensor :=
  Ω⁻¹ • dStressOf d.1 (output 1 d).1 (Ω • e.1) (Ω • halo Ω d e)

/-- Unweighted shell reading for a growing solution. The bound here is only
up to each finite log-radius. -/
structure ShellReading (g : Tensor) (b : Launch) (F v : Light) : Prop where
  diff (x p) : x ≠ 0 → rad p = 1 → DifferentiableAt ℝ (Function.uncurry v) (x, p)
  trace (y p) : y ≠ 0 → rad p = 1 → v (tx 0 y) p = b y p
  forced (x p) : x ≠ 0 → rad p = 1 → transport (met g) v x p = F x p
  bounded (L : ℝ) : ∃ C, ∀ x p, x ≠ 0 → ell x ≤ L → rad p = 1 → |v x p| ≤ C

variable {k n : ℕ} {d f e : Seed} {Ω : V 4 → ℝ} {C : ℝ}

@[simp] theorem halo_zero (Ω : V 4 → ℝ) (g : Tensor) (e : Seed) :
    halo Ω (g, 0) e = 0 := by simp [halo]

@[simp] theorem dg_zero (Ω : V 4 → ℝ) (g : Tensor) (e : Seed) :
    dg Ω (g, 0) e = 0 := by simp [dg, output_one]

@[simp] theorem dg_at_zero (Ω : V 4 → ℝ) (d e : Seed) :
    dg Ω d e 0 = 0 := by simp [dg]

theorem dg_eq (hΩ : ∀ x, 0 < Ω x) (d e : Seed) :
    Ω • dg Ω d e = dStressOf d.1 (output 1 d).1 (Ω • e.1) (Ω • halo Ω d e) := by
  funext x
  exact smul_inv_smul₀ (hΩ x).ne' _

attribute [irreducible] halo dg

theorem OutwardWeight.lower (h : OutwardWeight k Ω C) (hle : n ≤ k) :
    OutwardWeight n Ω C where
  nonneg := h.nonneg
  pos := h.pos
  reg x hx := (h.reg x hx).of_le (by exact_mod_cast hle)
  bound x hx := (cnorm_mono hle).trans (h.bound x hx)
  inv x hx := (cnorm_mono hle).trans (h.inv x hx)
  growth := h.growth

theorem OutwardWeight.mono (h : OutwardWeight k Ω C) {C' : ℝ} (hle : C ≤ C') :
    OutwardWeight k Ω C' where
  nonneg := h.nonneg.trans hle
  pos := h.pos
  reg := h.reg
  bound x hx := (h.bound x hx).trans (mul_le_mul_of_nonneg_right hle (h.pos x).le)
  inv x hx := (h.inv x hx).trans
    (mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr (h.pos x).le))
  growth x y hx hy := (h.growth x y hx hy).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle
      (le_max_left ..))) (h.pos y).le)

theorem OutwardWeight.one : OutwardWeight k 1 1 where
  nonneg := zero_le_one
  pos _ := one_pos
  reg _ _ := contDiffAt_const
  bound x _ := by simp [cnorm, jnorm_const]
  inv x _ := by simp [cnorm, jnorm_const]
  growth x y _ _ := by simp

@[simp] theorem dress_one (e : Seed) : dress 1 e = e := by
  change ((1 : V 4 → ℝ) • e.1, (1 : V 3 → ℝ) • e.2) = e
  rw [one_smul, one_smul]

theorem Haven.of_anchor [Damping.TransferAPI]
    (hk : 20 ≤ k) (hn : 20 ≤ n)
    (ha : Anchor k d.1) (hd : (srcG 1 n).mem d) :
    Haven k n d d := by
  refine ⟨hk, hn, ha.gentle.base, hd, ha.modeled ?_, hd, rfl, .inl rfl⟩
  obtain ⟨_, h⟩ := hd
  exact (CdBall.lower (l := 2) h.1 (by omega)).1

theorem Haven.lower (hd : Haven k n d f) {k' n' : ℕ}
    (hk : 20 ≤ k') (hn : 20 ≤ n') (hk' : k' ≤ k) (hn' : n' ≤ n) :
    Haven k' n' d f where
  high := hk
  high' := hn
  base := hd.base
  src := hd.src.imp fun _ => srcG_lower hn'
  modeled := lower_modeled hd.modeled hk'
  src' := hd.src'.imp fun _ => srcG_lower hn'
  trace := hd.trace
  either := hd.either

/-! ## Interface -/

structure Response (d : Seed) (Ω : V 4 → ℝ) : Prop where
  solved ⦃e : Seed⦄ : (srcG 1 8).mem e → SolRel Ω d e (halo Ω d e)
  reading ⦃e : Seed⦄ : (srcG 1 8).mem e →
    ShellReading d.1 (dInput 1 d.2 (dress Ω e).2) (dForceLight d.1 (output 1 d).1 (Ω • e.1))
      (Ω • halo Ω d e)
  add ⦃e e' : Seed⦄ : (srcG 1 8).mem e → (srcG 1 8).mem e' →
    dg Ω d (e + e') = dg Ω d e + dg Ω d e'
  smul ⦃e : Seed⦄ : (srcG 1 8).mem e →
    ∀ c : ℝ, dg Ω d (c • e) = c • dg Ω d e
  dilates ⦃a : ℝ⦄ : 0 < a → dilate a d = d →
    ∀ ⦃c : ℝ⦄, (∀ x, x ≠ 0 → Ω (a • x) = c * Ω x) →
    ∀ ⦃e : Seed⦄, (srcG 1 8).mem e →
      dilate a (dg Ω d e) = dg Ω d (dilate a e)
  ordinary ⦃e : Seed⦄ : (srcG 1 8).mem e → (srcG 1 8).mem (dress Ω e) →
    Ω • dg Ω d e = dStressSeed d (dress Ω e)
  ward ⦃e : Seed⦄ : (srcG 1 8).mem e → grav d.1 = stressSeed d →
    divert d.1 (gravLin d.1 (Ω • e.1) - Ω • dg Ω d e) = 0

structure Silence (B R : ℝ) (d : Seed) : Prop where
  stress (x) : radius B x < R → stressSeed d x = 0
  d_stress ⦃e : Seed⦄ : (srcG 1 8).mem e →
    ∀ x, radius B x < R → dStressSeed d e x = 0
  blind ⦃e e' : Seed⦄ : (srcG 1 8).mem e → (srcG 1 8).mem e' →
    (∀ x, R / 2 < radius B x → e.1 x = e'.1 x) →
    d.2 * e.2 = d.2 * e'.2 → dStressSeed d e = dStressSeed d e'
  dg_eq ⦃Ω : V 4 → ℝ⦄ ⦃C : ℝ⦄ : OutwardWeight 8 Ω C →
    (∀ x, R / 2 < radius B x → Ω x = 1) →
    ∀ ⦃e : Seed⦄, (srcG 1 8).mem e → dg Ω d e = dStressSeed d e
  dg_zero ⦃Ω : V 4 → ℝ⦄ ⦃C : ℝ⦄ : OutwardWeight 8 Ω C →
    ∀ ⦃e : Seed⦄, (srcG 1 8).mem e → ∀ x, radius B x < R → dg Ω d e x = 0

structure HavenLaw (d f : Seed) : Prop where
  output_eq : output 1 d = output 1 f
  dOutput_eq ⦃e : Seed⦄ : (srcG 1 8).mem e → dOutput 1 d e = dOutput 1 f e
  dilate_output ⦃a : ℝ⦄ : 0 < a → dilate a (output 1 d) = output 1 (dilate a d)
  dilate_dOutput ⦃a : ℝ⦄ : 0 < a →
    ∀ ⦃e : Seed⦄, (srcG 1 8).mem e →
      dilate a (dOutput 1 d e) = dOutput 1 (dilate a d) (dilate a e)
  silence ⦃B R : ℝ⦄ : Shoal B R d f → Silence B R d
  solved : Sol d.1 (d.2 ^ 2) (output 1 d).1
  genuine : Genuine d → grav d.1 = stressSeed d
  unique ⦃b : Launch⦄ ⦃F u v : Light⦄ : ShellReading d.1 b F u → ShellReading d.1 b F v →
    ∀ x p, x ≠ 0 → rad p = 1 → u x p = v x p
  response ⦃Ω : V 4 → ℝ⦄ ⦃C : ℝ⦄ : OutwardWeight 8 Ω C → Response d Ω
  redress ⦃Ω Ω' : V 4 → ℝ⦄ ⦃C C' : ℝ⦄ : OutwardWeight 8 Ω C → OutwardWeight 8 Ω' C' →
    ∀ ⦃e e' : Seed⦄, (srcG 1 8).mem e → (srcG 1 8).mem e' → dress Ω e = dress Ω' e' →
    Ω • dg Ω d e = Ω' • dg Ω' d e'

/-- Locality at windows (a predicate of ordinary data `d`). -/
def GasLocal (d : Seed) : Prop :=
  ∀ (i : Hy ℤ) (e : Hy Seed), e ≲g[srcG 1 12] 1 →
    (∀ x : V 4, ‖scroll i e.1 x‖ ≺₀ 1) →
    (∀ y p : V 3, scroll i e.2 y p ≺₀ 1) →
    ∀ x : V 4, ‖scroll i (dStressSeed d e) x‖ ≺₀ 1

def LogBound (j : ℕ) (e : Seed) (r : ℝ) : Prop :=
  (∀ x, x ≠ 0 → cnorm j e.1 x ≤ r * (1 + |ell x|)) ∧
    (∀ y p, y ≠ 0 → pnorm j e.2 y p ≤ r * (1 + |ell y|))

/-- The translated profiles of two weights agree to infinitesimals. No
normalization at a base point is necessary since we take ratios. -/
def RaysMatch (Ω Ω' : Hy (V 4 → ℝ)) : Prop :=
  ∀ x y : V 4, x ≠ 0 → y ≠ 0 → Ω x / Ω y - Ω' x / Ω' y ≺₀ 1

class GasTheory : Prop where
  law {k n : ℕ} {d f : Seed} : Haven k n d f → HavenLaw d f
  bound {k n : ℕ} {d f : Seed} (hd : Haven k n d f)
      (j : ℕ) (hj : j + 8 ≤ k) (hj' : j + 8 ≤ n) (C : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ Ω, OutwardWeight (j+8) Ω C →
      ∀ e r, (srcG 1 8).mem e → srcG 1 (j+3) e r →
        outG j (halo Ω d e, dg Ω d e) (K*r)
  log_bound {k n : ℕ} {d f : Seed} (hd : Haven k n d f)
      (j : ℕ) (hj : j + 8 ≤ k) (hj' : j + 8 ≤ n) (C : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ Ω, OutwardWeight (j+8) Ω C →
      ∀ e r, (srcG 1 (j+8)).mem e → LogBound (j+8) e r →
        ∀ x, x ≠ 0 → cnorm j (dg Ω d e) x ≤ K * r * (1 + |ell x|)
  smoothing {k n : ℕ} {d f : Seed} (hd : Haven k n d f)
      (s : ℝ) (hs : 0 ≤ s) (hk : gasBudget ⌈s⌉₊ ≤ k) (hn : ⌈s⌉₊ + 15 ≤ n) (C : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ Ω, OutwardWeight (⌈s⌉₊+40) Ω C →
      ∀ e r, (srcG 1 12).mem e → srcH s e r →
        hLoc (s+1/1000) (dg Ω d e) (K*r)
  locality {k n k' n' : ℕ} {d f d' f' : Seed} (hd : Haven k n d f) (hd' : Haven k' n' d' f')
      {i i' : Hy ℤ} {Ω Ω' : Hy (V 4 → ℝ)} {C C' : ℝ} {e e' : Hy Seed} :
    Ev (OutwardWeight 8 Ω C) → Ev (OutwardWeight 8 Ω' C') →
    e ≲g[srcG 1 8] 1 → e' ≲g[srcG 1 8] 1 →
    Gas.Close (scroll i f) (scroll i' f') →
    RaysMatch (scroll i Ω) (scroll i' Ω') →
    Gas.Close (scroll i e) (scroll i' e') →
    ∀ x : V 4, ‖scroll i (dg Ω d e) x - scroll i' (dg Ω' d' e') x‖ ≺₀ 1

namespace Haven

export GasTheory (law bound log_bound smoothing locality)

variable [GasTheory] (h : Haven k n d f)
include h

theorem response (hΩ : OutwardWeight 8 Ω C) : Response d Ω := h.law.response hΩ

theorem dg_one (he : (srcG 1 8).mem e) : dg 1 d e = dStressSeed d e := by
  simpa using (h.response OutwardWeight.one).ordinary he (by simpa using he)

theorem dg_zero_dir (hΩ : OutwardWeight 8 Ω C) :
    dg Ω d 0 = 0 := by
  simpa using (h.response hΩ).smul srcG_valid.zero_mem 0

theorem gasLocal : GasLocal d := by
  intro i e he hg hb x
  have he := Gas.lower_src he (show 8 ≤ 12 by decide)
  have hloc := h.locality h (i := i) (i' := i)
    (.of_forall OutwardWeight.one) (.of_forall OutwardWeight.one)
    he Gas.srcG_valid.evValid.zero
    ⟨fun x => by simp [Little.zero], fun y p => by simp [Little.zero]⟩
    (fun x y _ _ => by simp [Little.zero])
    ⟨fun x => by simpa using hg x, fun y p => by simpa using hb y p⟩ x
  refine (Bound.of_ev_eq ?_).trans_little hloc
  filter_upwards [he.mem] with _ he
  rw [h.dg_one he, h.dg_zero_dir OutwardWeight.one, map_zero, Pi.zero_apply, sub_zero]

end Haven

theorem Haven.gate (h : Haven k n d f) {j : ℕ} (hk : j + 8 ≤ k) (hn : j + 8 ≤ n) :
    Gate 1 j f :=
  Gate.of_higher (.inl rfl) h.modeled (srcG_valid.bound_const h.src') hk hn

theorem Haven.fake_bounds [StabilityAPI] (h : Haven k n d f) {j : ℕ}
    (hk : j + 8 ≤ k) (hn : j + 8 ≤ n) :
    ∃ C, Bounds 1 j f C :=
  (h.gate hk hn).ev_bounds.imp fun _ => ev_const.mp

theorem Haven.output_mem [GasTheory] [StabilityAPI] (h : Haven k n d f) {j : ℕ}
    (hk : j + 8 ≤ k) (hn : j + 8 ≤ n) :
    (outG j).mem (output 1 d) := by
  obtain ⟨_, hb⟩ := h.fake_bounds hk hn
  rw [h.law.output_eq]
  exact ⟨_, hb.bound⟩

/-! ## Uniformity for auxiliary families

Useful in making the statistical vacuum waves, when we also use periodic
auxiliary backgrounds. No exact field equation required.
-/

def Reef (j : ℕ) (S : Set Seed) : Prop :=
  ∀ ⦃d : Hy Seed⦄, Ev (d ∈ S) → Gate 1 j d

variable {S T : Set Seed}

theorem Reef.lower (h : Reef k S) (hle : n ≤ k) : Reef n S :=
  fun _ hd => (h hd).lower hle

theorem Reef.subset (h : Reef k S) (ht : T ⊆ S) : Reef k T :=
  fun _ hd => h (hd.mono fun hd => ht hd)

theorem Reef.union (h : Reef k S) (h' : Reef k T) : Reef k (S ∪ T) :=
  fun _ hd => (ev_or.mp hd).elim (fun hd => h hd) fun hd => h' hd

theorem Haven.reef (h : Haven k n d f) {j : ℕ} (hk : j + 8 ≤ k) (hn : j + 8 ≤ n) :
    Reef j {f} :=
  fun _ he => (h.gate hk hn).of_close
    (srcG_valid.evValid.zero.congr (he.mono fun he => (sub_eq_zero.mpr he).symm))

theorem Reef.of_harbor [Damping.TransferAPI] (h : Harbor k 1 n S)
    {j : ℕ} (hk : j + 8 ≤ k) (hn : j + 8 ≤ n) : Reef j S :=
  fun _ hd => h.gate hd hk hn

-- Same argument as in makeBoundsAPI.

theorem Reef.uniform [StabilityAPI] (h : Reef k S) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C, Uniform 1 k (tube 1 (k+8) S δ) C := by
  obtain ⟨N, hN, hp, ht⟩ := exists_large_scale
  let T : Hy (Set Seed) := tube 1 (k+8) S N⁻¹
  have hg (d : Hy Seed) (hd : Ev (d ∈ T)) : Gate 1 k d := by
    change Ev (∃ a ∈ S, srcG 1 (k+8) (d - a) N⁻¹) at hd
    obtain ⟨a, ha⟩ := ev_exists.mp hd
    obtain ⟨ha, he⟩ := ev_and.mp ha
    exact (h ha).of_close ⟨_, he, Budget.little_base.mpr ht⟩
  have hb : Ev (∀ d ∈ T, Bounds 1 k d N) := by
    refine ev_forall.mpr fun d => ev_imp.mpr fun hd => ?_
    obtain ⟨C, hc⟩ := (hg d hd).ev_bounds
    exact filter_all _ => (¡hc).mono ¡(hN C)
  have hl : Ev (∀ d d', d ∈ T → d' ∈ T → LipBounds 1 k d d' N) := by
    refine ev_forall.mpr fun d => ev_forall.mpr fun d' =>
      ev_imp.mpr fun hd => ev_imp.mpr fun hd' => ?_
    obtain ⟨C, _, hc⟩ := (hg d hd).ev_lipBounds (hg d' hd')
    exact filter_all _ => (¡hc).mono ¡(hN C)
  apply ev_const.mp
  exact filter_all _ => ⟨N⁻¹, inv_pos.mpr ¡hp, N, ¡hp, ¡hb, ¡hl⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve
