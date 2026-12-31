module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.RollFuel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Cable
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Eq
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.ReduceLambda
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Roll.Splice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Sensor

/-!
# The retarded expansion inverse used on the plateau

We work near specially prepared periodic systems, with channels running
in expansion time. This is a specialization of wave stability for
expansion. Only need perturbations small to fixed high orders; the
perturbed metric and local gauge settings needn't be periodic.

This inverse will keep splice errors small over a long expansion time,
indeed making them tiny by its end.

This file specifies that input (`Burner.Ready`) and a first stage
(`Burner.Starts`), provides some common facts, and proves a
compactness/uniqueness lemma `Burner.continuous` allowing parameter
sweeps. See `Ignition` for preparing and using this inverse, `Spin` for
the passage from `Starts` to the full conclusion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Roll

open SmoothBranching.Extensions

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open _root_.Set _root_.Filter EAlg Ha
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise

local notation "G" => Ten ℝ
local notation "Wire" => Ground PDE.Ein.Settings

def Rises (M : Mat 4 4) (L : V 4 →L[ℝ] ℝ) : Prop :=
  ∀ v, 0 ≤ v 0 → bil M v v ≤ 0 → v ≠ 0 → 0 < L v

structure Burner where
  /-- Chamber. -/
  side : Side
  /-- Periodic field. -/
  q : Ground G
  setup : Ha.Setup
  xi : Slots ℝ

namespace Burner

variable (b : Burner)

/-- Where we use the residual equations in expansion. -/
def deck : Set (V 4) :=
  {z | -0.001 ≤ b.side.dist z ∧ R z ≤ 0.192}

/-- Changing the local settings and allocator slots. -/
def scene (S : Wire) (χ : Slots ℝ) : Scene :=
  ({ b.setup with localS := S } : Ha.Setup).expand χ

/-- No penetration of an inflow strip, including the rim. -/
def Safe (σ : ℝ) (u : Ground G) : Prop :=
  ∀ z, sp z ∈ Ha.cube → b.side.dist z < σ → u.uncurry z = 0

def high (m : ℕ) := 10 * m
def firm (m : ℕ) := 5 * m

/-- Retarded inverse throughout a neighborhood. Solve for an acceleration
change, short in time (length D). -/
def Burns (m : ℕ) : Prop :=
  ∀ D > (0 : ℝ), ∀ σ ∈ Ioc (0 : ℝ) 0.001,
  ∃ ε > (0 : ℝ), ∃ lag ≥ (0 : ℝ), ∃ C > (0 : ℝ), ∃ ρ : ℝ → ℝ,
    (∀ t, ρ t ∈ Icc 0 C) ∧ Tendsto ρ atTop (𝓝 0) ∧
    ∀ (S : Wire) (χ : Slots ℝ) (u : Ground G),
      Ha.Profile (high m) S → PDE.CBall (high m) univ (S - b.setup.localS).uncurry ε →
      (∀ n i, ‖χ n i - b.xi n i‖ ≤ ε) →
      (∀ n i, b.setup.na ≤ i → χ n i = 0) →
      Ha.Profile (high m) u → PDE.CBall (high m) univ (u - b.q).uncurry ε →
      ∀ δ ∈ Ioc (0 : ℝ) ε, ∀ (a : ℝ) (f : Ground G),
        Ha.Profile (high m) f → PDE.CBall (high m) univ f.uncurry δ →
        b.Safe σ f → (∀ t, t ∉ Icc a (a + D) → f t = 0) →
        ∃ v : Ground G, Ha.Profile (firm m) v ∧ b.Safe σ v ∧
          (∀ t < a - lag, v t = 0) ∧
          (∀ z, jnorm (firm m) v.uncurry z ≤ ρ (z 0 - a) * δ) ∧
          EqOn ((b.scene S χ).F (u + v)).uncurry
            ((b.scene S χ).F u + f).uncurry b.deck

/-- A burner prepared for use with a tangent of metric `g₀`. The equilibrium
obeys the gauge condition and decodes to the tangent. Channels clear the
inflow and late stop, and we don't allow allocator slots unless we supply an
obstacle at the senders. -/
structure Ready (m : ℕ) (g₀ : Glass) (obstacle : Set (V 4)) (P : ℝ) : Prop where
  scene : b.setup.Periodic P
  regular : b.setup.Smooth (20 * m : ℕ)
  timed : ∃ pad > 0, b.setup.Timed pad
  locus : b.setup.locus ⊆ {z | 0.004 ≤ b.side.dist z ∧ R z ≤ 0.184}
  no_alloc : b.setup.na = 0 ∨ ∀ z ∈ b.setup.senders, z 0 ≤ 0 → z ∈ obstacle
  profile : Ha.Profile (20 * m : ℕ) b.q
  period : Function.Periodic b.q P
  good : ∀ z ∈ b.deck, Reduced.Good (b.q.uncurry z)
  decodes : EqOn (met b.q) g₀ b.deck
  vac : ∀ z ∈ interior b.deck, Coord.ricci (phys (met b.q)) z = 0
  stop : ∀ z ∈ b.deck, R z = 0.19 → ∀ v : V 4, 0 ≤ v 0 →
    bil (met b.q z) v v ≤ 0 → v ≠ 0 → 0 < fderiv ℝ R z v
  gauge : EqOn ((b.setup.expand b.xi).C b.q).uncurry 0 b.deck
  output : (b.setup.expand b.xi).output b.q = 0
  burns : b.Burns m

/-! ## Starting the correction

An intermediate result, just on the part ending at time zero. We use
the periodic `localS` as base setting; `retune` fits the gauge constraint
to a given comparison. `Starts` includes the end-conditions that will
allow ordinary propagation beyond zero (after driving the metric near
its comparison and removing actuators).
-/

def retune (g : Glass) : V 4 → PDE.Ein.Settings := fun z =>
  b.setup.localS.uncurry z -
    PDE.Ein.target (PDE.Ein.C b.setup.localS.uncurry (phys g) z)

/-- Update in encoded variables. -/
def update (g : Glass) (v : Ground G) : Glass := fun z =>
  Reduced.decode (Reduced.encode (g z) + v.uncurry z)

open PDE

def mark (z : V 4) : ℤ := slabNo b.setup.span (z 0)

/-- X actuation on one slab. -/
def flickAt (x : ℕ → ℝ) (z : V 4) : Ein.Settings :=
  ∑ i ∈ Finset.range b.setup.nx, x i • Ein.target ((b.setup.sendX i).uncurry z)

def flick (u : Ground G) : Wire :=
  Ground.curry fun z => b.flickAt (b.setup.readX u (b.mark z)) z

def gate (pad : ℝ) : Set (V 4) :=
  {z | z 0 - b.mark z * b.setup.span ∈ Icc (b.setup.span / 2 + pad) (b.setup.span - pad)}

structure Conducts (b : Burner) (pad : ℝ) : Prop where
  pos : 0 < pad
  span : 0 < b.setup.span
  timed : b.setup.Timed pad

/-- X actuation evaluated on the encoded metric. -/
def kick (g : Glass) : V 4 → Ein.Settings :=
  (b.flick (Ground.curry (Reduced.encode ∘ g))).uncurry

/-- Delayed feedback gauge: this setting will agree between data
(comparison metric) and solution (corrected field). On the suffix
from time zero there's no more actuation; just compare retunes. -/
def pitch (g : Glass) (z : V 4) : Ein.Settings :=
  b.retune g z - if z 0 < 0 then b.kick g z else 0

structure Starts (m : ℕ) (obstacle : Set (V 4)) (ρ : ℝ → ℝ)
    (σ δ lag a : ℝ) (g : Glass) (v : Ground G) : Prop where
  field : Ha.Profile (firm m) v
  bound (z) : jnorm (firm m) v.uncurry z ≤ ρ (z 0 - a) * δ
  safe : b.Safe (σ / 2) v
  early : ∀ t < a - lag, v t = 0
  sliced (z) : z ∈ b.side.work 0 → ∀ᶠ x in 𝓝 z, Sliced (update g v x)
  gain (z) : z ∈ b.side.work 0 → jnorm m (update g v - g) z ≤ ρ (z 0 - a) * δ
  off (z) : z ∈ b.side.work 0 → z 0 = 0 →
    PDE.Ein.FΛ 0 (b.retune g) (phys (update g v)) =ᶠ[𝓝 z] 0
  stop (z) : z ∈ b.side.work 0 → R z = 0.19 → Rises (update g v z) (fderiv ℝ R z)
  secure (K : Set (V 4)) : IsClosed K →
    (∀ z ∈ K ∩ b.side.work 0, z ∉ obstacle ∧ PDE.PastStep (update g v) K z) →
    ∀ z ∈ K ∩ b.side.work 0, Vac (update g v) z ∧
      (b.pitch (update g v) =ᶠ[𝓝 z] b.pitch g)

def Spins (m : ℕ) (g₀ : Glass) (obstacle : Set (V 4)) : Prop :=
  ∀ D > (0 : ℝ), ∀ σ ∈ Ioc (0 : ℝ) 0.001,
  ∃ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∃ lag ≥ (0 : ℝ), ∃ ρ : ℝ → ℝ,
    (∀ t, ρ t ∈ Icc 0 C) ∧ Tendsto ρ atTop (𝓝 0) ∧
    ∀ δ ∈ Ioc (0 : ℝ) ε, ∀ a < -D - 1, ∀ g fixed,
      Comparison b.side (input m) D σ g₀ δ fixed a g →
      ∃ v, b.Starts m obstacle ρ σ δ lag a g v

structure Controlled (B : ℝ) (g h : Glass) : Prop where
  pitch (z) : z ∈ b.side.work B → b.pitch h z = b.pitch g z
  stop (z) : z ∈ b.side.work B → R z = 0.19 → Rises (h z) (fderiv ℝ R z)

end Burner
end

/-! ## Common formulas and propagation -/

open _root_.Set _root_.Filter EAlg Ha PDE
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise

variable {z : V 4} {g h : Glass} {s : Side} {k : ℕ} {a t r : ℝ}

theorem cd_R (hz : 0 < R z) : ContDiffAt ℝ ∞ R z :=
  (contDiffAt_rad (rad_pos_iff.mp hz)).comp z contDiff_sp.contDiffAt

theorem compact_cap (s : Side) (a t : ℝ) :
    IsCompact (s.work t ∩ {z | a ≤ z 0}) :=
  (compact_box a t 0.19).of_isClosed_subset
    ((closed_work s t).inter (isClosed_le continuous_const (continuous_apply 0)))
    (by rintro z ⟨⟨ht, -, hr⟩, ha⟩; exact ⟨⟨ha, ht⟩, hr⟩)

theorem buffer_nhds (zd : -0.001 ≤ s.dist z) (zr : R z ≤ 0.192) :
    s.buffer ∈ 𝓝 z := by
  cases s
  · exact continuous_R.continuousAt <| Iic_mem_nhds <|
      show R z < 0.134 by unfold Side.dist rim at zd; linarith
  · exact continuous_R.continuousAt <| Icc_mem_nhds
      (show 0.122 < R z by unfold Side.dist rim at zd; linarith)
      (zr.trans_lt (by norm_num))

theorem buffer_cube (hz : z ∈ s.buffer) : sp z ∈ Ha.cube := by
  rw [Ha.cube, Metric.mem_closedBall, dist_zero_right]
  refine (norm_le_rad _).trans ?_
  cases s
  · exact le_trans hz (by norm_num)
  · exact hz.2.trans (by norm_num)

theorem work_buffer_nhds (hz : z ∈ s.work t) : s.buffer ∈ 𝓝 z :=
  buffer_nhds ((by norm_num : (-0.001:ℝ) ≤ 0).trans hz.2.1)
    (hz.2.2.trans (by norm_num))

theorem past_time (ht : z 0 ≤ t) : PastStep g {x | x 0 ≤ t} z := by
  intro v hv _
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (sub_le_self _ (mul_nonneg (le_of_lt hu) hv.le)).trans ht

theorem Rises.smul {M : Mat 4 4} {L : V 4 →L[ℝ] ℝ} (h : Rises M L) (hr : 0 < r) :
    Rises (r • M) L :=
  fun v hv hc => h v hv (by rw [smul_bil] at hc; exact nonpos_of_mul_nonpos_right hc hr)

theorem open_rises {M : Mat 4 4} {L : V 4 →L[ℝ] ℝ} (h : Rises M L) :
    ∀ᶠ p in 𝓝 (M, L), Rises p.1 p.2 := by
  have e : ∀ᶠ p in 𝓝 (M,L), ∀ v ∈ Metric.sphere 0 1,
      v 0 < 0 ∨ 0 < bil p.1 v v ∨ 0 < p.2 v := by
    apply (isCompact_sphere ..).eventually_forall_of_forall_eventually
    intro v hv
    refine ((isOpen_lt ((continuous_apply 0).comp continuous_snd) continuous_const).union
      ((isOpen_lt continuous_const (continuous_fst.fst.bil continuous_snd continuous_snd)).union
        (isOpen_lt continuous_const (continuous_fst.snd.clm_apply continuous_snd)))).mem_nhds ?_
    rcases lt_or_ge (v 0) 0 with ht|ht; exact .inl ht
    rcases lt_or_ge 0 (bil M v v) with hc|hc; exact .inr (.inl hc)
    exact .inr (.inr (h v ht hc (by rintro rfl; simp at hv)))
  filter_upwards [e] with p hp v ht hc hv
  obtain ⟨d, hd, hv⟩ := exists_pos_smul_unit hv
  have h' := ((hp (d • v) (by simpa)).resolve_left
    (not_lt.mpr (mul_nonneg hd.le ht))).resolve_left (not_lt.mpr (bil_smul_nonpos hc d))
  rw [map_smul, smul_eq_mul] at h'
  exact pos_of_mul_pos_right h' hd.le

theorem past_surface {F : V 4 → ℝ} (h : Continuous F) (hz : F z ≤ r)
    (hd : F z = r → DifferentiableAt ℝ F z ∧ Rises (g z) (fderiv ℝ F z)) :
    PastStep g {x | F x ≤ r} z := by
  rcases hz.lt_or_eq with hlt|rfl
  · exact .of_mem_nhds (h.continuousAt (Iic_mem_nhds hlt))
  · obtain ⟨hd, hr⟩ := hd rfl
    intro v hv hc
    have hv' := hr v hv.le hc.le (by rintro rfl; simp at hv)
    have hv : HasDerivAt (fun t : ℝ => z - t • v) (-v) 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_sub z)
    have he : HasDerivAt (fun t : ℝ => F (z - t • v)) (- fderiv ℝ F z v) 0 := by
      rw [← map_neg]
      apply HasFDerivAt.comp_hasDerivAt _ _ hv
      simpa using hd.hasFDerivAt
    filter_upwards [self_mem_nhdsWithin, he.tendsto_slope_zero_right.eventually
      (gt_mem_nhds (neg_neg_of_pos hv'))] with u hu hs
    simp only [zero_add, zero_smul, sub_zero, smul_eq_mul] at hs
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hs.le (inv_pos.mpr hu))

theorem past_phys {K : Set (V 4)} (h : PastStep g K z) : PastStep (phys g) K z := by
  intro v hv hc
  rw [phys, smul_bil] at hc
  exact h v hv (neg_of_mul_neg_right hc (Real.exp_pos _).le)

/-- To propagate vacuum through work up to a given time, starting at an
earlier slice `a`. Allows a further restriction `K` closed to small
backward steps. Assume:
* reduction holds;
* outer stop is an outflow boundary;
* constraint vanishes already on the starting slice and at the rim. -/
theorem propagate [Ein.Evolution] {K : Set (V 4)} {S : V 4 → Ein.Settings}
    (hK : IsClosed K)
    (hr : ∀ z ∈ K ∩ s.work t, a ≤ z 0 →
      ContDiffAt ℝ 2 S z ∧ ContDiffAt ℝ 3 (phys g) z ∧
      ∀ᶠ y in 𝓝 z, Sliced (phys g y))
    (hp : ∀ z ∈ K ∩ s.work t, a < z 0 → PastStep g K z)
    (hs : ∀ z ∈ K ∩ s.work t, a < z 0 → R z = 0.19 → Rises (g z) (fderiv ℝ R z))
    (hf : ∀ z ∈ K ∩ s.work t, a ≤ z 0 → Ein.FΛ 0 S (phys g) =ᶠ[𝓝 z] 0)
    (hb : ∀ z ∈ K ∩ s.work t, a ≤ z 0 → z 0 = a ∨ s.dist z = 0 →
      Ein.C S (phys g) =ᶠ[𝓝 z] 0)
    (hz : z ∈ K ∩ s.work t) (ha : a ≤ z 0) :
    Vac g z ∧ Ein.C S (phys g) =ᶠ[𝓝 z] 0 := by
  have hC : IsCompact (K ∩ s.work t ∩ {x | a ≤ x 0}) := by
    rw [inter_assoc]
    exact (compact_cap s a t).inter_left hK
  have hB : IsClosed {x : V 4 | x 0 = a ∨ s.dist x = 0} :=
    (isClosed_eq (continuous_apply 0) continuous_const).union
      (isClosed_eq s.continuous_dist continuous_const)
  suffices ∀ᶠ y in 𝓝 z, Ein.C S (phys g) y = 0 ∧
      Coord.ricci (phys g) y = (0 : ℝ) • phys g y from
    ⟨this.mono fun _ hy => hy.2.trans (zero_smul ..), this.mono fun _ hy => hy.1⟩
  refine Ein.Evolution.vanish_nhds 0 hC hB (fun _ h => (hr _ h.1 h.2).1)
    (fun _ h => (hr _ h.1 h.2).2.1) (fun _ h => (hr _ h.1 h.2).2.2)
    (fun _ h => hf _ h.1 h.2) ?_ (fun _ h => hb _ h.1.1 h.1.2 h.2) z ⟨hz, ha⟩
  rintro x ⟨hx, hx'⟩ hxB
  have h0 : a < x 0 := lt_of_le_of_ne hx' (fun h => hxB (.inl h.symm))
  have hd : 0 < s.dist x := lt_of_le_of_ne hx.2.2.1 (fun h => hxB (.inr h.symm))
  refine past_phys (.inter ((hp x hx h0).inter ((past_time hx.2.1).inter
    (.inter (.of_mem_nhds (s.continuous_dist.continuousAt (Ici_mem_nhds hd)))
      ?_))) (.of_mem_nhds ((continuous_apply 0).continuousAt (Ici_mem_nhds h0))))
  exact past_surface continuous_R hx.2.2.2 fun he => ⟨diff_R (by rw [he]; norm_num), hs x hx h0 he⟩

variable {n : ℕ∞ω}

theorem phys_congr (he : g =ᶠ[𝓝 z] h) : phys g =ᶠ[𝓝 z] phys h :=
  he.mono fun _ hh => by rw [phys, phys, hh]

theorem phys_cd (hg : ContDiffAt ℝ n g z) : ContDiffAt ℝ n (phys g) z :=
  ((contDiffAt_const.mul (contDiff_apply ℝ ℝ 0).contDiffAt).exp).smul hg

theorem phys_slice : Sliced (phys g z) ↔ Sliced (g z) := sliced_smul_iff (Real.exp_pos _)

theorem gauge_sub (S : Ein.Settings) (M : Mat 4 4) (dg) (b : V 4) :
    Ein.gauge (S - Ein.target b) M dg = Ein.gauge S M dg - b := by
  have hbg : Ein.background (S - Ein.target b) = Ein.background S := by
    funext; simp only [Ein.background, Prod.snd_sub, Ein.target, sub_zero]
  have hdm : Ein.damping (S - Ein.target b) M = Ein.damping S M := by
    simp [Ein.damping, Ein.target]
  simp only [Ein.gauge, Ein.gaugeBase, hbg, hdm, Prod.fst_sub]
  rw [sub_right_comm, add_sub_assoc]; rfl

namespace Burner

variable {v : Ground (Ten ℝ)}

theorem update_zero (hv : v.uncurry z = 0) (hs : Sliced (g z)) : update g v z = g z := by
  rw [update, hv, add_zero, Reduced.decode_encode_sliced hs]

theorem update_cd (hg : ContDiffAt ℝ n g z) (hs : Sliced (g z))
    (hv : ContDiffAt ℝ n v.uncurry z) : ContDiffAt ℝ n (update g v) z :=
  Reduced.decode_cd ((Reduced.encode_cd hg (Reduced.sliced_entry hs).ne').add hv)

theorem update_congr (h' : g =ᶠ[𝓝 z] h) : update g v =ᶠ[𝓝 z] update h v :=
  h'.mono fun _ hh => by rw [update, update, hh]

variable {b : Burner}

theorem retune_C (b : Burner) (g) : Ein.C (b.retune g) (phys g) = 0 := by
  funext z
  rw [Ein.C, retune, gauge_sub]
  exact sub_self _

theorem retune_congr (he : g =ᶠ[𝓝 z] h) : b.retune g =ᶠ[𝓝 z] b.retune h := by
  filter_upwards [(phys_congr he).eventually_nhds] with _ hy
  rw [retune, retune, Ein.C_congr .rfl hy]

theorem retune_cd (hS : ContDiffAt ℝ n b.setup.localS.uncurry z)
    (hg : ContDiffAt ℝ (n + 1) g z) (hs : Sliced (g z)) :
    ContDiffAt ℝ n (b.retune g) z :=
  hS.sub ((Ein.C_regular hS (phys_cd hg)
    (phys_slice.mpr hs).toLorentz.det_ne).prodMk contDiffAt_const)

theorem retune_vac [Ein.Reduction]
    (hS : ContDiffAt ℝ 1 b.setup.localS.uncurry z)
    (hg : ContDiffAt ℝ 2 g z) (hs : ∀ᶠ x in 𝓝 z, Sliced (g x))
    (hv : Vac g z) :
    Ein.FΛ 0 (b.retune g) (phys g) =ᶠ[𝓝 z] 0 := by
  have hS := retune_cd hS (by exact hg) hs.self_of_nhds
  rw [Ein.FΛ_zero]
  filter_upwards [hS.eventually (by simp), (phys_cd hg).eventually (by simp),
    hs.eventually_nhds, hv] with x h1 h2 h3 hv'
  exact (Ein.ricci_zero_iff h1 ⟨h2, h3.mono fun _ hs => (phys_slice.mpr hs).isSymm,
      (phys_slice.mpr h3.self_of_nhds).toLorentz.det_ne⟩
    (Eventually.of_forall (congrFun (retune_C b g)))).mp hv'

theorem work_deck (b : Burner) (hz : z ∈ b.side.work t) : b.deck ∈ 𝓝 z :=
  inter_mem
    (b.side.continuous_dist.continuousAt (Ici_mem_nhds (lt_of_lt_of_le (by norm_num) hz.2.1)))
    (continuous_R.continuousAt (Iic_mem_nhds (hz.2.2.trans_lt (by norm_num))))

/-! ### Feedback -/

variable {pad P : ℝ} {g₀ : Glass} {obstacle : Set (V 4)} {m : ℕ}

theorem Ready.conducts (h : b.Ready m g₀ obstacle P) : ∃ p, b.Conducts p :=
  h.timed.imp fun _ ht => ⟨ht.1, h.scene.span_pos, ht.2⟩

theorem ct : Continuous (fun z : V 4 => z 0) := continuous_apply 0

namespace Conducts

variable (d : b.Conducts pad)
include d

theorem out_gate {n : ℤ} (hz : z 0 ∈ first b.setup.span n) : z ∉ b.gate pad := by
  intro he
  have he' := he.1
  rw [mark, slabNo_first d.span hz] at he'
  linarith only [hz.2, he', d.pos]

theorem flickAt_zero (hz : z ∉ b.gate pad) (x : ℕ → ℝ) : b.flickAt x z = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have e : (b.setup.sendX i).uncurry z = 0 :=
    not_ne_iff.mp fun hn => hz (d.timed.sendX i _ _ hn)
  rw [e]
  exact smul_zero _

theorem closed_gate : IsClosed (b.gate pad) :=
  (Late.isClosed_gate d.span d.pos).preimage ct

theorem flick_zero (hz : z ∉ b.gate pad) (u) : (b.flick u).uncurry z = 0 := by
  rw [flick, Ground.uncurry_curry]
  exact d.flickAt_zero hz _

theorem pitch_late (g) (hz : 0 ≤ z 0) :
    b.pitch g =ᶠ[𝓝 z] b.retune g := by
  rcases hz.lt_or_eq with hz | hz
  · filter_upwards [ct.continuousAt.eventually (lt_mem_nhds hz)] with y hy
    rw [pitch, ite_eq_right (not_lt.mpr (le_of_lt hy)), sub_zero]
  have hout : z ∉ b.gate pad :=
    d.out_gate (n := 0) (by simp [first, ← hz, (half_pos d.span).le])
  filter_upwards [d.closed_gate.isOpen_compl.mem_nhds hout] with y hy
  simp [pitch, kick, d.flick_zero hy]

omit d in
private theorem delay (hz : z ∈ b.gate pad) {y} (hy : y ∈ window b.setup.span (b.mark z)) :
    y 0 + pad ≤ z 0 := by
  linarith only [hz.1, hy.1.2]

private theorem flick_congr {v' : Ground (Ten ℝ)}
    (he : ∀ y ∈ b.setup.sensors, y 0 + pad ≤ z 0 → v.uncurry y = v'.uncurry y) :
    (b.flick v).uncurry z = (b.flick v').uncurry z := by
  by_cases hz : z ∈ b.gate pad
  · rw [flick, flick, Ground.uncurry_curry, Ground.uncurry_curry]
    suffices b.setup.readX v (b.mark z) = b.setup.readX v' (b.mark z) by rw [this]
    exact funext fun i => sample_dot_congr
      (fun y hy hy' => he y (b.setup.recvX_subset i hy') (delay hz hy))
  · rw [d.flick_zero hz, d.flick_zero hz]

private theorem kick_congr
    (he : ∀ y ∈ b.setup.sensors, y 0 + pad ≤ z 0 → g y = h y) :
    b.kick g z = b.kick h z :=
  d.flick_congr fun y hy ht => by rw [Ground.uncurry_curry, Ground.uncurry_curry,
    Function.comp_apply, Function.comp_apply, he y hy ht]

theorem pitch_congr (he : g =ᶠ[𝓝 z] h)
    (hs : ∀ y ∈ b.setup.sensors, y 0 < 0 → g y = h y) :
    b.pitch g =ᶠ[𝓝 z] b.pitch h := by
  filter_upwards [retune_congr (b := b) he] with x hx
  rw [pitch, pitch, hx]
  split
  · rw [d.kick_congr (h := h)]
    intro y hy ht
    exact hs y hy (by linarith [d.pos])
  · rfl

end Conducts

/-- Identify any change of localS just in the target slot. -/
theorem retune_eq_of_C {S : V 4 → Ein.Settings}
    (hc : Ein.C S (phys g) z = 0)
    (hs : (S z).2 = (b.setup.localS.uncurry z).2) :
    b.retune g z = S z := by
  let v := (b.setup.localS.uncurry z).1 - (S z).1
  have e : b.setup.localS.uncurry z - Ein.target v = S z :=
    Prod.ext (sub_sub_cancel _ _) ((sub_zero _).trans hs.symm)
  unfold Ein.C at hc
  rw [← e, gauge_sub, sub_eq_zero] at hc
  unfold retune Ein.C
  rwa [hc]

theorem C_of_retune_eq {S : V 4 → Ein.Settings} (h : b.retune g z = S z) :
    Ein.C S (phys g) z = 0 := by
  unfold Ein.C
  rw [← h]
  exact congrFun (retune_C b g) z

theorem retune_snd : (b.retune g z).2 = (b.setup.localS.uncurry z).2 :=
  sub_zero _

variable {ι : Type} {l : Filter ι} {f : ι → Glass}

theorem tends_phys (h : TendsCAt n l f g z) :
    TendsCAt n l (phys ∘ f) (phys g) z :=
  (contDiffAt_const.mul (contDiff_apply ℝ ℝ 0).contDiffAt).exp.tendsCAt.smul h

theorem tends_retune (h : TendsCAt (n + 1) l f g z) (hs : Sliced (g z))
    (hl : ContDiffAt ℝ n b.setup.localS.uncurry z) :
    TendsCAt n l (b.retune ∘ f) (b.retune g) z := by
  have t := tends_phys h
  have ht : TendsCAt n l (fun i => grad (phys (f i))) (grad (phys g)) z :=
    .pi fun _ => (t.fderiv_right le_rfl).clm_apply tendsCAt_fixed
  have u := hl.tendsCAt.prodMk ((t.of_le le_self_add).prodMk ht)
  have hu := u.post (Ein.gauge_cd contDiffAt_fst (contDiffAt_snd.fst)
    (contDiffAt_snd.snd) (phys_slice.mpr hs).toLorentz.det_ne)
  exact hl.tendsCAt.sub (hu.prodMk tendsCAt_fixed)

end Burner

end
end

/-! ## Continuous dependence on finite cylinders

When no obstacle is needed, on every compact sub-slab the corrected
field is determined (in a retarded fashion, step gap `pad`) by the
vacuum and delayed pitch identities. In particular, although the
expansion inverse itself asks only for existence, use of that inverse
permits parameter families. We prove this using compactness, delay and
ordinary domain-of-dependence uniqueness, without requiring continuity
assertions off the chamber.
-/

noncomputable section
namespace Burner
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter EAlg Ha PDE
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {ι : Type} {l : Filter ι}

private theorem tends_sample {span : ℝ} {n : ℤ} (hs : 0 < span)
    {u : ι → Ground ℝ} {v : Ground ℝ}
    (ht : TendsCOn 0 l (fun i => (u i).uncurry) v.uncurry (window span n)) :
    Tendsto (fun i => sample span n (u i)) l (𝓝 (sample span n v)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let d := ε / span
  have hd : 0 < d := by unfold d; positivity
  have hv : sampleCont span n v :=
    fun z hz => (ht z hz).contDiffAt.continuousAt.continuousWithinAt
  have ev : ∀ᶠ i in l, ∀ z ∈ window span n, ContinuousAt (u i).uncurry z ∧
      dist ((u i).uncurry z) (v.uncurry z) < d := by
    refine isCompact_window.eventually_all fun z hz => ?_
    have t := (ht z hz).tendsto.dist ((ht z hz).contDiffAt.continuousAt.tendsto.comp tendsto_snd)
    rw [dist_self] at t
    filter_upwards [(ht z hz).eventually_contDiffAt le_rfl (by decide),
      t.eventually (gt_mem_nhds hd)] with p hp hd using ⟨hp.continuousAt, hd⟩
  filter_upwards [ev] with i hi
  rw [dist_eq_norm, ← sample_sub (fun z hz => (hi z hz).1.continuousWithinAt) hv]
  have hsmall : d * (span / 2) < ε := by
    rw [← mul_div_assoc, div_mul_cancel₀ _ hs.ne']; exact half_lt_self he
  refine (sample_bound hs ?_).trans_lt hsmall
  intro t ht x hx
  have h := (hi _ (tx_mem_window.mpr ⟨ht,hx⟩)).2.le
  rw [Ground.uncurry_tx, Ground.uncurry_tx, dist_eq_norm] at h
  exact h

variable {b : Burner} {z : V 4} {g g₀ : Glass} {P pad : ℝ} {m : ℕ}

private theorem tends_kick {obstacle : Set (V 4)} {u : ι → Glass}
    (d : b.Conducts pad) (q : b.Ready m g₀ obstacle P)
    (ht : ∀ y ∈ b.setup.sensors, y 0 + pad ≤ z 0 →
      TendsCAt 0 l u g y ∧ Sliced (g y)) :
    Tendsto (fun i => b.kick (u i) z) l (𝓝 (b.kick g z)) := by
  unfold kick
  by_cases hz : z ∈ b.gate pad
  swap
  · simp only [d.flick_zero hz]; exact tendsto_const_nhds
  simp only [flick, Ground.uncurry_curry, flickAt]
  refine tendsto_finsetSum _ fun k _ => Tendsto.smul ?_ tendsto_const_nhds
  refine tends_sample d.span fun y hy => ?_
  change TendsCAt 0 l
    (fun i y => (b.setup.recvX k).uncurry y ⬝ᵥ (Ground.curry _).uncurry y)
    (fun y => (b.setup.recvX k).uncurry y ⬝ᵥ (Ground.curry _).uncurry y) y
  simp only [Ground.uncurry_curry, Function.comp_apply]
  by_cases hi : y ∈ footprint (b.setup.recvX k)
  · obtain ⟨t, hs⟩ := ht y (b.setup.recvX_subset k hi) (Conducts.delay hz hy)
    have h := t.post (Reduced.encode_cd contDiffAt_id (Reduced.sliced_entry hs).ne')
    have hw := ((q.regular.recvX k).cd.of_le (show (0:ℕ∞ω) ≤ _ from zero_le)).contDiffAt
      (x := y)
    exact .sum fun _ _ => (hw.tendsCAt.apply _).mul (h.apply _)
  · have he := eventually_zero_of_notMem_footprint hy.2 hi
    refine (tendsCAt_fixed (c := 0)).congr ?_ ?_
    · filter_upwards [tendsto_snd.eventually he] with p hp
      rw [hp, Pi.zero_apply, zero_dotProduct]
    · filter_upwards [he] with x hx
      rw [hx, Pi.zero_apply, zero_dotProduct]

private theorem tends_pitch {u : ι → Glass}
    (d : b.Conducts pad) (q : b.Ready m g₀ ∅ P)
    (tz : TendsCAt 2 l u g z) (hs : Sliced (g z))
    (ht : ∀ y ∈ b.setup.sensors, y 0 + pad ≤ z 0 →
      TendsCAt 2 l u g y ∧ Sliced (g y)) :
    Tendsto (fun i => b.pitch (u i) z) l (𝓝 (b.pitch g z)) := by
  unfold pitch
  refine Tendsto.sub
    ((tends_retune (b := b) (n := 0) (tz.of_le (by decide)) hs
      ((q.regular.localS.cd.of_le zero_le).contDiffAt)).tendsto.comp
        (tendsto_id.prodMk tendsto_const_nhds)) ?_
  by_cases hz : z 0 < 0
  · simp only [ite_eq_left hz]
    exact tends_kick d q (fun _ hy h => (ht _ hy h).imp_left fun f => f.of_le (by decide))
  · simp only [ite_eq_right hz]
    exact tendsto_const_nhds

private theorem tends_vac {u : ι → Glass} [l.NeBot]
    (tz : TendsCAt 2 l u g z) (hs : Sliced (g z))
    (hv : ∀ᶠ i in l, Vac (u i) z) :
    Coord.ricci (phys g) z = 0 := by
  have e := (tends_phys tz).riemannUp (k := 0) (by decide)
    (phys_slice.mpr hs).toLorentz.det_ne
  have r : TendsCAt 0 l (fun i => Coord.ricci (phys (u i))) (Coord.ricci (phys g)) z :=
    .pi fun j => .pi fun v => .sum (s := Finset.univ) fun a _ => (((e.apply a).apply j).apply a).apply v
  refine tendsto_nhds_unique (r.tendsto.comp (tendsto_id.prodMk tendsto_const_nhds))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [hv] with i h using h.self_of_nhds.symm

/-! ### Chamber uniqueness with delayed gauge -/

/-- A good field `h` and a candidate `k`. They match early and at
the inflow collar. To compare, advance by a fraction of the delay;
assuming agreement at the sensors in the past, we get vacuum and
the same retune, hence the same reduced equation, where sliced.
The second field needn't even be sliced a priori; it comes from
taking a limit in the interior. -/
private structure Pair (b : Burner) (pad d B a : ℝ) (h k : Glass) : Prop where
  lag : 0 < pad
  collar : 0 < d
  locus : b.setup.sensors ⊆ {z | d < b.side.dist z ∧ R z ≤ 0.184}
  cd (z : V 4) : z ∈ b.side.work B → ContDiffAt ℝ 3 h z
  sliced (z : V 4) : z ∈ b.side.work B → Sliced (h z)
  stop (z : V 4) : z ∈ b.side.work B → R z = 0.19 → Rises (h z) (fderiv ℝ R z)
  wire : ContDiff ℝ 2 b.setup.localS.uncurry
  limit (z : V 4) : z ∈ interior (b.side.work B) → ContDiffAt ℝ 2 k z ∧ (k z).IsSymm
  invariant (z : V 4) : z ∈ interior (b.side.work B) → Sliced (k z) →
    (∀ y ∈ b.setup.sensors, y 0 + pad ≤ z 0 → h y = k y) →
    b.retune h z = b.retune k z ∧
      Coord.ricci (phys h) z = 0 ∧ Coord.ricci (phys k) z = 0
  early : ∀ z ∈ interior (b.side.work B),
    z 0 ≤ a ∨ b.side.dist z ≤ d → h =ᶠ[𝓝 z] k

variable {d B a c r : ℝ} {h k : Glass}

namespace Pair

private theorem inside {x : V 4}
    (t : x 0 < B) (inner : 0 < b.side.dist x) (outer : R x < 0.19) :
    x ∈ interior (b.side.work B) :=
  mem_interior_iff_mem_nhds.mpr <| inter_mem (ct.continuousAt (Iic_mem_nhds t))
    (inter_mem (b.side.continuous_dist.continuousAt (Ici_mem_nhds inner))
      (continuous_R.continuousAt (Iic_mem_nhds outer)))

private theorem limits {x : V 4} (hx : x ∈ interior (b.side.work B)) :
    x 0 < B ∧ R x < 0.19 := by
  let f (s : ℝ) := tx (x 0 + s) ((1+s) • sp x)
  have cf := (continuous_const (y := x 0) |>.add continuous_id').tx
    ((continuous_const (y := (1 : ℝ))).add continuous_id' |>.smul (continuous_const (y := sp x)))
  have ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), f s ∈ b.side.work B :=
    cf.continuousAt.continuousWithinAt (mem_interior_iff_mem_nhds.mp (by
      change f 0 ∈ _
      simpa only [f, add_zero, one_smul, tx_sp]))
  obtain ⟨s, hs, hs'⟩ := (ev.and (show ∀ᶠ s in _, 0 < s from self_mem_nhdsWithin)).exists
  refine ⟨(lt_add_of_pos_right _ hs').trans_le (by simpa [f] using hs.1), ?_⟩
  have H := hs.2.2
  rw [R, sp_tx, rad_smul, abs_of_pos (by positivity)] at H
  by_contra! hh
  have := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1+s)
  unfold R at this
  linarith only [this, H, hs']

variable (p : Pair b pad d B a h k)
include p

private theorem sensor (hx : z ∈ b.setup.sensors) (ht : z 0 < B) :
    z ∈ interior (b.side.work B) :=
  inside ht (p.collar.trans (p.locus hx).1)
    ((p.locus hx).2.trans_lt (by norm_num))

private theorem sliced_open :
    IsOpen (interior (b.side.work B) ∩ {z | Sliced (k z)}) := by
  refine isOpen_iff_mem_nhds.mpr fun z ⟨hz,hs⟩ => ?_
  filter_upwards [isOpen_interior.mem_nhds hz,
    (p.limit z hz).1.continuousAt.eventually (Sliced.eventually_symm hs)]
    with x hx hm using ⟨hx, hm (p.limit _ hx).2⟩

private theorem same_residual [Ein.Reduction]
    (hz : z ∈ interior (b.side.work B)) (hs : Sliced (k z))
    (e : ∀ y ∈ b.setup.sensors, y 0 + pad/2 ≤ z 0 → h y = k y) :
    Ein.FΛ 0 (b.retune h) (phys h) z = Ein.FΛ 0 (b.retune h) (phys k) z := by
  have hw := interior_subset hz
  have S := retune_cd (b := b) (n := 2) p.wire.contDiffAt (p.cd z hw) (p.sliced z hw)
  have H : ∀ᶠ x in 𝓝 z,
      Sliced (phys h x) ∧ Sliced (phys k x) ∧
      Ein.C (b.retune h) (phys k) x = 0 ∧
      Coord.ricci (phys h) x = 0 ∧ Coord.ricci (phys k) x = 0 := by
    filter_upwards [p.sliced_open.mem_nhds ⟨hz,hs⟩, ct.continuousAt
      (Iic_mem_nhds (lt_add_of_pos_right (z 0) (half_pos p.lag)))] with x hx ht
    change x 0 ≤ _ at ht
    obtain ⟨he,hh⟩ := p.invariant x hx.1 hx.2 (fun y hy hm =>
      e y hy (by linarith only [ht,hm]))
    exact ⟨phys_slice.mpr (p.sliced x (interior_subset hx.1)), phys_slice.mpr hx.2,
      C_of_retune_eq he.symm, hh⟩
  rw [Ein.FΛ_zero]
  have H0 := H.self_of_nhds
  exact ((Ein.ricci_zero_iff (S.of_le (by decide))
    ⟨phys_cd ((p.cd z hw).of_le (by decide)), H.mono (fun _ h => h.1.isSymm),
      H0.1.toLorentz.det_ne⟩ (.of_forall (congrFun (retune_C b h)))).mp H0.2.2.2.1).trans
    ((Ein.ricci_zero_iff (S.of_le (by decide))
      ⟨phys_cd (p.limit _ hz).1, H.mono (fun _ h => h.2.1.isSymm),
        H0.2.1.toLorentz.det_ne⟩ (H.mono fun _ h => h.2.2.1)).mp H0.2.2.2.2).symm

/-- Compare slightly inside the work set. By compactness the
stop condition still holds there. -/
private theorem stop_inner :
    ∀ᶠ r in 𝓝 (0.19 : ℝ), ∀ z ∈ b.side.work B ∩ {z | a ≤ z 0}, R z = r →
      Rises (h z) (fderiv ℝ R z) := by
  apply (compact_cap ..).eventually_all
  intro z hz
  by_cases hr : R z = 0.19
  · have hc := (cd_R (z := z) (by rw [hr]; norm_num)).continuousAt_fderiv (by decide)
    exact (tendsto_snd.eventually (((p.cd z hz.1).continuousAt.prodMk_nhds hc).eventually
      (open_rises (p.stop z hz.1 hr)))).mono fun _ h _ => h
  · rw [← nhds_prod_eq]
    exact ((isOpen_ne_fun (continuous_R.comp continuous_snd) continuous_fst).eventually_mem hr).mono
      fun _ h e => (h e).elim

end Pair

private def boxK (b : Burner) (d r a c : ℝ) :=
  {z | (a ≤ z 0 ∧ z 0 ≤ c) ∧ (d ≤ b.side.dist z ∧ R z ≤ r)}

private structure Clip (b : Burner) (pad d B : ℝ) (h k : Glass) (r a : ℝ) : Prop
    extends Pair b pad d B a h k where
  radius : r ∈ Ioo 0.184 0.19
  out (z : V 4) : z ∈ b.side.work B ∩ {z | a ≤ z 0} → R z = r →
    Rises (h z) (fderiv ℝ R z)

private theorem compact_boxK : IsCompact (boxK b d r a c) := by
  simpa only [boxK, mem_Icc, Set.ofPred_and, inter_assoc, inter_comm {z | d ≤ b.side.dist z}]
    using (compact_box a c r).inter_right
      (isClosed_le (continuous_const (y := d)) b.side.continuous_dist)

namespace Clip
variable (p : Clip b pad d B h k r a)
include p

private theorem sub (hc : c < B) (hz : z ∈ boxK b d r a c) :
    z ∈ interior (b.side.work B) :=
  Pair.inside (hz.1.2.trans_lt hc) (p.collar.trans_le hz.2.1) (hz.2.2.trans_lt p.radius.2)

private theorem step [Ein.Evolution] [Ein.Reduction]
    (hc : c < B) (hs : ∀ x ∈ boxK b d r a c, Sliced (k x))
    (he : ∀ y ∈ b.setup.sensors, y 0 + pad/2 ≤ c → h y = k y) :
    EqOn h k (boxK b d r a c) := by
  have hw : boxK b d r a c ⊆ b.side.work B :=
    fun _ hx => interior_subset (p.sub hc hx)
  let boundary := {z | z 0 ≤ a ∨ b.side.dist z ≤ d}
  have dep : Depends (phys h) (boxK b d r a c) boundary := by
    refine .forward compact_boxK (fun z hz => ?_)
    rcases le_or_gt (z 0) a with ha | ha; exact .inr (.inl ha)
    rcases le_or_gt (b.side.dist z) d with hd | hd; exact .inr (.inr hd)
    refine .inl (past_phys (.inter (.inter (.of_mem_nhds (ct.continuousAt (Ici_mem_nhds ha)))
      (past_time hz.1.2)) (.inter (.of_mem_nhds
        (b.side.continuous_dist.continuousAt (Ici_mem_nhds hd)))
        (past_surface continuous_R hz.2.2 (fun hr => ⟨diff_R ?_, ?_⟩)))))
    · rw [hr]; exact lt_trans (by norm_num) p.radius.1
    · exact p.out _ ⟨hw hz,hz.1.1⟩ hr
  intro z hz
  have eqn : EqOn (Ein.FΛ 0 (b.retune h) (phys h)) (Ein.FΛ 0 (b.retune h) (phys k))
      (boxK b d r a c) := fun _ hx =>
    p.same_residual (p.sub hc hx) (hs _ hx) (fun _ hy ht => he _ hy (ht.trans hx.1.2))
  refine smul_right_injective _ (Real.exp_pos _).ne' (Ein.Evolution.unique 0
    (fun _ hx => retune_cd p.wire.contDiffAt (p.cd _ (hw hx)) (p.sliced _ (hw hx)))
    (fun _ hx => phys_cd ((p.cd _ (hw hx)).of_le (by decide)))
    (fun _ hx => phys_cd (p.limit _ (p.sub hc hx)).1)
    (fun _ hx => phys_slice.mpr (p.sliced _ (hw hx))) (fun _ hx => phys_slice.mpr (hs _ hx))
    eqn dep ?_ z hz).1
  intro x hx
  have e := phys_congr (p.early x (p.sub hc hx.1) hx.2)
  exact ⟨e.eq_of_nhds, grad_congr e⟩

variable [Ein.Evolution] [Ein.Reduction]

private theorem on_box (hc : c < B) (hs : ∀ x ∈ boxK b d r a c, Sliced (k x)) :
    EqOn h k (boxK b d r a c) := by
  suffices ∀ n : ℕ, c ≤ a + n*(pad/2) → EqOn h k (boxK b d r a c) by
    obtain ⟨n,hn⟩ := exists_nat_gt ((c - a) / (pad/2))
    exact this n (sub_le_iff_le_add'.mp ((div_lt_iff₀ (half_pos p.lag)).mp hn).le)
  intro n
  induction n generalizing c with
  | zero =>
    rw [Nat.cast_zero, zero_mul, add_zero]
    exact fun ht _ hz => (p.early _ (p.sub hc hz) (.inl (hz.1.2.trans ht))).eq_of_nhds
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    intro h
    have le : c - pad/2 ≤ c := sub_le_self _ (half_pos p.lag).le
    have prev := ih (le.trans_lt hc) (fun x hx => hs x ⟨⟨hx.1.1,hx.1.2.trans le⟩,hx.2⟩)
      (sub_le_iff_le_add.mpr h)
    refine p.step hc hs fun y hy ht => ?_
    have ht' := le_sub_iff_add_le.mpr ht
    rcases le_total (y 0) a with hl|hl
    · exact (p.early _ (p.sensor hy (ht'.trans_lt (le.trans_lt hc))) (.inl hl)).eq_of_nhds
    · exact prev ⟨⟨hl,ht'⟩,(p.locus hy).1.le,(p.locus hy).2.trans p.radius.1.le⟩

/-- Rule out a first time of failed slicing. -/
private theorem eq_box (hc : c < B) : EqOn h k (boxK b d r a c) := by
  apply p.on_box hc
  by_contra! bad
  have hn : ((boxK b d r a c) \ (interior (b.side.work B) ∩ {z | Sliced (k z)})).Nonempty := by
    obtain ⟨x,hx,bad⟩ := bad
    exact ⟨x,hx,fun h => bad h.2⟩
  obtain ⟨z,⟨hz,bad⟩,min⟩ := (compact_boxK.diff p.sliced_open).exists_isMinOn hn ct.continuousOn
  have i := p.sub hc hz
  suffices h z = k z from bad ⟨i, show Sliced (k z) from this ▸ p.sliced z (interior_subset i)⟩
  rcases le_or_gt (z 0) a with ha | ha
  · exact (p.early z i (.inl ha)).eq_of_nhds
  have t : Tendsto (fun t => tx t (sp z)) (𝓝[<] z 0) (𝓝 z) := by
    simpa only [id_eq, tx_sp] using (continuous_id.tx
      (continuous_const (y := sp z))).continuousAt (x := z 0) |>.continuousWithinAt
        (s := Iio (z 0)) |>.tendsto
  refine tendsto_nhds_unique_of_eventuallyEq
    ((p.cd _ (interior_subset i)).continuousAt.tendsto.comp t)
    ((p.limit _ i).1.continuousAt.tendsto.comp t) ?_
  filter_upwards [Ioo_mem_nhdsLT ha] with s hs
  refine p.on_box (hs.2.trans (hz.1.2.trans_lt hc)) ?_ ?_
  · intro x hx
    by_contra H
    apply (hx.1.2.trans_lt hs.2).not_ge
    exact min ⟨⟨⟨hx.1.1,hx.1.2.trans (hs.2.le.trans hz.1.2)⟩,hx.2⟩,fun h => H h.2⟩
  · have hR : R (tx s (sp z)) = R z := by simp [R]
    have hd : b.side.dist (tx s (sp z)) = b.side.dist z := by
      cases b.side <;> simp [Side.dist, hR]
    dsimp only
    exact ⟨by rw [tx_zero]; exact ⟨hs.1.le,le_rfl⟩, by rw [hR,hd]; exact hz.2⟩

end Clip

private theorem Pair.unique [Ein.Evolution] [Ein.Reduction]
    (p : Pair b pad d B a h k) : EqOn h k (interior (b.side.work B)) := by
  intro z hz
  rcases le_total (z 0) a with ht|ht
  · exact (p.early z hz (.inl ht)).eq_of_nhds
  rcases le_total (b.side.dist z) d with hd|hd
  · exact (p.early z hz (.inr hd)).eq_of_nhds
  have ev : ∀ᶠ r in 𝓝[<] (0.19 : ℝ), Clip b pad d B h k r a := by
    filter_upwards [p.stop_inner.filter_mono nhdsWithin_le_nhds,
      Ioo_mem_nhdsLT (by norm_num : (0.184:ℝ) < 0.19)] with r hr hr' using ⟨p,hr',hr⟩
  obtain ⟨hz₁,hz₂⟩ := Pair.limits hz
  obtain ⟨r,hr,hr'⟩ := (ev.and (show ∀ᶠ r in _, r ∈ Ioo (R z) 0.19 from Ioo_mem_nhdsLT hz₂)).exists
  exact hr.eq_box hz₁ ⟨⟨ht,le_rfl⟩,hd,hr'.1.le⟩

private theorem vac {C lag σ δ : ℝ} {ρ : ℝ → ℝ}
    (hc : Corrected b.side m ∅ C lag ρ σ δ B a g h)
    (hz : z ∈ b.side.work B) : Vac h z :=
  hc.vac univ isClosed_univ
    (fun _ _ => ⟨notMem_empty _, PastStep.of_mem_nhds univ_mem⟩) z ⟨trivial,hz⟩

/-- Automatic continuity for families of controlled corrections
(no obstacles). Use Ascoli in the interior, then pass to the limit
in vacuum and pitch. For pitch one needs separated sensors where
slicing is likewise known, so do this under the hypothesis that
agreement is already established at earlier sensors (`invariant`). -/
public theorem continuous [Ein.Evolution] [Ein.Reduction]
    (hm : 3 ≤ m) (q : b.Ready m g₀ ∅ P) [TopologicalSpace ι]
    {C lag σ δ : ℝ} {ρ : ℝ → ℝ} {u v : ι → Glass} (hσ : σ ∈ Ioc 0 0.001)
    (g : ∀ i, Geometry b.side (input m) (u i))
    (c : ∀ i, Corrected b.side m ∅ C lag ρ σ δ B a (u i) (v i))
    (ctrl : ∀ i, b.Controlled B (u i) (v i)) (i : ι)
    (t : TendsCOn 3 (𝓝 i) u (u i) univ) :
    TendsCOn 2 (𝓝 i) v (v i) (interior (b.side.work B)) := by
  obtain ⟨pad,hp⟩ := q.conducts
  intro z hz
  refine .of_ultrafilter fun l hl => ?_
  have tu (x) : TendsCAt 2 l u (u i) x := ((t x trivial).of_le (by decide)).reindex (tendsto_id.mono_left hl)
  let k : Glass := (fun y => (↑l : Filter ι).limUnder (fun j => (v j - u j) y)) + u i
  have c3 j := (c j).close.lower hm
  have tv x (hx : x ∈ interior (b.side.work B)) : TendsCAt 2 l v k x := by
    have bd : ∀ᶠ p in (↑l : Filter ι) ×ˢ 𝓝 x, p.2 ∈ b.side.work B :=
      tendsto_snd.eventually (mem_interior_iff_mem_nhds.mp hx)
    have t0 := TendsCAt.ascoli (k := 2) (f := fun j => v j - u j) (bd.mono fun p hp =>
      ⟨(c3 _).contDiffAt _ hp,(c3 _).bound _ hp⟩)
    exact (t0.add (tu x)).congr (.of_forall fun _ => sub_add_cancel _ _) (.refl _ _)
  have tk x hx : Tendsto (fun j => v j x) l (𝓝 (k x)) :=
    (tv x hx).tendsto.comp (tendsto_id.prodMk tendsto_const_nhds)
  have hs j x hx := ((c j).sliced x hx).self_of_nhds
  have sl x (hx : x ∈ b.side.work B) := (g i).sliced x (Side.work_buffer hx)
  obtain ⟨a₀,ha₀⟩ := exists_lt (a - lag)
  suffices Pair b pad (σ/16) B a₀ (v i) k from
    (tv _ hz).congr (.of_forall fun _ => rfl)
       (this.unique.symm.eventuallyEq_of_mem (isOpen_interior.mem_nhds hz))
  have locus := fun y hy => q.locus (Or.inl (show y ∈ b.setup.sensors from hy))
  have bd : σ/16 < 0.004 := by linarith only [hσ.2]
  refine ⟨hp.pos, div_pos hσ.1 (by norm_num),
    fun _ hy => ⟨bd.trans_le (locus _ hy).1,(locus _ hy).2⟩,
    ?_, hs i, (ctrl i).stop, q.regular.localS.cd.of_le ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [← sub_add_cancel (v i) (u i)]
    exact ((c3 i).contDiffAt _ hx).add (t x trivial).contDiffAt
  · rw [WithTop.coe_natCast]; norm_cast; omega
  · exact fun x hx => ⟨(tv x hx).contDiffAt, isClosed_isSymm.mem_of_tendsto
      (tk x hx) (.of_forall fun j => (hs j x (interior_subset hx)).isSymm)⟩
  · intro x hx sk e
    have hw := interior_subset hx
    have ins y hy (ht : y 0 + pad ≤ x 0) : y ∈ interior (b.side.work B) :=
      Pair.inside ((le_add_of_nonneg_right hp.pos.le).trans_lt (ht.trans_lt (Pair.limits hx).1))
        ((by norm_num : (0:ℝ) < 0.004).trans_le (locus _ hy).1)
        ((locus _ hy).2.trans_lt (by norm_num))
    have eq : b.pitch k x = b.pitch (u i) x := by
      refine tendsto_nhds_unique_of_eventuallyEq
        (tends_pitch hp q (tv x hx) sk ?_) (tends_pitch hp q (tu x) (sl x hw) ?_)
        (.of_forall fun j => (ctrl j).pitch x hw)
      · exact fun y hy ht => ⟨tv y (ins _ hy ht), e _ hy ht ▸ hs i y
          (interior_subset (ins _ hy ht))⟩
      · exact fun y hy ht => ⟨tu y, sl y (interior_subset (ins _ hy ht))⟩
    rw [← (ctrl i).pitch x hw, pitch, pitch, hp.kick_congr e] at eq
    exact ⟨sub_left_inj.mp eq.symm, (vac (c i) hw).self_of_nhds,
      tends_vac (tv x hx) sk (.of_forall fun j => vac (c j) hw)⟩
  · intro x hx h
    have ev : ∀ᶠ y in 𝓝 x, y 0 < a - lag ∨ b.side.dist y < σ / 8 := by
      rcases h with h | h
      · exact (ct.continuousAt.eventually (gt_mem_nhds (h.trans_lt ha₀))).mono fun _ h => .inl h
      exact (b.side.continuous_dist.continuousAt.eventually (gt_mem_nhds
        (show b.side.dist x < σ / 8 by linarith only [h,hσ.1]))).mono fun _ h => .inr h
    filter_upwards [isOpen_interior.mem_nhds hx, ev] with y hy h
    have e (j) : v j y = u j y := h.elim ((c j).early _ (interior_subset hy))
      (fun hd => ((c j).collar _ (interior_subset hy) hd.le).eq_of_nhds)
    rw [e i]
    exact tendsto_nhds_unique_of_eventuallyEq
      ((tu y).tendsto.comp (tendsto_id.prodMk tendsto_const_nhds))
      (tk y hy) (.of_forall fun j => (e j).symm)

end Burner

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Roll
