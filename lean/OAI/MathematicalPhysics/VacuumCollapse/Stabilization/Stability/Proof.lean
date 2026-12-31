module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Stability.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.StabilityUnique
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Stability.Engine
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.EastBase
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.AlgebraSpectrum
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Rings
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Physics.Tube
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Stability

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Assembly of exterior nonlinear stability

This is the nonlinear solver around individual expanding periodic
solutions, used for both:

* existence on one period for all sufficiently small supported data,
  with control linear in the size of the data (IV.A: to define and
  expand the return on selected directions);
* global forward evolution with exponential decay on branches of index
  zero (IV.C: attraction).

The order is high, but the estimate is at the **same** energy order as
the data; it applies to genuine Sobolev inputs, not just smooth inputs.
In particular this is
attraction for the **reduced** evolution at fixed inflow. The propagation
of vacuum for compatible data is separate.

## Proof map

Compare IV, Ha (in particular Ha4) and “The equation and the stability
of its solutions”. We use the same mechanism — high-order linear decay
stable under small coefficient changes, feeding nonlinear control at
the top order. Here we implement the final nonlinear step a bit
differently: instead of closing an a priori estimate against the squared
size of the unknown and iterating windows, solve by freezing a special
secant operator, as in the inherited Reactor argument. On a stable branch
we can run this Picard graph argument uniformly even on arbitrarily
long finite windows.

* Input: a regular periodic background at an exterior station. Its
  `East.Base` data provide the spacetime regularity, strict delay
  pattern, clip margin, shop support geometry and high-frequency control
  used in the solver. We work with the whole spatial torus; evolving
  differences are supported on the expanding side. Times start at
  the seam, so no prehistory needed to compute the delayed terms.
* For arbitrarily long evolution we use in addition absence of past
  bounded linear modes (`Reactor.Stable`). We get it here
  (`frame_stable`) on index-zero branches: power decay on the finite
  slow block and negative cut on the rest imply vanishing of bounded
  past recurrence solutions at the low spectral analysis order; a
  fortiori this yields stability at our high energy order. The base data
  with this stability criterion give a Reactor `Rating`.
* `Engine` works with clipped residuals on global fields. The equation
  for a displacement is that the residual equals the background residual
  throughout the slab. Use the Reactor secant equation for it, with
  principal part at the displaced field and special choice of lower
  order terms. The Picard step freezes the displacement determining this
  delayed linear machine (no loss: the coefficients only need through
  one derivative of it). On a small closed ball, this always gives good
  machines; with rating, their linear estimates include exponential decay
  by Reactor persistence. Use these estimates and time boot as in Reactor,
  now on a Cauchy problem, to map back to the ball.
* Our compactum (`arena`) is on the whole line, keeping all the inherited
  estimates and compactness available; the solution of the linear step
  is only estimated on a slab. Compose the
  solve with this operator to actually give a self map. As in Reactor,
  prove closed graph and use Schauder. The fixed point inherits the
  linear estimates. We get strong continuity in time too (`Engine`,
  by approximation in frequency and short-window two-sided estimates).
* Here we choose the data small enough to unclip (even globally on the
  extension) and read the result on the slab as an ordinary solution for
  the intended exact residual. `Unique` proves uniqueness on any prefix
  for classical solutions: finite propagation with unchanged inflow,
  continuing the equality of delayed signals via strict lag. Thus we
  glue (here, `half_line`) to an actual global forward solution. No
  compactness passage there, no weakening of the estimates.
-/

set_option autoImplicit false

noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Filter
open scoped Topology

/-!
## Past vanishing criterion

If a frame captures all slow modes (at a nonpositive rate), but even on
its finite-dimensional coordinates positive powers decay, there are no
past bounded orbits except zero.
-/

open SmoothBranching.Green in
theorem past_zero {E : Type} [AddCommGroup E] [Module ℝ E]
    {p : Gauge E} {A : Module.End ℝ E} {r : ℝ} (hp : p.Valid) (hr : r ≤ 0)
    {d : ℕ} {f : Frame E d} (h : Frames p A r f)
    (hb : (p.op Gauge.ofNorm).mem f.get)
    {N : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} (he : ∀ y, f.action y = N y)
    (decay : ∃ γ, γ < 0 ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖N ^ n‖ ≤ C * Real.exp (γ * n)) :
    Past p A 0 = ⊥ := by
  refine bot_unique fun v hv => ?_
  obtain ⟨x, ⟨M,hx⟩, hom, rfl⟩ := (mem_past hp).mp hv
  obtain ⟨γ,hγ,C,hC,bd⟩ := decay
  obtain ⟨B,hB⟩ := hb
  suffices f.get (x 0) = 0 by
    rw [← h.emb_get (past_anti hp hr hv), this, map_zero]
    exact Submodule.zero_mem _
  have iterate (y) (n : ℕ) : f.emb ((N ^ n) y) = (A ^ n) (f.emb y) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ']
      change f.emb (N _) = A _
      rw [← he, h.action]
      exact congrArg A ih
  have tend : Tendsto (fun n : ℕ => C * Real.exp (γ * n) * (B*M)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, zero_mul] using
      ((Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg hγ)
        ).const_mul C).mul_const (B*M)
  refine norm_le_zero_iff.mp (ge_of_tendsto' tend fun n => ?_)
  have neg := neg_nonpos.mpr (Int.natCast_nonneg n)
  have mem : x (-n) ∈ Past p A 0 := by
    refine (mem_past hp).mpr ⟨fun i => x (i + -n), ⟨M,hx.1, fun i hi => ?_⟩, ?_, by simp⟩
    · simpa only [weight, mul_zero] using hx.2 _ (add_nonpos hi neg)
    · exact homogeneous_iff.mpr (fun i => by rw [add_right_comm i, homogeneous_iff.mp hom])
  have eq : x 0 = f.emb ((N ^ n) (f.get (x (-n)))) := by
    rw [iterate, h.emb_get (past_anti hp hr mem), ← forward hom, neg_add_cancel]
  rw [eq, h.left]
  refine ((N ^ n).le_opNorm _).trans (mul_le_mul (bd n) ?_ (norm_nonneg _)
    (mul_nonneg hC.le (Real.exp_pos _).le))
  exact hB.2 (by simpa [weight] using hx.2 _ neg)

open Set Stabilization.Public SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ha Stabilization.Branching.Ha
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground G

/-!
## Compatible prefixes

Pass from uniform finite slabs of evolution to the whole half-line. By classical
uniqueness the slabs match exactly. At negative times use the extension coming
with the first slab; away from the seam use progressively later slabs.
The equation respects agreement on any aligned initial interval.
-/

section Patching

variable {s : Setup} {u : U} {p : Phase G} {j : ℕ} {B : ℝ → ℝ}

/-- Evolution with a fixed bound profile. -/
def Tracks (s : Setup) (u : U) (p : Phase G) (j : ℕ)
    (B : ℝ → ℝ) (T : Set ℝ) (w : U) : Prop :=
  NLSol s u T w ∧ w.Class 3 T ∧ w.pair 0 = p ∧
    ∀ t ∈ T, Phase.gauge j (w.pair t) (B t) ∧
      (Phase.gauge j).Tendsto w.pair (𝓝[T] t) (w.pair t)

theorem half_line (hs : Shape (1+1) (s.expand 0)) (hu : u.Class 2 univ)
    (unique : NLUnique s u)
    (ex : ∀ b ≥ 1, ∃ v, Tracks s u p j B (Icc 0 b) v) :
    ∃ w, Tracks s u p j B (Ici 0) w := by
  let V := {b : ℝ // 1 ≤ b}
  choose v hv using (fun b : V => ex b.1 b.2)
  let m (t : ℝ) : V := ⟨max t 1, le_max_right ..⟩
  let w : U := fun t => v (m t) t
  have pos (b : V) : 0 < b.1 := zero_lt_one.trans_le b.2
  have prefix_eq (b : V) : EqOn w (v b) (Icc 0 b.1) := by
    intro t ht
    refine unique _ (pos (m t)) _ _ (hv (m t)).1
      ((hv b).1.mono (Icc_subset_Icc_right (max_le ht.2 b.2)))
      ((hv (m t)).2.2.1.trans (hv b).2.2.1.symm) ⟨ht.1, le_max_left ..⟩
  have longer (t : ℝ) : ∃ b : V, t < b.1 :=
    ⟨m (t+1), (lt_add_one _).trans_le (le_max_left ..)⟩
  have germ (t : ℝ) :
      ∃ b : V, t < b.1 ∧ w =ᶠ[𝓝 t] v b := by
    rcases lt_or_ge t 1 with h|h
    · refine ⟨⟨1, le_rfl⟩, h, ?_⟩
      filter_upwards [ge_mem_nhds h] with z hz
      exact congrArg (fun b => v b z) (Subtype.ext (max_eq_right hz))
    obtain ⟨b,hb⟩ := longer t
    exact ⟨b, hb, mem_of_superset (Icc_mem_nhds (zero_lt_one.trans_le h) hb) (prefix_eq b)⟩
  have smooth : w.Class 3 (Ici 0) := by
    intro t ht x
    obtain ⟨b,hb,e⟩ := germ t
    refine ((hv b).2.1 t ⟨ht,hb.le⟩ x).congr_of_eventuallyEq ?_
    have ct : Tendsto (fun z => z 0) (𝓝 (tx t x)) (𝓝 t) := by
      simpa using (continuous_apply 0).tendsto (tx t x)
    filter_upwards [ct.eventually e] with z hz
    exact congrFun hz (sp z)
  have pair_eq (b : V) : EqOn w.pair (v b).pair (Icc 0 b.1) := by
    intro t
    exact ((smooth.of_le (by decide)).mono Icc_subset_Ici_self).pair_congr
      ((hv b).2.1.of_le (by decide)) (Span.Icc (pos b)) (prefix_eq b)
  refine ⟨w, ⟨smooth.of_le (by decide), ?_, ?_, ?_, ?_⟩, smooth, ?_, ?_⟩
  · exact fun t ht => (hv (m t)).1.per t ⟨ht,le_max_left ..⟩
  · exact fun t ht => (hv (m t)).1.blank t ⟨ht,le_max_left ..⟩
  · exact fun t ht => (hv (m t)).1.good t ⟨ht,le_max_left ..⟩
  · intro t ht
    let b := m t
    have cu := hu.mono (subset_univ (Icc 0 b.1))
    have eq := residual_congr hs (pos b)
      (cu.add ((smooth.of_le (by decide)).mono Icc_subset_Ici_self))
      (cu.add (hv b).1.smooth) (fun _ h => congrArg (_ + ·) (prefix_eq b h))
    have mem : t ∈ Icc 0 b.1 := ⟨ht,le_max_left ..⟩
    rw [eq mem]
    exact (hv b).1.solves _ mem
  · exact (pair_eq _ (left_mem_Icc.mpr (pos (m 0)).le)).trans (hv _).2.2.1
  · intro t ht
    obtain ⟨b,hb⟩ := longer t
    have mem : t ∈ Icc 0 b.1 := ⟨ht,hb.le⟩
    obtain ⟨bound, ct⟩ := (hv b).2.2.2 _ mem
    rw [pair_eq b mem]
    refine ⟨bound, fun ε hε => ?_⟩
    obtain ⟨J,hJ,h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (ct ε hε)
    filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hJ,
      mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hb)] with z hz hzJ hz'
    have m : z ∈ Icc 0 b.1 := ⟨hz,hz'⟩
    rw [pair_eq b m]
    exact h ⟨hzJ,m⟩

end Patching

/-! ## Exterior -/

open Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor Stabilization.East SmoothBranching.Micro Stabilization.Branching.Micro
open scoped Stabilization.Branching.FastGround

variable {θ : Turf} {γ k : ℕ} {P : ℝ} {s : Setup} {u w : U} {p : Phase G}
variable {b A C α : ℝ}

private lemma as_pitch {j : ℕ} (lo : 500060 ≤ j) (hi : j+40 ≤ k) :
    ∃ m ≤ k, Reactor.Top m ∧ pitch m = j := ⟨j+40, hi, by omega, Nat.add_sub_cancel ..⟩

variable [East.BaseAPI]

lemma state_blank [StateAPI] (h : East.Base θ γ P k s u) {j : ℝ} (lo : 20 ≤ j)
    (h₁ : EqOn p.1 0 DE.blank) (h₂ : EqOn p.2 0 DE.blank) (hp : Phase.gauge j p A) :
    shop.state j 0 p A :=
  have mem : (Phase.gauge j).mem p := ⟨_,hp⟩
  have per := phaseCP_of_mem mem
  ⟨fits_of_safe h.hub.equipped.good rfl lo mem ((Physics.safe_e per.1.2 0 0.196).mpr h₁)
    ((Physics.safe_e per.2.2 0 0.196).mpr h₂), hp⟩

lemma base_shape (h : East.Base θ γ P k s u) : Shape (1+1) (s.expand 0) :=
  shape_le h.hub.shape ((by decide : 2 ≤ 600000).trans h.low)

lemma base_cd (h : East.Base θ γ P k s u) : u.Class 2 univ :=
  let ⟨_,iso⟩ := h.hub.iso
  Iso_class (Iso_of_le iso (le_trans (by decide) h.low)) isOpen_univ

variable [ClipAPI]

lemma ready_small (h : East.Base θ γ P k s u) (n : ℕ) :
    ∃ ε > (0 : ℝ), ∀ {w : U} {r}, Iso n univ w r → w.Per univ → r < ε →
      Ready γ univ (u+w) := by
  have comp : IsCompact cube := isCompact_closedBall _ _
  have ct : Continuous u.uncurry := continuous_iff_continuousAt.mpr fun _ =>
    ((base_cd h).at trivial).continuousAt
  obtain ⟨ε, hε, test⟩ := ClipAPI.ready_open comp ct (zero_lt_one.trans_le h.one) h.hub.period.u
    (fun t x _ => h.ready t x trivial)
  refine ⟨ε, hε, fun {w _} hw per hr t x _ => ?_⟩
  obtain ⟨m,hm⟩ := exists_grid_cube x
  have up : TPer (u t) := h.hub.per _ trivial
  have wp := per t trivial
  rw [Pi.add_apply, Pi.add_apply, ← up x m, ← wp x m]
  refine test (u+w) ?_ t _ hm
  intro t x _
  rw [Pi.add_apply, Pi.add_apply, add_sub_cancel_left]
  exact (Iso_eval hw trivial x).trans_lt hr

omit [East.BaseAPI] in
lemma unclip {x : U} (hx : Ready γ univ x) :
    (clip γ).eval (s.expand 0) x = (s.expand 0).F x :=
  funext fun t => funext fun y =>
    (ClipAPI.match_ready hx (fun _ _ => trivial)).eval (hx t y trivial)

omit [East.BaseAPI] in
lemma slab (h : East.Base θ γ P k s u) {m : ℕ} (hm : Reactor.Top m)
    (o : Output γ m (cell s u) b p A C α w) (hw : Ready γ univ (u+w)) :
    Slab γ (pitch m) s u (Icc 0 b) w (C*A) := by
  have eq : EqOn ((s.expand 0).F (u+w)) ((s.expand 0).F u) (Icc 0 b) := by
    rw [← unclip hw, ← unclip h.ready]
    exact o.equation
  refine ⟨Iso_of_le o.iso (by unfold pitch order; omega), o.fits, o.wave, o.per, hw, eq,
    fun vac => ⟨?_, fun t _ => o.per t trivial, ?_, ?_, ?_⟩⟩
  · exact (Iso_class (Iso_of_le o.iso
      ((by decide : 2+1 ≤ 6).trans (depth hm).six)) isOpen_univ).mono (subset_univ _)
  · exact fun t _ _ hx => (o.fits t trivial).1.2 _ (Physics.blank_subset_ball hx)
  · exact fun t _ y _ => ClipAPI.safe_good (hw t y trivial)
  · intro t ht y hy
    rw [eq ht]; exact vac _ _ (Physics.disk_e_eq.subset hy)

-- Spectral input

lemma frame_stable [LabelAPI] [Return.API] [RunAPI] [StabilityAPI]
    {β : ℝ} {d : ℕ} {R : East.Reader d}
    (h : East.Frame θ γ P k s u β R) (hb : β < 0)
    (idx : ReturnIndex 0 ((East.ret γ P β s u).action R)) {j : ℕ} (lo : 32 ≤ j) :
    Reactor.Stable γ (cell s u) j := by
  have base := h.toStable.toBase
  let y := East.ret γ P β s u
  have held : y.Frozen Machine.threshold :=
    base.frozen h.rate le_rfl (le_trans (by norm_num [Machine.threshold])
      (show (600000 : ℝ) ≤ k by exact_mod_cast base.low))
  have ff := (held.spectral.atGap h.gap).frame h.reads
  obtain ⟨_,bd⟩ := ff.bound
  have vanished := past_zero Shop.state_valid
    (mul_nonpos_of_nonpos_of_nonneg hb.le (zero_le_one.trans base.one))
    ff.frames ⟨_,bd.get⟩ ff.auto idx.power_decay
  have post := held.toBase.post
  have no : y.m.NoTrail y.c 32 0 := by
    refine (post.zero_iff (by norm_num) (by norm_num [Machine.threshold])).mp ?_
    unfold Machine.Zero
    rw [zero_mul]
    exact vanished
  have ready : (machine γ (cell s u)).Ready East.shop Machine.threshold univ := post.ready
  have st : Reactor.Stable γ (cell s u) 32 :=
    (stable_iff ready).mpr (by norm_num; exact no)
  exact fun w hw => st w (Wave_mem_of_le hw (Nat.cast_le.mpr lo))

variable [RegAPI] [Wiring.API] [MoserAPI] [LabelAPI]
variable [RunAPI] [GridAPI] [StabilityAPI] [BenchLAS] [ParaPhysAPI] [TorBoxAPI] [BoxAPI]
variable [StateAPI] [ParaExtraAPI]
variable [WaveGenAPI] [PhaseAPI] [BasicTorAPI] [WaveWPAPI] [DelayAPI] [Seeley.Theory]

lemma slabs (h : East.Base θ γ P k s u) {m : ℕ} (hm : Reactor.Top m) (hi : m ≤ k) :
    ∃ δ > (0 : ℝ), ∃ C > 0, ∃ α > 0,
      ∀ b ≥ 1, (b ≤ P ∨ Reactor.Stable γ (cell s u) (pitch m)) →
      ∀ {p : Phase G} {A}, shop.state (pitch m) 0 p A → A < δ →
        ∃ w, Slab γ (pitch m) s u (Icc 0 b) w (C*A) ∧
          Output γ m (cell s u) b p A C α w := by
  have hub := h.hub.down hi
  obtain ⟨ε,hε,C,hC,α,hα,go⟩ := engine hm hub rfl (fun _ => rfl)
  obtain ⟨r,hr,safe⟩ := ready_small h (order m)
  refine ⟨min ε (r/C), lt_min hε (div_pos hr hC), C,hC, α,hα,
    fun b hb ok p A hp ha => ?_⟩
  obtain ⟨ha,ha'⟩ := lt_min_iff.mp ha
  have cold := h.cold (j := pitch m) (by have := hm.plus; omega)
    ((Nat.sub_le _ _).trans hi)
  obtain ⟨w,o⟩ := go b hb (ok.imp_right fun st => ⟨hm,hub,cold,st⟩) ha hp
  exact ⟨w, slab h hm o (safe o.iso o.per ((lt_div_iff₀' hC).mp ha')), o⟩

variable [PDE.FinitePropagation] [Return.API]

public theorem provider : API where
  unique h := unique (base_shape h) (base_cd h)
  finite h _ lo hi := by
    obtain ⟨m,high,hm,rfl⟩ := as_pitch lo hi
    obtain ⟨δ,hδ,C,hC,_,_,go⟩ := slabs h hm high
    exact ⟨δ, hδ, C, hC, fun _ _ hp ha =>
      (go _ h.one (.inl le_rfl) hp ha).imp fun _ r => ⟨r.1,r.2.data⟩⟩
  attracts h vac _ lo hi st := by
    obtain ⟨m,high,hm,rfl⟩ := as_pitch lo hi
    have un := unique (base_shape h) (base_cd h)
    obtain ⟨δ,hδ,C,hC,α,hα,go⟩ := slabs h hm high
    refine ⟨un, δ,hδ,C,hC,α,hα, fun p A ha h₁ h₂ hp =>
      half_line (base_shape h) (base_cd h) un (p := p) (j := pitch m)
        (B := fun t => C * Real.exp (-α * t) * A) (fun b hb => ?_)⟩
    obtain ⟨w,sl,o⟩ := go b hb (.inr st) (state_blank h hm.high20 h₁ h₂ hp) ha
    refine ⟨w, sl.nl vac, ?_, o.data, fun t ht => ⟨o.decays t ht, o.ct t ht⟩⟩
    exact (Iso_class (Iso_of_le o.iso
      ((by decide : 3+1 ≤ 6).trans (depth hm).six)) isOpen_univ).mono (subset_univ _)
  frame_stable h hb idx _ lo := frame_stable h hb idx lo

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Stability.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Stability
