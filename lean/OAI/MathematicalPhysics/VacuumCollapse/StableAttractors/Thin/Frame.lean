module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Host
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.QSecant
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyLinearDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportHighDomain
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EO
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.X.CalcXTime
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Harbor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyBridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDomain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Phys
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportWeak
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Compare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRCylinderExtension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyPath
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveEvolutionState
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierClip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobRCover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.JetBound.EnergyJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.JetBound.JetPds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Thin

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Set Filter
open scoped ContDiff Topology

open scoped EO

/-!
# Thin-domain periodic problem

Here:
* specify the problem (ending at `Return`),
* functional analysis of seams, in particular the thin-region Poincaré principle:
  projected data vanishing on the old region are small after lowering the level,
* seam periodicization tool,
* fixed point argument including uniqueness on both domains,
* proof of return assuming three finite-time facts:
  Safe (regularity), Launch (Cauchy near-template), Beats (high-frequency
  damping), proved in Flight, which concludes with `Scheme.solve`.

The contraction is for passage through n whole periods, the return time
being dictated by high-frequency gain. To recover actual periodicity:
at the fixed point, the solution's trace one period forward gives a
second fixed point, so equal. We need that this argument stays within
the ball of the contraction. We use two radii: the small ball for
existence, the larger for recentering and uniqueness.

The fixed point is in **projected** data. The solution may not return
globally; it returns on the outer domain D. Both D and inner domain W
are barriers in the simple geometric sense (`Pack.Fence`) as needed
to invoke uniqueness: W for the template; D for any solution known
to agree with the template on W. `Walk.wedge`, `Walk.compare`. We are
not using quantitative wave estimates directly on these domains; instead, run
each Cauchy problem on the torus and then project at the endpoint.
`Beats` is the quantitative return estimate for projected
differences, based on high-frequency propagation and thinness.

In this file and other Thin files:
* full solution `u`,
* correction `u-p.G`,
* `traceAt u` its (full solution's) Cauchy data encoded as a Wave State,
* `p.diff u` trace difference before projecting,
* `p.out u` after projecting.

Internal module; users import Fill.
-/

open Wave

variable {ι : Type}

abbrev Field (ι : Type) := X 4 → ι → ℝ

/-- Periodic spatially. -/
def Rolls {E : Type} (f : X 4 → E) : Prop := ∀ t, Torus.Per (slice f t)

structure Both {E : Type} (L : ℝ) (f : X 4 → E) : Prop where
  time : Cyl.Periodic f L
  space : Rolls f

def param (Q : QEq ι) (x : X 4) : QSym ι Unit := Q.rebase (fun _ => x)

/-- Outer and inner sets for the wave periodic solve. -/
structure Region where
  carrier : Set (X 4)
  aperture : ℝ

namespace Region

def slice (D : Region) (t : ℝ) := X.cons t ⁻¹' D.carrier
def base (D : Region) := D.slice 0
def cover (D : Region) := Aug.sliceCover D.carrier D.aperture
def proj (D : Region) : State ι → State ι := Boundary.out.proj D.cover D.base

structure Valid (D : Region) : Prop where
  closed : IsClosed D.carrier
  tube : D.carrier ⊆ Cyl.tube 1
  pos : 0 < D.aperture
  one : D.aperture ≤ 1
  cones : Aug.HCones D.carrier D.aperture

def Echo (D : Region) (L : ℝ) := Cyl.Periodic (fun x => x ∈ D.carrier) L

end Region

def resid [Fintype ι] (Q : QEq ι) (u : Field ι) := pds [0, 0] u - Q.acc u

/-- Standard parameters: seam return after n periods of length L, at
regularity m, with quasilinear wave residual given by Q and limiting
template B in the admissible set V. -/
structure Frame (ι : Type) [Fintype ι] where
  m : ℕ
  n : ℕ
  L : ℝ
  Q : QEq ι
  V : Set (ι → ℝ)
  B : Field ι
  size : 120 ≤ m
  count : 2 ≤ n
  len : 0 < L
  openV : IsOpen V
  repeatQ : Both L (param Q)
  reg : ∀ x, ∀ y ∈ V, Q.Reg (m+10) x y
  good : ∀ x, ∀ y ∈ V, (Q.wp (x, y)).Good
  repeatB : Both L B
  smooth : COn (m+5) B univ
  inV : ∀ x, B x ∈ V

variable [Fintype ι]

namespace Frame

variable (F : Frame ι)

def op := F.Q.linear F.B
def T := F.n * F.L
def J := Icc 0 (F.T + F.L)

/-- The two high-frequency levels. -/
def Level (j : ℕ) := j = F.m ∨ j = F.m - 1

end Frame

/-- Varying parameters: outer and inner regions, template G,
force perturbation z, and radii δ ≪ σ ≪ τ ≪ υ (force cost,
small ball, large ball, final output). -/
structure Pack (ι : Type) where
  D : Region
  W : Region
  G : Field ι
  z : Field ι
  δ : ℝ
  σ : ℝ
  τ : ℝ
  υ : ℝ

namespace Pack

def target (p : Pack ι) (F : Frame ι) := resid F.Q p.G + p.z

def Fence (F : Frame ι) (R : Region) (u : Field ι) (x : X 4) : Prop :=
  Aug.Barrier R.carrier (F.Q.wp (x, u x)).metric x

structure Valid (p : Pack ι) (F : Frame ι) : Prop where
  outer : p.D.Valid
  inner : p.W.Valid
  echo : p.D.Echo F.L
  echoW : p.W.Echo F.L
  sub : p.W.carrier ⊆ p.D.carrier
  repeatG : Both F.L p.G
  repeatZ : Both F.L p.z
  smooth : COn (F.m+5) p.G univ
  force : ∀ x, JetBound F.m p.z x p.δ
  zero : EqOn p.z 0 p.W.carrier
  base : ∀ x ∈ frontier p.W.carrier, Fence F p.W p.G x
  guard : ∀ x ∈ frontier p.D.carrier, ∀ u : Field ι,
    (∀ y, y 0 = x 0 → JetBound (F.m-3) (u - p.G) y p.υ) →
    (∀ y ∈ p.W.carrier, y 0 = x 0 → u y = p.G y) →
    Fence F p.D u x
  force_pos : 0 < p.δ
  force_le : p.δ ≤ p.σ
  small_le : p.σ ≤ p.τ
  large_le : p.τ ≤ p.υ

end Pack

/-- External thinness conditions. `close` does not quantify
how thin; eventually we overspill in the thickness. -/
structure Scheme (F : Frame ι) (p : ℋ (Pack ι)) : Prop where
  valid : Ev (p.Valid F)
  cv : ∀ (x : ℋ (X 4)) (y : X 4), Cv x y → CvJet (F.m+5) p.G x F.B y
  close : ∀ ε : ℝ, 0 < ε → Ev (∀ x ∈ p.D.base, ∃ y ∈ p.W.base, ‖x-y‖ ≤ ε)
  fixed : ∃ a, Ev (p.D.aperture = a)

  little : ∀ C : ℝ, Ev (C*p.δ ≤ p.σ)
  between : ∀ C : ℝ, Ev (C*p.σ ≤ p.τ)
  spare : ∀ C : ℝ, Ev (C*p.τ ≤ p.υ)
  tiny : Cv p.υ 0

/-- Price tiny vs. projection cost at both levels. -/
def Red [DecidableEq ι] (F : Frame ι) (p : ℋ (Pack ι)) : Prop :=
  ∀ j, F.Level j →
    ∃ c > 0, Ev ((Y ι).Op j (Y ι) j p.D.proj c) ∧
      (∀ z : Ray.Phase 3, z.2 ≠ 0 →
        (traj F.op.prin true 0 F.T z).1 ∈ HF.cluster p.D.base →
        HF.gain F.op j 0 F.T z ≤ (1/4) / c)

/-- Periodic solve output (correction). Existence from Scheme + Red is
the aim of the next few modules. -/
structure Return (F : Frame ι) (p : Pack ι) (w : Field ι) : Prop where
  size : ∀ x, JetBound (F.m-3) w x p.υ
  periodic : Cyl.Periodic w F.L
  zero : EqOn w 0 p.W.carrier
  solves : EqOn (resid F.Q (p.G + w)) (p.target F) p.D.carrier

/-! ## Projection facts -/

namespace Region.Valid

variable {D : Region} (h : D.Valid)
include h

lemma dense : D.base ⊆ closure (interior D.base) := by
  change (X.cons 0 ⁻¹' D.carrier) ⊆ closure (interior (X.cons 0 ⁻¹' D.carrier))
  rw [(h.cones.lip_slice h.pos 0).closure_interior]
  exact subset_closure

lemma cover : D.cover.Valid D.base :=
  h.cones.sliceCover_valid h.pos h.one h.tube 0

lemma proj : (Y ι).IsProj D.proj := Boundary.isProj ι .out h.cover

variable {s : ℝ} {x y : State ι}

lemma eq_iff (hx : (Y ι).Reg x) (hy : (Y ι).Reg y) :
    D.proj x = D.proj y ↔ x.EqIn y D.base :=
  Boundary.out_eq_iff h.cover hx hy

lemma has (hx : (Y ι).Has s x) : (Y ι).Has s (D.proj x) := by
  obtain ⟨_, op⟩ := h.proj (ι := ι) |>.bounded s
  exact op.has hx

lemma zero : D.proj (ι := ι) 0 = 0 := by
  obtain ⟨_, op⟩ := h.proj (ι := ι) |>.bounded 0
  exact op.zero

lemma sub (hx : (Y ι).Has s x) (hy : (Y ι).Has s y) :
    D.proj (x-y) = D.proj x - D.proj y := by
  obtain ⟨_, op⟩ := h.proj (ι := ι) |>.bounded s
  exact op.sub hx hy

lemma scale (hx : (Y ι).Has s x) (c : ℂ) :
    D.proj (c • x) = c • D.proj x := by
  obtain ⟨_, op⟩ := h.proj (ι := ι) |>.bounded s
  exact op.smul c hx

lemma smaller {W : Region} (hw : W.Valid) (sub : W.carrier ⊆ D.carrier)
    (hx : (Y ι).Has s x) : W.proj (D.proj x) = W.proj x := by
  have sub' : W.base ⊆ D.base := fun _ hz => sub hz
  apply (hw.eq_iff (h.has hx).reg hx.reg).mpr
  have e := Boundary.eqIn_out h.cover hx.reg
  exact ⟨fun i => (e.1 i).mono sub', fun i => (e.2 i).mono sub'⟩

end Region.Valid

lemma price (ι : Type) [Fintype ι] (a s : ℝ) :
    ∃ C > 0, ∀ D : Region, D.Valid → D.aperture = a → (Y ι).Op s (Y ι) s D.proj C := by
  obtain ⟨n, M, hm, h⟩ := Boundary.op_proj ι s
  obtain ⟨N, _, H⟩ := Aug.sliceCover_cost n
  refine ⟨max 1 (M * (N * a⁻¹ ^ 5) ^ n), lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  rintro D hd rfl
  have hcost : D.cover.cost n ≤ N * D.aperture⁻¹ ^ 5 := H _ _ hd.pos hd.one
  refine (h .out hd.cover).mono (le_trans ?_ (le_max_right ..))
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (D.cover.one_le_cost n)) hcost n) hm.le

variable {F : Frame ι}

lemma Scheme.op {p : ℋ (Pack ι)} (h : Scheme F p) (s : ℝ) :
    ∃ C > 0, Ev ((Y ι).Op s (Y ι) s p.D.proj C) := by
  obtain ⟨a, ha⟩ := h.fixed
  obtain ⟨C, hC, H⟩ := price ι a s
  refine ⟨C, hC, ?_⟩
  evt [h.valid, ha] with h ha
  exact H _ h.outer ha

/-! ## Seam ball -/

/-- Projected on outer region, zero on inner. -/
structure Twin (p : Pack ι) (x : State ι) : Prop where
  outer : p.D.proj x = x
  inner : p.W.proj x = 0

structure Ball (p : Pack ι) (s r : ℝ) (x : State ι) : Prop extends Twin p x where
  real : (Y ι).bar x = x
  bd : (Y ι).Bd s x r

section

variable {p : Pack ι} {s t r : ℝ} {x y : State ι}

lemma Twin.sub (h : Twin p x) (h' : Twin p y) (v : p.Valid F)
    (hx : (Y ι).Has s x) (hy : (Y ι).Has s y) :
    Twin p (x-y) where
  outer := by rw [v.outer.sub hx hy, h.outer, h'.outer]
  inner := by rw [v.inner.sub hx hy, h.inner, h'.inner, sub_zero]

lemma Twin.scale (h : Twin p x) (v : p.Valid F) (hx : (Y ι).Has s x) (c : ℂ) :
    Twin p (c • x) where
  outer := by rw [v.outer.scale hx, h.outer]
  inner := by rw [v.inner.scale hx, h.inner, smul_zero]

namespace Ball

lemma zero (v : p.Valid F) (hr : 0 ≤ r) : Ball p s r 0 where
  outer := v.outer.zero
  inner := v.inner.zero
  real := (Y ι).bar_zero
  bd := ((Y ι).bd_zero s).mono hr

private lemma closed (v : p.Valid F) (ht : t < s) :
    IsClosed {x : (Y ι).Space t | Ball p s r x.val} := by
  obtain ⟨_, d⟩ := v.outer.proj (ι := ι) |>.bounded t
  obtain ⟨_, w⟩ := v.inner.proj (ι := ι) |>.bounded t
  convert ((((isClosed_eq d.clm.continuous continuous_id')
    |>.inter (isClosed_eq w.clm.continuous (continuous_const (y := 0))))
    |>.inter (isClosed_eq ((Y ι).reality t).conj.continuous continuous_id'))
    |>.inter ((Y.proper ι).compact_ball ht r).isClosed) using 1
  ext x
  simp only [mem_ofPred_eq, mem_inter_iff, HScale.Space.ext_iff]
  exact ⟨fun h => ⟨⟨⟨h.outer, h.inner⟩, h.real⟩, h.bd⟩, fun h =>
    ⟨⟨h.1.1.1, h.1.1.2⟩, h.1.2, h.2⟩⟩

/-- Contractive return relation has fixed point. -/
lemma banach (v : p.Valid F) (ht : t < s) (hr : 0 ≤ r)
    (R : State ι → State ι → Prop)
    (h : ∀ x, Ball p s r x → ∃ y, Ball p s r y ∧ R x y)
    (lip : ∀ x y u w, R x u → R y w →
        (Y ι).norm t (u - w) ≤ (1/2) * (Y ι).norm t (x - y)) :
    ∃ x, Ball p s r x ∧ R x x := by
  let S := {x : (Y ι).Space t | Ball p s r x.val}
  let : CompleteSpace S := (closed v ht).isComplete.completeSpace_coe
  have step (x : S) : ∃ y : S, R x.val.val y.val.val := by
    obtain ⟨y, hy, rxy⟩ := h _ x.property
    exact ⟨⟨⟨y, hy.bd.has.lower ht.le⟩, hy⟩, rxy⟩
  choose f hf using step
  have c : ContractingWith ⟨1/2, by norm_num⟩ f := by
    refine ⟨show (1 : ℝ)/2 < 1 from by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    exact lip _ _ _ _ (hf x) (hf y)
  obtain ⟨x, hx, -⟩ := c.exists_fixedPoint ⟨0, zero v hr⟩ (edist_ne_top _ _)
  refine ⟨_, x.property, ?_⟩
  have key := hf x
  rw [hx.eq] at key
  exact key

end Ball
end

/-! ## Thin-region lemma -/

section Clip
open Torus

private lemma clip_cost : ∃ L : ℝ, ∀ {w d : Set (X 3)} {ε : ℝ},
    w ⊆ closure (interior w) → 0 < ε →
    (∀ x ∈ d, ∃ y ∈ w, ‖x-y‖ ≤ ε) →
    ∀ {u : D 3}, (tor 3).Bd 4 u 1 → EqIn u 0 w →
    ∃ v : D 3, EqIn v u d ∧ (tor 3).Bd 0 v (L * ε) := by
  obtain ⟨C, hc, H⟩ := cBd_syn_of_bd 3 1 (s := 4) (by norm_num)
  have hC : 0 < 3*C := mul_pos (by norm_num) hc
  refine ⟨3*C, ?_⟩
  intro w d ε hw hε close u hu e
  have hs := hu.has.tor_summable (by norm_num)
  have b := H hu
  rw [mul_one] at b
  apply small_rep hs (mul_pos hC hε).le
  intro x hx
  obtain ⟨y, hy, hxy⟩ := close x hx
  have ey : syn u y = 0 := by
    have h := (eqIn_syn_iff hs (show Summable (0 : D 3) from summable_zero)).mp e
    rw [syn_zero] at h
    exact h.closure b.continuous continuous_const (hw hy)
  rw [← sub_zero (syn u x), ← ey]
  apply le_trans _ (mul_le_mul_of_nonneg_left hxy hC.le)
  apply convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z _ => b.reg.differentiable (by norm_num) z) _ (mem_univ _) (mem_univ _)
  intro z _
  have jb : JetBound 1 (syn u) z ((↑(3 : ℕ) : ℝ)^1 * C) :=
    JetBound.of_pds (by decide) b.reg.contDiffAt (fun w l => b.bound w l z)
  simpa only [pow_one, Nat.cast_ofNat] using (jb.fderiv (m := 0) le_rfl).norm_le

/-- Poincaré principle: the Twin unit ball at high regularity is
infinitesimal in the low norms. Use thinness and continuity, then
clip small representatives and project in low regularity. -/
lemma Scheme.weak {p : ℋ (Pack ι)} {s : ℝ} (h : Scheme F p) (hs : 5 ≤ s)
    {x : ℋ (State ι)} (hx : Ev ((Y ι).Bd s x 1)) (ht : Ev (Twin p x)) :
    HF.Weak (Y ι) s x := by
  apply HF.Weak.of_small (t := 0) ⟨_, hx⟩
  rw [HF.Small.iff_bd]
  intro b hb
  obtain ⟨C, _, op⟩ := h.op 0
  obtain ⟨L, clip⟩ := clip_cost
  obtain ⟨ε, hε, he⟩ : ∃ ε : ℝ, 0 < ε ∧ C * (2 * Fintype.card ι * (L * ε)) < b := by
    have t : Continuous (fun ε => C * (2 * Fintype.card ι * (L * ε))) :=
      continuous_const.mul (continuous_const.mul (continuous_const.mul continuous_id'))
    have h0 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
    exact (h0.and
      (t.continuousWithinAt.eventually (gt_mem_nhds (by simpa only [mul_zero] using hb)))).exists
  evt [h.valid, hx, ht, h.close ε hε, op] with v hx ht close op
  have e : x.EqIn 0 p.W.base :=
    (v.inner.eq_iff hx.has.reg ((Y ι).has_zero s).reg).mp
      (ht.inner.trans v.inner.zero.symm)
  choose u eu hu using fun i =>
    clip v.inner.dense hε close ((hx.y1 i).lower (le_trans (by norm_num) hs)) (e.1 i)
  choose z ez hz using fun i =>
    clip v.inner.dense hε close ((hx.y2 i).lower (by linarith only [hs])) (e.2 i)
  have H := Y.bd (x := (u, z)) hu (fun i => (hz i).lower (by norm_num))
  rw [← ht.outer, ← (v.outer.eq_iff H.has.reg hx.has.reg).mpr ⟨eu, ez⟩]
  exact (op.bd H).mono he.le

end Clip

/-! ## Periodizing across a seam -/

def shift {E : Type} (d : X 4) (f : X 4 → E) : X 4 → E := fun x => f (x+d)

lemma time_add (x : X 4) (r : ℝ) : (x + X.cons r 0 : X 4) 0 = x 0 + r := by
  rw [Pi.add_apply, X.cons_zero]

section
open StableAttractors.Extensions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : X 4 → E} {d x : X 4} {k : ℕ∞}

lemma pds_shift (w : List (Fin 4)) : pds w (shift d f) x = pds w f (x+d) :=
  congrFun (pds_comp_add_right ..) _

lemma c_shift (hc : CAt k f (x+d)) : CAt k (shift d f) x :=
  CAt.chain (f := (· + d)) hc (contDiffAt_id.add contDiffAt_const)

lemma wrap {L : ℝ} (hL : 0 < L) (x : X 4) :
    ∃ n : ℤ, x + X.cons (n*L) 0 ∈ slab (Icc 0 L) := by
  obtain ⟨n, hn⟩ := (existsUnique_add_zsmul_mem_Ico hL (x 0) 0).exists
  rw [zero_add, zsmul_eq_mul] at hn
  refine ⟨n, ?_⟩
  change (x + X.cons ((n:ℝ)*L) 0 : X 4) 0 ∈ Icc 0 L
  rw [time_add]
  exact Ico_subset_Icc_self hn

private def mix (θ : X 4 → ℝ) (f g : X 4 → E) (y : X 4) :=
  g y + θ y • (f y - g y)

private lemma mix_same {θ : X 4 → ℝ} {g : X 4 → E}
    (hc : CAt k θ x) (he : JEq x k g f) : JEq x k (mix θ f g) f := by
  let φ (z : ℝ × E × E) := z.2.2 + z.1 • (z.2.1 - z.2.2)
  have h := ((JEq.refl hc).prodMk ((JEq.refl he.right).prodMk he)).post (p := φ)
    (contDiffAt_id.snd.snd.add (contDiffAt_id.fst.smul
      (contDiffAt_id.snd.fst.sub contDiffAt_id.snd.snd)))
  change JEq x k (mix θ f g) (mix θ f f) at h
  rwa [show mix θ f f = f by funext y; unfold mix; rw [sub_self, smul_zero, add_zero]] at h

private lemma cutoff_time {L : ℝ} (h : 0 < L) (n : ℕ) :
    ∃ θ : X 4 → ℝ, ∃ M,
      (∀ x ∈ slab (Icc 0 L), JetBound n θ x M) ∧
      (∀ x : X 4, x 0 = 0 → θ =ᶠ[𝓝 x] 0) ∧
      ∀ x : X 4, x 0 = L → θ =ᶠ[𝓝 x] (fun _ => 1) := by
  let P : X 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let c : ContDiffBump L := ⟨L/2/2, L/2, by positivity, half_lt_self (by positivity)⟩
  obtain ⟨M, hm⟩ := exists_jetBound_of_isCompact (isCompact_Icc (a := 0) (b := L))
    (n := n) (f := c) (fun _ _ => c.contDiff.contDiffAt)
  refine ⟨c ∘ P, M, ?_, ?_, ?_⟩
  · intro x hx
    apply (hm (P x) hx).precomp
    exact P.opNorm_le_bound zero_le_one (fun x => by rw [one_mul]; exact norm_le_pi_norm x 0)
  · intro x hx
    have hx' : P x ∉ tsupport c := by
      rw [c.tsupport_eq, Metric.mem_closedBall, show P x = 0 from hx,
        dist_zero_left, Real.norm_of_nonneg h.le]
      exact (half_lt_self h).not_ge
    exact (notMem_tsupport_iff_eventuallyEq.mp hx').comp_tendsto P.continuous.continuousAt
  · intro x hx
    apply c.eventuallyEq_one.comp_tendsto
    rw [← show P x = L from hx]
    exact P.continuous.continuousAt

/-- Periodize on a double interval by mixing. Preserves consistent jets
even on moving sets of empty interior. -/
lemma periodize (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} (h : 0 < L) (n : ℕ) :
    ∃ C : ℝ, ∀ (f : X 4 → E) r, (∀ x ∈ slab (Icc 0 (L+L)), JetBound n f x r) →
      ∃ g, Cyl.Periodic g L ∧ (∀ x, JetBound n g x (C*r)) ∧
        ∀ x ∈ slab (Icc 0 L),
          (shift (X.cons L 0) f x = f x → g x = f x) ∧
          (JEq x n (shift (X.cons L 0) f) f → JEq x n g f) := by
  obtain ⟨θ, M, hc, hz, ho⟩ := cutoff_time h n
  let K := 1 + 2^n * M * 2
  refine ⟨(↑(4 : ℕ) : ℝ)^n * K, fun f r hf => ?_⟩
  let d : X 4 := X.cons L 0
  let g := mix θ f (shift d f)
  have left : slab (Icc 0 L) ⊆ slab (Icc 0 (L+L)) :=
    fun _ hx => ⟨hx.1, hx.2.trans (le_add_of_nonneg_right h.le)⟩
  have right {x} (hx : x ∈ slab (Icc 0 L)) : x + d ∈ slab (Icc 0 (L+L)) := by
    change (x + X.cons L 0 : X 4) 0 ∈ Icc 0 (L+L)
    rw [time_add]
    exact ⟨add_nonneg hx.1 h.le, add_le_add_left hx.2 L⟩
  have hg x (hx : x ∈ slab (Icc 0 L)) : JetBound n g x (K*r) := by
    have hd := (hf _ (right hx)).translate
    rw [show K*r = r + 2^n * M * (r+r) from by dsimp [K]; ring]
    exact hd.add ((hc x hx).smul ((hf _ (left hx)).sub hd))
  have seam (x : X 4) (hx : x 0 = 0) : shift d g =ᶠ[𝓝 x] g := by
    have hx' : (x+d) 0 = L := (time_add x L).trans (by rw [hx, zero_add])
    have t : Tendsto (· + d) (𝓝 x) (𝓝 (x+d)) := (continuous_id'.add continuous_const).continuousAt
    filter_upwards [hz x hx, t.eventually (ho _ hx')] with y h0 h1
    change θ y = 0 at h0
    change θ (y+d) = 1 at h1
    unfold g shift mix
    rw [h0, h1, zero_smul, one_smul, add_zero, add_sub_cancel]
  have jets : JetsSeam n univ 0 L g := by
    intro w _ y _
    rw [← pds_congr w (seam (X.cons 0 y) (X.cons_zero ..)), pds_shift,
      show d = X.cons L 0 from rfl, ← X.cons_add_time, zero_add]
  obtain ⟨q, cq, eqn, per⟩ := periodic_of_seam h (fun x hx => (hg x hx).smooth) jets
  rw [sub_zero] at per
  have agrees x (hx : x ∈ slab (Icc 0 L)) : JEq x n q g :=
    JEq.of_closure cq.contDiffAt (hg x hx).smooth
      (closure_mono (interior_mono (fun _ hz => eqn hz)) (slab_Icc_thick h hx))
  refine ⟨q, per, ?_, fun x hx => ⟨?_, ?_⟩⟩
  · rw [mul_assoc]
    intro x
    apply JetBound.of_pds (by decide) cq.contDiffAt
    intro w hw
    obtain ⟨z, hz⟩ := wrap h x
    rw [← (Cyl.Periodic.int_mul per z).pds w x, (agrees _ hz).jets w (Nat.cast_le.mpr hw)]
    exact ((hg _ hz).pds w (m := 0) (by rwa [zero_add])).norm_le
  · intro e
    rw [(agrees x hx).value]
    unfold g d mix
    rw [e, sub_self, smul_zero, add_zero]
  · intro e
    exact (agrees x hx).trans (mix_same (hc x hx).smooth e)

end

/-! ## Residuals -/

lemma same_slots {u v : Field ι} {x} (e : JEq x 2 u v) :
    slots u (pd 0 u) x = slots v (pd 0 v) x := by
  funext k
  rw [Slot.slots_pds, Slot.slots_pds, e.jets]
  exact_mod_cast Slot.word_length k

lemma resid_eq {u v : Field ι} {x} (Q : QEq ι) (e : JEq x 2 u v) :
    resid Q u x = resid Q v x := by
  unfold resid QSym.acc
  rw [Pi.sub_apply, Pi.sub_apply, ← Q.rhs_slots, ← Q.rhs_slots, same_slots e, e.jets]
  exact le_rfl

lemma resid_shift {Q : QEq ι} {d : X 4} (h : Function.Periodic (param Q) d)
    (u : Field ι) (x : X 4) : resid Q (shift d u) x = resid Q u (x+d) := by
  have e : slots (shift d u) (pd 0 (shift d u)) x = slots u (pd 0 u) (x+d) := by
    funext k
    rw [Slot.slots_pds, Slot.slots_pds, pds_shift]
  have q : Q.rhs (x+d) = Q.rhs x := by
    funext s
    change (param Q (x+d)).rhs () s = (param Q x).rhs () s
    rw [h x]
  unfold resid QSym.acc
  rw [Pi.sub_apply, Pi.sub_apply, ← Q.rhs_slots, ← Q.rhs_slots, e, pds_shift, q]

lemma resid_period {Q : QEq ι} {u : Field ι} {d : X 4}
    (h : Function.Periodic (param Q) d) (hu : Function.Periodic u d) :
    Function.Periodic (resid Q u) d := by
  intro x
  rw [← resid_shift h, show shift d u = u from funext hu]

open Torus

def offset (k : Z 3) : X 4 := X.cons 0 (step k)

lemma cons_step (t) (x) (k : Z 3) :
    X.cons t (x + step k) = X.cons t x + offset k := by
  unfold offset
  rw [← X.cons_add, add_zero]

lemma rolls_iff {E : Type} {f : X 4 → E} :
    Rolls f ↔ ∀ k : Z 3, Function.Periodic f (offset k) := by
  constructor
  · intro h k x
    obtain ⟨t, y, rfl⟩ : ∃ t y, X.cons t y = x := ⟨_, _, X.cons_tail x⟩
    rw [← cons_step]
    exact h t y k
  · intro h t y k
    change f (X.cons t (y + step k)) = _
    rw [cons_step]
    exact h k _

lemma Rolls.offset_period {E : Type} {f : X 4 → E} (h : Rolls f) (k) :
    Function.Periodic f (offset k) := rolls_iff.mp h k

lemma Pack.Valid.target {p : Pack ι} (v : p.Valid F) : Both F.L (p.target F) := by
  constructor
  · exact (resid_period F.repeatQ.time v.repeatG.time).add v.repeatZ.time
  · exact rolls_iff.mpr fun k =>
      (resid_period (F.repeatQ.space.offset_period k)
        (v.repeatG.space.offset_period k)).add (v.repeatZ.space.offset_period k)

/-! ## Traces -/

def traceAt (u : Field ι) (t : ℝ) : State ι := (ydata u t).realState
def Pack.diff (p : Pack ι) (u : Field ι) (t : ℝ) := traceAt u t - traceAt p.G t
def Pack.out (p : Pack ι) (u : Field ι) (t : ℝ) := p.D.proj (p.diff u t)

lemma ydata_shift (u : Field ι) (t s : ℝ) :
    ydata (shift (X.cons s 0) u) t = ydata u (t+s) := by
  apply Prod.ext
  · funext x
    change u _ = u _
    rw [← X.cons_add_time]
  · funext x
    change pds [0] (shift _ u) (X.cons t x) = pds [0] u _
    rw [pds_shift, ← X.cons_add_time]

lemma trace_period {u : Field ι} {s} (h : Cyl.Periodic u s) (t) :
    traceAt u (t+s) = traceAt u t := by
  unfold traceAt
  rw [← ydata_shift, show shift (X.cons s 0) u = u from funext h]

namespace Region.Valid

variable {D : Region} (h : D.Valid)
include h

private lemma eqIn_pi {s : ℝ} {f g : X 3 → ι → ℝ} (hf : Has s f) (hg : Has s g) :
    (∀ i, EqIn (fcr (fun x => f x i)) (fcr (fun x => g x i)) D.base) ↔ EqOn f g D.base := by
  refine (eqIn_fcr_pi_iff hf.per hf.cont hg.per hg.cont).trans ?_
  exact ⟨fun he => (he.closure hf.cont hg.cont).mono h.dense,
    fun he => he.mono interior_subset⟩

lemma proj_trace {u v : Field ι} {t : ℝ} {m : ℕ}
    (hu : YHas m (ydata u t)) (hv : YHas m (ydata v t)) (hm : 1 ≤ m) (he : D.Echo t) :
    D.proj (traceAt u t) = D.proj (traceAt v t) ↔
      ∀ x ∈ D.carrier, x 0 = t → u x = v x ∧ pd 0 u x = pd 0 v x := by
  have d (y : X 3) : X.cons t y ∈ D.carrier ↔ y ∈ D.base := by
    change _ ↔ X.cons 0 y ∈ D.carrier
    have e := he (X.cons 0 y)
    rw [← X.cons_add_time, zero_add] at e
    exact eq_iff_iff.mp e
  refine (h.eq_iff (hu.realState hm).reg (hv.realState hm).reg).trans ?_
  refine (and_congr (h.eqIn_pi hu.1 hv.1) (h.eqIn_pi hu.2 hv.2)).trans ?_
  constructor
  · rintro ⟨e1, e2⟩ x hx ht
    have ex : X.cons t x.tail = x := by rw [← ht, X.cons_tail]
    rw [← ex] at hx ⊢
    exact ⟨e1 ((d _).mp hx), e2 ((d _).mp hx)⟩
  · intro e
    exact ⟨fun _ hy => (e _ ((d _).mpr hy) (X.cons_zero ..)).1,
      fun _ hy => (e _ ((d _).mpr hy) (X.cons_zero ..)).2⟩

end Region.Valid

/-! ## Internal periodic solve criterion -/

namespace Frame
variable (F : Frame ι)

lemma one : 1 ≤ F.m := le_trans (by decide) F.size

lemma double : F.L+F.L ≤ F.T := by
  unfold T
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast F.count) F.len.le

lemma split : F.L ≤ F.T := (le_add_of_nonneg_right F.len.le).trans F.double
lemma time : 0 < F.T := F.len.trans_le F.split
lemma endPos : 0 < F.T + F.L := add_pos F.time F.len

lemma j0 : 0 ∈ F.J := left_mem_Icc.mpr F.endPos.le
lemma jL : F.L ∈ F.J := ⟨F.len.le, le_add_of_nonneg_left F.time.le⟩
lemma jT : F.T ∈ F.J := ⟨F.time.le, le_add_of_nonneg_right F.len.le⟩

/-- Run on an extra interval to bypass endpoint issues. -/
def run := Ioo (-1) (F.T + F.L + 1)

lemma sub : F.J ⊆ F.run :=
  fun _ hx => ⟨lt_of_lt_of_le (by norm_num) hx.1, hx.2.trans_lt (lt_add_one _)⟩

lemma restrict {t} (ht : t ∈ F.J) : Icc 0 t ⊆ F.run :=
  (Icc_subset_Icc_right ht.2).trans F.sub

lemma echo0 {D : Region} : D.Echo 0 := by
  intro x
  rw [X.cons_zero_zero, add_zero]

lemma echoT {D : Region} (h : D.Echo F.L) : D.Echo F.T :=
  Cyl.Periodic.nat_mul h F.n

end Frame

structure Safe (F : Frame ι) (p : Pack ι) : Prop extends p.Valid F where
  high (t : ℝ) : YHas (F.m+1) (ydata p.G t)
  inside : ∀ x, Metric.closedBall (p.G x) p.υ ⊆ F.V

/-- Finite-time solution; initial correction zero on W, overall cost N
and proximity to template with budget b. -/
structure Walk (F : Frame ι) (p : Pack ι) (N : ℝ) (j : ℕ) (b : ℝ) (u : Field ι) : Prop where
  path : YPath j F.run (ydata u)
  size : ∀ t ∈ F.run, ynorm j (ydata u t) ≤ N
  cost : ∀ x ∈ slab F.run, JetBound (F.m-3) (u-p.G) x b
  step : ∀ t ∈ F.run, (Y ι).Bd j (p.out u t) b
  budget : b ≤ p.υ
  eqn : EqOn (resid F.Q u) (p.target F) (slab F.run)
  twin : Twin p (p.diff u 0)

def Sends (F : Frame ι) (p : Pack ι) (N : ℝ) (j : ℕ) (a b : ℝ) : Prop :=
  ∀ x, Ball p j a x → ∃ u, Walk F p N j b u ∧ p.diff u 0 = x

/-- Near-template Cauchy estimates in three regimes. -/
structure Launch (F : Frame ι) (p : Pack ι) (N : ℝ) : Prop where
  reference : Sends F p N (F.m+1) p.δ (p.σ/2)
  small : Sends F p N F.m p.σ p.τ
  large : Sends F p N F.m p.τ p.υ

/-- Shrink on the projected thin-region seam, comparing two solutions,
the second with one more derivative (secant linearization is asymmetric!).
This is what we'll obtain by high-frequency propagation. -/
def Beats (F : Frame ι) (p : Pack ι) (N : ℝ) (j : ℕ) : Prop :=
  ∀ a b u v, Walk F p N j a u → Walk F p N (j+1) b v →
    (Y ι).Bd j (p.out u F.T - p.out v F.T)
      ((1/2) * (Y ι).norm j (p.diff u 0 - p.diff v 0))

/-! ## Energy uniqueness use -/

namespace Region.Valid

open Wave.Energy

def window (D : Region) (t : ℝ) := D.carrier ∩ slab (Icc 0 t)

private lemma agree {D : Region} (h : D.Valid) {u v : Field ι} {t} (ht : 0 < t)
    (hu : COn 2 u (window D t)) (hv : COn 2 v (window D t))
    (good : MapsTo u (window D t) F.V)
    (solve : EqOn (resid F.Q u) (resid F.Q v) (window D t))
    (fence : ∀ x ∈ window D t, x ∈ frontier D.carrier → Pack.Fence F D u x)
    (init : ∀ x ∈ D.carrier, x 0 = 0 → u x = v x ∧ pd 0 u x = pd 0 v x) :
    ∀ x ∈ window D t, u x = v x ∧ pd 0 u x = pd 0 v x := by
  let S := interior D.carrier ∩ slab (Icc 0 t)
  have sub : S ⊆ window D t := inter_subset_inter_left _ interior_subset
  have close : closure S = window D t :=
    Aug.Harbor.closure_window h.closed ⟨_, h.pos, h.cones⟩ ht
  have win : Window (uIcc 0 t) S := by
    rw [uIcc_of_le ht.le]
    exact Aug.Harbor.window h.closed h.tube
  have reg x (hx : x ∈ window D t) : F.Q.Reg 1 x (u x) :=
    (F.reg x _ (good hx)).of_le (by enat_omega)
  have e := quasi_agree (u := u) (v := v) (Q := F.Q) win
  rw [close] at e
  specialize e hu hv (fun x hx => (reg x hx).wp)
    (fun x hx => F.good _ _ (good hx))
    (fun x hx => (reg x hx).low _ rfl)
    (fun _ hx => solve (sub hx))
  have escape : Escapes (fun x => (F.Q.wp (x, u x)).metric) (Real.sign (t-0)) S := by
    rw [sub_zero, Real.sign_of_pos ht]
    exact Aug.Harbor.escape fun x hx hf =>
      fence x ⟨h.closed.frontier_subset hf, hx⟩ hf
  specialize e escape (fun x hx => init x (sub hx).1)
  exact fun _ hx => ⟨congrFun (e hx) none, congrFun (e hx) (some 0)⟩

end Region.Valid

section
variable {p : Pack ι} {N a b : ℝ}

lemma Pack.Valid.σpos (v : p.Valid F) : 0 < p.σ := v.force_pos.trans_le v.force_le
lemma Pack.Valid.τpos (v : p.Valid F) : 0 < p.τ := v.σpos.trans_le v.small_le
lemma Pack.Valid.υpos (v : p.Valid F) : 0 < p.υ := v.τpos.trans_le v.large_le

namespace Safe

variable (s : Safe F p)
include s

lemma low (x) : CAt 2 p.G x :=
  (s.smooth _ (mem_univ x)).lower (by enat_omega)

lemma data (t) : YHas F.m (ydata p.G t) :=
  (s.high t).lower (Nat.le_succ _)

lemma state (t) : (Y ι).Has F.m (traceAt p.G t) :=
  (s.data t).realState F.one

end Safe

namespace Walk

open Region.Valid

variable {u v : Field ι}

section General

variable {j : ℕ} (h : Walk F p N j a u)
include h

lemma lower {i} (le : i ≤ j) : Walk F p N i a u where
  path := h.path.lower le
  size _ ht := ((h.path.has _ ht).ynorm_lower le).trans (h.size _ ht)
  step _ ht := (h.step _ ht).lower (Nat.cast_le.mpr le)
  __ := h

lemma close (x) (hx : x ∈ slab F.run) : JetBound (F.m-3) (u-p.G) x p.υ :=
  (h.cost x hx).mono h.budget

lemma inside {x} (hx : x ∈ slab F.run) : u x ∈ Metric.closedBall (p.G x) p.υ := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (h.close x hx).norm_le

lemma start : p.out u 0 = p.diff u 0 := h.twin.outer

variable (s : Safe F p)
include s

lemma has (one : 1 ≤ j) (le : j ≤ F.m) {t} (ht : t ∈ F.run) :
    (Y ι).Has j (p.diff u t) :=
  ((h.path.has _ ht).realState one).sub ((s.state t).lower (Nat.cast_le.mpr le))

lemma smooth {x} (hx : x ∈ slab F.run) : CAt ↑(F.m-3 : ℕ) u x := by
  rw [← sub_add_cancel u p.G]
  exact (h.close x hx).smooth.add ((s.smooth _ trivial).lower (by enat_omega))

lemma low {x} (hx : x ∈ slab F.run) : CAt 2 u x :=
  (h.smooth s hx).lower (by have := F.size; enat_omega)

end General

variable (h : Walk F p N F.m a u)
include h

lemma state {t} (ht : t ∈ F.run) : (Y ι).Has F.m (traceAt u t) :=
  (h.path.has _ ht).realState F.one

variable (s : Safe F p)
include s

lemma wedge :
    ∀ x ∈ window p.W (F.T+F.L), p.G x = u x ∧ pd 0 p.G x = pd 0 u x := by
  apply s.inner.agree (F := F) F.endPos (fun x _ => s.low x)
    (fun _ hx => h.low s (F.sub hx.2))
    (fun _ _ => s.inside _ (Metric.mem_closedBall_self s.toValid.υpos.le)) _
    (fun x _ => s.base x)
  · have hz := F.sub F.j0
    apply (s.inner.proj_trace (s.data 0) (h.path.has _ hz) F.one Frame.echo0).mp
    have e := h.twin.inner
    rw [Pack.diff, s.inner.sub (h.state hz) (s.state 0)] at e
    exact (sub_eq_zero.mp e).symm
  · intro x hx
    rw [h.eqn (F.sub hx.2), Pack.target, Pi.add_apply, s.zero hx.1, Pi.zero_apply, add_zero]

lemma fence {x} (hx : x 0 ∈ F.J) (hf : x ∈ frontier p.D.carrier) :
    Pack.Fence F p.D u x := by
  apply s.guard x hf u
  · intro y e
    exact h.close _ (F.sub (e.symm ▸ hx))
  · intro y hy e
    exact (h.wedge s y ⟨hy, show y 0 ∈ F.J from e.symm ▸ hx⟩).1.symm

lemma split {t} (ht : t ∈ F.J) :
    p.out u t = p.D.proj (traceAt u t) - p.D.proj (traceAt p.G t) :=
  s.outer.sub (h.state (F.sub ht)) (s.state t)

lemma ball {t} (ht : t ∈ F.J) (he : p.W.Echo t)
    {r} (hb : (Y ι).Bd F.m (p.out u t) r) :
    Ball p F.m r (p.out u t) := by
  have hj := F.sub ht
  have has := h.has s F.one le_rfl hj
  refine ⟨⟨s.outer.proj.fixed has.reg, ?_⟩, ?_, hb⟩
  · rw [Pack.out, s.outer.smaller s.inner s.sub has,
      Pack.diff, s.inner.sub (h.state hj) (s.state t)]
    apply sub_eq_zero.mpr
    symm
    apply (s.inner.proj_trace (s.data t) (h.path.has _ hj) F.one he).mpr
    intro x hx ex
    exact h.wedge s x ⟨hx, show x 0 ∈ F.J from ex.symm ▸ ht⟩
  · rw [Pack.out, s.outer.proj.real has.reg, Pack.diff, HScale.bar_sub]
    simp only [traceAt, YData.bar_realState]

/-- Compare with another solution shifted by whole periods; if projected
seams match at bottom, solutions agree in D, so seams match again at top. -/
private lemma compare (hv : Walk F p N F.m b v)
    {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) (sum : t+r ≤ F.T+F.L)
    (period : ∃ k : ℕ, r = k*F.L) (he : p.D.Echo t)
    (init : p.diff u 0 = p.out v r) :
    EqOn u (shift (X.cons r 0) v) (window p.D t) ∧ p.out u t = p.out v (t+r) := by
  obtain ⟨k, per⟩ := period
  have hQ : Cyl.Periodic (param F.Q) r := per.symm ▸ F.repeatQ.time.nat_mul k
  have hG : Cyl.Periodic p.G r := per.symm ▸ s.repeatG.time.nat_mul k
  have hR : Cyl.Periodic (p.target F) r := per.symm ▸ s.toValid.target.time.nat_mul k
  have z0 : 0 ∈ Icc 0 t := left_mem_Icc.mpr ht.le
  have zt : t ∈ Icc 0 t := right_mem_Icc.mpr ht.le
  have sub : Icc 0 t ⊆ F.J :=
    Icc_subset_Icc_right ((le_add_of_nonneg_right hr).trans sum)
  have plus {a} (ha : a ∈ Icc 0 t) : a+r ∈ F.J :=
    ⟨add_nonneg ha.1 hr, le_trans (add_le_add_left ha.2 _) sum⟩
  let d : X 4 := X.cons r 0
  let w := shift d v
  have test {a} (ha : a ∈ Icc 0 t) (echo : p.D.Echo a) :
      p.out u a = p.out v (a+r) ↔
        ∀ x ∈ p.D.carrier, x 0 = a → u x = w x ∧ pd 0 u x = pd 0 w x := by
    have data : YHas F.m (ydata w a) := by
      unfold w d
      rw [ydata_shift]
      exact hv.path.has _ (F.sub (plus ha))
    have vel : traceAt w a = traceAt v (a+r) := by
      unfold traceAt w d
      rw [ydata_shift]
    rw [h.split s (sub ha), hv.split s (plus ha), trace_period hG, sub_left_inj, ← vel]
    exact s.outer.proj_trace (h.path.has _ (F.sub (sub ha))) data F.one echo
  have ok {x} (hx : x ∈ window p.D t) : x + d ∈ slab F.run := by
    change (x + d) 0 ∈ F.run
    unfold d; rw [time_add]
    exact F.sub (plus hx.2)
  have hz : ∀ x ∈ window p.D t, u x = w x ∧ pd 0 u x = pd 0 w x := by
    refine s.outer.agree (F := F) ht
      (fun _ hx => h.low s (F.sub (sub hx.2)))
      (fun _ hx => c_shift (hv.low s (ok hx))) ?_ ?_
      (fun _ hx => h.fence s (sub hx.2))
      ((test z0 Frame.echo0).mp (by rw [zero_add, h.start]; exact init))
    · exact fun _ hx => s.inside _ (h.inside (F.sub (sub hx.2)))
    · intro x hx
      unfold w d
      rw [resid_shift hQ, h.eqn (F.sub (sub hx.2)), hv.eqn (ok hx), hR x]
  exact ⟨fun _ hx => (hz _ hx).1, (test zt he).mpr fun x hx ex =>
    hz x ⟨hx, show x 0 ∈ Icc 0 t from ex.symm ▸ zt⟩⟩

end Walk

/-! ## Fixed point -/

namespace Beats

open Region.Valid

variable (lo : Beats F p N (F.m-1))
include lo

private lemma lip {u v} (hu : Walk F p N F.m a u) (hv : Walk F p N F.m b v) :
    (Y ι).Bd ↑(F.m-1 : ℕ) (p.out u F.T - p.out v F.T)
      ((1/2) * (Y ι).norm ↑(F.m-1 : ℕ) (p.diff u 0 - p.diff v 0)) :=
  lo _ _ _ _ (hu.lower (Nat.sub_le ..))
    (hv.lower (Nat.sub_add_cancel F.one).le)

private lemma unique {u v} (hu : Walk F p N F.m a u) (hv : Walk F p N F.m b v)
    (xu : p.diff u 0 = p.out u F.T) (xv : p.diff v 0 = p.out v F.T) :
    p.diff u 0 = p.diff v 0 := by
  have h := lo.lip hu hv
  rw [← xu, ← xv] at h
  apply sub_eq_zero.mp
  apply h.has.norm_eq_zero.mp
  exact le_antisymm (by linarith only [h.norm_le]) ((Y ι).norm_nonneg _ _)

variable (hi : Beats F p N F.m) (s : Safe F p) (launch : Launch F p N)
include hi s launch

private lemma fixed :
    ∃ u, Walk F p N F.m p.τ u ∧ p.diff u 0 = p.out u F.T := by
  have lt : (↑(F.m-1 : ℕ) : ℝ) < F.m := by exact_mod_cast Nat.sub_lt F.one Nat.zero_lt_one
  let R (x y : State ι) := ∃ u, Walk F p N F.m p.τ u ∧ p.diff u 0 = x ∧ p.out u F.T = y
  have h (x) (hx : Ball p F.m p.σ x) : ∃ y, Ball p F.m p.σ y ∧ R x y := by
    obtain ⟨u, hu, rfl⟩ := launch.small x hx
    refine ⟨_, hu.ball s F.jT (F.echoT s.echoW) ?_, u, hu, rfl, rfl⟩
    -- Invariance of ball at top level: compare to the smoother
    -- reference solution with zero initial correction.
    obtain ⟨v, hv, e⟩ := launch.reference 0 (.zero s.toValid s.force_pos.le)
    have b := hi _ _ u v hu hv
    rw [e, sub_zero] at b
    have r := b.add ((hv.lower (Nat.le_succ _)).step _ (F.sub F.jT))
    rw [sub_add_cancel] at r
    exact r.mono (by linarith only [hx.bd.norm_le])
  have fp := Ball.banach s.toValid lt s.toValid.σpos.le R h (by
    rintro _ _ _ _ ⟨u, hu, rfl, rfl⟩ ⟨v, hv, rfl, rfl⟩
    exact (lo.lip hu hv).norm_le)
  obtain ⟨_, _, u, hu, left, right⟩ := fp
  exact ⟨u, hu, left.trans right.symm⟩

private lemma fixedL :
    ∃ u, Walk F p N F.m p.τ u ∧ EqOn u (shift (X.cons F.L 0) u) (window p.D F.T) := by
  obtain ⟨u, w, xu⟩ := lo.fixed hi s launch
  obtain ⟨v, hv, y⟩ := launch.large _ (w.ball s F.jL s.echoW (w.step _ (F.sub F.jL)))
  have per : ∃ k : ℕ, F.L = k * F.L := ⟨1, by rw [Nat.cast_one, one_mul]⟩
  -- At L+T we find both u's one-period value and v's many-period value.
  have xv : p.diff v 0 = p.out v F.T := by
    rw [y, (w.compare s w F.len F.time.le (add_comm _ _).le
        ⟨F.n, rfl⟩ s.echo xu).2,
      (hv.compare s w F.time F.len.le le_rfl per (F.echoT s.echo) y).2, add_comm]
  have equalL := (lo.unique w hv xu xv).trans y
  exact ⟨u, w, (w.compare s w F.time F.len.le le_rfl per (F.echoT s.echo) equalL).1⟩

end Beats

open Region.Valid

/-- Periodize the fixed-point solution. -/
lemma conclude (F : Frame ι) :
    ∃ C : ℝ, ∀ p N, Beats F p N (F.m-1) → Beats F p N F.m →
      Safe F p → Launch F p N → C * p.τ ≤ p.υ → ∃ w, Return F p w := by
  obtain ⟨C, rep⟩ := periodize (ι → ℝ) F.len (F.m-3)
  refine ⟨C, fun p N lo hi s launch spare => ?_⟩
  obtain ⟨u, h, e⟩ := lo.fixedL hi s launch
  have sub : Icc 0 (F.L+F.L) ⊆ F.run :=
    (Icc_subset_Icc_right F.double).trans (F.restrict F.jT)
  obtain ⟨w, per, cost, matchAt⟩ := rep (u-p.G) _ (fun _ hx => h.cost _ (sub hx))
  let S := window p.D F.L
  have dense : S ⊆ closure (interior S) :=
    Aug.Harbor.dense_window ⟨_, s.outer.pos, s.outer.cones⟩ F.len
  have st : Icc 0 F.L ⊆ F.J := Icc_subset_Icc_right F.jL.2
  have eqn : EqOn w (u-p.G) S := by
    intro x hx
    apply (matchAt x hx.2).1
    have ht : x 0 ∈ Icc 0 F.T := Icc_subset_Icc_right F.split hx.2
    have ey := e (show x ∈ window p.D F.T from ⟨hx.1, ht⟩)
    unfold shift at ey ⊢
    rw [Pi.sub_apply, Pi.sub_apply, s.repeatG.time, ey]
  have along : EqOn (p.G + w) u S := by
    intro x hx
    rw [Pi.add_apply, eqn hx, Pi.sub_apply, add_sub_cancel]
  have wave : EqOn (resid F.Q (p.G+w)) (p.target F) S := by
    intro x hx
    have ht := F.sub (st hx.2)
    rw [← h.eqn ht]
    apply resid_eq
    apply JEq.of_closure _ (h.low s ht)
      (closure_mono (interior_mono (fun _ hz => along hz)) (dense hx))
    exact (s.low x).add ((cost x).smooth.lower (by have := F.size; enat_omega))
  refine ⟨w, fun x => (cost x).mono spare, per, ?_, ?_⟩
  · intro x hx
    obtain ⟨z, hz⟩ := wrap F.len x
    have hzW := (eq_iff_iff.mp (Cyl.Periodic.int_mul s.echoW z x)).mpr hx
    rw [← per.int_mul z x, eqn ⟨s.sub hzW, hz⟩, Pi.sub_apply,
      (h.wedge s _ ⟨hzW, st hz⟩).1, sub_self, Pi.zero_apply]
  · intro x hx
    obtain ⟨z, hz⟩ := wrap F.len x
    have hzD := (eq_iff_iff.mp (Cyl.Periodic.int_mul s.echo z x)).mpr hx
    have pr : Cyl.Periodic (resid F.Q (p.G+w)) F.L :=
      resid_period F.repeatQ.time (Function.Periodic.add s.repeatG.time per)
    rw [← pr.int_mul z x, ← s.toValid.target.time.int_mul z x]
    exact wave ⟨hzD, hz⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Thin
