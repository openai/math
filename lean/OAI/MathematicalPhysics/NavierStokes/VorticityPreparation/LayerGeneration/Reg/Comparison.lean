module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Reg.Warp
public import OAI.Analysis.VectorCalculus.Adjugate
public import OAI.Analysis.Calculus.JetBounds.Interpolation
import OAI.Analysis.VectorCalculus.Complex


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration.Reg

open VortexLayer Phys
open Set Filter Metric
open scoped FastVector Topology ContDiff

/-! ## The whole viscous packet -/

section

open Pack

variable {g : Grid}

namespace Fluid

variable (f : Fluid g) (u : ℝ) (B : R3 → ℝ)

/-- Potential with the given gauge (`π_ext` in viscous; Euler's actual π). -/
def outer := pot (f.dm u) B

/-- Cutoff `β` transferred by the registration diffeomorphism to actual points. -/
def switch := g.mask 83 ∘ f.warpInv u

/-- Viscous total gauge. -/
def splice (x : R3) := B x + f.switch u x * (f.gauge u x - B x)

/-- Viscous total potential. -/
def π := pot (f.dm u) (f.splice u B)

def fill (n : ℝ) (m w i : R3) (b : ℝ) (j : R3) : Pack :=
  pack (cell 0 0 (n • m) (n • w)) 0 (cell 0 0 (n • i - b • j) 0) 0

/-- Registered switch gradient in `1/R` units. -/
def slope (x : R3) :=
  transp (1 + H (f.core u x)) (g.edge 83 x)

/-- Fill out the viscous packet. `Pot` entry includes a term from switching
on the gauge (gradient on cutoff). -/
def tail (x : R3) :=
  let z := f.warp u x
  fill (1 - g.mask 83 x) (g.μ • f.m u z) (g.ν • f.w u z) (g.μ • f.outer u B z)
    (g.R * g.μ * B z) (f.slope u x)

/-- Viscous packet with full fields `m,w,π`. -/
def whole (x : R3) := f.core u x + f.tail u B x

namespace Wet

variable {f} {u} {B} {n : ℕ} {A : ℝ} (h : f.Wet u n A)
include h

lemma mask_contDiff : ContDiff ℝ n (g.mask 83) :=
  contDiff_iff_contDiffAt.mpr fun x => (h.grid.mask_jet Grid.β x _).smooth

lemma switch_contDiff : ContDiff ℝ n (f.switch u) := h.mask_contDiff.comp h.warpInv_contDiff

lemma switch_warp (x : R3) : f.switch u (f.warp u x) = g.mask 83 x :=
  congrArg _ (h.left x)

lemma switch_grad (x : R3) :
    grad (f.switch u) (f.warp u x) = g.R • f.slope u x := by
  rw [slope, Grid.edge, map_smul, smul_inv_smul₀ h.grid.rpos.ne']
  change grad (fun y => g.mask 83 (f.warpInv u y)) _ = _
  rw [grad_comp (h.mask_contDiff.differentiable h.n_pos _)
      (h.warpInv_contDiff.differentiable h.n_pos _),
    h.left, ofRealMat_real, jacobian_eq_fderiv, h.d_warpInv, h.inverter_warp]

lemma π_eq (hb : Differentiable ℝ B) (x : R3) :
    f.π u B x =
      f.switch u x • f.impulseVar u x + (1 - f.switch u x) • f.outer u B x +
        (f.gauge u x - B x) • grad (f.switch u) x := by
  have dl := hb x
  have dg := h.gauge_contDiff.differentiable h.n_pos x
  have ds := h.switch_contDiff.differentiable h.n_pos x
  rw [π, impulseVar, outer, pot, pot, pot, Pi.add_apply, Pi.add_apply, Pi.add_apply]
  unfold splice
  rw [grad_op.add dl (ds.fun_mul (dg.fun_sub dl)), grad_mul ds (dg.fun_sub dl), grad_op.sub dg dl]
  module

lemma splice_contDiff {j : ℕ∞ω} (hj : j ≤ n) (hb : ContDiff ℝ j B) :
    ContDiff ℝ j (f.splice u B) :=
  hb.add ((h.switch_contDiff.of_le hj).mul ((h.gauge_contDiff.of_le hj).sub hb))

lemma π_reg {j : ℕ∞ω} (hj : j + 1 ≤ n) (hb : SpatiallyPeriodic (j + 1) g.period B) :
    SpatiallyPeriodic j g.period (f.π u B) := by
  constructor
  · exact (h.dm_contDiff.of_le (le_trans le_self_add hj)).add
      (contDiff_grad (h.splice_contDiff hj hb.smooth) le_rfl)
  · have hs : IsPer g.period (f.switch u) := h.per_warpInv (h.grid.mask_per 83)
    exact h.dm_per.add (hb.per.add (hs.mul (h.gauge_per.sub hb.per))).grad

lemma curl_π (hb : ContDiff ℝ 10 B) :
    curl (f.π u B) = f.dw u := by
  funext x
  have hs := h.splice_contDiff (by exact_mod_cast h.high) hb
  have hd := (contDiff_grad hs (k := 9) (by decide)).differentiable (by decide) x
  change curl (fun x => f.dm u x + grad (f.splice u B) x) x = _
  rw [curl_op.add (h.dm_contDiff.differentiable h.n_pos x) hd,
    h.dcurl_eq, curl_grad ((hs.of_le (by decide)).contDiffAt), add_zero]

/-- What the whole packet reads out (covariant tangent only needed
for Euler). -/
structure Reads (f : Fluid g) (u : ℝ) (pot : R3 → R3) (w : R3 → Pack) : Prop where
  pos (x) : P (w x) = P (f.core u x)
  jac (x) : K (w x) = K (f.core u x)
  inv (x) : H (w x) = H (f.core u x)
  mass (x) : M (w x) = g.μ • f.m u (f.warp u x)
  vort (x) : W (w x) = g.ν • f.w u (f.warp u x)
  imp (x) : Pot (w x) = g.μ • pot (f.warp u x)
  hot (x) : 0.84 < g.fire x → w x = f.core u x

lemma clear_reads (hc : f.Clear u B) : Reads f u (f.outer u B) (f.core u) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun x => (h.clear_world hc x).mass,
    fun x => (h.clear_world hc x).vort,
    fun x => (h.clear_world hc x).imp, fun _ _ => rfl⟩

lemma tail_hot (B : R3 → ℝ) {x : R3} (hx : 0.84 < g.fire x) :
    f.tail u B x = 0 := by
  obtain ⟨hm, he⟩ := h.grid.hot (x := x) (u := 83) (by linarith only [hx])
  simp [tail, fill, slope, hm, he]

lemma whole_reads (hb : Differentiable ℝ B) :
    Reads f u (f.π u B) (f.whole u B) := by
  constructor <;> intro x <;> rw [whole]
  · rw [map_add]
    exact add_zero _
  · rw [map_add]
    exact add_zero _
  · rw [map_add]
    exact add_zero _
  · rw [map_add, (h.output x).mass, tail, fill, M_pack, Cell.m_cell, ← add_smul,
      add_sub_cancel, one_smul]
  · rw [map_add, (h.output x).vort, tail, fill, W_pack, Cell.w_cell, ← add_smul,
      add_sub_cancel, one_smul]
  · rw [map_add, (h.output x).imp, tail, fill, Pot_pack, Cell.m_cell,
      h.π_eq hb, h.switch_warp, h.switch_grad, slope]
    module
  · intro hx
    rw [h.tail_hot B hx, add_zero]

end Wet

/-! ### Jet and value estimates -/

lemma fill_jet {p : TierBudgets} {r : ℝ} {x : R3} {k : ℕ}
    {n b : R3 → ℝ} {m w i j : R3 → R3} {C : ℝ} (hc : 0 < C)
    (hn : JetBoundAt k 2 r n x (p.tierBudget 132000))
    (hm : JetBoundAt k 2 r m x C)
    (hw : JetBoundAt k 2 r w x C)
    (hi : JetBoundAt k 2 r i x C)
    (hb : JetBoundAt k 2 r b x C)
    (hj : JetBoundAt k 2 r j x (p.tierBudget 132000)) :
    JetBoundAt k 2 r (fun y => fill (n y) (m y) (w y) (i y) (b y) (j y))
      x (p.tierBudget 133000 * C) := by
  have hp : JetBoundAt k 2 r (fun _ => (0 : R3)) x 0 := .zero
  have hd : JetBoundAt k 2 r (fun _ => (0 : M3)) x 0 := .zero
  have a := (hp.prodMk hd).prodMk ((hn.smul hm).prodMk (hn.smul hw))
  have t := (hp.prodMk hd).prodMk (((hn.smul hi).sub (hb.smul hj)).prodMk hp)
  exact ((a.prodMk hd).prodMk (t.prodMk hp)).weaken (by payfund [hc])

namespace Wet

variable {f} {u} {B} {n : ℕ} {A : ℝ} (h : f.Wet u n A)
include h

lemma slope_jet (x : R3) :
    JetBoundAt n 2 (g.work A) (f.slope u) x (g.cash 132000) :=
  ((transpose ((JetBoundAt.const 1).add
      ((H.jet (h.core_jet x)).shrink h.work_scale))).clm_apply
    ((h.grid.edge_jet Grid.β x n).shrink
      (by payfund [h.capital, h.grid.deep, h.grid.high]))).weaken
      (by rw [norm_one]; payfund [])

lemma complement_jet (x : R3) :
    JetBoundAt n 2 (g.work A) (fun y => 1 - g.mask 83 y) x (g.cash 132000) :=
  ((JetBoundAt.const 1).sub ((h.grid.mask_jet Grid.β x n).shrink
    (by payfund [h.capital, h.grid.deep, h.grid.high]))).weaken (by payfund [])

lemma tail_le {x : R3} {C : ℝ} (hc : 0 < C)
    (hp : f.pool.Prices u g.t B (f.warp u x) g.R C) :
    ‖f.tail u B x‖ ≤ g.cash 133000 * (C / g.c) := by
  let z := f.warp u x
  refine (fill_jet (C := C / g.c) (by payfund [hc, h.grid.deep]) (h.complement_jet x)
    ((JetBoundAt.const (g.μ • f.m u z)).weaken ?_)
    ((JetBoundAt.const (g.ν • f.w u z)).weaken ?_)
    ((JetBoundAt.const (g.μ • f.outer u B z)).weaken ?_)
    ((JetBoundAt.const (g.R * g.μ * B z)).weaken ?_) (h.slope_jet x)).norm_le

  · rw [norm_smul]; payfund [hc, h.grid.deep, hp.impulse]
  · rw [norm_smul]; payfund [hc, h.grid.deep, hp.vortex]
  · rw [norm_smul, outer]; payfund [hc, h.grid.deep, hp.gauge]
  · rw [Real.norm_eq_abs, abs_mul]; payfund [hc, h.grid.deep, hp.scalar]

lemma field_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : R3 → E} {m : ℕ} (hm : n ≤ m)
    (j : JetBoundOn m 1 g.V⁻¹ p univ (g.cash 176000))
    (x : R3) {c : ℝ} (hc : |c| ≤ g.cash 180200) :
    JetBoundAt n 2 (g.work A) (fun y => c • p (f.warp u y)) x (g.cash 180300) := by
  have j' : JetBoundOn n 2 (g.scale A) p univ (g.cash 176000) :=
    fun y _ => (j y trivial).mono hm (by norm_num) (by payfund [h.capital])
  exact ((h.pullback j' x).const_smul c).weaken (by rw [Real.norm_eq_abs]; payfund [hc])

lemma whole_jet {k : ℕ} (hj : f.pool.FinalJets g.p k u g.t B)
    (hk : n ≤ 4 * (k + 100)) (hr : g.R ≤ g.cash 180100) (x : R3) :
    JetBoundAt n 2 (g.work A) (f.whole u B) x (g.cash 181000) := by
  have jt : JetBoundAt n 2 (g.work A) (f.tail u B) x (g.cash 133000 * g.cash 180300) := by
    have ha : |g.μ| ≤ g.cash 180200 := by payfund [hr, h.grid.deep]
    exact fill_jet (by payfund []) (h.complement_jet x)
      (h.field_jet hk hj.impulse x ha)
      (h.field_jet hk hj.vortex x (c := g.ν) (by payfund [hr, h.grid.deep]))
      (h.field_jet hk hj.gauge x ha)
      (h.field_jet hk hj.scalar x (c := g.R * g.μ) (by payfund [hr, h.grid.deep]))
      (h.slope_jet x)

  exact (((h.core_jet x).shrink h.work_scale).add jt).weaken (by payfund [])

end Wet
end Fluid

/-! ### Packaging the deep cases -/

def spill (g : Grid) := (g.R / g.p.Rs) ^ (0.20 : ℝ)
attribute [trop_rule] spill.eq_1

abbrev Full (k : ℕ) (f : Fluid g) (u : ℝ) :=
  f.Wet u (order k) (g.cash 178000)

/-- A whole packet registering fields and tracking the core packet.
Jets also if final time. -/
structure Ready (k : ℕ) (f : Fluid g) (π : R3 → R3) (p : R3 → Pack) : Prop where
  wet : Full k f 0
  reads : Fluid.Wet.Reads f 0 π p
  norm (x) : ‖p x‖ ≤ g.cash 178200 / g.c
  error (x) : ‖p x - f.core 0 x‖ ≤ g.cash 177000 * spill g / g.c
  jet : g.t = g.d.f →
    JetBoundOn (order k) 1 g.V⁻¹ p univ (g.cash 182000)

variable {k : ℕ}

lemma to_jet (st : Stored g.p k) {p : R3 → Pack}
    (h : ∀ x, JetBoundAt (order k) 2 (g.work (g.cash 178000)) p x (g.cash 181000)) :
    JetBoundOn (order k) 1 g.V⁻¹ p univ (g.cash 182000) :=
  fun x _ => st.up 181100 (h x) (by unfold order crudeOrder; omega) (by payfund [])
    (by payfund []) (by payfund [])

namespace Setup
variable {d : Rigging} (h : Setup d) (st : Stored d.p k)
include h st

omit st in
lemma last_depth : (last d).R ≤ (last d).cash 180100 := by
  change d.R d.f ≤ d.p.tierBudget 180100
  payfund [h.ok.r_at_f.2]

lemma ideal_ready {e : Rival} {q s t} (he : e.Good q d s k) (ht : t ∈ d.plan.deep)
    (hb : Bounds d k e.plot 0 t) :
    Ready k (ideal d k e t) (e.π t) ((ideal d k e t).core 0) := by
  have w := h.ideal_wet he ht hb
  refine ⟨w, w.clear_reads (ideal_clear he ht), fun x => (w.cost x).trans ?_, ?_, ?_⟩
  · payfund [w.grid.deep]
  · intro x
    rw [sub_self, norm_zero]
    payfund [w.grid.deep]
  · intro _
    exact to_jet st fun x => ((w.core_jet x).shrink w.work_scale).weaken (by payfund [])

lemma visc_ready {v : Tape} {s t} (hv : v.Late d s k) (ht : t ∈ d.plan.deep)
    (hb : Bounds d k v.slowT 0 t) :
    ∃ π p, Ready k (visc d k v t) π p ∧
      curl π = dParam v.w 0 t ∧ SpatiallyPeriodic 3 d.L π ∧
      (t = d.f → SpatiallyPeriodic (↑k + 1) d.L π) := by
  let g := late d t
  let f := visc d k v t
  have w : Full k f 0 := h.visc_wet hv ht (by norm_num) hb
  obtain ⟨B, hB⟩ := hv.ends t ht 0 w.turn
  have hb' : ContDiff ℝ 10 B := hB.reg.smooth
  refine ⟨_, _, ⟨w, w.whole_reads (hb'.differentiable (by decide)), ?_, ?_, ?_⟩,
    w.curl_π hb', ?_, ?_⟩

  · intro x
    rw [Fluid.whole]
    exact (norm_add_le ..).trans ((add_le_add (w.cost x)
      (w.tail_le (by payfund []) (hB.global _))).trans (by payfund [w.grid.deep]))
  · intro x
    rw [Fluid.whole, add_sub_cancel_left]
    rcases lt_or_ge 0.84 (g.fire x) with hx | hx
    · rw [w.tail_hot B hx, norm_zero]
      payfund [w.grid.deep]
    have hp : g.fire (f.warp 0 x) ≤ 0.94 := by
      have hl : |g.fire (f.warp 0 x) - g.fire x| ≤ 0.01 := w.temperature x
      linarith only [hx, abs_le.mp hl]
    exact (w.tail_le (C := g.cash 176000 * spill g) (by payfund [w.grid.deep])
      (hB.off _ hp)).trans (by payfund [w.grid.deep])
  · intro hf
    change t = d.f at hf
    subst t
    exact to_jet st (w.whole_jet (hB.final rfl) (by unfold order; omega) h.last_depth)
  · exact w.π_reg (by exact_mod_cast (show 3 + 1 ≤ order k by unfold order; omega))
      ⟨hb'.of_le (by decide), hB.reg.per⟩
  · intro hf
    refine w.π_reg (by exact_mod_cast (show k + 1 + 1 ≤ order k by unfold order; omega))
      ⟨contDiff_iff_contDiffAt.mpr fun x => ?_, hB.reg.per⟩
    exact ((hB.final hf).scalar x trivial).smooth.of_le (by
      exact_mod_cast (show k + 1 + 1 ≤ 4 * (k + 100) by omega))

end Setup

end

/-! ## Deep and endpoint comparisons -/

section

open Pack

structure Saving (b : TierBudgets) (k : ℕ) : Prop where
  interp : interpCost 1 ^ (2 * k) ≤ b.tierBudget 0
  det {m n : M3} : ‖m‖ ≤ 2 → ‖n‖ ≤ 2 → |m.det - n.det| ≤ b.tierBudget 0 * ‖m - n‖

lemma saving (k : ℕ) : ∀ᶠ b in funded, Saving b k := by
  have cd : ContDiff ℝ 1 (fun m : M3 => m.det) := contDiff_det
  obtain ⟨c, hc⟩ := cd.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall 0 2) (isCompact_closedBall ..)
  filter_upwards [pennies (interpCost 1 ^ (2 * k)), pennies c] with b hb hc'
  refine ⟨hb, fun {m n} hm hn => ?_⟩
  rw [← Real.dist_eq, ← dist_eq_norm]
  exact (hc.dist_le_mul m (by simpa) n (by simpa)).trans
    (mul_le_mul_of_nonneg_right hc' dist_nonneg)

lemma Pick.sub {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (p : Pick E F) (x y : E) :
    ‖p x - p y‖ ≤ ‖x - y‖ := by rw [← map_sub]; exact p.le _

/-- Loss rate pays tails in addition to the core difference. -/
def rate (g : Grid) (D : ℝ) := g.cash 179100 * max D (spill g) / g.c

/-- Assumptions include discrepancy data on warm graph labels:
quadratically scaled tolerance (better at small tolerance) for the base fields. -/
structure Comparing {g : Grid} (k : ℕ) (f e : Fluid g) (π ψ : R3 → R3)
    (p q : R3 → Pack) (Δ : ℝ) : Prop where
  left : Ready k f π p
  right : Ready k e ψ q
  interval : Δ ∈ Icc g.p.τ (g.cash 179000)
  pair : ∀ y ∈ g.warm,
    ‖(f.data 0 y).1 - (e.data 0 y).1‖ ≤ Δ ^ 2 ∧
    ‖(f.data 0 y).2 - (e.data 0 y).2‖ ≤ Δ

variable {g : Grid} {k : ℕ} {f e : Fluid g} {π ψ : R3 → R3}
  {p q : R3 → Pack} {Δ : ℝ}

namespace Comparing

variable (h : Comparing k f e π ψ p q Δ)
include h

lemma deep : g.cash 179999 ≤ g.R := h.left.wet.grid.deep

lemma pos : 0 < Δ := by payfund [h.interval.1]

lemma core_diff (x : R3) :
    ‖f.core 0 x - e.core 0 x‖ ≤ g.cash 179010 * Δ / g.c ∧
      ‖base (f.core 0 x) - base (e.core 0 x)‖ ≤ g.cash 131000 * Δ ^ 2 / g.c := by
  have pair (y : R3) (hy : y ∈ g.warm) :
      ‖f.data 0 y - e.data 0 y‖ ≤ g.cash 179000 * Δ := by
    obtain ⟨h1, h2⟩ := h.pair y hy
    exact max_le (h1.trans (by payfund [h.pos, h.interval.2]))
      (h2.trans (by payfund [h.pos]))

  obtain ⟨h1, h2⟩ := h.left.wet.compare h.right.wet (by payfund [h.pos]) (sq_nonneg Δ)
    (fun y hy => ⟨pair y hy, (h.pair y hy).1⟩) x
  exact ⟨h1.trans (by payfund [h.pos, h.deep]), h2⟩

omit h in
private lemma three {E : Type} [NormedAddCommGroup E] {a b c d : E} {A B C : ℝ}
    (h1 : ‖a - b‖ ≤ A) (h2 : ‖b - c‖ ≤ B) (h3 : ‖d - c‖ ≤ C) :
    ‖a - d‖ ≤ A + B + C := by
  rw [norm_sub_rev] at h3
  exact err_link (err_link h1 h2) h3

lemma diff (x : R3) : ‖p x - q x‖ ≤ rate g Δ :=
  (three (h.left.error x) (h.core_diff x).1 (h.right.error x)).trans (by
    unfold rate
    payfund [h.pos, h.deep, le_max_left Δ (spill g), le_max_right Δ (spill g)])

lemma base_diff (x : R3) : ‖base (p x) - base (q x)‖ ≤ rate g (Δ ^ 2) :=
  (three ((base.sub ..).trans (h.left.error x)) (h.core_diff x).2
      ((base.sub ..).trans (h.right.error x))).trans (by
    unfold rate
    payfund [h.pos, h.deep, le_max_left (Δ ^ 2) (spill g), le_max_right (Δ ^ 2) (spill g)])

end Comparing

/-! ### Moving comparison -/

lemma Ready.small (h : Ready k f π p)
    {m : R3 → R3}
    (hp : ∀ x, ‖g.μ • m (f.warp 0 x)‖ ≤ ‖p x‖)
    (x : R3) : ‖m x‖ ≤ cost g.d / g.R ^ 2 := by
  obtain ⟨y, rfl⟩ := h.wet.bij.2 x
  have hs := hp y
  rw [norm_smul] at hs
  payfund [hs, h.norm y, h.wet.grid.deep]

lemma Ready.warp_le (h : Ready k f π p) (x : R3) :
    ‖fderiv ℝ (f.warp 0) x‖ ≤ 2 := by
  rw [h.wet.d_warp]
  exact (norm_add_le ..).trans (by
    rw [norm_one]; linarith only [(K.le _).trans (h.wet.weak x)])

lemma Ready.map (h : Ready k f π p) : Map g.d g.R (f.warp 0) := by
  refine ⟨h.wet.warp_contDiff.of_le ?_, h.wet.bij_box, fun x => (h.wet.distance x).trans ?_, ?_⟩
  · exact_mod_cast (show 1 ≤ order k by unfold order; omega)
  · payfund [h.wet.grid.deep]
  · intro x
    exact (mat_det_le _).trans (by payfund [h.warp_le x])

namespace Comparing
variable (h : Comparing k f e π ψ p q Δ)
include h

/-- Position and Jacobian compare at the base-field rate (no tails here). -/
lemma closeMap (s : Saving g.p k) : CloseMap g.d g.R Δ (f.warp 0) (e.warp 0) := by
  refine ⟨h.left.map, h.right.map, ?_, ?_⟩
  · intro x
    rw [Fluid.warp, Fluid.warp, add_sub_add_left_eq_sub, Fluid.step, Fluid.step,
        ← smul_sub, norm_smul]
    have h1 : ‖P (f.core 0 x) - P (e.core 0 x)‖ ≤ _ :=
      (Cell.p.sub ..).trans (h.core_diff x).2
    payfund [h1, h.pos, h.deep]
  · intro x
    refine (s.det (h.left.warp_le x) (h.right.warp_le x)).trans ?_
    rw [h.left.wet.d_warp, h.right.wet.d_warp, add_sub_add_left_eq_sub]
    have h1 : ‖K (f.core 0 x) - K (e.core 0 x)‖ ≤ _ :=
      (Cell.k.sub ..).trans (h.core_diff x).2
    payfund [h1, h.pos, h.deep]

/-- Moving comparison with tails. Unlike `closeMap`, spill rate
also contributes, but fits with the weights of `Move`. -/
lemma move {m n : R3 → R3} (s : Pick Pack R3)
    (hm : ∀ x, s (p x) = g.μ • m (f.warp 0 x))
    (hn : ∀ x, s (q x) = g.μ • n (e.warp 0 x))
    {D : ℝ} (hd : g.p.τ ^ 2 ≤ D)
    (low : ∀ x, ‖s (p x) - s (q x)‖ ≤ rate g D) :
    Move g.d g.R D (f.warp 0) (e.warp 0) m n := by
  constructor
  · intro x
    exact max_le (h.left.small (fun y => by rw [← hm]; exact s.le _) x)
      (h.right.small (fun y => by rw [← hn]; exact s.le _) x)
  · intro x
    have hs := low x
    rw [hm, hn, ← smul_sub, norm_smul, rate] at hs
    rcases le_total D (spill g) with hd' | hd'
    · rw [max_eq_right hd'] at hs
      payfund [hd, h.deep, hs]
    · rw [max_eq_left hd'] at hs
      payfund [hd, h.deep, hs]

lemma mass : Move g.d g.R (Δ ^ 2) (f.warp 0) (e.warp 0) (f.m 0) (e.m 0) :=
  h.move M h.left.reads.mass h.right.reads.mass
    (by payfund [h.interval.1]) (fun x => (Cell.m.sub ..).trans (h.base_diff x))

lemma impulse : Move g.d g.R Δ (f.warp 0) (e.warp 0) π ψ :=
  h.move Pot h.left.reads.imp h.right.reads.imp
    (by payfund [h.interval.1]) (fun x => (Pot.sub ..).trans (h.diff x))

end Comparing

/-- Build the match at one time in the deep comparison interval. -/
lemma Setup.moves {d : Rigging} (h : Setup d) (st : Stored d.p k) (hs : Saving d.p k)
    {v : Tape} {e : Rival} {q s s' t}
    (hv : v.Late d s k) (he : e.Good q d s' k)
    (ht : t ∈ d.plan.deep)
    (hb : Bounds d k v.slowT 0 t) (hb' : Bounds d k e.plot 0 t)
    (hd : Δ ∈ Icc d.p.τ (d.p.tierBudget 179000))
    (hc : Close d v.slowT e.plot t Δ) : Match d v e t Δ := by
  obtain ⟨π, p, hv', hcurl, hreg, _⟩ := h.visc_ready st hv ht hb
  have cmp := Comparing.mk hv' (h.ideal_ready st he ht hb') hd hc
  exact ⟨_, _, cmp.closeMap hs, cmp.mass, π, hreg, hcurl, cmp.impulse⟩

/-! ### Upgrading endpoint comparison -/

/-- Ledger error range. -/
def range (b : TierBudgets) := Icc (b.Rs ^ (-1e-16 : ℝ)) b.mixed⁻¹

lemma window {b : TierBudgets} {ε : ℝ} (he : ε ∈ range b) :
    ε ^ 8 ∈ Icc b.τ (b.tierBudget 179000) := by
  constructor <;> payfund [he.1, he.2]

/-- Interpolate to get packet discrepancy, in jets at viscous length. -/
lemma Comparing.upgrade {ε : ℝ} (h : Comparing k f e π ψ p q (ε ^ 8))
    (hs : Saving g.p k) (he : ε ∈ range g.p) (ht : g.t = g.d.f)
    (hr : g.R ≤ g.cash 180100) :
    JetBoundOn k 1 g.V⁻¹ (p - q) univ ε := by
  have l (x) : ‖(p - q) x‖ ≤ ε ^ 6 := by
    refine (h.diff x).trans ?_
    unfold rate
    payfund [hr, h.deep, he.1, he.2]

  intro x _
  have j : JetBoundOn (2 * k) 1 g.V⁻¹ (p - q) (closedBall x g.V⁻¹) (g.cash 182100) := fun y _ =>
    (((h.left.jet ht y trivial).sub (h.right.jet ht y trivial)).order
      (by unfold order; omega)).weaken (by payfund [])
  have hi : 0 ≤ interpCost 1 ^ (2 * k) := pow_nonneg (interpCost_pos 1).le _
  exact (j.interp_half (by payfund []) (fun y _ => l y)).weaken
    (by payfund [he.1, he.2, hs.interp, hi])

/-! ### Graph and readout on the core -/

def Grid.inner (g : Grid) := {x : R3 | 0.84 < g.b.hot x}

lemma Grid.Good.nearInner (h : g.Good) {x : R3} (hx : x ∈ g.b.core) :
    box x g.v 50 ⊆ g.inner := by
  intro y hy
  change 0.99 ≤ g.b.hot x at hx
  exact lt_of_lt_of_le (by linarith only [hx]) (h.margin hy)

lemma Grid.Good.inner_core (h : g.Good) {x : R3} (hx : x ∈ g.b.core) :
    g.inner ∈ 𝓝 x := mem_of_superset (Grid.Good.box_nhds ..) (h.nearInner hx)

lemma Grid.in_lit {x : R3} (hx : x ∈ g.inner) : x ∈ g.lit := by
  change 0.84 < g.b.hot x at hx
  change 0.1 ≤ g.b.hot x
  linarith only [hx]

lemma Grid.Good.in_hot (h : g.Good) {x : R3} (hx : x ∈ g.inner) :
    0.84 < g.fire (g.F x) := (h.fire_in (Grid.in_lit hx)).symm ▸ hx

/-- Read through the symbol with no tails. -/
lemma Ready.inner (h : Ready k f π p) {x : R3} (hx : x ∈ g.inner) :
    p (g.F x) = f.leaf 0 x :=
  (h.reads.hot _ (h.wet.grid.in_hot hx)).trans
    (h.wet.core_F (h.wet.grid.dom (Grid.in_lit hx)))

lemma Grid.Good.reference_inner (h : g.Good) {x : R3} (hx : x ∈ g.inner) (s : State) :
    g.refSym x s = (g.F x, g.L x) := by
  have hd := h.dom (Grid.in_lit hx)
  have hm := (h.hot (u := 81) ((show ((81 : ℝ) + 1) / 100 < 0.84 by norm_num).trans
    (h.in_hot hx))).1
  rw [Grid.refSym, Grid.brush_in _ hd, hm]
  dsimp only
  rw [one_smul, Grid.point, Grid.frame, Grid.clip_eq _ hd, Grid.clip_eq _ hd]

/-- Exact registration identity on the readout region,
posed starting from a *flat* label. -/
lemma Fluid.Wet.graph (h : Full k f 0) {x : R3} (hx : x ∈ g.b.core) :
    let y := f.plot.forward g.q 0 g.t x
    y ∈ g.chart.dom ∧ f.warp 0 (g.F y) = g.F x := by
  intro y
  have hl := Grid.in_lit (mem_of_mem_nhds (h.grid.inner_core hx))
  have hy : y ∈ g.inner := h.grid.nearInner hx (by
    have hs := (h.read h.turn.1).small _ hl
    change ‖f.ℓ 0 (g.F x)‖ ≤ g.R ^ (-3.2 : ℝ) at hs
    change ‖vertScale g.v⁻¹ (x + f.ℓ 0 (g.F x) • ez - x)‖ ≤ 50
    rw [add_sub_cancel_left, map_smul, vertScale_ez, norm_smul, norm_smul, norm_ez]
    payfund [h.grid.deep, hs])
  refine ⟨h.grid.dom (Grid.in_lit hy), ?_⟩
  have hz : f.z 0 y = x := f.z_back 0 ▸ (h.read h.turn.1).left hl
  rw [h.warp_point (by exact lt_trans (by norm_num) (show 0.84 < g.b.hot y from hy)),
    Fluid.point, hz]

lemma Fluid.Wet.registration {d : Rigging} {f : Fluid (last d)} (h : Full k f 0) :
    Registration d.p d.plan k h.equiv := by
  have hk : (k : ℕ∞ω) + 1 ≤ order k := by
    exact_mod_cast (show k + 1 ≤ order k by unfold order; omega)
  refine ⟨?_, fun _ hx hy => (h.support hx hy).1, h.warp_contDiff.of_le hk,
    h.warpInv_contDiff.of_le hk⟩
  change IsPer d.L (fun x => x + f.step 0 x - x)
  simpa only [add_sub_cancel_left] using! h.step_per

end

end VorticityPreparation.LayerGeneration.Reg

end

end OAI.MathematicalPhysics.NavierStokes
