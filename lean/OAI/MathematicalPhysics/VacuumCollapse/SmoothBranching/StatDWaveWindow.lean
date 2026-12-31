module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave.Brew
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatCNice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatOptics
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord

/-!
# Window estimates for half-wave ingredients

The local estimates are proved in a moving window in chart coordinates.
The window follows the spatial base at cost q, and time at cost D q,
with q possibly large: the metric perturbation can be fast. These
estimates can then be used on elementary symbols, the actual principal
data, the first-order system, or the elliptic supplement.

The comparisons between exact and polynomial data assembled here
are important: compass variation has quadratic remainder; and the
panel estimate has a parity improvement (even in fast windows). The
latter uses the expansion through the subprincipal term of the
differential system, after two-scale row zoom.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option maxHeartbeats 20000

noncomputable section

namespace Stat.D.Wave
open scoped VacuumCollapse.Extensions.Matrix

open Matrix EAlg Render Micro Ultra Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "T" => V 4
local notation "X" => V 3
local notation "M" => Mat 10 10

@[expose] public section

variable {E Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Window geometry -/

structure Climate [Freq] (s : Hy Scene) (b : Budget) (q : Hy ℝ) (u : Hy Tensor) : Prop where
  lo : sharp ≤ b
  sub : b ≤ subpow
  one : Ev (1 ≤ q)
  sep : q ≲[b] s.p
  live : Live s
  cn : CNice b q s.p⁻¹ u

variable [Freq] {s : Hy Scene} {b : Budget} {q : Hy ℝ} {u : Hy Tensor}

namespace Climate
variable (h : Climate s b q u)
include h

theorem valid : Chart.Valid s.c := h.live.valid
theorem high : High s.p := h.live.high
theorem works : Ev s.c.Works := h.valid.works

theorem huge : s.p⁻¹ ≺[b] 1 := by fgrow [h.high.pos,h.high.large,h.sub]
theorem ε : s.p⁻¹ ≲[b] 1 := by fgrow [h.huge]
theorem ε₀ : s.p⁻¹ ≲[sharp] 1 := by fgrow [h.huge,h.lo]
theorem ne : Ev (q ≠ 0) := h.one.mono fun he => (zero_lt_one.trans_le he).ne'
theorem lower : 1 ≲[b] q := by fgrow [h.one]
theorem inv : q⁻¹ ≲[b] 1 := by fgrow [h.one]
theorem inv₀ : q⁻¹ ≲[sharp] 1 := by fgrow [h.one]

end Climate

structure Window (s : Hy Scene) (b : Budget) (q : Hy ℝ) (u : Hy Tensor)
    (Y : Hy (Z → T)) : Prop extends Climate s b q u where
  zone : Ev (Y 0 ∈ s.c.zone 1)
  natural : AllJetAt b q⁻¹ (fun z => Stat.stretch s.c.D (Y z) - Stat.stretch s.c.D (Y 0)) 0

namespace Window

variable {Y : Hy (Z → T)} (h : Window s b q u Y)
include h

section

local notation "W" => fun z => Stat.stretch s.c.D (Y z)
local notation "σ" => Stat.stretch s.c.D⁻¹

theorem movement : AllJetAt b 1 (fun z => (W) z - (W) 0) 0 :=
  h.natural.mono h.inv

private theorem cancel : Ev (∀ z, σ ((W) z) = Y z) :=
  h.valid.dPos.mono fun hd _ => inv_stretch_stretch hd.ne' _

private theorem natural_zone : Ev (σ ((W) 0) ∈ s.c.zone 1) := by
  filter_upwards [h.cancel,h.zone] with _ he hh
  rwa [he]

theorem chart {f : Hy (T → E)}
    (hf : AllJetAt sharp 1 (f ∘ σ) ((W) 0)) :
    AllJetAt b 1 (fun z => f (Y z)) 0 :=
  ((hf.mono_budget h.lo).comp_centered (f := W) h.movement).congr
    (h.cancel.mono fun he => .of_forall fun z => congrArg f (he z).symm)

theorem y : AllJetAt b 1 Y 0 :=
  h.chart (f := id) (h.valid.stretch_jet h.natural_zone)

theorem rho : AllJetAt b 1 (fun z => s.c.rho (Y z)) 0 :=
  h.chart (h.valid.rho_jet h.natural_zone)

theorem tau : AllJetAt b 1 (fun z => s.c.tau (Y z 0)) 0 :=
  h.chart (f := fun y => s.c.tau (y 0)) (h.valid.tau_jet _)

theorem J (i : Ix) : AllJetAt b 1 (fun z => s.c.J (Y z) i) 0 :=
  h.chart (f := fun y => s.c.J y i) (h.valid.Jrow_jet h.natural_zone i)

theorem cut {a d : ℝ} (hw : Chart.Width a d) :
    AllJetAt b 1 (fun z => s.c.cut a d (Y z)) 0 :=
  h.chart (h.valid.cut_jet hw _)

local notation "x" z:max => s.c.phys s.j (Y z)

theorem displacement :
    AllJetAt b (rad (x 0) * q⁻¹) (fun z => x z - x 0) 0 := by
  have hp : AllJetAt b (rad (x 0)) (s.c.phys s.j ∘ σ) ((W) 0) :=
    ((h.valid.phys_jet h.natural_zone s.j).mono_budget h.lo).mono
      (.of_ev_eq (h.cancel.mono fun he => by rw [he]))
  have ha := h.natural.comp_sub_centered (h := s.c.phys s.j ∘ σ)
    (g := fun _ => (W) 0) h.movement
    (by simp only [sub_self]; exact .zero)
    (fun _ hw => hp.congr_point (hw.mono fun hw => by symm; simpa using hw))
  exact ha.congr (h.cancel.mono fun he => .of_forall fun z => by
    simp only [Function.comp_apply, he])

end

local notation "x" z:max => s.c.phys s.j (Y z)

theorem away : Ev (x 0 ≠ 0) :=
  (h.works.and h.zone).mono fun a => a.1.phys_ne a.2 _

theorem cont : Ev (ContinuousAt Y 0) :=
  (h.y 0).cd.mono fun h => h.continuousAt

theorem nonzero : Ev (∀ᶠ z in 𝓝 0, x z ≠ 0) :=
  (h.cont.and h.away).mono fun a =>
    (((s.c.contDiff_phys (n := 0) s.j).continuous.continuousAt).comp a.1).eventually_ne a.2

theorem view {A : Hy ℝ} {f : Hy (T → E)} (hf : CNice b q A f) :
    AllJetAt b A (fun z => f (x z)) 0 := by
  refine NiceAt.one_iff.mp ((hf.niceAt h.away).comp_center (f := fun z => x z)
    ((h.ne.and (rad_ne h.away)).mono fun a => div_ne_zero a.1 a.2)
    (NiceAt.one_iff.mpr (h.displacement.mono (by fgrow []))))

theorem soft {f : Hy (T → E)} (hf : CNice sharp 1 1 f) :
    AllJetAt b 1 (fun z => f (x z)) 0 :=
  h.view ((hf.mono_budget h.lo).mono_freq (.of_forall one_ne_zero) h.lower)

end Window

/-! ## Physical row comparison -/

namespace Scene

variable (s : Scene) (u : Tensor)

def met := s.d.g + u

def A (x : T) := Gravity.linA (s.met u x) (s.d.block x)
def B (x : T) := Gravity.linB (rj1 (s.met u) x) (rj1 s.d.block x)

def moved (x : T) := (s.d.row x).shift (jPhys u x)

structure Safe : Prop where
  cg : Cyl.IsCd 2 s.d.g
  cb : Cyl.IsCd 2 s.d.block
  cu : Cyl.IsCd 2 u
  pair (x : T) : x ≠ 0 → GoodPair (s.met u x) (s.d.block x)
  regular (x : T) : x ≠ 0 → (s.d.row x).Regular

namespace Safe

omit [Freq]

variable {s u} (h : Safe s u)
include h

theorem jet (x : T) : (s.moved u x).g.toWJ = rj2 (s.met u) x := by
  change ((s.d.row x).g + jPhys u x).toWJ = _
  rw [Jets.toWJ_add, Core.row_g, Jets.toWJ_ofWJ, phys_wj h.cu, met, rj2_add h.cg h.cu]

theorem val (x : T) : (s.moved u x).g0 = s.met u x :=
  congrArg (fun z => z.1.1) (h.jet x)

omit h in
theorem block (x : T) : (s.moved u x).b0 = s.d.block x :=
  s.d.row_b0 x

theorem A (x : T) : (s.moved u x).A = s.A u x := by
  rw [RowArg.A, h.val, block]
  rfl

theorem B (x : T) : (s.moved u x).B = s.B u x := by
  rw [RowArg.B, h.jet, show (s.moved u x).b = rj2 s.d.block x from s.d.row_b x]
  rfl

theorem shifted {x : T} (hx : x ≠ 0) : (s.moved u x).Regular := by
  apply RowArg.Admissible.regular
  constructor
  · rw [h.val]; exact (h.pair x hx).sliced
  rw [block]
  exact (h.pair x hx).pos

end Safe
end Scene

namespace Climate

variable (h : Climate s b q u)
include h

theorem bg : Background s.d := h.live.bg

theorem metric {x : Hy T} (hx : Ev (x ≠ 0)) :
    Halo 2 {a | Sliced (EAlg.mat a)} (s.met u x) :=
  (h.bg.metric hx).perturb (by
    simp only [Scene.met, Pi.add_apply, dist_eq_norm, add_sub_cancel_left]
    fgrow [h.cn.val x, h.huge, h.lo])

theorem safe : Ev (s.Safe u) := by
  have hh : Ev (∀ x, x ≠ 0 → GoodPair (s.met u x) (s.d.block x) ∧ (s.d.row x).Regular) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    filter_upwards [(h.metric hx).mem open_metric,h.bg.row_mem hx] with _ hm hr
    exact ⟨⟨hm, (s.d.row_b0 x) ▸ hr.pos⟩, hr.regular⟩
  filter_upwards [hh,h.bg.g.cd (.of_forall one_ne_zero) 2, h.bg.block.cd (.of_forall one_ne_zero) 2,
    h.cn.cd h.ne 2] with _ hh hg hb hu
  simp only [Nat.cast_ofNat] at hg hb hu
  exact ⟨hg,hb,hu,fun x hx => (hh x hx).1,fun x hx => (hh x hx).2⟩

end Climate

section

omit [Freq]

/-- Joint smoothness domain control and jet estimate. -/
structure Secured (b : Budget) (S : Set E) (f : Hy (Z → E)) : Prop where
  lo : sharp ≤ b
  jet : AllJetAt b 1 f 0
  halo : Halo 2 S (f 0)

namespace Secured

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : Set E} {U : Set F} {f : Hy (Z → E)} {g : Hy (Z → F)}

theorem prod (hf : Secured b S f) (hg : Secured b U g) :
    Secured b (S ×ˢ U) (fun z => (f z,g z)) :=
  ⟨hf.lo,hf.jet.prodMk hg.jet,hf.halo.prod hg.halo⟩

theorem read (hf : Secured b S f) (m : E → F) (hm : ∀ x ∈ S, ContDiffAt ℝ ∞ m x) :
    AllJetAt b 1 (fun z => m (f z)) 0 :=
  hf.jet.comp_left ((hf.halo.allJetAt hm).mono_budget hf.lo)

theorem map (hf : Secured b S f) (m : E → F) (hm : ∀ x ∈ S, ContDiffAt ℝ ∞ m x)
    (hs : Set.MapsTo m S U) :
    Secured b U (fun z => m (f z)) :=
  ⟨hf.lo,hf.read m hm,hf.halo.map (fun _ hx => (hm _ hx).continuousAt) hs⟩

theorem const (hb : sharp ≤ b) {a : Hy ℝ} (ha : a ≲[sharp] 1) :
    Secured b Set.univ (fun _ : Z => a) :=
  ⟨hb, .const (by fgrow [hb,ha]), .univ_of_norm (by fgrow [ha])⟩

end Secured
end

namespace Window

variable {Y : Hy (Z → T)} (h : Window s b q u Y)
include h

local notation "x" z:max => s.c.phys s.j (Y z)
local notation "row" z:max => s.d.row (x z)
local notation "rs" z:max => RowArg.scale q⁻¹ (row z)
local notation "ws" z:max => Jets.scale q⁻¹ (jPhys u (x z))

theorem metric₀ : AllJetAt b 1 (fun z => s.d.g (x z)) 0 :=
  h.soft h.bg.g

theorem block : AllJetAt b 1 (fun z => s.d.block (x z)) 0 :=
  h.soft h.bg.block

protected theorem dir : AllJetAt b 1 (fun z => dir (x z)) 0 :=
  h.soft cnice_dir

theorem met : AllJetAt b 1 (fun z => s.met u (x z)) 0 :=
  h.metric₀.add ((h.view h.cn).mono h.ε)

theorem sec : Secured b {r : RowArg | r.Admissible} (fun z => row z) :=
  ⟨h.lo,h.soft h.bg.row,h.bg.row_halo h.away⟩

theorem scaled {a : Hy ℝ} (ha : a ≲[sharp] 1) :
    Secured b {r : RowArg | r.Admissible} (fun z => (row z).scale a) :=
  ((Secured.const h.lo ha).prod h.sec).map (Function.uncurry RowArg.scale)
    (fun _ _ => RowArg.scale_cd.contDiffAt)
    (fun _ h => RowArg.Admissible.scale h.2 _)

protected theorem kick : AllJetAt b s.p⁻¹ (fun z => ws z) 0 :=
  h.view (h.cn.phys_inv h.lower)

theorem kicked : Secured b Set.univ (fun z => ws z) :=
  ⟨h.lo,h.kick.mono h.ε, .univ_of_norm (by fgrow [h.kick.val,h.huge,h.lo])⟩

theorem shifted : Secured b {r : RowArg | r.Admissible}
    (fun z => (rs z).shift (ws z)) := by
  have g := h.scaled h.inv₀
  let L : Jets ℝ →L[ℝ] RowArg := (ContinuousLinearMap.id ..).prod 0
  have e (r : RowArg) (w : Jets ℝ) : r.shift w = r + L w :=
    Prod.ext rfl (add_zero _).symm
  simp only [e]
  have w := h.kick.map L
  refine ⟨h.lo,g.jet.add (w.mono h.ε),g.halo.perturb ?_⟩
  simp only [dist_eq_norm, add_sub_cancel_left]
  fgrow [w.val,h.huge,h.lo]

theorem moved : Secured b {r : RowArg | r.Admissible}
    (fun z => (s.moved u (x z)).scale q⁻¹) := by
  simp only [Scene.moved, ← Panel.shift_scale]
  exact h.shifted

theorem top : AllJetAt b 1 (fun z => Chief.top (s.A u (x z))) 0 :=
  (h.moved.read (fun r => Chief.top r.A) (fun _ hr =>
    Chief.top_cd (RowArg.Admissible.regular hr).A_cd)).congr
      (h.safe.mono fun hs => .of_forall fun _ => by simp only [RowArg.A_scale, hs.A])

theorem B [Gravity.API] : AllJetAt b q (fun z => s.B u (x z)) 0 := by
  have l := h.moved.read RowArg.B (fun _ hr => (RowArg.Admissible.regular hr).B_cd)
  refine ((l.const_smul (.refl q)).mono (by fgrow [])).congr ?_
  filter_upwards [h.safe,h.ne,h.nonzero] with _ hs hn he
  exact he.mono fun _ hx => by simp only [(hs.shifted hx).B_scale, smul_inv_smul₀ hn, hs.B]

theorem low [Gravity.API] :
    AllJetAt b q (fun z => Chief.lower (s.B u (x z)) (dir (x z))) 0 :=
  let g := (h.B.prodMk (h.dir.mono h.lower)).map Panel.low
  g

theorem insert :
    AllJetAt b 1 (fun z => insertLin (rs z) (ws z)) 0 :=
  ((h.scaled h.inv₀).prod h.kicked).read (Function.uncurry insertLin)
    (fun _ hr => (insertLin_cd (RowArg.Admissible.regular hr.1) _).of_le le_top)

theorem small : q/s.p ≲[b] 1 := by fgrow [h.sep]

theorem gapRow_size :
    AllJetAt b ((q/s.p)^2) (fun z => gapRow (rs z).g (ws z)) 0 := by
  have g := h.scaled h.inv₀
  have a := g.map Prod.fst (fun _ _ => contDiffAt_fst)
    (U := {j : Jets ℝ | j.Regular}) (fun _ hr => (RowArg.Admissible.regular hr).reg)
  exact (gap_jet (g := fun z => (rs z).g) h.lo a.halo a.jet h.kick h.huge).mono (by fgrow [h.lower])

end Window

/-- Physical panel discrepancy after two terms. -/
def Scene.tail (s : Scene) (u : Tensor) (x : T) : Square ℂ :=
  panel s.p s.d u x - (cx (Chief.top (s.A u x)) + ih s.p • cx (Chief.lower (s.B u x) (dir x)))

section

omit [Freq]
variable {I J : Type} [Fintype I] [Fintype J]
  {f : Hy (Z → CM I J)} {p A : Hy ℝ}

theorem jet_ih (p : Hy ℝ) (hf : AllJetAt b A f 0) :
    AllJetAt b (p⁻¹ * A) (fun z => ih p • f z) 0 :=
  (((hf.map (ContinuousLinearMap.lsmul ℝ ℂ (-Complex.I))).const_smul (.refl p⁻¹))).congr
    (.of_forall (.of_forall fun _ => smul_assoc _ _ _))

end

namespace Window

variable {Y : Hy (Z → T)} (h : Window s b q u Y)
include h

local notation "x" z:max => s.c.phys s.j (Y z)
local notation "row" z:max => s.d.row (x z)
local notation "rs" z:max => RowArg.scale q⁻¹ (row z)
local notation "ws" z:max => Jets.scale q⁻¹ (jPhys u (x z))

section
variable [Gravity.API] [Gravity.StressAPI]

local notation "μ" => q / s.p

omit h [Freq] [Gravity.API] [Gravity.StressAPI] in
private theorem tail_aux
    {a : Hy (Z → Square ℝ)} {l t : Hy (Z → Square ℂ)} {m : Hy ℝ}
    (hm : m ≲[b] 1) (ha : AllJetAt b (m^2) a 0) (hl : AllJetAt b (m^3) l 0)
    (he : Ev (t =ᶠ[𝓝 0] fun z => cx (a z) + l z)) :
    AllJetAt b (m^2) t 0 ∧ AllJetAt b (m^3) (fun z => t z - bar (t z)) 0 := by
  have p : AllJetAt b (m^2) (fun z => cx (a z) + l z) 0 :=
    (ha.map cx).add (hl.mono (by fgrow [hm]))
  refine ⟨p.congr he, ?_⟩
  exact (hl.sub (hl.map bar)).congr (he.mono fun he => he.mono fun z hz => by
    dsimp only at hz ⊢; rw [hz, map_add, bar_cx, add_sub_add_left_eq_sub])

theorem tail :
    AllJetAt b (μ^2) (fun z => s.tail u (x z)) 0 ∧
    AllJetAt b (μ^3) (fun z => s.tail u (x z) - bar (s.tail u (x z))) 0 := by
  let g : Hy (Z → C1) := fun z => gapRow (rs z).g (ws z)
  let a : Hy (Z → Square ℝ) := fun z =>
    Panel.land₂ (g z) + μ^2 • Panel.land₀ (insertLin (rs z) (ws z))
  let l : Hy (Z → Square ℂ) := fun z =>
    μ • (-Complex.I) • cx (Panel.land₁ (g z))
  have ha : AllJetAt b (μ^2) a 0 :=
    (h.gapRow_size.map Panel.land₂).add
      (((h.insert.map Panel.land₀).const_smul (.refl _)).mono (by fgrow []))
  have hl : AllJetAt b (μ^3) l 0 :=
    ((((h.gapRow_size.map Panel.land₁).map cx).map
      (ContinuousLinearMap.lsmul ℝ ℂ (-Complex.I))).const_smul (.refl μ)).mono
      (by fgrow [])
  have he : Ev ((fun z => s.tail u (x z)) =ᶠ[𝓝 0] fun z => cx (a z) + l z) := by
    filter_upwards [h.safe,h.nonzero,h.ne] with _ hs hx hn
    filter_upwards [hx] with z hx
    rw [Scene.tail, ← hs.A, ← hs.B]
    dsimp only [a,l,g,Scene.moved,panel]
    rw [Panel.zoom (show s.p⁻¹ = μ * q⁻¹ by
      rw [div_eq_mul_inv, mul_comm q, mul_assoc, mul_inv_cancel₀ hn, mul_one])
      (hs.regular _ hx) (hs.shifted hx), smul_assoc μ, map_add, map_smul]
    rw [add_assoc, add_assoc, add_sub_cancel_left, ← add_assoc, add_right_comm]
  exact tail_aux h.small ha hl he

theorem error :
    AllJetAt b μ (fun z => panel s.p s.d u (x z) - cx (Chief.top (s.A u (x z)))) 0 :=
  ((h.tail.1.mono (by fgrow [h.small])).add
    ((jet_ih s.p (h.low.map cx)).mono (by fgrow []))).congr
    (.of_forall (.of_forall fun _ => by dsimp only [Scene.tail]; abel))

protected theorem panel :
    AllJetAt b 1 (fun z => panel s.p s.d u (x z)) 0 := by
  simpa only [sub_add_cancel] using (h.error.mono h.small).add (h.top.map cx)

end

end Window

section

omit [Freq]

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.AllJetAt.times_one {f g : Hy (Z → ℝ)} (hf : AllJetAt b 1 f 0)
    (hg : AllJetAt b 1 g 0) : AllJetAt b 1 (fun z => f z * g z) 0 := by
  simpa only [one_mul] using hf.mul hg

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.AllJetAt.weight_one {f : Hy (Z → ℝ)} {g : Hy (Z → E)} {A : Hy ℝ}
    (hf : AllJetAt b 1 f 0) (hg : AllJetAt b A g 0) :
    AllJetAt b A (fun z => f z • g z) 0 := by
  simpa only [one_mul] using hf.smul hg

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.AllJetAt.scale_one {g : Hy (Z → E)} {a A : Hy ℝ}
    (hg : AllJetAt b A g 0) (ha : a ≲[b] 1) :
    AllJetAt b A (fun z => a • g z) 0 := by
  simpa only [one_mul] using hg.const_smul ha

end
namespace Window

variable {Y : Hy (Z → T)} (h : Window s b q u Y)
include h

local notation "x" z:max => s.c.phys s.j (Y z)
local notation "row" z:max => s.d.row (x z)
local notation "rs" z:max => RowArg.scale q⁻¹ (row z)
local notation "ws" z:max => Jets.scale q⁻¹ (jPhys u (x z))

theorem K {ζ : Hy (Z → T)} (hz : AllJetAt b 1 ζ 0) :
    AllJetAt b 1 (fun z => Chief.K (s.A u (x z)) (s.c.rho (Y z)) (ζ z)) 0 := by
  unfold Chief.K
  exact h.top.add (.sum fun i _ => (h.rho.times_one (hz.apply i)).weight_one (.const (.const _)))

theorem Q (i : Ix) :
    AllJetAt b 1 (fun z => chartQ s.c (Y z) i) 0 := by
  unfold chartQ
  exact .sum fun j _ => (h.rho.times_one ((h.J j).apply i)).weight_one (.const (.const _))

theorem damp :
    AllJetAt b 1 (fun z => s.c.tau (Y z 0) • chartQ s.c (Y z) 0) 0 :=
  h.tau.weight_one (h.Q 0)

protected theorem drift {ξ : Hy (Z → T)} (hz : AllJetAt b 1 ξ 0) :
    AllJetAt b 1 (fun z => drift s.c (Y z) (ξ z)) 0 := by
  unfold drift
  exact .sum fun i _ => (hz.apply i).weight_one (h.Q i)

protected theorem shift {ξ : Hy (Z → X)} (hz : AllJetAt b 1 ξ 0) :
    AllJetAt b 1 (fun z => shift s.c (Y z) (ξ z)) 0 :=
  h.tau.times_one (.sum fun i _ =>
    ((h.y.map (spCLM 3)).apply i).times_one (hz.apply i))

theorem mass {ξ : Hy (Z → X)} (hz : AllJetAt b 1 ξ 0) (hm : ‖ξ 0‖ ≐[b] 1) :
    AllJetAt b 1 (fun z => s.m (Y z) (ξ z)) 0 := by
  have g := h.live.funded _ h.lo h.sub h.zone hm
  have k := h.movement.prodMk (hz.sub (.const hz.val))
  refine (k.comp_left (g.congr_point (.of_forall (by intro; rw [sub_self, sub_self]; rfl)))).congr ?_
  filter_upwards [h.valid.dPos] with _ hd
  exact .of_forall fun z => by
    dsimp only
    rw [← Chart.stretch_eq,map_sub,
      inv_stretch_stretch hd.ne', inv_stretch_stretch hd.ne',
      add_sub_cancel,add_sub_cancel]

end Window

/-! ## Compass estimates -/

section

variable {n : ℕ}

def Scene.bgPt (s : Scene) (y : T) (κ : V n) : Point n :=
  let x := s.c.phys s.j y
  coords (s.d.g x) (s.d.block x) (s.c.rho y) κ

theorem Climate.located (h : Climate s b q u) {y : Hy T} (hy : Ev (y ∈ s.c.zone 1))
    {κ : Hy (V n)} (hk : ‖κ‖ ≐[b] 1) :
    Located b (s.bgPt y κ) := by
  have hx := (h.works.and hy).mono fun a => a.1.phys_ne a.2 s.j
  have hr : ‖s.c.rho y‖ ≐[sharp] 1 := by fgrow [h.valid.rho_bound hy]
  exact ⟨h.lo,
    ((h.bg.metric hx).prod (h.bg.blockPos hx)).mono (fun _ a => ⟨a.1,a.2⟩),
    (Halo.univ_of_norm hr.1).punctured hr.2, hk⟩

theorem Window.bgPt {Y : Hy (Z → T)} (h : Window s b q u Y)
    {κ : Hy (Z → V n)} (hk : AllJetAt b 1 κ 0) :
    AllJetAt b 1 (fun z => s.bgPt (Y z) (κ z)) 0 :=
  ((h.metric₀.prodMk h.block).prodMk h.rho).prodMk hk

end

def Scene.build (s : Scene) (y : T) (ξ : X) : Grain :=
  ⟨s.c,s.p,y,ξ,s.d.row (s.c.phys s.j y)⟩

def Grain.base (g : Grain) : Point 3 := g.pt g.r.g0

omit [Freq] in
theorem Scene.base (s : Scene) (y : T) (ξ : X) :
    (s.build y ξ).base = s.bgPt y (s.c.B⁻¹ • ξ) := by
  simp only [build, Grain.base, Grain.pt, Core.row_g0, Core.row_b0]
  rfl

structure Scope (s : Hy Scene) (b : Budget) (q : Hy ℝ) (u : Hy Tensor)
    (Y : Hy (Z → T)) (ξ : Hy (Z → X)) : Prop extends Window s b q u Y where
  xi : AllJetAt b 1 ξ 0
  freq : ‖ξ 0‖ ≐[b] 1

namespace Scope
variable {Y : Hy (Z → T)} {ξ : Hy (Z → X)} (h : Scope s b q u Y ξ)
include h

local notation "g" z:max => s.build (Y z) (ξ z)
local notation "x" z:max => s.c.phys s.j (Y z)
local notation "k" z:max => s.c.B⁻¹ • ξ z

theorem wave : ‖k 0‖ ≐[b] 1 := by
  simp only [norm_smul]
  fgrow [h.valid.bSize,h.lo,h.freq]

theorem loc : Located b ((g 0).base) := by
  simp only [Scene.base]; exact h.located h.zone h.wave

theorem base : AllJetAt b 1 (fun z => (g z).base) 0 := by
  simp only [Scene.base]
  exact h.bgPt (h.xi.scale_one (by fgrow [h.valid.bSize,h.lo]))

variable [PolarBase]

theorem basic : AllJetAt b 1 (fun z => (g z).basic) 0 :=
  h.base.comp_left h.loc.orient_jet

def leanOn : (Point 3 →L[ℝ] Compass) →L[ℝ] Ten ℝ →L[ℝ] Compass :=
  (ContinuousLinearMap.compL ℝ _ _ _).flip kick

theorem slope : AllJetAt b 1 (fun z => (g z).slope) 0 :=
  let a := (h.base.comp_left h.loc.orient_jet.fderiv).map leanOn
  a

theorem actual :
    AllJetAt b 1 (fun z => orient ((g z).base + kick (u (x z)))) 0 := by
  have e := h.loc.orient_booth.comp_sub («g» := fun z => (g z).base) h.base
    ((h.view h.cn).map kick) h.huge
  have d := h.base.comp_left h.loc.orient_jet
  simpa only [sub_add_cancel] using (e.mono h.ε).add d

theorem flat :
    AllJetAt b ((q/s.p)^2) (fun z =>
      (g z).flat (u (x z)) - orient ((g z).base + kick (u (x z)))) 0 :=
  let e := h.loc.orient_booth.taylor («g» := fun z => (g z).base) h.base
    ((h.view h.cn).map kick) h.huge
  e.mono (by fgrow [h.lower])

end Scope

/-! ## Editing -/

section

variable {F : Type} [NormedAddCommGroup F]
omit [NormedSpace ℝ E]

theorem tinyPair {x x' : Hy E} {y y' : Hy F}
    (h : Tiny (dist x x')) (k : Tiny (dist y y')) :
    Tiny (dist (x,y) (x',y')) := by
  simp only [Prod.dist_eq]
  have a : Ev (0 ≤ max (dist x x') (dist y y') ∧
      max (dist x x') (dist y y') ≤ dist x x' + dist y y') :=
    .of_forall ⟨le_max_of_le_left dist_nonneg, max_le (le_add_of_nonneg_right dist_nonneg)
      (le_add_of_nonneg_left dist_nonneg)⟩
  fgrow [h,k,a]

theorem tinyRefl (x : Hy E) : Tiny (dist x x) := by
  simp only [dist_self]
  exact Tiny.zero

end

theorem Edit.bgPt (e : Edit) {n : ℕ} (y : Hy T) (κ : Hy (V n)) :
    Tiny (dist (e.s.bgPt y κ) (e.next.bgPt y κ)) :=
  tinyPair (tinyPair (tinyPair (e.nudge.g _) (e.nudge.block _)) (tinyRefl _)) (tinyRefl _)

/-- Close readings of a grain. -/
structure Glint (g g' : Hy Grain) : Prop where
  row : Tiny (dist g.r g'.r)
  y : Twins g.y g'.y
  ξ : Twins g.ξ g'.ξ
  ε : Twins g.p⁻¹ g'.p⁻¹
  rho : Twins (g.c.rho g.y) (g'.c.rho g'.y)
  tau : Twins (g.c.tau (g.y 0)) (g'.c.tau (g'.y 0))
  b : Twins g.c.B⁻¹ g'.c.B⁻¹
  J (i j : Ix) : Twins (g.c.J g.y i j) (g'.c.J g'.y i j)

namespace Scope

variable [Later] {Y : Hy (Z → T)} {ξ : Hy (Z → X)} (h : Scope s subpow q u Y ξ)
local notation "bud" => s.build (Y 0) (ξ 0)

include h
variable {g : Hy Grain}

theorem point (p : Glint bud g) :
    Tiny (dist (bud).base g.base) := by
  have a := h.sec.halo
  exact tinyPair (tinyPair (tinyPair
      (p.row.image_halo a (fun _ _ => RowArg.g0_cd.contDiffAt))
      (p.row.image_halo a (fun _ _ => RowArg.b0_cd.contDiffAt))) p.rho.near)
    (p.b.smul p.ξ).near

theorem weigh (p : Glint bud g) :
    Tiny (dist (bud).weigh g.weigh) := by
  have a := ((Secured.const h.lo h.ε₀).prod h.sec).halo
  have t := (tinyPair p.ε.near p.row).image_halo a (fun _ _ => RowArg.scale_cd.contDiffAt)
  exact t

end Scope

omit [NormedSpace ℝ E] in
private theorem glintSum {I : Type} {f g : I → Hy E}
    (h : ∀ i, Twins (f i) (g i)) (l : Finset I) :
    Twins (∑ i ∈ l, f i) (∑ i ∈ l, g i) := by
  classical
  induction l using Finset.induction_on with
  | empty => simpa using Twins.std (0 : E)
  | @insert i l hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

namespace Glint

variable {g g' : Hy Grain} (p : Glint g g')
include p

protected theorem shift : Twins g.shift₀ g'.shift₀ := by
  have d := (p.y.map (spCLM 3)).bil (finite₂ (dotProductBilin ℝ ℝ)) p.ξ
  exact p.tau.smul d

theorem factor (i j : Ix) : Twins (g.factor i j) (g'.factor i j) :=
  p.rho.smul (p.J i j)

theorem Q (i : Ix) : Twins (g.Q i) (g'.Q i) :=
  glintSum (fun j => (p.factor j i).smul (.std (post j))) Finset.univ

theorem damp : Twins g.damp g'.damp :=
  p.tau.smul (p.Q 0)

theorem move : Twins g.move g'.move := by
  let L : X →L[ℝ] T := (txCLE 3).toContinuousLinearMap.comp (ContinuousLinearMap.inr ..)
  exact glintSum (fun i => ((p.ξ.map L).map (ContinuousLinearMap.proj i)).smul (p.Q i)) Finset.univ

end Glint

end

@[expose] public section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Grain ingredient estimates needed for the pantry. -/
structure Crop (f : Grain → E) : Prop where
  jet [Freq] [Later] {s : Hy Scene} {b : Budget} {q : Hy ℝ} {u : Hy Tensor}
    {Y : Hy (Phase → T)} {ξ : Hy (Phase → X)} :
    Scope s b q u Y ξ → AllJetAt b 1 (fun z => f (s.build (Y z) (ξ z))) 0
  edit [Freq] [Later] {s : Hy Scene} {q : Hy ℝ} {u : Hy Tensor}
    {Y : Hy (Phase → T)} {ξ : Hy (Phase → X)} {g : Hy Grain} :
    Scope s subpow q u Y ξ → Glint (s.build (Y 0) (ξ 0)) g →
    Tiny (dist (f (s.build (Y 0) (ξ 0))) (f g))

namespace Crop

theorem basic [PolarBase] : Crop Grain.basic where
  jet h := h.basic
  edit h p := h.loc.orient_booth.image (h.point p)

theorem slope [PolarBase] : Crop Grain.slope where
  jet h := h.slope
  edit h p := by
    have v := h.loc.orient_booth.fderiv
    have t : Twins _ _ :=
      ⟨by fgrow [v.jet.val, subpow_le_poly], v.image (h.point p)⟩
    exact (t.map Scope.leanOn).2

theorem bodyOf (F : RowArg → E) (hf : ∀ x : RowArg, x.Admissible → ContDiffAt ℝ ∞ F x) :
    Crop (fun g => F g.weigh) where
  jet h := (h.scaled h.ε₀).read F hf
  edit h p := (h.weigh p).image_halo (h.scaled h.ε₀).halo hf

theorem body : Crop Grain.body := bodyOf lin fun _ h => h.lin_cd

theorem body₂ : Crop Grain.body₂ := bodyOf _ fun _ h => h.quad_cd
theorem body₃ : Crop Grain.body₃ := bodyOf _ fun _ h => h.cubic_cd

protected theorem shift : Crop Grain.shift₀ where
  jet h := h.shift h.xi
  edit _ p := p.shift.near

protected theorem dir : Crop Grain.dir where
  jet h := h.sec.jet.snd.snd.fst
  edit h p :=
    p.row.image_halo h.sec.halo (fun _ _ => contDiffAt_snd.snd.fst)

theorem factor (i r : Ix) : Crop (fun g => g.factor i r) where
  jet h := h.rho.times_one ((h.J i).apply r)
  edit _ p := (p.factor i r).near

theorem Q (i : Ix) : Crop (fun g => g.Q i) where
  jet h := h.Q i
  edit _ p := (p.Q i).near

theorem damp : Crop Grain.damp where
  jet h := h.damp
  edit _ p := p.damp.near

theorem move : Crop Grain.move where
  jet h := h.drift ((AllJetAt.zero.prodMk h.xi).map (txCLE 3).toContinuousLinearMap)
  edit _ p := p.move.near

end Crop

/-! ## Annular and spatial cutoffs -/

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {b : Budget}

theorem jet_transition (b : Budget) (x : Hy ℝ) :
    AllJetAt b 1 Real.smoothTransition x := by
  by_cases ha : Ev (x < 0)
  · refine AllJetAt.zero.congr (ha.mono fun ha => ?_)
    filter_upwards [gt_mem_nhds ha] with y hy
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
  by_cases hd : Ev (1 < x)
  · refine (AllJetAt.const (c := 1) (.const _)).congr (hd.mono fun hd => ?_)
    filter_upwards [lt_mem_nhds hd] with y hy
    exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
  refine .of_compact (s := Set.Icc 0 1) isCompact_Icc
    (fun _ _ => Real.smoothTransition.contDiff.contDiffAt) ?_
  filter_upwards [ev_not.mpr ha, ev_not.mpr hd] with _ ha hd
  exact ⟨not_lt.mp ha,not_lt.mp hd⟩

private theorem jet_trans {f : Hy (Z → ℝ)} (h : AllJetAt b 1 f 0) :
    AllJetAt b 1 (fun z => Real.smoothTransition (2 - 2 * f z)) 0 :=
  have a : AllJetAt b 1 (fun _ : Z => (2 : ℝ)) 0 := .const (.const _)
  (a.sub (a.times_one h)).comp_left (jet_transition _ _)

variable [Freq] {s : Hy Scene} {q : Hy ℝ} {u : Hy Tensor}

theorem Climate.band [Later] {n : ℕ} (h : Climate s b q u)
    {ξ : Hy (Z → V n)} (hx : AllJetAt b 1 (fun z => s.p⁻¹ • ξ z) 0)
    (hf : ‖s.p⁻¹ • ξ 0‖ ≐[b] 1) (a : ℝ) :
    AllJetAt b 1 (fun z => band s.c s.p a (ξ z)) 0 := by
  let r : Hy (Z → ℝ) := fun z => rad (s.p⁻¹ • ξ z)
  have hx0 : Ev (s.p⁻¹ • ξ 0 ≠ 0) :=
    (hf.2.nz (.of_forall one_ne_zero)).mono fun he => norm_ne_zero_iff.mp he
  have hn := rad_ne hx0
  have hm : r 0 ≐[b] 1 := by unfold r; fgrow [hf,radial (s.p⁻¹ • ξ 0)]
  have hr : AllJetAt b (r 0) r 0 :=
    hx.comp_left (NiceAt.one_iff.mp
      ((niceAt_rad hx0 (.refl 1)).mono_freq (hn.mono fun hn => div_ne_zero one_ne_zero hn)
        (by unfold r at hm; fgrow [hm])))
  have hi := (jet_inverse (f := r) hn hr).mono (B := 1) (by fgrow [hm])
  have hd : AllJetAt b 1 (fun _ : Z => (a * s.c.buffer)⁻¹) 0 :=
    .const (by fgrow [h.valid.buffer_strict])
  refine ((jet_trans (hd.times_one hi)).times_one
    (jet_trans (hd.times_one (hr.mono hm.1)))).congr ?_
  filter_upwards [hx0,h.high.pos,(hr 0).cd] with _ hx0 hp hc
  have hpos : 0 < r 0 := rad_pos_iff.mpr hx0
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hpos)] with z hz
  have eq : rad (ξ z) / s.p = r z := by
    rw [div_eq_inv_mul]; unfold r; rw [rad_smul, abs_of_pos (inv_pos.mpr hp)]
  rw [Wave.band, eq, ite_eq_right (not_le.mpr hz), div_eq_mul_inv]

section
omit [Freq]

theorem wrap_cell {w : T} (hw : ‖Cyl.wrap w‖ < 1/2) :
    Cyl.wrap =ᶠ[𝓝 w] fun y => y - w + Cyl.wrap w :=
  ((show ContinuousAt (fun y => ‖y - w‖ + ‖Cyl.wrap w‖) w by fun_prop).eventually
    (gt_mem_nhds (by simpa using hw))).mono fun _ hy => Chart.wrap_local hy

theorem wrap_cont {w : T} (hw : ‖Cyl.wrap w‖ < 1/2) :
    ContinuousAt Cyl.wrap w :=
  ContinuousAt.congr ((continuousAt_id.sub_const w).add_const (Cyl.wrap w)) (wrap_cell hw).symm

theorem wrap_cut_off {c : Chart} {a d : ℝ} {y : T} (hc : c.Works) (hw : Chart.Width a d)
    (hy : Cyl.wrap y ∉ c.zone d) :
    ∀ᶠ w in 𝓝 y, c.cut a d (Cyl.wrap w) = 0 :=
  notMem_tsupport_iff_eventuallyEq.mp fun hm =>
    hy (hc.cut_tsupport hw ((wrap_tsupport (hc.mask_cut hw).short).mp hm))

theorem pad_width : Chart.Width (1/10) (11/100) := by constructor <;> norm_num

end

/-- Coordinates before wrapping. -/
structure Passage (s : Hy Scene) (b : Budget) (q : Hy ℝ) (u : Hy Tensor)
    (w : Hy (Z → T)) : Prop extends Climate s b q u where
  cont : Ev (ContinuousAt w 0)
  natural : AllJetAt b q⁻¹ (fun z => Stat.stretch s.c.D (w z - w 0)) 0

namespace Passage

variable {w : Hy (Z → T)} (h : Passage s b q u w)
include h

theorem inside (hz : Ev (Cyl.wrap (w 0) ∈ s.c.zone 1)) :
    Window s b q u (fun z => Cyl.wrap (w z)) where
  toClimate := h.toClimate
  zone := hz
  natural := by
    refine h.natural.congr ?_
    filter_upwards [hz,h.cont,h.works] with _ hz hc hw
    exact (hc.eventually (wrap_cell (hw.cell hz))).mono fun z he => by
      dsimp only
      rw [he,map_add,add_sub_cancel_right]

theorem off {a d : ℝ} (hw : Chart.Width a d) (hz : ¬ Ev (Cyl.wrap (w 0) ∈ s.c.zone d)) :
    Ev (∀ᶠ z in 𝓝 0, s.c.cut a d (Cyl.wrap (w z)) = 0) := by
  filter_upwards [ev_not.mpr hz,h.cont,h.works] with _ hz hc hg
  exact hc.eventually (wrap_cut_off hg hw hz)

theorem zone {d : ℝ} (hd : d ≤ 1) (hz : Ev (Cyl.wrap (w 0) ∈ s.c.zone d)) :
    Window s b q u (fun z => Cyl.wrap (w z)) :=
  h.inside ((h.works.and hz).mono fun a => a.1.zone_mono hd a.2)

theorem cut {a d : ℝ} (hw : Chart.Width a d) :
    AllJetAt b 1 (fun z => s.c.cut a d (Cyl.wrap (w z))) 0 := by
  by_cases hz : Ev (Cyl.wrap (w 0) ∈ s.c.zone d)
  · exact (h.zone hw.le_one hz).cut hw
  exact AllJetAt.zero.congr (h.off hw hz)

protected theorem pad : AllJetAt b 1 (fun z => pad s.c (w z)) 0 :=
  h.cut pad_width

theorem padded {f : Hy (Z → E)} {A : Hy ℝ}
    (hf : Window s b q u (fun z => Cyl.wrap (w z)) → AllJetAt b A f 0) :
    AllJetAt b A (fun z => pad s.c (w z) • f z) 0 := by
  by_cases hz : Ev (Cyl.wrap (w 0) ∈ s.c.zone (11/100))
  · exact h.pad.weight_one (hf (h.zone pad_width.le_one hz))
  refine AllJetAt.zero.congr ((h.off pad_width hz).mono fun he => he.mono fun z hz => ?_)
  simp only [pad,hz,zero_smul]

theorem Q (i : Ix) :
    AllJetAt b 1 (fun z => (guide s.c s.p s.d s.j u).Q i (w z)) 0 := by
  simp only [guide_Q]
  apply h.padded
  intro r
  refine ((r.Q i).map cx).scale_one ?_
  unfold Chart.rate
  split
  · fgrow [h.valid.d_inv_bound,h.lo]
  exact .refl _

theorem C [Gravity.API] [Gravity.StressAPI] :
    AllJetAt b 1 (fun z => (guide s.c s.p s.d s.j u).C (w z)) 0 := by
  simp only [guide_C]
  apply h.padded
  intro r
  exact r.panel.sub ((jet_ih _ (r.damp.map cx)).mono (by fgrow [r.ε]))

end Passage

namespace Climate

variable [Later] (h : Climate s subpow q u)
include h

theorem uniform {w : Hy (Z → T)} (hw : AllJetAt subpow q⁻¹ (fun z => w z - w 0) 0) :
    Passage s subpow q u w where
  toClimate := h
  cont := (hw 0).cd.mono fun h => by
    simpa only [sub_add_cancel] using h.continuousAt.add_const (w 0)
  natural := (hw.clm_comp (stretch_bound h.valid.dSub.1)).mono (by fgrow [])

theorem basic (y : Hy T) : Passage s subpow q u (fun z => y + q⁻¹ • z) := by
  apply h.uniform
  simp only [smul_zero, add_zero, add_sub_cancel_left]
  exact ((AllJetAt.id (.const _)).const_smul (.refl q⁻¹)).mono (by fgrow [])

theorem mask : Steady q (pad s.c) :=
  ⟨.of_forall (fun [_] => Cyl.tPer_wrapFun _), fun y => (h.basic y).pad⟩

theorem Q (i : Ix) : Steady q ((guide s.c s.p s.d s.j u).Q i) :=
  ⟨.of_forall (fun [_] _ _ => by simp only [guide,pad,Cyl.wrap_grid]),
    fun y => (h.basic y).Q i⟩

theorem C [Gravity.API] [Gravity.StressAPI] :
    Steady q ((guide s.c s.p s.d s.j u).C) :=
  ⟨.of_forall (fun [_] _ _ => by simp only [guide,pad,Cyl.wrap_grid]),
    fun y => (h.basic y).C⟩

end Climate

end

/-! ## Half-wave tests in a phase window -/

@[expose] public section

namespace Shot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def zoom (s : Shot) : Hy (Phase → Phase) :=
  fun v => s.z + dil s.r s.p s.q v

def space (s : Shot) : Hy (Phase → T) := fun v => yLin (s.zoom v)
def wrapped (s : Shot) : Hy (Phase → T) := fun v => yAt (s.zoom v)
def freq (s : Shot) : Hy (Phase → X) := fun v => s.p⁻¹ • (s.zoom v).2.2

theorem zoom_zero (s : Shot) : Ev (s.zoom 0 = s.z) :=
  .of_forall (by intro; simp only [zoom,map_zero,add_zero])

theorem size {s : Shot} {A : Hy ℝ} {f : Hy (Sym E)}
    (h : AllJetAt s.b A (fun v => f (s.zoom v).1 (s.zoom v).2) 0) :
    Size s A f :=
  h

def Agree (s : Scene) (u w : Tensor) : Prop :=
  ∀ y, Cyl.wrap y ∈ s.c.zone (4/5) → w y = u (s.c.phys s.j (Cyl.wrap y))

variable [Freq]

structure Cal (s : Shot) : Prop extends Climate s.scene s.b s.q s.u where
  hf : ‖s.z.2.2‖ ≐[s.b] s.p
  agree : Ev (Agree s.scene s.u s.w)

namespace Cal

variable {s : Shot} (h : Cal s)
include h

theorem passage : Passage s.scene s.b s.q s.u s.space where
  toClimate := h.toClimate
  cont := .of_forall fun [_] => (yLin.continuous.comp
    (continuous_const.add (dil s.r s.p s.q).continuous)).continuousAt
  natural := by
    have j : AllJetAt s.b 1 (fun z : Phase => z) 0 := .id (.const _)
    have g : AllJetAt s.b s.q⁻¹ (fun v : Phase =>
        ((s.c.D * s.r⁻¹) • v.1,s.q⁻¹ • v.2.1)) 0 :=
      ((j.fst.const_smul (.refl (s.c.D * s.r⁻¹))).mono (by fgrow [s.time])).prodMk
        ((j.snd.fst.const_smul (.refl s.q⁻¹)).mono (by fgrow []))
    refine (g.map (txCLE 3).toContinuousLinearMap).congr (.of_forall (.of_forall fun v => ?_))
    simp only [space,zoom,map_zero,add_zero,map_add,add_sub_cancel_left,dil_apply]
    change Stat.stretch s.c.D (tx _ _) = tx _ _
    rw [stretch_tx, tx_zero, sp_tx, smul_eq_mul, mul_assoc]
    rfl

theorem norm : ‖s.p⁻¹ • s.z.2.2‖ ≐[s.b] 1 := by
  simp only [norm_smul]; fgrow [h.hf,s.np]

theorem start : ‖s.freq 0‖ ≐[s.b] 1 := by
  simp only [freq,zoom,map_zero,add_zero]
  exact h.norm

theorem xi : AllJetAt s.b 1 s.freq 0 := by
  have j : AllJetAt s.b 1 (fun z : Phase => z) 0 := .id (.const _)
  refine ((AllJetAt.const h.norm.1).add j.snd.snd).congr
    (s.np.mono fun hn => .of_forall fun v => ?_)
  simp only [freq,zoom,dil_apply,Prod.snd_add,smul_add,inv_smul_smul₀ hn]

def zone (s : Shot) (d : ℝ) : Prop :=
  Ev (yAt s.z ∈ s.c.zone d)

abbrev clear (s : Shot) := zone s (3/4)

theorem scope (hz : clear s) :
    Scope s.scene s.b s.q s.u s.wrapped s.freq where
  toWindow := h.passage.zone (d := 3/4) (by norm_num) <| by
    simp only [space,zoom,map_zero,add_zero]; exact hz
  xi := h.xi
  freq := h.start

theorem mono {a d : ℝ} (had : a ≤ d) (hz : zone s a) : zone s d :=
  (h.works.and hz).mono fun g => g.1.zone_mono had g.2

theorem near {a d : ℝ} (had : a < d) (ha : a ≤ 1) (hz : zone s a) :
    Here s (fun t z => yAt (t,z) ∈ s.c.zone d) := by
  filter_upwards [h.works,hz] with _ hw hz
  exact (yAt_der (hw.cell (hw.zone_mono ha hz))).continuousAt.eventually (hw.zone_mem had hz)

theorem off {a d : ℝ} (hw : Chart.Width a d) (hz : ¬ zone s d) :
    Here s (fun t z => s.c.cut a d (yAt (t,z)) = 0) := by
  filter_upwards [h.works,ev_not.mpr hz] with _ hg hz
  exact yLin.continuous.continuousAt.eventually (wrap_cut_off hg hw hz)

theorem untaped (hz : ¬ clear s) : Coin s s.scene.tape 0 :=
  (h.off Scene.tape_width hz).imp fun _ _ hu => by
    dsimp only
    rw [Scene.tape,taper]
    change _ * s.c.cut _ _ _ = 0
    rw [hu,mul_zero]

abbrev litZone (s : Shot) := zone s (4/10)

theorem visible (hz : litZone s) : clear s :=
  h.mono (by norm_num) hz

theorem out (hz : ¬ litZone s) : Coin s s.cut 0 :=
  (h.off stamp_width hz).imp fun _ _ hu => by
    dsimp only
    rw [cut,imprint,stamp,hu,zero_mul]; rfl

theorem flash_zone (hc : ¬ Coin s s.cut 0) : litZone s :=
  by_contra fun hn => hc (h.out hn)

omit h [Freq] in
theorem ann (hc : ¬ Coin s s.cut 0) : Ev (s.z.2.2 ∈ ann s.c s.p 1) := by
  by_contra hz
  apply hc
  filter_upwards [ev_not.mpr hz] with _ hz
  have ha : ∀ᶠ v in 𝓝 s.z, v.2.2 ∉ Wave.ann s.c s.p 1 :=
    continuous_snd.snd.continuousAt.eventually ((ann_closed ..).isOpen_compl.mem_nhds hz)
  exact ha.mono fun v hv => by
    rw [cut,imprint,stamp, show band _ _ _ _ = 0 from
      by_contra fun hn => hv (band_mem one_pos hn),mul_zero]
    rfl

theorem agree_here (hz : clear s) :
    Here s (fun t z => s.w (tx t z.1) = s.u (s.scene.x (t,z))) :=
  ((h.near (d := 4/5) (by norm_num) (by norm_num) hz).both (.lift h.agree)).imp
    fun _ _ g => g.2 _ g.1

theorem glow (hc : ¬ Coin s s.cut 0) :
    Here s (fun t z => s.scene.Open s.w s.u (t,z)) := by
  have hz := h.flash_zone hc
  filter_upwards [h.works, h.near (d := 1/2) (by norm_num) (by norm_num) hz,
    ann hc, h.agree_here (h.visible hz)] with _ hw hz ha he
  filter_upwards [hz,he,continuous_snd.snd.continuousAt.eventually
    (ann_nhds (b := 4/2) one_pos (by norm_num) ha)] with v hz he ha
  exact ⟨hw.zone_mono (by norm_num) hz,s.scene.tape_one hw _ _ hz ha,he⟩

variable [Later]

theorem tape : Size s 1 s.scene.tape :=
  size ((h.band h.xi h.start 4).times_one (h.passage.cut Scene.tape_width))

theorem imprint : Size s 1 s.cut :=
  size ((h.passage.cut stamp_width).times_one (h.band h.xi h.start 1))

omit [Freq] h [Later] in
theorem masked {a : Hy (Sym ℝ)} (ha : Size s 1 a) (ha0 : ¬clear s → Coin s a 0)
    {A : Hy ℝ} {f : Hy (Sym E)} (hf : clear s → Size s A f) : Size s A (smu a f) := by
  by_cases hz : clear s
  · exact (ha.smu (hf hz)).mono (by fgrow [])
  · exact Size.zero.congr ((ha0 hz).here.imp fun t z he => by
      dsimp only
      rw [smu,he,Pi.zero_apply,Pi.zero_apply,zero_smul]; rfl)

theorem taped {A : Hy ℝ} {f : Hy (Sym E)} (hf : clear s → Size s A f) :
    Size s A (smu s.scene.tape f) :=
  masked h.tape h.untaped hf

theorem bake {f : Grain → E} (hg : Crop f) :
    Size s 1 (s.scene.bake f) :=
  h.taped fun hz => size (hg.jet (h.scope hz))

theorem money : Size s 1 (tint s.c s.p s.m) := by
  refine masked h.imprint (fun hn => h.out fun hz => hn (h.visible hz))
    (f := fun t z => s.m (yAt (t,z)) (s.p⁻¹ • z.2)) fun hz => ?_
  exact size ((h.scope hz).mass h.xi h.start)

protected theorem fee : Size s 1 (fee s.c s.p s.m) :=
  by have g := h.money.map cx; exact g

variable [PolarBase]

omit [Later] in
theorem orient (hz : clear s) :
    Size s 1 (fun t z => orient (s.scene.actualPt s.u (t,z))) := by
  simp only [Scene.actualPt_eq]
  exact size (h.scope hz).actual

theorem compass : Size s 1 (s.scene.actualCompass s.u) :=
  h.taped h.orient

theorem flat :
    Size s (s.μ^2) (s.scene.compass s.w - s.scene.actualCompass s.u) := by
  let f : Hy (Sym Compass) := fun t z =>
    (s.scene.grain (t,z)).flat (s.w (tx t z.1)) - Wave.orient (s.scene.actualPt s.u (t,z))
  refine (h.taped (f := f) ?_).eq (fun [_] => funext fun _ => funext fun _ => (smul_sub ..).symm)
  intro hz
  have g : Size s (s.μ^2) (fun t z =>
      (s.scene.grain (t,z)).flat (s.u (s.scene.x (t,z))) -
        Wave.orient (s.scene.actualPt s.u (t,z))) := by
    simp only [Scene.actualPt_eq]
    exact size (h.scope hz).flat
  exact g.congr ((h.agree_here hz).imp fun _ _ e => by dsimp only [f]; rw [e])

theorem phase : Size s 1 s.pivot.rig.h :=
  let g := (h.compass.map Compass.root).add (h.bake Crop.shift)
  g

theorem lit (hc : ¬ Coin s s.cut 0) :
    Here s (fun t z => s.scene.Lit s.w s.u (t,z)) := by
  filter_upwards [h.works,h.safe,(h.glow hc).again,h.phase.diff,ann hc,s.np] with _ hw hs hg hd ha hn
  have ne : ∀ᶠ v in 𝓝 s.z, v.2.2 ≠ 0 :=
    continuous_snd.snd.continuousAt.eventually_ne (ann_ne one_pos ha)
  filter_upwards [hg,hd,ne] with v hg hd hv
  have hx := hg.self_of_nhds.ne hw
  exact ⟨hw,hg,hs.regular _ hx,hs.pair _ hx,
    ((hs.cg.add hs.cu).contDiffAt hx).of_le (by decide),
    (hs.cb.contDiffAt hx).of_le (by decide),hs.cu,
    smul_ne_zero (inv_ne_zero hw.bPos.ne') (smul_ne_zero (inv_ne_zero hn) hv),hd⟩

omit [Later] in
theorem top (hz : clear s) : Size s 1 (fun t z => s.scene.high s.u (t,z)) :=
  size ((h.scope hz).K (ζ := fun v => (s.scene.station s.u).ζ (s.zoom v))
    (AllJetAt.fst (f := fun v => Wave.orient (s.scene.actualPt s.u (s.zoom v))) (h.orient hz)))

variable [Gravity.API]

omit [Later] [PolarBase] in
theorem low (hz : clear s) : Size s s.q (fun t z => s.scene.low s.u (t,z)) := by
  have r := h.scope hz
  have g := r.low.sub (r.damp.mono h.lower)
  simp only [chartQ_time] at g
  exact size g

variable [Gravity.StressAPI]

omit [Later] [PolarBase] in
theorem gap (hz : clear s) : Depth s 2 (s.scene.gap s.u) := by
  obtain ⟨a,b⟩ := (h.scope hz).tail
  refine ⟨size a, ?_⟩
  simp only [flipN_apply, neg_one_sq, one_smul]
  exact size b

theorem flash (hc : ¬ Coin s s.cut 0) : Flash s :=
  have hz := h.visible (h.flash_zone hc)
  ⟨h.lit hc,h.gap hz,
    fun i => by have g := Depth.cx0 (h.bake (Crop.Q i)); exact g,
    Tuned.source_depth h.money,h.top hz,h.low hz⟩

theorem tests : Tests s :=
  ⟨h.works, h.high.pos, h.imprint, h.compass, h.bake Crop.shift, h.flat,
    or_iff_not_imp_right.mpr h.flash⟩

omit [PolarBase] [Gravity.API] [Gravity.StressAPI] in
theorem clear_cut (hz : zone s (2/10)) (hm : ‖s.z.2.2‖ ≐[Chart.mid s.c] s.p) :
    Coin s s.cut 1 := by
  have ha := ann_of_mid h.valid h.high (a := 1/3) (by norm_num) hm
  filter_upwards [h.works,h.near (d := 3/10) (by norm_num) (by norm_num) hz,ha]
    with _ hw hz ha
  have g : ∀ᶠ v in 𝓝 s.z, v.2.2 ∈ Wave.ann s.c s.p (1/2) :=
    continuous_snd.snd.continuousAt.eventually (ann_nhds (by norm_num) (by norm_num) ha)
  filter_upwards [hz,g] with v hz g using stamp_one hw hz g

theorem pass (l : ℕ) (hm : ‖s.z.2.2‖ ≐[Chart.mid s.c] s.p) :
    Size s (s.μ ^ (l+2))
      ((guide s.c s.p s.d s.j s.u).pass s.p
        ((kiln.frame l s.scene).U s.w)
        ((kiln.frame l s.scene).F s.w)
        (fee s.c s.p s.m) (l+2)) := by
  by_cases hz : zone s (11/100)
  · exact h.tests.pass l (h.clear_cut (h.mono (by norm_num) hz) hm) (size h.passage.pad)
  · exact Size.zero.congr ((h.off pad_width hz).imp fun _ _ hu => pass_zero hu ..)

end Cal
end Shot

end

end Stat.D.Wave

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
