module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPlayWedgeCalculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Profile.ChartShift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Uniform
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.HJ.Crossing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Slot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPlayWedgeSector

/-!
# Through the tip: adapter for red-site crossing

Apply crossing on short passages through the tip in aligned coordinates.
This file also completes both profile contracts. The base-station case is
a quiet application: the lower field here is given by smooth extension from
below the lower barrier. We obtain crossings with common passages as the
laser scale varies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Profile

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions
open scoped Extensions.Matrix

open _root_.Filter Topology Ultra WJ
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

open Wedge Port.HJ
local notation "X4" => V 4
local notation "∞" => (WithTop.some (⊤ : ℕ∞))

/-! ### Patching the passage test

Leave the under-sheet answer unchanged at the tip and on the exterior.
Outside negligible depth use the actual answer up through the required
strict subregion of the upper barrier.
-/

namespace Mask

variable {S : Sector} {ε : ℝ}

def Gate (S : Sector) (ε : ℝ) (z : X4) : Prop :=
  z 0 ∈ S.time ∧ S.bot < z 1 ∧ S.ρ (sp z) < S.R ∧ S.ρ (sp z) ^ S.δ < ε/3

def value (S : Sector) (ε r d y : ℝ) :=
  Real.smoothTransition (2 - r/d) *
    Real.smoothTransition (3 * ((S.hi - ε/3) - y/d) / ε)

def strip (S : Sector) (ε r : ℝ) (x : V 3) : ℝ :=
 if 0 < S.ρ x then value S ε r (S.ρ x) (x 0) else 0

variable (h : S.Valid) {x : V 3} {r : ℝ}
include h

theorem vanishes_of_small (d : S.ρ x < r/2) :
    strip S ε r =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [h.continuous_ρ.continuousAt.eventually (gt_mem_nhds d)] with y d
  unfold strip
  split
  · rename_i p
    rw [value, Real.smoothTransition.zero_of_nonpos, zero_mul]
    exact sub_nonpos.mpr ((le_div_iff₀ p).mpr (by linarith))
  · rfl

theorem off {z : X4} (he : 0 < ε) (hr : 0 < r) (hg : Gate S ε z) (hz : z ∉ S.domain) :
    strip S ε r =ᶠ[𝓝 (sp z)] fun _ => 0 := by
  by_cases p : 0 < S.ρ (sp z)
  case neg => exact vanishes_of_small h ((not_lt.mp p).trans_lt (by positivity))
  have b : S.ρ (sp z) * (S.hi - ε/3) < sp z 0 :=
    (mul_lt_mul_of_pos_left (sub_lt_sub_left hg.2.2.2 _) p).trans_le
      (not_lt.mp fun d => hz ⟨hg.1, hg.2.2.1, hg.2.1, d⟩)
  filter_upwards [((h.continuous_ρ.mul continuous_const).continuousAt).eventually_lt
    (continuous_apply _).continuousAt b] with y b
  unfold strip
  split
  · rename_i p
    rw [value, Real.smoothTransition.zero_of_nonpos (x := 3 * _ /ε), mul_zero]
    have a := (lt_div_iff₀' p).mpr b
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) he.le
  · rfl

theorem on (he : 0 < ε) (hr : 0 < r) (hx : x 0 ≤ S.ρ x * (S.hi - ε)) (d : r < S.ρ x) :
    strip S ε r =ᶠ[𝓝 x] fun _ => 1 := by
  have b := hx.trans_lt (mul_lt_mul_of_pos_left
    (show S.hi - ε < S.hi - 2 * ε / 3 by linarith) (hr.trans d))
  filter_upwards [(continuous_apply _).continuousAt.eventually_lt
    (h.continuous_ρ.mul continuous_const).continuousAt b,
    h.continuous_ρ.continuousAt.eventually (lt_mem_nhds d)] with y b d
  rw [strip, ite_eq_left (hr.trans d), value, Real.smoothTransition.one_of_one_le,
      Real.smoothTransition.one_of_one_le, one_mul]
  · have a := (div_lt_iff₀' (hr.trans d)).mpr b
    exact (le_div_iff₀ he).mpr (by linarith)
  · linarith [(div_lt_one (hr.trans d)).mpr d]

theorem scale (s : ℝ) (hs : 0 < s) :
    strip S ε r (S.r.scale s * x) = strip S ε (r/s) x := by
  simp only [strip, h.ρ_scale hs, mul_pos_iff_of_pos_left hs, Pi.mul_apply, Frame.Rates.scale_zero]
  simp only [value, mul_div_mul_left _ _ hs.ne', div_div]

theorem cd (hx : 0 < S.ρ x) :
    ContDiffAt ℝ ∞ (fun y : ℝ × V 3 => strip S ε y.1 y.2) (r, x) := by
  have tmp :=
    (h.weights.contDiffAt_rho (h.weights.rho_pos_iff.mp hx)).comp x
      ((contDiffAt_const (c := S.r)).prodMk (spCLM 2).contDiff.contDiffAt)
  have a : ContDiffAt ℝ ∞ (fun y => S.ρ y.2) (r, x) :=
      tmp.comp (g := S.ρ) (f := Prod.snd) _ contDiffAt_snd
  have d : ContDiffAt ℝ ∞ (fun y => value S ε y.1 (S.ρ y.2) (y.2 0)) (r, x) :=
    (Real.smoothTransition.contDiffAt.comp _
      (contDiffAt_const.sub (contDiffAt_fst.div a hx.ne'))).mul
     (Real.smoothTransition.contDiffAt.comp _ ((contDiffAt_const.mul (contDiffAt_const.sub
       ((contDiffAt_pi.mp contDiffAt_snd 0).div a hx.ne'))).div_const _))
  refine d.congr_of_eventuallyEq ?_
  exact (a.continuousAt.eventually (lt_mem_nhds hx)).mono fun _ hy => ite_eq_left hy

theorem center {z : X4} (hz : z ∈ S.band) :
    let d := S.ρ (sp z)
    let c := sp z / S.r.scale d
    S.r.scale d * c = sp z ∧ S.ρ c = 1 ∧ ‖c‖ ≤ max S.hi (-S.lo) := by
  intro d c
  have p : 0 < d := h.ρ_pos hz
  have eq : S.r.scale d * c = sp z :=
    funext fun i => mul_div_cancel₀ _ (S.r.scale_pos p i).ne'
  refine ⟨eq, mul_left_cancel₀ p.ne' ?_, ?_⟩
  · rw [←h.ρ_scale p, eq, mul_one]
  · exact (pi_norm_le_iff_of_nonneg (le_max_of_le_left h.hi_pos.le)).mpr fun i => by
      rw [Real.norm_eq_abs, show c i = _/_ from rfl, abs_div, abs_of_pos (S.r.scale_pos p i)]
      exact (div_le_iff₀' (S.r.scale_pos p i)).mpr (h.abs_band hz i)

theorem jet {r : Hy ℝ} {z : Hy X4} (hr : Ev (0 < r)) (hz : Ev (z ∈ S.band)) :
    AllJetAt .base 1 (fun y => strip S ε r (sp z + S.r.scale (S.ρ (sp z)) * y)) 0 := by
  let d : Hy ℝ := S.ρ (sp z)
  by_cases b : Ev (d < r/2)
  · refine .congr .zero ?_
    filter_upwards [b] with i b
    have c := continuousAt_const (y := sp z) (x := (0:V 3)) |>.add
      (continuousAt_const (y := S.r.scale d) |>.mul continuousAt_id)
    exact c.eventually (by simp; exact (vanishes_of_small (ε := ε) h b))
  let c : Hy (V 3) := sp z / S.r.scale d
  obtain ⟨x, hx⟩ := exists_near_of_norm_le (x := c)
    (hz.mono fun hz => (center h hz).2.2)
  have x1 := (hx.map_nhds h.continuous_ρ.continuousAt).eq_of_const
    (hz.mono fun hz => (center h hz).2.1)
  obtain ⟨a, ha⟩ := exists_near_of_norm_le (x := r/d) (C := 2) (by
    filter_upwards [hr, hz, ev_not.mpr b] with i p z b
    have pd : 0 < d := h.ρ_pos z
    rw [Real.norm_of_nonneg (div_pos p pd).le]
    exact (div_le_iff₀ pd).mpr (by linarith))
  have j : AllJetAt .base 1 (fun y => (r/d, c + y)) 0 :=
    (.prodMk (.const (near_bdd ha)) (.add (.const (near_bdd hx)) (.id (.const _))))
  have k := j.comp_left (.of_near (cd (ε := ε) (r := a) h (x1.symm ▸ one_pos))
    (ha.prodMk (hx.congr (.of_forall (add_zero _).symm))))
  refine k.congr (hz.mono fun hz => Eventually.of_forall fun y => ?_)
  change strip S ε r (sp z + S.r.scale d * y) = strip S ε (r/d) (c + y)
  have e : S.r.scale d * c = sp z := (center h hz).1
  rw [←scale h d (h.ρ_pos hz), mul_add, e]

theorem gate_near {t : ℝ} (ht : t ∈ S.time) (he : 0 < ε) :
    ∀ᶠ z in 𝓝 (tx t 0), Gate S ε z := by
  have c : Continuous (fun z : X4 => S.ρ (sp z)) := h.continuous_ρ.comp continuous_sp
  have c0 : S.ρ (sp (tx t 0)) = 0 := by simp [Sector.ρ]
  apply Eventually.and
  · exact (continuous_apply _).continuousAt.eventually (h.time.mem_nhds ht)
  apply Eventually.and
  · exact (continuous_apply _).continuousAt.eventually (lt_mem_nhds h.bot_neg)
  apply Eventually.and
  · exact c.continuousAt.eventually (gt_mem_nhds (by simpa only [c0] using h.R_pos))
  exact (c.rpow_const fun _ => Or.inr h.δ.1.le).continuousAt.eventually (gt_mem_nhds
    (by dsimp only; rw [c0, Real.zero_rpow h.δ.1.ne'];positivity))

end Mask

namespace Through
open scoped Ultra.Grow

def win (P : Passage) (S : Sector) (n : ℕ) : Window :=
  redWindow P S (fun {_} => ((n + 5:ℕ) : ℝ))

variable {P : Passage} {S : Sector} {n : ℕ} {ε : ℝ} {v : Hy (V 5)}

variable {ω : Scale}

theorem mask (h : S.Valid) (he : 0 < ε)
    (gate : ∀ v : Hy (V 5), P.Halo v → Ev (Mask.Gate S ε (sp v)))
    (hb : ∀ v : Hy (V 5), (win P S n).Band v → (win P S n).d v ≺ 1) :
    ∃ χ, Patch P (win P S n) χ {n} ∧
      ∀ v : Hy (V 5), P.Halo v → Ev (inside S ε (sp v)) →
        (win P S n).Low v ∨ Allows ω (win P S n) χ true v := by
  obtain ⟨r, nr, pr⟩ := ω.poly.exists_eps
  let χ : Hy (V 5 → ℝ) := fun v => Mask.strip S ε r (sp (sp v))
  have c : Continuous (fun v : V 5 => sp (sp v)) := continuous_sp.comp continuous_sp
  refine ⟨χ, ⟨?_, ?_, fun _ _ hv => .inr (.inr (hb _ hv)), ?_⟩, ?_⟩
  · intro v hv
    by_cases l : Ev (sp v ∈ S.lower)
    · exact .inl (.inl ⟨hv, l⟩)
    by_cases d : Ev (sp v ∈ S.domain)
    · exact .inr ⟨hv, d.and (ev_not.mpr l)⟩
    left; right
    filter_upwards [ev_not.mpr d, gate v hv, pr] with i d g p
    exact c.continuousAt.eventually (Mask.off h he p g d)
  · intro v _ hv
    have j := all_pre (x := 0) ((spCLM 3).comp (spCLM 4))
      (Mask.jet (ε := ε) h pr (show Ev (sp v ∈ S.band) from hv.2))
    exact j
  · rintro v _ _ _ rfl
    simp only [win, redWindow, Real.rpow_natCast]
    exact .rfl
  · intro v hv i
    by_cases l : Ev (sp v ∈ S.lower)
    · exact .inl ⟨hv, l⟩
    refine .inr ⟨⟨hv, (i.mono fun x => x.1).and (ev_not.mpr l)⟩, ?_⟩
    by_cases p : Ev (r < (win P S n).d v)
    · left
      filter_upwards [pr, p, i] with _ a b i
      exact c.continuousAt.eventually (Mask.on h he a i.2 b)
    · right
      ugrow [nr, ev_not.mpr p, show Ev (0 ≤ (win P S n).d v) from .of_forall (h.ρ_nonneg _)]

theorem zoom_partial (h : S.Valid) {z : X4} (hz : z ∈ S.band) {f : X4 → ℝ}
    (hf : DifferentiableAt ℝ (f ∘ S.zoom z) 0) (i : Fin 4) :
    S.ρ (sp z) * pd i f z =
    S.ρ (sp z) ^ (1-S.r.weight4 i) * pd i (f ∘ S.zoom z) 0 := by
  have df : DifferentiableAt ℝ f (S.zoom z 0) := by
    have e : (f ∘ S.zoom z) ∘ S.unzoom z = f :=
      funext fun y => congrArg _ (h.zoom_unzoom hz y)
    rw [S.zoom_zero, ←e]
    refine DifferentiableAt.comp _ ?_ ((S.contDiff_unzoom (n := 1) z).differentiable one_ne_zero z)
    rwa [S.unzoom_self]
  rw [pd_comp df (S.hasFDerivAt_zoom z 0).differentiableAt, S.zoom_zero, pd, pd,
    (S.hasFDerivAt_zoom z 0).fderiv, Frame.Rates.scaleL_apply]
  have m (s : X4) : s * Pi.single i 1 = s i • (Pi.single i 1 : X4) := by
    ext j
    by_cases j=i <;> simp [*]
  rw [m, map_smul, smul_eq_mul, Frame.Rates.scale4_apply, ←mul_assoc,
    ←Real.rpow_add (h.ρ_pos hz), sub_add_cancel, Real.rpow_one]

theorem weak_weight (h : S.Valid) (i : Fin 4) (hi : i ≠ 1) : S.r.weight4 i < 1 := by
  induction i using Fin.cases with
  | zero => exact zero_lt_one
  | succ i =>
    induction i using Fin.cases with
    | zero => exact (hi rfl).elim
    | succ i => exact (h.α i).2.trans (by norm_num)

theorem transverse (h : S.Valid) {z : Hy X4} {f : Hy (X4 → ℝ)}
    (hz : Ev (z ∈ S.band)) (hd : S.ρ (sp z) ≺ 1)
    (hf : AllJetAt .base 1 (f ∘ S.zoom z) 0)
    (hk : 1 ≲ S.ρ (sp z) * pd 1 f z)
    {p : Hy X4} {A : Hy (Mat 4 4)} {q B}
    (hp : Near (𝓝 q) p) (ha : Near (𝓝 B) A)
    (hs : B.IsSymm) (hn : (B *ᵥ q) 1 ≠ 0) :
    1 ≲ S.ρ (sp z) * (p ⬝ᵥ A *ᵥ SmoothBranching.grad f z) := by
  let d : Hy ℝ := S.ρ (sp z)
  have j : AllJetAt .base 1 (SmoothBranching.grad (f ∘ S.zoom z)) 0 := .pi fun i => hf.pd i
  obtain ⟨l, hl⟩ := toLimit j.val
  have e (i : Fin 4) : Ev (d ^ (1 - S.r.weight4 i) * SmoothBranching.grad (f ∘ S.zoom z) 0 i =
      d * pd i f z) :=
    (hz.and (hf 1).cd).mono fun ⟨hz, hf⟩ =>
      (zoom_partial h hz (hf.differentiableAt (by decide)) i).symm
  have e₁ := e 1
  rw [show S.r.weight4 1 = 1 from rfl] at e₁
  simp only [sub_self, Real.rpow_zero, one_mul] at e₁
  have a := (near_pi.mp hl 1).congr e₁
  have b : l 1 ≠ 0 := fun b => near_zero_iff.mp (b ▸ a) hk
  have c : Near (𝓝 (Pi.single 1 (l 1))) (d • SmoothBranching.grad f z) := by
    refine near_pi.mpr fun i => ?_
    by_cases hi : i = 1
    · rw [hi, Pi.single_eq_same]; exact a
    have g := sub_pos.mpr (weak_weight h i hi)
    have t := (near_zero_iff.mpr hd).map_nhds (continuousAt_id.rpow_const (.inr g.le))
    have u := (t.mul (near_pi.mp hl i)).congr (e i)
    simp only [id_eq, Real.zero_rpow g.ne', zero_mul] at u
    rw [Pi.single_eq_of_ne hi]
    exact u
  refine near_unit ((near_pair hp ha c).congr (.of_forall ?_)) ?_
  · intro
    rw [Matrix.mulVec_smul, dotProduct_smul]
    rfl
  · rw [← swapM, hs.eq, dotProduct_single]
    exact mul_ne_zero hn b

variable {E ι : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Setup for red crossing. Coordinates with the sector are related to the
reference Eulerian coordinates by `j`. -/
structure Stage (E ι : Type) [Fintype ι] where
  R : Profile E ι
  G : Hy (X4 → ι → ℝ)
  A : Principal
  under : Principal
  J : Glass
  S : Sector
  t : ℝ
  ε : ℝ
  quiet : Bool
  Ω : Set Scale
  n : ℕ
  D : Hy (Set X4)
  e : Hy (X4 → LC ι ℂ)

namespace Stage

variable (d : Stage E ι)

def tip := tx d.t (0 : V 3)
def hit := d.J.X₀ d.tip

def W (P : Passage) := win P d.S d.n
def slow := d.R.slow d.J.toLens d.G
def fast (ω) := d.R.fast d.J.toLens ω

def refMetric (i : Bool) : Principal :=
  inChart d.J.X₀ d.J.Z₀ (if i then d.A else d.under)

def metric : Hy (Bool → Principal) :=
  fun i => if i then d.R.metric d.J.toLens d.R.g else d.R.metric d.J.toLens d.G

theorem lift_metric : Eq (α := Pair _) d.slow.a (Port.HJ.lift d.metric) :=
  slow_lift _ _ _ rfl rfl

/-- Requirements on points of the eventual passage path. -/
structure Path (z : X4) : Prop where
  ref : Mirror d.R.principal d.A (d.J.X₀ z)
  mirror (i : Bool) : Mirror (d.metric i) (d.refMetric i) z
  sound (u : Hy X4) : Near (𝓝 z) u → Sound d.R.F (d.J.X u) (d.R.col d.G)
  low (u : Hy X4) : Near (𝓝 z) u → Ev (u ∈ d.S.lower) →
    Ev (d.R.g =ᶠ[𝓝 (d.J.X u)] d.G ∧ ¬ d.R.active (d.J.X u))
  target (u : Hy X4) : Near (𝓝 z) u → Ev (d.J.X u ∈ d.D) →
    Ev (inside d.S d.ε u)
  attest (u : Hy X4) : Near (𝓝 z) u → Ev (d.J.X u ∈ d.D) → ∀ ω ∈ d.Ω,
    TinyJet ω (d.n + 2) (d.e - d.R.model ω) (d.J.X u)

def Layer (u : Hy X4) : Prop :=
  let w : Hy ℝ := d.S.ρ (sp u) ^ (d.n + 5)
  let f : Hy (X4 → X4) := d.J.X ∘ d.S.zoom u
  AllJetAt .base w ((d.R.g-d.G) ∘ f) 0 ∧
  ∀ ω ∈ d.Ω, Ev (d.R.active (d.J.X u)) →
    d.quiet = false ∧
    1 ≲ d.S.ρ (sp u) * pd 1 (d.R.φ ∘ d.J.X) u ∧
    d.R.Busy ω (d.J.X u) 0 f (d.S.ρ (sp u)) w

structure Good : Prop where
  sector : d.S.Valid
  time : d.t ∈ d.S.time
  margin : 0 < d.ε
  path : ∀ᶠ z in 𝓝 d.tip, d.Path z
  aligned : Aligned d.S d.t (d.metric true)
  layer (u : Hy X4) : Near (𝓝 d.tip) u → Ev (u ∈ d.S.band) → d.Layer u

theorem crossingData (h : d.Good) : CrossingData d.S d.t d.metric d.refMetric where
  sector := h.sector.wvalid
  time t ht := (near_iff.mpr (by ugrow [ht])).mem (h.sector.time.mem_nhds h.time)
  matchesNear i := mirrors (h.path.mono fun _ p => p.mirror i)
  agree u hu l := (h.path.self_of_nhds.low u (near_iff.mpr hu) l).mono fun m => by
    simp only [metric]
    simp only [↓reduceIte, Bool.false_eq_true, Profile.metric, coat, Lens.shift, coeff,
      j2_congr m.1]

/-- A chosen route with readiness conditional only on the background principal
window estimates. -/
structure Route (P : Passage) (a : ℝ) (p : X4) (σ K : ℝ) : Prop where
  good : d.Good
  trans : (d.refMetric true d.tip *ᵥ p) 1 ≠ 0
  pass : TipPass d.S d.t p σ a d.refMetric P
  path : ∀ s ∈ Set.Icc 0 P.H, d.Path (P.x s)
  gate (v : Hy (V 5)) : P.Halo v → Ev (Mask.Gate d.S d.ε (sp v))
  normal : (d.W P).Normal
  ready : (d.W P).Bounds .base 1 (d.W P).w (Port.HJ.lift d.metric) → Ready K d.metric P (d.W P)
  launch (q : Hy X4) : Near (𝓝 ((d.J.send P).p 0)) q →
    Launch K (P.x 0) (P.p 0) (fun y => q ⬝ᵥ d.J.X y)

namespace Route

variable {d} {a : ℝ} {p : X4} {σ K : ℝ} (h : d.Route P a p σ K)
include h

local notation "wd" => d.W P

theorem path_near (hv : P.Halo v) : ∃ z, d.Path z ∧ Near (𝓝 z) (sp v) := by
  obtain ⟨s, hs, _, hx⟩ := halo_near h.pass.good hv
  exact ⟨_, h.path s hs, hx⟩

theorem center : a ∈ Set.Icc 0 P.H := by
  have hp := h.pass.good.pos
  constructor <;> linarith [h.pass.horizon]

theorem mom (s) (hs : s ∈ Set.Icc 0 P.H) : ContinuousAt P.p s :=
  (h.pass.under s hs).2.continuousAt

theorem time_near (hv : (wd).Band v) : Near (𝓝 a) (v 0) :=
 (near_iff.mpr (h.pass.band v hv.1 hv.2)).map_nhds (continuous_apply (0 : Fin 5)).continuousAt

theorem tip_near (hv : (wd).Band v) : Near (𝓝 d.tip) (sp v) := by
  simpa [tip] using
    (near_iff.mpr (h.pass.band v hv.1 hv.2)).map_nhds continuous_sp.continuousAt

theorem depth (hv : (wd).Band v) : (wd).d v ≺ 1 := by
  have n := ((h.tip_near hv).map_nhds continuous_sp.continuousAt).map_nhds
    h.good.sector.continuous_ρ.continuousAt
  simp [tip, Sector.ρ] at n
  exact near_zero_iff.mp n

theorem low (hv : (wd).Low v) :
    Ev (d.R.g =ᶠ[𝓝 (d.J.X (sp v))] d.G ∧ ¬ d.R.active (d.J.X (sp v))) :=
 let ⟨_, p, x⟩ := h.path_near hv.1
 p.low _ x hv.2

theorem layer (hv : (wd).Band v) : d.Layer (sp v) :=
  h.good.layer _ (h.tip_near hv) hv.2

theorem wardrobe : Wardrobe d.R d.J.toLens d.G wd where
  normal := h.normal
  chart _ hv := let ⟨_, _, x⟩ := h.path_near hv; d.J.good x
  under _ hv := let ⟨_, p, x⟩ := h.path_near hv; p.sound _ x
  low _ hv := (h.low hv).mono fun g => g.1
  gap v hv := by
    refine ⟨(wd).w v, .rfl, ?_, ?_⟩
    · have g := h.normal _ hv
      ugrow [g.w_le, g.d_pos, h.depth hv]
    · simp only [W, win, redWindow, Real.rpow_natCast]
      exact (h.layer hv).1
  aligned v hv i j := h.good.aligned _ (near_iff.mp (h.tip_near hv)) hv.2 i j

theorem signal (ho : ω ∈ d.Ω) : Signal ω P wd ω.a d.slow (d.fast ω) := by
  have g (v : Hy (V 5)) (hv : (wd).Low v) := (h.low hv).mono fun g => g.2
  refine h.wardrobe.signal g ?_ ?_
  · exact fun v hv e => g v ⟨hv.1, h.pass.launch v hv.1 (by ugrow [e])⟩
  · intro v hv ac
    obtain ⟨_, k, b⟩ := (h.layer hv).2 ω ho ac
    constructor
    · simp only [W, win, redWindow, Real.rpow_natCast]
      exact b
    · have pn := (h.time_near hv).map_nhds (h.mom a h.center)
      rw [h.pass.covector] at pn
      have m := h.good.path.self_of_nhds.mirror true
      exact transverse h.good.sector hv.2 (h.depth hv) b.phase k pn
        (m.tends.near (h.tip_near hv)) m.symmetric h.trans

theorem exit (u : Hy X4) (hu : Near (𝓝 ((d.J.send P).x P.H)) u) : Ev (u ∉ d.D) := by
  have x : Near (𝓝 (P.x P.H)) (d.J.Z u) := by
    have f := (d.J.tendZ (d.J.X₀ (P.x P.H))).near hu
    rwa [d.J.zx] at f
  have m : P.H ∈ Set.Icc 0 P.H := ⟨h.pass.good.pos.le, le_rfl⟩
  have t : Ev (d.J.Z u ∉ closure d.S.domain) := by
    simpa using h.pass.terminal (tx P.H (d.J.Z u))
      ⟨.of_forall m, by simpa [Passage.dist] using near_iff.mp x⟩
      (by simp only [tx_zero, sub_self]; ugrow [])
  refine ev_not.mpr fun hm => ?_
  have b := (h.path _ m).target _ x ((hm.and d.J.inv).mono fun ⟨hm, _, e⟩ => by rw [e]; exact hm)
  exact ev_const.mp ((b.and t).mono fun ⟨b, t⟩ => t (subset_closure b.1))

theorem start : d.J.Z₀ ((d.J.send P).x 0) ∈ d.S.lower := by
  have v : P.Halo (tx 0 (P.x 0)) :=
    ⟨.of_forall ⟨le_rfl, h.pass.good.pos.le⟩, near_iff.mp (by simp; exact .const _)⟩
  simpa [Glass.send, d.J.zx] using
      ev_const.mp (h.pass.launch _ v (by simp only [tx_zero]; ugrow []))

theorem trajectory : Trajectory d.A σ (d.J.send P).x (d.J.send P).p (Set.Icc 0 a) := by
  refine d.J.send_trajectory h.pass.actual ?_
  intro s hs
  have t := (h.path s ⟨hs.1, hs.2.trans h.center.2⟩).ref
  exact ⟨t.tends.contDiffAt.differentiableAt (by decide), t.symmetric⟩

theorem Ready' : Ready K d.metric P wd :=
  h.ready (by rw [← lift_metric]; exact h.wardrobe.background.a)

variable {w : Hy (Wavelet ι)} {ξ : Hy (X4 → ℝ)} {b : Hy ℝ} {c : Hy (X4 → ι → ℂ)}

theorem gentle (k : d.J.Test P ω d.n d.D d.e b ξ c w) (hv : (wd).Band (d.J.back v))
    (hf : Rest ω wd {d.n} w (d.J.back v))
    (f : Hy (ℝ → X4)) (t : Hy ℝ) (he : Ev (f t = sp v)) (ja : AllJetAt .base 1 f t)
    (jr : AllJetAt .base 1 (fun s => (d.J.Z (f s) - d.J.Z (sp v)) /
      d.S.r.scale4 (d.S.ρ (sp (d.J.Z (sp v))))) t) :
    Gentle ω (d.n + 2) (d.J.wave w) (fun s => tx (v 0) (f s)) t := by
  have vt := h.time_near hv
  simp only [Glass.back, tx_zero] at vt
  let T := (txCLE 4).toContinuousLinearMap
  refine k.gentle hv.1 hf (he.mono fun e => by rw [e]; simp)
    ((AllJetAt.prodMk (.const (near_bdd vt)) ja).map T)
    ((AllJetAt.prodMk (AllJetAt.zero (F := ℝ)) jr).map T) ?_ ?_
  · have g (l : X4) : 0 / l = 0 := by ext; simp
    exact he.mono fun e => by rw [e, sub_self, g]; exact map_zero T
  · filter_upwards [(h.normal _ hv).d_pos] with i p s
    simp only [Glass.back, W, win, redWindow, sp_tx, tx_zero] at p ⊢
    ext j
    induction j using Fin.cases with
    | zero => exact (by rw [Pi.add_apply, Pi.mul_apply];change _ = _ + _ * 0; simp)
    | succ j =>
      change _ = d.J.Z (sp v) j + d.S.r.scale4 _ j * ((_ - _) / d.S.r.scale4 _ j)
      rw [mul_div_cancel₀ _ (d.S.r.scale4_pos p j).ne', add_sub_cancel ..]
      rfl

theorem upgrade (ho : ω ∈ d.Ω) (k : d.J.Test P ω d.n d.D d.e b ξ c w)
    (out : ∀ u : Hy (V 5), P.Halo u →
      Clean ω w u ∨ ((wd).Band u ∧
        (Ev (¬ (d.fast ω).active u) → Rest ω wd {d.n} w u))) :
    (∀ v : Hy (V 5), (d.J.send P).Here v → Ev (sp (d.J.Z (sp v)) = 0) →
      Clean ω (d.J.wave w) v) ∧
    (d.quiet = true →
      QuietExtras ω (d.J.send P) d.n d.J.Z d.S d.hit (d.J.wave w)) := by
  have split (v : Hy (V 5)) (hv : (d.J.send P).Here v) :
      Clean ω (d.J.wave w) v ∨
      ((wd).Band (d.J.back v) ∧ Ev (d.J.Z (sp v) ∈ d.S.band) ∧
      (d.quiet = true → Rest ω wd {d.n} w (d.J.back v))) := by
    by_cases hs : Ev (v ∈ tsupport (d.J.wave w).r)
    case neg => exact .inl (clean_of_out hs)
    have z := k.test.supp _ (d.J.back_here hv) (d.J.back_supp hs)
    rcases out _ z with f | ⟨band, g⟩
    · exact .inl (d.J.clean h.pass.good z f)
    · refine .inr ⟨band, ?_, fun e => g (ev_not.mpr fun ac => ?_)⟩
      · simpa [Glass.back, W, win, redWindow] using band.2
      · exact Bool.false_ne_true (((h.layer band).2 ω ho ac).1.symm.trans e)
  constructor
  · intro v hv e
    rcases split v hv with f | ⟨_, band, _⟩
    · exact f
    exfalso
    apply ev_const.mp
    filter_upwards [band, e] with i z e
    have p := h.good.sector.ρ_pos z
    simp [e, Sector.ρ] at p
  · intro e v hv
    rcases split v hv with f | ⟨band, g, r⟩
    · exact .inl f
    have t := h.tip_near band
    simp only [Glass.back, sp_tx] at t
    exact .inr ⟨g, near_iff.mp (((d.J.tendX _).near t).congr (d.J.inv.mono fun i => i.2 _)),
      h.gentle k band (r e)⟩

theorem travel [Crossing] (ho : ω ∈ d.Ω) {q : Hy X4}
    (hb : Mid ω b) (hq : ‖q - (d.J.send P).p 0‖ ≺ 1)
    (hc : Kick ω.sub ((d.J.send P).x 0) c) :
    ∃ w, Shard ω (d.J.send P) false {d.n} d.D d.e b (fun x => q ⬝ᵥ x) c w ∧
      (∀ v : Hy (V 5), (d.J.send P).Here v → Ev (sp (d.J.Z (sp v)) = 0) → Clean ω w v) ∧
      (d.quiet = true → QuietExtras ω (d.J.send P) d.n d.J.Z d.S d.hit w) := by
  obtain ⟨χ, hχ, cov⟩ := mask (ω := ω) h.good.sector h.good.margin h.gate (fun _ => h.depth)
  have m : Modeled ω P wd χ {d.n} (d.J.X ⁻¹' d.D) ((d.fast ω).physical ω d.slow)
      (d.J.shift d.e) := by
    refine h.wardrobe.modeled (fun _ hv => (h.low hv).mono fun x => x.2) ?_
    intro v hv mem
    obtain ⟨_, s, x⟩ := h.path_near hv
    exact ⟨cov v hv (s.target _ x mem), s.attest _ x mem ω ho⟩
  have kick := d.J.kick (z := P.x 0) hc
  have r : Passable wd P d.slow.a (fun z => q ⬝ᵥ d.J.X z) ω.sub (c ∘ d.J.X) := by
    rw [lift_metric]
    exact h.Ready' _ (h.launch q (near_iff.mpr hq)) _ _ kick
  obtain ⟨w, s, f, g⟩ := Crossing.build (τ := false) hb kick h.pass.good h.normal (by simp)
    h.wardrobe.background r (h.signal ho) hχ m
  have k : d.J.Test P ω d.n d.D d.e b (fun x => q ⬝ᵥ x) c w := ⟨h.pass.good, h.mom, s⟩
  refine ⟨_, k.shard, h.upgrade ho k fun v hv => ?_⟩
  rcases hχ.cover v hv with z|z
  · exact .inl (f v hv z)
  · exact .inr ⟨z, g v hv z⟩

end Route

theorem choose [CrossingAPI] (h : d.Good) (p : X4) {σ : ℝ} (hs : σ=1 ∨ σ= -1)
    (hv : 0 < σ * (d.refMetric true d.tip *ᵥ p) 1)
    (F : X4 × X4 → Prop) (hf : ∀ᶠ z in 𝓝 (d.tip, p), F z) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ K P, d.Route P a p σ K ∧
      ∀ s ∈ Set.Icc 0 P.H, F (P.x s, P.p s) := by
  obtain ⟨K, launch⟩ := d.J.launch (d.tip, p)
  have gate := eventually_eventually_nhds.mpr (Mask.gate_near h.sector h.time h.margin)
  obtain ⟨δ, hd, c⟩ := Metric.eventually_nhds_iff.mp (hf.and
    (launch.and (continuousAt_fst.eventually (h.path.and gate))))
  filter_upwards [CrossingAPI.crossing (d.crossingData h) hs hv K hd]
    with a ⟨P, pass, close, r⟩
  have all (s) (hs : s ∈ Set.Icc 0 P.H) := c (y := (P.x s, P.p s)) (by
    simpa [Prod.dist_eq, tip] using close s hs)
  obtain ⟨normal, ready⟩ := r (fun {_} => ((d.n + 5:ℕ):ℝ))
    (.of_forall (by intro; norm_cast;omega)) (.const _)
  refine ⟨K, P, ⟨h, right_ne_zero_of_mul hv.ne', pass, fun s hs => (all s hs).2.2.1,
    ?_, normal, ready, (all 0 ⟨le_rfl, pass.good.pos.le⟩).2.1⟩, fun s hs => (all s hs).1⟩
  intro v hv
  obtain ⟨s, hs, _, hx⟩ := halo_near pass.good hv
  exact hx.tendsto.eventually (all s hs).2.2.2

theorem uniform [Crossing] [CrossingAPI] (h : d.Good) :
    UniformRedCriterion d.Ω d.A d.n d.D d.e d.hit d.J.Z₀ d.J.Z d.S d.quiet := by
  intro p σ hs hv δ hd
  let q := (jacmat d.J.X₀ d.tip)ᵀ *ᵥ p
  have eq : (jacmat d.J.Z₀ (d.J.X₀ d.tip))ᵀ *ᵥ q = p := by
    rw [Matrix.mulVec_mulVec, ←Matrix.transpose_mul, d.J.JD,
      Matrix.transpose_one, Matrix.one_mulVec]
  have hz : 0 < σ * (d.refMetric true d.tip *ᵥ q) 1 := by
    rw [refMetric, inChart, ← Matrix.mulVec_mulVec, eq, ← Matrix.mulVec_mulVec]
    exact hv
  have hf : ∀ᶠ z in 𝓝 (d.tip, q), dist (d.J.sendAt z) (d.hit, p) < δ := by
    apply d.J.sendAt_cd.continuousAt.eventually (p := fun z => dist z (d.hit, p)<δ)
    have e : d.J.sendAt (d.tip, q) = (d.hit, p) := Prod.ext rfl eq
    rw [e]
    exact Metric.ball_mem_nhds _ hd
  filter_upwards [d.choose h q hs hz _ hf] with a ⟨K, P, r, f⟩
  refine ⟨_, d.J.sent r.pass.good, r.trajectory, r.pass.sign, r.pass.horizon,
    ?_, ?_, fun s hs => ?_, r.start, fun u hu => r.exit u (near_iff.mpr hu),
    fun ω ho _ _ _ => r.travel ho⟩
  · exact congrArg _ r.pass.target
  · dsimp only [Glass.send]
    rw [r.pass.target, r.pass.covector]
    exact eq
  · have g := f s hs
    rw [Prod.dist_eq, max_lt_iff] at g
    exact g

end Stage
end Through

/-! ### Setting up a stage -/

variable {a : ℕ}

theorem slot_tends {s : Hy (ℝ → Frame.Slot a)} {s₀ : ℝ → Frame.Slot a}
    (h : ∀ t, TendsCAt ∞ uf (@s) s₀ t) (ok : ∀ t, (s₀ t).OK) (x : X4) :
    TendsCAt ∞ uf (fun i => Frame.chart (@s i)) (Frame.chart s₀) x ∧
    TendsCAt ∞ uf (fun i => Frame.unchart (@s i)) (Frame.unchart s₀) x := by
  have t : TendsCAt ∞ uf (fun _ y => y 0) (fun y => y 0) x :=
    (contDiffAt_pi.mp contDiffAt_id _).tendsCAt
  have p := t.prodMk ((t.andThen (h _)).prodMk ((spCLM 3).contDiff.contDiffAt.tendsCAt))
  let o := (x 0, s₀ (x 0), sp x)
  have X : ContDiffAt ℝ ∞ (fun v => tx v.1 (v.2.1.X v.2.2)) o :=
    contDiffAt_fst.tx (Frame.Slot.cd_X contDiffAt_snd.fst contDiffAt_snd.snd)
  have Z : ContDiffAt ℝ ∞ (fun v => tx v.1 (v.2.1.inv v.2.2)) o :=
    contDiffAt_fst.tx (Frame.Slot.cd_inv contDiffAt_snd.fst contDiffAt_snd.snd (ok _))
  exact ⟨p.andThen X.tendsCAt, p.andThen Z.tendsCAt⟩

theorem slot_cont {s : ℝ → Frame.Slot a} (h : Continuous s) (ok : ∀ t, (s t).OK) :
    Continuous (Frame.chart s) ∧ Continuous (Frame.unchart s) := by
  have c : ContDiff ℝ 0 s := contDiff_zero.mpr h
  exact ⟨continuous_iff_continuousAt.mpr fun _ => (Frame.cd_chart c.contDiffAt).continuousAt,
    continuous_iff_continuousAt.mpr fun _ => (Frame.cd_unchart c.contDiffAt (ok _)).continuousAt⟩

variable {E ι : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {R : Profile E ι} {A : Principal} {y : X4} {d : Deck a ι}
variable {Ω : Set Scale} {n : ℕ} {quiet : Bool}
variable {D : Hy (Set X4)} {e : Hy (X4 → LC ι ℂ)}

def Standard.underProfile (R : Profile E ι) (G : Hy (X4 → ι → ℝ)) (g₀ : X4 → ι → ℝ) :=
  { R with g := G, g₀ }

def lowerMetric (R : Profile E ι) (g₀ : X4 → ι → ℝ) (y : X4) := R.F.a (R.p₀ y, g₀ y)

theorem Standard.under {G : Hy (X4 → ι → ℝ)} {g₀} (h : R.Standard A y)
    (he : g₀ y = R.g₀ y) (hg : ∀ᶠ x in 𝓝 y, TendsCAt ∞ uf (@G) g₀ x) :
    Standard (underProfile R G g₀) (lowerMetric R g₀) y :=
  ⟨show Profile.law R.F (R.p₀ y, g₀ y) from he.symm ▸ h.law, .rfl, h.tends_p,
    hg.mono fun _ h => h.of_le (by decide)⟩

def UniformAttested (R : Profile E ι) (Ω : Set Scale) (n : ℕ) (D : Hy (Set X4))
    (e : Hy (X4 → LC ι ℂ)) (y : X4) : Prop :=
  ∀ᶠ z in 𝓝 y, ∀ x : Hy X4, Near (𝓝 z) x → Ev (x ∈ D) → ∀ ω ∈ Ω,
    TinyJet ω (n + 2) (e - R.model ω) x

section
variable [FiniteDimensional ℝ E] [Crossing] [CrossingAPI]

theorem red_uniform (hr : R.Standard A y) (hne : Ω.Nonempty) (ha : R.UniformAttested Ω n D e y)
    (hred : ∀ ω ∈ Ω, R.Red ω d n quiet D y) :
    UniformRedCriterion Ω A n D e y d.Z₀ d.Z d.S quiet := by
  obtain ⟨ω, ho⟩ := hne
  have h := hred ω ho
  obtain ⟨g₀, he, hg⟩ := h.under
  obtain ⟨ε, hε, ht⟩ := h.target
  let j : Glass := {
    X := d.X, Z := d.Z
    inv := h.frame.mono fun f => ⟨fun _ => Frame.unchart_chart (f.2 _),
      fun _ => Frame.chart_unchart (f.2 _)⟩
    X₀ := d.X₀, Z₀ := d.Z₀
    tendX := fun x => (slot_tends h.tends h.frame₀ x).1
    tendZ := fun x => (slot_tends h.tends h.frame₀ x).2
    continuous := h.frame.mono fun f => slot_cont f.1 f.2 }
  let v : Through.Stage E ι :=
    ⟨R, d.G, A, lowerMetric R g₀, j, d.S, d.t, ε, quiet, Ω, n, D, e⟩
  rw [h.center]
  refine v.uniform ⟨h.sector, h.time, hε, ?_, h.aligned, ?_⟩
  · have t : Tendsto j.X₀ (𝓝 v.tip) (𝓝 y) := by
      rw [h.center]; exact j.dx.continuousAt
    filter_upwards [t.eventually hr.point, t.eventually (hr.under he hg).point, t.eventually hg,
      t.eventually h.low, t.eventually ht, t.eventually ha] with z ref under g low target att
    refine ⟨ref.mirror, ?_, ?_, ?_, ?_, fun u hu => att _ ((j.tendX _).near hu)⟩
    · intro i
      cases i
      · exact under.mirror.chart j
      · exact ref.mirror.chart j
    · intro u hu
      have x := (j.tendX _).near hu
      exact under.sound x (tend_all g x)
    · intro u hu hm
      refine low _ (near_iff.mp ((j.tendX _).near hu)) ((hm.and j.inv).mono fun ⟨m, g, _⟩ => ?_)
      exact (congrArg (· ∈ d.S.lower) (g u)).mpr m
    · intro u hu hm
      have f := target _ (near_iff.mp ((j.tendX _).near hu)) hm
      exact (f.and j.inv).mono fun ⟨m, g, _⟩ => (congrArg (inside d.S ε) (g u)).mp m
  · intro u hu band
    exact ⟨(h.band u (near_iff.mp hu) band).1,
      fun _ hp => ((hred _ hp).band u (near_iff.mp hu) band).2⟩

theorem red {ω : Scale}
    (hr : R.Standard A y) (ha : R.Attested ω n D e y)
    (h : R.Red ω d n quiet D y) :
    RedCriterion ω A n D e y d.Z₀ d.Z d.S quiet := by
  refine UniformRedCriterion.at_scale (Ω := {ω})
      (red_uniform hr (Set.singleton_nonempty ω) ?_ ?_) rfl
  · exact ha.mono fun _ a x hx m => by rintro _ rfl; exact a x (near_iff.mp hx) m
  · rintro _ rfl;exact h

end

lemma scale_nonempty : Nonempty Scale := by
  obtain ⟨k, hk⟩ := exists_near (atTop : Filter ℝ)
  refine ⟨k, fun x hx => ?_⟩
  obtain ⟨a, e⟩ := std_zero_iff.mp hx
  exact (e.and (hk.tendsto.eventually (eventually_gt_atTop a))).mono fun ⟨e, p⟩ => e.symm ▸ p

namespace Base

variable {F : QForm E ι} {p : X4 → E} {g : X4 → ι → ℝ} {S : Sector} {t b : ℝ}
variable {s : ℝ → Frame.Slot a} {D : Set X4} {e : X4 → LC ι ℂ}

def plain (F : QForm E ι) (p : X4 → E) (g : X4 → ι → ℝ) : Profile E ι :=
  ⟨F, p, g, p, g, fun _ => 0, fun _ => 0⟩

variable (h : Base F p g y s S t b A D e)
include h

theorem standard : (plain F p g).Standard A y :=
  ⟨h.law, h.primary, h.params.mono fun _ p => p.tendsCAt,
    (h.field_cd.eventually (by decide)).mono fun _ g => g.tendsCAt⟩

theorem attest : (plain F p g).UniformAttested Set.univ n D e y := by
  filter_upwards [h.actual.eventuallyEq_nhds] with z hz
  intro x hx _ ω _
  refine TinyJet.vanish ?_
  filter_upwards [hx.tendsto.eventually hz.eventuallyEq_nhds] with i hi
  have q : (plain F p g).eval ω = g := by
    funext x
    simp [eval, plain]
  exact hi.mono fun u hu => by rw [Pi.sub_apply, model, q, hu]; exact sub_self _

theorem aligned_plain : Aligned S t (inChart (Frame.chart s) (Frame.unchart s)
    (plain F p g).principal) := by
  intro z hz band i j
  refine (h.aligned z hz band i j).congr ?_
  have c := (show Continuous (Frame.chart s) from
    (slot_cont h.smooth.continuous h.slot).1)
  have near : Near (𝓝 y) (Frame.chart s z) := by
    rw [h.center]
    exact (near_iff.mpr hz).map_nhds c.continuousAt
  filter_upwards [near.tendsto.eventually h.primary.eventuallyEq_nhds] with _ e
  filter_upwards [((c.tendsto z).comp (S.tendsto_zoom z)).eventually e] with u eu
  dsimp only [Function.comp_apply] at eu
  rw [inChart, inChart, eu]
  rfl

theorem red_plain [LowerAPI] (hb : (n:ℝ) + 5 ≤ b) (ω : Scale) :
    (plain F p g).Red ω
      ⟨s, s, S, t, S.extend (g ∘ Frame.chart s) ∘ Frame.unchart s⟩
      n true D y := by
  let X := Frame.chart s
  let Z := Frame.unchart s
  let f := g ∘ X
  let k := S.extend f
  have inv (u) : Z (X u) = u := Frame.unchart_chart (h.slot _)
  have cz (u) : ContDiffAt ℝ ∞ Z u :=
    Frame.cd_unchart h.smooth.contDiffAt (h.slot _)
  have vy : Z y = tx t 0 := (congrArg Z h.center).trans (inv _)
  have field := WField.mono_b h.field h.sector.wvalid (b':= fun {_} => ((n + 5:ℕ):ℝ))
    (.of_forall (by intro;push_cast;exact hb))
  have smooth : WSmooth.Std {u | u 0 ∈ S.time} (fun _ => 1) k :=
    (field.lower h.sector.wvalid).extend h.sector.wvalid (.of_forall continuousOn_const)
  have off (x : Hy X4) : Ev (¬(plain F p g).active x) := .of_forall fun h =>
    h (.of_forall fun _ _ => rfl)
  refine ⟨h.sector, h.time, h.center, .of_forall ⟨h.smooth.continuous, h.slot⟩,
    h.slot, fun _ => h.smooth.contDiffAt.tendsCAt,
    ⟨k ∘ Z, ?_, ?_⟩, ?_, h.aligned_plain, ?_, ?_⟩
  · change k (Z y) = g y
    rw [vy]
    have k0 : ContinuousAt k (tx t 0) := (smooth.contDiffAt h.time).continuousAt
    have axis : Tendsto (fun v => tx t (tx v (0 : V 2))) (𝓝[<] (0 : ℝ)) (𝓝 (tx t 0)) := by
      have c : Continuous (fun v => tx t (tx v (0 : V 2))) :=
        continuous_const.tx (continuous_id.tx continuous_const)
      simpa using (c.tendsto 0).mono_left nhdsWithin_le_nhds
    have xx : Tendsto X (𝓝 (tx t 0)) (𝓝 y) := by
      rw [h.center]; exact (slot_cont h.smooth.continuous h.slot).1.tendsto _
    exact tendsto_nhds_unique ((k0.tendsto.comp axis).congr'
      ((h.sector.axis h.time).mono fun v hv => S.extend_eq f hv.2))
      ((h.field_cd.continuousAt.tendsto.comp xx).comp axis)
  · have t : Z y 0 ∈ S.time := by rw [vy]; exact h.time
    filter_upwards [((continuous_apply _).continuousAt.comp (cz y).continuousAt).eventually
      (h.sector.time.mem_nhds t)] with z hz
    exact ((smooth.contDiffAt hz).comp z (cz z)).tendsCAt
  · refine Eventually.of_forall fun _ x _ hl => ?_
    filter_upwards [hl, off x] with i hl q
    refine ⟨?_, q⟩
    change Z x ∈ S.lower at hl
    filter_upwards [(cz x).continuousAt.eventually (h.sector.isOpen_lower.mem_nhds hl)]
      with z hz
    exact ((S.extend_eq f hz.2).trans
      (congrArg g (Frame.chart_unchart (h.slot _)))).symm
  · intro z _ hz
    refine ⟨?_, fun ac => (ev_not.mp (off _) ac).elim⟩
    have j := (field.pure_sub_extend h.sector.wvalid (.const _)
      (.of_forall continuousOn_const)).band z hz
    simp only [Real.rpow_natCast, one_mul] at j
    refine j.congr (.of_forall (Eventually.of_forall fun u => ?_))
    change f _ - k (Z (X (S.zoom z u))) = _
    rw [inv]
    rfl
  · obtain ⟨ε, hε, t⟩ := h.target
    refine ⟨ε, hε, (eventually_eventually_nhds.mpr t).mono fun _ g x hx m => ?_⟩
    exact (((near_iff.mpr hx).tendsto.eventually g).and m).mono fun _ ⟨g, m⟩ => g m

theorem uniform_plain [FiniteDimensional ℝ E] [LowerAPI] [Crossing] [CrossingAPI]
    (hb : (n:ℝ) + 5 ≤ b) :
    UniformRedCriterion Set.univ A n D e y (Frame.unchart s) (Frame.unchart s) S true := by
  have := scale_nonempty
  have u := red_uniform h.standard Set.univ_nonempty h.attest (fun ω _ => h.red_plain hb ω)
  exact u

end Base

theorem uniformAPI [LowerAPI] [Crossing] [CrossingAPI] : UniformAPI where
  base h hb := Base.uniform_plain h hb

theorem profileAPI [LowerAPI] [Crossing] [CrossingAPI] [FlatAPI] : ProfileAPI where
  regular := Flat.regular
  red := red
  base h hb _ := (Base.uniform_plain h hb).at_scale (Set.mem_univ _)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.Stab.Laser.Cross.Profile.uniformAPI
  SmoothBranching.Stab.Laser.Cross.Profile.profileAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Profile
