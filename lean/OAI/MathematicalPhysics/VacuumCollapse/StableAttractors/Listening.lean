module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondLineup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondAirAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymSlope -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondEncounter -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel.Audio -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondLobbyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailArena -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondTailLinPull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailSmoothAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.SecondTailStrip -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.BoxBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsCot -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.LowContact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ZoomAPI

-- internal

/-!
# Listening: analysis tools for estimates along rays

Shared by the single-station estimate `Audible` ([V] I1), `Channel` ([V] I2),
and `Cubes`.

* Elementary interpolation in powers of depth.
* Linearized Hamiltonian (`note`, `variation`) and vanishing of axial
  contacts (`silent_variation`).
* Comoving phase coordinates: `frame` and position (`pos`); `mom` includes
  multiplication by depth, damping the otherwise growing momentum.
  Taylor gain for homogeneous functions with vanishing contacts (`deep`).
* Single-station estimates along rays: smooth past asymptotics on eligible
  rays (`Air.cold`), and converting H3 wedge estimates to bounds in ray
  patches (`Cold.high`, `Cold.note_bound`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Listening

set_option autoImplicit false
open Filter Set
open scoped Topology

@[expose] public section
noncomputable section

open StableAttractors.Extensions
open scoped Dominance

open Gauge Source Station Ray Cyl Wedge ER StableAttractors.Kernel Tail
open Aug (Run Feed)
open scoped Accelerate

variable {G : Gauge} {c : Config} {s : Station c} {b : Rates}

/-! ## Symbols -/

section
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x : ℋ E} {f : ℋ (E → F)} {M : ℋ ℝ}
  [Finite ι] {d : ℋ ℝ} {a : E} {l h r : ℝ}

/-- In a monad, if values are bounded with a good exponent `l` (in a small
positive `d`), and derivatives through order `m` with some possibly bad
exponent `h`, we get order `n` with intermediate exponent `r` (take
`r = l - n*e` if `h = l - m*e`). -/
theorem interp_fin {n m : ℕ} (hx : Cv x a) (hn : n ≤ m) {e : ℝ} (he : 0 < e)
    (hr : r ≤ l - n*e) (hh : l - m*e ≤ h)
    (hd : Ev (0 < d)) (hd' : G.Dom d 1)
    (lo : ∀ x : ℋ E, Cv x a → G.Dom (f x) (M * d ^ l))
    (hi : ∀ x : ℋ E, Cv x a → G.Sym m f x 1 (M * d ^ h)) :
    G.Sym n f x 1 (M * d ^ r) := /-impl-/ by
  have hnm : (n : ℕ∞) ≤ m := Nat.cast_le.mpr hn
  by_cases hb : G.Dom (1 : ℋ ℝ) d
  · exact ((hi x hx).lower hnm).mono (by dominance only [hb, hd', hd])
  -- Interpolate on the narrower scale d^e.
  let := Fintype.ofFinite ι
  have rich : G.Rich (fun _ : ι => d ^ (-e)) {z : ℋ E | Cv z a} (fun _ => M) := by
    have hn := hd.mono fun h => (Real.rpow_pos_of_pos h (-e)).ne'
    refine rich_width (fun _ => hn) fun y hy w hw => ⟨?_, Dom.refl⟩
    have hz : Cv w 0 := cv_zero_iff.mpr (by dominance only [(Box.iso hn).mp hw, hb, hd, he])
    simpa only [Set.mem_ofPred, add_zero] using! (show Cv y a from hy).add hz
  have inj : G.Sym m f x (fun _ => d ^ (-e)) (M * d ^ l) := by
    refine rich.sym (fun y hy => ⟨⟨(hi y hy).uc _ le_rfl, fun u hu => ?_⟩, lo y hy⟩) hx
    refine ((hi y hy).bound_one u (hu ▸ le_rfl)).trans ?_
    simp only [List.map_const', List.prod_replicate, hu]
    dominance only [hh, hd, hd']
  exact inj.decost hnm fun v hv => by dominance only [hr, hd, hd', he, hv]

/-- With all orders available (same `h`), we can keep `r` arbitrarily close to `l`. -/
theorem interp (hx : Cv x a)
    (hr : r < l) (hd : Ev (0 < d)) (hd' : G.Dom d 1)
    (lo : ∀ x : ℋ E, Cv x a → G.Dom (f x) (M * d ^ l))
    (hi : ∀ x : ℋ E, Cv x a → G.Sym ⊤ f x 1 (M * d ^ h)) :
    G.Sym ⊤ f x 1 (M * d ^ r) := /-impl-/ by
  refine Sym.of_fin fun n _ => ?_
  let e := (l-r) / (n+1 : ℝ)
  have he : 0 < e := div_pos (sub_pos.mpr hr) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt (max (n : ℝ) ((l-h)/e))
  obtain ⟨hn, hm⟩ := max_lt_iff.mp hm
  refine interp_fin hx (Nat.cast_le.mp hn.le) he ?_ ?_ hd hd' lo
    (fun y hy => (hi y hy).lower le_top)
  · have : e * (n+1) = l-r := div_mul_cancel₀ _ (by positivity)
    linarith only [this, he]
  · linarith only [(div_lt_iff₀ he).mp hm]

end

/-! ## Background -/

section
open scoped Source.Config
variable [c.Ready]

lemma focus_mem (hs : s.Good) (t) : X.cons t focus ∈ interior (tube 1) := /-impl-/
  hs.airGap_tube (hs.airGap_focus t).le

lemma glass_low (hs : s.Good) {x : ℋ (X 4)} (hx : Ev (x ∈ tube 1)) :
    (∃ m, Cv (s.glass x) m ∧ Temporal m) ∧ ordinary.Sym (c.N+2) s.glass x 1 1 := /-impl-/ by
  obtain ⟨y, hy, h⟩ := (PeriodCompact.tube hs.pos 1).jet_limit (Ev.all hs.glass_periodic)
    (fun _ _ _ hy => CvJet.fixed (hs.glass_temporal hy).smooth) hx
  exact ⟨⟨_, h.val, (hs.glass_temporal hy.1).temporal⟩, h.sym.lower (by budget c [])⟩

end

/-! ## The linearized field and its contacts -/

variable {g : Mat 4} {p : X 3}

/-- Variation of negative Hamiltonian. -/
def note (g : Mat 4) (p : X 3) : Mat 4 →L[ℝ] ℝ :=
  fderiv ℝ (fun x => -ham x 0 p) g

lemma hamilton (hg : Temporal g) (hp : p ≠ 0) :
    CAt ⊤ (fun x => -ham x.1 0 x.2) (g, p) := /-impl-/
  (CAt.thenPost (by unfold CAt; fun_prop : CAt ⊤ (fun x => (x.1, (0 : ℝ), x.2)) (g, p))
    (ham_reg hg ((radicand_zero_pos hg).mpr hp))).neg

lemma note_reg (hg : Temporal g) (hp : p ≠ 0) :
    CAt ⊤ (fun x => note x.1 x.2) (g, p) := /-impl-/
  (hamilton hg hp).fderiv_fst le_top

lemma note_smul (g : Mat 4) (p : X 3) {a : ℝ} (ha : 0 ≤ a) :
    note g (a • p) = a • note g p := /-impl-/ by
  have h : (fun x => -ham x 0 (a • p)) = a • (fun x => -ham x 0 p) := by
    ext x
    simpa using congrArg Neg.neg (ham_dil x 0 ha p)
  rw [note, h, fderiv_const_smul_field]
  rfl

lemma note_eq (hg : Temporal g) (hp : p ≠ 0) {w : Mat 4} (hw : w.Symm) :
    note g p w = w.bil (vel g 0 p) (vel g 0 p) / (2 * vel g 0 p 0) := /-impl-/ by
  have h := (radicand_zero_pos hg).mpr hp
  rw [note, fderiv_fun_neg, neg_apply]
  rw [fderiv_left ((ham_reg hg h).diff le_top), show (0 : ℝ × X 3) = (0, 0) from rfl,
    fderiv_ham hg h hw 0 0]
  rw [dotProduct_zero, delta, clock_eq hg]
  ring

/-- Negative Hamiltonian variation, along the pullback variation
of a linearized solution. -/
def variation (s : Station c) (x : Run c ℝ) (t : ℝ) (z : Phase 3) :=
  note (s.glass (event t z)) z.2 (tensor (s.orbit.linPull x) (event t z))

/-- Representative momentum for a given ratio. -/
def ratio (p : X 2) : X 3 := -X.cons 1 p

lemma ratio_ne (p : X 2) : ratio p ≠ 0 := /-impl-/ by
  intro h
  simpa [ratio] using congrFun h 0

/-- Restrict to the ratio section in momentum. -/
def off (F : Phase 3 → ℝ) (u : Stage) : ℝ :=
  F (u.1, ratio u.2)

/-- Homogeneous with vanishing axial contacts: the specified Taylor slots are zero. -/
structure Silent (c : Config) (F : Phase 3 → ℝ) : Prop where
  mono : ∀ x p a, 0 < a → F (x, a • p) = a * F (x, p)
  reg : CAt (c.N+1) (off F) pole
  zero : Source.read c (off F) = 0

/-- Differentiating contact alignment gives vanishing of the axial slots. -/
lemma silent_variation [c.Ready] (hs : s.Good) {x : Run c ℝ} {u : Feed ℝ}
    (hx : s.orbit.Lin univ u x) (hu : u.speed = 0) (t : ℝ) :
    Silent c (variation s x t) := /-impl-/ by
  obtain ⟨h, e⟩ := hx.contacts hs.host.stage hs.solves hs.host.settings hs.source hu (mem_univ t)
  refine ⟨fun y p a ha => ?_, h, e⟩
  rw [variation, note_smul _ _ ha.le]
  rfl

/-! ## Comoving frame and Taylor gain -/

/-- Spatial step of `frame`. -/
def pos (b : Rates) (d : ℝ) (x : X 3) : X 3 := focus + Wedge.dil b d x

/-- Momentum step, with extra multiplication by depth. -/
def mom (b : Rates) (d : ℝ) (p : X 3) : X 3 := fun i => d ^ (1 - wt b i) * p i

/-- Comoving-to-aligned phase map at depth `d`. -/
def frame (b : Rates) (d : ℝ) (z : Phase 3) : Phase 3 :=
  (pos b d z.1, Wedge.dil b d⁻¹ z.2)

lemma pos_cv (hb : Weights b) {d : ℋ ℝ} {d₀ : ℝ} (hd : Cv d d₀)
    {x : ℋ (X 3)} {x₀} (hx : Cv x x₀) :
    Cv (pos b d x) (pos b d₀ x₀) := /-impl-/ by
  refine cv_const.add (tendsto_pi_nhds.mpr fun i => ?_)
  exact (hd.rpow_const (.inr (hb.wt_mem i).1.le)).mul (tendsto_pi_nhds.mp hx i)

lemma mom_cv (hb : Weights b) {d : ℋ ℝ} {d₀ : ℝ} (hd : Cv d d₀)
    {x : ℋ (X 3)} {x₀} (hx : Cv x x₀) :
    Cv (mom b d x) (mom b d₀ x₀) := /-impl-/
  tendsto_pi_nhds.mpr fun i =>
    (hd.rpow_const (.inr (sub_nonneg.mpr (hb.wt_mem i).2))).mul (tendsto_pi_nhds.mp hx i)

@[simp] lemma mom_zero (b : Rates) (d : ℝ) (p : X 3) :
    mom b d p 0 = p 0 := /-impl-/ by simp [mom]

lemma frame_mom {d : ℝ} (hd : 0 < d) (p : X 3) :
    Wedge.dil b d⁻¹ p = d⁻¹ • mom b d p := /-impl-/ by
  ext i
  simp [mom, Real.rpow_sub hd, Wedge.dil, Real.inv_rpow hd.le,
    div_eq_mul_inv, mul_assoc, hd.ne']

lemma frame_un (b : Rates) (t u : ℝ) (z : Phase 3) :
    frame b (depth b t u) (uncomPhase focus b t u z) = z := /-impl-/ by
  simp [uncomPhase, dilPhase, frame, pos, dil_dil_inv (depth_pos b t u),
    dil_inv_dil (depth_pos b t u)]

-- begin internal

private def screen (z : Phase 3) : Stage := (z.1, ratioP z.2)

private lemma stage_cv (hb : Weights b) {d : ℋ ℝ} (hd : Cv d 0)
    {y : ℋ Stage} {y₀} (hy : Cv y y₀) :
    Cv (stageDil b d y) pole := by
  have hx := pos_cv hb hd hy.fst_nhds
  simp only [pos, hb.zero_dil, add_zero] at hx
  refine hx.prodMk_nhds (tendsto_pi_nhds.mpr fun i => ?_)
  have hh : 0 < 1 - αs b i := sub_pos.mpr ((hb i).2.trans (by norm_num))
  simpa only [zero_mul] using!
    (Pilot.cvpow hd hh).mul (tendsto_pi_nhds.mp hy.snd_nhds i)

private lemma mom_ratio {z : Phase 3} (hz : z.2 0 ≠ 0) (d : ℝ) :
    mom b d z.2 = (-z.2 0) • ratio (stageDil b d (screen z)).2 := by
  ext i
  induction i using Fin.cases with
  | zero => simp [ratio]
  | succ i =>
    change d ^ (1 - αs b i) * z.2 i.succ =
      -z.2 0 * -(d ^ (1 - αs b i) * ((z.2 0)⁻¹ * z.2 i.succ))
    rw [neg_mul_neg, mul_left_comm (z.2 0), mul_inv_cancel_left₀ hz]

private lemma frame_off {F : Phase 3 → ℝ} (h : Silent c F) {z : Phase 3}
    (hz : z.2 0 < 0) {d : ℝ} (hd : 0 < d) :
    F (frame b d z) = (-z.2 0) * (off F (stageDil b d (screen z)) / d) := by
  rw [Listening.frame, frame_mom hd, h.mono _ _ _ (by positivity), mom_ratio hz.ne,
    h.mono _ _ _ (neg_pos.mpr hz)]
  change d⁻¹ * (_ * off F (stageDil b d (screen z))) = _
  ring

-- end internal

/-- Contact estimate in a comoving phase patch, for a homogeneous function
with vanishing axial Taylor records. This is useful also on finite differences,
without needing exact alignment along a continuous family. -/
theorem deep (hb : Source.Good c b)
    {d : ℋ ℝ} (hd : Cv d 0) (hd' : Ev (0 < d))
    {z : ℋ (Phase 3)} {z₀} (hz : Cv z z₀) (hn : z₀.2 0 < 0)
    {F : ℋ (Phase 3 → ℝ)} {M : ℋ ℝ}
    (silent : Ev (Silent c F))
    (hi : ∀ y : ℋ Stage, Cv y pole → G.Sym (c.N+2) (off F) y 1 M) :
    G.Dom (F (frame b d z)) (M * d ^ (0.4 * αs b 0)) := /-impl-/ by
  have hn' : Cv (z.2 0) (z₀.2 0) := tendsto_pi_nhds.mp hz.snd_nhds 0
  have hc : Cv (screen z) (screen z₀) :=
    hz.fst_nhds.prodMk_nhds ((hn'.inv₀ hn.ne).smul hz.snd_nhds.xtail)
  have hq := stage_cv hb.weights hd hc
  have ht := read_zero_bound hb hd' hd.dom.of_ordinary hc.dom.of_ordinary
    (silent.mono Silent.zero) (k := 0) fun y hy => by
      rw [zero_add]
      exact hi y (cv_segment cv_const hq hy)
  have ha := hn'.dom.neg.of_ordinary.mul ht.val
  simp only [one_mul] at ha
  apply ha.congr
  evt [silent, hn'.ev (gt_mem_nhds hn), hd'] with h hn hd'
  exact (frame_off h hn hd').symm

lemma uncomPhase_reg (o : X 3) (b : Rates) (t : ℝ) (z) :
    CAt ⊤ (Function.uncurry (uncomPhase o b t)) z := /-impl-/ by
  rw [← funext (cot_uncom o b t)]
  exact (chart_uncom (k := ⊤) ..).cot_reg

/-! ## Rays to the past and H3 -/

/-- Time and phase at launch. -/
abbrev Launch := ℝ × Phase 3

/-- Time at sample, together with launch. -/
abbrev Sample := ℝ × Launch

/-- Sampled phase. -/
def fly (s : Station c) (a : Sample) := flow s.glass 0 a.2.1 a.1 a.2.2

/-- Sampled phase in comoving coordinates, anchored at time zero. -/
def ice (s : Station c) (a : Sample) := s.frost a.2.1 a.2.2 a.1

def dep (s : Station c) (a : Sample) := depth s.v 0 a.1

/-- Corresponding event on an echo. -/
def eventAt (s : Station c) (n : ℤ) (a : Sample) := event (a.1 + n*s.L) (fly s a)

def damp (s : Station c) (a : Sample) := mom s.v (dep s a) (ice s a).2

/-- Launch eligible for smooth control to the past. -/
structure Air (s : Station c) (a : Launch) : Prop where
  pilot : s.Pilot a.1 a.2
  fair : s.airLabel a.1 a.2 ∉ s.poles

/-- Bounds and limit properties of a sampled phase. -/
structure Cold (s : Station c) (a : ℋ Sample) : Prop where
  pilot : Ev (s.Pilot a.2.1 a.2.2)
  earlier : Ev (a.1 ≤ a.2.1)
  bounds : ordinary.Sym ⊤ (ice s) a 1 1
  limits : ∃ (r : ℝ) (z : Phase 3), Cv (dep s a) r ∧ Cv (ice s a) z ∧ z.1 ≠ 0 ∧
    mom s.v r z.2 ≠ 0 ∧ (r = 0 → z.2 0 < 0)

lemma dp (s : Station c) (a) : 0 < dep s a := /-impl-/ depth_pos ..

lemma fly_eq (s : Station c) (a) :
    fly s a = frame s.v (dep s a) (ice s a) := /-impl-/
  (frame_un ..).symm

lemma fly_fst (s : Station c) (a) :
    (fly s a).1 = pos s.v (dep s a) (ice s a).1 := /-impl-/
  congrArg Prod.fst (fly_eq s a)

lemma fly_snd (s : Station c) (a) :
    (fly s a).2 = (dep s a)⁻¹ • damp s a := /-impl-/
  (congrArg Prod.snd (fly_eq s a)).trans (frame_mom (dp ..) _)

variable [c.Ready]

-- begin internal

private lemma ice_reg (hs : s.Good) {a : Sample}
    (hp : s.Pilot a.2.1 a.2.2) (ht : a.1 ≤ a.2.1) :
    CAt ⊤ (ice s) a := by
  have h := hp.before hs (ht.trans_lt (hp.time_gt hs))
  have hf : CAt ⊤ (fly s) a :=
    CAt.thenPost (by unfold CAt; fun_prop : CAt _ (fun z => (z.2.1, z.1, z.2.2)) a)
      (h.reg_of (fun _ hu => (temporal_clear hu).smooth))
  exact CAt.thenPost (contDiffAt_fst.prodMk hf) (uncomPhase_reg focus s.v 0 _)

-- end internal

/-- Sample anywhere to the past, with perturbed launch.
Either samples go off to past infinity, when AirAPI supplies asymptotics
and derivative estimates, or we have an ordinary limit on the past ray. -/
lemma Air.cold (hs : s.Good) {l : Launch} (h : Air s l) {a : ℋ Sample}
    (hl : Cv a.2 l) (ht : Ev (a.1 ≤ a.2.1)) :
    Cold s a := /-impl-/ by
  have pilot := hl.ev (h.pilot.near hs)
  rcases early_or hl.fst_nhds ht with hb | ⟨t, hle, hu⟩
  · have hd := Pilot.cv_depth hs hb
    have hz := (h.pilot.frost_cv hs h.fair hl hb).1
    have hzn := hs.flake_neg (h.pilot.tube_mem hs) h.pilot.ne h.fair
    refine ⟨pilot, ht, ?_, 0, _, hd, hz, ?_, ?_, fun _ => hzn⟩
    · have hf : ordinary.Sym ⊤ _ a 1 1 :=
        Drift.id.snd.post_smooth_cv hl (h.pilot.flake_reg hs h.fair)
      have he := h.pilot.frost_error hs h.fair hl hb
      have ha := Pilot.cvpow hd (div_pos (hs.source.weights 0).1 (show (0 : ℝ) < 5 by norm_num))
      simpa only [sub_add_cancel] using! (he.mono ha.dom).add hf
    · intro e
      apply hs.flake_y (h.pilot.tube_mem hs) h.pilot.ne h.fair
      rw [e]; rfl
    · intro e
      exact hzn.ne (by simpa using congrFun e 0)
  have hz : Cv a (t, l) := hu.prodMk_nhds hl
  have hi := ice_reg hs (a := (t, l)) h.pilot hle
  have hh : s.Pilot t (fly s (t, l)) := h.pilot.advance hs (hle.trans_lt (h.pilot.time_gt hs))
  refine ⟨pilot, ht, (CvJet.fixed hi hz).sym, dep s (t, l), ice s (t, l),
    hu.post (depth_reg _ _ _ trivial).continuousAt,
    hz.post hi.continuousAt, ?_, ?_, fun h => ((dp ..).ne' h).elim⟩
  · intro e
    apply clear_nonfocus (hh.clear hs)
    rw [event, X.tail_cons, fly_fst, e]
    simp [pos]
  · intro e
    apply hh.ne
    rw [fly_snd, damp, e, smul_zero]

variable {D : Drum}

/-- On visits to the deep strip we have wedge-scale radius at least
comparable to depth, by nonvanishing comoving displacement in the limit. -/
lemma rho {a : ℋ Sample} (hd : s.Deck D) (h : Cold s a)
    {n : ℋ ℤ} (hn : Ev (eventAt s n a ∈ D.strip)) :
    ordinary.Dom (dep s a) (D.ρ (eventAt s n a)) := /-impl-/ by
  obtain ⟨_, z, _, hz, hzn, _⟩ := h.limits
  have hs := hd.sound
  have hw := hd.good.source.weights
  have hrel [Cur] : D.rel (eventAt s n a) = Wedge.dil s.v (dep s a) (ice s a).1 := by
    simp [Drum.rel, eventAt, event, fly_fst, pos, hs.center]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hzn
  have hb : Ev (eventAt s n a ∈ D.band 1) := hn.mono fun hh =>
    ⟨(hs.strip_ρ_lt hh).le, hh.2⟩
  have hr := hs.rel_dom (G := ordinary) (hs.v_band hb) i
  simp only [hrel, hd.nest.rates, Wedge.dil] at hr
  have hc := Cv.lower_dom (tendsto_pi_nhds.mp hz.fst_nhds i) hi
  dominance only [hr, hc, Ev.all (dp s a), Ev.all (hs.ρ_nonneg (eventAt s n a)), (hw.wt_mem i).1]

namespace Cold
variable {a : ℋ Sample} (h : Cold s a)

omit [c.Ready] in
lemma depth_pow (s : Station c) (a : ℋ Sample) (r : ℝ) :
    G.Sym ⊤ (fun y => dep s y ^ r) a 1 (dep s a ^ r) := /-impl-/
  (sym_depth G s.v 0 a.1 r).comp Drift.id.fst.fits_one

include h

omit [c.Ready] in
lemma bounded : ordinary.Dom (dep s a) 1 := /-impl-/ by
  obtain ⟨_, _, hd, _⟩ := h.limits
  exact hd.dom

lemma damps (hs : s.Good) : ordinary.Sym ⊤ (damp s) a 1 1 := /-impl-/ by
  refine Sym.pi fun i =>
    ((depth_pow s a (1 - wt s.v i)).mul (h.bounds.snd.apply i)).mono ?_
  dominance only [h.bounded, Ev.all (dp s a), (hs.source.weights.wt_mem i).2]

omit [c.Ready] in
lemma fits (n : ℋ ℤ) (m : ℋ (Fin 4 → ℝ))
    (hm : G.Dom (m 0) 1)
    (hd : ∀ i : Fin 3, G.Dom (m i.succ * dep s a ^ wt s.v i) 1) :
    G.Fits ⊤ (eventAt s n) a 1 m := /-impl-/ by
  refine Fits.of_coord fun i => ?_
  cases i using Fin.cases with
  | zero => exact ⟨_, Drift.id.fst.add (.const _), by simpa using hm⟩
  | succ i =>
    change ∃ t : ℋ ℝ, G.Drift ⊤ (fun y => (fly s y).1 i) a 1 t ∧ _
    simp only [fly_fst]
    refine ⟨_, (Drift.const _).add ?_, hd i⟩
    simpa using! ((depth_pow (G := G) s a (wt s.v i)).mul (h.bounds.of_ordinary.fst.apply i)).drift

lemma fits_one (hs : s.Good) (n : ℋ ℤ) :
    G.Fits ⊤ (eventAt s n) a 1 1 := /-impl-/ by
  refine h.fits n _ Dom.refl fun i => ?_
  simp only [Pi.one_apply, one_mul]
  dominance only [h.bounded, Ev.all (dp s a), (hs.source.weights.wt_mem i).1]

lemma advance (hs : s.Good) (n : ℋ ℤ) :
    Ev (s.Pilot (a.1+n*s.L) (fly s a)) := /-impl-/ by
  evt [h.pilot, h.earlier] with hp ht
  exact (hp.advance hs (ht.trans_lt (hp.time_gt hs))).echo hs n

lemma wedge (hd : s.Deck D) (n : ℋ ℤ) :
    Ev (eventAt s n a ∈ interior D.wedge ∧ eventAt s n a ∈ D.punct) := /-impl-/ by
  evt [h.advance hd.good n] with hp
  have hw := hd.air_inside hp.inside
  rw [interior_inter] at hw
  exact ⟨hw.1, interior_subset hw.2⟩

/-- All-order wedge estimates transported to the sampling variables.
Each spatial event derivative in these variables costs only the comoving
scale in its coordinate, paying for the wedge symbol cost via `rho`. -/
lemma high (hd : s.Deck D)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : ℋ (Set ℝ)} {w : ℋ (ℝ → ℝ)} {r : ℝ} (hr : 0 ≤ r) {f : ℋ (X 4 → E)}
    (hf : WSmooth G D I w r f) {n : ℋ ℤ} (hn : Ev (a.1+n*s.L ∈ I)) :
    G.Sym ⊤ (fun y => f (eventAt s n y)) a 1 (w (a.1+n*s.L)) := /-impl-/ by
  have hw := h.wedge hd n
  by_cases hs : Ev (eventAt s n a ∈ D.strip)
  · refine (hf.strip (Ev.all hd.sound) hr (hn.and (hs.and (hw.mono And.right)))).comp ?_
    refine h.fits n _ Dom.refl fun i => ?_
    have hl := rho hd h hs
    have hp' := (hs.and hw).mono fun hy => (hd.sound.strip_ρ hy.1 hy.2.2).1
    simp only [Drum.cost, X.cons_succ, hd.nest.rates]
    dominance only [hl, hp', Ev.all (dp s a), (hd.good.source.weights.wt_mem i).1]
  · refine (hf.outside (eventAt s n a) ?_).comp (h.fits_one hd.good n)
    exact hn.and ((hw.mono (fun h => interior_subset h.1)).and (Ev.not_iff.mpr hs))

end Cold

/-- Crude all-order bound on Hamiltonian variation as a linear form. -/
lemma Cold.note_bound {a : ℋ Sample} (ha : Cold s a) (hd : s.Deck D) (n : ℋ ℤ) :
    ordinary.Sym ⊤ (fun y => note (s.glass (eventAt s n y)) (fly s y).2) a 1
      (dep s a)⁻¹ := /-impl-/ by
  have hs := hd.good
  have hg := (ha.high hd hs.source.m_positive.le hd.pull.smooth
    (n := n) (Ev.all (mem_univ _))).clm unpackCLM
  have hu : Ev (eventAt s n a ∈ tube 1) := (ha.advance hs n).mono fun hp => hp.tube_mem hs
  obtain ⟨_, hc, ht⟩ := (glass_low hs hu).1
  obtain ⟨_, _, hd, hz, _, hp, _⟩ := ha.limits
  have hc := hc.prodMk_nhds (mom_cv hs.source.weights hd hz.snd_nhds)
  have hn := (hg.prodMk (ha.damps hs)).drift.post_smooth_cv hc (note_reg ht hp)
  have hi : ordinary.Sym ⊤ (fun y => (dep s y)⁻¹) a 1 (dep s a)⁻¹ := by
    simpa [Real.rpow_neg (dp s _).le] using Cold.depth_pow (G := ordinary) s a (-1)
  simp only [fly_snd, note_smul _ _ (inv_nonneg.mpr (dp ..).le)]
  simpa only [mul_one] using! hi.smul hn

/-- Launch from a lobby port. -/
def point (s : Station c) (p : Port) : Launch := (p.time, s.aim p)

lemma inlet_air (hs : s.Good) {R : ℝ} (hl : s.Lobby R) {p : Port} (hp : s.Inlet R p) :
    Air s (point s p) ∧ CAt ⊤ (point s) p := /-impl-/ by
  have hx : p.1 ∈ tube R := hp.rad.le
  exact ⟨⟨hl.aim_pilot hs hx hp.ne, (hl.past_eq hs hx).symm ▸ hp.past⟩,
    hl.aim_reg hs hx hp.ne⟩

lemma hit_eventAt (hs : s.Good) (p : Port) (n : ℤ) (t : ℝ) :
    (p.shift (n*s.L)).hit s.glass (t+n*s.L) = eventAt s n (t, point s p) := /-impl-/ by
  rw [Port.hit, Sky.hit, Port.ride_shift (hs.glass_periodic.int_mul n)]
  rfl

lemma rate_note (hs : s.Good) {p : Port} (hp : s.Pilot p.time (s.aim p))
    (w : TenF) (n : ℤ) {t : ℝ} (ht : t ≤ p.time) :
    let a : Sample := (t, point s p)
    let z := eventAt s n a
    Kernel.rate s.glass w (p.shift (n*s.L)) (t+n*s.L) =
      -note (s.glass z) (fly s a).2 (tensor w z) := /-impl-/ by
  intro a z
  have ha : s.Pilot (t+n*s.L) (fly s a) :=
    (hp.advance hs (ht.trans_lt (hp.time_gt hs))).echo hs n
  have hT := (temporal_clear (ha.clear hs)).temporal
  have hl : (p.shift (n*s.L)).l s.glass (t+n*s.L) = vel (s.glass z) 0 (fly s a).2 := by
    rw [Port.l, Port.q, Sky.q, Port.ride_shift (hs.glass_periodic.int_mul n),
      ← Port.hit, hit_eventAt hs]
    rw [Mat.mv_neg, neg_neg]
    rfl
  rw [Kernel.rate, hl, hit_eventAt hs, neg_div]
  exact congrArg Neg.neg (note_eq hT ha.ne (unpack_symm _)).symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Listening
