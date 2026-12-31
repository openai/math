module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthQAimDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Infer.FifthSenseDetection
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryInstalled
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcArchBack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi

/-!
# Triple comparisons give calibration bounds (Sense.2–4)

Export `infer_sz`. Here we do the interpolation
of Sense.2 and close the bootstrap from `Detection.quick`.

For each of three grids (indexed by beam pair `a`), compare slot 0
(`s=false`, pair a) with slot 1 (`s=true`, pair 0):

* `Low.approx`: polynomial approximation of the discrepancy through
  cost −1, separately per grid variable (`Vars`). Taylor
  on slow axes (time and phase), see `degree_slow`. Exact on fast
  axes (frequency factor and split coordinates), even degree twice
  the beam polynomial degree would be affordable (`degree_fast`).
* `cv_sample`, `sampled`: sample placement for cost-free
  interpolation (subpower-bounded inverse lengths).
* `detected`: from the probe discrepancy differences (`Queried`)
  we thus have comparison on the full test region.
* `infer_sz`: close the bootstrap.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Infer

set_option autoImplicit false

open scoped Dominance Price
open Fifth ER
open Ray Fifth.Sense Poly
open scoped EstAuto

variable [Epoch]

@[expose] public section

def loom (a : Fin 3) (k : Fin 3) : Loom := .early (if k = 0 then a else 0)

/-- Center and radius bounds for the split cell. -/
structure Radius : Prop where
  offset (a : Fin 3) : K.Bd 0 (Aim.offset (loom a))
  rad (a : Fin 3) : K.Mag 0 (Aim.radius (loom a))

/-- Discrepancy differences on all triple probes (the grid samples). -/
def Queried (e : ℝ) (i : ℋ ℤ) (L : ℋ LF) : Prop :=
  ∀ P : Probe, P.trip = true →
    K.Bd e ((aimQ P false).disc i L 0 - (aimQ P false).disc i L 1)

/-- Probe threshold at a current bootstrap bound. -/
def expense (s : ℝ) := max (s-0.02*q) (-0.448)

end

section
variable [Ladder]

lemma degree_slow :
    2 + ((degree+1 : ℕ) : ℝ)*(cap-l) ≤ -1 := by
  unfold degree
  price only

lemma degree_fast : 2*d0 ≤ degree := by
  have h : 2 * (d0 : ℝ) ≤ (degree : ℝ) := by
    unfold degree
    price only
  exact_mod_cast h

end

/-- Grid variables in coordinates scaled to tame ranges. -/
abbrev Vars := TestAxis → ℝ

def space (p : Vars) : X 5 := fun i => p (.grid i)
def split (s : Bool) (p : Vars) : X 2 := fun i => p (.split s i)

def input [Cur] (s : Bool) (p : Vars) : Input :=
  (K.val ^ (-l) * p (.u s), test (space p))

/-- Discrepancy evaluated on grid variables. -/
def cellDisc [Cur] (i : ℤ) (L : LF) (a : Fin 3) (s : Bool) (p : Vars) : ℂ :=
  trialDisc i L (input s p).2 (input s p).1 (p .freq) (.early a) (split s p)

def isSlow : TestAxis → Bool
  | .grid _ | .u _ => true
  | _ => false

section Update
open Function (update)
variable (p : Vars) (s : Bool) (k : TestAxis)

omit [Epoch] in
lemma poly (u : TestAxis) : Uni 1 (fun t => update p k t u) := by
  by_cases h : u = k
  · simpa [h] using Uni.id
  · simp only [Function.update_of_ne h]
    exact Uni.const _

lemma affine [Cur] (t : ℝ) :
    input s (update p k t) = input s (update p k 0) +
      t • (input s (update p k 1) - input s (update p k 0)) := by
  have aux (c : ℝ) (u : TestAxis) : c * update p k t u =
      c * update p k 0 u + t * (c * update p k 1 u - c * update p k 0 u) := by
    by_cases h : u = k
    · simpa [h] using mul_comm c t
    · simp [h]
  refine Prod.ext (aux _ _) (Prod.ext ?_ ?_) <;> funext i <;>
    simp only [input, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, Prod.fst_add,
      Prod.smul_fst, Prod.fst_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, test_pos]
  · exact aux _ _
  · induction i using Fin.cases with
    | zero => simp
    | succ i =>
      simp only [test_angle]
      exact aux _ _

omit [Epoch] in
lemma freeze (t : ℝ) (hk : isSlow k = true) :
    update p k t .freq = p .freq ∧ split s (update p k t) = split s p := by
  unfold split; cases k <;> simp [isSlow] at hk <;> simp

lemma freeze_input [Cur] (t : ℝ) (hk : isSlow k = false) :
    input s (update p k t) = input s p := by
  unfold input space; cases k <;> simp [isSlow] at hk <;> simp

omit [Epoch] in
lemma part_poly (T : Trio) (b : Bool) :
    Uni 1 (fun t => T.part (split s (update p k t)) b) := by
  have hx : Uni 1 (fun t => Trio.Xcoord (split s (update p k t)) b) := by
    cases b
    · exact poly p k _
    · exact (Uni.const 1).sub (poly p k _)
  have hy : Uni 1 (fun t => Trio.Ycoord (split s (update p k t)) b) := by
    cases b
    · exact poly p k _
    · exact (poly p k _).neg
  exact ((Uni.const _).add (hx.smul_const _)).add (hy.smul_const _)

end Update

section Window
variable (s : Bool) {p r : ℋ Vars}

lemma window (hp : K.Bd 0 p) : Window (input s p) where
  time := ((K.pow_mag _).1.mul (hp.coord _)).mono (by simp)
  box := test_box (Scale.Bd.pi (fun _ => hp.coord _))

lemma diff [Kit] (hp : K.Bd 0 p) (hr : K.Bd 0 r) :
    K.Bd (-l) (input s p - input s r) := by
  have h := window s hp
  have g := window s hr
  refine (h.time.sub g.time).prodMk ?_
  have hl : 0 < l := Epoch.tiny_pos _
  refine ((h.box.pos.bd.sub g.box.pos.bd).mono (by price only [hl])).prodMk ?_
  apply Scale.Bd.pi
  intro i
  induction i using Fin.cases with
  | zero => simpa [input] using (Scale.Bd.zero (K := K) (E := ℝ) (b := -l))
  | succ i =>
    exact ((h.box.dir.angle i).sub (g.box.dir.angle i)).mono
      (by price only [hl, (PrismWindow.p i).1])

end Window

namespace Low
open scoped Est

open Function (update)

variable [Ladder] [Kit] {i : ℋ ℤ} {L : ℋ LF}
  (lo : Low i L) (a : Fin 3) (s : Bool) {p : ℋ Vars} {k : TestAxis}
include lo

lemma slow_approx (hp : K.Bd 0 p) (hk : isSlow k = true) :
    Approx K degree (-1) (fun t => cellDisc i L a s (update p k t)) := by
  let path : ℋ (ℝ → Input) := fun t => input s (update p k t)
  have hu (t : ℋ ℝ) (ht : K.Bd 0 t) : K.Bd 0 (update p k t) := by
    refine Scale.Bd.pi fun b => ?_
    by_cases h : b = k
    · simpa [h]
    · simpa [h] using hp.coord b
  let f : ℋ (Input → ℂ) := fun w =>
    trialDisc i L w.2 w.1 (p .freq) (.early a) (split s p)
  have hs (t : ℋ ℝ) (ht : K.Bd 0 t) :
      K.Sym cap 2 f (path 0 + t • (path 1 - path 0)) := by
    simp only [path, ← affine]
    exact lo.disc a (window s (hu t ht))
      (Scale.Bd.pi (fun _ => hp.coord _)) (hp.coord _)
  have hv : K.Bd (-l) (path 1 - path 0) := diff s (hu 1 (by est)) (hu 0 .zero)
  have hn : Ev (K.val ^ cap ≠ 0) := Ev.all (Real.rpow_pos_of_pos K.pos _).ne'
  obtain ⟨g, hg, he⟩ := Approx.line hs
    ((Gauge.Box.iso hn).mpr (by dominance only [hv])) degree_slow
  refine ⟨g, hg, fun t ht => (he t ht).congr ?_⟩
  evt []
  simp only [f, path, ← affine, cellDisc, (freeze p s k t hk).1, (freeze p s k t hk).2]

lemma fast_approx (hk : isSlow k = false) :
    Approx K degree (-1) (fun t => cellDisc i L a s (update p k t)) := by
  have hd : 1 ≤ 2*d0 := by
    have h : 1 ≤ 2 * (d0 : ℝ) := by price only
    exact_mod_cast h
  apply Approx.of_poly
  evt [lo.read_poly a, lo.read_poly (a+1)] with ha hb
  simp only [cellDisc, freeze_input p s k _ hk]
  let T := trio a (input s p)
  have hr := poly p k .freq
  have hx := ha (trialX (input s p)) (hr.smul (part_poly p s k T false))
  have hy := hb (trialX (input s p)) (hr.smul (part_poly p s k T true))
  have hφ := ((hr.smul_const (rayPhi i L (input s p))).smul_const Complex.I).mono hd
  simp only [smul_eq_mul, Complex.real_smul, mul_comm _ Complex.I] at hφ
  exact ((hx.add hy).sub hφ).mono degree_fast

lemma approx : ApproxSep K degree (-1) (cellDisc i L a s) := by
  intro p hp k
  cases h : isSlow k
  · exact lo.fast_approx a s h
  · exact lo.slow_approx a s (Scale.Bd.pi hp) h

end Low

/-! Placement of the interpolation samples. -/

def slot (s : Bool) : Fin 3 := if s then 1 else 0

def center [Cur] (a : Fin 3) : Vars
  | .grid i => probeCenter i
  | .freq => 0.999
  | .u _ => -0.9
  | .split s i => Aim.offset (loom a) (slot s) i

def scale [Cur] (a : Fin 3) : Vars
  | .grid _ => cluster ^ 2
  | .freq => 0.002
  | .u _ => 0.3
  | .split .. => Aim.radius (loom a)

def sample [Cur] (P : Probe) : Vars
  | .grid i => testInv (probeRay P 0) i
  | .freq => P.freq K.val
  | .u s => P.u false (slot s) K.val
  | .split s i => (aimQ P false).xy (slot s) i

section

variable [ProbeGeometry] (R : Radius) (a : Fin 3)
include R

lemma bd_center (k : TestAxis) : K.Bd 0 (center a k) := by
  have h : K.Bd 0 probeCenter := by dominance only [ProbeGeometry.center]
  cases k
  · exact h.coord _
  · exact K.const_bd _
  · exact K.const_bd _
  · exact ((R.offset a).coord _).coord _

omit [ProbeGeometry] in
lemma mag_scale (k : TestAxis) : K.Mag 0 (scale a k) := by
  cases k <;> simp only [scale]
  · dominance only [cluster_mag]
  · exact K.const_mag (by norm_num)
  · exact K.const_mag (by norm_num)
  · exact R.rad a

open Filter

lemma cv_sample (n : TestAxis → Node) (k : TestAxis) :
    Cv ((sample (.triple a n) k - center a k) / scale a k) (node degree (n k)) := by
  let P := Probe.triple a n
  have es (s : Bool) : (slot s != 0) = s := by cases s <;> decide
  cases k with
  | grid i =>
    have h : Cv ((cluster ^ 2)⁻¹ • (testInv (probeRay P 0) - probeCenter)) P.grid := by
      simpa only [sub_add_cancel, zero_add] using
        ((ProbeGeometry.flight P).sample.add_const P.grid)
    simp only [sample, center, scale, div_eq_inv_mul]
    exact tendsto_pi_nhds.mp h i
  | freq =>
    simp only [sample, center, scale, Probe.freq]
    refine tendsto_const_nhds.congr' ?_
    evt []
    ring
  | u s =>
    have h : Cv ((sample P (.u s) - center a (.u s)) / scale a (.u s))
        ((P.u₀ (slot s) - -0.9) / 0.3) :=
      ((P.u_lim K false (slot s)).sub_const (-0.9)).div_const _
    have he : (P.u₀ (slot s) - -0.9) / 0.3 = node _ (n (.u s)) := by
      simp only [P, Probe.u₀, es]; ring
    exact he ▸ h
  | split s i =>
    refine tendsto_const_nhds.congr' ?_
    evt [(R.rad a).2.ne_zero] with hn
    let b := Aim.offset (loom a) (slot s)
    change node _ (n (.split s i)) =
      ((b + Aim.radius (loom a) • P.offset (slot s)) i - b i) / Aim.radius (loom a)
    simp [P, Probe.offset, es, hn]

omit R

lemma origin (P : Probe) :
    Ev (test (space (sample P)) = (aimQ P false).origin ∧
      P.freq K.val = (aimQ P false).L / K.val ^ q) := by
  evt [(ProbeGeometry.flight P).freq] with h
  have hm : 0 < K.val ^ q := Real.rpow_pos_of_pos K.pos q
  have hn : 0 < -(probeRay P 0).2 0 := by
    rw [h]; exact mul_pos hm (lt_of_lt_of_le (by norm_num) (P.freq_mem K.one_lt.le).1)
  let z := probeRay P 0
  constructor
  · have ht := test_testInv z (neg_pos.mp hn).ne
    have hf := congrArg Prod.fst ht
    refine Prod.ext hf ?_
    change (test (testInv z)).2 = (-z.2 0)⁻¹ • z.2
    exact (inv_smul_eq_iff₀ hn.ne').mpr (congrArg Prod.snd ht).symm |>.symm
  · change _ = -(probeRay P 0).2 0 / _
    rw [h, mul_div_cancel_left₀ _ hm.ne']

lemma sampled (P : Probe) (i : ℋ ℤ) (L : ℋ LF) :
    Ev (cellDisc i L P.pair false (sample P) = (aimQ P false).disc i L 0 ∧
        cellDisc i L 0 true (sample P) = (aimQ P false).disc i L 1) := by
  evt [origin P] with h
  have hr : sample P .freq = (aimQ P false).L / K.val ^ q := h.2
  simp only [cellDisc, input, h.1, hr]
  exact ⟨rfl, rfl⟩

end

/-! Grid estimate. -/

section
variable [Ladder] [Kit] [ProbeGeometry] (R : Radius)
    {e : ℝ} (he : -1 ≤ e) {i : ℋ ℤ} {L : ℋ LF}
    (lo : Low i L) (hq : Queried e i L)
include R he lo hq

lemma interpolate (a : Fin 3) (p : ℋ Vars) (hp : ∀ k, K.Bd 0 (p k)) :
    K.Bd e (cellDisc i L a false p - cellDisc i L 0 true p) := by
  have h := ((lo.approx a false).sub (lo.approx 0 true)).mono le_rfl he
  refine h.of_grid_cell (node_injective _) (center a) (scale a) (bd_center R a)
    (mag_scale R a) _ (cv_sample R a) ?_ p hp
  intro n
  refine (hq (.triple a n) rfl).congr ?_
  evt [sampled (.triple a n) i L] with h
  rw [← h.1, ← h.2]; rfl

def packVars [Cur] (y : X 5) (r t : ℝ) (xy : X 2) : Vars
  | .grid i => y i
  | .freq => r
  | .u false => (K.val ^ (-l))⁻¹ * t
  | .split false i => xy i
  | _ => 0

lemma detected : Detection e i L where
  toLow := lo
  floor := he
  compare {y} hy {r} hr {t} ht a {xy} hxy := by
    let p : ℋ Vars := packVars y r t xy
    have hp (k) : K.Bd 0 (p k) := by
      cases k with
      | grid i => exact hy.coord _
      | freq => exact hr
      | u s =>
        cases s
        · simp only [p, packVars]
          dominance only [ht]
        · exact .zero
      | split s i =>
        cases s
        · exact hxy.coord _
        · exact .zero
    apply (interpolate R he lo hq a p hp).congr
    evt []
    have hn := (Real.rpow_pos_of_pos K.pos (-l)).ne'
    simp only [p, cellDisc, input, packVars, mul_inv_cancel_left₀ hn, mul_zero]
    rfl

end

/-! Bootstrap (the triple comparison itself uses previous SZ bounds). -/

lemma Quick.mono {i : ℋ ℤ} {L : ℋ LF} {s t : ℝ} (h : Quick s i L) (hst : s ≤ t) :
    Quick t i L where
  metric hx := (h.metric hx).mono (sub_le_sub_right hst _)
  read a _ _ hx hs := (h.read a hx hs).mono hst

/-- SZ inference at one epoch. Requires triple-probe comparison
(in discrepancy form) at each current bootstrap bound `s`. -/
public theorem infer_sz [Ladder] [Kit] [ProbeGeometry] (R : Radius)
    (i : ℋ ℤ) (h : ℋ TenF) (hh : Clean h)
    (test : ∀ s, -0.44 ≤ s → s ≤ 10 → SZ s i (linLowLF h) →
      Queried (expense s) i (linLowLF h)) :
    SZ (-0.44) i (linLowLF h) := by
  have lo : Low i (linLowLF h) := ⟨PrintKit.clean_dir hh, PrintKit.clean i hh⟩
  -- Induct on saving (negative of the growth exponent).
  refine arch_up (fun x => SZ (-x) i (linLowLF h)) (show -10 ≤ 0.44 by norm_num)
    (show 0 < 0.01*q by price only) ?_ ?_
  · rw [neg_neg]
    exact (Quick.start lo).sz lo
  intro x y hx hxy hy step hz
  have he : -1 ≤ expense (-x) := le_max_of_le_right (by norm_num)
  have hq := test (-x) (neg_le_neg (hxy.trans hy)) (neg_le.mp hx) hz
  have gain : cost (expense (-x)) ≤ -y := by unfold expense; price only [hy, step]
  exact ((detected R he lo hq).quick.mono gain).sz lo

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Infer
