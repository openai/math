module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Upright.Board
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.FirstMatEntry

/-!
# Short-line correction

The transport primitive uses line statistics on lengths N^η wavelengths
(corresponding to paper V D11). Averages cost N^(-η/10), the needed power
gain inside the transport identity. To track the symbol bounds we use
an independent fast variable. The line slope and other profile data do
not see this variable; even differentiating the slope therefore incurs
only N^η besides standard slow-symbol costs.

We also pay attention to parity in frequency, exact scaling symmetry,
and to the various different symbol bounds needed to input positive
patch comparison, sharp-symbol calculus, and ordinary boundedness.

The correction symbol is `fix`. Its sheet satisfies the transport
condition required for `Ledger` by `fix_corrects`. Also `fix_sharp`,
`fix_cost` give symbol bounds, `fix_real` exact symmetries.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Upright

set_option autoImplicit false

open scoped Accelerate FastAdditive FastGear

noncomputable section

attribute [local instance] Run.curr

open scoped Dominance

open Set Filter Solve
open Torus (br)
open scoped Matrix.Norms.Elementwise Topology

open MeasureTheory Gauge
open DSS.Regime (br_facts)

/-! ## A segment primitive -/

def tube := Ioo (-2 : ℝ) 2

theorem tube_sub : uIcc 0 1 ⊆ tube := by
  rw [uIcc_of_le zero_le_one]
  exact Icc_subset_Ioo (by norm_num) (by norm_num)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem moving {F : ℝ → E} (hf : ContinuousOn F tube) :
    HasDerivAt (fun h => ∫ x in h+0..h+1, F x) (F 1 - F 0) 0 := by
  have hop : IsOpen tube := isOpen_Ioo
  have a := tube_sub (left_mem_uIcc (a := 0) (b := 1))
  have b := tube_sub (right_mem_uIcc (a := 0) (b := 1))
  have ni := intervalIntegral.integral_hasFDerivAt
    (hf.mono tube_sub).intervalIntegrable
    (hf.stronglyMeasurableAtFilter hop 0 a)
    (hf.stronglyMeasurableAtFilter hop 1 b)
    (hf.continuousAt (hop.mem_nhds a)) (hf.continuousAt (hop.mem_nhds b))
  let f (h : ℝ) := (h+0, h+1)
  rw [show ((0:ℝ), (1:ℝ)) = f 0 by simp [f]] at ni
  have d : HasDerivAt f (1, 1) 0 := ((hasDerivAt_id' (0:ℝ)).add_const 0).prodMk
    ((hasDerivAt_id' (0:ℝ)).add_const 1)
  simpa [Function.comp_def, f] using ni.comp_hasDerivAt _ d

/-- Triangular primitive: differentiating translations pulls out the
value at the basepoint minus the (flat) average. -/
theorem primitive_deriv {F : ℝ → E} (hf : ContinuousOn F tube) :
    HasDerivAt (fun h => ∫ t in (0:ℝ)..1, (t-1) • F (h+t))
      (F 0 - ∫ t in (0:ℝ)..1, F t) 0 := by
  let G (x : ℝ) := (x-1) • F x
  have hg : ContinuousOn G tube := (continuousOn_id.sub continuousOn_const).smul hf
  have d : HasDerivAt (fun h => (∫ x in h+0..h+1, G x) - h • ∫ x in h+0..h+1, F x)
      (F 0 - ∫ t in (0:ℝ)..1, F t) 0 := by
    simpa [G] using! (moving hg).sub ((hasDerivAt_id' (0:ℝ)).smul (moving hf))
  apply d.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one] with h hh
  have hs : uIcc (h+0) (h+1) ⊆ tube := by
    rw [uIcc_of_le (by linarith)]
    exact Icc_subset_Ioo (by linarith [hh.1]) (by linarith [hh.2])
  have hs' : ContinuousOn (fun x => h • F x) tube := continuousOn_const.smul hf
  rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_sub
        (hg.mono hs).intervalIntegrable
        (hs'.mono hs).intervalIntegrable,
    ← intervalIntegral.integral_comp_add_left]
  simp only [G, ← sub_smul, show ∀ t : ℝ, h+t-1-h = t-1 by intros; ring]

theorem primitive_speed {F : ℝ → E} (hf : ContinuousOn F tube) {a} (ha : a ≠ (0:ℝ)) :
    HasDerivAt (fun h => a • (∫ t in (0:ℝ)..1, (t-1) • F (h * a⁻¹ + t)))
      (F 0 - ∫ t in (0:ℝ)..1, F t) 0 := by
  have d := primitive_deriv hf
  have m : HasDerivAt (fun h => h * a⁻¹) a⁻¹ 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).mul_const a⁻¹
  rw [← smul_inv_smul₀ ha (F 0 - _)]
  conv at d => arg 3; rw [← zero_mul a⁻¹]
  exact (d.scomp (h := fun t => t * a⁻¹) 0 m).const_smul a

end

/-! ## Definition

A second spatial variable y, for the fast part only, is independently
variable off the diagonal. `long` is the real symbol on this enlarged
space; its restriction gives the correction.
-/

abbrev Stage := X 4 × Loc
abbrev diag (w : Loc) : Stage := (w.1, w)

section
open scoped StableAttractors.Price
variable [Cut] [Trial]

@[price_unfold] abbrev stride (η : ℝ) := powN (η-1)

abbrev velocity (t : ℝ) (u : X 4) (w : Loc) :=
  len w.1 • dir (pad t u w).z

/-- Translation vector, for signed stride a. -/
def offset (t : ℝ) (u : X 4) (a : ℝ) (w : Loc) := a • velocity t u w

def point (t : ℝ) (u : X 4) (a : ℝ) (z : Stage) (r : ℝ) :=
  z.1 + r • offset t u a z.2

/-- Gradient hits along the line (length scale frozen). -/
def scan (t : ℝ) (s : Book) (u : X 4) (a : ℝ) (z : Stage) (i : Fin 4) (r : ℝ) :=
  (len z.2.1 / freq) • pd i (s u).shadow (point t u a z r)

def seg (t : ℝ) (s : Book) (u : X 4) (a : ℝ) (z : Stage) (i : Fin 4) :=
  a • ∫ r in (0:ℝ)..1, (r-1) • scan t s u a z i r

def half (x y : Mat 4) := (1/2:ℝ) • (x+y)

/-- Approximate transport primitive for hits (both directions of travel). -/
def prim (η t : ℝ) (s : Book) (u : X 4) (z : Stage) : Hits :=
  fun i => half (seg t s u (stride η) z i) (seg t s u (-stride η) z i)

/-- Scalar transport target as a function of hits. -/
def response (t : ℝ) (u : X 4) (w : Loc) (h : Hits) :=
  grad (pad t u w).z (target (pad t u w) h, 0)

def long (η t : ℝ) (s : Book) (u : X 4) (z : Stage) :=
  mass z.2 ^ (2*t) * response t u z.2 (prim η t s u z)

/-- The correction symbol: feed the primitive to this response functional,
restore order. -/
public def fix (η t : ℝ) (s : Book) (u : X 4) (w : Loc) : ℂ :=
  long η t s u (diag w)

/-- Normalized x-derivative from the fast part. -/
def rush (η t : ℝ) (s : Book) (u : X 4) (w : Loc) : X 4 :=
  fun i => mass w ^ (-(2*t)) * len w.1 * pd (.inl i) (long η t s u) (diag w)

end

/-! ## Exact symmetries and support -/

section
variable [Cut] [Trial] (η t : ℝ) (s : Book) (u : X 4)

theorem fix_dilate (x k : X 4) (c : ℝ) (hc : 0 < c)
    (hz : (pad t u (c • x, k)).z = (pad t u (x, k)).z)
    (hw : (pad t u (c • x, k)).W = (pad t u (x, k)).W)
    (he : ∀ y, (s u).shadow (c • y) = (s u).shadow y) :
    fix η t s u (c • x, k) = fix η t s u (x, k) := by
  have pa (a r) : point t u a (diag (c • x, k)) r = c • point t u a (diag (x, k)) r := by
    simp only [point, offset, velocity, hz, len_smul, abs_of_pos hc, mul_smul, smul_add]
    rw [smul_comm a c, smul_comm r c]
  have gm (i y) : c • pd i (s u).shadow (c • y) = pd i (s u).shadow y := by
    have h := fderiv_comp_smul (f := (s u).shadow) (x := y) c
    simp_rw [he] at h
    exact DFunLike.congr_fun h.symm _
  have eq (a i r) : scan t s u a (diag (c • x, k)) i r = scan t s u a (diag (x, k)) i r := by
    rw [scan, pa, scan]
    simp only [diag, len_smul, abs_of_pos hc, mul_div_assoc]
    rw [mul_smul, smul_comm c, gm]
  simp only [fix, long, response, target, prim, seg, eq]
  simp only [diag, hz, hw]

theorem fix_flip (x k : X 4)
    (ht : Temporal (bg u x))
    (hw : ∀ i, (pad t u (x, -k)).W i = -(pad t u (x, k)).W i) :
    fix η t s u (x, -k) = star (fix η t s u (x, k)) := by
  have pa (a r) :
      point t u a (diag (x, -k)) r = point t u (-a) (diag (x, k)) r := by
    simp [point, offset, velocity, pad_z_flip, dir_flip]
  have se (a i) : seg t s u a (diag (x, -k)) i = -seg t s u (-a) (diag (x, k)) i := by
    simp only [seg, scan, pa, neg_smul, neg_neg]
  have pe (i) : prim η t s u (diag (x, -k)) i = -prim η t s u (diag (x, k)) i := by
    rw [prim, se, se, neg_neg, prim, half, ← neg_add_rev, smul_neg, half]
  have tg : target (pad t u (x, -k)) (prim η t s u (diag (x, -k))) =
      target (pad t u (x, k)) (prim η t s u (diag (x, k))) := by
    simp [target, pe, hw]
  simp only [fix, long, response, diag, mass, Torus.br_neg, pad_z_flip]
  rw [tg, grad_flip ht]
  simp

theorem fix_off {w : Loc} (h : len w.2 < U) : fix η t s u =ᶠ[𝓝 w] 0 := by
  filter_upwards [off_nhds h] with y hy
  simp [fix, long, response, diag, target, W_off t u hy, show ((0, 0):Plane) = 0 from rfl]

public theorem fix_sheet_off {w : Loc} (h : len w.2 < U) :
    scale (2*t) (fix η t s u) w = 0 := by
  have e := fix_off η t s u h
  have d (i) : nx i (fix η t s u) w = 0 := (nx_vanish e i).self_of_nhds
  simp [scale_eq, N0, NK, e.self_of_nhds, d, nk_vanish e, fun i => nk_vanish (nx_vanish e i) i,
    Pi.zero_def]

end

variable [Cut] [Run] {η t j : ℝ} {s : ℋ Book} {u : ℋ (X 4)}
    {x : ℋ State} {w : ℋ Loc}

public theorem fix_real (h : Tune η s u j x) (ht : t ∈ levels) :
    Ev (DSS.realSym (fix η t s u) ∧ DSS.echoSym per (fix η t s u)) := by
  have temp : Ev (∀ y, y ≠ 0 → Temporal (bg u y)) :=
    Ev.forall_imp.mpr fun _ hy => (h.here.sound_bg hy).temporal
  evt [temp, W_flip h.here ht, W_echo h.here ht, h.data.shadow.echo] with ht fl sc echo
  refine ⟨fun y hy k => fix_flip η t s u y k (ht y hy) (fl y hy k), fun k y => ?_⟩
  by_cases hy : y = 0
  · simp [hy]
  · exact fix_dilate _ _ _ _ _ _ _ (by positivity) (sc y hy k).1 (sc y hy k).2 echo.2

/-! ## Symbol bounds with fast variable -/

section
variable [Trial]

/-! Symbol costs on the enlarged space. In the fast coordinate: freq/radius.
In the base location-frequency pair: standard costs times N^η. -/

abbrev xCap (w : Loc) := fun _ : Fin 4 => freq / len w.1

abbrev kCap (η : ℝ) (w : Loc) := fun _ : Fin 4 => powN η / br w.2

abbrev baseCap (η : ℝ) (w : Loc) :=
  Sum.elim (fun _ : Fin 4 => powN η / len w.1) (kCap η w)

abbrev stageCap (η : ℝ) (w : Loc) :=
  Sum.elim (xCap w) (baseCap η w)

abbrev withTime (η : ℝ) (w : Loc) := extra (stageCap η w) (powN η)

abbrev diagCap (η : ℝ) (w : Loc) :=
  Sum.elim (xCap w) (kCap η w)

end

/-- Standard derivative costs extended to zero fast-variable cost and unit time cost. -/
abbrev nullCap (w : Loc) := extra (Sum.elim (fun _ : Fin 4 => 0) (slow.cap w)) 1

theorem base_big (hp : Tiny η) : ∀ i, N.g.Dom (slow.cap w i) (baseCap η w i) := by
  rintro (_|_) <;> dsimp [baseCap, kCap, slow, DSS.standard, DSS.Regime.cap]
  all_goals dominance only [hp, br_facts w, N_facts]

theorem diag_big (hp : Tiny η) : ∀ i, N.g.Dom (baseCap η w i) (diagCap η w i) := by
  rintro (_|_)
  · dsimp [baseCap, diagCap, xCap]
    dominance only [hp, beta_info, N_facts]
  · exact .refl

theorem null_big (hp : Tiny η) : ∀ i, N.g.Dom (nullCap w i) (withTime η w i) := by
  rintro ((_ | i) | _)
  · exact Dom.zero
  · exact base_big hp i
  · dsimp [withTime, nullCap, extra]
    dominance only [hp, N_facts]

section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℋ (Loc → Y)} {b : ℋ ℝ}

theorem stage_lift (hp : Tiny η) (hf : N.g.Sym ⊤ f w (slow.cap w) b) :
    N.g.Sym ⊤ (fun z => f z.2) (diag w) (stageCap η w) b :=
  (hf.cost (base_big hp)).comp (x := diag w) (f := Prod.snd) Fits.snd_proj

omit [Cut] in
theorem null_lift {r : ℋ ℝ} (hf : N.g.Sym ⊤ f w (slow.cap w) b) :
    N.g.Sym ⊤ (fun z => f z.1.2) (diag w, r) (nullCap w) b :=
  extra_lift (hf.comp (x := diag w) (f := Prod.snd) Fits.snd_proj)

theorem stage_diag (hp : Tiny η) {f : ℋ (Stage → Y)}
    (hf : N.g.Sym ⊤ f (diag w) (stageCap η w) b) :
    N.g.Sym ⊤ (fun z => f (diag z)) w (diagCap η w) b := by
  refine (hf.cost ?_).comp (f := diag) (Fits.fst_proj.prodMk Fits.id)
  rintro (_|i)
  · exact .refl
  · exact diag_big hp i

end

omit [Cut] in
theorem time_sym {r : ℋ ℝ} (hr : N.g.Dom r 1) :
    N.g.Sym ⊤ Prod.snd (diag w, r) (nullCap w) 1 :=
  (Drift.id.sym hr).comp (x := (diag w, r)) (f := Prod.snd) Fits.snd_proj

section
variable (spot : Spot t u w)
include spot

theorem offset_sym {a : ℋ ℝ} (ha : N.g.Dom a (stride η)) :
    N.g.Sym ⊤ (offset t u a) w (slow.cap w) (stride η * len w.1) :=
  (Sym.const ha).smul (((slow.sym_len spot.x).smul spot.calm_dir).mono (by dominance only))

variable (hp : Tiny η) {a r : ℋ ℝ}
  (ha : N.g.Dom a (stride η)) (hr : N.g.Dom r 1)
include hp ha hr

/-- Fit of translated point to wavelength cost. For the translation part,
amplify derivative costs vs `nullCap` so every nonempty derivative word
gains a factor `N^(-η)`; thus can afford length `N^η` wavelengths. -/
theorem point_fit :
    N.g.Fits ⊤ (fun z => point t u a z.1 z.2) (diag w, r) (withTime η w) (xCap w) := by
  refine (Fits.fst_proj.comp (f := Prod.fst) Fits.fst_proj).add ?_
  have rough := (time_sym (w := w) hr).smul (null_lift (offset_sym spot ha))
  refine (rough.drift.reprice (null_big hp) (t := len w.1 / freq) ?_).fits ?_
  · rintro ((_ | (_|_)) | _) <;>
      dsimp [nullCap, slow, DSS.standard, DSS.Regime.cap, withTime,
        stageCap, xCap, baseCap, kCap, extra] <;>
      dominance only [hp, N_facts, br_facts w]
  · intro i
    dsimp [xCap]
    dominance only [N_facts]

theorem point_near :
    Ev (len w.1 / 2 ≤ len (point t u a (diag w) r)) := by
  let e : ℋ (X 4) := r • offset t u a w
  have he : N.g.Dom e (stride η * len w.1) :=
    (hr.smul (offset_sym spot ha).val).trans (by dominance only)
  have h : Ev (2 * ‖e‖ ≤ len w.1 / 2) := by
    dominance only [he.norm, hp, N_facts, beta_info, len_fact spot.x]
  evt [h] with h
  change len w.1 / 2 ≤ len (w.1 + e)
  have ad := len_sub_le (w.1 + e) e
  rw [add_sub_cancel_right] at ad
  linarith only [ad, (len_le_double e).trans h]

end

section
variable (h : Tune η s u j x) (spot : Spot t u w)
include h spot

theorem scan_sym {a r : ℋ ℝ} (ha : N.g.Dom a (stride η)) (hr : N.g.Dom r 1) (i) :
    N.g.Sym ⊤ (fun z => scan t s u a z.1 i z.2) (diag w, r) (withTime η w) 1 := by
  let y : ℋ (X 4) := point t u a (diag w) r
  have hy : Ev (len w.1/2 ≤ len y) := point_near spot h.tiny ha hr
  have yn : Ev (y ≠ 0) := by
    evt [hy, len_fact spot.x] with hy hw
    exact len_pos.mp ((half_pos hw).trans_le hy)
  have g : N.g.Sym ⊤ (s u).shadow y (xCap w) 1 := by
    refine (h.data.shadow.jet y yn).cost (fun _ => ?_)
    dsimp [xCap]
    dominance only [hy, len_fact yn, len_fact spot.x]
  simp only [scan, div_eq_mul_inv]
  refine (((extra_lift (stage_lift h.tiny (slow.sym_len spot.x))).mul
    (Sym.const (Dom.refl (a := freq⁻¹)))).smul
    ((g.pd i le_top).comp (f := fun z => point t u a z.1 z.2) (x := (diag w, r))
      (point_fit spot h.tiny ha hr))).mono ?_
  dsimp [xCap]
  dominance only [N_facts]

theorem seg_sym {a : ℋ ℝ} (ha : N.g.Dom a (stride η)) (i) :
    N.g.Sym ⊤ (fun z => seg t s u a z i) (diag w) (stageCap η w) (stride η) := by
  have hf : N.g.Sym ⊤ (fun z => ∫ r in (0:ℝ)..1, (r-1) • scan t s u a z i r)
      (diag w) (stageCap η w) 1 := by
    refine sym_average (f := fun z => (z.2-1) • scan t s u a z.1 i z.2)
      (r := powN η) (fun r hr => ?_)
    have rd : N.g.Dom r 1 := .of_le (hr.mono fun h => by
      rw [abs_one, Real.norm_of_nonneg h.1]; exact h.2)
    refine ((((time_sym rd).cost (null_big h.tiny)).sub (.fixed 1)).smul
      (scan_sym h spot ha rd i)).mono (by dominance only)
  exact ((Sym.const ha).smul hf).mono (by dominance only)

theorem prim_sym (i) :
    N.g.Sym ⊤ (fun z => prim η t s u z i) (diag w) (stageCap η w) (stride η) :=
  ((Sym.fixed (1/2:ℝ)).smul
    ((seg_sym h spot .refl i).add (seg_sym h spot (.neg .refl) i))).mono
    (by dominance only)

/-- Full symbol bound in enlarged space. Cost stride, order `2t`. -/
theorem long_sym :
    N.g.Sym ⊤ (long η t s u) (diag w) (stageCap η w) (stride η * br w.2 ^ (2*t)) := by
  have tg : N.g.Sym ⊤ (fun z => target (pad t u z.2) (prim η t s u z))
      (diag w) (stageCap η w) (stride η) :=
    Sym.sum _ fun i _ =>
      ((stage_lift h.tiny (spot.calm_W i)).smul (prim_sym h spot i)).mono (by dominance only)
  refine ((stage_lift h.tiny (slow.br_rpow (2*t) w spot.x)).mul
    ((stage_lift h.tiny spot.calm_grad).eval (tg.prodMk .zero))).mono ?_
  dominance only [br_facts w]

end

/-! ## Line-statistics input -/

def look (i j k : Fin 4) : Fin 1 → JetProbe := fun _ => ⟨[i], j, k⟩

section
variable [Trial] (t : ℝ) (s : Book) (u : X 4) (a : ℝ) (w : Loc)

abbrev avg (i : Fin 4) := ∫ r in (0:ℝ)..1, scan t s u a (diag w) i r

abbrev mic (t : ℝ) (u : X 4) (a : ℝ) (w : Loc) :=
  (freq * a) • dir (pad t u w).z

omit [Run] in
theorem avg_eq (v : Spectrum) (i : Fin 4)
    (hc : ContinuousOn (scan t s u a (diag w) i) tube) (j k : Fin 4) :
    Spectrum.discrepancy freq v (s u).shadow w.1 (mic t u a w) (look i j k) 0 =
      avg t s u a w i j k := by
  have p (r : ℝ) :
      w.1 + (len w.1/freq) • r • mic t u a w = point t u a (diag w) r := by
    simp only [mic, point, offset, velocity, smul_smul]
    congr 2
    have := freq_pos
    field_simp
  have hm : v.moment w.1 (look i j k) 0 = 0 := by
    rw [Spectrum.moment, show List.finRange 1 = [0] from rfl, Stat.PairMom]
    simp
  simp only [Spectrum.discrepancy, hm, sub_zero, Fin.prod_univ_one, look, Pi.zero_apply,
    zero_add, JetProbe.read, List.length_cons, List.length_nil, pow_one, p, pds_cons, pds_nil]
  let g := Mat.getCLM (j, k)
  exact g.intervalIntegral_comp_comm (μ := volume) (hc.mono tube_sub).intervalIntegrable

end

section
variable (h : Tune η s u j x) (spot : Spot t u w)
include h spot

theorem scan_cont {a : ℋ ℝ} (ha : N.g.Dom a (stride η)) :
    Ev (∀ i, ContinuousOn (scan t s u a (diag w) i) tube) := by
  refine Ev.forall_finite.mpr fun i => Ev.forall_imp.mpr fun r hr => ?_
  have rd : N.g.Dom r 1 :=
    (Dom.of_le (a := 2) (hr.mono fun r => by
      rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact (abs_lt.mpr r).le)).trans (.const _)
  evt [(scan_sym h spot ha rd i).uc 1 le_top] with hc
  exact (hc.continuousAt.comp (f := fun r => (diag w, r))
    (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt

/-- Flat averages are small by the line statistic at a single jet hit. -/
theorem avg_small {a : ℋ ℝ} (ha : N.g.Dom a (stride η))
    (al : N.g.Dom (stride η) a) (i) :
    N.g.Dom (avg t s u a w i) (powN (-η/10)) := by
  have hi : Ev (‖mic t u a w‖ ≤ N.val ^ (0.21:ℝ)) := by
    simp only [mic, norm_smul]
    dominance only [ha, N_facts, spot.safe.dir_cost.norm, h.tiny, beta_info]
  have lo : N.g.Dom (powN η) ‖mic t u a w‖ := by
    simp only [mic, norm_smul]
    dominance only [al, N_facts, spot.safe.dir_lower]
  have hb : Ev (‖(0 : Fin 1 → X 4)‖ ≤ N.val ^ (0.46:ℝ)) := by
    evt [N_facts.1] with hp
    rw [norm_zero]
    exact Real.rpow_nonneg hp.le _
  refine Dom.pi fun k => Dom.pi fun l => ?_
  refine ((h.data.line (look i k l) w.1 _ 0 spot.x hi hb).trans ?_).congr ?_
  · dominance only [lo, N_facts]
  · evt [scan_cont h spot ha] with hc
    exact avg_eq t s u a w _ i (hc i) k l

end

/-! ## Directional derivative -/

section
variable [Trial] (η t : ℝ) (s : Book) (u : X 4) (w : Loc)
omit [Run]

abbrev travel (t : ℝ) (u : X 4) (w : Loc) (r : ℝ) : Stage :=
  (w.1 + r • velocity t u w, w)

abbrev miss (i) := half (avg t s u (stride η) w i) (avg t s u (-stride η) w i)

theorem seg_der {a : ℝ} (ha : a ≠ 0) (i : Fin 4)
    (hc : ContinuousOn (scan t s u a (diag w) i) tube) :
    HasDerivAt (fun r => seg t s u a (travel t u w r) i)
      (hits s u w.1 i - avg t s u a w i) 0 := by
  have z : point t u a (diag w) 0 = w.1 := by simp [point]
  have e (r h) : point t u a (diag w) (r * a⁻¹ + h) =
      point t u a (travel t u w r) h := by
    rw [point, point, add_smul, mul_smul, offset, inv_smul_smul₀ ha, ← add_assoc]
  have d := primitive_speed hc ha
  simp only [scan, z, e] at d
  exact d

abbrev Clear :=
  (∀ i, ContinuousOn (scan t s u (stride η) (diag w) i) tube) ∧
    (∀ i, ContinuousOn (scan t s u (-stride η) (diag w) i) tube)

theorem prim_der (hc : Clear η t s u w) (i) :
    HasDerivAt (fun r => prim η t s u (travel t u w r) i)
      (hits s u w.1 i - miss η t s u w i) 0 := by
  have hn : stride η ≠ 0 := (powN_pos _).ne'
  have p := seg_der t s u w hn i (hc.1 i)
  have n := seg_der t s u w (neg_ne_zero.mpr hn) i (hc.2 i)
  have e (x y z : Mat 4) : x - half y z = half (x-y) (x-z) := by unfold half; module
  rw [miss, e]
  exact (p.add n).const_smul (1/2:ℝ)

theorem long_der (hc : Clear η t s u w) :
    HasDerivAt (fun r => long η t s u (travel t u w r))
      (mass w ^ (2*t) * (response t u w (hits s u w.1) - response t u w (miss η t s u w))) 0 := by
  let p := pad t u w
  have h : HasDerivAt (fun r => target p (prim η t s u (travel t u w r)))
      (target p (hits s u w.1) - target p (miss η t s u w)) 0 := by
    simp only [target, ← Finset.sum_sub_distrib, ← smul_sub]
    exact HasDerivAt.fun_sum (fun i _ => (prim_der η t s u w hc i).const_smul (p.W i))
  rw [response, response, ← map_sub, Prod.mk_sub_mk, sub_self]
  exact ((grad p.z).hasFDerivAt.comp_hasDerivAt _
    (h.prodMk (hasDerivAt_const _ (0 : X 4)))).const_mul (mass w ^ (2*t))

/-- Directional derivative from `rush` hits target minus an expression
in flat averages. -/
theorem rush_eq (hc : Clear η t s u w)
    (hd : DifferentiableAt ℝ (long η t s u) (diag w)) :
    dir (pad t u w).z ⬝ᵥ rush η t s u w =
      response t u w (hits s u w.1) - response t u w (miss η t s u w) := by
  have e (r : ℝ) : travel t u w r = diag w + r • (velocity t u w, 0) := by
    simp [travel, diag]
  have d := long_der η t s u w hc
  simp_rw [e] at d
  have D := (Tay.der_line hd _).unique d
  have ax (v : X 4) : ((v, 0) : Stage) = ∑ i, v i • axis Stage (.inl i) := by
    apply Prod.ext
    · simpa [Prod.fst_sum] using! (Axes.expansion v).symm
    · simp [Prod.snd_sum]
  rw [ax] at D
  calc
    _ = mass w ^ (-(2*t)) * fderiv ℝ (long η t s u) (diag w)
        (∑ i, velocity t u w i • axis Stage (.inl i)) := by
      rw [map_sum, Finset.mul_sum, dotProduct]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_smul, rush, pd, velocity, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    _ = _ := by rw [D, Real.rpow_neg (mass_pos _).le, inv_mul_cancel_left₀
        (Real.rpow_pos_of_pos (mass_pos _) _).ne']

end

theorem transport (h : Tune η s u j x) (spot : Spot t u w) :
    N.g.Dom (dir (pad t u w).z ⬝ᵥ rush η t s u w -
      response t u w (hits s u w.1)) (powN (-η/10)) := by
  have m (i) : N.g.Dom (miss η t s u w i) (powN (-η/10)) := by
    have a := avg_small h spot .refl .refl i
    have b := avg_small h spot (.neg .refl) (by dominance only) i
    exact ((Dom.const (1/2:ℝ)).smul (a.add b)).trans (by dominance only)
  have tg : N.g.Dom (target (pad t u w) (miss η t s u w)) (powN (-η/10)) :=
    Dom.sum _ fun i _ => ((spot.tuned.W i).smul (m i)).trans (by dominance only)
  refine (spot.safe.quad_der (.prodMk tg .zero)).neg.congr ?_
  evt [scan_cont h spot .refl, scan_cont h spot (.neg .refl),
    (long_sym h spot).uc 1 le_top] with a b hd
  rw [rush_eq _ _ _ _ _ ⟨a, b⟩ hd.diff1, sub_right_comm, sub_self, zero_sub]
  rfl

/-! ## Diagonal restriction and derivative costs -/

/-- High frequency symbol, order `m`, cost `N^b`, derivative costs `diagCap`. -/
structure Bright (η m b : ℝ) (f : ℋ (Loc → ℂ)) : Prop where
  tiny : Tiny η
  off {w : ℋ Loc} : Ev (len w.2 < U) → Ev (f =ᶠ[𝓝 w] 0)
  atHot {w : ℋ Loc} : Hot w → N.g.Sym ⊤ f w (diagCap η w) (powN b * br w.2 ^ m)

namespace Bright
variable {m b : ℝ} {f : ℋ (Loc → ℂ)}

theorem rx_sym (hf : Bright η m b f) (hw : Hot w) (i) :
    N.g.Sym ⊤ (rx i f) w (diagCap η w) (powN (b+η) * br w.2 ^ m) := by
  have big (j) : N.g.Dom (slow.cap w j) (diagCap η w j) :=
    (base_big hf.tiny j).trans (diag_big hf.tiny j)
  have sum : N.g.Sym ⊤ (fun y => ∑ j, y.2 j • nk j f y) w (diagCap η w)
      (powN (b+η) * br w.2 ^ m) := by
    refine Sym.sum _ fun j _ => ((((slow.sym_k w).cost big).apply j).smul
      ((hf.atHot hw).pd (.inr j) le_top)).mono ?_
    dsimp [diagCap, kCap]
    dominance only [br_facts w, N_facts]
  exact (((slow.radial i w hw.x).cost big).smul sum).mono (by dominance only [br_facts w])

theorem spatial (hf : Bright η m b f) (i) : Bright η m (b+1) (nx i f) where
  tiny := hf.tiny
  off hw := (hf.off hw).mono (fun h => nx_vanish h i)
  atHot {w} hw := by
    have len := (slow.sym_len hw.x).cost fun j => (base_big hf.tiny j).trans (diag_big hf.tiny j)
    refine ((len.smul ((hf.atHot hw).pd (.inl i) le_top)).mono ?_).add
      ((hf.rx_sym hw i).mono ?_)
    · dsimp [diagCap, xCap]
      dominance only [br_facts w, N_facts]
    · dominance only [hf.tiny, beta_info, N_facts, br_facts w]

theorem vertical (hf : Bright η m b f) (i) : Bright η (m-1) (b+η) (nk i f) where
  tiny := hf.tiny
  off hw := (hf.off hw).mono fun h => h.eventuallyEq_nhds.mono fun _ h => nk_vanish h i
  atHot {w} hw := ((hf.atHot hw).pd (.inr i) le_top).mono (by
    dsimp [diagCap, kCap]
    dominance only [br_facts w, N_facts])

theorem nominal (hf : Bright η m b f) (hw : Hot w) :
    N.g.Dom (N0 m f w) (powN b) :=
  ((Dom.refl (a := br w.2 ^ (-m))).smul (hf.atHot hw).val).trans (by dominance only [br_facts w])

theorem vert (hf : Bright η m b f) (hw : Hot w) (i) :
    N.g.Dom (NK m f i w) (powN (b+η)) :=
  ((Dom.refl (a := br w.2 * br w.2 ^ (-m))).smul ((hf.vertical i).atHot hw).val).trans
    (by dominance only [br_facts w])

theorem diag_vs_rapid (hp : Tiny η) (hw : Hot w) :
    ∀ i, N.g.Dom (diagCap η w i) (rapid.cap w i) := by
  rintro (_|_) <;> dsimp [diagCap, xCap, kCap, DSS.Regime.cap, rapid]
  · dominance only [beta_info, U_facts, hw.price, N_facts]
  · dominance only [hp, beta_info, hw.freq_le, br_facts w, N_facts]

theorem global (hf : Bright η m b f) {n : ℝ} {c : ℋ ℝ}
    (price : ∀ w : ℋ Loc, Hot w → N.g.Dom (powN b * br w.2 ^ m) (c * br w.2 ^ n)) :
    rapid.S n c f := by
  intro w hx
  by_cases hw : Hot w
  · exact ((hf.atHot hw).cost (diag_vs_rapid hf.tiny hw)).mono (price w hw)
  · exact Sym.zero.congr (hf.off (Hot.off hx hw))

theorem trade (hf : Bright η m b f) (hb : b ≤ 2*η) :
    rapid.S (m+slack) (powN (-100*η)) f :=
  hf.global fun w hw => by
    dominance only [hf.tiny, hb, beta_info, hw.freq_le, br_facts w, N_facts]

end Bright

theorem bright (h : Tune η s u j x) (ht : t ∈ levels) :
    Bright η (2*t) (η-1) (fix η t s u) where
  tiny := h.tiny
  off hw := hw.mono (fix_off η t s u)
  atHot hw := (stage_diag h.tiny (long_sym h ⟨hw, h.here, ht⟩)).clm Complex.ofRealCLM

public theorem fix_cost (h : Tune η s u j x) (ht : t ∈ levels) :
    rapid.S (2*t) (powN (-100*η)) (fix η t s u) :=
  (bright h ht).global fun w _ => by
    dominance only [h.tiny, beta_info, N_facts, br_facts w]

public theorem fix_sharp (h : Tune η s u j x) (ht : t ∈ levels) :
    Sharp rapid (2*t+slack) (powN (-100*η)) (fix η t s u) := by
  have b := bright h ht
  have hp := h.tiny.1
  refine ⟨b.trade (by linarith only [hp]),
    fun i => (b.spatial i).trade (by linarith only [hp]), ?_, ?_⟩
  · rw [add_sub_right_comm]
    exact fun i => (b.vertical i).trade (by linarith only)
  · rw [add_sub_right_comm]
    exact fun i k => ((b.spatial k).vertical i).trade (by linarith only)

/-! ## The sheet approximation -/

section
variable [Trial] (η t : ℝ) (s : Book) (u : X 4) (w : Loc)
omit [Run]

theorem px_fix (hd : DifferentiableAt ℝ (long η t s u) (diag w)) (i : Fin 4) :
    px i (fix η t s u) w =
      len w.1 • ((pd (.inl i) (long η t s u) (diag w) +
        pd (.inr (.inl i)) (long η t s u) (diag w) : ℝ) : ℂ) := by
  let L : Loc →L[ℝ] Stage := (ContinuousLinearMap.fst _ _ _).prod (.id _ _)
  have d := Complex.ofRealCLM.hasFDerivAt.comp w
    (hd.hasFDerivAt.comp w (f := L) L.hasFDerivAt)
  have e := d.fderiv
  change fderiv ℝ (fix η t s u) _ = _ at e
  have ax : L (axis Loc (.inl i)) = axis Stage (.inl i) + axis Stage (.inr (.inl i)) := by
    simp [L]
  rw [px, pd, e, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ax, map_add]
  rfl

abbrev slowRush (i : Fin 4) :=
  mass w ^ (-(2*t)) * len w.1 *
    pd (.inr (.inl i)) (long η t s u) (diag w)

theorem rush_diag (hd : DifferentiableAt ℝ (long η t s u) (diag w)) (i : Fin 4) :
    N0 (2*t) (nx i (fix η t s u)) w - (rush η t s u w i : ℂ) =
      slowRush η t s u w i + N0 (2*t) (rx i (fix η t s u)) w := by
  have e : nx i (fix η t s u) w = px i (fix η t s u) w + rx i (fix η t s u) w := rfl
  rw [N0, e, px_fix _ _ _ _ _ hd]
  simp only [Complex.real_smul, slowRush, rush, N0, Complex.ofReal_add, Complex.ofReal_mul]
  ring

end

section
open scoped Est
variable (h : Tune η s u j x) (spot : Spot t u w)
include h spot

theorem rush_bounded : N.g.Dom (rush η t s u w) (powN (2*η)) := by
  refine Dom.pi fun i => ?_
  unfold rush mass
  est [((long_sym h spot).pd (.inl i) (l := ⊤) le_top).val]
  dsimp [stageCap, xCap]
  dominance only [N_facts, h.tiny, br_facts w]

theorem rush_near (i) :
    N.g.Dom (N0 (2*t) (nx i (fix η t s u)) w - (rush η t s u w i : ℂ)) (powN (-10*η)) := by
  have c : N.g.Dom (slowRush η t s u w i) (powN (-10*η)) := by
    unfold slowRush mass
    est [((long_sym h spot).pd (.inr (.inl i)) (l := ⊤) le_top).val]
    dsimp [stageCap, baseCap]
    dominance only [N_facts, h.tiny, beta_info, br_facts w]
  have d : N.g.Dom (N0 (2*t) (rx i (fix η t s u)) w) (powN (-10*η)) := by
    unfold N0 mass
    est [((bright h spot.level).rx_sym spot.toHot i).val]
    dominance only [N_facts, h.tiny, beta_info, br_facts w]
  refine ((c.clm Complex.ofRealCLM).add d).congr ?_
  evt [(long_sym h spot).uc 1 le_top] with hd
  exact (rush_diag _ _ _ _ _ hd.diff1 i).symm

theorem sheet_ok :
    Corrects η (pad t u w) (hits s u w.1)
      (scale (2*t) (fix η t s u) w) (rush η t s u w) where
  central := by
    evt []
    refine ⟨mass w ^ (-(2*t)) * long η t s u (diag w), ?_⟩
    simp [scale_eq, Sheet.a, N0, fix, ← Complex.ofReal_mul, Complex.real_smul]
  size := by
    have b := bright h spot.level
    have hw := spot.toHot
    have hp := h.tiny.1
    refine scalar_cost ((b.nominal hw).trans ?_) (fun i => ((b.spatial i).nominal hw).trans ?_)
      (fun i => (b.vert hw i).trans ?_) (fun i => ((b.spatial i).vert hw i).trans ?_)
    all_goals exact powN_dom (by linarith only [hp])
  bounded := rush_bounded h spot
  approx := by
    have b := bright h spot.level
    simp only [scale_eq, thinC, thin, Sheet.q, Prod.mk_sub_mk, sub_zero, sub_self]
    refine sheet_cost ?_ (fun i => ?_) (fun i => ?_) .zero
    · est [b.nominal spot.toHot]
      dominance only [N_facts, h.tiny, beta_info]
    · refine (((rush_near h spot i).smul (.const (1 : Staff))).trans (by dominance only)).congr ?_
      evt []
      simp [sub_smul]
    · est [b.vert spot.toHot i]
      dominance only [N_facts, h.tiny, beta_info]
  transport := transport h spot

/-- The balanced sheet of the correction hits its target at high frequency. -/
public theorem fix_corrects :
    ∃ X : ℋ (X 4), Corrects η (pad t u w) (hits s u w.1)
      (scale (2*t) (fix η t s u) w) X :=
  ⟨_, sheet_ok h spot⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Upright
