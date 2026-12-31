module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.KCube.SecondKernelCircuit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Listening
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcJetError
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFill
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Finite
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondKernelDynamics
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Read
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Contact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsCot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.ThirdWedgeGoodWinds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds.ThirdWedgeWindsAPI

/-!
# Compactification estimates for beat continuation

We work on the forward continuation in compactified comoving coordinates
(a small positive power of depth as time). With this choice the Hamiltonian
extends with many continuous derivatives to time zero: the alignment
cancellation gives very high powers in the new time. So does the source for
the readout, by the linearized alignment, overcoming the possible growth of
unstable modes on negative echoes. Both alignments hold exactly at every
corner of the probe cube. Thus these estimates work even for the cube
differences (at the enlarged steps). This will allow a direct application
of ODE stability in the next file.

* `Piano`: our setting, summarizing the estimates on metric and mode
  field from Circuit.
* `compact`: the two readings of these data, in compact coordinates.
  `Piano.sheet` for chord estimates; `Piano.momentum` for all-order
  estimates in momentum alone. As in the single-port estimates (Listening),
  we use interpolation to reduce the number of direct alignment computations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open Filter Set
open scoped Topology

@[expose] public section
noncomputable section

namespace KCube
open scoped Dominance EO Est Price Source.Config

open Station Beat Wedge Ray Cyl Source ER Listening Gauge
open scoped Accelerate FastAdditive Aug.SpectralMemo

variable {c : Config}

abbrev Key.w (p : Key c) := tensor (p.s.unstableField p.x)

/-- Depth = h ^ expo. -/
def expo (c : Config) : ℝ := 10000 * (c.N + 1 : ℝ)
def freq (s : Station c) := s.v.κ / expo c
def tick (s : Station c) (t : ℝ) := Real.exp (freq s * t)
def past (s : Station c) (h : ℝ) := Real.log h / freq s

@[simp] lemma tick_pos (s : Station c) (t : ℝ) : 0 < tick s t := Real.exp_pos _
lemma expo_pos (c) : 0 < expo c := by unfold expo; positivity

variable {s : Station c} [c.Ready]

lemma positive (hs : s.Good) : 0 < freq s := div_pos hs.source.pos (expo_pos c)

lemma past_tick (hs : s.Good) (t) : past s (tick s t) = t := by
  simp [tick, past, (positive hs).ne']

lemma tick_past (hs : s.Good) {h} (hh : 0 < h) : tick s (past s h) = h := by
  rw [tick, past, mul_div_cancel₀ _ (positive hs).ne', Real.exp_log hh]

lemma depth_power (hs : s.Good) {h} (hh : 0 < h) :
    depth s.v 0 (past s h) = h ^ expo c := by
  rw [depth, past, freq, Real.rpow_def_of_pos hh, sub_zero]
  congr 1
  field_simp [hs.source.pos.ne']

/-! ## Inputs -/

def rank (c : Config) : ℕ∞ := c.D + 100

/-- Chord bounds for a cube `u` of stations + modes with center `p`. -/
structure Piano (τ : Gap) (p : Key c) (R : ℝ) (u : ℋ (Cube (Key c))) : Prop where
  good : p.s.Good
  center : Ev (u none none = p)
  corner (i j : Slot) : Ev ((u i j).s.Good ∧ (u i j).s.v = p.s.v)
  lobby : p.s.Lobby R
  audience (i j : Slot) : Ev ((u i j).s.Lobby R)
  cvg (i j : Slot) : Cvg (u i j).s p.s
  -- Field pair at finite times.
  finite (x) : x ∈ interior (tube 1) →
    Chord τ (rank c) (fun i j y => ((u i j).s.glass y, (u i j).w y))
      x (fun y => (p.s.glass y, p.w y))
  -- Remote past times: shift by past(h), absorb growth by multiplying mode by h.
  remote (h : ℋ ℝ) : Cv h 0 → Ev (0 < h) →
    ∃ g : ℝ × X 3 → Mat 4 × Mat 4, Temporal (g (0, focus)).1 ∧
      Chord τ (rank c) (fun i j y =>
        let z := X.cons (past p.s h + y.1) y.2
        ((u i j).s.glass z, h • (u i j).w z))
        (0, focus) g

lemma past_limit (hs : s.Good) : Tendsto (past s) (𝓝[>] 0) atBot :=
  Real.tendsto_log_nhdsGT_zero.atBot_div_const (positive hs)

omit [c.Ready] in
private lemma epoch (hs : s.Good) {t : ℋ ℝ} (ht : Follows t atBot) :
    ∃ (n : ℋ ℕ) (a : ℝ), Follows n atTop ∧ Cv (t+n*s.L) a := by
  let z : ℋ ℝ := -t / s.L
  let n : ℋ ℕ := ⌊z⌋₊
  have hp : Follows z atTop := (tendsto_neg_atBot_atTop.comp ht).atTop_div_const hs.pos
  have h : Ev (t+n*s.L ∈ Icc (-s.L) 0) := by
    evt [hp.eventually (eventually_ge_atTop 0)] with hp
    constructor
    · linarith only [(div_lt_iff₀ hs.pos).mp (Nat.lt_floor_add_one z)]
    · linarith only [(le_div_iff₀ hs.pos).mp (Nat.floor_le hp)]
  obtain ⟨a, _, ha⟩ := exists_cv_mem isCompact_Icc h
  exact ⟨n, a, tendsto_nat_floor_atTop.comp hp, ha⟩

variable {τ : Gap}

theorem Circuit.piano {D : Drum} {R : ℝ} {K : Scale} {δ : ℋ ℝ} {q : ℋ (Cube (Station c))}
    (C : Circuit s D R K δ q) (ht : C.Tuneful τ) {x : s.U} {b : ℋ (Cube s.U)}
    (hb : Chime τ b x) (hx : Ev (b none none = x)) :
    Piano τ ⟨s, x⟩ R (octaves s q b) := by
  have hr : rank c + 2 + 10 ≤ c.W := by budget c [] [rank]
  refine ⟨C.good, ?_, fun i j => (C.corner i j).mono fun h => ⟨h.1.good, h.2.2⟩,
    C.base.2, fun i j => (C.corner i j).mono fun h => h.2.1, C.cvg, ?_, ?_⟩
  · evt [C.center, hx] with e hx
    change (⟨q.center, up s q.center _⟩ : Key c) = _
    rw [e, hx, up_self C.good]
  · intro y hy
    exact (C.fields ht hb hy (by enat_omega)).clm (unpackCLM.prodMap unpackCLM)
  intro h hh hp
  obtain ⟨n, a, hn, ha⟩ := epoch C.good ((past_limit C.good).comp
    (tendsto_nhdsWithin_iff.mpr ⟨hh, hp⟩))
  let a' : ℋ ℝ := past s h + n*s.L
  -- Damped backward action with exponential factor exp(-freq·nL).
  -- Multiplying by tick(a') makes that factor h.
  obtain ⟨b', hb', he⟩ := C.dim ht hb (mul_pos (positive C.good) C.good.pos) hn
  have hc : Cv (tick s a') (tick s a) := ha.post (by unfold tick; fun_prop)
  have hb'' := (Chime.flat hc).smul hb'
  -- Read at the corresponding finite time.
  let A (r : ℝ) (y : ℝ × X 3) := X.cons (r+y.1) y.2
  have hag : A a (0, focus) ∈ interior (tube 1) := focus_mem C.good _
  have hz : Chord τ (rank c + 2) (fun _ _ => A a') (0, focus) (A a) :=
    ((Chord.const (Chime.flat ha)).prod Chord.id).post
      (g := Function.uncurry A) (by unfold A Function.uncurry; est)
  have hf := (hz.seq (C.fields ht hb'' hag hr)).clm (unpackCLM.prodMap unpackCLM)
  refine ⟨_, (C.good.glass_temporal (interior_subset hag)).temporal, hf.congr ?_⟩
  intro y hy i j
  have htube := Cv.ev (hz.corner i j y hy).val (mem_interior_iff_mem_nhds.mp hag)
  evt [htube, hp, C.L i j, C.corner i j, he i j] with hy hp el hq he
  have hshift : A (past s h) y = A a' y + X.cons ((-(n : ℤ) : ℤ) * (q i j).L) 0 := by
    unfold A
    rw [el, ← X.cons_add, add_zero]
    refine congrArg (fun t => X.cons t _) ?_
    push_cast
    unfold a'
    ring
  apply Prod.ext
  · exact (congrArg _ hshift).trans (hq.1.good.glass_periodic.int_mul _ _)
  change h • unpackCLM ((q i j).unstableField (up s _ (b i j)) (A (past s h) y)) =
    unpackCLM ((q i j).unstableField (up s _ (tick s a' • _)) _)
  have mul : tick s a' * Real.exp (-(freq s*s.L)*n) = h := by
    unfold tick a'
    rw [← Real.exp_add]
    refine (congrArg Real.exp ?_).trans (tick_past C.good hp)
    ring
  simp only [he, smul_smul, mul, mode_scale hq.1.good hy, map_smul,
    hshift, mode_shift hq.1.good hy]

/-! ## Alignment and its exact linearity under differencing -/

/-- Two readings (`false` the corrected slice Hamiltonian; `true` the
linearized source). Additional scalar is to damp both readings with
the same formula: we can supply a damping factor here and scale down
the mode field itself by that factor. -/
def blow (b : Rates) : Bool → (ℝ × (Mat 4 × Mat 4) × Phase 3) → ℝ
| false, (r, (g, _), z) => r * (ham g 0 z.2 - z.2 ⬝ᵥ dilator b z.1)
| true, (_, (g, w), z) => note g z.2 w

def raw (e : Bool) (p : Key c) (t : ℝ) (z : Phase 3) :=
  blow p.s.v e (1, (p.s.glass (event t z), p.w (event t z)), z)

omit [c.Ready] in
private lemma blow_mul (e) (p : Key c) (t z) (r : ℝ) :
    blow p.s.v e (r, (p.s.glass (event t z), r • p.w (event t z)), z) = r * raw e p t z := by
  cases e <;> simp [raw, blow]

lemma blow_reg (b : Rates) (e : Bool) {a : ℝ × (Mat 4 × Mat 4) × Phase 3}
    (hg : Temporal a.2.1.1) (hp : a.2.2.2 ≠ 0) : CAt ⊤ (blow b e) a := by
  have h : CAt ⊤ (fun x => (x.2.1.1, x.2.2.2)) a := by est
  cases e
  · have hf : CAt ⊤ (fun x => ham x.2.1.1 0 x.2.2.2) a := by
      simpa using (h.thenPost (Listening.hamilton hg hp)).neg
    change CAt ⊤ (fun x => x.1 * (ham x.2.1.1 0 x.2.2.2 - x.2.2.2 ⬝ᵥ
      dilator b x.2.2.1)) a
    unfold dilator
    est
  · exact (h.thenPost (note_reg hg hp)).clm_apply (by fun_prop)

omit [c.Ready] in
private lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Listening.Silent.sub {F G} (h : Silent c F) (g : Silent c G) :
    Silent c (F-G) := by
  refine ⟨fun x p r hr => ?_, h.reg.sub g.reg, ?_⟩
  · simp [h.mono x p r hr, g.mono x p r hr, mul_sub]
  · exact (read_sub _ h.reg g.reg).trans (by rw [h.zero, g.zero, sub_zero])

omit [c.Ready] in
private lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Listening.Silent.smul {F} (h : Silent c F) (a : ℝ) : Silent c (a • F) := by
  refine ⟨fun x p r hr => ?_, h.reg.const_smul a, ?_⟩
  · simp [h.mono x p r hr, mul_left_comm]
  · exact (read_smul _ h.reg a).trans (by rw [h.zero, smul_zero])

omit [c.Ready] in
lemma raw_mono (e) (p : Key c) (t) :
    ∀ x z a, 0 < a → raw e p t (x, a • z) = a * raw e p t (x, z) := by
  intro x z a ha
  have he := ham_dil (p.s.glass (X.cons t x)) 0 ha.le z
  simp only [mul_zero] at he
  cases e
  · simp only [raw, event, blow, one_mul, he, smul_dotProduct, smul_eq_mul, mul_sub]
  · simp [raw, event, blow, note_smul _ _ ha.le]

private lemma silent_raw {p : Key c} (hs : p.s.Good) (t : ℝ) (e) : Silent c (raw e p t) := by
  cases e
  · let g := p.s.glass ∘ X.cons t
    have h₀ := hs.glass_temporal (interior_subset (focus_mem hs t))
    have hg : CAt (c.N+1) (fun u => (g u.1, u.2)) pole :=
      (h₀.smooth.lower (by budget c [])).comp pole (by fun_prop) |>.prodMk contDiffAt_snd
    let A := fiber (dilator p.s.v)
    let B := fun u : Stage => contact (g u.1) u.2
    have ha : CAt (c.N+1) A pole := fiber_reg (by unfold dilator; est)
    have hb : CAt (c.N+1) B pole := hg.thenPost
      ((contact_reg h₀.temporal _).lower le_top)
    have he : off (raw false p t) = A - B := by
      ext; simp [A, B, off, raw, blow, fiber, g, event, ratio, contact, add_comm]
    refine ⟨raw_mono false p t, by rw [he]; exact ha.sub hb, ?_⟩
    rw [he, read_sub c ha hb]
    have he : Source.read c B - Source.read c A = 0 := by
      unfold B g
      rw [Station.glass_align]
      exact hs.winds.skew_zero t
    exact sub_eq_zero.mpr (sub_eq_zero.mp he).symm
  · exact silent_variation hs (hs.host.dynamics.continued p.x).lin rfl t

/-! ## Compactifying -/

abbrev Tip := ℝ × Phase 3

/-- Lens: comoving phase → aligned phase. -/
def lens (s : Station c) (t : ℝ) : Phase 3 → Phase 3 :=
  Listening.frame s.v (depth s.v 0 t)

def zoom (s : Station c) (x : Tip) : Tip :=
  (past s x.1, lens s (past s x.1) x.2)

/-- Admissible point for estimates. -/
def Safe (s : Station c) (x : Tip) : Prop :=
  (∃ z, x = (0, z) ∧ z.2 0 < 0) ∨
  0 < x.1 ∧ event (zoom s x).1 (zoom s x).2 ∈ interior (tube 1) ∧ (zoom s x).2.2 ≠ 0

def cone (s : Station c) (x : Tip) : ℝ := freq s * x.1

/-- The two readings per unit h, extended by zero. -/
def compact (e) (p : Key c) (x : Tip) :=
  if 0 < x.1 then raw e p (zoom p.s x).1 (zoom p.s x).2 / cone p.s x else 0

omit [c.Ready] in
lemma lens_reg (s : Station c) (x : Tip) :
    CAt ⊤ (Function.uncurry (lens s)) x := by
  have he : cot (com focus s.v 0) = lens s := funext fun _ => funext fun _ => cot_com_at ..
  rw [← he]
  exact (chart_com ..).cot_reg

omit [c.Ready] in
lemma zoom_reg {x : Tip} (hx : 0 < x.1) : CAt ⊤ (zoom s) x := by
  have h : CAt ⊤ (fun z => past s z.1) x := by
    unfold past; est; exact hx.ne'
  exact h.prodMk (CAt.thenPost (h.prodMk contDiffAt_snd) (lens_reg s _))

omit [c.Ready] in
lemma compact_over {p : Key c} (e) (hv : p.s.v = s.v) {x : Tip} (hx : 0 < x.1) :
    compact e p x = raw e p (zoom s x).1 (zoom s x).2 / cone s x := by
  rw [compact, ite_eq_left hx]
  unfold zoom lens past cone freq
  rw [hv]

/-- Cube differences of the compact readings. -/
def sheetOp (τ : Gap) (u : ℋ (Cube (Key c))) (e : Bool) (i j : Slot) : ℋ (Tip → ℝ) :=
  Cube.diff τ.ε (fun i j => compact e (u i j)) i j

/-! ## Positive height -/

def insertP (x : Tip) (z : X 3) : Tip := (x.1, x.2.1, z)

/-- Joint chord at finite regularity, plus bounds for all momentum orders. -/
private structure Stable (τ : Gap) (k : ℕ∞) (f : ℋ (Cube (Tip → ℝ))) (x : Tip)
    (f₀ : Tip → ℝ) : Prop where
  joint : Chord τ k f x f₀
  fiber {y : ℋ Tip} (hy : Cv y x) (i j : Slot) :
    ordinary.Sym ⊤ (fun w => Cube.diff τ.ε f i j (insertP y w)) y.2.2 1 1

-- Datum built from fields blind to momentum and coordinates with all-order bounds.

private lemma stable_of (hs : s.Good) {x : Tip} (hx : 0 < x.1) (e : Bool)
    {f : ℋ (Cube (Tip → ℝ))} {q : ℋ (Tip → Phase 3)} {a : ℋ (Cube (Tip → Mat 4 × Mat 4))}
    {f₀ q₀ a₀} {k : ℕ∞} {r : ℋ ℝ} {r₀}
    (hr : Cv r r₀) (hq : Chord τ ⊤ (fun _ _ => q) x q₀) (ha : Chord τ (k+2) a x a₀)
    (blind : Ev (∀ i j x z, a i j (insertP x z) = a i j x))
    (ht : Temporal (a₀ x).1) (hp : (q₀ x).2 ≠ 0)
    (he : ∀ y : ℋ Tip, Cv y x → ∀ i j,
      Ev (f i j y = blow s.v e (r, a i j y, q y) / cone s y))
    (he₀ : f₀ =ᶠ[𝓝 x] fun y => blow s.v e (r₀, a₀ y, q₀ y) / cone s y) :
    Stable τ k f x f₀ := by
  have hc : Chord τ ⊤ (fun _ _ y => (r, q y, cone s y)) x
      (fun y => (r₀, q₀ y, cone s y)) :=
    (Chord.const (.flat hr)).prod (hq.prod (.fixed (by unfold cone; est)))
  have hb : CAt ⊤ (fun z => blow s.v e (z.2.1, z.1, z.2.2.1) / z.2.2.2)
      (a₀ x, r₀, q₀ x, cone s x) :=
    (CAt.thenPost (by est) (blow_reg s.v e ht hp)).div (by fun_prop) (mul_pos (positive hs) hx).ne'
  refine ⟨(((ha.prod (hc.lower le_top)).post (hb.lower le_top)).ref he₀).congr he, ?_⟩
  intro y hy i j
  -- On this fiber, field sequence is constant; we can take all orders.
  have h : Chord τ ⊤ (fun _ _ => insertP y) x.2.2 (insertP x) :=
    (Chord.const (.flat hy.fst_nhds)).prod
      ((Chord.const (.flat hy.snd_nhds.fst_nhds)).prod .id)
  have g := ((Chord.const (ha.eval hy)).prod (h.seq (l := ⊤) hc)).post (l := ⊤) hb
  have g' := g.congr (v := fun i j => f i j ∘ insertP y) fun w hw i j => by
    have hx := (h.eval hw).center
    evt [he _ hx i j, blind] with he hb
    rw [hb] at he; exact he
  exact (g' i j _ hy.snd_nhds.snd_nhds).sym.congr
    (Ev.all (Eventually.of_forall fun _ => by simp [← Cube.diff_apply]))

variable {p : Key c} {u : ℋ (Cube (Key c))} {R : ℝ}

private lemma Piano.sun (P : Piano τ p R u) (e : Bool) {x : Tip} (hx : 0 < x.1)
    (hg : event (zoom p.s x).1 (zoom p.s x).2 ∈ interior (tube 1))
    (hp : (zoom p.s x).2.2 ≠ 0) :
    Stable τ 40 (fun i j => compact e (u i j)) x (compact e p) := by
  have hz := zoom_reg (s := p.s) hx
  have hs : CAt ⊤ (fun y => event (zoom p.s y).1 (zoom p.s y).2) x := by
    unfold event; est
  have h := (Chord.fixed (hs.lower le_top)).seq (l := 40+2)
    ((P.finite _ hg).lower (by unfold rank; enat_omega))
  refine stable_of P.good hx e (show Cv 1 (1 : ℝ) from cv_const) (.fixed hz.snd) h
    (Ev.all fun _ _ _ _ => rfl) (P.good.glass_temporal (interior_subset hg)).temporal hp
    (fun y hy i j => ?_) ?_
  · evt [P.corner i j, Cv.ev hy.fst_nhds (lt_mem_nhds hx)] with hv hy
    rw [compact_over e hv.2 hy]
    unfold raw
    rw [hv.2]; rfl
  · exact (continuousAt_fst.eventually (lt_mem_nhds hx)).mono fun _ hy => compact_over e rfl hy

/-! ## Low estimate at great negative times -/

private lemma Piano.night (P : Piano τ p R u) (e : Bool) (i j)
    {h : ℋ ℝ} (hh : Cv h 0) (hp : Ev (0 < h))
    {z : ℋ (Phase 3)} {z₀} (hz : Cv z z₀) (hn : z₀.2 0 < 0) :
    ordinary.Dom (sheetOp τ u e i j (h, z)) (h ^ (300 : ℝ)) := by
  let t : ℋ ℝ := past p.s h
  let a : ℋ (Cube (Phase 3 → ℝ)) := fun i j => h • raw e (u i j) t
  let F : ℋ (Phase 3 → ℝ) := Cube.diff τ.ε a i j
  -- Even the differences are silent. Estimate their fields on the section (`off`).
  have hs : Ev (Silent c F) := (cubeAll P.corner).mono fun hv =>
    diff_rel (v := a) (fun f _ => Silent c f) (fun h g => (h.sub g).smul)
      (fun i j => (silent_raw (hv i j).1 t e).smul h) i j
  obtain ⟨g, hg, hG⟩ := P.remote h hh hp
  have hf : Chord τ (c.N+2) (fun i j => off (a i j)) pole
      (fun w => blow p.s.v e (0, g (0, w.1), w.1, ratio w.2)) := by
    have hr : CAt (c.N+2+2+2) (fun w => ((0 : ℝ), w.1)) pole := by est
    have hb := (Chord.fixed hr).seq (hG.lower (by budget c [] [rank]))
    have hd : CAt (c.N+2+2) (fun w => (w.1, ratio w.2)) pole := by unfold ratio; est
    refine (((Chord.const (.flat hh)).prod (hb.prod (.fixed hd))).post
      ((blow_reg p.s.v e hg (ratio_ne _)).lower le_top)).congr ?_
    intro y _ i j
    evt [P.corner i j] with hv
    change h * raw e (u i j) t _ = _
    rw [← blow_mul, hv.2]
    dsimp
    rw [add_zero]; rfl
  -- Deep gain pays for returning from damped readings to compact height.
  have hd := hh.rpow_const (.inr (expo_pos c).le)
  rw [Real.zero_rpow (expo_pos c).ne'] at hd
  have hb := deep P.good.source hd (hp.mono fun h => by positivity) hz hn
    hs (fun _ hy => (hf i j _ hy).sym.congr
      (Ev.all (Eventually.of_forall fun _ => by simp [off, F, ← Cube.diff_apply])))
  have he : Ev ((h * (freq p.s * h)) * sheetOp τ u e i j (h, z) =
      F (Listening.frame p.s.v (h ^ expo c) z)) := by
    evt [hp, cubeAll P.corner] with hp hv
    simp only [sheetOp, F, ← Cube.diff_apply]
    rw [← smul_eq_mul, ← Cube.diff_smul]
    congr 1
    ext i j
    rw [compact_over e (hv i j).2 hp]
    rw [cone, smul_eq_mul, mul_assoc, mul_div_cancel₀ _ (mul_pos (positive P.good) hp).ne',
      ← depth_power P.good hp]; rfl
  have hle : 300+1+1 ≤ expo c * (0.4 * αs p.s.v 0) := by
    change _ ≤ _ * (0.4 * p.s.v.α 0)
    unfold expo
    linarith only [(P.good.source.window₁ 0).1, c.α_pos]
  dominance only [hb, he, hh.dom, hp, hle, positive P.good]

/-! ## High estimates on patches h × (variable near 1) -/

def patch (h : ℝ) (x : Tip) : Tip := (h * x.1, x.2)

/-- Phase map on the patch after extracting total momentum growth. -/
def hood (s : Station c) (d : ℝ) (x : Tip) : Phase 3 :=
  let r := x.1 ^ expo c
  (pos s.v d (Wedge.dil s.v r x.2.1), mom s.v d (Wedge.dil s.v r⁻¹ x.2.2))

lemma zoom_patch (hs : s.Good) {h} (hh : 0 < h) {x} (hx : 0 < x.1) :
    let d := h ^ expo c
    zoom s (patch h x) =
      (past s h + past s x.1, (hood s d x).1, d⁻¹ • (hood s d x).2) := by
  intro d
  have hd : 0 < d := by unfold d; positivity
  unfold zoom lens patch Listening.frame
  dsimp
  rw [depth_power hs (mul_pos hh hx), Real.mul_rpow hh.le hx.le]
  simp only [hood, past, pos, Real.log_mul hh.ne' hx.ne', add_div]
  rw [← frame_mom hd, dil_dil hd.le (by positivity), dil_dil (by positivity) (by positivity)]
  rw [mul_inv]

lemma compact_patch (hs : s.Good) (hv : p.s.v = s.v) {h} (hh : 0 < h) {x : Tip}
    (hx : 0 < x.1) (e) :
    let z := hood s (h ^ expo c) x
    let a := event (past s h + past s x.1) z
    h ^ (expo c + 2) * compact e p (patch h x) =
      blow s.v e (h, (p.s.glass a, h • p.w a), z) / cone s x := by
  intro z a
  rw [compact_over e hv (mul_pos hh hx), zoom_patch hs hh hx, raw_mono e p _ _ _ _ (by positivity)]
  unfold a
  conv_rhs => rw [show blow s.v = blow p.s.v by rw [hv], blow_mul]
  rw [Real.rpow_add hh]
  simp only [cone, patch, z, Real.rpow_two]
  field_simp

lemma hood_burst (hs : s.Good) {d : ℋ ℝ} {d₀} (hd : Cv d d₀) (z : Phase 3) :
    Burst ⊤ (hood s d) (1, z) (hood s d₀) := by
  let l (a : ℝ) : Phase 3 := (fun i => a ^ wt s.v i, fun i => a ^ (1-wt s.v i))
  have hc : Cv (l d) (l d₀) :=
    (tendsto_pi_nhds.mpr fun i =>
      hd.rpow_const (.inr (hs.source.weights.wt_mem i).1.le)).prodMk_nhds
    (tendsto_pi_nhds.mpr fun i =>
      hd.rpow_const (.inr (sub_nonneg.mpr (hs.source.weights.wt_mem i).2)))
  exact ((Burst.const hc).prod Burst.id).post (g := fun x : Phase 3 × Tip =>
    (focus + x.1.1 * Wedge.dil s.v (x.2.1 ^ expo c) x.2.2.1,
     x.1.2 * Wedge.dil s.v (x.2.1 ^ expo c)⁻¹ x.2.2.2)) (by unfold Wedge.dil; est <;> norm_num)

omit [c.Ready] in
lemma hood_ne (s : Station c) {z : Phase 3} (hn : z.2 0 < 0) (d) :
    (hood s d (1, z)).2 ≠ 0 :=
  fun e => hn.ne (by simpa [hood] using congrFun e 0)

private lemma Piano.dusk (P : Piano τ p R u) (e : Bool) {h : ℋ ℝ}
    (hh : Cv h 0) (hp : Ev (0 < h)) {z : Phase 3} (hn : z.2 0 < 0) :
    ∃ f, Stable τ c.D (fun i j x => h ^ (expo c + 2) * compact e (u i j) (patch h x)) (1, z) f := by
  have hd := hh.rpow_const (.inr (expo_pos c).le)
  rw [Real.zero_rpow (expo_pos c).ne'] at hd
  have hz := Chord.flat (τ := τ) (hood_burst P.good hd z)
  have he : (past p.s (1, z).1, (hood p.s 0 (1, z)).1) = (0, focus) := by
    simp [past, hood, pos, P.good.source.weights.zero_dil]
  obtain ⟨g, hg, hG⟩ := P.remote h hh hp
  rw [← he] at hg hG
  have ha : CAt ⊤ (fun x => past p.s x.1) (1, z) := by unfold past; est; norm_num
  have hj := (((Chord.fixed ha).prod hz.fst).lower le_top).seq (l := c.D+2)
    (hG.lower (by unfold rank; enat_omega))
  refine ⟨_, stable_of P.good one_pos e hh hz hj (Ev.all fun _ _ _ _ => rfl)
    hg (hood_ne _ hn _) (fun y hy i j => ?_) .rfl⟩
  evt [hp, P.corner i j, Cv.ev hy.fst_nhds (lt_mem_nhds zero_lt_one)] with hp hv hy
  exact compact_patch P.good hv.2 hp hy e

/-! ## Interpolation on patches -/

section
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  {h : ℋ ℝ} {f : ℋ (E → ℝ)} {y : ℋ E} {k : ℕ∞}

private lemma unscale {b : ℝ} (hp : Ev (0 < h))
    (hf : ordinary.Sym k (fun z => h ^ b * f z) y 1 1) :
    ordinary.Sym k f y 1 (h ^ (-b)) := by
  have H := (Gauge.Sym.const (Dom.refl (a := h ^ (-b)))).mul hf
  simp only [mul_one] at H
  exact H.congr (hp.mono fun hh => Eventually.of_forall fun z =>
    by dsimp; rw [← mul_assoc, ← Real.rpow_add hh]; simp)

end

private lemma Piano.patch_bounds (P : Piano τ p R u) (e : Bool) (i j) {z : Phase 3}
    (hn : z.2 0 < 0) {h : ℋ ℝ} (hh : Cv h 0) (hp : Ev (0 < h))
    {x : ℋ Tip} (hx : Cv x (1, z)) :
    let F : ℋ (Tip → ℝ) := sheetOp τ u e i j ∘ patch h
    ordinary.Sym 40 F x 1 (h ^ (200 : ℝ)) ∧
    ordinary.Sym ⊤ (fun w => F (insertP x w)) x.2.2 1 1 := by
  intro F
  obtain ⟨_, hs⟩ := P.dusk e hh hp hn
  have he [Cur] : Cube.diff τ.ε (fun i j x =>
      h ^ (expo c + 2) * compact e (u i j) (patch h x)) i j =
      fun y => h ^ (expo c + 2) * F y := by
    ext y
    simp only [F, Function.comp_apply, sheetOp, ← Cube.diff_apply]
    exact Cube.diff_smul ..
  have hl (y : ℋ Tip) (hy : Cv y (1, z)) : ordinary.Dom (F y) (1 * h ^ (300 : ℝ)) := by
    have hc : Cv (h * y.1) 0 := by simpa using hh.mul hy.fst_nhds
    have hy' : Cv y.1 1 := hy.fst_nhds
    have hp' := hy'.ev (lt_mem_nhds zero_lt_one)
    exact (P.night e i j hc ((hp.and hp').mono fun h => mul_pos h.1 h.2) hy.snd_nhds hn).trans
      (by dominance only [hp, hp', hy'.dom])
  constructor
  · -- Joint variables. Interpolate with high order D ≫ expo c.
    have high (y : ℋ Tip) (hy : Cv y (1, z)) : ordinary.Sym c.D F y 1
        (1 * h ^ (-(expo c + 2))) := by
      simp only [one_mul]
      refine unscale hp ?_
      simpa only [he] using! (hs.joint i j y hy).sym
    have hm := P.good.source.many
    have hd := P.good.source.deep
    have highD : (300 : ℝ) - c.D*1 ≤ -(expo c + 2) := by unfold expo; price only [hm, hd]
    simpa only [one_mul, Nat.cast_ofNat] using interp_fin (n := 40) (r := 200) hx
      (by omega) one_pos (by norm_num) highD hp hh.dom hl high
  · -- Fiber. Interpolate from arbitrarily high orders.
    have hv (w : ℋ (X 3)) (hw : Cv w z.2) : Cv (insertP x w) (1, z) :=
      hx.fst_nhds.prodMk_nhds (hx.snd_nhds.fst_nhds.prodMk_nhds hw)
    have high (w : ℋ (X 3)) (hw : Cv w z.2) : ordinary.Sym ⊤ (fun w => F (insertP x w)) w 1
        (1 * h ^ (-(expo c + 2))) := by
      simp only [one_mul]
      refine unscale hp ?_
      simpa only [he] using! hs.fiber (hv w hw) i j
    simpa only [Real.rpow_zero, one_mul] using Listening.interp (r := 0) hx.snd_nhds.snd_nhds
      (by norm_num) hp hh.dom (fun w hw => hl _ (hv w hw)) high

private lemma unpatch (h : ℋ ℝ) (hh : Cv h 0) (hp : Ev (0 < h)) (x : ℋ Tip) :
    ordinary.Drift 40 (patch h⁻¹) x (fun _ => h⁻¹) 1 := by
  refine Drift.of_linear (((h⁻¹ : ℝ) • ContinuousLinearMap.fst ℝ ℝ (Phase 3)).prod
    (ContinuousLinearMap.snd ..)) (fun i => ?_)
  change ordinary.Dom (h⁻¹ * (axis Tip i).1, (axis Tip i).2) _
  dominance only [hp, hh.dom]

namespace Piano

variable (P : Piano τ p R u)
include P

/-! ## Near and across the boundary -/

private lemma dark (e : Bool) (i j) {z : Phase 3} (hn : z.2 0 < 0)
    {y : ℋ Tip} (hy : Cv y (0, z)) (hp : Ev (0 < y.1)) :
    ordinary.Sym 40 (sheetOp τ u e i j) y 1 (y.1 ^ 2) ∧
    ordinary.Sym ⊤ (fun w => sheetOp τ u e i j (insertP y w)) y.2.2 1 1 := by
  have hh : Cv y.1 0 := hy.fst_nhds
  have hx : Cv (patch y.1⁻¹ y) (1, z) :=
    (cv_const.congr_ev (hp.mono fun h => (inv_mul_cancel₀ h.ne').symm)).prodMk_nhds hy.snd_nhds
  obtain ⟨hf, hg⟩ := P.patch_bounds e i j hn hh hp hx
  have he : Ev (∀ x, patch y.1 (patch y.1⁻¹ x) = x) :=
    hp.mono fun h x => by simp [patch, h.ne']
  constructor
  · have hc := hf.comp (unpatch _ hh hp y).fits_one
    have hb := hc.congr (g := sheetOp τ u e i j)
      (he.mono fun h => Eventually.of_forall fun x => by simp [h])
    exact hb.decost (n := 40) le_rfl (fun _ hi => by dominance only [hp, hh.dom, hi])
  · exact hg.congr (he.mono fun h => Eventually.of_forall fun w =>
      congrArg _ (h (insertP y w)).symm)

private lemma edge (e : Bool) (i j) {z : Phase 3} (hn : z.2 0 < 0)
    {y : ℋ Tip} (hy : Cv y (0, z)) :
    ordinary.Sym 40 (sheetOp τ u e i j) y 1 (y.1 ^ 2) := by
  have h [Cur] (x : Tip) (hx : x.1 ≤ 0) : sheetOp τ u e i j x = 0 := by
    simp [sheetOp, ← Cube.diff_apply, compact, not_lt.mpr hx, diff_const, base_zero]
  refine sym_fill (n := 40) (fun _ _ he => he.mono fun hx => h _ hx.le) ?_ hy
  intro x hx he
  rcases Ev.or_iff.mp (he.mono fun h => lt_or_gt_of_ne h) with hn' | hp
  · exact Sym.zero.congr (hn'.mono fun hr =>
      (continuousAt_fst.eventually (gt_mem_nhds hr)).mono fun _ hr => h _ (le_of_lt hr))
  · exact (P.dark e i j hn hx hp).1

/-- Both compact readings have chord control, even at height zero. -/
theorem sheet {x} (hx : Safe p.s x) (e : Bool) :
    Chord τ 40 (fun i j => compact e (u i j)) x (compact e p) := by
  rcases hx with ⟨z, rfl, hn⟩ | ⟨hp, hg, hz⟩
  · intro i j y hy
    have h := P.edge e i j hn hy
    by_cases hij : i ≠ none ∨ j ≠ none
    · rw [base_off _ hij]
      exact h.jet_vanish (by simpa using hy.fst_nhds.pow 2)
    push Not at hij
    obtain ⟨rfl, rfl⟩ := hij
    have hc : CAt 40 (compact e p) (0, z) := Ev.const_iff.mp (by
      evt [(P.edge e none none hn cv_const).uc 40 le_rfl, P.center] with hr he
      rw [← he]; exact hr)
    exact (CvJet.fixed hc hy).congr
      (P.center.mono fun he => Eventually.of_forall fun _ => by rw [← he]; rfl) .rfl
  · exact (P.sun e hp hg hz).joint

/-- Also bounds for all momentum orders at positive heights. -/
theorem momentum {x} (hx : Safe p.s x) (e : Bool)
    {y : ℋ Tip} (hy : Cv y x) (hp : Ev (0 < y.1)) (i j) :
    ordinary.Sym ⊤ (fun w => sheetOp τ u e i j (insertP y w)) y.2.2 1 1 := by
  rcases hx with ⟨z, rfl, hn⟩ | ⟨hp', hg, hz⟩
  · exact (P.dark e i j hn hy hp).2
  · exact (P.sun e hp' hg hz).fiber hy i j

lemma quadratic {x} (hx : Safe p.s x) (e : Bool) {y : ℋ Tip} (hy : Cv y x) (i j) :
    ordinary.Dom (sheetOp τ u e i j y) (y.1 ^ 2) := by
  rcases hx with ⟨z, rfl, hn⟩ | hx
  · exact (P.edge e i j hn hy).val
  · exact Cv.dom (P.sheet (.inr hx) e i j y hy).val |>.trans
      (Cv.lower_dom (hy.fst_nhds.pow 2) (pow_ne_zero _ hx.1.ne'))

end Piano

end KCube

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
