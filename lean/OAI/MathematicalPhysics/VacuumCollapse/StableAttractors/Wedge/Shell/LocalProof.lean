module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.CalcSafeQuad
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Watch.CalcWatchAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CuspAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CuspBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.MessageBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.MessageReg
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Motion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Quiet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Replay
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.StageBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeDeskAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.ShellAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ShellWave
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportCovariance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.SkewAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ComFlip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Coeff

/-!
# Local residual estimates: tests at a cold shell

Proof module for `LocalAPI` (primed results); also used directly for the more
granular estimates and constructions. In order:

* Converting regular and defect hypotheses into `Desk` hypotheses; hence
  `quad'` and `diff_cF'`.
* Proving shell geometry and WaveInput hypotheses: `main'`, `eWave'`, `cWave'`.
* Passing between aligned and comoving jets: `shifts'`.
* Applying scaled wave operator; `linF'`, `cF'`.
* Cusp, via Second.Source.Quiet and pulse estimates: `cusp'`, `quiet'`.

The key convention is to observe aligned spacetime fields using plots in
either variables. `wall` observes at aligned points along the segment
from the axis event; `spot` observes in comoving at the designated shell
point. Both give `Probe`s; they can capture many free derivatives of the
regular fields per the crib data, giving ample room for `Desk.Prepared`
and for differentiating alignment. Whereas for actual fields with a
small defect (controlled by `Shifts`) we capture two derivatives only
at spot; still enough for `Desk.Ready`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Accelerate
open Filter Topology ER Cyl Gauge Wave
open scoped EO

variable {n : ℕ} {T : Shell n}
variable {k : ℕ∞} {x y : ℋ (X 4)} {r : ℋ (Fin 4 → ℝ)}

/-! ### Observation probes -/

abbrev Plot (n : ℕ) := X n × X 4
/-- Ignore spacetime component of a plot. -/
abbrev plot {α : Type} (f : ℋ (X n → α)) : ℋ (Plot n → α) := fun z => f z.1
/-- Ignore params. -/
abbrev frame {α : Type} (f : ℋ (X 4 → α)) : ℋ (Plot n → α) := fun z => f z.2

def watch (T : Shell n) (k : ℕ∞) (x : ℋ (X 4)) (r : ℋ (Fin 4 → ℝ)) :
    Watch (Plot n) (Fin n ⊕ Fin 4) where
  G := T.G
  k := k
  p := (T.p, x)
  cost := Sum.elim T.pc r
  M := T.M.left

abbrev wall (T : Shell n) (y : ℋ (X 4)) := T.watch ⊤ y (fun _ => T.R)
abbrev spot (T : Shell n) (k : ℕ∞) := T.watch k T.x T.cap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem sym_move {F β : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Axes F β] {G : Gauge} {f : ℋ (F → E)} {a b : ℋ F} {c : ℋ (β → ℝ)}
    {s : ℋ ℝ} {m : Mask β} (h : G.Sym k f a c s m) (he : Ev (b = a)) :
    G.Sym k f b c s m := by
  refine ⟨fun i hi => ?_, fun w hw hm => (h.bound w hw hm).congr ?_⟩
  · evt [he, h.uc i hi] with e g
    rwa [e]
  · exact he.mono fun e => congrArg _ e.symm

theorem stock_supplied {F β : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Axes F β] [Fintype β] {f : ℋ (X n → F → E)} {z : ℋ (X 4 → F)} {q : ℋ F}
    {l : ℕ} (h : Supplied T.G l f T.p q T.pc T.R T.M)
    (hf : T.G.Fits k z x r (fun _ => T.R)) (he : Ev (z x = q)) :
    (T.watch k x r).Stock l (plot f) (frame z) := by
  constructor
  · evt [he, hf.uc.continuous, (h.sym [] (Nat.zero_le _)).uc l le_top] with e c reg
    change CAt l (Function.uncurry f) (T.p, q) at reg
    have hc := continuousAt_fst.prodMk (c.comp (x := (T.p, x)) continuousAt_snd)
    rw [← e] at reg
    exact (hc.eventually reg.ev_nat).mono fun _ hp =>
      hp.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  · intro w hw
    have ee : Ev ((T.p, z x) = (T.p, q)) := he.mono fun e => by rw [e]
    exact ⟨sym_param z ((sym_move (h.sym w hw) ee).lower le_top) hf,
      (h.tame w hw).congr (he.mono fun e => congrArg _ e.symm)⟩

/-- Admissible probe (`wall` with z=id, or `spot` with z=T.map). -/
structure Probe (T : Shell n) (k : ℕ∞) (x : ℋ (X 4)) (r : ℋ (Fin 4 → ℝ))
    (z : ℋ (X 4 → X 4)) : Prop where
  fits : T.G.Fits k z x r (fun _ => T.R)
  on_seg : T.On (z x)

variable {z : ℋ (X 4 → X 4)}

theorem On.probe (h : T.On y) : T.Probe ⊤ y (fun _ => T.R) id := ⟨.id, h⟩

theorem Cradle.probe (h : T.Cradle) : T.Probe k T.x T.cap T.map :=
  ⟨h.toOk.map_fits.lower (by rw [h.high]; exact le_top), T.on_y⟩

omit [NormedSpace ℝ E] in
/-- Smaller than unity, hence ordinarily bounded. -/
theorem tame_small {u : ℋ E} {s : ℋ ℝ} {G : Gauge} (hu : G.Dom u s)
    (hs : ¬ G.Dom (1 : ℋ ℝ) s) : ordinary.Dom u 1 := by
  apply Dom.of_le
  by_contra hy
  have h : Ev (¬ ‖u‖ ≤ |(1 : ℝ)|) := Ev.not_iff.mpr hy
  exact hs ((Dom.of_le (h.mono fun e => by simpa using (not_le.mp e).le)).trans hu.norm)

private theorem gap_at : T.G.Dom (X.tail y - focus) (dist y T.root) := by
  apply Dom.of_le
  evt []
  rw [abs_of_nonneg dist_nonneg, dist_eq_norm]
  exact X.norm_tail_le (y - T.root)

theorem On.space (hy : T.On y) (h : T.Cradle) : ordinary.Dom (X.tail y) 1 := by
  simpa using (tame_small gap_at (h.toOk.cold hy h.cold)).add (Dom.const focus)

theorem Probe.space (p : T.Probe k x r z) (h : T.Cradle) :
    (T.watch k x r).Clean (fun u => X.tail (z u.2)) := by
  have h1 := p.on_seg.space h
  have h2 : T.G.Sym k (X.tailL 3) (z x) (fun _ => T.R) 1 := by
    refine (Drift.of_linear _ fun i => (Dom.const _).trans ?_).sym h1.of_ordinary
    simpa using h.toOk.reg
  exact ⟨sym_lift (h2.comp (f := z) (x := x) p.fits), h1⟩

theorem Probe.time (p : T.Probe k x r z) :
    T.G.Fits k (fun y => z y 0) x r (fun _ => T.R) :=
  Fits.of_scaled (p.fits.uc.clm (.proj 0)) fun _ => p.fits.scaled 0

variable {D : ℋ (X n → Desk T.c)} {B : ℋ (X n → TenF)}

namespace Cribs

variable (h : T.Cribs D B)
include h

theorem slot_stock (p : T.Probe k x r z) :
    (T.watch k x r).Stock (T.c.N + 4) (fun u => (D u.1).slots) (fun u => z u.2 0) :=
  stock_supplied h.slots p.time p.on_seg.time

theorem stock (p : T.Probe k x r z) :
    (T.watch k x r).Stock (T.c.N + 4) (plot B) (frame z) :=
  stock_supplied (h.fields _ p.on_seg) p.fits (Ev.all rfl)

variable (hT : T.Cradle)
include hT

theorem posed (p : T.Probe k x r z) :
    Desk.Posed (T.watch k x r) (T.c.N + 4) (plot D) (frame z) :=
  ⟨p.space hT,
   ((h.slot_stock p).clm (.fst ℝ _ _)).clm (.fst ℝ _ _),
   h.pose.congr (p.on_seg.time.mono fun e => congrArg _ e.symm)⟩

/-- We can read the package with one free derivative at any probe. -/
theorem prepped (p : T.Probe k x r z) :
    Desk.Prepared (T.watch k x r) 1 (plot D) (frame z) (plot B) :=
  ⟨(h.posed hT p).lower (by omega),
   stock_supplied (h.data _ p.on_seg) p.fits (Ev.all rfl),
   (h.stock p).lower (by omega), h.temporal _ p.on_seg⟩

theorem ready (p : T.Probe k x r z) :
    Desk.Ready (T.watch k x r) (plot D) (frame z) (plot B) :=
  (h.prepped hT p).ready

end Cribs

variable {s w : ℋ ℝ} {g : ℋ (X n → TenF)}

/-! ### Observing defect jets -/

theorem Cradle.d2 (h : T.Cradle) : ¬ T.G.Dom (1 : ℋ ℝ) (T.d^2) := by
  intro hn
  exact h.cold (hn.trans (by simpa [sq] using (h.depth.mul_left T.d)))

variable {u : ℋ (X n → X 4 → E)}

theorem Shifts.jet (h : T.Shifts k u s) :
    (T.spot k).Jet 2 (plot u) (frame T.map) 1 s := by
  constructor
  · evt [ev_slice h.uc 2 (by enat_omega), T.map_lim] with e c
    exact c.eventually e
  · intro w hw
    simpa [Pi.one_def] using! h.bound w hw

theorem Shifts.monoSize' (h : T.Shifts k u s) (hs : T.G.Dom s w) :
    T.Shifts k u w :=
  ⟨h.uc, fun v hv => (h.bound v hv).mono hs⟩

theorem Shifts.stock (h : T.Shifts k u (T.d^2)) (hT : T.Cradle) :
    (T.spot k).Stock 2 (plot u) (frame T.map) :=
  ⟨h.jet.reg, fun v hv =>
    have hv' := h.jet.view_one v hv
    ⟨hv'.mono (by simpa using! hT.depth.pow 2), tame_small hv'.val hT.d2⟩⟩

/-- The actual metric also gives Ready at spot!
Defect is small *there*, hence also preserving ordinary margins. -/
theorem Cribs.actual (h : T.Cribs D B) (hT : T.Cradle) (hg : T.Shifts k (g-B) (T.d^2)) :
    Desk.Ready (T.spot k) (plot D) (frame T.map) (plot g) := by
  have r := h.ready hT (hT.probe (k := k))
  refine ⟨r.toPosed, r.settings, ?_, ?_⟩
  · have hv : (T.spot k).Stock 2 (plot g - plot B) (frame T.map) := hg.stock hT
    simpa using hv.add r.metric
  · apply r.temporal.perturb Desk.open_temporal
    intro hn
    apply hT.d2
    exact hn.of_ordinary.trans (by simpa [dist_eq_norm] using! hg.jet.val.val.norm)

namespace Cribs

variable (h : T.Cribs D B) (hT : T.Cradle)
include h hT

theorem quad' {k : ℕ∞} {s : ℋ ℝ}
    (hg : T.Shifts k (g - B) s) (hs : T.G.Dom s (T.d^2)) :
    T.At k (fun p ↦ (D p).F (g p) - (D p).F (B p) -
      (D p).linF (B p) (g p - B p)) (s^2) :=
  (h.ready hT hT.probe).quad (h.actual hT (hg.monoSize' hs)) hg.jet

theorem diff_cF' {s w : ℋ ℝ} {u : ℋ (X n → VecF)}
    (hg : T.Shifts ⊤ (g - B) s) (hs : T.G.Dom s (T.d^2))
    (hu : T.Shifts ⊤ u w) :
    T.At ⊤ (fun p ↦ (D p).cF (g p) (u p) -
      (D p).cF (B p) (u p)) (s * w) :=
  (h.ready hT hT.probe).diff_cF (h.actual hT (hg.monoSize' hs)) hg.jet hu.jet

end Cribs

/-! ### Geometry and wave principal part -/

/-- Room for reading both geometries: compact Temporal margin on aligned
side and germ of chart validity and Temporal on Eulerian side. -/
structure Hall (T : Shell n) (D : ℋ (X n → Desk T.c))
    (g : ℋ (X n → TenF)) (y : ℋ (X 4)) : Prop where
  bounded : ordinary.Safe {m | Temporal m} ((D T.p).geom (g T.p) y)
  germ : Ev (∀ᶠ q : Plot n in 𝓝 (T.p, y),
    Desk.Aligned (D q.1) q.2 ∧ Temporal (unpack (g q.1 q.2)))

theorem Hall.tame (h : T.Hall D g y) :
    T.Tame (fun p => (D p).geom (g p)) y :=
  ⟨h.germ.mono fun e => e.mono fun _ ⟨ha, ht⟩ => by
    rw [Desk.geom_eq _ ha.cancel]; exact Desk.temporal_g ht ha.time ha.det,
   h.bounded.dom_of_continuousOn (fun _ ht => (Temporal.temporalSize_cont ht).continuousWithinAt)⟩

theorem Hall.principal (h : T.Hall D g y) :
    Ev (∀ᶠ q : Plot n in 𝓝 (T.p, y),
      ((D q.1).eWave (g q.1) q.2).p = wpOf ((D q.1).geom (g q.1) q.2) ∧
      ((D q.1).cWave (g q.1) q.2).p = wpOf ((D q.1).geom (g q.1) q.2)) :=
  h.germ.mono fun e => e.mono fun q ⟨ha, ht⟩ => by
    have hj : Temporal (unpack (g q.1 ((D q.1).psi ((D q.1).phi q.2)))) := by
      rwa [ha.cancel]
    have hv := wpOf_invChange hj ha.time ha.det
    exact ⟨hv, hv⟩

namespace Cribs
variable (h : T.Cribs D B) (hT : T.Cradle)
include h hT

theorem hall_of (hy : T.On y)
    (ht : ordinary.Safe {v | Temporal (unpack v)} (g T.p y))
    (hc : UCAt k (Function.uncurry g) (T.p, y)) :
    T.Hall D g y := by
  have hp := (h.ready hT hy.probe).toPosed
  refine ⟨(hp.safe_g ht).congr ?_, ?_⟩
  · exact hp.cancel.mono fun e => (Desk.geom_eq _ e.self_of_nhds).symm
  evt [hp.aligned, ht.mem, hc.continuous] with e t c
  exact e.and (c.eventually (Desk.open_temporal.mem_nhds t))

theorem hall (hy : T.On y) : T.Hall D B y :=
  h.hall_of hT hy (h.temporal _ hy) ((h.fields _ hy).sym [] (Nat.zero_le _)).uc

end Cribs

/-! ### Shell metric inputs, including alignment -/

theorem regStock {l : ℕ} (h : ∀ y, T.On y →
    (T.wall y).Stock l (plot u) (frame id)) : T.Regular l u 1 :=
  ⟨fun y hy => (h y hy).val.view.uc.lower le_top,
   fun y hy w hw => ((h y hy).clean (w.map Fin.succ) (by simpa)).view.lower le_top⟩

theorem spine {p : ℋ (Plot n → Prop)} (h : Ev (∀ᶠ q in 𝓝 (T.p, T.root), p q)) :
    Ev (∀ᶠ q : X n × ℝ in 𝓝 (T.p, T.x 0), p (q.1, X.cons q.2 focus)) := by
  evt [h] with e
  have c : ContinuousAt (fun q : X n × ℝ => (q.1, X.cons q.2 focus)) (T.p, T.x 0) := by fun_prop
  exact c.eventually e

theorem tempo_pack {f : TenF} {a : X 4} (hc : CAt k f a)
    (ht : Temporal (unpack (f a))) : TemporalAt k (tensor f) a :=
  -- As ER.tensor_temporalAt; here directly via openness.
  ⟨hc.tensor, hc.continuousAt.eventually (Desk.open_temporal.mem_nhds ht)⟩

theorem skew_exact {c : Source.Config} {d : Desk c} {g : TenF} {t : ℝ} {b : Rates}
    (ha : Desk.Aligned d (X.cons t focus))
    (ht : Temporal (unpack (g (X.cons t focus))))
    (hc : CAt ((c.N : ℕ∞)+1) (g ∘ d.psi) (d.phi (X.cons t focus)))
    (h : d.ExactAt g b t) :
    skew c b (fun x => d.geom g (X.cons t x)) = 0 := by
  have hf : TemporalAt ((c.N : ℕ∞)+1) (tensor (g ∘ d.psi)) ((d.pose t).event t) :=
    tempo_pack (a := d.phi (X.cons t focus)) hc (by simpa [ha.cancel] using ht)
  exact skew_of_pose (ha.pose.lower (by norm_num)) ha.valid hf h.slots.fst.fst

namespace Cribs
variable (h : T.Cribs D B) (hT : T.Cradle)
include h hT

/-- Slot pose velocity gives exact alignment as a germ. -/
theorem aligns : T.Aligns (fun p => (D p).geom (B p)) := by
  apply aligns_of_eventually
  have hp := h.posed hT T.on_root.probe
  have hc := (hp.stock_psi (h.stock T.on_root.probe)).reg
  evt [spine (h.hall hT T.on_root).germ, spine hc, h.germ] with a c e
  filter_upwards [a, c, e] with q aq cq eq
  exact skew_exact aq.1 aq.2 (cq.lower (by enat_omega)) eq

theorem main' : T.Main (fun p ↦ (D p).geom (B p)) :=
  ⟨regStock fun _ hy => (h.posed hT hy.probe).geom ((h.stock hy.probe).lower (by omega)),
   fun _ hy => (h.hall hT hy).tame,
   h.aligns hT⟩

variable (hg : T.Shifts ⊤ (g-B) (T.d^2))
include hg

theorem hall_g : T.Hall D g T.y := by
  apply h.hall_of hT (k := ⊤) T.on_y (h.actual hT hg).temporal
  have hc := hg.uc.lower (l := ⊤) (by simp)
  have hb := ((h.fields _ T.on_y).sym [] (Nat.zero_le _)).uc
  exact (hc.add hb).congr (Ev.all (Eventually.of_forall fun q => (sub_add_cancel _ _).symm))

theorem input : T.Input 0 (fun p => (D p).geom (g p)) (fun p => (D p).geom (B p)) := by
  have hd := (h.ready hT hT.probe).toPosed.diff_geom (g := plot g) (u := plot B) hg.jet.val
  exact ⟨h.main' hT, fine_zero (hd.lower le_top), (h.hall_g hT hg).tame⟩

end Cribs

namespace Cradle
variable (h : T.Cradle)
include h

theorem d_small : Ev (T.d ≤ 1) := by
  by_contra hn
  apply h.cold
  apply Dom.of_le
  evt [Ev.not_iff.mpr hn] with e
  simpa using (not_le.mp e).le.trans (le_abs_self _)

theorem d_anti {a b : ℝ} (hab : a ≤ b) : T.G.Dom (T.d ^ b) (T.d ^ a) := by
  apply Dom.of_le
  evt [T.d_pos, h.d_small] with hp h1
  rw [Real.norm_of_nonneg (by positivity), abs_of_pos (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_ge hp h1 hab

theorem d_gain : T.G.Dom (T.d ^ αs T.b 0) T.gain :=
  h.d_anti (by unfold shellGain; linarith only [h.toOk.base_pos])

theorem d2_gain : T.G.Dom (T.d ^ 2) T.gain := by
  have he : αs T.b 0 ≤ 1 := h.toOk.base_wt 0
  have h1 := h.d_anti (he.trans (show (1 : ℝ) ≤ 2 by norm_num))
  simpa using h1.trans h.d_gain

end Cradle

/-! ### Shell wave inputs -/

abbrev reading (a : Desk.Package → E) (D : ℋ (X n → Desk T.c))
    (g : ℋ (X n → TenF)) : ℋ (X n → X 4 → E) :=
  fun p x => a ((D p).package (g p) x)

namespace Cribs
variable (h : T.Cribs D B) (hT : T.Cradle)
include h hT

variable {a : Desk.Package → E}

theorem regular (ha : COn ⊤ a Desk.dock) : T.Regular 1 (reading a D B) 1 :=
  regStock fun _ hy => (h.prepped hT hy.probe).read ha

variable (hg : T.Shifts ⊤ (g-B) (T.d^2))
include hg

/-- Compare readings: change metric at spot, then move back to the axis,
spending the free derivative on B. -/
theorem error (ha : COn ⊤ a Desk.dock) :
    T.FieldSym (fun p x => reading a D g p (T.map x) -
      reading a D B p (X.cons (x 0) focus)) T.gain := by
  have hd := (h.ready hT hT.probe).diff_read (h.actual hT hg) hg.jet ha
  have he := (h.regular hT ha).advance hT.toOk
  exact (((hd.lower le_top).mono hT.d2_gain).add
    (he.mono (by simpa using hT.d_gain))).congr
      (Ev.all (Eventually.of_forall fun _ => (sub_add_sub_cancel ..).symm))

theorem eWave' :
    T.WaveInput (fun p ↦ (D p).geom (g p))
      (fun p ↦ (D p).geom (B p))
      (fun p ↦ (D p).eWave (g p)) (fun p ↦ (D p).eAxis (B p)) := by
  exact ⟨h.input hT hg,
    (h.hall_g hT hg).principal.mono fun e => e.mono fun _ v => v.1,
    (spine (h.hall hT T.on_root).principal).mono fun e => e.mono fun _ v => v.1,
    (h.regular hT Desk.smooth_e).time.snd,
    (h.error hT hg Desk.smooth_e).snd⟩

theorem cWave' :
    T.WaveInput (fun p ↦ (D p).geom (g p))
      (fun p ↦ (D p).geom (B p))
      (fun p ↦ (D p).cWave (g p)) (fun p ↦ (D p).cAxis (B p)) := by
  exact ⟨h.input hT hg,
    (h.hall_g hT hg).principal.mono fun e => e.mono fun _ v => v.2,
    (spine (h.hall hT T.on_root).principal).mono fun e => e.mono fun _ v => v.2,
    (h.regular hT Desk.smooth_c).time.snd,
    (h.error hT hg Desk.smooth_c).snd⟩

end Cribs

/-! ### Passing between aligned and comoving jets -/

def frameExp (b : Rates) : X 4 := X.cons 0 (X.cons 0 (fun i => 1 / 2 - αs b i))

theorem sVec_pow (b : Rates) (d : ℝ) (i : Fin 4) :
    sVec b d i = d ^ frameExp b i := by
  refine Fin.cases (by simp [sVec, frameExp]) (fun i' => ?_) i
  exact Fin.cases (Real.rpow_zero d).symm (fun _ => rfl) i'

theorem At.aligned' (h : T.At k u s) : UCAt k (Function.uncurry u) (T.p, T.y) :=
  com_flip.undo h.uc

namespace Cradle
variable (h : T.Cradle)
include h

omit h in
theorem frame_budget (i : Fin 3) :
    frameExp T.b i.succ - 1 ≤ - wt T.b i := by
  refine Fin.cases (by change (0 : ℝ)-1 ≤ -1; norm_num) (fun j => ?_) i
  change 1/2 - αs T.b j - 1 ≤ -αs T.b j
  linarith

theorem depth_watch (a : ℝ) :
    (T.spot k).View (fun q => Wedge.depth T.b T.τc (q.2 0) ^ a) (T.d ^ a) :=
  (h.toOk.sym_depth a).lower (by rw [h.high]; exact le_top)

theorem spatial :
    (T.spot k).View (fun q => X.tail q.2) 1 := by
  have hs : T.G.Sym k X.tail T.x T.cap 1 :=
    (Drift.of_linear (X.tailL 3) (fun i => (Dom.const _).trans
      (by simpa using h.toOk.unit_cap i))).sym h.position
  exact sym_lift hs

/-- Uncomposing Jacobian in destination component j costs d⁻¹ times
frame stretch j (or better), even differentiated at test caps. -/
theorem jac_budget (i j : Fin 4) :
    (T.spot k).View
      (fun q => pd i (uncom focus T.b T.τc) (T.map q.2) j)
      (T.d ^ (frameExp T.b j - 1)) := by
  refine (sym_lift (sym_pd_uncom (β := fun j => T.d ^ (frameExp T.b j - 1))
    ⟨_, Ev.all rfl⟩ h.position h.toOk.unit_cap ?_ ?_ i j)).lower le_top
  · intro j
    have hs : frameExp T.b j - 1 ≤ 0 := by
      refine Fin.cases (by change (0 : ℝ)-1 ≤ 0; norm_num) (fun a => ?_) j
      exact (frame_budget (T := T) a).trans
        (neg_nonpos.mpr ((h.toOk.base_pos).le.trans (h.toOk.base_wt a)))
    simpa using h.d_anti hs
  · exact fun a => h.d_anti (frame_budget (T := T) a)

theorem jac_price (j : Fin 4) :
    T.G.Dom (T.d ^ (frameExp T.b j - 1) * (s * T.cap j)) (s * (T.R / T.d)) := by
  have hm := ((h.cap j).mul_left s).mul_right T.d⁻¹
  refine (hm.congr ?_).congr_right (Ev.all (by intro; ring))
  evt [T.d_pos] with hp
  rw [sVec_pow, Real.rpow_sub hp, Real.rpow_one]
  ring

end Cradle

theorem At.com_jet {l : ℕ∞} (h : T.At l u s) (w : List (Fin 4))
    (hl : k + w.length ≤ l) :
    (T.spot k).View (fun q => pds w (u q.1 ∘ T.map) q.2) (s * (w.map T.cap).prod) := by
  simpa [List.map_map, Function.comp_def, costs] using!
    sym_right (f := fun p => u p ∘ T.map) h w hl

/-- Contract the Jacobian against comoving derivatives:
stretch j times cap j is at most R. -/
theorem At.steps {l : ℕ∞} (h : T.At l u s) (hT : T.Cradle)
    (v : List (Fin 4)) (hl : k + v.length ≤ l) :
    T.At k (fun p => pds v (u p)) (s * (T.R / T.d)^v.length) :=
  com_flip.cross_row h hT.jac_budget (fun j => by simpa using hT.jac_price (s := 1) j) v hl

theorem At.step {l : ℕ∞} (h : T.At l u s) (hT : T.Cradle) (i : Fin 4)
    (hl : k+1 ≤ l) :
    T.At k (fun p => pd i (u p)) (s * (T.R / T.d)) := by
  simpa using! h.steps (k := k) hT [i] (by simpa)

theorem Cradle.unit_loss (h : T.Cradle) : T.G.Dom (1 : ℋ ℝ) (T.R / T.d) :=
  ((h.depth.trans h.reg).mul_right T.d⁻¹).congr
    (T.d_pos.mono fun e => mul_inv_cancel₀ e.ne')

theorem dom_pow_mono {G : Gauge} {a : ℋ ℝ} (h : G.Dom (1 : ℋ ℝ) a)
    {m n : ℕ} (hle : m ≤ n) : G.Dom (a^m) (a^n) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hle
  simpa [pow_add] using (h.pow i).mul_left (a^m)

theorem Cradle.shifts' (h : T.Cradle)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℋ (X n → X 4 → E)} {s : ℋ ℝ} {k : ℕ∞}
    (hu : T.At (k+2) u s) :
    T.Shifts k u (s * (T.R / T.d)^2) :=
  ⟨hu.aligned', fun v hv =>
   (hu.steps h v (by enat_omega)).mono ((dom_pow_mono h.unit_loss hv).mul_left _)⟩

/-! ### Applying a scaled wave operator -/

namespace Cradle

variable {ι : Type} [Fintype ι] (h : T.Cradle)
include h

theorem vec (i : Fin 4) :
    (T.spot k).View
      (fun q => sVec T.b (Wedge.depth T.b T.τc (q.2 0)) i)
      (sVec T.b T.d i) := by
  simp only [sVec_pow]
  exact h.depth_watch _

variable {v : ℋ (X n → X 4 → ι → ℝ)} (hv : T.At ⊤ v s)

include hv in
/-- In a scaled wave, all terms fit R² (sVec factor for every derivative). -/
theorem apply_scaled {A : ℋ (Plot n → ShellOp ι)}
    (ha : (T.spot ⊤).View A 1) :
    (T.spot ⊤).View
      (fun q => (A q).apply (sVec T.b (Wedge.depth T.b T.τc (q.2 0)))
        (v q.1 ∘ T.map) q.2) (s * T.R^2) := by
  unfold ShellOp.apply
  refine Sym.add (Sym.sum _ fun i _ => Sym.sum _ fun j _ => ?_)
    (Sym.pi fun l => Sym.add (Sym.sum _ fun i _ => Sym.sum _ fun j _ => ?_)
      (Sym.sum _ fun j _ => ?_))
  · have hp := ((h.vec i).mul (h.vec j)).mul ((ha.fst.apply i).apply j)
    apply (hp.smul (hv.com_jet [i, j] le_top)).mono
    simpa [sq, mul_assoc, mul_comm, mul_left_comm] using! ((h.cap i).mul (h.cap j)).mul_left s
  · have hl := (((ha.snd.apply (some i)).apply l).apply j).mul (h.vec i)
    apply (hl.mul ((hv.com_jet [i] le_top).apply j)).mono
    simpa [sq, mul_assoc, mul_comm, mul_left_comm] using! ((h.cap i).mul h.reg).mul_left s
  · apply ((((ha.snd.apply none).apply l).apply j).mul (hv.apply j)).mono
    simpa using! (h.reg.pow 2).mul_left s

variable [DecidableEq ι]
  {m m₀ : ℋ (X n → GField)}
  {L : ℋ (X n → LinearEq ι)} {A : ℋ (X n → ℝ → Coeff ι)}

theorem scaled (hw : T.WaveInput m m₀ L A) :
    (T.spot ⊤).View (fun q => scaledOp T.b T.τc (L q.1) q.2) 1 := by
  have hl : T.FieldSym (fun p x => (L p (T.map x)).low) 1 := by
    have hg : T.G.Dom T.gain 1 := by
      have hh : 0 ≤ shellGain T.b := by unfold shellGain; linarith only [h.toOk.base_pos]
      simpa using! h.d_anti hh
    exact ((hw.error.mono hg).add (hw.low.field h.toOk)).congr
      (Ev.all (Eventually.of_forall fun _ => (sub_add_cancel ..).symm))
  exact ((hw.metric.pass h.toOk).scaledOp h.toOk hw.principal Dom.refl hl).lower
    (show ⊤ ≤ T.k from h.high.ge)

include hv in
/-- Combine with scaled coefficient bounds from WaveInput; unscale (loss d⁻¹). -/
theorem op_bound (hw : T.WaveInput m m₀ L A) :
    T.At ⊤ (fun p x => Desk.op (L p x) (v p) x) (s * T.R^2 / T.d) := by
  have hh := (h.depth_watch (-1)).smul (h.apply_scaled hv (h.scaled hw))
  simp only [Real.rpow_neg_one, ← div_eq_inv_mul] at hh
  apply hh.congr
  evt [ev_slice hv.aligned' 2 le_top, T.map_lim] with a c
  refine (c.eventually a).mono fun q hq => ?_
  have he := scaledOp_apply T.b T.τc (L q.1) (u := v q.1) (x := q.2) hq
  exact ((congrArg (_ • ·) he).trans (inv_smul_smul₀ (depth_pos ..).ne' _)).symm

end Cradle

namespace Cribs
variable (h : T.Cribs D B) (hT : T.Cradle) (hg : T.Shifts ⊤ (g-B) (T.d^2))
include h hT hg

theorem linF' {s : ℋ ℝ} {u : ℋ (X n → TenF)} (hu : T.At ⊤ u s) :
    T.At ⊤ (fun p ↦ (D p).linF (g p) (u p)) (s * T.R^2 / T.d) :=
  (hT.op_bound hu (h.eWave' hT hg)).congr
    ((h.actual hT hg).linF_op (hT.shifts' (k := ⊤) hu).jet.reg)

theorem cF' {s : ℋ ℝ} {u : ℋ (X n → VecF)} (hu : T.At ⊤ u s) :
    T.At ⊤ (fun p ↦ (D p).cF (g p) (u p)) (s * T.R^2 / T.d) :=
  (hT.op_bound hu (h.cWave' hT hg)).congr
    ((h.actual hT hg).cF_op (hT.shifts' (k := ⊤) hu).jet.reg)

end Cribs

/-! ### The conductor read at a desk -/

/-- Conductor using Desk slots, metric back in Eulerian variables.
By construction its aligned coefficients are exactly those in the desk. -/
def wand {c : Source.Config} (b : Rates) (d : Desk c) (g : TenF) : Source.Conductor c :=
  ⟨d.f, g ∘ d.psi, b, d.slots, fun _ => 1⟩

theorem play_wand {c : Source.Config} {b : Rates} {d : Desk c} {g : TenF} {t : ℝ}
    (hb : Source.Good c b)
    (he : d.ExactAt g b t)
    (ha : d.Aligned (X.cons t focus))
    (ht : Temporal (unpack (g (X.cons t focus))))
    (hs : CAt (c.arity+1) d.pose t)
    (hg : CAt (c.arity+1) g (X.cons t focus))
    (hf : CAt (c.arity+1) d.data (X.cons t focus)) :
    (wand b d g).Plays t := by
  refine Source.Conductor.plays_unit ⟨hb, ha.valid, ?_, ?_, ?_⟩ he.slots he.scale
  · change Temporal (unpack (g (d.psi (d.phi (X.cons t focus)))))
    rwa [ha.cancel]
  · rw [← ha.cancel] at hg
    exact hg.comp _ (Source.unchart_reg hs ha.valid)
  · rw [← ha.cancel] at hf
    apply (hf.comp _ (Source.unchart_reg hs ha.valid)).congr_of_eventuallyEq
    have hc : ContinuousAt (fun x => d.pose (x 0)) (d.phi (X.cons t focus)) :=
      hs.continuousAt.comp (x := d.phi (X.cons t focus))
        (f := fun x : X 4 => x 0) (continuous_apply 0).continuousAt
    filter_upwards [hc.eventually ha.valid.eventually] with x hv
    exact congrArg d.f.data (Source.chart_unchart hv).symm

namespace Cribs

variable (h : T.Cribs D B) (hT : T.Cradle)
include h hT

/-- Set up the cusp cancellation theorem: conductor law with regularity,
from probe estimates and slot exactness at axis. Here `Matches` trivially. -/
theorem wand_germ :
    Ev (∀ᶠ q : X n × ℝ in 𝓝 (T.p, T.x 0),
      (wand T.b (D q.1) (B q.1)).Plays q.2 ∧
      (wand T.b (D q.1) (B q.1)).Matches ((D q.1).eWave (B q.1)) q.2) := by
  let l := T.c.arity+1
  have ha := h.ready hT T.on_root.probe
  have hb := ev_slice (f := B) ha.metric.val.view.uc l le_top
  have hf := ev_slice (f := fun p => (D p).data) ha.settings.view.uc l le_top
  have hs := (h.slots.sym [] (Nat.zero_le _)).uc l le_top
  evt [h.germ, spine (h.hall hT T.on_root).germ, spine hb, spine hf, hs] with e a b f s
  change CAt l (fun q => (D q.1).slots q.2) (T.p, T.x 0) at s
  filter_upwards [e, a, b, f, s.ev_nat] with q eq aq bq fq sq
  have hh : CAt l (D q.1).pose q.2 :=
    sq.fst.fst.comp (f := fun y => (q.1, y)) q.2 (contDiffAt_const.prodMk contDiffAt_id)
  simp only [l, Nat.cast_add, Nat.cast_one] at hh bq fq
  exact ⟨play_wand hT.rates eq aq.1 aq.2 hh bq fq, rfl⟩

theorem wand_metric :
    Ev (∀ᶠ q : X n × ℝ in 𝓝 (T.p, T.x 0),
      (wand T.b (D q.1) (B q.1)).metric q.2 = B q.1 (X.cons q.2 focus)) :=
  (spine (h.hall hT T.on_root).germ).mono fun e => e.mono fun _ a => congrArg _ a.1.cancel

theorem axis_B :
    T.G.Sym ⊤ (fun q => B q.1 (X.cons q.2 focus))
      (T.p, T.x 0) (Sum.elim T.pc (fun _ => T.R)) 1 T.M.left := by
  have hr : T.Regular 2 B 1 := regStock fun _ hy => (h.ready hT hy.probe).metric
  exact hr.time.lower hT.high.ge

end Cribs

/-! ### Angular and pulse scales -/

namespace Cradle
variable (h : T.Cradle)
include h

theorem rho_lit (hx : T.Lit) :
    T.G.Dom T.d (rho T.b (X.tail (X.tail T.y - focus))) ∧
    T.G.Dom (rho T.b (X.tail (X.tail T.y - focus))) T.d := by
  have he : Ev (rho T.b (X.tail (X.tail T.y - focus)) =
      T.d * rho T.b (X.tail (X.tail T.x))) := by
    evt [T.d_pos] with hp
    rw [y, map, tail_com, add_sub_cancel_left, tail_dil]
    exact h.rates.weights.rho_adil hp.le
  constructor
  · simpa using! ((h.rates.calibrated.rho_lo hx).mul_left T.d).congr_right (he.mono Eq.symm)
  · simpa using! ((h.rates.calibrated.rho_dom
      (h.position.clm (X.tailL 2))).mul_left T.d).congr (he.mono Eq.symm)

theorem off (hx : T.Lit) : Ev (X.tail T.y ≠ focus) :=
  ((h.rho_lit hx).1.ne_of_ne (T.d_pos.mono fun hp => hp.ne')).mono fun hr he => hr (by
    rw [he, sub_self, show X.tail (0 : X 3) = 0 from rfl, rho_zero])

/-- Any relevant pulse has depth comparable to its angular ρ (support range),
and ρ comparable to test depth at Lit. -/
theorem depth_audience (hx : T.Lit) {L : ℋ ℝ} {A : ℋ (Set (X 3))}
    (hs : Source.StageScale T.G T.c T.b L A)
    (j : ℋ ℤ) (hj : Ev (j ∈ Source.audience A T.b L (T.y 0) (X.tail T.y))) :
    T.G.Dom T.d (Wedge.depth T.b (j*L) (T.y 0)) ∧
    T.G.Dom (Wedge.depth T.b (j*L) (T.y 0)) T.d :=
  ⟨(h.rho_lit hx).1.trans (hs.depth_rho hj (Ev.all rfl)).2,
   (hs.depth_rho hj (Ev.all rfl)).1.trans (h.rho_lit hx).2⟩

/-- Pulling from aligned pulse costs to comoving. For spatial
components, use size after subtracting focus, including with
derivatives at unit cost; turn into Drift and absorb R. -/
theorem pulse_fits :
    T.G.Fits ⊤ T.map T.x T.cap (Source.pulseCost T.b T.d T.R) := by
  have hp := (h.probe (k := ⊤)).fits
  apply Fits.of_scaled hp.uc
  refine Fin.cases (hp.scaled 0) (fun i => ?_)
  let a : ℋ ℝ := T.R * T.d ^ (- wt T.b i)
  have h1 : T.G.Drift ⊤ (fun y => a * (T.map y i.succ - focus i)) T.x 1 T.R := by
    apply (((Sym.const (Dom.refl (a := a))).mul (h.toOk.map_coord i)).drift).mono
    apply (Dom.refl (a := T.R)).congr
    evt [T.d_pos] with hpos
    unfold a
    rw [mul_assoc, ← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero, mul_one]
  have h2 : T.G.Drift ⊤ (fun y => a * T.map y i.succ) T.x 1 T.R := by
    simpa [mul_sub] using h1.add (Drift.const (a * focus i))
  refine ⟨h2.uc, ?_⟩
  rintro (_ | ⟨j, v⟩) hne hv hm
  · contradiction
  apply (h2.bound _ hne hv hm).trans
  simpa [mul_assoc] using (h.bound j).mul (Dom.list_prod (c := 1) v (fun i _ => h.toOk.unit_cap i))

theorem wt_margin (i : Fin 3) : T.c.α/4 ≤ wt T.b i := by
  linarith only [(h.rates.wt_range i).1, h.rates.weights.wt_mem i |>.1]

theorem pulse_U (i : Fin 4) : T.G.Dom T.R (Source.pulseCost T.b T.d T.R i) := by
  refine Fin.cases Dom.refl (fun j => ?_) i
  have h0 := (h.rates.weights.wt_mem j).1
  simpa using! (h.d_anti (neg_nonpos.mpr h0.le)).mul_left T.R

theorem pulse_coord (i : Fin 3) :
    T.G.Dom (T.d ^ (-(T.c.α/4))) (Source.pulseCost T.b T.d T.R i.succ) := by
  simpa using! h.reg.mul (h.d_anti (neg_le_neg (h.wt_margin i)))

omit h in
theorem gap : T.G.Dom (X.tail T.y - focus) (dist T.y T.root) := gap_at

theorem pulse_near : T.G.Dom (X.tail T.y - focus) (T.d ^ (T.c.α/4)) :=
  (gap (T := T)).trans (h.toOk.root_dist.trans (h.d_anti (h.wt_margin (Fin.succ 0))))

theorem cutoff : Ev (∀ᶠ x in 𝓝 T.y, Source.cut (X.tail x) = 1) := by
  let S := {x : X 3 | len (x - focus) < 1/150}
  have ho : IsOpen S :=
    isOpen_lt (continuous_len.comp (continuous_id.sub continuous_const)) continuous_const
  have hs : T.G.Safe S (X.tail T.y) := by
    refine (Safe.const (show focus ∈ S from by norm_num [S])).perturb ho ?_
    intro hn
    apply h.toOk.cold T.on_y h.cold
    exact hn.trans (by simpa [dist_eq_norm] using (gap (T := T)).norm)
  evt [hs.mem] with he
  have hc : ContinuousAt X.tail T.y := (X.tailL 3).continuous.continuousAt
  exact (hc.eventually (ho.mem_nhds he)).mono fun _ hy => Source.cut_one (le_of_lt hy)

omit h in
theorem seg {v : ℋ (X 3)} (hv : Ev (v ∈ segment ℝ focus (X.tail T.y))) :
    T.On (X.cons (T.y 0) v) := by
  evt [hv] with e
  obtain ⟨a, b, ha, hb, he, e⟩ := e
  refine ⟨a, b, ha, hb, he, ?_⟩
  funext i
  refine Fin.cases ?_ (fun j => (congrFun e j)) i
  change a * T.y 0 + b * T.y 0 = _
  rw [← add_mul, he, one_mul]
  rfl

end Cradle

variable {L : ℋ ℝ} {φ : ℋ (X n → Source.Profile)}

/-! ### Cusp energy residual -/

theorem Plays.playlist (hp : T.Plays L φ) (l : ℕ) :
    Ev (∀ᶠ p in 𝓝 T.p, Source.Playlist l (fun _ => φ p)) := by
  obtain ⟨A, s, hA⟩ := hp.range
  have hr : Ev (∀ x, CAt l (Function.uncurry φ) (T.p, x)) :=
    Ev.forall_iff.mpr fun x => (hp.sym x).uc l le_top
  evt [hr, s.tight, hA] with hx ht ha
  have he : ∀ᶠ p in 𝓝 T.p, ∀ x ∈ A, CAt l (Function.uncurry φ) (p, x) :=
    ht.compact.eventually_forall_of_forall_eventually fun x _ => (hx x).ev_nat
  filter_upwards [ha, he] with p a u
  refine ⟨by simp, fun _ =>
    ⟨ht.compact.of_isClosed_subset (isClosed_tsupport _) a, fun x e => ht.offAxis x (a e)⟩,
    fun _ x => ?_⟩
  by_cases e : x ∈ tsupport (φ p)
  · exact (u x (a e)).comp _ (contDiffAt_const.prodMk contDiffAt_id)
  exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp e)

abbrev signal (T : Shell n) (L : ℋ ℝ) (φ : ℋ (X n → Source.Profile)) :
    ℋ (X n → Source.Signal) :=
  fun p => Source.total T.c T.b L (fun _ => φ p)

/-- Bounds in *aligned* coordinates with pulse costs; converts to At. -/
abbrev Pulse (T : Shell n) (f : ℋ (X n → X 4 → E)) (s : ℋ ℝ) :=
  T.G.Sym ⊤ (Function.uncurry f) (T.p, T.y)
    (Sum.elim T.pc (Source.pulseCost T.b T.d T.R)) s T.M.left

theorem Plays.signal (hp : T.Plays L φ) (h : T.Cradle) (hx : T.Lit)
    (w : Source.Word) (hw : w.Small T.c) :
    T.Pulse (fun p => T.signal L φ p w)
      (T.R ^ T.c.W * T.d ^ Source.m T.b * T.d ^ w.gain T.b) := by
  obtain ⟨A, hs, ha⟩ := hp.range
  have hv := Source.sym_total (k := ⊤) (w := w) (v := fun _ => T.b)
    (φ := fun p _ => φ p) (p := T.p) (x := T.y) hs.level (h.off hx)
    (fun j hj => ⟨T.d_pos, h.depth_audience hx hs j hj⟩)
    (ha.mono fun e => e.mono fun _ f _ => f)
    h.reg (fun _ _ => (hp.sym _).lower le_top)
    (Ev.all (by intro; exact continuousAt_const)) (fun _ _ => Drift.const _)
  have hn : w.need T.c ≤ T.c.W := by
    unfold Source.Word.need Source.Config.moments Source.Config.W
    have := hw.2
    omega
  apply hv.mono
  refine (((dom_pow_mono h.reg hn).mul_right _).mul_right _).congr ?_
  evt [T.d_pos] with hd
  rw [Real.rpow_add hd, one_mul, mul_assoc]

theorem Plays.law (hp : T.Plays L φ) (h : T.Cradle) :
    Ev (∀ᶠ q : Plot n in 𝓝 (T.p, T.y), Source.Signal.Law T.c T.b (T.signal L φ q.1) q.2) := by
  obtain ⟨_, hs, -⟩ := hp.range
  evt [hp.playlist T.c.W, hs.pos] with e hL
  exact (continuousAt_fst.eventually e).mono fun _ v => Source.total_law h.rates hL v _

namespace Cribs

variable (h : T.Cribs D B) (hT : T.Cradle) (hx : T.Lit) (hp : T.Plays L φ)
include h hT hx hp

theorem cusp' :
    T.At ⊤ (fun p ↦ (D p).cusp (B p) T.b L (φ p))
      (T.R ^ T.c.W * T.d ^ Source.m T.b) := by
  obtain ⟨_, hs, ha⟩ := hp.range
  have hv := Source.sym_cusp_active (k := ⊤) (φ := fun p _ => φ p)
    (g := fun p t => B p (X.cons t focus)) (s := fun p => (D p).slots)
    (p := T.p) (x := T.y) hs.level (hT.off hx) (hT.depth_audience hx hs)
    T.d_pos hT.depth hT.reg h.pose.liftFromOrdinary
    (h.temporal _ T.on_root).liftFromOrdinary
    (h.axis_B hT) (h.slots.sym [] (Nat.zero_le _))
    (ha.mono fun e => e.mono fun _ f _ => f)
    (fun _ _ => (hp.sym _).lower le_top)
  simpa only [one_mul] using! sym_param T.map hv hT.pulse_fits

/-- Gain via Quiet: plug in conductor law and total signal law; Desk gives the
regular bounds across the chord. Still aligned, under pulse costs. -/
theorem hush :
    T.Pulse (fun p =>
      Source.op ((D p).eWave (B p)) ((wand T.b (D p) (B p)).emit (T.signal L φ p)))
      (1 * (T.R ^ T.c.W * T.d ^ Source.m T.b) * T.R ^ (T.c.D+3) *
        T.d ^ (T.c.α * T.c.D / 20)) := by
  refine Source.sym_quiet (r := fun p => wand T.b (D p) (B p))
    (A := fun p => (D p).eWave (B p)) (f := T.signal L φ)
    (x := T.y) (p := T.p) (h.wand_germ hT) (hp.law hT)
    T.d_pos hT.depth hT.reg hT.pulse_U hT.pulse_coord hT.pulse_near
    h.pose.liftFromOrdinary ?_ (Sym.fixed T.b) ((h.slots.sym [] (Nat.zero_le _)).lower le_top)
    ?_ (Sym.fixed 1) ?_ (hp.signal hT hx)
  · exact (h.temporal _ T.on_root).liftFromOrdinary.congr
      ((h.wand_metric hT).mono fun e => e.self_of_nhds.symm)
  · exact ((h.axis_B hT).congr (h.wand_metric hT)).lower le_top
  · intro y hy
    exact (h.ready hT (Cradle.seg hy).probe).eWave.view.lower le_top

omit hx hp in
theorem cusp_emit :
    Ev (∀ᶠ q : Plot n in 𝓝 (T.p, T.y),
      (D q.1).cusp (B q.1) T.b L (φ q.1) q.2 =
      (wand T.b (D q.1) (B q.1)).emit (T.signal L φ q.1) q.2) := by
  evt [h.wand_metric hT, hT.cutoff] with e c
  have hc : ContinuousAt (fun q : Plot n => (q.1, q.2 0)) (T.p, T.y) :=
    continuousAt_fst.prodMk ((continuous_apply (0 : Fin 4)).continuousAt.comp continuousAt_snd)
  filter_upwards [hc.eventually e, continuousAt_snd.eventually c] with q eq cq
  rw [Desk.cusp, Source.cusp, Source.Conductor.emit, eq, cq]
  rfl

/-- To use the Quiet gain: identify cusp on B with the conductor's uncut
emission; identify linearization with aligned wave. -/
theorem hush_op :
    Ev (∀ᶠ q : Plot n in 𝓝 (T.p, T.y),
      (D q.1).linF (B q.1) ((D q.1).cusp (B q.1) T.b L (φ q.1)) q.2 =
      Source.op ((D q.1).eWave (B q.1))
        ((wand T.b (D q.1) (B q.1)).emit (T.signal L φ q.1)) q.2) := by
  have hu := ev_slice (h.cusp' hT hx hp).aligned' 2 le_top
  evt [hu, (h.hall hT T.on_y).germ, h.cusp_emit hT (L := L) (φ := φ)] with u g e
  filter_upwards [u, g, e.eventually_nhds] with q uq gq eq
  have hi := (continuousAt_const.prodMk continuousAt_id).eventually eq
  exact (gq.1.linF gq.2 uq).trans (Coeff.lhs_congr _ hi)

theorem quiet' :
    T.At ⊤ (fun p ↦ (D p).linF (B p) ((D p).cusp (B p) T.b L (φ p)))
      (T.R ^ (2*T.c.W) * T.d ^ (Source.m T.b + T.c.α * T.c.D / 20)) := by
  have he := (h.hush hT hx hp).congr (h.hush_op hT hx hp)
  apply (sym_param T.map he hT.pulse_fits).mono
  have hn : T.c.W + (T.c.D+3) ≤ 2*T.c.W := by
    have := hT.rates.deep
    have := hT.rates.many
    unfold Source.Config.W
    omega
  apply ((dom_pow_mono hT.reg hn).mul_right _).congr
  evt [T.d_pos] with hd
  rw [pow_add, Real.rpow_add hd, one_mul]
  ac_rfl

end Cribs

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell
