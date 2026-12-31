module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Coal.ThirdPacketBurstStep
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Coal.ThirdPacketBurstStrikeData
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.InjOne
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstListenAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Stitch.Put
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelRolling
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom

/-!
# The solo comparison

Here 'solo' means without the direct reply to a CP input. There is
still a scalar variation of the nominal message. Comparing the
nominal pulse under variation uses the slot weight to normalize, with
the LF metric variation taken from recent samples. Crucially, we use exact agreements
on read samples, not approximation of the variation across a cusp.

First, variation samples ⇒ accuracy of the low reading ⇒ comparison
at the linearized step, as required for `Known` (see `Step`).

Then mark the frame for the launch comparison. The frame data, the
beam on the moving launch slice, and its leading profile, are posed
smoothly through the plot giving the required variations. We calculate
their normalized velocities (`Moves`), keeping track of advection of
the *whole* beam. Finally transfer these estimates to the low launch
data via accurate comparisons of the leading matrix and its motion.

Thus `Printed`, ready for cancellation via `Seal`.

Key names:
* `hop` = plot step for linear comparison; `hear` = normalized
  low signal. `ebb` is the actual metric variation of the stage;
  `petal` and `blip` are normalized beam and flash variations.
  `Pool` is where we need the reading.
* `seat` = stage slots at launch, `nudge` = velocity.
  `kick` = velocity of a point moving with the stage chart.
* `swell` = leading matrix for the stage (on the launch slice);
  `pane` and `strikePane` are its plot-center value and velocity.
  `lens` compares them to the LF matrices. `haze` is the small
  gap between beam and leading formula.
* Culminates in `recording`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Coal

set_option autoImplicit false
noncomputable section
open scoped Dominance EvRW Price
open Packet ER Function Filter Topology Gauge Fifth Line
open Cyl (focus)
open scoped Accelerate FastAdditive FastComplex

section
variable [Epoch]

/-- Hypotheses for solo comparison on one birth. -/
public structure Solo (γ R : ℋ ℝ) (j : Fin 2) (u : ℋ XState)
    (i : ℋ BID) (s : ℋ Coal) (c : ℋ ℝ) : Prop
    extends Fuel γ R i s, Match γ ⟨0, 0⟩ u j i s c where
  scale : Ev (∀ q, s.msg q = (1 + q j * c) • letter i)
  dry : Ev (s.extra = 0)

section
variable [Cur]

/-- Strip off the direct CP reply. -/
@[expose] public def solo (s : Coal) (j : Fin 2) (i : BID) (c : ℝ) : Coal :=
  { s with msg := fun q => (1 + q j * c) • letter i, extra := 0 }

/-- Slot normalizer. -/
@[expose] public def W (γ : ℝ) (i : BID) := (weight γ i)⁻¹

def hop (γ : ℝ) (i : BID) := tiny * W γ i

/-- Normalized LF. -/
def hear (γ : ℝ) (i : BID) (u : XState) := W γ i • listen u

/-- Normalized variation of the beam. -/
def petal (s : Coal) (j : Fin 2) (γ : ℝ) (i : BID) : CLight :=
  W γ i • slice [j] (s.flame i)

/-- Normalized variation of the flash; varied at a fixed point, then comoving. -/
def blip (s : Coal) (j : Fin 2) (γ : ℝ) (i : BID) : CLight :=
  W γ i • (slice [j] (s.flash i) ∘ front i)

/-- Eulerian g variation. -/
def ebb (s : Coal) (j : Fin 2) : TenF :=
  slice [j] (fun q => (s.stage q).g)

end
end

variable [Epoch] {γ R : ℋ ℝ} {j : Fin 2} {u : ℋ XState} {i : ℋ BID} {s : ℋ Coal}
  {c t : ℋ ℝ} {x : ℋ (X 4)}

variable [Ladder] [Loom]

/-- Obtain the solo hypotheses from the data of a matching plot. -/
public theorem Match.solo {r : ℋ Reply} (m : Match γ r u j i s c) (h : Fuel γ R i s) :
    Solo γ R j u i (s.solo j i c) c := by
  refine ⟨⟨⟨?_, h.lit, ?_, h.dry.extra⟩, h.born, h.weight⟩,
    ⟨m.scalar, ?_, m.sample, m.aux, m.memory⟩, Ev.all (fun _ => rfl), Ev.all rfl⟩
  · evt [h.anchor] with e
    simp [Coal.solo, e.1]
  · have p := Loom.shelf.put h.born
    refine ⟨?_, Pi.single j (c • letter i), ?_, fun k => ?_⟩
    · simpa [Coal.solo] using p
    · evt []; intro q
      simp [Coal.solo, Pi.single_apply, smul_ite, add_smul, mul_smul]
    · by_cases hk : k = j
      · simpa [hk] using p.scale_real m.scalar
      · simp only [Pi.single_eq_of_ne hk]
        exact .nil
  · evt []; intro z
    simp [Coal.solo, add_smul, mul_smul]

/-! ## Prices and read applicability -/

open Set

/-- Time near the comparison segment. -/
def Bell (i : ℋ BID) (t : ℋ ℝ) :=
  ∃ τ : ℋ ℝ, Ev (τ ∈ seg (birth i)) ∧ Ev (|t - τ| ≤ 5)

omit [Ladder] [Loom] in
theorem bell (ht : Ev (t ∈ seg (birth i))) : Bell i t :=
  ⟨t, ht, Ev.all (by norm_num)⟩

theorem Bell.flight (h : Bell i t) (hi : Born i) :
    Ev (t ∈ interior (birth i).flight) := by
  obtain ⟨τ, h, e⟩ := h
  evt [h, e, (Loom.roster.timed hi).time] with h e lag
  unfold Birth.flight
  rw [interior_Icc]
  unfold seg Birth.slot at h
  constructor <;> price only [lag.1, h, e]

omit [Ladder] [Loom] in
theorem Bell.roof (h : Bell i t) (hg : Weight γ) :
    K.g.Dom (Coal.roof γ i t) (charge γ (birth i).slot) := by
  obtain ⟨τ, h, e⟩ := h
  apply charge_le hg (C := 8)
  evt [h, e]
  unfold seg at h
  price only [h, e]

omit [Loom] in
theorem W_slot : K.Bd z (W γ i * charge γ (birth i).slot) := by
  unfold W weight charge
  dominance only

omit [Loom] in
theorem Bell.small (h : Bell i t) (hg : Weight γ) :
    K.Bd z (W γ i * Coal.roof γ i t) := by
  dominance only [W_slot (i := i) (γ := γ), h.roof hg]

theorem early_seg (hi : Born i) : Ev ((birth i).early ∈ seg (birth i)) := by
  evt [(Loom.roster.timed hi).time] with h
  unfold seg Birth.slot
  price only [h.1]

/-- In the reading region, relative to a time in the comparison segment. -/
structure Pool (i : ℋ BID) (x : ℋ (X 4)) : Prop where
  tail : K.Bd (-2 * z) (X.tail (chartInv x) - focus)
  time : ∃ t : ℋ ℝ, Ev (t ∈ seg (birth i)) ∧ Ev (|x 0 - t| ≤ 1)

namespace Pool
omit [Ladder] [Loom]

theorem wick (h : Pool i x) : Wick (X.tail (chartInv x)) := by
  unfold Wick
  have hz : 0 < z := Epoch.tiny_pos _
  dominance only [h.tail, hz]

theorem bell (h : Pool i x) : Bell i (x 0) := by
  obtain ⟨t, ht, e⟩ := h.time
  exact ⟨t, ht, e.mono fun a => a.trans (by norm_num)⟩

theorem zone (h : Pool i x) : Ev (x ∈ readZone) :=
  h.tail _ (by price only [show 0 < z from Epoch.tiny_pos _])

theorem project {a : ℝ} (ha : a < 0)
    (hx : K.Bd a (chartInv x - X.cons t focus)) :
    K.Bd a (X.tail (chartInv x) - focus) ∧ Ev (|x 0 - t| ≤ 1) := by
  constructor
  · apply Scale.bd_iff_dom.mpr
    refine Dom.pi fun j => ?_
    have := hx.dom.clm (.proj j.succ)
    simpa only [ContinuousLinearMap.proj_apply, Pi.sub_apply, X.cons_succ] using! this
  · have time : K.Bd a (x 0 - t) := Scale.bd_iff_dom.mpr (hx.dom.clm (.proj 0))
    simpa using time 0 ha

/-- For recent sample locations. -/
theorem recent (h : Pool i x) {y : ℋ (X 4)}
    (hy : K.Bd (-z) (chartInv y - X.cons (x 0) focus)) :
    Wick (X.tail (chartInv y)) ∧ Bell i (y 0) := by
  have hz : 0 < z := Epoch.tiny_pos _
  obtain ⟨tail, e⟩ := project (by price only [hz]) hy
  obtain ⟨t, ht, r⟩ := h.time
  refine ⟨?_, t, ht, ?_⟩
  · unfold Wick; dominance only [tail, hz]
  · evt [r, e]; price only [r, e]

end Pool

theorem chart_back : Ev (∀ x, chartInv (chart x) = x ∧ chart (chartInv x) = x) :=
  hearth_world.mono fun h _ =>
    ⟨Source.unchart_chart (h _).1, Source.chart_unchart (h _).1⟩

theorem to_pool (ht : Ev (t ∈ seg (birth i)))
    (hx : K.Bd (-0.8 * l) (x - X.cons t focus)) : Pool i (chart x) := by
  have e : Ev (chartInv (chart x) = x) := chart_back.mono fun h => (h x).1
  obtain ⟨a, b⟩ := Pool.project (t := t) (x := chart x)
    (show -0.8 * l < 0 by price only) (by evrw [e]; exact hx)
  exact ⟨by dominance only [a], t, ht, b⟩

theorem Bay.pool (hx : Bay x) (ht : Ev (x 0 ∈ seg (birth i))) : Pool i (chart x) := by
  refine ⟨?_, x 0, ht, ?_⟩
  · have e : Ev (chartInv (chart x) = x) := chart_back.mono fun h => (h x).1
    evrw [e]
    unfold Bay at hx
    dominance only [hx]
  · change Ev (|x 0 - x 0| ≤ 1)
    evt []; simp

namespace Solo

/-! ## Reading the signal -/

section
omit [Ladder] [Loom]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℋ (X 2 → X 4 → E)} {p : ℋ ℝ} (j : Fin 2)
  (hf : StableAttractors.Wedge.Supplied K.g chips f 0 x (fun _ => p) R ⊤)
include hf

theorem warm :
    K.g.Sym ⊤ (uncurry f) (0, x) (Sum.elim (fun _ => p) (fun _ => R)) 1 :=
  hf.sym [] (by simp)

omit hf [Epoch] in
theorem slice_high
    (h : K.g.Sym ⊤ (uncurry f) (0, x) (Sum.elim (fun _ => p) (fun _ => R)) 1) :
    K.g.Sym ⊤ (slice [j] f) x (fun _ => R) p := by
  have d := h.pd (.inl j) (l := ⊤) le_top
  refine ((d.comp (x := x) ((Fits.const 0).prodMk Fits.id)).mono
    (by change K.g.Dom (1 * p) p; dominance only)).congr ?_
  evt [h.uc 1 le_top] with u
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually u.ev_nat]
    with y hy using (pd_inl j hy.diff1).symm

theorem slice_low : K.g.Sym chips (slice [j] f) x 1 p := by
  refine Sym.of_one_cost ((slice_high j (warm hf)).uc.lower le_top) (fun w hw _ => ?_)
  have hw' : w.length ≤ chips := by exact_mod_cast hw
  have h : K.g.Sym ⊤ (uncurry fun q => pds w (f q)) (0, x)
      (Sum.elim (fun _ => p) (fun _ => R)) 1 := hf.sym w hw'
  refine ((plot_pd h.drift j).trans ?_).congr ?_
  · change K.g.Dom (1 * p) p
    dominance only
  · exact ((warm hf).uc (1 + w.length) le_top).mono fun c => (pds_mixed c [j] w le_rfl).symm

end

omit [Epoch] [Ladder] [Loom] in
theorem on_scalar {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X 2 → E} {a b : E} (hf : DifferentiableAt ℝ f 0)
    (he : ∀ z, f (Pi.single j z) = a + z • b) :
    pd j f 0 = b := by
  refine (on_line hf j).unique ?_
  simp_rw [he]
  simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const b).const_add a)

variable (h : Solo γ R j u i s c)

/-- Primed at x: cheap low derivatives for metric variation, all derivatives
at cost `K^z` for auxiliary variation. Also true at stencil points. -/
structure Primed (_ : Solo γ R j u i s c) (x : ℋ (X 4)) : Prop where
  flight : Ev (x 0 ∈ interior (birth i).flight)
  g : UCAt ⊤ (uncurry fun q => (s.stage q).g) (0, x)
  a : UCAt ⊤ (uncurry fun q => (s.stage q).fr.a) (0, x)
  g_var : K.g.Sym (root / 5 : ℕ) (s.ebb j) x 1 (charge γ (birth i).slot)
  a_var : K.g.Sym ⊤ (slice [j] (fun q => (s.stage q).fr.a)) x
    (fun _ => K.val ^ z) (charge γ (birth i).slot)

theorem primed (w : Wick (X.tail (chartInv x))) (t : Bell i (x 0)) : h.Primed x := by
  have loc := t.flight h.born
  have lit := h.pulse.lit (loc.mono fun m => .inr (interior_subset m))
  have spot := (Loom.kiln.hot lit).spot (x := chartInv x) (.all rfl) w
  have home : Ev ((s.stage 0).chart (chartInv x) = x) := by
    evt [h.anchor, chart_back] with e back
    rw [e.1]
    exact (back x).2
  have g := spot.g
  have d := spot.data
  evrw [home] at g
  evrw [home] at d
  have a : K.g.Sym ⊤ (uncurry fun q => (s.stage q).fr.a) (0, x)
      (Sum.elim (fun _ => roof γ i (x 0)) (fun _ => R)) 1 :=
    Sym.pi fun k => (warm d).clm (.proj (IdD.a k))
  refine ⟨loc, (warm g).uc, a.uc, ((slice_low j g).lower ?_).mono (t.roof h.weight),
    ((slice_high j a).cost ?_).mono (t.roof h.weight)⟩
  · exact_mod_cast show root / 5 ≤ chips by unfold chips; omega
  · exact fun _ => (meter lit.rate).2.trans (by unfold spokes; dominance only)

namespace Primed
omit [Ladder] [Loom]
variable {h} (p : h.Primed x)
include p

theorem a_match :
    Ev (slice [j] (fun q => (s.stage q).fr.a) =ᶠ[𝓝 x] scaleAux u.M) := by
  evt [p.flight, h.aux, p.a 1 le_top] with fx aux d
  have time := continuous_apply (0 : Fin 4) (A := fun _ => ℝ)
  filter_upwards [time.continuousAt.eventually (mem_interior_iff_mem_nhds.mp fx),
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually d.ev_nat] with y fy dy
  exact on_scalar (diff_left dy.diff1) (fun z => (aux z y fy).1)

theorem stamp_a (n : Adjacent x) :
    Ev (stamp j (hop γ i) (fun q => (s.stage q).fr.a) =ᶠ[𝓝 x]
      (frozen (tiny • hear γ i u)).a) := by
  evt [n.a, p.a_match, h.anchor] with a m e
  filter_upwards [a, m] with y a m
  change (s.stage 0).fr.a y + (tiny * W γ i) • slice [j] _ y =
    frozenStar.a y + tiny • W γ i • scaleAux u.M y
  rw [e.1, m, a, mul_smul]

end Primed

theorem pool (hx : Pool i x) : h.Primed x := h.primed hx.wick hx.bell

variable [IsEar]
include h

/-- Use exact agreement on samples. Thus the reading only makes a
small error in low jets, by regularity of the variation. -/
theorem reading (hx : Pool i x) :
    K.g.Sym ⊤ (packetRead u.h) x (fun _ => K.val ^ z) (charge γ (birth i).slot) ∧
    K.g.Sym (cfg.N + 5 : ℕ) (packetRead u.h - s.ebb j) x 1
      (charge γ (birth i).slot * K.val ^ (-10 : ℝ)) := by
  refine packetRead_cmp hx.zone (.all rfl) ?_ ?_
  · evt [h.sample, (h.pool hx).flight] with sample fx
    exact sample _ (interior_subset fx)
  · intro y hy
    obtain ⟨w, t⟩ := hx.recent hy
    exact (h.primed w t).g_var

theorem signal (hx : Pool i x) :
    K.Sym z nine (hear γ i u) x := by
  have p := h.pool hx
  have a := p.a_var.congr (p.a_match.mono fun e => e.symm)
  have m := (h.reading hx).1.prodMk (a.prodMk (Sym.zero (F := Ten ℝ)))
  exact ((Sym.const (Dom.refl (a := W γ i))).smul m).mono
    (by dominance only [W_slot (γ := γ) (i := i)])

theorem at_read (hx : Pool i x) :
    K.Bd (-1) ((hear γ i u x).1 - W γ i • s.ebb j x) := by
  apply Scale.bd_iff_dom.mpr
  refine (((Dom.refl (a := W γ i)).smul (h.reading hx).2.val).trans ?_).congr ?_
  · dominance only [W_slot (γ := γ) (i := i)]
  · evt []
    exact smul_sub _ _ _

/-! ## Comparison on the segment -/

/-- Comparison with the stepped LF jet. Split discrepancy into
the nominal one (`gap`) and the plot step × variation reading error. -/
theorem metric_cmp (hx : Pool i x) (n : Adjacent x) (w : List (Fin 4)) (hw : w.length ≤ 2) :
    K.Bd (-2 * (b / 2 + 1)) (pds w (metric (tiny • hear γ i u)) x -
      stamp j (hop γ i) (fun q => pds w (s.stage q).g) x) := by
  obtain ⟨hi, lo⟩ := h.reading hx
  have uc := (h.pool hx).g
  have m : Ev (metric (tiny • hear γ i u) = g0 + hop γ i • packetRead u.h) := by
    evt []
    rw [hop, mul_smul]
    rfl
  apply Scale.bd_iff_dom.mpr
  have err := (Dom.refl (a := hop γ i)).smul
    (lo.bound_one w (by exact_mod_cast show w.length ≤ cfg.N + 5 by omega))
  refine (((n.gap w hw).dom.trans (by dominance only)).add (err.trans ?_)).congr ?_
  · unfold hop tiny
    dominance! only [W_slot (γ := γ) (i := i)]
  · evt [m, h.anchor, n.low w.length (by exact_mod_cast hw), hi.uc w.length le_top,
      uc (1 + w.length) le_top] with m e g f d
    have db : CAt w.length (s.ebb j) x := d.sliceL [j] (by simp [add_comm])
    let M := hop γ i • ContinuousLinearMap.id ℝ (Ten ℝ)
    have add : pds w (metric (tiny • hear γ i u)) x =
        pds w g0 x + hop γ i • pds w (packetRead u.h) x := by
      rw [m]
      exact (pds_add w g (f.clm M)).trans
        (congrArg (_ + ·) (pds_clm M w f))
    have mix : pds w (s.ebb j) x =
        pd j (fun q => pds w (s.stage q).g x) 0 := pds_mixed d [j] w le_rfl
    rw [add, show pds w (packetRead u.h - s.ebb j) x =
      pds w (packetRead u.h) x - pds w (s.ebb j) x from pds_sub w f db,
      mix, smul_sub, ← e.1, stamp, step]
    abel

theorem matched (hx : Pool i x) (n : Adjacent x) :
    Matched s j (hop γ i) (b / 2 + 1) (tiny • hear γ i u) x := by
  have p := h.pool hx
  refine ⟨h.metric_cmp hx n, ?_, ?_⟩
  · intro w
    evt [stamp_pds p.a j (hop γ i) w, p.stamp_a n] with e g
    rw [← e, pds_congr w g]
  · evt [h.aux, p.flight, n.f, n.lam] with aux fx f l
    intro z
    rw [(aux z x (interior_subset fx)).2.1, (aux z x (interior_subset fx)).2.2]
    constructor
    · change hearth.fr.f x = frozenStar.f x + tiny • W γ i • (0 : Ten ℝ)
      rw [f, smul_zero, smul_zero, add_zero]
    · exact l

variable [Coast]

theorem known :
    Known (birth i) (tiny • hear γ i u)
      (baseBeam i + tiny • s.petal j γ i)
      (spark i + tiny • s.blip j γ i) (-b - 10 * p) := by
  -- Allocate rate e=b/2+1 so quadratic errors beat the actual step scale.
  refine h.toFuel.known (j := j) (e := b / 2 + 1) (r := hop γ i) h.dry (by price only) ?_ ?_ ?_
  · evt [h.anchor] with a
    funext x
    have b0 : s.flame i 0 = baseBeam i := by unfold flame; rw [a.1, a.2]; rfl
    simp only [petal, stamp, step, hop, mul_smul, b0]
    rfl
  · evt [h.anchor, h.dry] with a dr
    funext x
    have b0 : s.flash i 0 (front i x) = spark i x := by
      unfold flash
      rw [a.1, a.2, dr]
      rfl
    simp only [blip, comp_apply, stamp, step, hop, mul_smul, b0]
    rfl
  · intro t ht y hy
    let d := h.toFuel.hour ht
    have m := d.about hy
    refine ⟨hy, by price only, by price only, ?_, ?_⟩
    · unfold hop tiny
      dominance only [(bell ht).small h.weight]
    · exact h.matched (m.bay.pool ht) (Coast.near m.bay)

omit [IsEar] [Coast] in
theorem on_board :
    OnBoard (birth i) (s.petal j γ i) (5 * p) := by
  intro t ht
  let d := h.toFuel.hour ht
  refine (Roll.smul (d.flame_pitch.sampled [j]) d.shape
    (Sym.const (Dom.refl (a := W γ i)))).mono ?_
  simp only [List.length_singleton, pow_one, Hour.fee]
  dominance only [(bell ht).small h.weight]

end Solo

/-! ## Marking the frame -/

namespace Solo
open scoped VDom

open Line.Face
open scoped Matrix.Norms.Elementwise

-- Use the hypothesis as index for dot navigation and to infer
-- which plot, birth, state etc. at once.

def seat (i : ℋ BID) : ℋ Slots := hearth.slots (birth i).early

/-- Normalized plot direction (so velocities are W × plot derivatives). -/
def impulse (_ : Solo γ R j u i s c) : ℋ (X 2) := W γ i • axis _ j

/-- Slot velocity. -/
def nudge (_ : Solo γ R j u i s c) : ℋ Slots :=
  W γ i • pd j (fun q => (s.stage q).slots (birth i).early) 0

/-- Total rescaling velocity (amplitude and letter together). -/
def boost (_ : Solo γ R j u i s c) : ℋ ℝ :=
  W γ i • (c + pd j (fun q => (s.stage q).amp (birth i).early) 0)

/-- Normalized frame readout. -/
def tag (_ : Solo γ R j u i s c) : ℋ FVec :=
  W γ i • u.F i.1

section
omit [Ladder] [Loom]

theorem motion_scale {S : Slots} (h : S.Valid) (d : Slots) (a r : ℝ) :
    motion S (r • d) (r • a) = r • motion S d a := by
  unfold motion
  simp only [Prod.smul_fst]
  rw [← Source.Frame.Valid.frameIso_apply h, ← Source.Frame.Valid.frameIso_apply h,
    map_smul]
  funext k; cases k <;> rfl

theorem motion_bd {S d : ℋ Slots} (hs : K.g.Safe {s | s.Valid} S)
    (hd : K.g.Safe univ d) {a : ℋ ℝ} (ha : K.g.Safe univ a) :
    K.g.Dom (motion S d a) 1 := by
  apply (hs.prod (hd.prod ha)).dom_of_continuousOn (f := fun p => motion p.1 p.2.1 p.2.2)
  intro x hx
  apply ContinuousAt.continuousWithinAt
  have ca : ContinuousAt (fun p : Slots × Slots × ℝ => p.1.1.action p.2.1.1) x :=
    (Source.Frame.Valid.smooth_frameAction hx.1 x.2.1.1).continuousAt.comp
      (f := fun p : Slots × Slots × ℝ => (p.1.1, p.2.1.1))
      (continuousAt_fst.fst.prodMk continuousAt_snd.fst.fst)
  rw [continuousAt_pi]
  intro k
  cases k with
  | phase k => exact (continuous_apply k.val).continuousAt.comp ca.fst
  | spin => exact ca.snd
  | scalar => exact continuousAt_snd.snd

theorem compress {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {a : ℋ E} (ha : K.Bd z a) :
    K.g.Safe univ (K.val ^ (-2 * z) • a) := by
  refine Safe.of_norm_le (Safe.const (mem_univ 1)) ?_
  have d : K.Bd (-z) (K.val ^ (-2 * z) • a) := by dominance only [ha]
  simpa using d 0 (neg_neg_of_pos (Epoch.tiny_pos _))

end

variable (h : Solo γ R j u i s c)
include h

theorem launch : Hour γ R i s (birth i).early :=
  h.toFuel.hour (early_seg h.born)

theorem safe : K.g.Safe {s | s.Valid} (seat i) := by
  have d := h.launch.hot.safe.liftFromOrdinary (G := K.g)
  evrw [h.launch.light.anchor] at d
  exact d

theorem early_small :
    K.Bd z (W γ i * roof γ i (birth i).early) :=
  (bell (early_seg h.born)).small h.weight

@[elab_without_expected_type]
theorem delta {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X 2 × ℝ → E)} (hf : h.launch.clocked f 1) :
    K.Bd z (W γ i • pd j (fun q => f (q, (birth i).early)) 0) := by
  have d : K.g.Dom (pd j (fun q => f (q, (birth i).early)) 0)
      (1 * roof γ i (birth i).early) :=
    plot_pd hf.drift j
  dominance only [d, h.early_small]

theorem nudge_bd : K.Bd z h.nudge := h.delta h.launch.slot_sym

theorem boost_bd : K.Bd z h.boost := by
  have d := h.delta h.launch.hot.amp
  unfold boost
  simp only [smul_add]
  refine Scale.bd_iff_dom.mpr (Dom.add ?_ d.dom)
  dominance only [h.scalar, W_slot (γ := γ) (i := i)]

theorem tag_cmp : K.Bd (-10 * p) (motion (seat i) h.nudge h.boost - h.tag) := by
  apply Scale.bd_iff_dom.mpr
  refine (((Dom.refl (a := W γ i)).smul h.memory).trans ?_).congr ?_
  · unfold W weight slotWeight
    dominance only
  · evt [h.safe.mem] with valid
    rw [nudge, boost, motion_scale valid, smul_sub]
    rfl

theorem tag_bd : K.Bd nine h.tag := by
  -- The motion is bounded in powers at Safe inputs; rescale to apply this.
  have m := motion_bd h.safe (compress h.nudge_bd) (compress h.boost_bd)
  have e : Ev (motion (seat i) (K.val ^ (-2 * z) • h.nudge) (K.val ^ (-2 * z) • h.boost) =
      K.val ^ (-2 * z) • motion (seat i) h.nudge h.boost) :=
    h.safe.mem.mono fun v => motion_scale v ..
  have d : K.Bd (2 * z) (motion (seat i) h.nudge h.boost) := by
    dominance only [m.congr e]
  vdom [h.tag_cmp, d]

theorem props [IsEar] : SetUp (birth i) (hear γ i u) h.tag :=
  ⟨h.tag_bd, fun {_} ht _ hx => h.signal (to_pool ht hx)⟩

/-! ## Exact velocities on the launch slice -/

section
omit h [Epoch] [Ladder] [Loom]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X 2 → E} {r : ℝ}

theorem velocity {y v : E} (m : Moves f 0 (r • axis _ j) y v) :
    r • pd j f 0 = v :=
  (map_smul (fderiv ℝ f 0) ..).symm.trans m.velocity

theorem moving (d : DifferentiableAt ℝ f 0) :
    Moves f 0 (r • axis _ j) (f 0) (r • pd j f 0) :=
  (Moves.of_diff d).change rfl (map_smul (fderiv ℝ f 0) ..)

theorem moving_slice {f : X 2 × ℝ → E} {t : ℝ} (d : CAt 1 f (0, t)) :
    Moves (fun q => f (q, t)) 0 (r • axis _ j) (f (0, t)) (r • pd j (fun q => f (q, t)) 0) :=
  moving (d.diff1.comp (0 : X 2) (f := fun q => (q, t))
    (differentiableAt_id.prodMk (differentiableAt_const t)))

end

theorem seat_motion :
    Ev (Moves (fun q => (s.stage q).slots (birth i).early) 0 h.impulse (seat i) h.nudge) := by
  evt [h.launch.slot_sym.uc 1 le_top, h.anchor] with d e
  exact (moving_slice d).change (by rw [uncurry_apply_pair, e.1]; rfl) rfl

def multiplier (_ : Solo γ R j u i s c) : ℋ (X 2 → ℝ) :=
  fun q => (s.stage q).amp (birth i).early * (1 + q j * c)

theorem scale_motion : Ev (Moves h.multiplier 0 h.impulse 1 h.boost) := by
  evt [h.launch.hot.amp.uc 1 le_top, h.anchor] with d e
  let a := fun q => (s.stage q).amp (birth i).early
  let b := fun q : X 2 => 1 + q j * c
  have db : DifferentiableAt ℝ b 0 := by unfold b; fun_prop
  have pb : pd j b 0 = c := on_scalar db (a := 1) (by intro t; simp [b])
  have ma : Moves a 0 h.impulse 1 (W γ i • pd j a 0) :=
    (moving_slice d).change (by rw [uncurry_apply_pair, e.1]; rfl) rfl
  have mb : Moves b 0 h.impulse 1 (W γ i • c) :=
    (moving db).change (by simp [b]) (by rw [pb])
  exact (ma.mul mb).change (one_mul _) (by rw [one_mul, mul_one, ← smul_add]; rfl)

section
variable [Cur]

def ladderPath (s : Coal) (i : BID) (q : X 2) (y : X 3) :=
  (s.stage q).chart (X.cons (birth i).early y)

def lock (i : BID) (y : X 3) :=
  chart (X.cons (birth i).early y)

end

omit h [Ladder] [Loom] in
theorem chart_pose (S : Stage) (t : ℝ) (y : X 3) :
    S.chart (X.cons t y) = X.cons t ((S.slots t).pose.fwd y) := by
  simp only [Stage.chart, Source.chart, X.cons_zero, X.tail_cons]

omit h [Ladder] [Loom] in
theorem lock_pose :
    Ev (lock i = fun y => X.cons (birth i).early ((seat i).pose.fwd y)) :=
  .all (funext fun _ => chart_pose hearth ..)

-- Two ways of obtaining the same kick: moving the pose and flowing along its field.

def kick (h : Solo γ R j u i s c) : ℋ (X 3 → X 4) :=
  fun y => X.cons 0 ((seat i).pose.dt h.nudge.pose y)

variable (y : ℋ (X 3))

theorem path : Ev (Moves (fun q => ladderPath s i q y) 0 h.impulse (lock i y) (h.kick y)) := by
  evt [h.safe.mem, h.seat_motion, lock_pose (i := i)] with v m e
  have df : DifferentiableAt ℝ (fun p : Source.Pose cfg => p.fwd y) (seat i).pose :=
    ((Source.Pose.Valid.smooth_fwd v y).diff le_top).comp (seat i).pose (f := fun p => (p, y))
      (differentiableAt_id.prodMk (differentiableAt_const y))
  simp only [e, ladderPath, chart_pose]
  exact (Moves.const _ _ (birth i).early).cons (m.fst.fst.trans (.of_diff df))

theorem field :
    Ev (Moves (lock i) y ((seat i).pose.field h.nudge.pose y) (lock i y) (h.kick y)) := by
  evt [h.safe.mem, lock_pose (i := i)] with v e
  have v : (seat i).pose.Valid := v
  rw [e, kick]
  refine (Moves.const _ _ _).cons ((Moves.of_diff ((v.fwd_reg y).diff le_top)).change rfl ?_)
  rw [← jac_mv, Source.Pose.field, Mat.mv_inv_mv (v.fwd_det y).ne']

/-- Eulerian variation plus advection for the normalized velocity. -/
theorem tide {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X 2 → X 4 → E)} (hf : UCAt ⊤ (uncurry f) (0, lock i y)) :
    Ev (Moves (fun q => f q (ladderPath s i q y)) 0 h.impulse (f 0 (lock i y))
      (W γ i • slice [j] f (lock i y) + fderiv ℝ (f 0) (lock i y) (h.kick y))) := by
  evt [hf 1 le_top, h.path y] with u m
  -- Send tangent vectors through the two-variable function;
  -- identify the summands using the two pure directions.
  have v (w) := Moves.of_diff (v := w) u.diff1
  have l := ((Moves.id 0 h.impulse).pair (.const _ _ _)).trans (v _)
  have r := ((Moves.const _ _ _).pair (.id _ (h.kick y))).trans (v _)
  refine (((Moves.id _ _).pair m).trans (v _)).change rfl ?_
  symm
  refine (congrArg₂ (· + ·) (velocity l) r.velocity).trans ?_
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

def glance (_ : Solo γ R j u i s c) (y : ℋ (X 3)) : ℋ (X 2 → Ten ℂ) :=
  fun q => (birth i).d (birth i).early ^ (-Source.m rates) •
    s.flame i q (ladderPath s i q y)

/-- Thus the de-advected beam variation really is the velocity at fixed aligned coordinates. -/
theorem advect (hf : UCAt ⊤ (uncurry (s.flame i)) (0, lock i y)) :
    Ev (Moves (h.glance y) 0 h.impulse (coord i (baseBeam i) y)
      (deAdvect i (seat i) h.nudge (s.petal j γ i) y)) := by
  evt [hf 1 le_top, h.field y, h.tide y hf, h.anchor] with u field path a
  have f0 : baseBeam i = s.flame i 0 := by unfold flame; rw [a.1, a.2]; rfl
  let M := (birth i).d (birth i).early ^ (-Source.m rates) •
    ContinuousLinearMap.id ℝ (Ten ℂ)
  have d : DifferentiableAt ℝ (s.flame i 0) (lock i y) := (slice_right u).diff1
  rw [deAdvect, f0]
  have m := (field.trans (.of_diff d)).map M
  rw [show coord i (s.flame i 0) = fun t => M (s.flame i 0 (lock i t)) from rfl, m.velocity]
  exact (path.map M).change rfl (M.map_add _ _)

/-! ## Leading matrix comparison -/

section
omit h [Epoch] [Ladder] [Loom]
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x y v w : ℋ E} {r : ℝ}

/-- Costs for stage vs LF quantities; one power gained for the difference. -/
structure Track (r : ℝ) (x y : ℋ E) : Prop where
  stage : K.Bd r x
  gap : K.Bd (r - 1) (y - x)

theorem Track.low (h : Track r x y) : K.Bd r y := by vdom [h.stage, h.gap]

omit [NormedSpace ℝ E] in
theorem Track.add (h : Track r x y) (k : Track r v w) : Track r (x + v) (y + w) :=
  ⟨Scale.bd_iff_dom.mpr (h.stage.dom.add k.stage.dom),
   Scale.bd_iff_dom.mpr ((h.gap.dom.add k.gap.dom).congr (.all (sub_add_sub_comm ..)))⟩

theorem Track.smul (h : Track 0 x y) {a : ℋ ℝ} (ha : K.Bd r a) :
    Track r (a • x) (a • y) := by
  refine ⟨by dominance only [ha, h.stage], ?_⟩
  simp only [← smul_sub]
  dominance only [ha, h.gap]

theorem Track.eval {A B : ℋ (E →L[ℝ] F)}
    (h : Track 0 A B) (k : Track r v w) : Track r (A v) (B w) := by
  constructor
  · exact Scale.bd_iff_dom.mpr ((h.stage.dom.eval k.stage.dom).trans (by dominance only))
  · apply Scale.bd_iff_dom.mpr
    refine Dom.congr (Dom.add ((h.gap.dom.eval k.low.dom).trans (by dominance only))
      ((h.stage.dom.eval k.gap.dom).trans (by dominance only))) ?_
    evt []; rw [sub_apply, map_sub, sub_add_sub_cancel]

variable [FiniteDimensional ℝ E] {S : Set E}
  (hx : K.g.Safe S x) (hs : IsOpen S) (hg : K.Bd (-1) (y - x)) {f : E → F}
include hx hs hg

theorem follow (hf : COn ⊤ f S) : Track 0 (f x) (f y) := by
  -- Use the smooth perturbation rule at step zero.
  have hp : Perturb 0 0 (K.val ^ (-1 / 2 : ℝ)) 1 (fun _ => x) y := by
    refine ⟨Ev.all (differentiableAt_const _), hx.dom, ?_, ?_⟩
    · simp only [zero_smul]; exact .zero
    · simp only [step_const]
      dominance only [hg]
  have k := hp.smooth hx hs hf (by dominance only)
  refine ⟨Scale.bd_iff_dom.mpr (k.val.trans (by dominance only)), ?_⟩
  have m := k.gap
  simp only [step, comp_apply, zero_smul, add_zero] at m
  dominance only [m]

theorem follow_both (hf : COn ⊤ f S) (hv : Track r v w) :
    Track 0 (f x) (f y) ∧ Track r (fderiv ℝ f x v) (fderiv ℝ f y w) := by
  have df : COn ⊤ (fderiv ℝ f) S := fun _ m => (hf _ m).fderiv_right (by simp)
  exact ⟨follow hx hs hg hf, (follow hx hs hg df).eval hv⟩

end

/-!
The screen gathers the data determining the leading panel matrix:
axis metric and slots. Need to track not only these values but also
their motion. The `target` pair is for LF, using the low reading plus
advection.
-/

abbrev Board := Ten ℝ × Slots
abbrev Window := Matrix IdS (Fin 2) ℝ

def area : Set Board := {x | Temporal (unpack x)} ×ˢ {x | x.Valid}

def glass : Board → Window := uncurry panel

def screen (_ : Solo γ R j u i s c) : ℋ (X 2 → Board) :=
  fun q => ((s.stage q).axis (birth i).early, (s.stage q).slots (birth i).early)

def origin (i : ℋ BID) : ℋ Board := (hearth.g (lock i focus), seat i)

def speed (h : Solo γ R j u i s c) : ℋ Board :=
  (W γ i • s.ebb j (lock i focus) +
    fderiv ℝ hearth.g (lock i focus) (h.kick focus), h.nudge)

def target (i : ℋ BID) : ℋ Board := (g0 (lock i focus), seat i)

def targetSpeed (h : Solo γ R j u i s c) : ℋ Board :=
  ((hear γ i u (lock i focus)).1 + fderiv ℝ g0 (lock i focus) (h.kick focus), h.nudge)

omit h [Ladder] [Loom] in
theorem area_open : IsOpen area :=
  (isOpen_iff_mem_nhds.mpr (fun _ => temporal_eventually)).prod
    (Source.Pose.isOpen_valid.preimage continuous_fst.fst)

omit h [Ladder] [Loom] in
theorem glass_sm : COn ⊤ glass area :=
  fun _ m => smooth_panel m.1 m.2

theorem axis_pool : Pool i (lock i focus) :=
  axis_bay.pool (early_seg h.born)

theorem screen_motion :
    Ev (Moves h.screen 0 h.impulse (origin i) h.speed) := by
  have d := h.tide focus (h.pool h.axis_pool).g
  evt [d, h.seat_motion, h.anchor] with d m e
  rw [e.1] at d
  exact d.pair m

theorem screen_safe : K.g.Safe area (origin i) := by
  evrw [← h.screen_motion.mono (fun m => m.value)]
  exact (h.launch.axis_safe.prod h.launch.hot.safe).liftFromOrdinary

theorem speed_bd : K.Bd z h.speed := by
  evrw [← h.screen_motion.mono (fun m => velocity m)]
  exact h.delta (h.launch.hot.axis.prodMk h.launch.slot_sym)

theorem kick_speed : K.Bd z (h.kick focus) := by
  have p := (h.launch.hot.shines (x := X.cons (birth i).early focus)
      (.all rfl) axis_bay.space).1.drift
  have d : K.g.Dom (pd j (fun q => ladderPath s i q focus) 0)
      (R⁻¹ * roof γ i (birth i).early) :=
    plot_pd p j
  evrw [← (h.path focus).mono (fun m => velocity m)]
  dominance only [d, h.early_small, h.launch.R_lo]

/-- Stage matrix including the multiplier. -/
def swell (h : Solo γ R j u i s c) : ℋ (X 2 → Window) :=
  fun q => h.multiplier q • glass (h.screen q)

def pane (i : ℋ BID) : ℋ Window := glass (origin i)

def strikePane (h : Solo γ R j u i s c) : ℋ Window :=
  fderiv ℝ glass (origin i) h.speed + h.boost • pane i

theorem pane_motion : Ev (Moves h.swell 0 h.impulse (pane i) h.strikePane) := by
  evt [h.screen_motion, h.screen_safe.mem, h.scale_motion] with m safe s
  refine (s.smul (m.trans (.of_diff ((glass_sm _ safe).diff le_top)))).change (one_smul ..) ?_
  rw [one_smul]
  rfl

omit h [Ladder] [Loom] in
theorem event : Ev ((seat i).pose.event (birth i).early = lock i focus) := by
  evt [lock_pose (i := i)] with e
  rw [e]; rfl

section
variable [Coast]

omit h [Loom] in
theorem target_gap : K.Bd (-1) (target i - origin i) := by
  have p : Adjacent (lock i focus) := Coast.near axis_bay
  apply Scale.bd_iff_dom.mpr
  exact ((p.gap [] (by simp)).dom.trans (by dominance only)).prodMk
    (Dom.zero.congr (Ev.all (sub_self _).symm))

theorem grad_gap :
    K.Bd (-1) (fderiv ℝ g0 (lock i focus) (h.kick focus) -
      fderiv ℝ hearth.g (lock i focus) (h.kick focus)) := by
  simp only [fderiv_eq_sum, ← Finset.sum_sub_distrib, ← smul_sub]
  apply Scale.bd_iff_dom.mpr
  have p : Adjacent (lock i focus) := Coast.near axis_bay
  exact Dom.sum _ fun k _ =>
    ((h.kick_speed.dom.clm _).smul (p.gap [k] (by simp)).dom).trans (by dominance only)

variable [IsEar]

theorem track_speed : Track z h.speed h.targetSpeed := by
  refine ⟨h.speed_bd,
    Scale.bd_iff_dom.mpr (Dom.prodMk ?_ (Dom.zero.congr (.all (sub_self _).symm)))⟩
  refine (((h.at_read h.axis_pool).dom.add h.grad_gap.dom).trans (by dominance only)).congr ?_
  evt []; exact sub_add_sub_comm _ _ _ _

/-- Thus the leading matrices and their motions track the low ones. -/
theorem lens :
    Track 0 (pane i) (boxMat i (seat i)) ∧
    Track z h.strikePane (dotMat i (seat i) h.nudge h.boost (hear γ i u)) := by
  obtain ⟨a, b⟩ := follow_both h.screen_safe area_open target_gap glass_sm h.track_speed
  unfold dotMat boxMat dPanel
  evrw [event (i := i)]
  exact ⟨a, b.add (a.smul h.boost_bd)⟩

end

/-! ## The marked leading message -/

open Packet.Pour

section
omit h [Ladder] [Loom]

def columnsMap : Window →L[ℝ] Fin 2 → Ten ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A j i => A i j, map_add' := by intros; rfl,
      map_smul' := by intros; rfl }

/-- The real leading matrix, acting on a complex message. -/
def showMat : Window →L[ℝ] (Fin 2 → ℂ) →L[ℝ] Ten ℂ :=
  (applyReal _ _).comp (chord.comp (Hour.blend.comp columnsMap))

omit [Epoch] in
theorem showMat_eq (A : Window) (v : Fin 2 → ℂ) :
    showMat A v = (cx A).mulVec v := by
  change chord (Hour.blend (columnsMap A)) v = _
  apply split
  · rw [re_chord, Hour.blend_eq]
    funext i
    rw [Finset.sum_apply]
    change (∑ j, (v j).re * A i j) = (∑ j, ((A i j : ℝ) : ℂ) * v j).re
    simp [mul_comm]
  · rw [im_chord, Hour.blend_eq]
    funext i
    rw [Finset.sum_apply]
    change (∑ j, (v j).im * A i j) = (∑ j, ((A i j : ℝ) : ℂ) * v j).im
    simp [mul_comm]

open Source.Radio (rotate)

def launchRotation (i : ℋ BID) : ℋ (X 2 →L[ℝ] X 2) :=
  rotate (2 * rates.ω * ((birth i).early - (birth i).center))

def braid := List.replicate cfg.moments (0 : Fin 3)

/-- Profile in comoving space after all primitives are differentiated
out and rotation at launch time applied. -/
def markMsg (i : ℋ BID) : ℋ CMsg :=
  fun y => chord (launchRotation i) (pds braid (letter i) y)

theorem tip_pane (S : Stage) (b t : ℝ) (v : Fin 2 → ℂ) :
    S.tipC b t v =
      S.amp t • showMat (panel (S.axis t) (S.slots t))
        (chord (rotate (2 * rates.ω * (t - b))) v) := by
  let P := columnsMap (panel (S.axis t) (S.slots t))
  let J := chord (rotate (2 * rates.ω * (t - b)))
  change _ = _ • chord (Hour.blend P) (J v)
  apply split
  · unfold J
    rw [map_smul, re_chord, re_chord]
    exact Hour.tip_eq ..
  · unfold J
    rw [map_smul, im_chord, im_chord]
    exact Hour.tip_eq ..

end

section
variable (hy : Ev (y ∈ (birth i).parcel.box))
include hy

theorem mark_bd : K.Bd nine (markMsg i y) := by
  have dt : K.g.Dom (launchRotation i) 1 := Source.Radio.dom_rotate _
  have da := (Loom.shelf.put h.born).packed.sym h.launch.shape hy
  apply Scale.bd_iff_dom.mpr
  refine (((dt.clm chord).clm (applyReal _ _)).eval (da.bound_iso braid le_top)).trans ?_
  simp only [braid, List.length_replicate, freight, one_mul]
  refine (Dom.refl.mul ((tone_spokes h.launch.shape).pow (10 * srcDepth))).trans ?_
  unfold spokes
  dominance only

theorem leading :
    Ev (∀ q, (s.stage q).leading (birth i).center (s.msg q) (X.cons (birth i).early y) =
      showMat (h.swell q) (markMsg i y)) := by
  have da := (Loom.shelf.put h.born).packed.sym h.launch.shape hy
  evt [h.scale, da.uc braid.length le_top] with scale d
  intro q
  have scale_pd (r : ℝ) :
      pds braid (r • letter i) y = r • pds braid (letter i) y :=
    pds_clm (r • ContinuousLinearMap.id ℝ _) braid d
  simp only [scale, Stage.leading, X.cons_zero, X.tail_cons]
  rw [← braid, scale_pd, tip_pane, ContinuousLinearMap.map_smul_of_tower, map_smul,
    swell, multiplier, map_smul, smul_apply, mul_smul]
  rfl

/-- Gap between exact and leading beam, in comoving coordinates. -/
def haze (h : Solo γ R j u i s c) (y : ℋ (X 3)) : ℋ (X 2 → Ten ℂ) :=
  fun q => h.glance (pos i y) q - showMat (h.swell q) (markMsg i y)

theorem haze_sym :
    K.g.Sym ⊤ (h.haze y) 0 (fun _ => roof γ i (birth i).early) (K.val ^ (-80 * nine)) := by
  have atbox := h.launch.about hy
  have b := atbox.blazing.lead atbox.cold
  have c := b.comp (x := 0) (m := ⊤) (Fits.id.prodMk (Fits.const (X.cons (birth i).early y)))
  refine (c.mono ?_).congr ?_
  · change K.g.Dom ((birth i).d (birth i).early ^ (0.3 * Ep.α) * _ * _) _
    have m := cheap_post (birth i).parcel
    have m2 : K.g.Dom purse (K.val ^ z) := by unfold purse; dominance only
    simp only [mul_assoc]
    refine (Dom.refl.mul (m.trans m2)).trans ?_
    dominance! only [d_pos (birth i) (birth i).early, (h.toFuel.air (early_seg h.born)).1]
  · evt [h.leading y hy] with e
    refine Eventually.of_forall fun q => ?_
    rw [haze, ← e]
    simp only [glance, comp_apply]
    rw [Real.rpow_neg ((birth i).d_pos _).le]
    rfl

theorem haze_motion :
    Ev (Moves (h.haze y) 0 h.impulse
      (coord i (baseBeam i) (pos i y) - showMat (pane i) (markMsg i y))
      (deAdvect i (seat i) h.nudge (s.petal j γ i) (pos i y) -
        showMat h.strikePane (markMsg i y))) := by
  have d : UCAt ⊤ (uncurry (s.flame i)) (0, lock i (pos i y)) := h.launch.flame_pitch.uc hy
  evt [h.advect _ d, h.pane_motion] with beam pane
  exact beam.sub (pane.map (showMat.flip (markMsg i y)))

-- Both on values and velocities we can then replace the matrix.

theorem replace_mat {r : ℝ} (hr : r ≤ nine) {A B : ℋ Window}
    (tr : Track r A B) {a : ℋ (Ten ℂ)}
    (small : K.Bd (-60 * nine) (a - showMat A (markMsg i y))) :
    K.Bd (-50 * nine) (a - (cx B).mulVec (markMsg i y)) := by
  apply Scale.bd_iff_dom.mpr
  refine Dom.congr ((small.dom.trans (by dominance only)).sub
    ((tr.gap.dom.bilinear (h.mark_bd y hy).dom showMat).trans (by dominance only [hr]))) ?_
  evt []
  erw [map_sub, sub_apply, ← showMat_eq]
  exact sub_sub_sub_cancel_right _ _ _

end

variable [IsEar] [Coast]

/-- Printing the solo flash variation. -/
public theorem recording :
    SetUp (birth i) (W γ i • listen u) (W γ i • u.F i.1) ∧
    Printed i (W γ i • listen u) (W γ i • u.F i.1) (W γ i • s.sample i [j]) := by
  refine ⟨h.props, ?_⟩
  change Printed i (hear γ i u) h.tag (s.blip j γ i)
  obtain ⟨box, dot⟩ := h.lens
  refine ⟨_, h.on_board, h.known, seat i, h.nudge, h.boost, markMsg i,
    Ev.all rfl, by dominance only [h.nudge_bd], by dominance only [h.boost_bd], h.tag_cmp,
    fun {_} hy => h.mark_bd _ hy, by dominance only [box.low], by dominance only [dot.low],
    ?_, ?_⟩
  · intro y hy
    refine h.replace_mat y hy (by price only) box ?_
    evrw [← (h.haze_motion y hy).mono (fun m => m.value)]
    dominance only [(h.haze_sym y hy).val]
  · intro y hy
    refine h.replace_mat y hy (by price only) dot ?_
    evrw [← (h.haze_motion y hy).mono (fun m => velocity m)]
    dominance only [((h.haze_sym y hy).pd j (l := 0) le_top).val, h.early_small]

end Solo

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Coal
