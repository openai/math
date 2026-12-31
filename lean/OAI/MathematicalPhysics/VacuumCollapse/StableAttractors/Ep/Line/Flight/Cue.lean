module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Dispatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FastComplex
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Bridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Helm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.LiftNet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.PrintTip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BranchAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelAction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelTravel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM

/-!
# Cue and ticket estimates

Regularity of the launch prescription in the long flight. The
small field on the axis box controls the change on the emission
world; this makes the back symbol regular with a radial plot
there. We extend the symbol off the launch slice (using the same
glass) just to appeal to the same slice calculus as throughout
the flight. Also proves the smallness of the high-reset part on
the modes used in matching (Seal).

* `paint_ok`: action symbol (back operator minus low action
  plus frame action), on centered patches with nominal print glass.
* For tickets, work with `Fare`: valid birth, local field and frame
  conditions. Get the regularity of the cue symbol, so we still
  have the packing condition after adding the physical correction
  to the launch data.
* The `Tariff` property lets us apply the plot and retarded
  comparison of Dispatch.
* `ticket_sharp`: sharper gains on the correction modulo frame.
* `kit` assembles the postage estimates (as used by PostAPI).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight

set_option autoImplicit false
open scoped Accelerate FastAdditive FastComplex

noncomputable section

open scoped Dominance Price
open Packet Fifth ER PS
open scoped Matrix.Norms.Elementwise
open Gauge Scale Fifth.Canon PrintTip

variable [Epoch]

abbrev G [Cur] := printGlass false 0 0

-- Uniform ambient hypotheses for flight lemmas (even though not
-- needed in all helpers). Include a redundant Ladder: we want the
-- direct local instance to do scale comparisons with `price`.

set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

variable [Fitted] [Ladder] {i : ℋ BID}

/-! ## Centered print geometry -/

/-- Centered patch. -/
structure Pixel (P : Patch pScope) : Prop where
  here : World P.z.1
  slope : P.d = z
  dir : AxisDirected P.z.2

theorem Pixel.world {P : Patch pScope} (hp : Pixel P)
    {x : ℋ (X 4)} (hx : P.near x) : World x :=
  world_near (.inl rfl) hp.here hx

theorem Pixel.fits {P : Patch pScope} (hp : Pixel P) : P.Fits G where
  valid := print_valid hp.here hp.dir
  field := fun _ hx => by rw [hp.slope]; exact print_sym (hp.world hx)
  time := fun _ _ => FilmKit.data.mono (fun h => h.row ..)

/-- Symbol test on centered patches. -/
def OnFilm (m : ℝ) (a : ℋ (Z4 → Matrix (Fin 2) (Fin 2) ℂ)) : Prop :=
  ∀ P : Patch pScope, Pixel P →
    K.ASym P.cap m a P.z ∧ K.Plot .laur (fun s => a (P.z.1, s • P.z.2))

variable {P : Patch pScope} {m : ℝ}

theorem lens_pixel {t : ℋ ℝ} {b : ℋ Birth} (hp : Lens b t P) :
    Pixel (P.shift (-axisEvent t)) := by
  refine ⟨?_, hp.slope, hp.axis.dir⟩
  change K.Bd _ (P.z.1 + -axisEvent t)
  simpa only [AxisBox, sub_eq_add_neg] using hp.axis.center

theorem root_off (t : ℝ) (w : Z3) :
    rootZ w = (X.cons t w.1 + -axisEvent t, w.2) := by
  simp only [rootZ, center, axisEvent, ← sub_eq_add_neg, ← X.cons_sub, sub_self]

/-- Translate and restrict to a slice. -/
theorem OnFilm.slice {a : ℋ (Z4 → Matrix (Fin 2) (Fin 2) ℂ)} (ha : OnFilm m a)
    {b : ℋ Birth} {t : ℋ ℝ} (hs : Sail b t) :
    SliceOK b t (fun w => a (rootZ w)) m := by
  have ho : FlightOK b t (fun w => a (w.1 + -axisEvent t, w.2)) m := by
    apply hs.ok
    intro P hp
    obtain ⟨sym, rad⟩ := ha _ (lens_pixel hp)
    refine ⟨?_, rad⟩
    have e [Cur] (w : Z4) : w + (-axisEvent t, 0) = (w.1 + -axisEvent t, w.2) :=
      Prod.ext rfl (add_zero _)
    simp only [← e]
    apply Sym.translate
    simp only [e]
    exact sym
  have e [Cur] (w : Z3) := root_off t w
  simp only [e]
  exact ho.slice hs.air hs.shape

/-- Mode used at the early slice. -/
def address [Cur] (i : BID) (x : X 3) (k : Net.Key) : Z3 :=
  let b := birth i
  (b.pos b.early x, b.freq b.early (Net.eta k))

/-- At a mode there is a pixel after centering, and the sharper tip tests apply too. -/
theorem pixel_address (hi : Born i)
    {x : ℋ (X 3)} (hx : Ev (x ∈ (birth i).parcel.box))
    {k : ℋ Net.Key} (hk : Ev (k ∈ (birth i).parcel.band)) :
    ∃ P : Patch pScope, (∀ [Cur], P.z = rootZ (address i x k)) ∧ Pixel P ∧
      Tip rates 0 P.ℓ P.z := by
  obtain ⟨P, hz, hp, h⟩ := (sail hi (start hi)).tip hx hk
  refine ⟨_, ?_, lens_pixel hp, ?_⟩
  · intro
    rw [root_off (birth i).early]
    have h : P.z = (X.cons (birth i).early (address i x k).1, (address i x k).2) :=
      congrFun hz _
    simp only [Patch.shift, h]
  refine ⟨h.lower, h.upper, ?_, h.neg, h.freq, ?_, ?_, h.dir⟩
  · evt [h.time] with ht
    simp [Patch.shift, ht]
  · simpa only [Patch.shift, sub_zero, ← sub_eq_add_neg] using h.pos
  · simpa only [Patch.shift, sub_zero, ← sub_eq_add_neg] using h.angle

/-! ## Frame action -/

/-- Low action, extended constantly in time. -/
def filmLo (w : Z4) : FVec →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun F => F.lo 0 (X.tail w.1, w.2)
      map_add' := fun _ _ => by simp [FVec.lo_add]
      map_smul' := fun _ _ => by simp [FVec.lo_smul] }

theorem filmLo_root (F : FVec) (w : Z3) : filmLo (rootZ w) F = frame F w := by
  simp [filmLo, rootZ, frame, center]

theorem onFilm_lo {F : ℋ FVec} (hf : K.Bd m F) :
    OnFilm (m+2*p) (fun w => filmLo w F) := by
  intro P hp
  have hx : K.Bd (- (0.8*l)) (X.tail P.z.1 - 0) := by
    simpa only [sub_zero, ← neg_mul] using world_tail hp.here
  have hl : 0 ≤ P.ℓ := (show 0 ≤ 0.96*p by price only).trans P.lower
  have hu : P.ℓ ≤ 1.04*p := P.upper
  have hξ : K.Bd P.ℓ P.z.2 := P.freq.1
  constructor
  · have h := FVec.lo_sym hf hx (by price only) hξ hl
    apply Sym.mono _ (show K.g.Dom (K.val ^ (m+P.ℓ)) _ by dominance only [hu])
    refine h.comp (x := P.z) (f := fun w : Z4 => (X.tail w.1, w.2)) (Fits.of_inv ?_)
    rintro (i | i)
    · refine Drift.coord_self (Sum.inl i.succ) ?_
      simp only [Sum.elim_inl, Patch.cap]
      dominance only [P.nonneg]
    · refine Drift.coord_self (Sum.inr i) ?_
      simp only [Sum.elim_inr, Patch.cap]
      dominance only
  · have g := FVec.lo_plot hf.modt hx (by price only) hξ.modt
    -- separate have to avoid speculative defeq search
    exact g

theorem Pixel.lo_plot (hp : Pixel P) {F : ℋ (ℝ → FVec)} (hf : K.Plot .arc F) :
    K.Plot .arc (fun s => filmLo P.z (F s)) := by
  apply hf.clm (L := filmLo P.z)
  refine ⟨0+2*p, Bd.of_dom (Dom.of_clm ?_)⟩
  intro x hx
  exact (onFilm_lo (show K.Bd 0 x by dominance only [hx]) P hp).1.val

theorem Pixel.lo_negl (hp : Pixel P)
    {F F' : ℋ FVec} (h : K.Negl (F - F')) :
    K.Negl (filmLo P.z F - filmLo P.z F') := by
  simp only [← map_sub]
  intro r
  exact (Bd.of_dom (onFilm_lo (h (r-2*p)) P hp).1.val).mono (by price only)

theorem frame_sym (hi : Born i) {t : ℋ ℝ} (ht : Start i t)
    {F : ℋ FVec} (hf : K.Bd m F) :
    SliceOK (birth i) t (frame F) (m+2*p) := by
  simpa only [filmLo_root] using (onFilm_lo hf).slice (sail hi ht)

/-! ## The high reset -/

/-- Replace low part of back action with frame action. -/
def paint [Cur] (W : Change) (F : FVec) (w : Z4) : Matrix (Fin 2) (Fin 2) ℂ :=
  pScope.back G W 1 w - filmLo w (FVec.back G W 0) + filmLo w F

theorem paint_root [Cur] (j : ℤ) (l : LF) (F : FVec) (w : Z3) :
    paint (printChange j l) F (rootZ w) = cue j l F w := by
  simp only [paint, cue, filmLo_root]

theorem arc_one : pScope.ArcSmall (fun _ => 1) := by
  have h : K.Bd (0.82*p) (fun [_] => (1 : ℝ)) := by dominance only
  exact ⟨.const h.modt, fun _ _ => h⟩

section
variable {W : ℋ Change}

theorem Pixel.field (hp : Pixel P) (hw : Wash m W) : P.Field m W :=
  hw.field hp.slope.ge hp.world

theorem paint_ok (hw : Wash m W) (hm : m < pScope.maxChange)
    {F : ℋ FVec} (hf : K.Bd m F) {r : ℝ} (hr : m + 3*p ≤ r) :
    OnFilm r (paint W F) := by
  intro P hp
  have reg := pScope.regular_back hm
  have ha := reg.sym hp.fits (hp.field hw) (arc_one.2 _ Bd.zero) P.z P.box_self
  have hb : K.Bd (m+p) (FVec.back G W 0) := by
    apply (print_tip.reset_bd hw.tip).mono
    change m + ((Epoch.num alpha_stage : ℝ) + 3) * z ≤ _
    price only
  obtain ⟨sb, pb⟩ := onFilm_lo hb P hp
  obtain ⟨sf, pf⟩ := onFilm_lo hf P hp
  constructor
  · have hu : P.ℓ ≤ 1.04*p := P.upper
    change K.ASym _ _ _ _ at ha
    exact ((ha.mono (by dominance only [hr, hu])).sub
      (sb.mono (by dominance only [hr]))).add (sf.mono (by dominance only [hr]))
  · have pa := radial_change reg hp.fits (hp.field hw) ⟨2, by norm_num⟩
    exact (pa.sub pb).add pf

-- Compatibility of the action with negligible differences:
-- use covariance for the full back symbol; linearity and the
-- reset negligibility test for its low part.

theorem paint_congr {W' : ℋ Change} (hw : Wash m W) (hw' : Wash m W')
    (hm : m < pScope.maxChange) (hd : Same W W')
    {F F' : ℋ FVec} (hf : K.Negl (F - F')) (hp : Pixel P) :
    K.Negl (paint W F P.z - paint W' F' P.z) := by
  have h : K.Negl (pScope.back G W 1 P.z - pScope.back G W' 1 P.z) :=
    hw.back_congr hw' hd hp.slope.ge hp.world hp.fits hm (arc_one.2 _ Bd.zero)
  have r : K.Negl (FVec.back G W 0 - FVec.back G W' 0) :=
    hw.low_congr hw' hd print_tip
  apply ((h.sub (hp.lo_negl r)).add (hp.lo_negl hf)).congr
  evt []
  unfold paint
  abel

end

theorem Pixel.paint_plot (hp : Pixel P) {W : ℋ (ℝ → Change)} {F : ℋ (ℝ → FVec)}
    (hm : m < pScope.maxChange) (hw : ∀ s : ℋ ℝ, K.Bd 0 s → Wash m (W s))
    (hw' : ∀ x : ℋ (X 4), World x → K.Plot .arc (fun s => W s x))
    (hf : K.Plot .arc F) :
    K.Plot .arc (fun s => paint (W s) (F s) P.z) := by
  have h := (pScope.regular_back hm).plot hp.fits.arc
    (fun _ hs => hp.field (hw _ hs)) (fun _ hx => hw' _ (hp.world hx)) arc_one
  have r := print_tip.reset_plot (fun _ hs => (hw _ hs).tip)
    (fun _ hx => hw' _ (world_tip hx))
  exact (h.sub (hp.lo_plot r)).add (hp.lo_plot hf)

/-! ## The physical correction -/

def insertY : (Fin 2 → ℂ) →L[ℂ] Bundle :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => BIndex.build 0 v 0
      map_add' := fun _ _ => by ext i; rcases i with _ | _ | _ <;> simp [BIndex.build]
      map_smul' := fun _ _ => by ext i; rcases i with _ | _ | _ <;> simp [BIndex.build] }

theorem phys_pack (hi : Born i) :
    Packed (birth i).parcel (phy (home i)) (K.val ^ (2*nine)) :=
  (home_sharp hi).fixed (pickCLM BIndex.y)

theorem print_box (hi : Born i) {x : ℋ (X 4)} (hx : World x) :
    AxisBox (birth i).early (x + vertexAt false i.1) := by
  unfold AxisBox
  apply Bd.congr hx
  evt [Crew.roster.early, hi] with he hi
  rw [he i hi]
  exact (add_sub_cancel_right x (vertexAt false i.1)).symm

/-- For ticket estimates at precision m. -/
structure Fare (i : ℋ BID) (m : ℝ) (l : ℋ LF) (F : ℋ FVec) : Prop where
  born : Born i
  low : DirGood i.1 m l
  frameBd : K.Bd m F
  le : m ≤ 0

variable {l : ℋ LF} {F : ℋ FVec}

theorem fare (hi : Born i)
    (hl : ∀ x : ℋ (X 4), AxisBox (birth i).early x → K.Sym z m l (chart x))
    (hf : K.Bd m F) (hm : m ≤ 0) : Fare i m l F :=
  ⟨hi, fun _ hx => hl _ (print_box hi hx), hf, hm⟩

theorem fare_soft (hi : Born i) (hl : Soft (birth i).early l)
    (hf : K.Bd (-100*p) F) : Fare i (-100*p) l F :=
  fare hi (by rw [neg_mul]; exact hl) hf (by price only)

theorem paid_fare (hi : Born i) (h : Paid i l F) :
    Fare i (-100*p) l F :=
  fare_soft hi (bearing_seg h.quiet (early_in i)) h.frame

/-- Physical correction term in ticket. -/
def markY [Cur] (i : BID) (l : LF) (F : FVec) : Script :=
  let b := birth i
  fill (cpOp b b.early (cue i.1 l F) (phy (home i)))

namespace Fare
variable (h : Fare i m l F)
include h

theorem wash : Wash (m+10*z) (printChange i.1 l) :=
  fun _ hx => Pencil.change_sym h.low hx

theorem lt : m + 10*z < pScope.maxChange := by
  change _ < 1e6 * (p+1)
  price only [h.le]

theorem ok :
    OnFilm (m+4*p) (paint (printChange i.1 l) F) :=
  paint_ok h.wash h.lt (h.frameBd.mono (by price only)) (by price only)

theorem mark_packed :
    Packed (birth i).parcel (markY i l F) (K.val ^ (m+5*p)) := by
  have hs := sail h.born (start h.born)
  have hcue : SliceOK (birth i) (birth i).early (cue i.1 l F) (m+4*p) := by
    simpa only [paint_root] using h.ok.slice hs
  have hc := (phys_pack h.born).cp hs.shape hs.air hcue
  exact (hc.fixed insertY).mono (by dominance only)

theorem packed :
    Packed (birth i).parcel (ticket i l F) (K.val ^ (20*p)) :=
  ((home_sharp h.born).mono (by dominance only)).add
    (h.mark_packed.mono (by dominance only [h.le]))

theorem high_symbol
    {x : ℋ (X 3)} (hx : Ev (x ∈ (birth i).parcel.box))
    {k : ℋ Net.Key} (hk : Ev (k ∈ (birth i).parcel.band)) :
    K.Bd (m-200*nine)
      (cue i.1 l F (address i x k) - frame F (address i x k)) := by
  obtain ⟨P, hz, _, ht⟩ := pixel_address h.born hx hk
  apply ((print_tip.back (Fact.out (p := Source.Good cfg rates)) h.lt h.wash.tip ht).mono
    (by price only)).congr
  evt []
  rw [hz]
  simp [cue, rootZ, frame, center]

end Fare

/-- Ticket minus home; positive power gain modulo frame action. -/
public theorem ticket_sharp (hi : Born i) (hm : m ≤ 0)
    (hl : ∀ x : ℋ (X 4), AxisBox (birth i).early x → K.Sym z m l (chart x))
    (hf : K.Bd m F) :
    let b' : ℋ Birth := birth i
    let d : ℋ Script := ticket i l F - home i
    Margin i (m+5*p) d ∧
    Ev (test d = 0) ∧
    Margin i (m-100*nine)
      (phy d - cpOp b' b'.early (frame F) (phy (home i))) := by
  have h := fare hi hl hf hm
  simp only [ticket, add_sub_cancel_left]
  refine ⟨fun _ hx => Bd.of_dom (h.mark_packed.val hx), .all rfl, ?_⟩
  intro x hx
  have est := cp_box (t := (birth i).early) (x := x)
    (a := fun w => cue i.1 l F w - frame F w) (sea_seg hi).shape
    (fun _ hk => (h.high_symbol hx hk).dom) (fun _ hy => (phys_pack hi).val hy)
  simp only [cpOp_sub_left] at est
  exact Bd.of_dom (est.trans (by dominance only))

variable (hi : Born i)
include hi

theorem ticket_packed (h : Paid i l F) :
    Packed (birth i).parcel (ticket i l F) (K.val ^ (20*p)) :=
  (paid_fare hi h).packed

public theorem ticket_init (h : Paid i l F) : Initial i (ticket i l F) :=
  (ticket_packed hi h).mono (by dominance only)

/-- Ticket is packed and preserves plots, just needing control of
the low field on the early axis box. -/
theorem ticket_tariff : Tariff i (birth i).early (ticket i) (20*p) := by
  refine ⟨by price only, fun hl hf => (fare_soft hi hl hf).packed, ?_⟩
  intro l F hl hf lp fp x hx
  have fare (s : ℋ ℝ) (hs : K.Bd 0 s) :=
    fare_soft hi (hl s hs) (hf s hs)
  have hc (k : ℋ Net.Key) (hk : Ev (k ∈ (birth i).parcel.band)) :
      K.Plot .arc (fun s => cue i.1 (l s) (F s) (address i x k)) := by
    obtain ⟨P, hz, hp, _⟩ := pixel_address hi hx hk
    have pp := hp.paint_plot (fare _ Bd.zero).lt (fun s hs => (fare s hs).wash)
      (fun _ hx => Pencil.change_plot (fun s hs => (fare s hs).low)
        (fun _ hx => lp _ (print_box hi hx)) hx) fp
    simpa only [hz, paint_root] using pp
  have pc := cp_plot (t := (birth i).early) (x := x) (sea_seg hi).shape
    (a := fun s => cue i.1 (l s) (F s)) hc
    (fun _ hx => Plot.const (Bd.of_dom ((phys_pack hi).val hx)).modt)
  exact (Plot.const (Bd.of_dom ((home_sharp hi).val hx)).modt).add
    (pc.clm (L := insertY.restrictScalars ℝ) (by dominance only))

/-! ## Echo -/

/-- One more geometric input, needed only to compare across echo shifts. -/
@[expose] public def PrintShift : Prop := Ev (∀ i j x,
  fromPrint false (i+j) x = fromPrint false i x + X.cons (mark j) 0)

theorem birth_shift (j : ℋ ℤ) :
    Ev (birth (i.shift j) = (birth i).shift (mark j)) := by
  evt [Crew.roster.echo, hi] with he hi
  exact he i hi j

theorem address_shift (j : ℋ ℤ) (x : ℋ (X 3)) (k : ℋ Net.Key) :
    Ev (address (i.shift j) x k = address i x k) := by
  evt [birth_shift hi j] with h
  simp [address, h, Birth.shift, Birth.pos, Birth.freq, Birth.d, Wedge.depth]

section
variable (hs : PrintShift) {j : ℋ ℤ} {l' : ℋ LF} {F' : ℋ FVec}
    (h : Paid i l F) (h' : Paid (i.shift j) l' F') (he : LFEcho i j l l')
    (hf : K.Negl (F - F'))

include hs h h' he hf

theorem cue_echo {x : ℋ (X 3)} (hx : Ev (x ∈ (birth i).parcel.box))
    (k : ℋ Net.Key) (hk : Ev (k ∈ (birth i).parcel.band)) :
    K.Modt (cue i.1 l F (address i x k)) ∧
    K.Negl (cue i.1 l F (address i x k) -
      cue (i.shift j).1 l' F' (address (i.shift j) x k)) := by
  have fare := paid_fare hi h
  have fare' := paid_fare (born_shift hi j) h'
  -- Compare on World: our LF inputs agree after translation,
  -- giving negligible difference for the two changes there.
  have hd : ∀ x : ℋ (X 4), World x →
      K.Negl (printChange i.1 l x - printChange (i.shift j).1 l' x) := by
    intro x hx
    apply Pencil.change_negl fare.low fare'.low _ hx
    intro x hx
    apply (he _ (early_in i) _ (print_box hi hx)).congr
    evt [hs]
    simp only [BID.shift, hs]
    rfl
  obtain ⟨P, hz, hp, _⟩ := pixel_address hi hx hk
  constructor
  · simpa only [hz, paint_root] using (Bd.of_dom (fare.ok P hp).1.val).modt
  · apply (paint_congr fare.wash fare'.wash fare.lt hd hf hp).congr
    evt [address_shift hi j x k] with ha
    rw [hz, paint_root, paint_root, ha]

theorem ticket_echo (x : ℋ (X 3)) (hx : Ev (x ∈ (birth i).parcel.box)) :
    K.Negl (ticket i l F x - ticket (i.shift j) l' F' x) := by
  have hp (y : ℋ (X 3)) (hy : Ev (y ∈ (birth i).parcel.box)) :
      K.Modt (phy (home i) y) ∧ K.Negl (phy (home i) y - phy (home (i.shift j)) y) :=
    ⟨(Bd.of_dom ((phys_pack hi).val hy)).modt,
      fun r => Bd.of_dom (dom_pick (home_echo hi j y hy r).dom BIndex.y)⟩
  have hc := (cp_cmp (b' := birth (i.shift j)) (x := x)
    (t := (birth i).early) (t' := (birth (i.shift j)).early)
    (a := cue i.1 l F) (a' := cue (i.shift j).1 l' F')
    (sea_seg hi).shape (by evt [birth_shift hi j] with h; rw [h]; rfl)
    (cue_echo hi hs h h' he hf hx) hp).2
  simp only [ticket, Pi.add_apply, add_sub_add_comm]
  refine (home_echo hi j x hx).add (fun r => Bd.of_dom ?_)
  apply ((hc r).dom.clm (insertY.restrictScalars ℝ)).congr
  evt []
  rw [map_sub]
  rfl

theorem stamp_echo (y : ℋ (X 4)) :
    K.Negl (stamp i l F y - stamp (i.shift j) l' F' (y + X.cons (mark j) 0)) := by
  have e := (echo hi (start hi) j h.quiet h'.quiet
    (ticket_init hi h) (ticket_init (born_shift hi j) h')
    he (ticket_echo hi hs h h' he hf)).post y
  apply e.congr
  evt [birth_shift hi j] with h
  unfold stamp
  rw [h]
  rfl

end

/-! ## Assembling the postage estimates -/

-- At zero inputs ticket ≈ home in box: take m arbitrarily low.

theorem stamp_nom : Charge i (-9*theta) (stamp i 0 0 - spark i) := by
  apply nominal hi (ticket_init hi ⟨quiet_zero i, Bd.zero⟩)
  intro x hx r
  have h := (ticket_sharp hi (m := min 0 (r-5*p)) (min_le_left ..)
    (l := 0) (fun _ _ => .zero) Bd.zero).1 x hx
  exact h.mono (by price only)

theorem launch {t : ℋ ℝ} (ht : Start i t) : AtLaunch i t where
  put_sym hl := (put_fly hi ht hl).1
  fly_sym hl := (put_fly hi ht hl).2
  frame_sym := frame_sym hi ht
  posted := posted hi ht
  echo := echo hi ht
  swell_echo := swell_echo hi ht
  swell_plot := swell_plot hi ht
  post_add hl hf hg := post_add hi ht hl hf hg
  post_smul hl hf hc := post_smul hi ht hl hf hc
  post_lip := post_lip hi ht
  step_c := step_c hi ht
  damp := damp hi ht

theorem postage (hs : PrintShift) : Postage i where
  launch := launch hi
  home_packed := (home_sharp hi).mono (by dominance only)
  home_c := home_c hi
  home_echo := home_echo hi
  ticket_packed := ticket_packed hi
  stamp_mail h := by
    rw [show 30*p = 20*p+10*p by ring]
    exact (posted hi (start hi) h.quiet (by price only) (ticket_packed hi h)).post_mail
  stamp_plot := (ticket_tariff hi).plot hi (start hi)
  stamp_lip h h' y hd hf :=
    ((ticket_tariff hi).lip hi (start hi) h h' hd hf).mono (by price only)
  stamp_echo _ _ _ _ _ h h' := stamp_echo hi hs h h'
  stamp_nom := stamp_nom hi

omit hi

public theorem kit (hs : PrintShift) : PostKit where
  supp := supp
  each h := postage h hs
  charge h := charge h

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight
