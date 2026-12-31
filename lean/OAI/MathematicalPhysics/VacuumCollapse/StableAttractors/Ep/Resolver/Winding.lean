module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Windup
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstHeat -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Buffer -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.SolverTheorems -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeTariff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeWorkshopAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeDirect -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.ShellAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Spool -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.ThirdWedgeTimeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutMatchAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutReelAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTapesAPI -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Winding: assembly, anchoring and patching

This proves `winder` from the definitions in `Windup`.

* Depth comparisons. At a fresh-shell point belonging to a ribbon, we are
  after slot, so past the turn and clear to pay slot escrow.
  Cold tests are icy: their depth matches a canonical tail box;
  so do points on narrow boxes used at the incoming end.
* At warm points, transfer the ordinary host estimate to virtual coordinates.
* On cold portions use the stage as regular part. It gives exact
  skew cancellation; on the segment to axis use regular estimates
  from illumination. Transfer the boxed tail estimate through the
  change of coordinates including the canonical box rescaling.
* These symbol estimates can always be compared with the uncut
  solution (plot center); so, buying the derivatives through plot
  directions, they inherit the smallness needed relative to the station.
* Over incoming boxes we also have small gap between
  host and stage, more than sufficient for reprise.
* Use the Recomposer for incoming estimates, select graphs and patch
  on the axes, preserving the exact reading at plot center.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Winding

set_option autoImplicit false
open Filter Topology

open scoped Tactic.Generic

-- begin internal

section
open scoped Dominance EvRW Price
open scoped Accelerate FastAdditive
open ER Wedge Packet Ribbon
open Function

/-- Imported estimates at this epoch. -/
class House [Epoch] : Prop where
  reels : Reels
  recmp : Recomposer
  tapes : TapeBook tuned
  shop : Workshop
  bins : Shelf
  roster : Roster
  good : Source.Good cfg rates
  fw : Forward
  kiln : Kiln

theorem house : Usually House := by
  generic e =>
    exact ⟨demand% reels, demand% recomposer,
      (demand% tapeBook) _ (Ev.all tuned_norm),
      demand% workshop, demand% shelf, demand% roster, demand% rates_good,
      demand% slowForward, demand% kiln⟩

abbrev Stack := X 2 → Kit.Lens → Fields

variable [Epoch]
variable {s : ℋ (X 2 → Shuttle)} {R γ : ℋ ℝ} {l : ℋ Kit.Lens}

/-! ## The plot center -/

lemma reaches_base [Ladder] (l : ℋ Kit.Lens) :
    reaches l (birth (bID l)).center := by
  apply Ev.all
  intro i
  simpa [Birth.d, Wedge.depth] using
    Real.one_le_rpow K.one_lt.le (show 0 ≤ 0.03 * p by price)

lemma Scene.anchor [Ladder] (h : Scene s R γ l) :
    Ev ((s 0).stage l = hearth) :=
  (h.lit _ (reaches_base l)).anchor

lemma Playable.loom_base [Ladder] (h : Playable s R γ) (hl : Ev l.Ok) :
    Ev ((s 0).loom l = uLoomOn tuned) := by
  evt [h.base, (h.scene l hl).anchor] with hb hv
  unfold Shuttle.loom
  rw [hv, hb.1, hb.2]
  change (Loom.mk (gPartOn tuned + _) _ _) = _
  rw [add_sub_cancel]
  rfl

lemma Scene.inc_base [Ladder] (h : Scene s R γ l) :
    Ev ((s 0).inc l = uIncOn tuned l) := by
  obtain ⟨a, b, hf, _⟩ := h.funded
  evt [hf, h.anchor] with hf hv
  have hm : (s 0).msg l = (ticket l).letter := by
    simpa using hf 0
  unfold Shuttle.inc Stitch.Ticket.play
  rw [hv, hm]
  exact (ticket l).replay

lemma Playable.rest [Ladder] (h : Playable s R γ) (Q : ℋ Stack) :
    (reel s R γ Q).Rest := fun _ hl =>
  (h.loom_base hl).mono fun hb => congrArg Loom.pose hb

lemma Playable.tube [Ladder] (h : Playable s R γ) (hl : Ev l.Ok) :
    Ev ((s 0).tube l = uTubeOn tuned l) := by
  evt [h.loom_base hl] with hb
  unfold Shuttle.tube
  rw [hb]
  rfl

lemma Playable.tubes [Ladder] (h : Playable s R γ) :
    Ev (∀ i : Kit.Lens, i.Ok → (s 0).tube i = uTubeOn tuned i) := by
  refine Ev.forall_iff.mpr fun i => Ev.imp_iff.mpr fun hi => h.tube hi

variable {Q : ℋ Stack}

lemma RI_nonneg : Ev (0 ≤ RI) :=
  .all (Real.rpow_nonneg (zero_lt_one.trans H.one_lt).le _)

lemma Playable.dom_R (h : Playable s R γ) : K.g.Dom RI R := by
  dominance only [RI_nonneg, h.rate.mono fun h => h.1]

/-! ## Time stamps, depths and prices -/

section Birth

variable [House]

lemma depth_eq (hl : Ev l.Ok) (t : ℋ ℝ) :
    Ev ((birth (bID l)).d t = Wharf.depth l t) := by
  evt [hl, House.bins.ribbon] with hl hb
  unfold Birth.d Wharf.depth
  rw [(hb _ hl).1]

lemma shifted_depth_eq (hl : Ev l.Ok) (t : ℋ ℝ) :
    Ev ((birth (bID l)).d t = (album l).s.d (t - l.t)) :=
  depth_eq hl t

lemma slot_bd (hl : Ev l.Ok) :
    K.Bd (-0.65 * p) ((birth (bID l)).d (birth (bID l)).slot) := by
  have born : Born (bID l) := by
    unfold Born
    evt [hl, House.bins.bij] with hl hb
    exact (hb.mapsTo hl).1
  have timed := House.roster.timed born
  refine (timed.span ?_).2
  evt [timed.time] with h
  exact ⟨by price, by price [h.1, h.2.1]⟩

end Birth

/-- Times late enough to pay slot wage and beyond turn. -/
def late (l : ℋ Kit.Lens) (t : ℋ ℝ) :=
  K.Lo (-0.45 * p) ((birth (bID l)).d t)

variable {t : ℋ ℝ}

lemma late.slot [House] [Ladder] (h : late l t) (hl : Ev l.Ok) :
    Ev ((birth (bID l)).slot ≤ t) := by
  unfold late at h
  have he : Ev ((birth (bID l)).d (birth (bID l)).slot < (birth (bID l)).d t) := by
    have hp : Ev (0 ≤ (birth (bID l)).d t) := Ev.all (Real.exp_pos _).le
    dominance only [h, slot_bd hl, hp]
  evt [he]
  unfold Birth.d Wedge.depth at he
  rw [Real.exp_lt_exp, mul_lt_mul_iff_of_pos_left House.good.pos] at he
  price

lemma late.lo [Ladder] (h : late l t) :
    Ev (K.val ^ (-1.15 * p) ≤ (birth (bID l)).d t) := by
  unfold late at h
  have hp : Ev (0 ≤ (birth (bID l)).d t) := Ev.all (Real.exp_pos _).le
  dominance only [h, hp]

omit [Epoch] in
lemma step (h : Weight γ) : K.g.StepEnv (envelope γ) := by
  obtain ⟨a, ha⟩ := h.bounded
  refine Gauge.StepEnv.exp h.nonneg (Gauge.Dom.of_const (C := a) ?_)
  evt [ha, h.nonneg] with ha hp
  rwa [Real.norm_of_nonneg hp, abs_one, mul_one]

lemma late.escrow_dom [House] [Ladder] (h : late l t) (hl : Ev l.Ok)
    (hw : Weight γ) (i : Fin 2) :
    K.g.Dom (escrow γ l t i) (pc γ t i) := by
  unfold escrow pc
  dominance only [(step hw).past (h.slot hl)]

lemma step_escrow (hw : Weight γ) (l : ℋ Kit.Lens) (i : Fin 2) :
    K.g.StepEnv (fun t => escrow γ l t i) := by
  have he := step hw
  unfold escrow
  apply Gauge.StepEnv.const_mul _ (Ev.all (Real.rpow_pos_of_pos (zero_lt_one.trans H.one_lt) _))
  have hp (t : ℋ ℝ) : Ev (0 ≤ envelope γ t) := Ev.all (Real.exp_pos _).le
  exact {
    pos := Ev.all fun _ => add_pos (Real.exp_pos _) (Real.exp_pos _)
    near := fun {t _} h => by dominance only [hp t, hp (birth (bID l)).slot, he.near h]
    past := fun {t _} h => by dominance only [hp t, hp (birth (bID l)).slot, he.past h] }

lemma cost_le_pc (γ t : ℋ ℝ) (i : Fin 2) :
    K.g.Dom (cost γ t i) (pc γ t i) := by
  unfold cost pc slack
  dominance

lemma cost_le_escrow (γ : ℋ ℝ) (l : ℋ Kit.Lens) (t : ℋ ℝ) (i : Fin 2) :
    K.g.Dom (cost γ t i) (escrow γ l t i) := by
  unfold cost escrow slack envelope
  dominance

lemma cost_gain [Ladder] (γ : ℋ ℝ) (l : ℋ Kit.Lens) (t a : ℋ ℝ) (i : Fin 2) :
    K.g.Dom (slack * a * cost γ t i) (salt * a * escrow γ l t i) := by
  unfold cost escrow slack envelope salt
  dominance

lemma width_pos [Cur] (l : Kit.Lens) : 0 < (album l).s.width :=
  Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans H.one_lt) _) _

lemma Playable.valid_reed [Ladder] (h : Playable s R γ) (Q : ℋ Stack) (l : ℋ Kit.Lens) :
    ((reel s R γ Q).reed l).Valid := by
  refine ⟨le_rfl, ?_, step_escrow h.weight l⟩
  have hi : Ev (RSolver ≤ RX) := by unfold RSolver; dominance only
  evt [h.rate, hi] with hr hi
  exact ⟨hr.1, hr.2.trans hi⟩

open Set

def RailTime (l : ℋ Kit.Lens) (t : ℋ ℝ) :=
  Ev (t ∈ Icc (album l).s.lo (album l).hi)

section RailTime

variable [House]

lemma RailTime.upper (ht : RailTime l t) (hl : Ev l.Ok) : ∃ C : ℝ, Ev (t ≤ C) := by
  have lab := House.shop.per hl
  obtain ⟨C, hC⟩ := lab.bounded
  obtain ⟨a, ha, h⟩ := lab.longer
  refine ⟨C, ?_⟩
  unfold RailTime at ht
  evt [hC, h, ht]
  rw [abs_one, mul_one, Real.norm_eq_abs] at hC
  exact ht.2.trans ((by price : (album l).hi ≤ (xAlbum l).hi).trans (le_of_abs_le hC))

lemma RailTime.stamp (ht : RailTime l t) (hl : Ev l.Ok) :
    Ev ((rail l).line t 0 = t + l.t) := by
  have he := ((House.shop.per hl).line t ht).2
  evt [he]
  rw [he]
  rfl

variable {u : ℋ ℝ}

lemma RailTime.reaches_at [Ladder] (ht : RailTime l t) (hl : Ev l.Ok) (hu : Fleck u (t + l.t)) :
    reaches l u := by
  obtain ⟨C, hC⟩ := ht.upper hl
  have h : Ev ((birth (bID l)).d u ≤ Real.exp (rates.κ * (C+1))) := by
    evt [shifted_depth_eq hl u, hC, hu.ev zero_lt_one] with he hC h
    rw [he]
    apply Real.exp_le_exp.mpr
    change rates.κ * _ ≤ _
    apply mul_le_mul_of_nonneg_left _ House.good.pos.le
    rw [Real.norm_eq_abs] at h
    price [(abs_lt.mp h).2]
  unfold reaches
  have hp : Ev (Real.exp (rates.κ * (C+1)) ≤ K.val ^ (0.03*p)) := by dominance only
  evt [h, hp]
  exact h.trans hp

lemma late_of_warm [Ladder] (hl : Ev l.Ok) (hu : Fleck u (t + l.t))
    (hw : ¬ Frost (rail l) t) : late l u := by
  have ht : ¬ Frost (rail l) (u-l.t) := by
    intro hc
    apply hw
    apply hc.near (.const rates.κ)
    have he : Ev (t - (u-l.t) = t+l.t-u) := Ev.all (by intro; ring)
    evrw [he]
    exact hu.symm.diff_zero.bounded (.const 0)
  have hm : K.g.Dom (1 : ℋ ℝ) ((album l).s.d (u-l.t)) := not_not.mp ht
  unfold late
  dominance only [hm, shifted_depth_eq hl u]

end RailTime

lemma far_loop [Buffer] (x : ℋ (X 4)) :
    K.Lo 0 (Splice.size x) ↔ K.Lo 0 ((drum 100).rel x) := by
  rw [far_iff]
  change K.g.Dom (1 : ℋ ℝ) ‖(drum 100).rel x‖ ↔ _
  constructor <;> intro <;> dominance

/-! ### Fresh points -/

section Fresh

variable {x y : ℋ (X 4)}

lemma Playable.on_base [Ladder] (h : Playable s R γ) (ho : (reel s R γ Q).On l y x) :
    (uReel tuned).On l y x := by
  refine ⟨ho.ok, ho.box, ?_⟩
  evt [ho.place, h.tube ho.ok] with he hb
  change (uTubeOn tuned l).emb y + _ = _
  rw [← hb]
  exact he

lemma on_stamp [House] [Ladder] [Buffer] (ho : (uReel tuned).On l y x)
    (hx : K.Lo (-0.45 * p) (Splice.size (chartInv x))) :
    reaches l (x 0) ∧ late l (x 0) := by
  have hf := House.tapes.full
  have hm : On (rail l) y := by
    unfold On
    evt [ho.box] with h
    exact ⟨h.1, h.2.1, h.2.2.trans (sub_le_self _ (width_pos l).le)⟩
  have ht : RailTime l (y 3) := hm.mono fun h => h.2
  let z : ℋ (X 4) := album.place (uTubeOn tuned) l y
  obtain ⟨-, -, hi, he⟩ := (House.shop.inner ho.ok (hf.inner ho.ok) (hf.seed ho.ok)).placed hm
  have hz : Ev (z = x) := ho.place
  change Fleck (z 0) (y 3 + l.t) at he
  evrw [hz] at he
  refine ⟨ht.reaches_at ho.ok he, ?_⟩
  by_cases hc : Frost (rail l) (y 3)
  · have hdeep : ¬ K.Lo 0 (Splice.size (chartInv x)) := by
      rw [far_loop]
      evrw [← hz]
      exact (hi hc).deep
    have hs := (House.recmp.settled hf.toValid (fun _ _ => Ev.all rfl) ho hdeep).1
    unfold late
    evrw [depth_eq ho.ok (x 0)]
    dominance only [hx, hs]
  · exact late_of_warm ho.ok he hc

lemma Scene.turned [Ladder] (h : Scene s R γ l) (hr : reaches l (x 0)) (ht : late l (x 0)) :
    Ev (∀ᶠ z in 𝓝 (0, x), ((s z.1).loom l).G z.2 = (s z.1).center.G z.2 ∧
      ((s z.1).loom l).a z.2 = (s z.1).center.a z.2) := by
  evt [h.turn x hr ht.lo] with h
  filter_upwards [h] with z hz
  refine ⟨?_, hz.2⟩
  simp [Shuttle.loom, hz.1]

lemma Playable.fresh [House] [Ladder] [Buffer] (h : Playable s R γ)
    (hx : K.Lo (-0.45 * p) (Splice.size (chartInv x))) :
    (reel s R γ Q).Paid (pc γ) x ∧ (reel s R γ Q).Joined (central s) x := by
  constructor
  · exact fun _ _ ho =>
      (on_stamp (h.on_base ho) hx).2.escrow_dom ho.ok h.weight
  · intro i y ho
    obtain ⟨hr, ht⟩ := on_stamp (h.on_base ho) hx
    exact (h.scene i ho.ok).turned hr ht

end Fresh

/-! ### Warm and icy points -/

lemma nimble [House] (t : ℋ ℝ) : Nimble (uLoomOn tuned) t := by
  have hm := Gauge.Sym.val (House.tapes.center.pose t)
  change K.g.Dom ((uLoomOn tuned).pose t - baseLoom.pose t) salt at hm
  unfold Nimble Fleck
  dominance only [hm, Fleck.zero_iff.mp Tariff.small_salt]

/-- Icy comoving point `y` and its aligned image. Here we can
transfer deep estimates using the virtual regular part through
the whole past of the ribbon. -/
structure Icy (l : ℋ Kit.Lens) (y : ℋ (X 4)) : Prop where
  reaches : reaches l (y 0)
  ices : Ices (rail l) y ((rail l).toAligned y)
  deep : Deep ((rail l).toAligned y)

section

variable [House] [Ladder] [Buffer] {y : ℋ (X 4)}

lemma icy (hl : Ev l.Ok) (ht : RailTime l t) (hc : Frost (rail l) t)
    (hy : Fleck y (X.cons (t + l.t) (rail l).key.1)) :
    Icy l y := by
  obtain ⟨hf, hi⟩ := (House.shop.per hl).halo.cold ht hc hy (nimble _)
  refine ⟨ht.reaches_at hl (hy.coord 0), hi,
    ?_, (far_loop _).not.mpr hi.deep⟩
  evt [hi.active, hf.aligned] with ha hb
  exact ⟨ha, (interior_subset hb).2⟩

lemma Playable.broad_stamp (h : Playable s R γ) (hl : Ev l.Ok) (ht : RailTime l t)
    (hw : ¬ Frost (rail l) t) (hy : Fleck y ((rail l).line t)) :
    reaches l (y 0) ∧ late l (y 0) ∧ Macro (((s 0).loom l).back y) := by
  have hf := (House.shop.per hl).halo.warm ht hw hy (nimble _)
  have he := hy.coord 0
  evrw [ht.stamp hl] at he
  refine ⟨ht.reaches_at hl he, late_of_warm hl he hw, ?_⟩
  unfold Macro
  evrw [h.loom_base hl]
  exact ⟨hf.aligned.mono fun h => (interior_subset h).1, (far_loop _).mpr (hf.warm hw)⟩

end

/-! ### The narrow incoming box -/

lemma wharf_reaches [House] [Ladder] (hl : Ev l.Ok) (ht : Ev (Wharf.time l t)) :
    reaches l t := by
  unfold reaches
  dominance only [depth_eq hl t, Wharf.time_depth ht]

lemma icy_box [House] [Ladder] [Buffer] (hl : Ev l.Ok) {y : ℋ (X 4)}
    (hy : Ev (Wharf.box l (ticket l).seed y)) : Icy l y := by
  have ht : Ev (Wharf.time l (y 0)) := hy.mono fun h => h.1
  have hc : Frost (rail l) (y 0 - l.t) := by
    unfold Frost
    change ¬ K.g.Dom (1 : ℋ ℝ) (Wharf.depth l (y 0))
    dominance only [Wharf.time_depth ht]
  have hn := hc.lt (u := 0) (Ev.all House.good.pos.le) (.const rates.κ) (.const 0)
  have hrt : RailTime l (y 0 - l.t) := by
    unfold RailTime
    evt [ht, hn, (House.shop.per hl).terminal] with ht hn he
    exact ⟨le_sub_iff_add_le.mpr ht.1, hn.le.trans he.2.le⟩
  apply icy hl hrt hc
  have h := Wharf.box_key (House.tapes.full.seed hl).base hy
  have he : Ev (y = X.cons (y 0) y.tail) := Ev.all (Fin.cons_self_tail _).symm
  simp only [sub_add_cancel]
  exact (Fleck.of_eq he).trans (Fleck.cons (.refl _) h)

/-! ## Plot transfer -/

section

variable {ι : Type} {c : ℋ (ι → ℝ)}

lemma extra (γ : ℋ ℝ) (l : ℋ Kit.Lens) (t : ℋ ℝ) (i : Fin 2 ⊕ ι) :
    K.g.Dom (Sum.elim (cost γ t) c i) (Sum.elim (escrow γ l t) c i) := by
  cases i with
  | inl i => exact cost_le_escrow γ l t i
  | inr _ => exact .refl

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Axes E ι] [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {x : ℋ E} {a : ℋ ℝ} {f : ℋ (X 2 → E → F)}

/-- Buy the salt price: on slices with at least one plot-direction derivative
the escrow cap absorbs this upgrade. On pure spatial slices it has to be
given at center. -/
lemma upgrade_sub [Ladder] {g : ℋ (E → F)}
    (hf : K.g.Sym ⊤ (uncurry f) (0, x) (Sum.elim (cost γ t) c)
      (slack * a) Mask.simple.left)
    (hb : K.g.Sym ⊤ (f 0 - g) x c (salt * a))
    (l : ℋ Kit.Lens) :
    K.g.Sym ⊤ (uncurry fun q => f q - g) (0, x) (Sum.elim (escrow γ l t) c)
      (salt * a) Mask.simple.left := by
  have hr : K.g.Dom (salt * a) (slack * a) := by
    unfold salt slack
    dominance only
  have hg : K.g.Sym ⊤ g x c (slack * a) := by
    simpa only [uncurry_apply_pair, Pi.sub_apply, sub_sub_cancel] using
      (Shell.sym_freeze hf).sub (hb.mono hr)
  have hs := hf.sub (Shell.sym_lift hg)
  exact hs.trade_left (cost_le_escrow γ l t) (cost_gain γ l t a) hb

lemma upgrade_one [Ladder] {g : ℋ (E → F)}
    (hf : K.g.Sym ⊤ (uncurry f) (0, x) (Sum.elim (cost γ t) c)
      slack Mask.simple.left)
    (hb : K.g.Sym ⊤ (f 0 - g) x c salt)
    (l : ℋ Kit.Lens) :
    K.g.Sym ⊤ (uncurry fun q => f q - g) (0, x) (Sum.elim (escrow γ l t) c)
      salt Mask.simple.left := by
  simpa using upgrade_sub (a := 1) (f := f) (g := g) (by simpa) (by simpa) l

end

variable {x y : ℋ (X 4)}

/-- Transfer one estimate to virtual chart coordinates. -/
lemma Change.transfer {m : ℋ (X 4 → X 4)} {cap : ℋ (X 4)} {a : ℋ ℝ}
    (h : Change s γ l t m y cap) (f : ℋ (X 2 → TenF))
    (hf : K.g.Sym ⊤ (uncurry fun q => f q ∘ (s q).center.chart ∘ m)
      (0, y) (Sum.elim (cost γ t) cap) a Mask.simple.left) :
    K.g.Sym ⊤ (uncurry fun q => f q ∘ ((s q).stage l).chart ∘ m)
      (0, y) (Sum.elim (cost γ t) cap) a Mask.simple.left := by
  obtain ⟨T, he, ht⟩ := h
  have heq : Ev ((0, uncurry T (0, y)) = ((0 : X 2), y)) :=
    he.mono fun h => Prod.ext rfl h.1
  evrw [← heq] at hf
  refine (hf.fiber ht).congr ?_
  evt [he]
  filter_upwards [he.2] with z hz
  exact congrArg (f z.1) hz.symm

/-- Virtual reed with escrow. -/
def pipe (s : ℋ (X 2 → Shuttle)) (R γ : ℋ ℝ) (l : ℋ Kit.Lens) : Reed 2 :=
  ⟨fun q => (s q).loom l, 0, R, escrow γ l⟩

lemma Scene.pipe_fixed (h : Scene s R γ l) (hr : reaches l (x 0)) :
    (pipe s R γ l).Fixed x :=
  let hx := h.fixed x hr
  ⟨Gauge.Sym.cost hx.small (extra γ l (x 0)), hx.base, hx.pot⟩

lemma Playable.center [Ladder] (h : Playable s R γ) :
    (reel s R γ Q).Center (central s) (pc γ) where
  pose t := by
    apply Gauge.Sym.cost (h.pose t)
    rintro (i | i)
    · exact cost_le_pc γ t i
    · exact .refl
  shared hl := (h.base.and (h.loom_base hl)).mono fun h => congrArg _ (h.2.trans h.1.1.symm)

lemma Playable.pose_base (h : Playable s R γ) (t : ℋ ℝ) :
    K.g.Sym ⊤ (fun r => (hearth.slots r).pose - baseLoom.pose r) t (fun _ => R) salt := by
  refine (Shell.sym_freeze (h.pose t)).congr ?_
  evt [h.base] with hb
  exact Eventually.of_forall fun r => by
    change _ = (s 0).center.pose r - _
    rw [hb.1]
    rfl

lemma Playable.pipe_pose [Ladder] (h : Playable s R γ) (hl : Ev l.Ok)
    (hr : reaches l t) : (pipe s R γ l).Pose t := by
  have hs := ((h.scene l hl).lit t hr).slots.fst.fst.mask (show Mask.simple.left ≤ _ from le_top)
  have hb : K.g.Dom faint salt := by
    unfold faint salt
    dominance only
  refine Gauge.Sym.cost ?_ (extra γ l t)
  refine ((hs.mono hb).add (Shell.sym_lift (h.pose_base t))).congr ?_
  exact Ev.all (Eventually.of_forall fun z =>
    (sub_add_sub_cancel (((s z.1).stage l).slots z.2).pose
      (hearth.slots z.2).pose (baseLoom.pose z.2)).symm)

/-! ### Warm points -/

/-- At warm points we are past the turn. Transfer the center's
macro estimates to the virtual chart. -/
lemma Playable.warm_size [House] [Ladder] (h : Playable s R γ) (hl : Ev l.Ok)
    (hr : reaches l (x 0)) (ht : late l (x 0)) (hm : Macro x) :
    K.g.Sym ⊤ (uncurry fun q => ((s q).loom l).aligned) (0, x)
      (Sum.elim (cost γ (x 0)) (fun _ => R)) slack Mask.simple.left := by
  have a := h.scene l hl
  refine ((a.broad x hr hm).transfer (fun q => (s q).center.G) (h.broad x hm)).congr ?_
  have hg := a.turned (x := ((s 0).stage l).chart x) hr ht
  have hc := (House.kiln.hot (a.lit (x 0) hr)).chart (x := x) (.all rfl)
  evt [hg, hc.continuous] with hg hc
  exact ((continuousAt_fst.prodMk hc).eventually hg).mono fun z hz => hz.1

lemma Playable.pipe_warm [House] [Ladder] [Buffer] (h : Playable s R γ)
    (hl : Ev l.Ok) (ht : RailTime l t)
    (hw : ¬ Frost (rail l) t) (hy : Fleck y ((rail l).line t)) :
    (pipe s R γ l).Warm y := by
  obtain ⟨hr, hm, hx⟩ := h.broad_stamp hl ht hw hy
  refine ⟨h.pipe_pose hl hr, (h.scene l hl).pipe_fixed hr, ?_⟩
  refine upgrade_one (f := fun q => ((s q).loom l).aligned) (g := baseLoom.aligned)
    (h.warm_size (x := ((s 0).loom l).back y) hl hr hm hx) ?_ l
  evrw [h.loom_base hl]
  have h0 := (((House.tapes.full.inner hl).reads t ht).2 hw y hy).metric
  exact (Shell.sym_freeze h0).cost (fun _ => h.dom_R)

/-! ### Icy points: nominal identities -/

lemma still_aligned [House] : Ev (baseLoom.aligned = still.host) := by
  have hc : Spool.plain.Close still := by
    unfold Spool.Close
    simp only [sub_self]
    exact .zero
  evt [House.fw.lab, (House.fw.proper House.fw.plain hc).pose] with he hp
  funext x
  change station.g .inner (still.chart x) = _
  rw [← he]
  exact congrArg still.host (Source.unchart_chart (z := still.conf.pose) (x := x) (hp _))

lemma tuned_inverse [House] : Ev (∀ x, chartInv (chart x) = x) := by
  obtain ⟨_, _, hp, he⟩ := House.tapes.part.frame_compact
  evt [he]
  exact fun x => Source.unchart_chart (hp _ (he (x 0)))

lemma tuned_aligned [House] : Ev ((uLoomOn tuned).aligned = (uDraftOn tuned).host) := by
  evt [tuned_inverse] with h
  exact funext fun x => congrArg (uDraftOn tuned).host (h x)

/-- Regular witness. -/
def lead (s : Shuttle) (l : Kit.Lens) : TenF :=
  (s.stage l).g ∘ (s.stage l).chart

lemma Scene.lead_base [House] [Ladder] (h : Scene s R γ l) :
    Ev (lead (s 0) l = uPartOn tuned) := by
  evt [h.anchor, tuned_inverse] with ha hi
  unfold lead
  rw [ha]
  exact funext fun x => congrArg (uPartOn tuned) (hi x)

lemma lead_reg (s : Shuttle) (l : Kit.Lens) (x : X 4)
    (hv : ((s.stage l).slots (x 0)).Valid) :
    (s.loom l).reg (lead s l) x =
      pullMetric (s.stage l).chart (tensor (s.stage l).g) x := by
  have hi : (s.loom l).back ((s.loom l).chart x) = x :=
    Source.unchart_chart hv
  unfold Loom.reg pullMetric tensor
  rw [comp_apply, hi]
  rfl

lemma Scene.lead_skew (h : Scene s R γ l) (hr : reaches l t) :
    Ev (∀ᶠ z in 𝓝 (0, t),
      skew cfg rates (fun b => ((s z.1).loom l).reg (lead (s z.1) l) (X.cons z.2 b)) = 0) := by
  evt [(h.lit t hr).aligned] with ha
  filter_upwards [ha] with z hz
  exact (congrArg (skew cfg rates)
    (funext fun b => lead_reg _ _ (X.cons z.2 b) hz.1)).trans hz.2.2.2

omit [Epoch] in
lemma wick_bounded (hw : Wick (X.tail x)) : ordinary.Dom (X.tail x) 1 :=
  Fleck.bounded (show Fleck (X.tail x) Cyl.focus by
    unfold Wick at hw
    unfold Fleck
    dominance) (.const _)

lemma Scene.lead_sym [House] (h : Scene s R γ l) (hr : reaches l (x 0))
    (hw : Wick (X.tail x)) :
    K.g.Sym ⊤ (uncurry fun q => lead (s q) l) (0, x)
      (Sum.elim (cost γ (x 0)) (fun _ => R)) slack Mask.simple.left := by
  have ht := House.kiln.hot (h.lit _ hr)
  have hg := (ht.spot (.all rfl) hw).g.sym [] (Nat.zero_le _)
  have hd := (ht.shines (.all rfl) (wick_bounded hw)).1.drift
  let L : ℋ (X 2 × X 4 → X 2 × X 4) :=
    fun z => (z.1, ((s z.1).stage l).chart z.2)
  have hf : K.g.Fits ⊤ L (0, x) (Sum.elim (cost γ (x 0)) (fun _ => R))
      (Sum.elim (cost γ (x 0)) (fun _ => R)) :=
    Shell.fits_fst.prodMk (hd.fits fun _ => by dominance only)
  refine ((hg.comp (f := L) (x := (0, x)) hf).mask le_top).mono ?_
  unfold slack
  dominance only

open Cyl (focus)

omit [Epoch] in
lemma segment_control {x z : X 4}
    (hx : x ∈ segment ℝ (X.cons (z 0) focus) z) :
    x 0 = z 0 ∧ ‖X.tail x - focus‖ ≤ ‖X.tail z - focus‖ := by
  rcases hx with ⟨a, b, ha, hb, h, rfl⟩
  have ea : a = 1 - b := by price
  subst a
  refine ⟨?_, ?_⟩
  · change (1-b) * z 0 + b * z 0 = _
    ring
  · change ‖(1-b) • focus + b • X.tail z - focus‖ ≤ _
    rw [sub_smul, one_smul, show focus - b • focus + b • X.tail z - focus =
      b • (X.tail z - focus) by rw [smul_sub]; abel]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
    exact mul_le_of_le_one_left (norm_nonneg _) (by price)

lemma Icy.wick (h : Icy l y)
    (hx : Ev (x ∈ segment ℝ (X.cons (y 0) focus) ((rail l).toAligned y))) :
    Winding.reaches l (x 0) ∧ Wick (X.tail x) := by
  have he : Ev (x 0 = y 0 ∧ ‖X.tail x - focus‖ ≤ ‖X.tail ((rail l).toAligned y) - focus‖) :=
    hx.mono fun h => segment_control (z := (rail l).toAligned y) h
  constructor
  · unfold Winding.reaches
    evt [he, h.reaches] with he hr
    rw [he.1]
    exact hr
  · have hn : ¬ K.Lo 0 (X.tail ((rail l).toAligned y) - focus) := h.ices.deep
    have hm : K.g.Dom (X.tail x - focus) ‖X.tail ((rail l).toAligned y) - focus‖ :=
      .of_le (he.mono fun h => h.2.trans (le_abs_self _))
    unfold Wick
    dominance only [hm, hn]

lemma nominal_salt [Ladder] : K.g.Dom (H.val ^ (-0.58 : ℝ)) salt := by
  unfold salt
  dominance

lemma Playable.lead_close [House] [Ladder] (h : Playable s R γ)
    (hl : Ev l.Ok) (hi : Icy l y)
    (hx : Ev (x ∈ segment ℝ (X.cons (y 0) focus) ((rail l).toAligned y))) :
    (pipe s R γ l).J (fun q => lead (s q) l - stillPart) x salt := by
  obtain ⟨hr, hw⟩ := hi.wick hx
  have hs := h.scene l hl
  refine upgrade_one (g := stillPart) (hs.lead_sym hr hw) ?_ l
  evrw [hs.lead_base]
  exact (((House.tapes.inner h.rate).host_close x).regular
    ((hi.ices.zone.and hx).mono fun h => h.1 h.2)).mono nominal_salt

/-! ### Tail estimates on icy points -/

def spot (l : ℋ Kit.Lens) (y : ℋ (X 4)) : ℋ (X 4) := (rail l).toAligned y

def span (l : ℋ Kit.Lens) (y : ℋ (X 4)) : ℋ ℝ := Wharf.depth l (y 0)

lemma span_pos (l : ℋ Kit.Lens) (y : ℋ (X 4)) : Ev (0 < span l y) :=
  Ev.all (Real.exp_pos _)

lemma Playable.slow [House] [Buffer] (h : Playable s R γ) :
    GoodSlow K.g (roll R).slow :=
  (House.reels.roll_ok h.rate).good Buffer.rims

section

variable (R : ℋ ℝ)

lemma Icy.small (hi : Icy l y) :
    K.g.Dom (span l y) ((roll R).slow.ρ (spot l y)) := by
  have h : ordinary.Dom (span l y) ((roll R).slow.ρ (spot l y)) := hi.ices.shell
  dominance

lemma Icy.big (hi : Icy l y) :
    K.g.Dom ((roll R).slow.ρ (spot l y)) (span l y) := by
  have h : ordinary.Dom ((roll R).slow.ρ (spot l y)) (span l y) := hi.ices.shell'
  dominance

lemma Icy.stripe (hi : Icy l y) :
    Ev ((roll R).slow.wid (spot l y) = (album l).s.ℓ) := hi.ices.stripe

lemma Icy.active (hi : Icy l y) :
    Ev (spot l y ∈ (roll R).slow.active ∩ (roll R).slow.punct) := hi.deep.1

end

/-- Estimate on a canonical slow box. -/
def Crate (l : ℋ Kit.Lens) (y : ℋ (X 4)) (R : ℋ ℝ)
    (f : ℋ (X 2 → TenF)) (c : ℋ (X 2)) (a : ℋ ℝ) :=
  let S : ℋ Slow := (roll R).slow
  let x : ℋ (X 4) := spot l y
  K.g.Sym ⊤ (uncurry fun q => f q ∘ S.boxMap x) (0, S.boxPt x)
    (Sum.elim c (S.cap x)) (a * S.ρ x ^ Source.m rates) Mask.simple.left

/-- Virtual tail witness: virtual host minus virtual stage metric. -/
def gap (s : Shuttle) (l : Kit.Lens) : TenF :=
  (s.loom l).aligned - lead s l

def diff (s : Shuttle) (l : Kit.Lens) [Cur] : TenF :=
  (s.loom l).aligned - baseLoom.aligned - (lead s l - stillPart)

lemma gap_eq (s : Shuttle) (l : Kit.Lens) :
    gap s l = (s.center.G - s.B) ∘ (s.stage l).chart := by
  funext x
  exact add_sub_cancel_left _ _

lemma diff_eq (s : Shuttle) (l : Kit.Lens) [Cur] :
    diff s l = gap s l - (baseLoom.aligned - stillPart) :=
  sub_sub_sub_comm _ _ _ _

lemma Playable.gap [House] (h : Playable s R γ)
    (hl : Ev l.Ok) (hi : Icy l y) :
    Crate l y R (fun q => Winding.gap (s q) l) (cost γ (y 0)) slack := by
  have he : Ev ((birth (bID l)).d (spot l y 0) = span l y) := depth_eq hl _
  simp only [gap_eq]
  apply ((h.scene l hl).deep (spot l y) hi.reaches hi.deep ?_ ?_).transfer
    (fun q => (s q).center.G - (s q).B) (h.deep (spot l y) hi.deep)
  · evrw [he]
    exact hi.small R
  · evrw [he]
    exact hi.big R

lemma diff_base [House] [Ladder] (h : Playable s R γ) (hl : Ev l.Ok) :
    Ev (gap (s 0) l - (baseLoom.aligned - stillPart) =
      (uDraftOn tuned).host - still.host - (uPartOn tuned - stillPart)) := by
  evt [(h.scene l hl).lead_base, h.loom_base hl, tuned_aligned, still_aligned] with ha hb hc hd
  rw [← diff_eq, diff, hb, hc, hd, ha]

lemma Playable.crate [House] [Ladder] (h : Playable s R γ)
    (hl : Ev l.Ok) (hi : Icy l y) :
    Crate l y R (fun q => diff (s q) l) (escrow γ l (y 0)) salt := by
  let S : ℋ Slow := (roll R).slow
  let x : ℋ (X 4) := spot l y
  simp only [diff_eq]
  apply upgrade_sub
    (f := fun q => Winding.gap (s q) l ∘ S.boxMap x)
    (g := (baseLoom.aligned - stillPart) ∘ S.boxMap x) (h.gap hl hi)
  change K.g.Sym ⊤ ((Winding.gap (s 0) l - (baseLoom.aligned - stillPart)) ∘ S.boxMap x) _ _ _
  evrw [diff_base h hl]
  exact (((House.tapes.inner h.rate).host_close x).tail (hi.active R)).mono
    (nominal_salt.mul_right _)

lemma m_many [House] [Ladder] : 10000 ≤ Source.m rates :=
  (by norm_num : (10000 : ℝ) ≤ 10^10).trans (Tariff.many House.good)

section

variable {f : ℋ (X 2 → TenF)} {c : ℋ (X 2)} {a : ℋ ℝ}

lemma Crate.move [House] [Ladder] (h : Crate l y R f c a)
    (hi : Icy l y) (hs : GoodSlow K.g (roll R).slow) :
    K.g.Sym ⊤ (uncurry fun q => f q ∘ (rail l).toAligned) (0, y)
      (Sum.elim c ((roll R).slow.cap (spot l y)))
      (a * span l y ^ Source.m rates) Mask.simple.left := by
  refine (hs.box_change_plot (f := f) (y := y) (c := l.t) (hi.active R) h (.all rfl)
    (hi.small R)).mono ?_
  dominance only [hi.big R, m_many, span_pos l y, hs.rho_pos (hi.active R)]

lemma span_unit (hi : Icy l y) (hs : GoodSlow K.g (roll R).slow) :
    K.g.Dom (span l y) 1 := by
  have ha := hs.active_pos
  have hb : Ev ((roll R).slow.ρ (spot l y) ≤ 1) := by
    evt [ha, hi.active R] with ha hi
    exact (ha _ hi).2
  dominance only [hb, hs.rho_pos (hi.active R), hi.small R]

lemma Crate.tail [House] [Ladder] (h : Crate l y R f c a)
    (hi : Icy l y) (hs : GoodSlow K.g (roll R).slow) :
    K.g.Sym ⊤ (uncurry fun q => f q ∘ (rail l).toAligned) (0, y)
      (Sum.elim c (twoCap rates (span l y) R (album l).s.ℓ))
      (a * span l y ^ (10000 : ℝ)) Mask.simple.left := by
  have ha : K.g.Dom (a * span l y ^ Source.m rates) (a * span l y ^ (10000 : ℝ)) := by
    dominance only [m_many, span_unit hi hs, span_pos l y]
  refine ((h.move hi hs).mono ha).cost ?_
  rintro (i | i)
  · exact .refl
  · have hp : Ev (0 < (album l).s.ℓ) := Tariff.waist_pos _
    exact hs.cap_change (hi.active R) (span_pos l y) (hi.small R) hp
      (by evrw [hi.stripe R]; exact .refl) i

end

lemma Playable.pipe_cold [House] [Ladder] [Buffer] (h : Playable s R γ)
    (hl : Ev l.Ok) (hi : Icy l y) : (pipe s R γ l).Cold (rail l) y :=
  ⟨h.pipe_pose hl hi.reaches, (h.scene l hl).pipe_fixed hi.reaches,
    fun q => lead (s q) l, (h.scene l hl).lead_skew hi.reaches,
    fun _ => h.lead_close hl hi, (h.crate hl hi).tail hi h.slow⟩

lemma Playable.valid [House] [Ladder] [Buffer] (h : Playable s R γ)
    (Q : ℋ Stack) : (reel s R γ Q).Valid where
  count := le_rfl
  cap := h.rate
  inner hl := ⟨h.valid_reed Q _, fun _ ht =>
    ⟨fun hc _ hy => h.pipe_cold hl (icy hl ht hc hy),
     fun hw _ hy => h.pipe_warm hl ht hw hy⟩⟩
  seed hl := Reed.loaded_const (seed_bump (House.tapes.full.seed hl).base h.dom_R).1

/-! ### Reprise -/

lemma Scene.lit_escrow (h : Scene s R γ l) (hr : reaches l t) :
    Lit (fun q => (s q).stage l) 0 t R (escrow γ l t) :=
  let b := h.lit _ hr
  { b with
    slots := b.slots.cost (extra γ l t)
    amp := b.amp.cost (extra γ l t)
    g := fun hx => (b.g hx).cost (extra γ l t)
    fr := fun hx => (b.fr hx).cost (extra γ l t) }

lemma dock_size [House] [Ladder] (ht : Ev (Wharf.time l (y 0))) :
    K.g.Dom (slack * span l y ^ Source.m rates)
      ((span l y ^ Source.m rates) ^ (0.4 : ℝ)) := by
  have hd : K.Bd (-0.30 * p) (span l y) := Wharf.time_depth ht
  unfold slack
  dominance only [hd, m_many, span_pos l y]

lemma dock_expense [Ladder] (hi : Icy l y) (hs : GoodSlow K.g (roll R).slow)
    (i : Fin 4) :
    K.g.Dom ((roll R).slow.cap (spot l y) i) (H.val ^ 4) := by
  apply (hs.cap_stripe (hi.active R) i).trans
  evrw [hi.stripe R]
  have he : H.Lo (-0.98) (album l).s.ℓ := Tariff.waist_lo (Tariff.lens l.track)
  dominance only [he]

lemma dock_param (γ : ℋ ℝ) (l : ℋ Kit.Lens) (t : ℋ ℝ) (i : Fin 2) :
    K.g.Dom (cost γ t i) (H.val ^ 4 * escrow γ l t i) := by
  dominance only [cost_le_escrow γ l t i]

lemma Playable.reprise [House] [Ladder] [Buffer] (h : Playable s R γ)
    (hl : Ev l.Ok) :
    (reel s R γ Q).Reprise l (fun q => (s q).stage l) (fun q => (s q).msg l) where
  zero := .all rfl
  funded := (h.scene l hl).funded
  pose := .all (fun _ => rfl)
  frozen := (h.scene l hl).frozen
  seed := .all (fun _ => rfl)
  inc := .all (fun _ => rfl)
  lit _ ht := (h.scene l hl).lit_escrow (wharf_reaches hl ht)
  gap y hy := by
    have hi := icy_box hl hy
    have ht : Ev (Wharf.time l (y 0)) := hy.mono fun h => h.1
    refine (((h.gap hl hi).move hi h.slow).mono (dock_size ht)).cost ?_
    rintro (i | i)
    · exact dock_param γ l (y 0) i
    · exact dock_expense hi h.slow i

/-! ## Graph patching -/

section
omit [Epoch]
variable {ι : Type} {A : Album ι} {u v : ι → Tube}

lemma patch_eq (h : ∀ i ∈ A.active, u i = v i) :
    A.pockets.patch (A.place u) = A.pockets.patch (A.place v) := by
  funext i
  unfold Pockets.patch
  by_cases hi : i ∈ A.active
  · rw [show A.place u i = A.place v i from by
      funext x
      unfold Album.place
      rw [h i hi]]
  · have : A.pockets.box i = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hx => hi hx.1
    rw [this, Set.image_empty, Set.image_empty]

lemma write_eq {f g : ι → TenF} (h : ∀ i ∈ A.active, u i = v i)
    (he : ∀ i ∈ A.active, f i = g i) :
    A.write u f = A.write v g := by
  funext x
  unfold Album.write Pockets.join
  rw [patch_eq h]
  split
  · next hm =>
      obtain ⟨_, ⟨ha, _⟩, _⟩ := hm.choose_spec.1
      dsimp only
      rw [he _ ha, h _ ha]
  · rfl

lemma waves_eq (h : ∀ i ∈ A.active, u i = v i) (Q : ι → Fields) :
    A.waves u Q 0 = A.waves v Q 0 :=
  write_eq h (fun i hi => by rw [h i hi])

lemma noise_eq (h : ∀ i ∈ A.active, u i = v i) (Q : ι → Fields) :
    A.noise u Q = A.noise v Q :=
  write_eq h (fun i hi => by rw [h i hi])

end

section
variable [House] [Ladder] [Buffer]

lemma Playable.ready (h : Playable s R γ) (Q : ℋ Stack) :
    (reel s R γ Q).Ready :=
  ⟨h.valid Q, fun hl => House.recmp.ink (h.valid Q) hl (h.reprise hl)⟩

lemma Playable.test (h : Playable s R γ) (Q : ℋ Stack) (hl : Ev l.Ok) :
    ((reel s R γ Q).test l).Valid :=
  (House.reels.support (h.valid Q) h.center).valid _ hl

lemma Playable.finish (h : Playable s R γ) (hf : (reel s R γ Q).Full)
    (ha : Ev (Q 0 = uFieldsOn tuned))
    (hd : Ev (∀ q (l : Kit.Lens), ¬ l.Ok → Q q l = uFieldsOn tuned l)) :
    Played s R γ Q := by
  have ht := h.tubes
  refine ⟨h, hf, h.center, h.rest Q,
    House.reels.support hf.toValid h.center, House.reels.ledger hf h.center,
    (fun _ => h.reprise), ht, ?_, ?_, ha.and hd, (fun _ => h.fresh)⟩
  · evt [ht, ha]
    change album.waves (s 0).tube (Q 0) 0 = _
    rw [ha]
    exact waves_eq (A := album) ht _
  · evt [ht, ha]
    change album.noise (s 0).tube (Q 0) = _
    rw [ha]
    exact noise_eq (A := album) ht _

end

section
omit [Epoch]

def recenter (Q : Fields) : Fields := { Q with h := Cyc.osc Q.h }

lemma recenter_id {Q : Fields} (h : Cyc.mean Q.h = 0) : recenter Q = Q := by
  have : Cyc.osc Q.h = Q.h := by
    funext x
    simp [Cyc.osc, h]
  unfold recenter
  rw [this]

lemma sub_left (a b : Fields) : a - (a - b) = b := by
  change Fields.mk (a.h - (a.h - b.h)) (a.p - (a.p - b.p)) (a.η - (a.η - b.η)) = _
  simp

lemma sub_right (a b : Fields) : a - (b - b) = a := by
  change Fields.mk (a.h - (b.h - b.h)) (a.p - (b.p - b.p)) (a.η - (b.η - b.η)) = _
  simp

lemma change_graph {T : Test (Fin 2)}
    {u v : ℋ (X 2 → Tube)} {a b : ℋ (X 2 → Incoming)}
    {q f : ℋ (X 2 → Fields)} (h : T.Graph 0 u a q)
    (hu : Ev (u = v)) (ha : Ev (a = b)) (hq : Ev (q = f)) :
    T.Graph 0 v b f := by
  constructor
  · evt [h.per, hq] with hp hq
    rwa [← hq]
  · evt [h.mean, hq] with hm hq
    rwa [← hq]
  · intro n
    have he : Ev ((fun x => f x - Ribbon.approx n T.s (v x) (b x)) =
        (fun x => q x - Ribbon.approx n T.s (u x) (a x))) := by
      evt [hu, ha, hq]
      rw [hu, ha, hq]
    evrw [he]
    exact h.close n

end

open Classical in
def tidy [Cur] (q : Kit.Lens → Fields) : Kit.Lens → Fields :=
  fun i => if i.Ok then recenter (q i) else uFieldsOn tuned i

lemma tidy_full {n : ℕ} {r : Reel n} (h : r.Full) (x : ℋ (X n))
    (ha : Ev (∀ i : Kit.Lens, ¬ i.Ok → r.Q i x = uFieldsOn tuned i)) :
    Ev (tidy (fun i => r.Q i x) = fun i => r.Q i x) := by
  have hm : Ev (∀ i : Kit.Lens, i.Ok → ∀ x, Cyc.mean (r.Q i x).h = 0) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hi => (h.graph hi).mean
  evt [ha, hm]
  funext i
  unfold tidy
  split
  · next hi => exact recenter_id (hm i hi x)
  · next hi => exact (ha i hi).symm

lemma Played.normal (h : Played s R γ Q) : Ev (∀ x, tidy (Q x) = Q x) :=
  Ev.forall_iff.mpr fun x => tidy_full h.full x (h.anchor.mono fun h => h.2 x)

/-- Replace solution on the prescribed slice by adding
the difference of the two sliced solutions. Tidy for invalid
lenses and the exact oscillation constraint. -/
def replace [Cur] (σ : X 2 → X 2) (q d : Stack) : Stack :=
  fun x => tidy (q x - (q (σ x) - d x))

section
variable [Cur]
lemma replace_in {σ : X 2 → X 2} (q d : Stack) (x : X 2) (hx : σ x = x) :
    replace σ q d x = tidy (d x) :=
  congrArg tidy <| funext fun i => by rw [hx]; exact sub_left _ _

lemma replace_old {σ : X 2 → X 2} (q d : Stack) (x : X 2) (hx : d x = q (σ x)) :
    replace σ q d x = tidy (q x) :=
  congrArg tidy <| funext fun i => by rw [hx]; exact sub_right _ _
end

/-- Patch using a slice through the origin (a projection in applications).
Input `d` is the desired field stack, solving along the same slice.
At its fixed points, output at active labels is the recentered `d`. -/
lemma Playable.overwrite [House] [Ladder] [Buffer] (h : Playable s R γ)
    (hf : (reel s R γ Q).Full)
    {σ : X 2 → X 2} (tag : Fin 2 → Option (Fin 2)) (zero : σ 0 = 0)
    {d : ℋ Stack} (anchor : Ev (d 0 = uFieldsOn tuned))
    (provide : ∀ i : ℋ Kit.Lens, Ev i.Ok →
      let T := (reel s R γ Q).test i
      T.Slice T σ tag ∧
      T.Graph 0 (fun x => (s (σ x)).tube i) (fun x => (s (σ x)).inc i) (fun x => d x i)) :
    Played s R γ (replace σ Q d) := by
  refine h.finish ⟨h.ready _, fun {i} hi => ?_⟩ ?_
    (.all fun _ _ hi => ite_eq_right hi)
  · obtain ⟨slice, graph⟩ := provide i hi
    have test := h.test Q hi
    have prev := (hf.graph hi).slice (p' := 0) test test slice (.all zero)
    have patched := (hf.graph hi).patch test prev graph
    refine change_graph patched (.all rfl) (.all rfl) ?_
    evt [hi]
    funext x
    exact (ite_eq_left hi).symm
  · have ht : Ev (tidy (uFieldsOn tuned) = uFieldsOn tuned) :=
      tidy_full House.tapes.full 0 (.all fun _ _ => rfl)
    evt [ht, anchor]
    rw [replace_in _ _ _ zero, anchor, ht]

/-! ### Point anchoring -/

lemma zero_slice {m : ℕ} (a : Reel m) (b : Reel 2)
    (h : K.g.Dom a.R b.R) (i : ℋ Kit.Lens) :
    (a.test i).Slice (b.test i) (fun _ : X 2 => (0 : X m)) (fun _ => none) := by
  refine ⟨rfl, Ev.all rfl, Ev.all le_rfl, h, fun _ => .refl, ?_, ?_, ?_⟩
  · intro i j k e; cases e
  · evt []
    exact ⟨0, fun x => by simp, fun j => by simp⟩
  · intro t ht i k e; cases e

lemma Playable.play [House] [Ladder] [Buffer] (h : Playable s R γ) :
    ∃ Q : ℋ Stack, Played s R γ Q := by
  obtain ⟨F, hF⟩ := House.reels.select (h.ready default)
  let Q : ℋ Stack := fun x i => F i x
  have hf : (reel s R γ Q).Full := hF
  refine ⟨replace (fun _ => 0) Q (fun _ => uFieldsOn tuned),
    h.overwrite hf (fun _ => none) rfl (.all rfl) (fun i hi => ⟨zero_slice _ _ .refl i, ?_⟩)⟩
  have ht := h.test Q hi
  have tu := (House.reels.support House.tapes.full.toValid House.tapes.center).valid _ hi
  have g₁ := (House.tapes.full.graph hi).slice (p' := 0) tu ht
    (zero_slice (uReel tuned) (reel s R γ Q) h.dom_R i) (Ev.all rfl)
  refine change_graph g₁ ?_ ?_ (Ev.all rfl)
  · evt [h.tube hi] with he
    exact funext fun _ => he.symm
  · evt [(h.scene i hi).inc_base] with he
    exact funext fun _ => he.symm

/-! ### Patching the coordinate axes -/

variable {v : ℋ (X 2 → Shuttle)} {r : ℋ ℝ} {F : ℋ Stack}

def along (j k : Fin 2) (x : X 2) : X 2 := Pi.single k (x j)
def pick (j k : Fin 2) (i : Fin 2) : Option (Fin 2) :=
  if j = i then some k else none

omit [Epoch] in
lemma along_zero (j k : Fin 2) : along j k 0 = 0 := by simp [along]

lemma axis_slice (j k : Fin 2) (hr : K.g.Dom r R) :
    ((reel v r γ F).test l).Slice ((reel s R γ Q).test l) (along j k) (pick j k) := by
  refine ⟨rfl, Ev.all rfl, Ev.all le_rfl, hr, fun _ => .refl, ?_, ?_, fun _ _ _ _ _ => .refl⟩
  · intro i j k h h'
    simp only [pick, Option.ite_none_right_eq_some, Option.some.injEq] at h h'
    exact h.1.symm.trans h'.1
  · evt []
    refine ⟨(ContinuousLinearMap.single ℝ (fun _ => ℝ) k).comp
      (ContinuousLinearMap.proj j), ?_, ?_⟩
    · intro x; rw [along_zero, zero_add]; rfl
    · intro i
      by_cases he : j = i <;> simp [pick, he, axis_pi]

lemma Played.attach [House] [Ladder] [Buffer] (hq : Played s R γ Q)
    (hf : Played v r γ F) (hr : Ev (r ≤ R)) (j : Fin 2) (he : Links j s v) :
    ∃ U : ℋ Stack, Played s R γ U ∧ Links j U F ∧
      Ev (∀ x, x j = 0 → U x = Q x) := by
  have hdom : K.g.Dom r R := by
    dominance only [RI_nonneg, hf.playable.rate.mono (fun h => h.1), hr]
  let d : ℋ Stack := fun x => F (along j 0 x)
  have hd : Ev (d 0 = uFieldsOn tuned) := by
    simp only [d, along_zero]
    exact hf.anchor.mono fun a => a.1
  refine ⟨replace (along j j) Q d,
    hq.playable.overwrite hq.full (pick j j) (along_zero ..) hd
      (fun i hi => ⟨axis_slice _ _ .refl, ?_⟩), ?_, ?_⟩
  · have ht := hq.playable.test Q hi
    have g₁ := (hf.full.graph hi).slice (p' := 0) (hf.playable.test F hi) ht
      (axis_slice j 0 hdom) (Ev.all (along_zero ..))
    refine change_graph g₁ ?_ ?_ (Ev.all rfl)
    · evt [he]
      funext x
      exact congrArg (fun a => Shuttle.tube a i) (he (x j)).symm
    · evt [he]
      funext x
      exact congrArg (fun a => Shuttle.inc a i) (he (x j)).symm
  · evt [hf.normal] with hn
    intro u
    rw [replace_in _ _ _ (by simp [along])]
    simp [d, along, hn]
  · evt [hq.normal, hq.anchor, hf.anchor] with hn ha hb
    intro x hx
    rw [replace_old _ _ _ (by simp [d, along, hx, ha.1, hb.1]), hn]

theorem wind [House] [Ladder] [Buffer] : Winder := by
  refine ⟨fun h => h.play, ?_⟩
  intro s R γ v r F h hv hr he
  obtain ⟨Q, hq⟩ := h.play
  obtain ⟨Q₀, hq₀, e₀, _⟩ := hq.attach (hv 0) (hr 0) 0 (he 0)
  obtain ⟨Q₁, hq₁, e₁, f⟩ := hq₀.attach (hv 1) (hr 1) 1 (he 1)
  refine ⟨Q₁, hq₁, fun j => ?_⟩
  fin_cases j
  · evt [e₀, f]
    intro u
    exact (f _ (by simp)).trans (e₀ _)
  · exact e₁

end

-- end internal

/-- Solution fields for the virtual reels, with exact patching. -/
public theorem winder : Usually Winder := /-impl-/ by
  generic e =>
    have := demand% ladder
    have := demand% buffer
    have := demand% house
    exact wind

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Winding
