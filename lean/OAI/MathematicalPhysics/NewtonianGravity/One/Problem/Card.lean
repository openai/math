module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Turn
import OAI.MathematicalPhysics.NewtonianGravity.One.Reset
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Scales
import OAI.MathematicalPhysics.NewtonianGravity.One.Calculus
import OAI.MathematicalPhysics.NewtonianGravity.Carries
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Heard
import OAI.MathematicalPhysics.NewtonianGravity.NC.LateArith
import OAI.MathematicalPhysics.NewtonianGravity.NC.Special
import OAI.MathematicalPhysics.NewtonianGravity.One.Inverse
import OAI.MathematicalPhysics.NewtonianGravity.One.Outer
import OAI.MathematicalPhysics.NewtonianGravity.TameGrowth

/-!
# Turning a flight

Paper I §Q, in the two-ended construction. We explain the miss
translation (see `Miss.Turn`), prove its accessibility for the
processor (`canTurnSpec`), and show how to actually take the flight
after translation. The `Card` format records precision of all the
half-flight data, before or after turning; `Piece` extracts what's
needed for physical arguments.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem
open Set Filter
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox
    OAI.MathematicalPhysics.NewtonianGravity.FastVolume OAI.MathematicalPhysics.NewtonianGravity.FastCoord
set_option maxSynthPendingDepth 3

/-! ## Translation formulas on guarded panels -/

variable {P : Problem}

section Measurable
open MeasureTheory

theorem Query.measurable_missDelta (q : P.Query) (s : Side) :
    Measurable (q.missDelta s) := by
  classical
  have : ContinuousOn (q.kick s) {ζ | ContinuousAt (q.kick s) ζ} :=
    fun _ h => ContinuousAt.continuousWithinAt h
  exact this.measurable_piecewise continuous_zero.continuousOn
    (measurableSet_of_continuousAt _)

private theorem carries_shift
    {E F : Type} [MeasurableSpace E] [StandardBorelSpace E] [MeasurableSpace F]
    [StandardBorelSpace F] [AddGroup F] [MeasurableAdd₂ F]
    (μ : Measure E) (ν : Measure F) [SFinite μ] [SFinite ν] [Measure.IsAddRightInvariant ν]
    {g : E → F} (hg : Measurable g) :
    Carries (μ.prod ν) (μ.prod ν) (fun p => (p.1, p.2 + g p.1)) univ := by
  let f : E × F → E × F := fun p => (p.1, p.2 + g p.1)
  have hp : MeasurePreserving f (μ.prod ν) (μ.prod ν) :=
    (MeasurePreserving.id μ).skew_product (g := fun x y => y + g x)
      (measurable_snd.add (hg.comp measurable_fst))
      (ae_of_all _ fun _ => map_add_right_eq_self ν _)
  have he : MeasurableEmbedding f := by
    refine hp.measurable.measurableEmbedding ?_
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    exact Prod.ext rfl (add_right_cancel h)
  exact ⟨.univ, he.comp (MeasurableEmbedding.subtype_coe .univ),
    fun _ _ _ => (hp.measure_preimage_emb he _).symm.trans
      (congrArg _ (preimage_image_eq _ he.injective))⟩

theorem Query.carries_translate (q : P.Query) {g : Seat P.D.p P.D.d → P.D.Z}
    (hg : Measurable g) :
    Carries q.flux q.flux (fun p => (p.1, p.2 + g p.1)) univ :=
  (carries_shift volume volume hg).withDensity (fun _ _ => rfl)

theorem Query.carries_shiftPast (q : P.Query) :
    Carries q.flux q.flux q.shiftPast univ :=
  q.carries_translate
    ((q.measurable_missDelta .past).comp measurable_id.fst.fst.snd.snd)

end Measurable

theorem Query.deflection_pos (q : P.Query) : 0 < q.deflection :=
  Real.sqrt_pos_of_pos q.w_pos

theorem Query.sq_deflection (q : P.Query) : q.deflection ^ 2 = q.w :=
  Real.sq_sqrt q.w_pos.le

theorem Query.deflection_rpow (q : P.Query) :
    q.deflection = q.L ^ (-(P.W * (1 / 2))) := by
  rw [← neg_mul, Real.rpow_mul q.L_pos.le, ← Real.sqrt_eq_rpow]
  rfl

theorem tiny_deflection (P : Problem) : Tiny P.queries Query.a Query.deflection :=
  (P.tiny_neg (mul_pos P.margin.pos (by norm_num))).congr
    (Eventually.of_forall fun q => q.deflection_rpow.symm)

namespace Half
variable {s : Side}

theorem atZeta_mem_box (d : ℕ) {ζ : ℝ} (h : |ζ - 1| ≤ 0.02) : Gr.atZeta d ζ ∈ box d := by
  simp only [box, Metric.mem_closedBall, Gr.atZeta, gb, Prod.dist_eq, dist_self,
    max_le_iff]
  exact ⟨by norm_num, by norm_num, h⟩

theorem bounds_of_box {d : ℕ} {g : Gr d} (h : g ∈ box d) :
    ‖g.rot‖ ≤ 0.02 ∧ |g.sigma - 1| ≤ 0.02 ∧ |g.zeta - 1| ≤ 0.02 := by
  simp only [box, Metric.mem_closedBall, gb, Prod.dist_eq, max_le_iff, dist_zero_right] at h
  exact h

theorem sigma_pos_of_box {d : ℕ} {g : Gr d} (h : g ∈ box d) : 0 < g.sigma := by
  have := (abs_le.mp (bounds_of_box h).2.1).1
  linarith

theorem bent_zero (h : P.Half s) (g : Gr P.D.d) : h.bent 0 g = h.ref g := by
  rw [bent, zero_smul]
  exact add_zero _

theorem bent_eq (h : P.Half s) (r : ℝ) (g : Gr P.D.d) :
    h.bent r g = (0, (0, Seat.center _ g), h.ticket.1 + r • axis P.D.d 1, h.ticket.2) :=
  Prod.ext (add_zero _) (Prod.ext (add_zero _) (Prod.ext rfl (add_zero _)))

private theorem reset_bent (h : P.Half s) (r : ℝ) {g : Gr P.D.d} (hg : g ∈ box P.D.d) :
    g.resetView (h.bent r g) = h.bent r (Gr.atZeta _ g.zeta) := by
  rw [bent_eq, bent_eq]
  exact Prod.ext (zero_div _)
    (Prod.ext (Prod.ext (map_zero g.resetAng) (Gr.resetSeat_rep P.D.hd
      (Seat.center _ g) (sigma_pos_of_box hg))) rfl)

private theorem continuous_ref (h : P.Half s) :
    Continuous (fun ζ => h.ref (Gr.atZeta _ ζ)) := by
  have hc : Continuous (fun ζ => Seat.center P.D.p (Gr.atZeta P.D.d ζ)) :=
    ((continuous_const.prodMk (continuous_const.prodMk continuous_id)).prodMk
      continuous_const).prodMk continuous_const
  exact continuous_const.prodMk ((continuous_const.prodMk hc).prodMk continuous_const)

/-- Guarded kick at the canonical representative. At these points we have
continuity of the kick (so its formula agrees with the patched translation). -/
private theorem delta_canonical (h : P.Half s) {ζ : ℝ}
    (hc : CutOK h.q) (hp : h.p = h.q.panel ζ) (hg : Predict.Clear h.q.cuts ζ h.q.L⁻¹)
    (h₁ : ContinuousAt h.z (h.ref (Gr.atZeta _ ζ)))
    (h₂ : ContinuousAt h.z (h.bent h.q.deflection (Gr.atZeta _ ζ))) :
    h.q.missDelta s ζ = h.z (h.bent h.q.deflection (Gr.atZeta _ ζ)) -
      h.z (h.ref (Gr.atZeta _ ζ)) := by
  let k := fun z => h.z (h.bent h.q.deflection (Gr.atZeta _ z)) -
    h.z (h.ref (Gr.atZeta _ z))
  have he : h.q.kick s =ᶠ[nhds ζ] k := by
    filter_upwards [Metric.ball_mem_nhds ζ (inv_pos.mpr h.q.L_pos)] with z hz
    have he := hp.trans (hc.panel (hg.cell_eq (ζ' := z) ((dist_comm _ _).trans_lt hz)))
    dsimp only [Query.kick]
    rw [← he]
  have hb : Continuous (fun z => h.bent h.q.deflection (Gr.atZeta _ z)) :=
    h.continuous_ref.add continuous_const
  have hk : ContinuousAt k ζ :=
    (h₂.comp_of_eq hb.continuousAt rfl).sub
      (h₁.comp_of_eq h.continuous_ref.continuousAt rfl)
  rw [Query.missDelta, ite_eq_left (hk.congr he.symm)]
  exact he.self_of_nhds

variable {α : Type} {l : Filter α} {h : α → P.Half s} {g : α → Gr P.D.d}

/-- Frames over active panels, with guard on the dither. -/
structure Guarded (l : Filter α) (h : α → P.Half s) (g : α → Gr P.D.d) : Prop where
  query : Tendsto (fun i => (h i).q) l P.queries
  panel : ∀ᶠ i in l, (h i).p = (h i).q.panel (g i).zeta
  mem : ∀ᶠ i in l, g i ∈ box P.D.d
  clear : ∀ᶠ i in l, Predict.Clear (h i).q.cuts (g i).zeta (h i).q.L⁻¹

theorem Guarded.active (hg : Guarded l h g) : Active l h :=
  ⟨hg.query, hg.panel.mono fun _ hp => ⟨_, hp.symm⟩⟩

private theorem Guarded.canonical (hg : Guarded l h g) :
    Guarded l h (fun i => Gr.atZeta _ (g i).zeta) :=
  ⟨hg.query, hg.panel, hg.mem.mono
    (fun _ hm => atZeta_mem_box _ (bounds_of_box hm).2.2), hg.clear⟩

theorem Guarded.near_ref (hg : Guarded l h g) :
    Near l h g (fun i => (h i).ref (g i)) :=
  ⟨hg.active, hg.mem, by simp only [sub_self]; exact Tiny.zero⟩

theorem Guarded.near_bent (hg : Guarded l h g) {r : α → ℝ} (hr : Tiny l (scale h) r) :
    Near l h g (fun i => (h i).bent (r i) (g i)) := by
  refine ⟨hg.active, hg.mem, ?_⟩
  simp only [bent, add_sub_cancel_left]
  exact Tiny.zero.prod (Tiny.zero.prod
    ((hr.smul (Moderate.const (axis _ 1))).prod Tiny.zero))

theorem Guarded.near_turn (hg : Guarded l h g) :
    Near l h g (fun i => (h i).bent (h i).q.deflection (g i)) :=
  hg.near_bent (P.tiny_deflection.comp_tendsto hg.query)

/-- Formula for the miss translation using the *actual* group.
Remove a similarity at both the through and the bent reference;
we get exactly the two states in the canonical kick calculation. -/
theorem Guarded.delta (hg : Guarded l h g) (hs : P.ScreenOK) (hh : P.GoodHalf) :
    ∀ᶠ i in l, (h i).q.missDelta s (g i).zeta =
      (h i).z ((h i).bent (h i).q.deflection (g i)) - (h i).z ((h i).ref (g i)) := by
  filter_upwards [hg.query.eventually hs.cuts, hg.panel, hg.mem, hg.clear,
    (hh.estimates hg.canonical.near_ref).z.cd, (hh.estimates hg.canonical.near_turn).z.cd,
    (hh.estimates hg.near_ref).exact, (hh.estimates hg.near_turn).exact]
    with i hc hp hm hg h₁ h₂ ht hb
  rw [delta_canonical _ hc hp hg h₁.continuousAt h₂.continuousAt,
    ← hb.reset_z, ← ht.reset_z, reset_bent _ _ hm]
  have e := reset_bent (h i) 0 hm
  simp only [bent_zero] at e
  rw [e]

theorem Guarded.tiny_delta (hg : Guarded l h g) (hs : P.ScreenOK) (hh : P.GoodHalf) :
    Tiny l (scale h) (fun i => (h i).q.missDelta s (g i).zeta) :=
  ((hh.estimates hg.near_ref).z.tiny hg.near_turn.tiny).congr
    ((hg.delta hs hh).mono fun _ e => e.symm)

end Half

/-! ## Computing a miss -/

section
open NC

private theorem cheap_axis {κ α : Type} {S : Late κ α} (d i : ℕ) :
    Cheap S (fun _ => axis d i) := by
  refine Cheap.toLp_pi (p := 2) (z := fun _ => (axis d i).ofLp) (Cheap.pi fun j => ?_)
  simp only [axis_apply]
  split
  · exact Cheap.one
  · exact Cheap.zero

/-- Given the panel guard, compute the translation by evaluating the two ticket
conversions directly at canonical group. No linearization required. -/
theorem canTurnSpec (P : Problem) (hs : P.ScreenOK) (hh : P.GoodHalf) : P.CanTurn := by
  intro α S q ζ hq hζ hc s
  let h : α → P.Half s := fun i => ⟨q i, (q i).panel (ζ i)⟩
  let g := fun i => Gr.atZeta P.D.d (ζ i)
  have hg : Half.Guarded S.l h g :=
    ⟨hq.query, Eventually.of_forall fun _ => rfl,
      hc.mono fun _ hz => Half.atZeta_mem_box _ hz.1, hc.mono fun _ hz => hz.2⟩
  have ha : Half.Aware S h :=
    hs.aware hq hζ (hc.mono fun i hz => ⟨by
      have le := sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub ..).trans hz.1)
      exact le.trans (by norm_num), hz.2⟩)
  -- Canonical reference arguments.
  have gg : Cheap S g := Cheap.zero.pair (Cheap.one.pair hζ)
  have rt := hh.cheap_ticket ha hg.active
  have c : Cheap S (fun i => Seat.center P.D.p (g i)) :=
    (gg.pair Cheap.zero).pair Cheap.zero
  have r : Cheap S (fun i => (h i).ref (g i)) :=
    Cheap.zero.pair ((Cheap.zero.pair c).pair rt)
  -- Deflect before conversion to virtual coordinates.
  have d : Cheap S (fun i => (h i).q.deflection) := hq.cheap_w.sqrt
  have b : Cheap S (fun i => (h i).bent (h i).q.deflection (g i)) :=
    r.add (Cheap.zero.pair (Cheap.zero.pair ((d.smul (cheap_axis _ 1)).pair Cheap.zero)))
  have z₁ := hh.cheap_z ha hg.near_ref r
  have z₂ := hh.cheap_z ha hg.near_turn b
  -- No need to compute a continuity test; use the guard.
  exact ⟨(z₂.sub z₁).congr ((hg.delta hs hh).mono fun _ e => e.symm), hg.tiny_delta hs hh⟩

end

/-!
## Ticketing a turned flight

Given a half-flight lifted to a ticket with normal through accuracy on
everything, repeat after a miss kick of its virtual coordinate. Now the
same accuracy holds relative to the bent reference. This is just the
tame inverse function theorem: in virtual coordinates the target has
changed by exactly the amount the reference has changed.
-/

/-- Lift a tile to virtual coordinates with the prescribed levels. -/
@[expose] def Query.card (q : P.Query) (y : Tile P.D) : View P.D P.D.Z :=
  (q.e, (q.ang, y.1), y.2)

namespace Half
variable {s : Side} {α : Type} {l : Filter α} {h : α → P.Half s} {g : α → Gr P.D.d}
  {x : α → Args P.D}

theorem Active.terminal_sound (ha : Active l h) (ht : P.Terminals) :
    ∀ᶠ i in l, Terminal.Sound (h i).q (h i).p s (h i).dispatch := by
  filter_upwards [ha.query.eventually (ht s).sound, ha.panel] with i hs hp
  exact hs _ hp

theorem Near.z_small (hn : Near l h g x) (ht : P.Terminals) (hh : P.GoodHalf) :
    ∀ᶠ i in l, ‖(h i).z (x i)‖ ≤ (h i).q.a ^ (-1 / 8000 : ℝ) := by
  filter_upwards [hn.active.terminal_sound ht, (hh.estimates hn).exact] with i hs he
  rw [z_def]
  exact (hs.at_good he.called).small

private theorem virt_iso (hn : Near l h g x) (hh : P.GoodHalf) :
    TameIso 3 l (scale h) x (fun i => (h i).virt) := by
  -- The basepoint is moderate because it is near a reference.
  have dg : Moderate l (scale h) (fun i => g i - gb _) :=
    (Moderate.const 0.02).of_le (hn.mem.mono fun _ hi =>
      (dist_eq_norm ..).symm.trans_le hi)
  have mg : Moderate l (scale h) g := by growth [dg]
  have mc : Moderate l (scale h) (fun i => Seat.center _ (g i) : α → Seat P.D.p P.D.d) :=
    (mg.prod (Moderate.const 0)).prod (Moderate.const 0)
  have t := (hh.ticket hn.active).moderate (P.above_a.comp_tendsto hn.active.query)
  have mr : Moderate l (scale h) (fun i => (h i).ref (g i)) :=
    (Moderate.const 0).prod (((Moderate.const 0).prod mc).prod t)
  have hm : Moderate l (scale h) x := by growth [mr, hn.tiny]
  -- Augment twice.
  have he := hh.estimates hn
  have h₁ : TameFamily 3 l (scale h) (fun i => (x i).2)
      (fun i y => (h i).z ((x i).1, y)) :=
    ⟨by decide, hm.snd, he.z.section_right hm, he.dz⟩
  have h₂ : TameFamily 3 l (scale h) x
      (fun i y => (y.2.1, (h i).z y)) :=
    ⟨by decide, hm, (Tame.id hm).snd.fst.prod he.z, h₁.augment.regular⟩
  exact h₂.augment

private theorem solve_bound {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [CompleteSpace E]
    {a w : α → ℝ} {x : α → E} {y : α → F} {f : α → E → F}
    (t : TameIso 3 l a x f) (hw : Tiny l a w)
    (hy : ModLe l a (fun i => y i - f i (x i)) w) :
    ∃ x' : α → E, ModLe l a (fun i => x' i - x i) w ∧ ∀ᶠ i in l, f i (x' i) = y i := by
  have d := hw.of_modLe hy
  refine ⟨fun i => inverseNear (f i) (x i) (y i), ?_, (t.solve d).2⟩
  refine ModLe.trans ?_ ((t.inverse.tame.lip d).trans hy)
  apply ModLe.of_bound
  filter_upwards [t.left_at (x' := x) (by simp only [sub_self]; exact Tiny.zero)] with i he
  rw [he]

abbrev width (h : α → P.Half s) := fun i => (h i).q.w

/-- Ticket with through accuracy about a reference bent by `r`.
Width and scale in **own** units. -/
structure Card (l : Filter α) (h : α → P.Half s) (y : α → Tile P.D)
    (r : α → ℝ) (x : α → Args P.D) (n : α → ℕ) : Prop extends
    Guarded l h (fun i => (y i).1.gr) where
  virt : ∀ᶠ i in l, (h i).virt (x i) = (h i).q.card (y i)
  tiny : Tiny l (scale h) r
  close : ModLe l (scale h)
    (fun i => x i - (h i).bent (r i) (y i).1.gr) (width h)
  count : ModLe l (scale h)
    (fun i => (h i).count (n i) - (h i).refCount (y i).1.gr) (width h)

namespace Card

variable {y : α → Tile P.D} {r : α → ℝ} {n : α → ℕ}

theorem tiny_width (c : Card l h y r x n) : Tiny l (scale h) (width h) :=
  P.tiny_w.comp_tendsto c.query

theorem near (c : Card l h y r x n) : Near l h (fun i => (y i).1.gr) x :=
  ⟨c.active, c.mem, (c.tiny_width.of_modLe c.close).trans (c.near_bent c.tiny).tiny⟩

theorem flight (c : Card l h y r x n) (hh : P.GoodHalf) :
    FlightEstimates l h (fun i => (y i).1.gr) x n :=
  hh.flight c.near (c.tiny_width.of_modLe c.count)

/-- Ticket a turned flight in place of a through flight. -/
theorem turn (c : Card l h y (fun _ => 0) x n) (hs : P.ScreenOK) (hh : P.GoodHalf)
    {z : α → P.D.Z}
    (hz : ∀ᶠ i in l, z i = (y i).2 + (h i).q.missDelta s (y i).1.gr.zeta) :
    ∃ x', Card l h (fun i => ((y i).1, z i)) (fun i => (h i).q.deflection) x' n := by
  let g := fun i => (y i).1.gr
  let b := fun i => (h i).bent (h i).q.deflection (g i)
  let u := fun i => (h i).q.card ((y i).1, z i)
  have hb : Near l h g b := c.near_turn
  have he : ModLe l (scale h) (fun i => x i - (h i).ref (g i)) (width h) := by
    simpa only [bent_zero] using c.close
  -- Use through accuracy unchanged.
  have hu : ModLe l (scale h) (fun i => u i - (h i).virt (b i)) (width h) := by
    have he' := ((virt_iso c.near_ref hh).tame.lip c.near.tiny).trans he
    refine ((ModBoth.of_eventuallyEq ?_).1).trans he'
    filter_upwards [c.virt, hz, c.delta hs hh] with i e k d
    rw [e]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp only [b]; rw [bent_eq]; rfl
    · dsimp only [b]; rw [bent_eq]; rfl
    · change z i - (h i).z (b i) = (y i).2 - _
      rw [k, d, add_sub, sub_right_comm, add_sub_cancel_right]
      rfl
  obtain ⟨x', hx', hw⟩ := solve_bound (virt_iso hb hh) c.tiny_width hu
  exact ⟨x', c.toGuarded, hw, P.tiny_deflection.comp_tendsto c.query, hx', c.count⟩

end Card
end Half

/-! ## From terminal to middle

Opening up a ticket gives physical data we'll use: a terminal mark
(the cut point), a portion reaching the middle, a duration estimate,
and a comparison there to the straight-site prediction.
-/

@[expose] section
namespace Query

variable (q : P.Query) (s : Side)

/-- For quantities independent of the panel. -/
def blank : P.Half s := ⟨q, default⟩

def fromQuery := (q.blank s).dep

def ideal (g : Gr P.D.d) (r : ℝ) : Y (Option P.D.Ext) P.D.d :=
  let h := q.blank s
  h.sites (h.refCount g) (h.bent r g)

def traceSites (z : P.D.State) : Y (Option P.D.Ext) P.D.d :=
  let d := q.fromQuery s
  (P.t.report P.m d.L d.V z).1

def localPanel (y : Tile P.D) := q.panel y.1.gr.zeta

def dispatchAt (y : Tile P.D) := q.dispatch (q.localPanel y) s

def cap (y : Tile P.D) := (q.dispatchAt s y).permit.C

def cut (y : Tile P.D) := (q.dispatchAt s y).state (q.card y)

/-- A legitimate mark on the terminal cut. -/
structure Marked (y : Tile P.D) : Prop where
  sound : Terminal.Sound q (q.localPanel y) s (q.dispatchAt s y)
  good : ∃ w ∈ (q.dispatchAt s y).good, (q.dispatchAt s y).card w = q.card y

/-- Outwards to the middle. `τ` uses own flight units and physical-forward
sign; the flow for `K.Portion` uses encounter units. -/
abbrev ToMiddle (y : Tile P.D) (τ : ℝ) (z : P.D.State) :=
  K.Portion P.t P.m q.site s q.L (q.cap s y) τ
    (similarity q.V (q.cut s y)) (similarity q.V z)

end Query

variable {α : Type}

/-- Family of legitimate terminal marks. Supplies the stint to/from the processor.
See `Piece` for the half flight too. -/
structure Landed (l : Filter α) (q : α → P.Query) (s : Side) (y : α → Tile P.D) : Prop where
  query : Tendsto q l P.queries
  mark : ∀ᶠ i in l, (q i).Marked s (y i)

/-- Physical data exported by a ticket. Duration is signed in own flight
units. Straight comparison and actual middle reading are in **departure**
units. -/
structure Piece (l : Filter α) (q : α → P.Query) (s : Side) (y : α → Tile P.D)
    (r τ : α → ℝ) (z : α → P.D.State) : Prop extends Landed l q s y where
  mem : ∀ᶠ i in l, (y i).1.gr ∈ Half.box P.D.d
  portion : ∀ᶠ i in l, (q i).ToMiddle s (y i) (τ i) (z i)
  time : Tiny l (fun i => (q i).a)
    (fun i => τ i - s.time ((y i).1.gr.timeFactor * (q i).ownTime s / 2))
  trace : ModLe l (fun i => (q i).a)
    (fun i => (q i).traceSites s (z i) - (q i).ideal s (y i).1.gr (r i))
    (fun i => (q i).w)

end

namespace Half
variable {α : Type} {s : Side} {l : Filter α} {h : α → P.Half s}
  {x : α → Args P.D} {y : α → Tile P.D} {r : α → ℝ} {n : α → ℕ}

private theorem sites_bent (h : P.Half s) (g : Gr P.D.d) (r : ℝ) :
    (h.straight (h.refCount g) (h.bent r g)).1 = h.q.ideal s g r := by
  -- In the site prediction, the bent arguments used depend
  -- on nothing from the panel (even the ellipse ticket drops out).
  simp only [Query.ideal, bent_eq, straight, sites, refCount, Half.y,
    Args.c, Args.ticket, ticket, Query.blank, gain, dep]

private theorem Card.report (c : Card l h y r x n) (hh : P.GoodHalf) :
    ModLe l (scale h)
      (fun i => (h i).middle (n i) (x i) -
        (h i).straight ((h i).refCount (y i).1.gr) ((h i).bent (r i) (y i).1.gr)) (width h) := by
  -- Actual versus straight on actual arguments.
  have e := (c.flight hh).error.modLe
  have iw : ModLe l (scale h) (fun i => (h i).q.L⁻¹) (width h) := by
    apply ModLe.of_bound
    apply Eventually.of_forall
    intro i
    let q := (h i).q
    rw [Real.norm_of_nonneg (inv_pos.mpr q.L_pos).le, Real.norm_of_nonneg q.w_pos.le]
    exact q.w_L.trans (pow_le_of_le_one q.w_pos.le q.w_le_one (by decide))
  -- Straight versus straight at bent reference.
  let X := fun i => ((h i).count (n i), x i)
  have b := c.count.prod c.close
  have he := (hh.estimates (c.near_bent c.tiny)).straight.lip (x' := X)
    (c.tiny_width.of_modLe b)
  simpa only [X, sub_add_sub_cancel] using (e.trans iw).add (he.trans b)

private theorem mark_toMiddle (h : P.Half s) (y : Tile P.D) (x : Args P.D) (n : ℕ)
    (hp : h.p = h.q.localPanel y)
    (hv : h.virt x = h.q.card y)
    (hs : Terminal.Sound h.q h.p s h.dispatch)
    (he : h.Exact y.1.gr x) (hv' : h.Valid y.1.gr x n) :
    h.q.Marked s y ∧ h.q.ToMiddle s y (h.duration n x) (h.endpoint n x) := by
  obtain ⟨q, p⟩ := h
  change p = q.localPanel y at hp
  subst p
  refine ⟨⟨hs, _, he.called, (card_call _ _).trans hv⟩, ?_⟩
  have t := hv'.portion
  rw [hv] at t
  exact t

theorem Card.piece (c : Card l h y r x n) (ht : P.Terminals) (hh : P.GoodHalf)
    {z : α → P.D.State} (hz : ∀ᶠ i in l, z i = (h i).endpoint (n i) (x i)) :
    Piece l (fun i => (h i).q) s y r (fun i => (h i).duration (n i) (x i)) z := by
  have f := c.flight hh
  have h' : ∀ᶠ i in l, (h i).q.Marked s (y i) ∧ (h i).q.ToMiddle s (y i)
      ((h i).duration (n i) (x i)) (z i) := by
    filter_upwards [c.panel, c.virt, c.active.terminal_sound ht, (hh.estimates c.near).exact,
      f.valid, hz] with i hp hv hs he hv' e
    rw [e]
    exact mark_toMiddle _ _ _ _ hp hv hs he hv'
  obtain ⟨hm, hp⟩ := eventually_and.mp h'
  refine ⟨⟨c.query, hm⟩, c.mem, hp, f.duration, ModLe.trans ?_ (c.report hh)⟩
  apply ModLe.of_bound
  filter_upwards [hz] with i e
  rw [e, middle_def, ← sites_bent]
  refine le_trans ?_ (norm_fst_le _)
  simp only [Query.traceSites, Query.fromQuery, Prod.fst_sub, dep, Query.blank]
  exact le_rfl

end Half

namespace Query

@[expose] def work (q : P.Query) (s : Side) (y : Tile P.D) :=
  (q.dispatchAt s y).work

namespace Marked
variable {q : P.Query} {s : Side} {y y' : Tile P.D}

private theorem witness (m : q.Marked s y) :
    ∃ w ∈ (q.dispatchAt s y).good, (q.dispatchAt s y).card w = q.card y ∧ w.1 = q.e :=
  let ⟨_, h, e⟩ := m.good
  ⟨_, h, e, congrArg Prod.fst e⟩

theorem one_le_cap (m : q.Marked s y) : 1 ≤ q.cap s y :=
  m.sound.range.one_le

theorem small (m : q.Marked s y) : ‖y.2‖ ≤ q.a ^ (-1 / 8000 : ℝ) := by
  obtain ⟨w, h, e⟩ := m.good
  change ‖(q.card y).2.2‖ ≤ _
  rw [← e]
  exact (m.sound.at_good h).small

theorem stint (m : q.Marked s y) :
    Stint P.m q.V (q.work s y) (s == .future) (q.state (s == .future) y) (q.cut s y) := by
  obtain ⟨w, h, e, r⟩ := m.witness
  have t := (m.sound.at_good h).stint
  rw [r, e] at t
  exact t

theorem state_ok (m : q.Marked s y) :
    StateOK (q.enc (q.localPanel y)) P.m q.e
      (fun w => (q.dispatchAt s y).state (q.e, w)) (q.card y).2 := by
  obtain ⟨w, h, e, r⟩ := m.witness
  have t := (m.sound.at_good h).state_ok
  rw [r, e] at t
  exact t

theorem unique (m : q.Marked s y) (m' : q.Marked s y')
    (hp : q.localPanel y = q.localPanel y') (he : q.cut s y = q.cut s y') : y = y' := by
  obtain ⟨w, h, e, r⟩ := m.witness
  obtain ⟨w', h', e', r'⟩ := m'.witness
  unfold cut at he
  have d : q.dispatchAt s y = q.dispatchAt s y' :=
    congrArg (fun p => q.dispatch p s) hp
  rw [← d] at h' e' he
  rw [← e, ← e'] at he
  exact congrArg (fun w : View P.D P.D.Z => (w.2.1.2, w.2.2))
    (e.symm.trans ((m.sound.unique h h' (r.trans r'.symm) he).trans e'))

end Marked
end Query

namespace Landed
variable {α : Type} {l : Filter α} {q : α → P.Query} {s : Side} {y : α → Tile P.D}

theorem cap (m : Landed l q s y) (ht : P.Terminals) :
    OuterBound l (fun i => (q i).o) (fun i => (q i).cap s (y i)) := by
  obtain ⟨t, n, e⟩ := (ht s).table
  choose c hc using fun o =>
    (Set.finite_range (fun j : Fin (n o) => ‖(t o j).C‖)).bddAbove
  refine ⟨c, ?_⟩
  filter_upwards [m.query.eventually e] with i he
  obtain ⟨b, r⟩ := he ((q i).localPanel (y i)) ⟨_, rfl⟩
  unfold Query.cap Query.dispatchAt
  rw [r]
  exact hc _ ⟨⟨_, b⟩, rfl⟩

theorem work (m : Landed l q s y) (ht : P.Terminals) :
    Moderate l (fun i => (q i).a) (fun i => (q i).work s (y i)) := by
  let p := fun i => (q i).localPanel (y i)
  let g := gb P.D.d
  have hg : g ∈ Gr.box P.D.d := by
    simp only [g, gb, Gr.box, mem_prod, mem_Icc, Metric.mem_closedBall, dist_self]
    norm_num
  have h : Terminal.Near l q p s (fun _ => g) (fun i => (p i).call s g) :=
    ⟨m.query, Eventually.of_forall fun _ => ⟨_, rfl⟩, Eventually.of_forall fun _ => hg,
      by simp only [sub_self]; exact Tiny.zero⟩
  exact ((ht s).bounds h).work

theorem small (m : Landed l q s y) : ∀ᶠ i in l, ‖(y i).2‖ ≤ 1/4 := by
  have he : Tendsto (fun i => (q i).a ^ (-1 / 8000 : ℝ)) l (nhds 0) := by
    rw [neg_div]
    exact (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1 / 8000)).comp
      (P.tendsto_a.comp m.query)
  filter_upwards [m.mark, he.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))]
    with i hm hi
  exact hm.small.trans hi

end Landed

end OAI.MathematicalPhysics.NewtonianGravity.One.Problem
