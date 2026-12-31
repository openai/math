module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Wax.Warmth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Smear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Join.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx.RatesField
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Guarantee
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Permit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Geometry of the variable-width entrance sweep

At the entrance we do an axisymmetric short evolution to very high
accuracy. Away from the aperture it's helpful to be able to work even
on the H-diameter side operator, with more truncation ranks. We can do a
single sweep blending operator residuals which then pays for both. The
geometry and widths of the sweep are set up here.

* `win` is the sweep window; `gap` the sector, `rim` away from an aperture.
* `boxed` describes literally attaining warm widths; `framed` for a
  restricted depth range away from zero.
* `tied` is a deck convention for time, rotation, spectator periods.
* `Mask` for scalar cutoffs in this geometry, and `Clear` for fields
  like the equation residuals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Wax

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open T.Glide G Rotate Ultra ZoomCalc
open scoped Matrix

open Stage Silo Join

open scoped Doors RealArith

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [T.Glide.Early]
variable [AlmanacTables] [Script] [Zoom] [Desk] [Desk.Compact] [Scenario]

theorem regularCheap [Safe] : layout.ann.Regular (T.Glide.fee today.x today.page) :=
  letI := Scenario.calendar
  Safe.holds.regular 0 Calendar.today

theorem climate [Safe] : Wx.Climate today layout.ann :=
  ⟨_, by fare, regularCheap⟩

abbrev minY (d : ℝ) := max (0.78 * Wfee) (d / 2 + Wx.extra today)

abbrev win : Smear.Window where
  b := layout.ann
  l := 2e-20 * dial.Ldiam
  u := 1.94e-6 * dial.W
  dl := Ofee
  du := Wfee
  fee := today.f / today.page.v 243
  width := width today
  mv := today.x * c 170
  mt _ := 0.76 * Wfee
  mx d := minY d + d / 2
  my := minY

abbrev highGoal := aheadDay.year.P 31
abbrev rimGoal := aheadDay.year.P 2

abbrev sw : Smear.Sweep win where
  shifts := Round today.time.inherited today.time.slow
  l' := 1e-19 * dial.Ldiam
  t := 1.8e-6 * dial.W
  t' := 1.88e-6 * dial.W
  p := today.f * today.page.v 233.44
  q := 50 * highGoal

theorem walls :
    win.l ≤ 2e-20 * dial.Ldiam ∧ 2e-20 * dial.Ldiam ≤ win.l ∧
    win.u ≤ 1.94e-6 * dial.W ∧ 1.94e-6 * dial.W ≤ win.u ∧
    sw.l' ≤ 1e-19 * dial.Ldiam ∧ 1e-19 * dial.Ldiam ≤ sw.l' ∧
    sw.t ≤ 1.8e-6 * dial.W ∧ 1.8e-6 * dial.W ≤ sw.t ∧
    sw.t' ≤ 1.88e-6 * dial.W ∧ 1.88e-6 * dial.W ≤ sw.t' := by
  repeat' first | exact le_rfl | constructor

scoped macro &"rungs" " [" ts:term,* "]" : tactic => do
  let a : Array Lean.Term := #[← `(lengths)] ++ ts.getElems
  `(tactic| doors [$a,*])

theorem monotone_minY : Monotone minY := fun _ _ h =>
  max_le_max le_rfl (by gcongr)

theorem good [Safe] : win.Good where
  fee_pos := by fare
  regular := regularCheap.mono (by fare)
  pos := by rungs [walls]
  order := by rungs [walls]
  price_l := by dsimp only [win]; zprice [exactL]
  price_u := by dsimp only [win]; zprice [exactW]
  mv := by fare
  mono_t _ _ _ _ _ := le_rfl
  mono_y := monotone_minY.monotoneOn _
  mono_x _ _ _ _ h := add_le_add (monotone_minY h) (by gcongr)
  chain d hd := by
    rcases hd with ⟨(l : Wfee ≤ d), (u : d ≤ Ofee)⟩
    dsimp only [win, minY]
    have a : 1000000 * win.fee ≤ Wfee / 10 ∧
        Wx.extra today ≤ Wfee / 5 ∧ 0 ≤ Wx.extra today ∧
        2 * Ofee ≤ width today - win.fee := by fare
    dsimp only [win] at a
    have k : (0.78 * Wfee) ≤ minY d ∧
        d / 2 + Wx.extra today ≤ minY d ∧
        minY d ≤ d - Wfee / 10 :=
      ⟨le_max_left .., le_max_right .., max_le (by norm_num; rarith [a, l]) (by rarith [a, l])⟩
    unfold minY at k
    norm_num only at k ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rarith [a, l, u, k]

abbrev bottom := lowerShelf today

abbrev gap : Region := {X | wedge layout today X}

abbrev rim (j : K) : Region := gap ∩ {X | ¬ ap j X}

variable {X Y p : K4}

theorem corridor (z : X ∈ win.zone) :
    Fuzzy win.l (level X) ∧ Fuzzy (level X) win.u := z

theorem win_zone (z : X ∈ win.zone) : X ∈ zone := by
  change Fuzzy |level X| _
  rw [abs_of_pos (by rungs [walls, corridor z])]
  rungs [walls, corridor z]

theorem inside (z : X ∈ win.zone) : level X ∈ Wx.field today ∩ bottom :=
  ⟨win_zone z, z.1⟩

theorem gap_zone : gap ⊆ win.zone :=
  fun _ h => ⟨h.1.trans_left (by rungs [walls]), h.2⟩

theorem gap_iff (X) :
    X ∈ gap ↔ Fuzzy sw.l' (level X) ∧ Fuzzy (level X) win.u := Iff.rfl

theorem minY_lower (d) : 0.78 * Wfee ≤ win.my d := le_max_left ..

section
variable [Safe]

theorem chart_level (hp : p ∈ win.b.pocketBand) :
    level (win.b.pocketChart p) = p 2 := Door.level_chart regularCheap hp

theorem gap_sector : win.Sector sw.l' win.u gap where
  order := by rungs [walls]
  subset := gap_zone
  aperture := ⟨Set.univ, fun _ _ _ _ => Set.subset_univ _, fun p hp => by
    rw [gap_iff, chart_level hp, and_iff_left (Set.mem_univ _)]⟩

theorem rim_sector (j) : win.Sector sw.l' win.u (rim j) where
  order := gap_sector.order
  subset := Set.inter_subset_left.trans gap_zone
  aperture := by
    refine ⟨{y|¬ dial.Ap layout.ann j y}, ?_, fun p hp => ?_⟩
    · intro d hd y hy z hz h
      have k : today.nextDialPrices.Δ ≤ win.my d :=
        le_trans (by fare) (minY_lower d)
      exact hy (h.perturb posΔ.le exactΔ.low
        (by simpa only [neg_sub] using (hz.mono k).neg))
    · change (_ ∈ gap ∧ ¬ dial.Admit layout.ann j _) ↔ _
      rw [gap_iff, chart_level hp, Dial.admit_pocket regularCheap hp, and_assoc]
      rfl

end

abbrev band := win.b.pocketBand
abbrev chart := win.b.pocketChart
abbrev wf := Wx.field today
abbrev ww := Wx.warmWidths today

theorem kappa_le_width (x) : Wx.kappa today x ≤ ww x 2 := by
  have h : Wx.kappa today x / 2 + Wx.extra today ≤ Wx.warmRate today x := le_max_right ..
  change _ ≤ Wx.warmRate today x + Wx.kappa today x / 2
  rarith [h, show 0 ≤ Wx.extra today from by fare]

theorem kappa_split (x) : Low (ww x 2) x ∨ win.dl ≤ ww x 2 := by
  rcases (Wx.kappa_le today x).eq_or_lt with e|l
  · exact Or.inr (e.ge.trans (kappa_le_width _))
  · exact Or.inl ((Wx.low_kappa today l).mono (kappa_le_width _))

theorem safe_full : Wx.ZoneSafe today Set.univ := fun _ _ => Set.subset_univ _

section
variable [Safe]

theorem safe_bottom : Wx.ZoneSafe today bottom := by
  rintro x ⟨_, (h : Fuzzy win.l x)⟩ y k
  rcases kappa_split x with l|l
  · exact h.trans ((Fuzzy.refl _).perturb_right l k)
  · exact h.perturb_right good.price_l.low (k.mono l)

variable [SmearTheory]

theorem exact_price (hp : p ∈ band) (z : chart p ∈ win.zone) :
    ∃ d ∈ win.range, ExactPrice d (p 2) := by
  rw [← chart_level hp]
  exact SmearTheory.prices good z

theorem widths {d} (hp : p ∈ band) (z : chart p ∈ win.zone)
    (hd : ExactPrice d (p 2)) :
    ww (p 2) = win.widths d := by
  obtain ⟨d', r, e⟩ := exact_price hp z
  cases hd.uniq e
  unfold ww Wx.warmWidths Wx.warmRate
  rw [Wx.kappa_exact today hd, min_eq_right r.2]
  rfl

end

abbrev boxed (g : Bed) := WarmBox layout.ann today Set.univ g
abbrev framed (g : Bed) := WarmBox layout.ann today bottom g

variable {g h : Bed}

theorem boxed.framed (b : boxed g) : framed g where
  wx v p z := b.wx v p ⟨z.1, trivial⟩
  axial v x z := b.axial v x ⟨z.1, trivial⟩

theorem boxed.add (b : boxed g) (c : boxed h) : boxed (g + h) where
  wx v p z := (b.wx v p z).add (c.wx v p z)
  axial v x z θ := by
    simp only [Pi.add_apply, b.axial _ _ z, c.axial _ _ z, mul_add, add_mul]

theorem edit_support (h : sw.Fix g) {v} (ne : g v X ≠ 0) :
    X ∈ win.zone := by rungs [walls, h.support v X ne]

section
variable [Safe] [SmearTheory]

theorem wx (f : framed g) : win.HasWx g := by
  intro v p hp z d hd
  rw [← widths hp z hd]
  exact f.wx v p (chart_level hp ▸ inside z)

variable [Wx.SkyTheory]

theorem edit_box (f : sw.Fix g) : boxed g where
  axial v x _ := f.deck.axial v x trivial
  wx v p l := by
    have hp : p ∈ band := climate.air.band l.1
    by_cases z : chart p ∈ win.zone
    · obtain ⟨d, _, e⟩ := exact_price hp z
      change Hol _ (_ ×ˢ box (ww (p 2)) p)
      rw [widths hp z e]
      exact f.wx v p hp z d e
    · refine (Hol.const 0).congr ?_
      rintro ⟨v', q⟩ ⟨_, hq⟩
      symm
      by_contra k
      exact SmearTheory.box_outside good hp z (kappa_split _) q hq
        (climate.air.band (climate.air.warm_eq l.1 _ (hq 2)).1) (edit_support f k)

end

/-! ## Deck conventions -/

abbrev tied := Prism.Deck group

theorem edit_tied (f : sw.Fix g) : tied g := by
  intro v v' t z j X
  have e := f.deck.period v (AxK.rot z X) trivial _ _ j.round
  unfold Prism.X Prism.M
  rw [Iso.pos_az_eq, Iso.m_az, Iso.azMat_eq_rotM, ← f.deck.axial v X trivial, ← e, add_sub_cancel]

theorem tied.add (a : tied g) (b : tied h) : tied (g + h) := by
  intro v v' t z j X
  rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, a j, b j, mul_add, add_mul]

theorem tied.deck (a : tied g) (f : framed g) : Smear.Deck sw.shifts win.zone g where
  period v X _ s t e := by
    have j : group.Jump v (v + s) t 0 :=
      ⟨by rwa [add_sub_cancel_left], by simp⟩
    simpa [Prism.X, Prism.M, Iso.pos_az_shift] using a j X
  axial v X z := f.axial v X (inside z)

abbrev castSky (g : Bed) (v : K) : MF := fun x => KC.cmat (g v x)

omit [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [T.Glide.Early]
  [AlmanacTables] [Script] [Desk] [Desk.Compact] [Scenario] in
theorem pull_iff_push (v v' t z) :
    (Iso.az t z).pull (castSky g v') = castSky g v ↔
    Peel.Pushes t z (g v) (g v') := by
  rw [Iso.pull_eq_iff]
  refine forall_congr' fun x => ?_
  rw [← KC.cmat_injective.eq_iff (a := g v' _), KC.cmat_mul, KC.cmat_mul, KC.cmat_transpose]
  rfl

theorem tied_iff :
    tied g ↔ ∀ a d, early a → turnBed g (a + d) = turnBed g d := by
  change tied g ↔ ∀ a d, early a →
    (a + d).turn.pull (castSky g _) = d.turn.pull (castSky g _)
  constructor
  · intro h a d ha
    have pose : (a + d).turn = d.turn.trans a.turn := by rw [add_comm, Sky.turn_add]
    have j : a.turn.pull (castSky g ((a + d) 2)) = castSky g (d 2) :=
      (pull_iff_push ..).mpr (h (early_jump ha d))
    rw [pose, Iso.pull_trans, j]
  · intro h v v' t z j
    have e := h _ (.rest v) (jump_beat j)
    rw [Pi.add_apply, Sky.turn_add, Sky.turn_rest, Iso.pull_trans,
      Iso.pull_ident, Iso.pull_ident, Sky.rest_two] at e
    change (Iso.az t z).pull (castSky g (v' - v + v)) = _ at e
    rw [sub_add_cancel] at e
    exact (pull_iff_push ..).mp e

/-! ## Masks and covered equation fields -/

abbrev skyBox (v : K) (p : K4) := disc win.mv v ×ˢ box (ww (p 2)) p

abbrev atBox {Y : Type} (g : K → K4 → Y) (q : K × K4) := g q.1 (chart q.2)

structure Mask (a : K4 → K) : Prop extends Tap win.width a where
  wx (v p) : p 2 ∈ wf → Hol (fun q => a (chart q.2)) (skyBox v p)

variable {a b : K4 → K}

theorem Mask.compl (m : Mask a) : Mask (1 - a) where
  toTap := m.toTap.compl
  wx v p z := .sub (.const 1) (m.wx v p z)

theorem Mask.mul (m : Mask a) (n : Mask b) : Mask (a * b) where
  toTap := m.toTap.mul n.toTap
  wx v p z := (m.wx v p z).mul (n.wx v p z)

section
variable [Safe]

theorem mask_angle [RawTheory] [TurnTheory] {j} (v : Visage layout.ann today j a) : Mask a where
  range := v.range
  steady t θ x := v.period x t θ
  toUniformZ := v.uniform.mono (by fare)
  wx w p z := TurnTheory.warm_joint climate (fun _ => a) _ z
    ((v.uniform.hol _).comp Hol.id.snd fun _ hh => (mem_disc.mp hh).snd.mono (by fare))

variable [Wx.SkyTheory]

theorem wx_move (hp : p 2 ∈ wf) {v q} (hq : q ∈ skyBox v p) :
    q.2 2 ∈ wf ∧ High Wfee (q.2 2 - p 2) :=
  ⟨(climate.air.warm_eq hp _ (hq.2 2)).1, (hq.2 2).mono
    ((climate.air.le_kappa hp).trans (kappa_le_width _))⟩

theorem pocket_level (hp : p 2 ∈ wf) : level (chart p) = p 2 :=
  chart_level (climate.air.band hp)

theorem wx_chart (hp : p 2 ∈ wf) {v q} (hq : q ∈ skyBox v p) :
    chart q.2 ∈ zone ∧ High Wfee (level (chart q.2) - p 2) := by
  change level (chart q.2) ∈ wf ∧ _
  rw [pocket_level (wx_move hp hq).1]
  exact wx_move hp hq

theorem mask_tap [ElemTheory] {α β : K}
    (t : Tap win.width (tap α β)) (l : Low Wfee (β - α)) :
    Mask (tap α β) where
  toTap := t
  wx v p hp := by
    refine ((hol_smoothTransition ((p 2 - α) * (β - α)⁻¹)).comp
      (((Hol.id.snd.apply 2).sub (.const α)).mul (.const (β - α)⁻¹))
      (U := skyBox v p) ?_).congr ?_
    · intro q hq
      rw [mem_disc, ← sub_mul, sub_sub_sub_cancel_right]
      exact ((wx_move hp hq).2.mul_price l.inv).mono (by rarith)
    · intro q hq
      dsimp only
      rw [tap, pocket_level (wx_move hp hq).1, div_eq_mul_inv]

end

section
variable [Warden.Entry]

private theorem tap_far {x : K} (k : |x| ≤ 4 * dial.Hdiam) :
    |x| ≤ layout.ann.a * layout.ann.wide / 2 := by
  have l : Low today.x (layout.ann.a * layout.ann.wide / 2) := by
    zprice [regular.a.pos, regular.a.inv, regular.wide.pos, regular.wide.inv]
  have hh : High today.x (4 * dial.Hdiam) :=
    (show Price Wfee _ from by zprice [exactH]).high (by fare)
  have e := (le_abs_self _).trans_lt (hh.abs_lt l)
  rw [abs_of_pos (half_pos (mul_pos regular.a.pos regular.wide.pos))] at e
  exact k.trans e.le

variable [Safe] [Wx.SkyTheory] [ElemTheory] [Warden.RepairTheory]

theorem mask_pos {α β : K}
    (ok : 1e-21 * dial.W ≤ α ∧ ¬ Fuzzy β α ∧ β ≤ dial.Hdiam) :
    Mask (tap α β) := by
  have l : Low Wfee α := (Fuzzy.of_le ok.1).low (by rungs []) (by zprice [exactW])
  exact mask_tap ((tapW ok).mono (by fare))
    fun h => ok.2.1 ((Fuzzy.refl _).perturb l h)

abbrev backside := tap (-(2.8 * dial.Hdiam)) (-(2.7 * dial.Hdiam))

theorem mask_back [RawTheory] : Mask backside := by
  have l : Low Wfee (-(2.7 * dial.Hdiam) - -(2.8 * dial.Hdiam)) := by
    intro h
    have k := (Fuzzy.refl (-(2.8 * dial.Hdiam))).perturb (by zprice [exactH]) h
    rw [Fuzzy.neg_iff] at k
    exact (show ¬ Fuzzy _ _ from by rungs []) k
  refine mask_tap ⟨?_, fun _ => ⟨K.smoothTransition.nonneg _, K.smoothTransition.le_one _⟩,
    fun _ _ _ => by unfold tap; rw [level_turn]⟩ l
  exact (Warden.RepairTheory.ramp regular (tap_far (by
    rw [abs_neg, abs_of_pos (by rungs [])]
    rungs [])) (by
      rw [add_sub_cancel]
      apply tap_far
      rw [abs_neg, abs_of_pos (by rungs [])]
      rungs []) (by fare) l.inv).mono (by fare)

end

theorem backside_one (z : X ∈ zone) : backside X = 1 := by
  refine tap_one (neg_lt_neg (by rungs [])) (neg_le.mp ?_)
  rungs [z, neg_le_abs (level X)]

structure Clear (g : Bed) : Prop where
  framed : framed g
  tied : tied g
  symm (v x) : (g v x).IsSymm
  lifts : Lifts (Function.uncurry g)

theorem Clear.reg [Safe] [SmearTheory] (h : Clear g) : win.Reg g :=
  ⟨wx h.framed, fun v x _ => h.symm v x, h.lifts.mono (Set.subset_univ _)⟩

theorem Clear.deck (h : Clear g) : Smear.Deck sw.shifts win.zone g :=
  h.tied.deck h.framed

theorem Clear.sub (bg : Clear g) (bh : Clear h) : Clear (g - h) where
  framed := {
    wx v p z := (bg.framed.wx v p z).sub (bh.framed.wx v p z)
    axial v x z θ := by
      simp only [Pi.sub_apply, bg.framed.axial _ _ z, bh.framed.axial _ _ z, mul_sub, sub_mul] }
  tied := by
    intro v v' t θ j X
    simp only [Pi.sub_apply, bg.tied j, bh.tied j, mul_sub, sub_mul]
  symm v x := (bg.symm v x).sub (bh.symm v x)
  lifts := bg.lifts.sub bh.lifts

abbrev cut (a : K4 → K) (g : Bed) : Bed := fun v x => a x • g v x

theorem Clear.cut (bg : Clear g) (m : Mask a) : Clear (cut a g) where
  framed := {
    wx v p z := (m.wx v p z.1).smul (bg.framed.wx v p z)
    axial v x z θ := by
      have e := m.steady 0 θ x
      rw [turn_zero_eq] at e
      simp only [Wax.cut, e, bg.framed.axial _ _ z, mul_smul_comm, smul_mul_assoc] }
  tied := by
    intro v v' t θ j X
    have e : a (Prism.X t θ X) = _ := m.steady t θ X
    simp only [Wax.cut, e, bg.tied j, mul_smul_comm, smul_mul_assoc]
  symm v x := (bg.symm v x).smul _
  lifts := (m.lifts.comp LiftsOn.id.snd (Set.mapsTo_univ _ _)).smul bg.lifts

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Wax
