module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Turn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx.RatesField
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.GeoScallopsVisor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DClipBreezeAction
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DScopeRates
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Transfer sky widths

Warm widths over nearly constant-depth regions are equivalent to
the probe test on the rotating family. See `dann` on apertures before
precompensation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open T.Glide G Rotate Ultra ZoomCalc
open scoped Matrix

namespace Turning
open scoped XPay
section Width
variable [Zoom]

theorem arc_cmat {f : K → RM} (h : Arc f) : Arc (fun t => KC.cmat (f t)) :=
  arc_matrix_iff.mpr fun i j => (arc_matrix_iff.mp h i j).ofK

variable [ElemTheory]

theorem uniformMF {g : K → MF} {m} {w} (hw : 0 ≤ w)
    (h : UniformZ w (Function.uncurry g)) (far : ∀ v x, 6 ≤ Hall.radius x → g v x = m) :
    UniformZ w (Function.uncurry (turnMF g)) := by
  have rot := Breeze.width h far hw
  constructor
  · have a : Lifts (fun p : Sky × K4 => p.1.turn.mc) :=
      .matrix fun _ _ => ((Iso.azMat_lifts (LiftsOn.id.fst.apply 1)).entry _ _).ofK
    exact LiftsOn.mul (LiftsOn.mul (.matrix fun _ _ => a.entry _ _) rot.lifts) a
  intro p c hc piv
  have a : Arc (fun t => (c t).1.turn.mc) :=
    arc_cmat (Iso.azMat_arc (y := p.1 1) (hc.fst.apply _) fun t ht =>
      (((show High w (_ - p) from piv ht).fst).apply 1).mono hw)
  exact Arc.mul (Arc.mul (arc_matrix_iff.mpr fun _ _ => arc_matrix_iff.mp a _ _)
    ((rot.hol p).arc hc piv)) a

theorem uniformBed {g : K → Cloth K} {m} {w} (hw : 0 ≤ w)
    (h : UniformZ w (Function.uncurry g)) (far : ∀ v x, 6 ≤ Hall.radius x → g v x = m) :
    UniformZ w (Function.uncurry (turnBed g)) :=
  uniformMF hw
    ⟨.matrix fun _ _ => (h.lifts.entry _ _).ofK, fun p => (h.hol p).cmat⟩
    fun _ _ e => congrArg KC.cmat (far _ _ e)

end Width

section Axial

variable [Zoom]

theorem turn_iff (g : K → Cloth K) (a : Sky) (x : K4) (h : RM) :
    turnBed g a x = KC.cmat h ↔
      g (a 2) (a.turn.pos x) = AxK.rotM (a 1) * h * (AxK.rotM (a 1))ᵀ := by
  rw [← KC.cmat_injective.eq_iff (a := g _ _), KC.cmat_mul, KC.cmat_mul,
    KC.cmat_transpose, ← Iso.azMat_eq_rotM]
  change a.turn.unmat (KC.cmat (g (a 2) (a.turn.pos x))) = _ ↔ _ = a.turn.mat _
  constructor
  · intro e
    rw [← e, Iso.mat_unmat]
  · intro e
    rw [e, Iso.unmat_mat]

/-- Time-sky motion converted to pocket units. -/
def move (b : Ann K) (t : K) : K4 → K4 := slide (t / b.red / b.pocketUnit) 0

theorem move_two (b : Ann K) (t) (p) : move b t p 2 = p 2 := add_zero _

theorem chart_move {b : Ann K} {w} (h : b.Regular w) (t : K) {p}
    (hp : p ∈ b.pocketBand) :
    b.pocketChart (move b t p) = (Iso.az t 0).pos (b.pocketChart p) := by
  have r : b.pocket (move b t p) = slide t 0 (b.pocket p) := by
    simp only [move, Ann.pocket, slide]
    funext i; fin_cases i <;> simp
    rw [add_mul, div_mul_cancel₀ _ h.pocketUnit_pos.ne', add_mul, div_mul_cancel₀ _ h.red_pos.ne']
  simp only [Ann.pocketChart, Function.comp_apply]
  rw [r, h.chart_slide hp, Iso.pos_az_eq]

theorem arc_move {b : Ann K} {a : K → K} {p : K → K4} (ha : Arc a) (hp : Arc p) :
    Arc (fun t => move b (a t) (p t)) := by
  simp only [move, slide, div_eq_mul_inv]
  refine hp.add (arc_pi_iff.mpr fun i => ?_)
  fin_cases i
  · exact (ha.mul (.const _)).mul (.const _)
  · exact .const 0
  · exact .const 0
  · exact .const 0

theorem box_move {b : Ann K} {a a' : K} {p q : K4} {w}
    (h : High (w 0) ((a' - a) / b.red / b.pocketUnit)) (m : q ∈ box w p) :
    move b a' q ∈ box w (move b a p) := by
  rw [sub_div, sub_div] at h
  intro i
  simp only [move, slide, Pi.add_apply]
  fin_cases i
  · rw [add_sub_add_comm]
    exact (m _).add h
  all_goals simpa using m _

end Axial

section Warm
variable [Request] [Design] [Forecast] [Zoom] [Wx.SkyTheory]
  {y : Slip} {b : Ann K} (h : Wx.Climate y b) {S : Set K} (s : Wx.ZoneSafe y S)
include h

include s in
theorem depth {p : K4} (hp : p 2 ∈ Wx.field y ∩ S) {q : K4}
    (hq : q ∈ box (Wx.warmWidths y (p 2)) p) :
    q 2 ∈ Wx.field y ∩ S ∧ Wx.warmWidths y (q 2) = Wx.warmWidths y (p 2) := by
  obtain ⟨a, _, e⟩ := h.air.warm_eq hp.1 _ (hq 2)
  exact ⟨⟨a, s _ hp (hq 2)⟩, e⟩

variable {g : K → Cloth K}

theorem nod {p : K4} (hp : p 2 ∈ Wx.field y ∩ S) (w : WarmBox b y S g) (a : Sky) :
    turnBed g a (b.pocketChart p) =
    KC.cmat (g (a 2) (b.pocketChart (move b (a 0) p))) := by
  have pb := h.air.band hp.1
  have pd : move b (a 0) p 2 ∈ Wx.field y ∩ S := by rwa [move_two]
  have pm := h.air.band pd.1
  obtain ⟨_, _, hr⟩ := h
  rw [turn_iff, Sky.turn, ← add_zero (a 0), ← zero_add (a 1), Iso.az_add, Iso.pos_trans]
  rw [← chart_move hr _ pb, Iso.pos_az_rot, add_zero, zero_add]
  exact w.axial _ _ ((Door.level_chart hr pm).symm ▸ pd) _

include s in
theorem test (w : WarmBox b y S g) :
    Wx.Test b (Wx.warmOn y S) (turnBed g) := by
  rw [Wx.warmOn_test]
  intro a p hp
  let q (t) := move b (a t 0) (p t)
  have z : p 0 2 ∈ Wx.field y ∩ S := hp.zone.1
  have zq : q 0 2 ∈ Wx.field y ∩ S := by unfold q; rwa [move_two]
  have hol := w.wx (a 0 2) _ zq
  have ac : Arc (fun t => (a t 2, q t)) := by
    exact (hp.fair.arc.apply 2).pair (arc_move (hp.fair.arc.apply 0) hp.arc)
  refine (arc_cmat (hol.arc ac ?_)).congr ?_
  · intro t ht
    refine ⟨hp.fair.pass ht, ?_⟩
    unfold q; rw [move_two]
    exact box_move (hp.fair.time ht) (hp.move ht)
  · intro t ht
    have d := (depth h s z (hp.move ht)).1
    exact (nod h d w (a t)).symm

include s in
theorem test_box (t : Wx.Test b (Wx.warmOn y S) (turnBed g))
    (v) (p : K4) (hp : p 2 ∈ Wx.field y ∩ S) :
    Hol (fun q : K × K4 => g q.1 (b.pocketChart q.2))
      (disc (y.x * c 170) v ×ˢ box (Wx.warmWidths y (p 2)) p) := by
  intro k hk hd
  obtain ⟨m, n⟩ := hd zero_mem_delta
  obtain ⟨hz, e⟩ := depth h s hp n
  have r : Arc (fun u => turnBed g (.rest (k u).1) (b.pocketChart (k u).2)) := by
    refine Wx.warmOn_test.mp t ⟨⟨?_, ?_, ?_, ?_⟩, hk.snd, ⟨hz, le_rfl⟩, ?_⟩
    · refine arc_pi_iff.mpr fun i => ?_
      fin_cases i
      · exact .const 0
      · exact .const 0
      · exact hk.fst
    · intro u _
      simp only [Sky.rest_zero_coord, sub_self, zero_div]
      exact .zero
    · intro u _ h
      exact (h trivial).elim
    · intro u hu
      change (k u).1 ∈ disc (y.x * c 170) (k 0).1
      rw [disc_eq m]
      exact (hd hu).1
    · intro u hu
      change (k u).2 ∈ box (Wx.warmWidths y ((k 0).2 2)) (k 0).2
      rw [e, box_eq n]
      exact (hd hu).2
  refine arc_matrix_iff.mpr fun i j => ?_
  exact (arc_matrix_iff.mp r i j).re.congr fun _ _ => by simp

omit h [Request] [Design] [Forecast] [Wx.SkyTheory] in
theorem unmat (a : Sky) {r : ℝ} {m : KM} (p : Price r m) :
    Price r (a.turn.unmat m) := by
  have f : Price 0 (Iso.azMat (a 1)) := by
    intro i j
    simp only [Iso.azMat, Matrix.of_apply]
    split
    · exact .one
    · exact .one
    · exact .cos _
    · exact .cos _
    · exact .sin _
    · exact (.neg (.sin _))
    · exact .zero
  have k : Price 0 a.turn.mc := f.cmat
  have kt : Price 0 a.turn.mcᵀ := fun i j => k j i
  simpa only [Iso.unmat, zero_add, add_zero] using (kt.mul p).mul k

include s in
theorem warmBox [ArcTheory] {r} (p : ∀ v x, b.level x ∈ Wx.field y ∩ S → Price r (g v x))
    (t : Wx.Test b (Wx.warmOn y S) (turnBed g)) : WarmBox b y S g where
  wx := test_box h s t
  axial v x hx z := by
    have bx := h.air.tube hx.1
    obtain ⟨_, _, hr⟩ := h
    obtain ⟨q, hq, rfl⟩ := Door.exists_pocket hr bx
    have qb := Door.level_chart hr hq
    have cost (z : K) : Price r (turnBed g ![0, z, v] (b.pocketChart q)) := by
      refine unmat _ (p v _ ?_).cmat
      rw [Sky.turn, Iso.pos_az_eq, Ann.level, hr.pitch_time, hr.pitch_rot]
      exact hx
    rw [qb] at hx
    have r := t.axis (Wx.warmRate_mem y S (q 2)) trivial ⟨hx, le_rfl⟩ 0 v cost z 0

    have ev : ![0, 0, v] = Sky.rest v := by funext i; fin_cases i <;> rfl
    rw [ev, turnBed_rest] at r
    rw [← Iso.pos_az_rot]
    exact (turn_iff g ![0, z, v] _ _).mp r

/-! ## Uniform openings -/

theorem joint {X : Type} [Arcs X] (f : K → K4 → X) (v) {p : K4}
    (hp : p 2 ∈ Wx.field y)
    (reg : Hol (Function.uncurry f) (disc (0.759 * y.nextDialPrices.W) (v, b.pocketChart p))) :
    Hol (fun q : K × K4 => f q.1 (b.pocketChart q.2))
      (disc (y.x * c 170) v ×ˢ box (Wx.warmWidths y (p 2)) p) := by
  obtain ⟨chart, m⟩ := h.air.warm_box_chart hp
  have cheap : 0.759 * y.nextDialPrices.W ≤ y.x * c 170 := by
    simp only [Slip.nextDialPrices, Dial.fees, Bool.false_eq_true, ↓reduceIte]
    xpay y.pos []
  intro a ha d
  refine reg.arc (ha.fst.pair (chart.arc ha.snd (fun _ e => (d e).2))) ?_
  intro t ht
  have u : High _ ((a t).1 - v) := (d ht).1
  exact (u.mono cheap).pair (m (d ht).2)

end Warm

theorem visage [Request] [Design] [Forecast] [Zoom] [VisorTheory] {y b j}
    (h : Wx.Climate y b) (pos : 0 ≤ j) : ∃ β, Visage b y j β := by
  obtain ⟨w, e, g⟩ := h
  obtain ⟨φ, hφ⟩ := VisorTheory.visor g y.nextLadder.Δ_pos y.nextScale.Δ_pos y.nextScale.Δ.low pos
  obtain ⟨β, hβ⟩ := VisorTheory.drape g y.nextLadder.Δ_pos.le hφ.uniform hφ.range hφ.turn hφ.rev
  have wp : y.nextDialPrices.Δ + 2 * w ≤ y.x := by
    simp only [Slip.nextDialPrices, Dial.fees]
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left e (by norm_num))).trans
    xpay y.pos []
  have e' : 3 * w < y.nextDialPrices.W := by
    simp only [Slip.nextDialPrices, Dial.fees, Bool.false_eq_true, ↓reduceIte]
    apply (mul_le_mul_of_nonneg_left e (by norm_num)).trans_lt
    xpay y.pos []
  refine ⟨β, ⟨hβ.uniform.lifts, fun x =>
    (hβ.uniform.hol x).mono fun _ h => High.mono h wp⟩, hβ.range, ?_, ?_, ?_⟩
  · intro x t z; rw [Iso.pos_az_eq, hβ.time, hβ.rot]
  · rintro x h ⟨q, hq, rfl, ap⟩
    rw [Ann.level, g.pitch_chart hq] at h
    have p := h.price (abs_nonneg _)
      (show Price y.nextDialPrices.W _ by ezprice [y.nextScale.Hdiam])
    have quiet := Door.quiet (t := q 2) g (by
      ezprice + sign [p, e', g.a.pos, g.a.inv, g.quiet.pos, g.quiet.inv, y.nextLadder.W_pos])
    rw [hβ.near q (g.quiet_near quiet), hφ.on ap]
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := g.onto (hβ.support hx)
    exact ⟨q, hq, rfl, hφ.support
      (((hβ.range _).1.lt_of_ne (Ne.symm hx)).trans_le (hβ.mul q hq)).ne'⟩

end Turning

public theorem turnTheory [ElemTheory] [ArcTheory] [VisorTheory] [Wx.SkyTheory] : TurnTheory where
  uniform_turnMF := Turning.uniformMF
  uniform_turnBed := Turning.uniformBed
  test h s w := Turning.test h s w
  box h s p := Turning.warmBox h s p
  visage := Turning.visage
  warm_joint h f v _ hp := Turning.joint h f v hp

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Campaign.turnTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign
