module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.ChamberCriterion
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.Canteen
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Ports.Timing
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
import OAI.Analysis.AsymptoticField.Pushforward
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Turn
import OAI.Analysis.AsymptoticField.MovingDomain.MatrixBoundsOnArcs

/-!
# Registering solver pantries

On a non-K station the apron workspace is just the full station
workspace, prices use all spatial shifts, and we don't impose
angle-blindness or stellar conditions. Generic mechanism building
the calendar given the world coordinates matched to the desk ledger.
-/

open OAI.Analysis.AsymptoticField GaugeSpace
open SeparatedParameters
open SmoothRepresentative
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace PressureFeedback

open PressureFeedback NonlinearStack Analysis.AsymptoticField
open scoped FastCol Matrix Matrix.Norms.Elementwise

open HarmonicTransfer (FarApart)

open Real (exp log) in
lemma diagonal_rate [Scale] {d} (hd : 0 < d) (j) :
    ‖![Geo.rod d, Geo.rod d, ((Geo.rod d) ^ 2)⁻¹] j‖ =
      exp ((1 + LayerSplice.tilt j : ℤ) * log d) := by
  fin_cases j <;> simp +decide [LayerSplice.tilt, Geo.norm_rod hd, Real.exp_log hd]
  rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hd, sq]

namespace AppointmentBook

open MovingDomain StressInverse
open Real (log exp)
variable [Scale] [p : Params]
    {I : Type} [Fintype I] [DecidableEq I]

/-- The mere time bandwidth in box coordinates can be taken
arbitrarily expensive — not a price in this computation.
Choose together for finitely many campaigns. -/
def Admits (d : ProbeBudget) (b : ℝ) :=
  0 ≤ b ∧ ∀ t ∈ d.U, exp (-b) ≤ d.clock.span t

theorem admits {d : ProbeBudget} (h : d.Climate) : ∀ᶠ b in atTop, Admits d b := by
  obtain ⟨r, hr, lo⟩ := h.layout.ok.clock.lower
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (- log r)] with b hb h'
  exact ⟨hb, fun t ht => le_trans ((Real.le_log_iff_exp_le hr).mp (neg_le.mp h')) (lo t ht)⟩

structure Appointment (d : ProbeBudget) (w : World I) : Prop where
  climate : d.Climate
  tier : d.tier ≠ .K
  U : w.U = d.U
  floor : w.U ×ˢ w.W = d.D
  start : w.start = d.launch
  cap (t v) : w.dx * v = d.L.cap t v
  admits : Admits d w.bt
  da (k) : 0 < w.da k
  op : OpenRep w.W
  ne : w.W.Nonempty

/-- Depth rate for solver gauges. -/
def depth (d : ProbeBudget) (t : 𝓡) :=
  if d.tier = .E then log (d.depth t) else 0

def store (d : ProbeBudget) (w : World I) (r : 𝓡 → ℝ) : Pantry w :=
  w.pantry d.L d.stars d.pier (fun _ => True) r 0

abbrev pantry (d : ProbeBudget) (w : World I) := store d w (depth d)

namespace Appointment

variable {d : ProbeBudget} {w : World I} (h : Appointment d w)
include h

section
omit [Fintype I] [DecidableEq I]

theorem era : d.eraLedger = d.L := by
  unfold ProbeBudget.eraLedger
  rw [← (h.climate.layout.nonK h.tier).2.1]
  rfl

theorem launch : d.launch ∈ w.U := h.U.symm ▸ h.climate.timing.start

theorem epoch : Epoch d.L d.launch d.pier d.stars := h.era ▸ h.climate.layout.epoch

theorem norm [FarApart] {t} (ht : t ∈ w.U) : ‖t‖ ≤ 1 :=
  Ports.norm_hours (h.climate.timing.hours (h.U ▸ ht))

theorem move {t} (ht : t ∈ w.U) {x} (hx : x ∈ w.W) {v}
    (hv : v ∈ (Ledger.pet d.L) t) : x + v ∈ w.W := by
  have sq : (t, x + v) ∈ d.D := h.climate.layout.ok.mem (p := (t, x))
    (h.floor.subset ⟨ht, hx⟩)
    ⟨h.epoch.ok.clock.refl (h.U.subset ht), by simpa [Ledger.pet] using hv⟩
  rw [← h.floor] at sq
  exact sq.2

theorem world [FarApart] : w.OK where
  bt := h.admits.1
  dx i := by
    rw [← mul_one w.dx, h.cap 0]
    change 0 < StressInverse.cap _ _ _ _
    unfold StressInverse.cap
    rw [Pi.one_apply, mul_one]
    split <;> exact cpowN_pos _
  da := h.da
  start := h.start.symm ▸ h.launch
  ord := h.U.symm ▸ h.epoch.connected
  span t ht := by
    rw [h.start, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le (h.norm ht) ((norm_neg _).trans_le (h.norm h.launch)))
  u_add {t s} ht hs := by
    rw [h.U] at ht ⊢
    apply h.epoch.ok.clock.mem ht
    rw [Clock.same, add_sub_cancel_left]
    exact hs.le.trans (h.admits.2 _ ht)
  w_add hx hy := by
    rw [h.cap d.launch] at hy
    exact h.move h.launch hx hy
  ne := h.ne

theorem theater [FarApart] : w.Theater d.L d.stars d.pier where
  world := h.world
  epoch := h.start.symm ▸ h.epoch
  dom := h.U.symm
  sub := le_of_eq h.floor
  op := h.op
  rate _ ht := h.admits.2 _ (h.U ▸ ht)
  cap t _ v hv := h.cap t v ▸ hv
  move ht hx hv := h.move ht hx hv

end

theorem stars (r) : (store d w r).stars = ∅ := by
  change w.cameo '' d.stars = _
  rw [(h.climate.layout.nonK h.tier).1, image_empty]

theorem ledger (r) : (store d w r).ledger = (Ledger.turn d.L) w.da := by
  have e : w.S = (Ledger.turn d.L w.da).dom := by
    ext p
    change _ ↔ (p.1, p.2.1) ∈ d.D
    simp [← h.floor]
  change (Ledger.turn d.L w.da).restrict w.S = _
  rw [e]
  rfl

variable [FarApart]

omit h [FarApart] p in
private theorem tame : Pantry.TameLaw (fun _ : w.Sym => True) := by
  constructor
  · exact isClosed_univ
  all_goals intros; trivial

theorem store_ok {r} (hr : ∀ t ∈ w.U, 0 ≤ r t)
    (retarded : ∀ t ∈ w.U, ∀ s ∈ uIcc w.start t, r t ≤ r s) :
    (store d w r).OK :=
  (h.theater.patch tame le_rfl hr retarded).ok

theorem arena : Motor.Arena d (pantry d w) where
  patch := by
    rw [h.era]
    refine h.theater.patch tame le_rfl ?_ ?_
    · intro t ht
      rw [depth]
      split
      · next he =>
        have hp := h.climate.depth he
        exact Real.log_nonneg (hp.lo _ (h.U.subset ht))
      · exact le_rfl
    · intro t ht s hs
      unfold depth
      split
      · next he =>
        have hp := h.climate.depth he
        have hs' : s ∈ w.U :=
          h.world.ord.uIcc_subset h.world.start ht hs
        rw [h.U] at ht hs'
        apply Real.log_le_log (zero_lt_one.trans_le (hp.lo _ ht))
        rcases mem_uIcc.mp hs with hl | hl
        · exact hp.mono hs' ht hl.2
        · rw [h.start] at hl
          exact hp.earlier _ ht (hl.1.trans hl.2) ▸ (hp.earlier _ hs' hl.2).ge
      · exact le_rfl
  depth _ _ := rfl
  q0 := rfl
  tame _ _ := trivial

end Appointment

/-! ### The leading frame -/

omit p in
/-- The correction T is zero in EP, P; but need this also with the
vacuum strain in K. The chosen motion may depend on the angle
*and* on the spatial point (as with projected yaws). -/
theorem follows_of_read {w : World I} (hw : w.OK)
    {F : DifferentialLayer.Defo w.Sym} {T : SymbolAlgebra.Pt I → AsymptoticMatrix3}
    (symm : ∀ q ∈ w.S, (T q).transpose = T q)
    (read : ∀ x ∈ w.W, ∀ θ, ∃ D Y, MovingDomain.Move D Y ∧ ∀ t ∈ w.U, (t, x) ∈ D ∧
      w.pathM (x, θ) F.1 t = MovingDomain.frame Y (t, x) ∧
      w.pathM (x, θ) F.2 t + T (t, x, θ) * w.pathM (x, θ) F.1 t =
        MovingDomain.frame (MovingDomain.dot Y) (t, x)) :
    Chamber.Follows F T where
  symm := symm
  det := by
    rintro ⟨t, x, θ⟩ ⟨ht, hx, -⟩
    obtain ⟨D, Y, m, e⟩ := read x hx θ
    simp [(e t ht).2.1, m.vol _ (e t ht).1]
  speed := by
    rintro ⟨t, x, θ⟩ ⟨ht, hx, -⟩
    obtain ⟨D, Y, m, e⟩ := read x hx θ
    have g : RegularAt Y (t, x) := m.regAt (e t ht).1
    have eq : w.pathM (x, θ) F.1 =ᶠ[𝓝 t] fun t' => MovingDomain.frame Y (t', x) :=
      mem_of_superset (hw.open_U.mem_nhds ht) fun _ h => (e _ h).2.1
    dsimp only
    rw [(e t ht).2.2, dirDerivWithin, fderivWithin_of_isOpen hw.open_U ht, ← dirDerivWithin_univ,
      MovingDomain.dirDerivWithin_congr eq]
    exact (g.frame.dirDerivWithin_left _).trans (MovingDomain.dot_frame g)

omit p in
theorem follows_zero {w : World I} (hw : w.OK) {F : DifferentialLayer.Defo w.Sym}
    (read : ∀ x ∈ w.W, ∀ θ, ∃ D Y, MovingDomain.Move D Y ∧ ∀ t ∈ w.U, (t, x) ∈ D ∧
      w.pathF (x, θ) F t = (MovingDomain.frame Y (t, x),
        MovingDomain.frame (MovingDomain.dot Y) (t, x))) :
    Chamber.Follows F 0 := by
  refine follows_of_read hw (by simp) ?_
  intro x hx θ
  obtain ⟨D, Y, m, e⟩ := read x hx θ
  exact ⟨D, Y, m, fun t ht => ⟨(e _ ht).1, congrArg Prod.fst (e t ht).2, by
    rw [Pi.zero_apply, zero_mul, add_zero]; exact congrArg Prod.snd (e t ht).2⟩⟩

/-! ### Costs -/

namespace Appointment

variable {d : ProbeBudget} {w : World I}

private theorem thin_lineExtensionBound {Y : ST → AsymptoticVector3} {t : 𝓡} {C} {D : ℝ} (hD : 0 < D)
    {r : 𝓡 → ℝ} (e : r t = log D)
    (h : MovingDomain.LineExtensionBound (d.L.day t) (Geo.fb Y D) (exp C)) (i j) :
    MovingDomain.LineExtensionBound ((Ledger.turn d.L w.da).day t)
      (aside (I := I) (fun q => MovingDomain.frame Y q i j))
      ((store d w r).price (1 + LayerSplice.tilt j) 0 C t) := by
  let k := ![Geo.rod D, Geo.rod D, ((Geo.rod D) ^ 2)⁻¹] j
  have hk : ‖k‖ = exp ((1 + LayerSplice.tilt j : ℤ) * log D) := diagonal_rate hD j
  have hk0 := norm_ne_zero_iff.mp (hk.symm ▸ (Real.exp_pos _).ne')
  have price : (store d w r).price (1 + LayerSplice.tilt j) 0 C t = exp C * ‖k⁻¹‖ := by
    rw [Pantry.price, Pantry.weight, Int.cast_zero, zero_mul, add_zero,
      Real.exp_sub, div_eq_mul_inv, norm_inv, hk, ← e]
    rfl
  rw [price]
  refine Loan.aside _ (((h.entry i j).mul (LineExtensionBound.const _ k⁻¹)).congr ?_)
  intro q _
  change _ = Geo.fb Y D q i j * k⁻¹
  rw [Geo.fb, Geo.bar, Geo.scale, Matrix.mul_diagonal]
  exact (mul_inv_cancel_right₀ hk0 _).symm

variable [FarApart] [Return.Baseline] [Motor.Canteen]
    (h : Appointment d w)
include h

theorem base : Motor.BaseFrame d (pantry d w) := h.arena.base h.climate

theorem reads : ∀ t ∈ w.U, ∀ x ∈ w.W, ∀ θ, w.pathF (x, θ) (Motor.anchor d w) t =
    (MovingDomain.frame d.Y (t, x), MovingDomain.frame (MovingDomain.dot d.Y) (t, x)) := by
  intro t ht x hx θ
  obtain ⟨f, g⟩ := h.base.read (t, x, θ) ⟨ht, hx, trivial⟩
  rw [ite_eq_right h.tier] at g
  exact Prod.ext f g

theorem follows : Chamber.Follows (Motor.anchor d w) 0 :=
  follows_zero h.world fun x hx θ =>
    ⟨_, _, h.climate.ribbon.move, fun _ ht => ⟨h.floor.subset ⟨ht, hx⟩, h.reads _ ht x hx θ⟩⟩

variable [PantryAPI]

omit [Return.Baseline] [Motor.Canteen] in
private theorem thin {f : DifferentialLayer.Mat3 w.Sym} {Y : ST → AsymptoticVector3}
    {D : 𝓡 → ℝ} (pos : ∀ t ∈ w.U, 0 < D t)
    {r : 𝓡 → ℝ} (ok : (store d w r).OK) (logD : ∀ t ∈ w.U, r t = log (D t))
    {C C' : ℝ} (coarse : ((pantry d w).stock.columns 0).B f C')
    (read : ∀ t ∈ w.U, ∀ x ∈ w.W, ∀ θ, w.pathM (x, θ) f t = MovingDomain.frame Y (t, x))
    (loan : ∀ t ∈ w.U, MovingDomain.LineExtensionBound (d.L.day t) (Geo.fb Y (D t)) (exp C)) :
    ((store d w r).stock.columns 0).B f C := by
  intro i j
  have g := (h.arena.patch.ok.kit.test.mp (coarse i j)).toReady
  refine ok.kit.test.mpr ⟨⟨g.tame, g.lit, g.filed⟩, fun t ht => ?_⟩
  rw [h.ledger]
  refine (thin_lineExtensionBound (pos t ht) (logD t ht) (loan t ht) i j).congr ?_
  rintro ⟨u, x, θ⟩ hq
  have hm : (u, x) ∈ w.U ×ˢ w.W := h.floor.symm.subset hq.1
  exact Matrix.ext_iff.mpr (read u hm.1 x hm.2 θ) i j

/-- Re-price both columns at depth cost, using the day-by-day
depth-normalized frame bills. No need to prove File again:
already paid coarse on the full ledger. -/
theorem price {D : 𝓡 → ℝ} (pos : ∀ t ∈ w.U, 0 < D t)
    {r : 𝓡 → ℝ} (ok : (store d w r).OK) (logD : ∀ t ∈ w.U, r t = log (D t))
    (tape : ∀ t ∈ w.U, Geo.Tape (d.L.day t) d.Y (D t) d.tier.G)
    {C} (cost : max d.tier.G (d.tier.G * d.tier.G) ≤ exp C) :
    (store d w r).stock.F.B (Motor.anchor d w) C := by
  have huge := h.base.cost (Real.exp_log (show 0 < d.tier.resolution ^ 3 from
    pow_pos (Real.exp_pos _) _)).ge
  constructor
  · refine h.thin (Y := d.Y) pos ok logD huge.1
      (fun _ ht _ hx θ => congrArg Prod.fst (h.reads _ ht _ hx θ))
      fun _ ht => (tape _ ht).frame.mono (le_of_max_le_left cost)
  · refine h.thin (Y := MovingDomain.dot d.Y) pos ok logD huge.2
      (fun _ ht _ hx θ => congrArg Prod.snd (h.reads _ ht _ hx θ)) fun t ht => ?_
    have geom := h.climate.ribbon.geometry t (h.U.subset ht)
    refine ((geom.grad.matMul (tape _ ht).frame).mono (le_of_max_le_right cost)).congr ?_
    intro q hq
    exact (Geo.strain_fb (by rw [h.climate.ribbon.move.vol _ hq.1]; exact one_ne_zero) _).symm

end Appointment
end AppointmentBook
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
