module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamTransfer
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamCore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamReach
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarLabels
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.CalcSymTransition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.FourthRaysDeliveryAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BeamOK -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamCore

-- internal

/-!
# Labels and valid cuts

Basic rules for the width-unit label conversions, belt tapering, and
virtual-cut propagation formulas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
noncomputable section
public section

open scoped Price

open Fifth
open scoped Matrix

open Filter

-- Uniform upstream assumptions

set_option linter.unusedSectionVars false

theorem kpow_add [Cur] (s t : ℝ) : K.val ^ (s+t) = K.val ^ s * K.val ^ t :=
  Real.rpow_add K.pos _ _

/-! Trace expressions from the solver as grabs. -/

namespace Cell

variable [Epoch] [Cur]

theorem take_grab (c : Cell) (z : Entry) (i : Addr) :
    c.take z i = (c.inCut (c.port i)).grab z := /-impl-/ by rfl

theorem give_grab (c : Cell) (z : Entry) (i : Addr) :
    c.give z i = (c.outCut (c.port i)).grab z := /-impl-/ by rfl

end Cell

variable [Epoch] [BeamOK]

section

variable {p : ℋ Port} {v : ℋ Vertex}
variable (hp : Ev (board.AtVertex v p))
include hp

/-- At an incident vertex, label conversion is scaling to width
units followed by some valid transmission (possibly identity). -/
theorem local_tx :
    ∃ t : ℋ Tx, TxValid t ∧ Ev
      (toLocal p v = (fun y => t.go (H.val • y)) ∧
       fromLocal p v = (fun Y => H.val⁻¹ • t.back Y)) := by
  by_cases h : Ev (v ≠ p.birth ∧ ∃ g, v = .gate g)
  · have hw : Ev (board.IsWire p) := by
      evt [hp, h]
      obtain ⟨hn, g, hg⟩ := h
      rw [hg] at hp hn
      exact ((Board.at_gate.mp hp).2.resolve_left
        (fun e => hn (by rw [e]; rfl))).1
    refine ⟨_, wire_tx p hw, ?_⟩
    evt [h]
    obtain ⟨hn, g, hg⟩ := h
    rw [hg] at hn ⊢
    unfold toLocal fromLocal
    simp only [ite_eq_right hn, and_self]
  · let t : Tx := ⟨Mat.one 3, 0, Mat.one 2⟩
    have ht : t.Ok := ⟨rfl, by simp [t, Mat.det_one], Mat.IsRot.one _⟩
    refine ⟨t, ⟨Ev.all ht, K.const_bd _, K.const_bd _, K.const_bd _⟩, ?_⟩
    evt [Ev.not_iff.mpr h] with h
    simp only [t, Tx.go, Tx.back, Mat.one_mv, add_zero, Mat.inv_one, sub_zero]
    unfold toLocal fromLocal
    revert h; cases v with
    | gate g =>
      intro h
      have e : Vertex.gate g = p.birth := not_not.mp (fun hn => h ⟨hn, g, rfl⟩)
      simp only [ite_eq_left e, and_self]
    | print => simp

theorem from_to : Ev (∀ y, fromLocal p v (toLocal p v y) = y) := by
  obtain ⟨t, h, id⟩ := local_tx hp
  evt [id, h.ok] with he ht
  intro y
  simp only [he.1, he.2, ht.back_go, inv_smul_smul₀ H.pos.ne']

theorem to_from : Ev (∀ Y, toLocal p v (fromLocal p v Y) = Y) := by
  obtain ⟨t, h, id⟩ := local_tx hp
  evt [id, h.ok] with he ht
  intro Y
  simp only [he.1, he.2, smul_inv_smul₀ H.pos.ne', ht.go_back]

theorem toLocal_bd {b : ℝ} (hb : -a ≤ b) {y : ℋ (X 3)} (hy : K.Bd b y) :
    K.Bd (b+a) (toLocal p v y) := by
  obtain ⟨t, h, id⟩ := local_tx hp
  have hh : K.Bd (b+a) (H.val • y) := by
    rw [add_comm]
    exact (K.pow_mag a).bd.smul hy
  refine ((h.linear.mv₀ hh).add (h.offset.mono (by price only [hb]))).congr ?_
  evt [id]
  rw [id.1]; rfl

theorem fromLocal_bd {b : ℝ} (hb : 0 ≤ b) {Y : ℋ (X 3)} (hY : K.Bd b Y) :
    K.Bd (b-a) (fromLocal p v Y) := by
  obtain ⟨t, h, id⟩ := local_tx hp
  have hh := h.inverse.mv₀ (hY.sub (h.offset.mono hb))
  rw [sub_eq_neg_add]
  refine ((K.pow_mag a).inv.bd.smul hh).congr ?_
  evt [id]
  rw [id.2]; rfl

omit [Epoch] [BeamOK] hp in
private theorem wander_left {f : ℋ (X 3 → X 3)} {y : ℋ (X 3)} {M : ℋ (Mat 3)}
    {d e : ℝ} (hm : K.Bd 0 M) (hf : K.Wander d e f y) :
    K.Wander d e (fun y => M.mv (f y)) y :=
  (hf.kmap (.of_dom <| hm.dom.clm Mat.clmEquiv.toContinuousLinearMap)).kmono (zero_add _).le

theorem toLocal_drift (y : ℋ (X 3)) (b : ℝ) :
    K.g.Drift ⊤ (toLocal p v) y (fun _ => K.val ^ b) (K.val ^ (a-b)) := by
  obtain ⟨t, h, id⟩ := local_tx hp
  have u : K.Wander b (a + -b) (fun y => H.val • y) y :=
    (Gauge.Drift.kid _).ksmul (K.pow_mag a).bd
  rw [sub_eq_add_neg]
  refine ((wander_left h.linear u).add (.const t.d)).congr ?_
  evt [id]
  rw [id.1]
  exact EventuallyEq.rfl

theorem fromLocal_drift (Y : ℋ (X 3)) (b : ℝ) :
    K.g.Drift ⊤ (fromLocal p v) Y (fun _ => K.val ^ b) (K.val ^ (-a-b)) := by
  obtain ⟨t, h, id⟩ := local_tx hp
  have u : K.Wander b (-b) (fun Y => Y - t.d) Y := (Gauge.Drift.kid _).sub (.const _)
  rw [sub_eq_add_neg]
  refine ((wander_left h.inverse u).ksmul (K.pow_mag a).inv.bd).congr ?_
  evt [id]
  rw [id.2]
  exact EventuallyEq.rfl

end

/-! ## Belt -/

theorem beltWidth_pos [Cur] : 0 < beltWidth :=
  Real.rpow_pos_of_pos H.pos _

theorem beltWidth_mag : K.Mag (-0.9996*a) beltWidth :=
  Cell.width_mag _

theorem belt_far [Cur] {y : X 3} (hy : 2 * beltWidth < ‖y‖) :
    rayBelt =ᶠ[nhds y] 0 := by
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hy)]
    with z hz
  change 2 * beltWidth < ‖z‖ at hz
  apply Real.smoothTransition.zero_of_nonpos
  rw [← len_sq_dot]
  rw [sub_nonpos, le_div_iff₀ (sq_pos_of_pos beltWidth_pos)]
  price! only [hz, beltWidth_pos, norm_le_len z]

theorem belt_zero {y : ℋ (X 3)} (hy : ¬ K.Bd (-0.9996*a) y) :
    Ev (rayBelt =ᶠ[nhds y] 0) := by
  obtain ⟨d, hd, h⟩ := Scale.not_bd_iff.mp hy
  have hb := (K.const_bd (2 : ℝ)).mul beltWidth_mag.bd
  rw [zero_add] at hb
  evt [hb.ev_lt h hd]
  exact belt_far (by price)

theorem belt_one {y : ℋ (X 3)} (hy : K.Bd (-a) y) : Ev (rayBelt y = 1) := by
  let C := Real.sqrt (Fintype.card (Fin 3))
  have hb := (K.const_bd C).mul hy.norm
  rw [zero_add] at hb
  evt [hb.ev_lt beltWidth_mag.lo (by price only [a_pos])] with h
  apply Real.smoothTransition.one_of_one_le
  rw [← len_sq_dot, le_sub_comm, div_le_iff₀ (sq_pos_of_pos beltWidth_pos)]
  rw [Real.norm_of_nonneg beltWidth_pos.le] at h
  have hy : len y ≤ beltWidth := (len_le y).trans ((le_abs_self _).trans h.le)
  rw [show (2 : ℝ)-1 = 1 by norm_num, one_mul]
  exact pow_le_pow_left₀ (len_nonneg y) hy _

theorem belt_sym (y : ℋ (X 3)) :
    K.g.Sym ⊤ rayBelt y (fun _ => K.val ^ a) 1 := by
  by_cases h : ¬ K.Bd (-0.9996*a) y
  · exact (Gauge.Sym.const (a := (0 : ℋ ℝ)) .zero).congr (belt_zero h)
  have U : K.g.Sym ⊤ (fun y => y) y (fun _ => K.val ^ a) beltWidth := by
    have k := (Gauge.Drift.kid (K := K) y).kmono (show -a ≤ -0.9996*a by price only [a_pos])
    exact (k.ksym (not_not.mp h)).mono ((K.pow_mag _).bd.dom_of_lo beltWidth_mag.lo)
  have V : K.g.Sym ⊤ (fun z => dotProduct z z) y (fun _ => K.val ^ a) (beltWidth ^ 2) := by
    simp only [sq]
    exact Gauge.Sym.sum _ fun i _ => (U.apply i).mul (U.apply i)
  have W := V.div (Gauge.Sym.const (Gauge.Dom.refl (a := beltWidth ^ 2))) .self_norm
    (Ev.all (pow_ne_zero _ beltWidth_pos.ne'))
  have cancel [Cur] := div_self (pow_ne_zero 2 beltWidth_pos.ne')
  simp only [cancel] at W
  exact ((Gauge.Drift.const 2).sub W.drift).smoothTransition

/-! ## Grabbing -/

theorem Tone.mem_harm {n : ℋ ℤ} (hn : Tone n) {p : ℋ Port} (hp : Ev (board.HasOut p)) :
    Ev ((.harm p n : Far.Charge) ∈ carrier.charges) := by
  evt [hp, hn.nonzero, hn.tight.le] with hp hn hl
  exact mem_charges.mpr ⟨⟨hp, hn⟩, hl⟩

namespace Cell

/-- A section in the tube (virtual section need not be in this window). -/
structure HasCut (c : ℋ Cell) (s : ℋ RayCut) : Prop where
  port : Ev (c.Has s.port)
  birth : Ev (s.birth = c.birthEp s.port)
  vertex : Ev (board.AtVertex s.vertex s.port)
  time : Window c s.time
  close : Ev (|s.ref - s.time| ≤ cutWidth)

variable {c : ℋ Cell} {s : ℋ RayCut} {p : ℋ Port} {Y : ℋ (X 3)} {n : ℋ ℤ}

theorem outCut_eqs [Cur] (c : Cell) (p : Port) :
    (c.outCut p).port = p ∧ (c.outCut p).birth = c.birthEp p ∧ (c.outCut p).time = c.hi := by
  dsimp only [outCut]
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem inCut_close [Cur] (c : Cell) (p : Port) :
    |(c.inCut p).ref - (c.inCut p).time| ≤ cutWidth := by
  dsimp only [inCut]
  price only [c.lo_bounds]

theorem has_inCut (hp : Ev (c.Has p)) : HasCut c (c.inCut p) :=
  ⟨hp, Ev.all rfl, by evt [hp]; exact hp.vertex, window_start (ok_of_has hp),
    Ev.all (inCut_close ..)⟩

private theorem outCut_data [Cur] [CellNet] {c : Cell} {p : Port} (hp : c.Has p) :
    board.AtVertex (c.outCut p).vertex (c.outCut p).port ∧
    |(c.outCut p).ref - (c.outCut p).time| ≤ cutWidth := by
  by_cases he : c.Exits
  · simp only [outCut, ite_eq_left he]
    exact ⟨hp.vertex, by price [cut_pos]⟩
  · have h := hp.ok.forward he hp.slot
    have hj := h.dst.has ((c.next _).inputs_sub h.input)
    have hcut := h.cut
    rw [hp.port] at hcut
    rw [hcut]
    exact ⟨hj.vertex, inCut_close ..⟩

theorem has_outCut (hp : Ev (c.Has p)) : HasCut c (c.outCut p) := by
  constructor
  · evt [hp]; rwa [(outCut_eqs _ _).1]
  · evt []; rw [(outCut_eqs _ _).1, (outCut_eqs _ _).2.1]
  · evt [hp, cellNet]; exact (outCut_data hp).1
  · exact (window_end (ok_of_has hp)).congr (Ev.all (outCut_eqs _ _).2.2.symm)
  · evt [hp, cellNet]; exact (outCut_data hp).2

theorem HasCut.tube (h : HasCut c s) : Ev (s.tube = c.tube s.port) := by
  evt [h.birth] with hb
  unfold RayCut.tube Cell.tube
  rw [hb]

theorem HasCut.here_of (h : HasCut c s) {q : ℋ (X 4)}
    (hq : Duct.Here (c.tube s.port) q) : Duct.Here s.tube q := by
  have hr : Ev ((c.tube s.port).radius = s.tube.radius) := by evt [h.tube] with he; rw [he]
  refine ⟨(hq.time.congr_right hr).congr ?_, hq.labels.congr_right hr⟩
  evt [h.tube] with he; rw [he]

theorem HasCut.here (h : HasCut c s) {y : ℋ (X 3)} (hy : K.Bd (-0.998*a) y) :
    Duct.Here s.tube (X.cons s.time y) :=
  h.here_of (h.time.here h.port hy)

theorem HasCut.here_ref (h : HasCut c s) {y : ℋ (X 3)} (hy : K.Bd (-0.998*a) y) :
    Duct.Here s.tube (X.cons s.ref y) := by
  refine h.here_of ((duct_bounds h.port).here ?_ hy)
  evt [h.time.during le_rfl, h.close]
  unfold During at *
  price [cut_pos]

theorem HasCut.near' (h : HasCut c s)
    (hy : Opening (fromLocal s.port s.vertex Y)) : Near c s.port (s.point Y) := by
  obtain ⟨r, hr, hx⟩ := h.time.near h.port hy
  refine ⟨r, hr, ?_⟩
  evt [hx, h.tube] with hx he
  rwa [RayCut.point, he]

theorem HasCut.from_bd (h : HasCut c s) (hY : K.Bd 0 Y) :
    K.Bd (-a) (fromLocal s.port s.vertex Y) := by
  simpa using fromLocal_bd h.vertex le_rfl hY

theorem HasCut.near (h : HasCut c s) (hY : K.Bd 0 Y) :
    Near c s.port (s.point Y) :=
  h.near' (opening (by price only [a_pos]) (h.from_bd hY))

/-- The `grab` in the tone and relevant label regime is just a
propagation matrix; also see `at_point` for the inverse. -/
theorem HasCut.grab (h : HasCut c s) (hn : Tone n) (hY : K.Bd 0 Y) :
    Ev (∀ z, s.grab z n Y =
      sailMap s.tube s.time s.ref (fromLocal s.port s.vertex Y) *ᵥ
        z (.harm s.port n) (s.point Y)) := by
  have hp : Ev (board.HasOut s.port) := by evt [h.port] with hp; exact hp.out
  evt [hn.mem_harm hp, belt_one (h.from_bd hY)] with hm hb
  intro u
  simp only [RayCut.grab, ite_eq_left hm, hb, one_smul]

theorem delivery_duct (i : ℋ ℤ) (hp : Ev (board.HasOut p)) :
    Duct.Delivery (duct p i) frozenStar g0 := /-impl-/ by
  have := BeamOK.delivery
  exact GoodDelivery.good i hp

theorem delivery (hp : Ev (c.Has p)) :
    Duct.Delivery (c.tube p) frozenStar g0 :=
  delivery_duct _ (by evt [hp]; exact hp.out)

theorem HasCut.delivery (h : HasCut c s) :
    Duct.Delivery s.tube frozenStar g0 :=
  delivery_duct _ (by evt [h.port] with hp; exact hp.out)

section
omit [BeamOK]

variable {d : ℋ Duct} {u v w : ℋ ℝ} {y : ℋ (X 3)}
    (h : Duct.Delivery d frozenStar g0) (hu : Duct.Here d (X.cons u y))
include h hu

theorem sail_self : Ev (sailMap d u u y = 1) := by
  evt [h.prop_self hu .red] with e
  exact (congrArg Complex.ofRealHom.mapMatrix e).trans (map_one _)

theorem sail_mul (hv : Duct.Here d (X.cons v y)) (hw : Duct.Here d (X.cons w y)) :
    Ev (sailMap d v w y * sailMap d u v y = sailMap d u w y) := by
  evt [h.prop_mul hu hv hw .red] with e
  have h' := congrArg Complex.ofRealHom.mapMatrix e
  rw [map_mul] at h'
  exact h'

end

theorem HasCut.at_point (h : HasCut c s) (hn : Tone n) (hY : K.Bd 0 Y) :
    Ev (∀ z : Entry, z (.harm s.port n) (s.point Y) =
      sailMap s.tube s.ref s.time (fromLocal s.port s.vertex Y) *ᵥ s.grab z n Y) := by
  have hy := (h.from_bd hY).mono (show -a ≤ -0.998*a by price only [a_pos])
  have hu := h.here hy
  evt [h.grab hn hY, sail_self h.delivery hu, sail_mul h.delivery hu (h.here_ref hy) hu]
    with hg hs hm
  intro z
  rw [hg, Matrix.mulVec_mulVec, hm, hs, Matrix.one_mulVec]

end Cell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
