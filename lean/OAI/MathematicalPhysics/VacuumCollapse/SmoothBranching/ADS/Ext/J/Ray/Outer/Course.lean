module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Outer.Base.Division

/-!
# Preliminary angular localization: the resulting course
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Outer

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
open scoped XPay

open ZoomCalc Set Filter T.Glide
open scoped Matrix
local notation "Jac" => T.Glide.jac
variable [Zoom] [Request] [Design] [Forecast]

namespace Base

/-! ## Extension from the band -/

variable (s : Base)

open Classical in
def send (f : Graph) (z : Point) :=
  if s.Belt z.1 then Cart.size z.2 * f (Plate.zoom (Cart.size z.2)⁻¹ z)
  else 0

theorem send_zero : s.send 0 = 0 := by
  ext; simp [send]

theorem send_add (f g : Graph) : s.send (f+g) = s.send f + s.send g := by
  funext z
  rw [Pi.add_apply, send, send, send]; split
  · rw [Pi.add_apply, mul_add]
  · rw [add_zero]

theorem send_smul (f : Graph) (m : K) : s.send (m • f) = m • s.send f := by
  funext z
  rw [Pi.smul_apply, send, send]; split
  · rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]
    rfl
  · rw [smul_zero]

variable {s} {f : Graph} {z : Point} {i : ℕ} {p : ℝ}

theorem send_out (hz : ¬ s.Belt z.1) (f) : s.send f z = 0 := ite_eq_right hz

theorem away (hz : ¬ s.Belt z.1) {x} (hx : x ∈ disc s.fine z) :
    ¬ s.Belt x.1 := fun h => hz (h.around (High.fst hx).sub_symm)

variable [GenericTheory]
section
omit [Request] [Design] [Forecast]

theorem size_pos (hz : z.2 ≠ 0) : 0 < Cart.size z.2 :=
  lt_of_le_of_ne (Cart.size_nonneg _) (Ne.symm (mt Cart.size_eq_zero.mp hz))

theorem size_exact (hz : ExactPrice p z.2) : ExactPrice p (Cart.size z.2) :=
  ⟨Cart.price_size.mpr hz.price, mt Cart.high_size.mp hz.low⟩

end

theorem Belt.sized (hz : s.Belt z.1) (hne : z.2 ≠ 0) :
    s.Band (Plate.zoom (Cart.size z.2)⁻¹ z) := by
  obtain ⟨_, h⟩ := exists_exact hne
  have k := (size_exact (z := z) h).inv.smul h
  rw [neg_add_cancel] at k
  exact ⟨hz, k⟩

theorem Sail.sent (hf : s.Sail i f) (hz : s.Band z) : s.send f z = f z := by
  have k := size_pos (z := z) hz.band.ne_zero
  have e := (size_exact (z := z) hz.band).inv
  rw [neg_zero] at e
  rw [send, ite_eq_left hz.belt, hf.conic hz (inv_pos.mpr k) e, mul_inv_cancel_left₀ k.ne']

theorem send_conic (s : Base) (f : Graph) : Plate.Conic (s.send f) := by
  classical
  intro z _ m hm
  rw [send, send]
  change (if s.Belt z.1 then _ else _) = _
  split
  · have e : Cart.size (Plate.zoom m z).2 = m * Cart.size z.2 := by
      rw [Plate.zoom, Cart.size_smul, abs_of_pos hm]
    rw [e, mul_inv_rev, ← Plate.zoom_mul, mul_assoc _ m⁻¹, inv_mul_cancel₀ hm.ne',
      mul_one, mul_assoc]
  · rw [mul_zero]

theorem Sail.send_deck (hf : s.Sail i f) : s.t.Periodic (s.send f) := by
  intro z hn d hd
  by_cases hz : s.Belt z.1
  · rw [send, send, ite_eq_left hz, ite_eq_left (hz.shift hd.pitch)]
    exact congrArg (_ * ·) (hf.deck (hz.sized hn) hd)
  · rw [send_out hz]
    apply send_out
    change ¬ High _ (z.1 2 + d 2 - _)
    rw [hd.pitch, add_zero]; exact hz

theorem Local.paid (h : s.Local i p f) : Plate.Paid p (s.send f) := by
  intro z hz
  by_cases hb : s.Belt z.1
  · have k : s.Band z := ⟨hb, hz⟩
    rw [h.sail.sent k]
    exact h.fee k
  · rw [send_out hb]; exact .zero

theorem Local.lifts (h : s.Local i p f) : LiftsOn (s.send f) Plate.band := by
  -- Use an overlap collar, so both domains are detectable.
  let q := (s.A₀-s.C₀ + (s.A₀-s.B₀))/2
  have g : LiftsOn (fun z => z.1 2 - s.p) Plate.band :=
    (LiftsOn.id.fst.apply 2).sub (LiftsOn.const _)
  refine LiftsOn.glue₂ (DetectOn.high g (s.A₀-s.B₀)) (DetectOn.not_price g q)
    (fun _ _ => or_iff_not_imp_right.mpr
      (fun k => (not_not.mp k).high (by unfold q; xpay s.wt [])))
    ((h.sail.lifts.mono (fun _ hx => ⟨hx.2, hx.1⟩)).congr
      (fun _ hx => (h.sail.sent ⟨hx.2, hx.1⟩).symm)) ?_
  apply (LiftsOn.const 0).congr
  intro z hz
  symm
  by_cases hb : s.Belt z.1
  · have k : s.Band z := ⟨hb, hz.1⟩
    rw [h.sail.sent k]
    exact h.dock k (fun hc => hz.2 ((High.price hc).mono (by unfold q; xpay s.wt [])))
  · exact send_out hb _

variable [ArcTheory] [PlaneTheory]

theorem Sail.send_hol (hf : s.Sail i f) {z} (hz : z ∈ Plate.band) :
    Hol (s.send f) (disc s.T.width z) := by
  refine Hol.mono (?_ : Hol _ (disc s.fine z)) (disc_anti (by xpay s.wt []))
  by_cases hb : s.Belt z.1
  · have k : s.Band z := ⟨hb, hz⟩
    exact (hf.fine k).congr (fun _ hx => (hf.sent (k.around hx)).symm)
  · exact (Hol.const 0).congr (fun _ hx => (send_out (away hb hx) f).symm)

theorem path_joint {R} (h : Picard.Path (s.Local i p) R) :
    LiftsOn (fun x : K × Point => s.send (R x.1) x.2) strip ∧
    ∀ x ∈ strip, Hol (fun y => s.send (R y.1) y.2) (disc s.T.width x) := by
  induction h with
  | power hf k =>
    simp only [send_smul, Pi.smul_apply]
    exact ⟨(LiftsOn.id.fst.pow k).mul (hf.lifts.comp LiftsOn.id.snd (fun _ hx => hx.2)),
      fun _ hx => (Hol.id.fst.pow k).mul
        ((hf.sail.send_hol hx.2).comp Hol.id.snd (fun _ hy => High.snd hy))⟩
  | add _ _ h k =>
    simp only [Pi.add_apply, send_add]
    exact ⟨h.1.add k.1, fun x hx => (h.2 x hx).add (k.2 x hx)⟩

omit [GenericTheory] [ArcTheory] [PlaneTheory] in
theorem ofLaw {n} (h : s.law true i n f) : s.Local i (s.target n) f :=
  ⟨h.1.toSail, h.2 rfl, h.1.fee⟩

theorem path_small (hs : s.Works) {R} (h : Picard.Path (s.law true i 3) R) :
    Small s.T.toScene s.t (fun v => s.send (R v)) where
  conic _ _ := s.send_conic _
  periodic _ hv := (ofLaw (h.eval hs hv)).sail.send_deck
  support {z} _ v _ k :=
    (show s.Belt z.1 by by_contra hn; exact k (send_out hn _)).center
  hol := (path_joint (h.mono (fun _ => ofLaw))).2
  lifts := (path_joint (h.mono (fun _ => ofLaw))).1
  paid _ hv := (ofLaw (h.eval hs hv)).paid.mono (by unfold target; push_cast; xpay s.wt [])

/-! ## Homotopy quality survives on the nose on the band -/

omit [Request] [Design] [Forecast] [GenericTheory] [ArcTheory] [PlaneTheory] in
theorem drift_congr {F F' g g' : Graph} (h : F =ᶠ[nhdsZ z] F') (k : g =ᶠ[nhdsZ z] g') :
    Plate.drift F g z = Plate.drift F' g' z := by
  have x : Plate.dx F z = Plate.dx F' z := funext (fun _ => difZ_congr h _)
  have p : Plate.dp F z = Plate.dp F' z := funext (fun _ => difZ_congr h _)
  rw [Plate.drift, Plate.charVec, x, p, difZ_congr k]
  rfl

theorem drift_sent {j} {g : Graph} (hf : s.Sail i f) (hg : s.Sail j g)
    (hz : s.Band z) :
    Plate.drift (s.H + s.send f) (s.send g) z =
      (s.D.D g + s.D.br (s.initial + f) g) z := by
  have h : s.H + s.send f =ᶠ[nhdsZ z] s.H + f :=
    hz.evt.mono (fun _ hx => congrArg (_ + ·) (hf.sent hx))
  have k : HolAt (s.H + f) z :=
    (show HolAt s.H z from ⟨_, hz.input_hol.mono hz.win_fine⟩).add (hf.atZ hz)
  rw [drift_congr h (hz.evt.mono (fun _ => hg.sent)), drift_eq k (hg.atZ hz)]
  change _ = (dx 0 g + br (pil s.spine) g + br _ g) z
  rw [add_assoc, ← add_br, ← add_assoc, initial, add_sub_cancel]

theorem route (hs : s.Works) {R g A n}
    (q : Picard.Quality s.law s.D s.initial i n R g A) (hn : s.T.fee ≤ s.target n) :
    Route s.T.toScene s.t s.H (s.H + s.send (R 1)) := by
  refine ⟨_, _, path_small hs q.path, path_small hs (.const q.gen),
    by rw [q.start, s.send_zero], rfl, ?_⟩
  intro v hv z hz
  by_cases hb : s.Belt z.1
  · have w : s.Band z := ⟨hb, hz⟩
    have d := q.slope v z
    have t := (HasDifZ.const (s.H z)).add d
    rw [zero_add] at t
    have k := (t.congr (g := fun u => (s.H + s.send (R u)) z) (by
      refine ⟨0, fun u hu => ?_⟩
      have pu : Price 0 u := by simpa using (High.price hu).add hv
      exact congrArg (s.H z + ·) ((ofLaw (q.path.eval hs pu)).sail.sent w).symm)).difZ
    rw [err, k, drift_sent (ofLaw (q.path.eval hs hv)).sail (ofLaw q.gen).sail w,
      Pi.add_apply, add_sub_cancel_left]
    exact ((ofLaw (q.err.eval hs hv)).fee w).mono hn
  · have e : (fun u => (s.H + s.send (R u)) z) = fun _ => s.H z := by
      simp only [Pi.add_apply, send_out hb, add_zero]
    have d : s.send g =ᶠ[nhdsZ z] (fun _ => 0) :=
      ⟨s.fine, fun _ hx => send_out (away hb hx) _⟩
    rw [err, e, Plate.drift, difZ_congr d, difZ_const, difZ_const, sub_self]
    exact .zero

end Base

namespace Base

structure Final (s : Base) (J : Graph) : Prop where
  route : Route s.T.toScene s.t s.H J
  support {z} : s.scene.On z → z.2 ≠ 0 → Hard J z → s.Core z.1
  legal : s.Legal J
  paid : s.Fee (s.target 3) (J - pil s.spine)
  hol {z} : s.Band z → Hol J (s.win z)
  lifts : LiftsOn J s.zone

variable {s : Base} {J f : Graph} {i : ℕ} {z : Point}

theorem pil_legal [FourierTheory] (s : Base) : s.Legal (pil s.spine) := by
  intro z hz
  simp only [s.pil_walk hz]
  exact Tempo.Range.const ⟨s.loft.closed.mono (Nat.zero_le _) (s.loft.closed.zero _ _),
    fun h => (h rfl).elim⟩ _

theorem Dock.sent_out [GenericTheory] (hf : s.Dock f) (hn : z.2 ≠ 0) (k : ¬ s.Core z.1) :
    s.send f z = 0 := by
  by_cases hb : s.Belt z.1
  · rw [send, ite_eq_left hb, hf (hb.sized hn) k, mul_zero]
  · exact send_out hb _

theorem close [GenericTheory] [ArcTheory] [PlaneTheory] [FourierTheory]
    (hf : s.Local i (s.target 3) f) (hl : s.Legal (s.initial + f))
    (hr : Route s.T.toScene s.t s.H (s.H + s.send f)) :
    s.Final (s.H + s.send f) where
  route := hr
  support {z} hz hn hard := by
    by_contra k
    apply k (core_of_hard hz hn ?_)
    obtain ⟨a, ha⟩ := hard
    have hx := hf.dock.sent_out (z := walk (0, a) z) hn (mt (core_walk ..).mp k)
    change (s.H + s.send f) (walk (0, a) z) ≠ _ at ha
    rw [Pi.add_apply, Pi.add_apply, hx, hf.dock.sent_out hn k, add_zero, add_zero] at ha
    exact ⟨a, ha⟩
  legal := by
    intro z hz
    have h := s.pil_legal.add hl
    rw [← add_assoc, initial, add_sub_cancel] at h
    have e (x) := hf.sail.sent (hz.walk_ok x)
    simp only [Pi.add_apply, e]
    exact h hz
  paid := by
    intro z hz
    rw [Pi.sub_apply, Pi.add_apply, add_sub_right_comm, hf.sail.sent hz]
    exact (hz.paid.mono (by unfold target; push_cast; xpay s.wt [])).add (hf.fee hz)
  hol hz := hz.input_hol.add ((hf.sail.hol hz).congr
    (fun _ hx => (hf.sail.sent (Window.ok hx)).symm))
  lifts := s.lifts_input.add (hf.lifts.mono (fun _ hz => Band.band hz))

/-! ## Endpoint implications -/

theorem range_band (s : Base) (l : Freq) :
    0 ≤ s.ny (s.reach s.δ l) ∧ s.ny (s.reach s.δ l) ≤ s.ny 4 := by
  unfold Junction.reach
  split
  · exact ⟨s.step_pos.le.trans s.step_le, le_rfl⟩
  · exact ⟨s.step_pos.le, s.step_le⟩

theorem Eligible.inView {l} (h : s.Eligible z l) (hne : l.2 ≠ 0) :
    s.InView z (s.ny (s.reach s.δ l)) :=
  let b := s.range_band l
  ⟨b.1, b.2.trans (by xpay s.wt []), h.2 hne⟩

namespace Final

variable (j : s.Final J)
include j

theorem conic : Plate.Conic J := j.route.conic s.input.conic

theorem range {m : K} (hn : z.2 ≠ 0) (hp : 0 < m) (hm : s.Band (Plate.zoom m z)) :
    s.t.Range (s.Eligible (Plate.zoom m z)) (fun x => J (walk x z)) := by
  have h := (j.legal hm).const_mul m⁻¹
  have e (x) : J (walk x (Plate.zoom m z)) = m * J (walk x z) :=
    j.conic (z := walk x z) hn hp
  simpa only [e, inv_mul_cancel_left₀ hp.ne'] using h

theorem nonaxial [FourierTheory] {m : K} (hn : z.2 ≠ 0)
    (hp : 0 < m) (hm : s.Band (Plate.zoom m z)) (hh : Hard J z) :
    ∃ l, s.Eligible (Plate.zoom m z) l ∧ l.2 ≠ 0 := by
  by_contra! k
  obtain ⟨a, h⟩ := hh
  have e := (j.range hn hp hm).axial s.freq_ne k 0 a
  rw [zero_add, walk_zero] at e
  exact h e

variable [ArcTheory] [PlaneTheory]

theorem tube [FourierTheory] (hz : s.scene.On z) (hn : z.2 ≠ 0) (hh : Hard J z) :
    s.T.Tube () 0 z := by
  have k := j.support hz hn hh
  obtain ⟨m, hp, h⟩ := Plate.exists_zoom_mem_band hn
  have hm : s.Band (Plate.zoom m z) := ⟨k.belt, h⟩
  obtain ⟨l, hl, hw⟩ := j.nonaxial hn hp hm hh
  have a := hm.aim (hl.inView hw)
  let r := s.A₀ - s.ny (s.v 230.32 + 0)
  refine ⟨pos_of_mul_pos_right a.pos hp.le,
    (High.price k).mono (show r ≤ _ by unfold r; xpay s.wt []), ?_⟩
  let y := Plate.zoom m z
  have e : (z.2 0)⁻¹ • z.2 = (y.2 0)⁻¹ • y.2 := by
    dsimp only [y, Plate.zoom]
    rw [Pi.smul_apply, smul_eq_mul, mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hp.ne', mul_one]
  rw [e]
  have k := a.low.inv.smul (s.α_exact.price.smul a.shear)
  rw [shear, smul_inv_smul₀ s.α_ne, smul_sub, inv_smul_smul₀ a.pos.ne'] at k
  exact k.mono (show r ≤ _ by unfold r; xpay s.wt [s.range_band l])

omit j [ArcTheory] [PlaneTheory] in
theorem pitch_zoom (hz : s.T.Optical z) {m : K} (hp : 0 < m) :
    s.T.pitch () (Plate.zoom m z) = s.T.pitch () z := by
  unfold Tour.pitch
  rw [Plate.zoom, hz.conic m hp]
  dsimp only [Label.pitch, Label.b, Label.q, Frame.lab]
  rw [Pi.smul_apply, smul_eq_mul, ← mul_neg,
    mul_left_comm _ m, mul_left_comm _ m (z.2 0), ← mul_add,
    mul_left_comm _ m, mul_left_comm _ m (z.2 0), mul_div_mul_left _ _ hp.ne']

variable {x : Tour.Coord}

theorem spectrum (hx : s.Deep x) {l} (ha : s.t.Active J (s.swirl x) l) :
    s.gate () s.cap (s.T.pitch () (s.swirl x)) l := by
  obtain ⟨m, hp, hm, _, _⟩ := hx.normalizes
  have h := (j.range hx.slit hp hm).active ha
  refine s.loft.move h.1 _ (fun hw => ?_)
  rw [← pitch_zoom hx.optical hp]
  exact (hm.pitch (h.inView hw)).mono (by unfold Params.ny Params.fy; rw [mul_neg, mul_neg])

omit [ArcTheory] [PlaneTheory] in
theorem bill (hx : s.Deep x) :
    Price (s.T.budget 0.25) (J (s.swirl x) - pil s.spine (s.swirl x)) := by
  obtain ⟨m, hp, hm, _, hl⟩ := hx.normalizes
  have he := hl.inv.mul (j.paid hm)
  have k : pil s.spine (Plate.zoom m (s.swirl x)) = m * pil s.spine (s.swirl x) :=
    hx.optical.conic m hp
  rw [Pi.sub_apply, j.conic hx.slit hp, k, ← mul_sub, inv_mul_cancel_left₀ hp.ne'] at he
  exact he.mono (by unfold target; push_cast; xpay s.wt [])

theorem window (hx : s.Deep x) : Hol (J ∘ s.swirl) (s.T.window x) := by
  obtain ⟨m, hp, hm, hc, _⟩ := hx.normalizes
  have g := hx.swirl_hol
  have k := (j.hol hm).comp (f := fun y => Plate.zoom m (s.swirl y))
    (g.fst.pair ((Hol.const _).smul g.snd)) (fun _ => hx.swirl_window hc hm)
  exact ((Hol.const m⁻¹).mul k).congr (fun _ hy => by
    dsimp only [Function.comp_apply]
    rw [j.conic (hx.within hy).slit hp, inv_mul_cancel_left₀ hp.ne'])

variable [GenericTheory]

omit [PlaneTheory] in
theorem readable : LiftsOn (J ∘ s.swirl) s.T.deep := by
  have h := s.lifts_swirl
  let w := h.snd.post Cart.lifts_size
  have pos (x) (hx : s.Deep x) := size_pos (z := s.swirl x) hx.slit
  have k := j.lifts.comp (f := fun x => Plate.zoom (Cart.size (s.swirl x).2)⁻¹ (s.swirl x))
    (h.fst.pair ((w.inv (fun x hx => (pos x hx).ne')).smul h.snd))
    (fun _ (hx : s.Deep _) => hx.belt.sized hx.slit)
  exact (w.mul k).congr (fun x (hx : s.Deep x) => by
    dsimp only [Function.comp_apply]
    rw [j.conic hx.slit (inv_pos.mpr (pos x hx)),
      mul_inv_cancel_left₀ (pos x hx).ne'])

theorem course [FourierTheory] : s.T.Course s.gate s.t J where
  valid := s.input.valid
  conic := j.conic
  periodic := j.route.periodic s.input.periodic
  support _ hz hn hh := ⟨(), j.tube hz hn hh⟩
  paid _ _ hx := j.bill hx
  lifts := j.readable.comp LiftsOn.id.snd (fun _ hx => hx.2)
  hol _ _ hx := j.window hx
  spectrum _ _ hx _ := j.spectrum hx

end Final

variable (s)

abbrev rounds := s.m.v 241.26

theorem rounds_pos : 1 ≤ s.rounds := s.m.pos (by decide +kernel)

theorem reach_fee : s.T.fee ≤ s.target (4+s.rounds) := by
  have le : s.weight ≤ s.grain := by xpay s.wt []
  unfold target
  rw [mul_comm]
  exact mul_le_mul le (show (s.rounds:ℝ) ≤ ↑(4+s.rounds) by
    exact_mod_cast Nat.le_add_left _ _) (Nat.cast_nonneg _) s.grain_nn

theorem within_pages : 2^s.rounds * s.start ≤ s.cap := by
  have lt : s.rounds < s.start := s.m.lt (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have two : 2 ≤ s.start := lt_of_le_of_lt s.rounds_pos lt
  calc
    2^s.rounds * s.start ≤ s.start^s.rounds * s.start :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left two _)
    _ ≤ s.start^(s.start + 2^4096) := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (le_trans (by decide +kernel) two)
        (le_trans (show s.rounds + 1 ≤ s.start from lt) (Nat.le_add_right _ _))
    _ ≤ Slot.step s.start := (Slot.pow_step _).le
    _ ≤ s.cap := s.m.step (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem narrow [GenericTheory] [ArcTheory] [PlaneTheory] [FourierTheory]
    (hs : s.Works) :
    ∃ J, Route s.T.toScene s.t s.H J ∧ s.T.Course s.gate s.t J := by
  obtain ⟨R, g, A, q, l⟩ := Picard.iterate hs s.start_law s.rounds_pos s.within_pages
  have r := route hs q s.reach_fee
  have h := close (ofLaw (q.path.eval hs Price.one)) l r
  exact ⟨_, r, h.course⟩

end Base

omit [Zoom] [Request] [Design] [Forecast] in
theorem outerTheory [GeometryTheory] [PlaneTheory]
    [GenericTheory] [ArcTheory] [FourierTheory]
    [ElemTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] :
    OuterTheory where
  narrow j h v r δ small gate loft t H input :=
    let s : Base := ⟨j, h, v, r, r.geometry, δ, small, gate, loft, t, H, input⟩
    s.narrow s.works

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Ray.Outer.outerTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Outer
