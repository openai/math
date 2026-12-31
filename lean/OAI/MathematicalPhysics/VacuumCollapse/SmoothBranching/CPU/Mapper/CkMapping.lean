module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Mapper.CkMapper
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkRouteAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths.SignalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PlayHinge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.BootPlan

/-!
# The routing maps, unscheduled and scheduled

Prove sharp price, packet, and route rules for the Mapper signals:

* One lit arm at an emitting gate forces the outgoing band.
* A narrow detection at the output gives a backwards trip to
  one emitting event via a significant packet pair (the sign is
  necessarily positive). Price out trips for sharp costs; use them
  also to propagate bands.
* For a scheduled transfer we need a precise match with a sum
  over routes. Split off just a finite set of emitting events.
  Apply the pair rule of `Paths` to them, using the compact
  sources here and discarding the negative component. Backwards
  trips suffice again on the rest.

This gives actual `MapAPI` and `RouteAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Mapper

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Ultra.LocalTactic Ultra.ShowStd Ultra.UPar

open Ultra Param Code Cal Stab Paths Lens
open Ribbons (mark hinge)
open scoped ContDiff

attribute [local instance] signals

/-! ## Band propagation on emission -/

variable {n : Hy Fld} {E : Hy Terms} {F : Hy CFld} {p d : Hy ℝ}
  {g g' : Hy Gate} {i j : Hy ℤ} {y : Hy ℕ} {b b' : Hy Beam} {k : Fin 4}
  {s : Shelf} {sel : Hy Select} {x : Hy (V 4)}

section
variable [Device] [Built] [Ribbons]

def basis : Hy (Gate → ℤ → Mat 4 4) :=
  fun g i => Matrix.of fun j => (inFace g i j).stamp.k

open PlayHinge
variable [Program] [Annual] [Bench] [Stock] [Colors] [Scale] [RibbonsOK]

lemma row (t : StampOn .logic g i) (k : Fin 4) : Cost 0 (basis g i k) :=
  (Cost.of_one ((Ingress.spike_jet (ingress t.toStamp) .refl k).val.mono level_le_sub)).of_eq
    ((gate t.toStamp).mono fun h => h k)

lemma det (t : StampOn .logic g i) : 1 ≲[sub] (basis g i).det := by
  have bound := ((RibbonsOK.sharp t.alive).logic (emitters t)).det.2
  refine (bound.mono level_le_sub).trans (.of_ev_eq ?_)
  filter_upwards [gate t.toStamp, (Ingress.mildU (ingress t.toStamp)).one.diff .refl]
    with _ g d
  rw [spike_eq _ _ d]
  exact congrArg Matrix.det (Matrix.ext fun j => congrFun (g j).symm)

lemma outgoing (t : StampOn .logic g i) :
    Ev ((outFace g i).stamp.k = gateJump g • signed (basis g i)) := by
  filter_upwards [(RibbonsOK.sharp t.alive).resonant, emitters t] with _ r m
  exact r g m

variable [AnnualOK] [StampOK]

lemma cone_one [Drum] (t : StampOn .logic g i) (f : Lit g i k F)
    (m : Mic (0.5 * σ0) (mark g i) b.x) (hit : Hit F b p) :
    Cone 1 (inFace g i k) b := by
  have := hit.ok.fact
  obtain ⟨pos, bd, ang⟩ := f b m p hit.std hit.test
  refine ⟨?_, (Mic.of_eq (t.inCenter k)).trans (pos.mono (by upar)),
    (Cost.of_real ang).mono (by upar)⟩
  by_contra low
  have freq : Cost (-freq 1) b.k := Budget.StrictBound.bound low
  have bd : Cost e (gateH g i • b.k - basis g i k) := bd
  have u : Cost e (gateH g i • b.k) :=
    ((gate_exact t.toStamp).cost.smul freq).mono (by upar)
  have r : Cost e (basis g i k) := by simpa using u.sub bd
  have v := (det_row _ (row t) r k).real
  simp at v
  exact hit.ok.strict_rpow (by show_std []) (by upar) ((det t).trans v)

end

section

variable [Device] [Program] [Built] [Annual] [Ribbons] [Drum] [Filters]
  [DeviceOK] [AnnualOK] [StampOK] [MaskAPI] [BoxChartAPI] [FocusTheory] [TestAPI]
  [Quartic] [RootOK]
variable [Bench] [Stock] [Colors] [RibbonsOK] [BuiltOK]
  [WriterMap] [Schedule] [ScheduleOK]

variable [Scale]

/-- The sending frequencies in the outgoing cone have to be in band.
Indeed, write them as the signed sum of the arm frequencies, which obey
the (strong enough) arm angular constraints by our clamps. Apply the
linear algebra of `one_arm`. -/
lemma release (t : StampOn .logic g i) (em : Ev (emit g i = some y))
    (r : Run n E) (lit : ∃ k : Fin 4, Lit g i k (E k))
    (hit : Hit (source n .logic E) b p) (m : Mic (0.5 * σ0) (mark g i) b.x)
    (out : Cone 0.70 (outFace g i) b) :
    OnBand (cal.h (g.nextY y)) (outFace g i) b := by
  have := hit.ok.fact
  obtain ⟨k, c, eq, _, leg⟩ := hit.inputs r t m.zero
  obtain ⟨j, lit⟩ := lit
  let u : Hy (Fin 4 → V 4) := fun j => gateH g i • k j
  have eq : Ev (signed u = gateH g i • b.k) := by
    filter_upwards [eq] with _ e
    rw [← e, signed, signed, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  have amp := gate_exact t.toStamp
  have patch : Cost e (signed u - signed (basis g i)) := by
    refine one_arm _ (row t) (det t) ?_ ?_ ?_ (j := j)
      (lit ⟨b.x, k j⟩ m _ (leg j).2.std (leg j).2.test).2.1
    · exact fun a =>
        (amp.cost.smul ((leg a).2.band ((r.admits a).mic hit.ch))).mono (by upar)
    · exact fun a => ((leg a).1.dir.mono (by upar)).of_eq
        (amp.pos.mono fun pos => dirErr_smul pos _ _)
    · apply (out.dir.mono (by upar)).of_eq
      filter_upwards [eq, amp.pos, outgoing t] with _ eq pos res
      rw [eq, dirErr_smul pos, res, dirErr_symm, ← dirErr_smul (gateJump_pos g),
        dirErr_symm]
  have sz : Cost 0 (gateJump g) :=
    Cost.of_real_one ((std_gateJump.map₂ (std_gate t.mem) (· <| ·)).level_bound.mono level_le_sub)
  have emits : Emit g i y := ⟨t.alive.year, em⟩
  change Cost e _
  apply (sz.smul_left patch).of_eq
  filter_upwards [outgoing t, eq, t.alive.gateH_eq emits.active emits.bank]
    with _ res eq rat
  rw [res, eq, rat, smul_sub, smul_smul, gateJump_eq g y,
    div_mul_cancel₀ _ (cal.h_pos y).ne']

end

/-! ## Compact sources -/

section

variable [Device] [Built] [Annual] [Program] [Ribbons] [AnnualOK] [Scale]

lemma folded_support (t : Stamp g i) (v : Ev (folded g i F x ≠ 0)) :
    Mic floor (mark g i) x := by
  refine t.cut_mic (by show_std []) (by upar) ?_
  filter_upwards [v] with _ v e
  exact v (by rw [folded, Pi.smul_apply', e, zero_smul])

lemma folded_one (t : Stamp g i) (m : Mic (0.8 * σ0) (mark g i) x) :
    Ev (folded g i F x = F x) := by
  filter_upwards [t.cut_one (p := floor) (by show_std []) (by show_std []) (by upar) m]
    with _ e
  rw [folded, Pi.smul_apply', e, one_smul]

variable [DeviceOK] [StampOK]

lemma compact (t : Stamp g i) (h : Admits F) :
    RouteSource sendSpot (mark g i) (folded g i F) where
  smooth := h.cd.mono fun c => (chi_smooth ..).smul c
  moderate := by
    obtain ⟨p, sp, c⟩ := h
    refine ⟨p, sp, fun x => ?_⟩
    by_cases hx : InCh x
    · exact folded_type t (c.typed hx)
    have := t.ok.fact
    refine Typed.zero.congr (Mic.eventuallyEq (p := 0) ?_)
    intro y e
    by_contra bad
    exact hx ((t.ch.mic (folded_support t (ev_not.mpr bad))).mic e.symm)
  supp _ v :=
    haveI := t.ok.fact; (folded_support t v).mono (by upar)

end

section
open scoped Ultra.Grow

variable [Device] [Program] [Built] [Annual] [Ribbons] [Drum] [Filters]
  [DeviceOK] [AnnualOK] [StampOK] [MaskAPI] [BoxChartAPI] [FocusTheory] [TestAPI]
  [Quartic] [RootOK]

def pack : Hy (Fld → Terms → Gate → ℤ → CFld) :=
  fun n E g i => folded g i (source n .logic E)

variable [Bench] [Stock] [Colors] [RibbonsOK] [Scale]

lemma sent (t : StampOn .logic g i) (r : Run n E)
    (sd : Std YY d) (grant : Grant d E g i) :
    SentFold d n E g i (pack n E g i) := by
  have := t.ok.fact
  have h := r.src .logic
  have c := compact t.toStamp h
  refine ⟨c.smooth, folded_support t.toStamp, ?_, ?_, ?_⟩
  · obtain ⟨p, sp, bound⟩ := c.moderate
    intro x
    refine typed_sharpen sp (by show_std [sd]) (by upar) (fun y _ => bound y) fun y _ => ?_
    by_cases z : Ev (pack n E g i y = 0)
    · exact Cost.zero.of_eq z
    have m := folded_support t.toStamp (ev_not.mpr z)
    have v := source_value r t (m.mono (by upar)) sd grant
    exact Cost.smul_left (floor_type t.toStamp y).val v
  · intro lit x m
    have same := source_pass r (t.ch.mic m) t (fun j _ _ =>
      cone_one t (lit j) (m.mono (by upar)))
    intro bad
    exact same (bad.trans (.of_ev_eq ((folded_one t.toStamp m).mono fun e =>
      congrArg (fun z => ‖z - _‖) e)))
  · intro lit x
    refine or_iff_not_imp_left.mpr fun far => ?_
    by_cases z : Ev (pack n E g i x = 0)
    · vgrow [z]
    have m := folded_support t.toStamp (ev_not.mpr z)
    have hx := t.ch.mic m
    refine Hit.tiny hx ((folded_window t.toStamp h).micTyped hx) ?_
    intro k d hit
    have v := hit.strip (h.mic hx) (floor_type t.toStamp)
    obtain ⟨k, _, _, _, leg⟩ := v.inputs r t m.zero
    exact far (lit 0 ⟨_, k 0⟩ (m.mono (by upar)) _ (leg 0).2.std (leg 0).2.test).1

variable [BuiltOK] [WriterMap] [Schedule] [ScheduleOK]

lemma primed (t : StampOn .logic g i) (em : Ev (emit g i = some y))
    (r : Run n E) (lit : ∃ k : Fin 4, Lit g i k (E k)) :
    Primed g i y (pack n E g i) := by
  have := t.ok.fact
  have h := r.src .logic
  refine ⟨compact t.toStamp h, ?_⟩
  intro b m cone d sd test
  have hit : Hit (pack n E g i) b d := ⟨t.ch.mic m, sd, test⟩
  exact release t em r lit (hit.strip (h.mic hit.ch) (floor_type t.toStamp))
    (m.mono (by upar)) (cone_of_catch (gate_exact t.toStamp) (by norm_num) cone)

end

/-! ## The backwards packet trip -/

section
variable [Scale]

lemma tag_std {u : Hy ℝ} (tag : EnvTag k u d) : Std YY d := by
  rcases tag with h | ⟨_, c, sc, _, _, e⟩
  · exact (Std.const _).congr (h.mono Eq.symm)
  · exact Std.congr (by show_std [sc]) (e.mono Eq.symm)

lemma target [Device] [Built] (t : StampOn s g i) (k : Hy (Fin 4)) :
    Ev (volts.target ⟨g, k⟩ = s.price) := by
  filter_upwards [t.shelf] with _ e
  rw [← e]
  by_cases h : g.kind = .write <;> simp [Levels.target, Shelf.price, Gate.shelf, volts, h]

lemma writes [Device] [Built] (t : StampOn .write g i) : Ev (g.kind = .write) := by
  filter_upwards [t.shelf] with _ e
  simpa [Gate.shelf] using e

variable [Fact Scale.Ok] {f : Hy Face}

lemma Cone.small {q : ℝ} (c : Cone q f b) (pos : Ev (0 < angle q)) :
    dirErr b.k f.stamp.k ≺[Budget.level YY] 1 :=
  fun h => scaleOk.strict_rpow (by show_std []) pos ((h.mono level_le_sub).trans c.dir.real)

lemma Cone.freq_min (c : Cone 1 f b) (fr : Freq b.k d) : Ev (0.995 ≤ d) := by
  have hi : hh ^ (-freq 1) ≲[sub] hh ^ (-d) :=
    Budget.Bound.trans c.high (.trans (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (le_add_of_nonneg_right zero_le_one))) fr.2.1)
  upar [(scaleOk.rpow_le_rpow (by show_std []) (by show_std [fr.1])).mp hi]

end

lemma Admits.side [Clock] (v : Bool) (h : Admits F) : Admits (side v F) := by
  cases v
  · exact h.flip
  · exact h

lemma Admits.wave [Clock] [Drum] [GreenOps] [GreenAPI]
    (h : Admits F) (v : ValidN n) : Admits (green n F) :=
  let ⟨_, sp, ch⟩ := h; ⟨_, by show_std [sp], green_law.ch v sp ch⟩

section

variable [Device] [Built] [Annual] [Ribbons] [Filters] [Quartic] [GreenOps]

def partialRoute : Hy (Bool → Select → Fld → Shelf → Terms → Terms) :=
  fun v sel n s E => land n s (side v (launch n sel E))

lemma route_sum [UIdx] (sel : Select) (n : Fld) (s : Shelf) (E : Terms) :
    route sel n s E = partialRoute true sel n s E + partialRoute false sel n s E :=
  map_add (land n s) ..

variable [Program] [Drum] [DeviceOK] [AnnualOK] [StampOK] [MaskAPI] [RootOK] [GreenAPI]

lemma Run.actual (r : Run n E) (sel : Hy Select) (s : Shelf) : Run n (route sel n s E) :=
  receive_run r.valid ((r.launched sel).both.wave r.valid) s

lemma Run.part (r : Run n E) (v : Bool) (sel : Hy Select) (s : Shelf) :
    Run n (partialRoute v sel n s E) :=
  receive_run r.valid (((r.launched sel).side v).wave r.valid) s

variable [BoxChartAPI] [FocusTheory] [TestAPI] [Ch.Green] [GreenPairAPI] [Schedule] [WireAPI]

section
variable [Scale]

structure Trip (sel : Hy Select) (n : Hy Fld) (E : Hy Terms)
    (s : Shelf) (g' : Hy Gate) (j : Hy ℤ) (k : Fin 4) (b' : Hy Beam) (d : Hy ℝ) where
  g : Hy Gate
  i : Hy ℤ
  b : Hy Beam
  p : Hy ℝ
  size : Hy ℝ
  std : Std YY d
  price_std : Std YY p
  on : On send sel g i
  hit : Hit (source n .logic E) b (p + touchFee)
  pos : Mic (0.5 * σ0) (mark g i) b.x
  cone : Cone 0.70 (outFace g i) b
  wire : WireResult g i g' j k b b' size
  lower : hh ^ (d + touchFee - (-s.price) + packetFee - p) ≲[sub] size
  dest : StampOn s g' j
  landing : Mic σ0 (mark g' j) b'.x

/-- From a detection on either sign we get a trip (and the sign
was positive). Backtrack through the sampling clamp, use Green
propagation, then backtrack through the sending clamp. This sets
up precisely the input for `WireAPI.through`. Note that we have
some position slack at both clamps and that the through rule
respects the *exact* beams. That is important for bonuses
depending on phases at the target. -/
lemma partial_trip {v : Bool} (r : Run n E) (t : StampOn s g' j)
    (m : Mic 0 (mark g' j) b'.x) (out : Hit (partialRoute v sel n s E k) b' d) :
    v = true ∧ Nonempty (Trip sel n E s g' j k b' d) := by
  have := t.ok.fact
  have src := (r.launched sel).side v
  have mid := src.wave r.valid
  obtain ⟨⟨_, pos', cone'⟩, h⟩ :=
    through_at (l := sampled s k) mid out t.toStamp m
  obtain ⟨u', fr, _⟩ := h.freq (mid.mic h.ch)
  have hi := cone'.freq_min fr
  obtain ⟨_, _, b, _, _, _, p, z, _, le, sp, test, lower, nz⟩ :=
    GreenPairAPI.green_pair r.valid src.window h.ch h.std fr (by upar [hi]) h.test
  have back := (Hit.mk z.src.center sp test).side
  obtain ⟨⟨g, i, on, pos, cone⟩, hit⟩ :=
    through (l := send) (r.src .logic) back
  have pos : Mic Lens.send.radius (mark g i) b.x := by cases v <;> exact pos
  obtain ⟨rfl, wire⟩ := WireAPI.through (v := v) (k := k) z nz (by upar [hi, le]) hi
    on.toStampOn t.toStamp (pos.mono (by upar))
    (cone.small (by simp only [Lens.aperture]; upar)) (pos'.mono (by upar))
    (cone'.small (by simp only [Lens.aperture]; upar))
  exact ⟨rfl, ⟨⟨g, i, b, p, _, out.std, sp, on, by simpa only [price, sub_zero] using! hit,
    pos.mono (by upar), cone, wire, lower, t, pos'⟩⟩⟩

lemma trip (r : Run n E) (t : StampOn s g' j)
    (m : Mic 0 (mark g' j) b'.x) (out : Hit (route sel n s E k) b' d) :
    Nonempty (Trip sel n E s g' j k b' d) := by
  simp only [route_sum, Pi.add_apply] at out
  rcases out.add with h | h <;> exact (partial_trip r t m h).2

lemma negative (r : Run n E) (t : StampOn s g' j) (m : Mic 0 (mark g' j) x) :
    ‖partialRoute false sel n s E k x‖ ≺[powb] 1 := by
  have hx := t.ch.mic m
  refine Hit.tiny (F := partialRoute false sel n s E k) hx
    (((r.part false sel s).admits k).mic hx) ?_
  intro k' _ hit
  cases (partial_trip (b' := ⟨x, k'⟩) r t m hit).1

/-! ### Pricing out trips -/

def Funded (sel : Hy Select) (d : Hy ℝ) (E : Hy Terms) : Prop :=
  ∀ (g : Hy Gate) (i : Hy ℤ), On send sel g i → Grant d E g i

omit [GreenOps] [GreenAPI] [Ch.Green] [GreenPairAPI] [WireAPI] in
lemma Trip.charge (v : Trip sel n E s g' j k b' p)
    (r : Run n E) (fund : Funded sel d E)
    {z : Hy ℝ} (sz : Std YY z) (bill : WirePrice ⟨g', k⟩ v.size z) :
    Ev (d - mapFee + z + 4 < p) := by
  have pay := v.hit.grant r v.on.toStampOn v.pos (fund _ _ v.on)
  have price : hh ^ (p + touchFee - (-s.price) + packetFee - v.p)
      ≲[sub] hh ^ (s.price - 4 * a - wireFee + z) := by
    apply (v.lower.trans bill).trans
    refine .of_ev_eq ?_
    filter_upwards [target v.dest k] with _ e
    rw [e]
  have cost := (v.hit.ok.rpow_le_rpow (by show_std [v.std, v.price_std])
    (by show_std [sz])).mp price
  upar [pay, cost]

lemma award (r : Run n E) (fund : Funded sel d E)
    (t : StampOn s g' j) (m : Mic 0 (mark g' j) x)
    {z : Hy ℝ} (sd : Std YY d) (sz : Std YY z)
    (bonus : ∀ (k' : Hy (V 4)) (p : Hy ℝ) (v : Trip sel n E s g' j k ⟨x, k'⟩ p),
      WirePrice ⟨g', k⟩ v.size z) :
    Cost (d - mapFee + z) (route sel n s E k x) := by
  have hx := t.ch.mic m
  refine Hit.cost (F := route sel n s E k) hx
    (((r.actual sel s).admits k).mic hx) (by show_std [sd, sz]) ?_
  intro k' hit
  obtain ⟨v⟩ := trip (b' := ⟨x, k'⟩) r t m hit
  exact ev_const.mp (by upar [v.charge r fund sz (bonus _ _ v)])

omit [RootOK] [GreenAPI] [BoxChartAPI] [FocusTheory] [TestAPI] [Ch.Green] [GreenPairAPI]
  [Schedule] [WireAPI] in
lemma route_support (hx : InCh x) (nz : Ev (route sel n s E k x ≠ 0)) :
    ∃ (g : Hy Gate) (i : Hy ℤ), StampOn s g i ∧ Mic σ0 (mark g i) x :=
  let ⟨_, _, a, p⟩ := Lens.support (l := sampled s k) hx nz
  ⟨_, _, a.toStampOn, p⟩

end

lemma receipt (r : Run n E) (sd : Std YY d)
    (fund : ∀ [Scale], Funded sel d E) :
    Receipt s (d - mapFee) (route sel n s E) where
  support _ _ hx nz := route_support hx nz
  near k _ t m nz := support_near (l := sampled s k) t m nz
  ball k := by
    refine ((r.actual sel s).admits k).sharpen (by show_std [sd]) ?_
    intro _ x hx
    by_cases z : Ev (route sel n s E k x = 0)
    · exact Cost.zero.of_eq z
    obtain ⟨_, _, t, m⟩ := route_support hx (ev_not.mpr z)
    simpa only [add_zero] using award (k := k) r fund t m.zero sd (.const 0)
      (fun _ _ v => v.wire.cost)
  env k _ _ h t m tag := by
    subst s
    exact award r fund t m sd (tag_std tag) (fun _ _ v => v.wire.env (writes t) tag)
  tail k _ h t m ne far := by
    subst s
    have := t.ok.fact
    exact (award (k := k) r fund t m sd (by show_std [])
      (fun _ _ v => v.wire.tail (writes t) ne far.bound)).mono (by upar)
  align k _ _ h t m sp cheap narrow := by
    subst s
    obtain ⟨v⟩ := trip (k := k) (sel := sel) r t m ⟨t.ch.mic m, sp, narrow⟩
    rcases v.wire.align (writes t) with good | bad
    · exact good
    · exact (ev_const.mp (by upar [cheap, v.charge r fund (by show_std []) bad]) : False).elim

end

lemma enabled_some [Schedule] (h : Ev (enabled g i)) :
    ∃ y : Hy ℕ, Ev (emit g i = some y) := by
  refine ⟨(emit g i).getD 0, ?_⟩
  filter_upwards [h] with _ e
  cases eq : emit g i
  · exact (e eq).elim
  · rfl

section

variable [Device] [Program] [Built] [Annual] [Ribbons] [Drum] [Filters]
  [DeviceOK] [AnnualOK] [StampOK] [MaskAPI] [BoxChartAPI] [FocusTheory] [TestAPI]
  [Quartic] [RootOK]
  [GreenOps] [GreenAPI] [Ch.Green] [GreenPairAPI] [Schedule] [WireAPI]
variable [Bench] [Stock] [Colors] [RibbonsOK] [BuiltOK]
  [WriterMap] [ScheduleOK]

lemma lit [Scale] (r : Run n E)
    (l : ∀ (g : Hy Gate) (i : Hy ℤ), On send enabled g i →
      ∃ k : Fin 4, Lit g i k (E k))
    (t : StampOn s g' j) :
    Lit g' j k (qSched n s E k) := by
  intro b m d sd test
  obtain ⟨v⟩ := trip (k := k) (sel := enabled) r t m.zero ⟨t.ch.mic m, sd, test⟩
  obtain ⟨y, em⟩ := enabled_some v.on.selected
  exact ⟨v.landing, v.wire.band em (release v.on.toStampOn em r
    (l _ _ v.on) v.hit v.pos v.cone), v.wire.angle em⟩

theorem makeMap : MapAPI where
  out_linear := route_linear all
  sched_linear := route_linear enabled
  write_linear := write_linear
  out_path s _ _ _ _ := route_path all s
  sched_path s _ _ _ _ := route_path enabled s
  write_path hc sp field base r := (source_path .write hc sp field base r).map realPart
  write := writing_ch
  play v sp e hx :=
    replay v (((Run.mk v ⟨_, sp, e⟩).launched all).both.wave v) hx
  out _ _ _ _ _ v sp e sd f :=
    receipt ⟨v, _, sp, e⟩ sd (fun _ _ a => f _ _ a.toStampOn)
  sched _ _ _ _ _ v sp e sd f :=
    receipt ⟨v, _, sp, e⟩ sd (fun _ _ a => f _ _ a.toStampOn a.selected)
  off _ _ _ _ _ v sp e sd f := by
    simp only [← route_off]
    exact receipt ⟨v, _, sp, e⟩ sd (fun _ _ a => f _ _ a.toStampOn a.selected)
  lit _ _ _ _ v sp e f _ _ t _ :=
    lit ⟨v, _, sp, e⟩ (fun _ _ a => f _ _ a.toStampOn a.selected) t

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Mapper.makeMap

end

/-! ## Summing the schedule

Work backwards from one receiver. It has a controlled finite set of
incoming paths. Group these into keys (source, cycle, year); match
exactly one piece of the sending signal per key. Although the sending
map is glued over *all* keys (even unbounded cycles), it suffices to
split off the incoming keys: trips from the remainder are excluded.
-/

structure Key where
  g : Gate
  i : ℤ
  y : ℕ
  deriving DecidableEq, Inhabited

abbrev Logbook := Key → Route → Journey

section

variable [Schedule] [UIdx]

def lookup (g : Gate) (i : ℤ) : Key := ⟨g, i, (emit g i).getD 0⟩

def pick (a : Key) : Select := fun g i => enabled g i ∧ lookup g i = a

lemma picked {a : Key} (e : emit a.g a.i = some a.y) : pick a a.g a.i :=
  ⟨by simp [enabled, e], by simp [lookup, e]⟩

def rest (A : Finset Key) : Select := fun g i => enabled g i ∧ lookup g i ∉ A

def tag (j : ℤ) (p : Route) : Key :=
  let e := (recv p.wire j).getD (0, 0)
  ⟨p.wire.src, e.1, e.2⟩

def log (j : ℤ) (book : Logbook) (p : Route) : Journey :=
  book (tag j p) p

variable [Built]

def incoming (t : Terminal) (j : ℤ) : Finset Route :=
  layout.paths.filter (fun p => p.wire.dst = t ∧ recv p.wire j ≠ none)

def keys (t : Terminal) (j : ℤ) : Finset Key := (incoming t j).image (tag j)

variable {t : Terminal} {j : ℤ} {p : Route} {a : Key}

lemma incoming_iff :
    p ∈ routes a.g a.i t j a.y ↔ p ∈ incoming t j ∧ tag j p = a := by
  cases a
  cases e : recv p.wire j <;> simp [routes, tag, incoming, e]
  rename_i z
  cases z
  simp
  tauto

lemma key_iff : a ∈ keys t j ↔ (routes a.g a.i t j a.y).Nonempty := by
  simp [keys, Finset.Nonempty, incoming_iff]

variable (F : Gate → ℤ → CFld) (book : Logbook)

def entry (a : Key) (p : Route) : Msg := (book a p).last p (F a.g a.i)

def page (t : Terminal) (j : ℤ) (a : Key) : Msg :=
  ∑ p ∈ routes a.g a.i t j a.y, entry F book a p

lemma parcel_eq (w : Wire) (hw : w ∈ layout.wires) (e : w.dst = t) :
    parcel w j F (log j book) =
      ∑ p ∈ incoming t j with p.wire = w, entry F book (tag j p) p := by
  unfold parcel
  cases h : recv w j with
  | none =>
    symm
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨m, rfl⟩ := Finset.mem_filter.mp hp
    exact ((Finset.mem_filter.mp m).2.2 h).elim
  | some z =>
    cases z
    refine Finset.sum_bij (fun x _ => Route.mk w x) (fun x _ => ?_) ?_ ?_ ?_
    · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨layout.mem_paths.mpr hw, e, by simp [h]⟩, rfl⟩
    · simp
    · rintro ⟨w', x⟩ hp
      exact ⟨x, Finset.mem_univ _, congrArg (fun u => Route.mk u x)
        (Finset.mem_filter.mp hp).2.symm⟩
    · simp [entry, log, tag, h]

lemma pages : manifest t j F (log j book) = ∑ a ∈ keys t j, page F book t j a := by
  trans ∑ p ∈ incoming t j, entry F book (tag j p) p
  · unfold manifest
    refine Eq.trans (Finset.sum_congr rfl (fun w h => parcel_eq F book w
      (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2)) ?_
    refine Finset.sum_fiberwise_of_maps_to ?_ _
    intro p h
    obtain ⟨h, e, _⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨layout.mem_paths.mp h, e⟩
  · have inc : ∀ p ∈ incoming t j, tag j p ∈ keys t j :=
      fun _ h => Finset.mem_image_of_mem _ h
    rw [← Finset.sum_fiberwise_of_maps_to inc]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold page
    have e : routes a.g a.i t j a.y = (incoming t j).filter (tag j · = a) := by
      ext
      rw [Finset.mem_filter, incoming_iff]
    rw [e]
    exact Finset.sum_congr rfl fun _ h => by rw [(Finset.mem_filter.mp h).2]

variable [Device] [Annual] [Ribbons] [Filters] [Quartic] [GreenOps]

lemma split_keys (A : Finset Key) (n : Fld) (s : Shelf) (E : Terms) :
    qSched n s E = (∑ a ∈ A, route (pick a) n s E) + route (rest A) n s E := by
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, zero_add,
      show rest ∅ = enabled by funext g i; simp [rest]]
    rfl
  | @insert a A h ih =>
    rw [ih, Finset.sum_insert h, add_comm (route _ _ _ _), add_assoc]
    congr 1
    apply route_split
    · intro g i
      by_cases e : lookup g i = a <;> simp [rest, pick, e, h]
    · exact fun _ _ m v => v.2 (Finset.mem_insert.mpr (.inl m.2))

end

/-! ## Ignoring negligible errors -/

section
variable [Scale] {V : Type*} [SeminormedAddCommGroup V] {u v : Hy V}

def Tiny (u : Hy V) := ‖u‖ ≺[powb] 1

variable [Fact Scale.Ok]

lemma tiny_iff : Tiny u ↔ ∀ d : Hy ℝ, Std YY d → Cost d u := scaleOk.negl_iff

namespace Tiny

lemma add (a : Tiny u) (b : Tiny v) : Tiny (u + v) :=
  tiny_iff.mpr fun d sd => (tiny_iff.mp a d sd).add (tiny_iff.mp b d sd)

lemma smul [NormedSpace ℝ V] {z : Hy ℝ} (a : Tiny u) (c : Cost d z) (sd : Std YY d) :
    Tiny (z • u) :=
  tiny_iff.mpr fun p sp =>
    (c.smul (tiny_iff.mp a (p - d) (by show_std [sd, sp]))).mono (by upar)

lemma congr (a : Tiny u) (e : Ev (u = v)) : Tiny v :=
  tiny_iff.mpr fun d sd => (tiny_iff.mp a d sd).congr e

lemma sum {z : Hy (Key → V)} {A : Hy (Finset Key)} (sa : Std YY A.card)
    (each : ∀ a : Hy Key, Ev (a ∈ A) → Tiny (z a)) :
    Tiny (∑ a ∈ A, z a) :=
  tiny_iff.mpr fun d sd =>
    Cost.sum_card
      (Cost.of_real_one ((sa.map Nat.cast).level_bound.mono level_le_sub))
      (fun a h => tiny_iff.mp (each a h) d sd)

end Tiny
end

lemma tiny_transfer [Clock] [ClockOK] [Drum] [Filters] [MaskAPI] [GreenOps] [GreenAPI]
    [Scale] {G : Hy CFld} {region : Hy (Beam → Prop)}
    (hx : InCh x) (v : ValidN n) (e : ∀ z : Hy (V 4), InCh z → Ev (F z = G z)) :
    Tiny (scopeMask region (green n F) x - scopeMask region (green n G) x) := by
  have := hx.ok.fact
  apply tiny_iff.mpr
  intro d sd
  let p : Hy ℝ := d + packetFee + 3 * (S : ℝ)
  have sp : Std YY p := by unfold p; show_std [sd]
  have win : WindowCh (x 0) p (F - G) := by
    intro z hz _
    have eq : Ev (F - G =ᶠ[nhds z] 0) := by
      refine Mic.eventuallyEq (p := 0) fun y m => ?_
      filter_upwards [e y (hz.mic m)] with _ eq
      simp [eq]
    exact ⟨Typed.zero.congr eq, eq.mono fun eq => contDiffAt_const.congr_of_eventuallyEq eq⟩
  have t := (MaskAPI.window (p := region) (by show_std [sp]) (green_law.window v sp win)
    x hx (.refl _)).1
  simp only [map_sub] at t
  exact Cost.mono t.val (by unfold p; upar)

variable {t : Hy Terminal} {a : Hy Key}

section

variable [Device] [Built] [Program] [Annual] [Ribbons] [Drum] [Filters]
  [DeviceOK] [AnnualOK] [StampOK] [MaskAPI] [Scale]

lemma send_single [Schedule] (src : StampOn .logic a.g a.i)
    (em : Ev (emit a.g a.i = some a.y)) (hx : InCh x) :
    Ev (Lens.send.op (pick a) F x = Lens.send.masked a.g a.i F x) := by
  have := hx.ok.fact
  have on : On send (pick a) a.g a.i := ⟨src, em.mono picked⟩
  have eq (m : Mic 0 (mark a.g a.i) x) :
      Ev (Lens.send.op (pick a) F x =
        stampCut Lens.send.radius a.g a.i x • Lens.send.masked a.g a.i F x) := by
    simpa only [rate, price, Real.rpow_zero, one_smul] using at_on on F m
  by_cases close : Mic floor (mark a.g a.i) x
  · filter_upwards [eq close.zero, src.toStamp.cut_one send.std
      (by show_std []) (by upar) close] with _ e one
    rw [e, one, one_smul]
  have zero : Ev (Lens.send.masked a.g a.i F x = 0) := by
    have miss (z : Hy (V 4)) (m : Mic (1 / 3) x z) : Ev (folded a.g a.i F z = 0) := by
      by_contra bad
      exact close ((folded_support src.toStamp (ev_not.mpr bad)).trans (m.symm.mono (by upar)))
    simpa using! MaskAPI.congr (p := send.region a.g a.i) (g := 0) hx
      (fun _ _ => .of_forall .rfl) miss
  by_cases m : Mic 0 (mark a.g a.i) x
  · filter_upwards [eq m, zero] with _ e z
    rw [e, z, smul_zero]
  have off : Ev (Lens.send.op (pick a) F x = 0) := by
    by_contra bad
    obtain ⟨g, i, act, pos⟩ := support hx (ev_not.mpr bad)
    have same : Ev (mark g i = mark a.g a.i) :=
      act.selected.mono fun h => congrArg (fun q : Key => mark q.g q.i) h.2
    exact m ((Mic.of_eq same).symm.trans pos.zero)
  filter_upwards [off, zero] with _ e z
  rw [e, z]

lemma arrival (dst : StampOn s t.gate j) (near : Mic σ0 (mark t.gate j) x) :
    Ev (receive s F t.slot x = stampCut σ0 t.gate j x •
      (gateH t.gate j ^ (-s.price) • scopeMask (receiveMask t j) F x)) := by
  obtain ⟨k, eq⟩ := pin t.slot
  let l := sampled s k
  have on : On l all t.gate j := ⟨dst, .of_forall trivial⟩
  have := dst.ok.fact
  have mask : Ev (l.masked t.gate j F x = scopeMask (receiveMask t j) F x) := by
    apply MaskAPI.congr (dst.ch.mic near)
    · intro b _
      filter_upwards [eq] with _ e
      rw [receiveMask, e]; rfl
    · exact fun _ m => folded_one dst.toStamp
        ((near.trans (m.mono (by upar))).mono (by upar))
  filter_upwards [eq, at_on on F near.zero, mask] with _ e atx m
  rw [e]
  change l.op all F x = _
  rw [atx, m, smul_comm]
  rfl

end

section

variable [Device] [Program] [Built] [Annual] [Ribbons] [Drum] [Filters]
  [DeviceOK] [AnnualOK] [StampOK] [MaskAPI] [BoxChartAPI] [FocusTheory] [TestAPI]
  [Quartic] [RootOK]
  [GreenOps] [GreenAPI] [Ch.Green] [GreenPairAPI] [Schedule] [WireAPI]
variable [Scale]

/-! ### Match a piece

One sender copy. By `send_single`, sending is exact masked
emission. That fact is local to the chamber; by `tiny_transfer`
it is sufficient for matching after propagation. Thus by
`arrival` we get precisely the masked kernel from
`Matched`, times the final cutoff, up to negligible error.
And we can discard the negative sign. -/

lemma piece [Pass.Ink] (r : Run n E)
    (dst : StampOn s t.gate j) (near : Mic σ0 (mark t.gate j) x)
    (src : StampOn .logic a.g a.i) (em : Ev (emit a.g a.i = some a.y))
    {book : Hy Logbook}
    (matched : Matched n a.g a.i t j a.y (pack n E a.g a.i) (book a)) :
    Tiny (route (pick a) n s E t.slot x -
      stampCut σ0 t.gate j x •
        deliver (inFace t.gate j t.slot) (page (pack n E) book t j a) x) := by
  have := dst.ok.fact
  let L : Hy CFld := launch n (pick a) E
  let raw : Hy CFld := scopeMask (emitMask a.g a.i) (pack n E a.g a.i)
  let readout : Hy (CFld → EAlg.Ten ℂ) :=
    fun F => gateH t.gate j ^ (-s.price) • scopeMask (receiveMask t j) (green n F) x
  let goal : Hy (EAlg.Ten ℂ) :=
    deliver (inFace t.gate j t.slot) (page (pack n E) book t j a) x
  have first : Tiny (readout L - readout raw) := by
    unfold readout
    simp only [← smul_sub]
    exact (tiny_transfer (dst.ch.mic near) r.valid (fun _ => send_single src em)).smul
      (power (gate_exact dst.toStamp) (by show_std [])).cost (by show_std [])
  have second : Tiny (readout raw - goal) := by
    apply Tiny.congr (matched.agrees near)
    filter_upwards [target dst t.slot] with _ e
    change volts.target t = _ at e
    rw [e]
    unfold goal page
    rw [map_sum, Finset.sum_apply]
    rfl
  obtain ⟨k, eq⟩ := pin t.slot
  apply (((first.add second).smul (dst.toStamp.cut (p := σ0) (by show_std []) x).val
    (.const _)).add (negative (sel := pick a) (k := k) r dst near.zero)).congr
  filter_upwards [arrival (F := green n L) dst near, eq] with _ read slot
  change partialRoute true (pick a) n s E t.slot x = stampCut σ0 t.gate j x • readout L at read
  rw [route_sum, Pi.add_apply, Pi.add_apply, read, ← slot,
    sub_add_sub_cancel, smul_sub, sub_add_eq_add_sub]

/-- There can be no trip from the residue after the split; all
its stamps are enabled, so a trip would force the presence of a
connecting wire and thus the inclusion of that key. -/
lemma residue (r : Run n E)
    (dst : StampOn s t.gate j) (near : Mic σ0 (mark t.gate j) x) :
    Tiny (route (rest (keys t j)) n s E t.slot x) := by
  obtain ⟨k, eq⟩ := pin t.slot
  have := dst.ok.fact
  apply Tiny.congr (u := route (rest (keys t j)) n s E k x)
  · have h := (r.actual (rest (keys t j)) s).admits k
    have hx := dst.ch.mic near
    refine Hit.tiny (F := route (rest (keys t j)) n s E k) hx (h.mic hx) ?_
    intro k' d hit
    obtain ⟨v⟩ := trip (b' := ⟨x, k'⟩) r dst near.zero hit
    obtain ⟨_, em⟩ := enabled_some (v.on.selected.mono fun r => r.1)
    apply ev_const.mp
    filter_upwards [v.on.selected, v.wire.enabled em, em, eq] with _ sel nonempty em e
    apply sel.2
    rw [key_iff, lookup]
    rw [em]
    rw [show (⟨t.gate, k⟩ : Terminal) = t from by rw [← e]] at nonempty
    exact nonempty
  · filter_upwards [eq] with _ e
    rw [e]

end

/-! ## Simultaneous matching -/

lemma finite_choice {α β : Type} [Inhabited α] [Inhabited β]
    (R : Hy α → Hy β → Prop) (loc : Local₂ YY R)
    {A : Hy (Finset α)} (sa : Std YY A.card)
    (ex : ∀ z : Hy α, Ev (z ∈ A) → ∃ v : Hy β, R z v) :
    ∃ f : Hy (α → β), ∀ z : Hy α, Ev (z ∈ A) → R z (f z) := by
  classical
  let saved : Hy (ℕ → α) :=
    fun i => if h : i < A.card then (A.equivFin.symm ⟨i, h⟩).1 else default
  let index : Hy (α → ℕ) :=
    fun z => if h : z ∈ A then (A.equivFin ⟨z, h⟩).val else 0
  have h : Local₂ YY (fun (i : Hy ℕ) v => R (saved i) v) :=
    loc.comp (t := fun (q : Hy (ℕ × β)) => (saved q.1, q.2)) (by show_local)
  obtain ⟨f, hf⟩ := Local.choose _ h
  refine ⟨fun z => f (index z), ?_⟩
  intro z m
  have std : Std YY (index z) :=
    sa.of_le (m.mono fun m => by
      rw [show index z = (A.equivFin ⟨z, m⟩).val from dite_eq_left m]
      exact (Fin.isLt _).le)
  have id : Ev (saved (index z) = z) := by
    filter_upwards [m] with _ m
    simp [index, saved, m]
  have take := hf (index z) std (ex _ (by
    filter_upwards [id, m] with _ e m
    rwa [e]))
  exact (loc.congr (x := (saved (index z), f (index z))) (y := (z, f (index z)))
    (id.mono fun e => Prod.ext e rfl)).mp take

lemma number [Built] [BuiltOK] [Schedule] :
    Std YY (keys t j).card :=
  (BuiltOK.std_layout.map (fun l => l.paths.card)).of_le
    (.of_forall (Finset.card_image_le.trans (Finset.card_filter_le ..)))

lemma trace [Device] [DeviceOK] [Built] [WriterMap] [Schedule] [ScheduleOK] [Scale]
    (dst : StampOn s t.gate j) (m : Ev (a ∈ keys t j)) :
    StampOn .logic a.g a.i ∧ Ev (emit a.g a.i = some a.y) := by
  obtain ⟨p, h⟩ := ev_exists.mp (m.mono fun m => key_iff.mp m)
  have recv : Recv p.wire j a.i a.y :=
    ⟨h.mono (fun m => layout.mem_paths.mp (Finset.mem_filter.mp m).1), dst.alive,
      h.mono fun m => (Finset.mem_filter.mp m).2.2.2⟩
  have emit : Emit a.g a.i a.y := by
    refine ⟨recv.sends.emits.alive, ?_⟩
    filter_upwards [recv.sends.emits.eq, h] with _ em m
    rwa [(Finset.mem_filter.mp m).2.1] at em
  exact ⟨⟨⟨emit.mem.mono (fun m => (layout.mem_emitters.mp m).1), emit.alive⟩,
    emit.mem.mono fun m => ite_eq_right (layout.mem_emitters.mp m).2⟩, emit.eq⟩

section

variable [Device] [Built] [Schedule] [Annual] [Ribbons] [Filters] [GreenOps] [Pass.Ink]
  [Scale] {book : Hy Logbook} {src : Hy (Gate → ℤ → CFld)}

def Sync (n : Hy Fld) (t : Hy Terminal) (j : Hy ℤ) (src : Hy (Gate → ℤ → CFld))
    (book : Hy Logbook) : Prop :=
  ∀ a : Hy Key, Ev (a ∈ keys t j) →
    Matched n a.g a.i t j a.y (src a.g a.i) (book a)

lemma Sync.ok (h : Sync n t j src book)
    {p : Hy Route} (e : Ev (p.wire.dst = t)) (recv : Recv p.wire j i y) :
    JourneyOK n i y p (log j book p) := by
  let a : Hy Key := ⟨p.wire.src, i, y⟩
  have m : Ev (p ∈ routes a.g a.i t j a.y) := by
    filter_upwards [recv.1, e, recv.2.2] with _ mem d r
    exact Finset.mem_filter.mpr ⟨layout.mem_paths.mpr mem, rfl, d, r⟩
  have ok : JourneyOK n i y p (book a p) :=
    (h a (m.mono fun m => key_iff.mpr ⟨_, m⟩)).journey m
  have loc : Local YY (JourneyOK n i y p) := by show_local
  refine (loc.congr ?_).mp ok
  filter_upwards [m] with _ m
  rw [log, (incoming_iff.mp m).2]

end

variable [Device] [Program] [Built] [Annual] [Ribbons] [Drum] [Filters]
  [DeviceOK] [AnnualOK] [StampOK] [MaskAPI] [BoxChartAPI] [FocusTheory] [TestAPI]
  [Quartic] [RootOK]
  [GreenOps] [GreenAPI] [Ch.Green] [GreenPairAPI] [Schedule] [WireAPI]
variable [Pass.Ink] [WriterMap] [ScheduleOK] [BuiltOK]

lemma tracks [Scale] (r : Run n E) (dst : StampOn s t.gate j)
    {book : Hy Logbook} (h : Sync n t j (pack n E) book)
    (near : Mic σ0 (mark t.gate j) x) :
    Tiny (qSched n s E t.slot x - stampCut σ0 t.gate j x •
      deliver (inFace t.gate j t.slot) (manifest t j (pack n E) (log j book)) x) := by
  have := dst.ok.fact
  have z := Tiny.sum (z := fun a => route (pick a) n s E t.slot x -
      stampCut σ0 t.gate j x •
        deliver (inFace t.gate j t.slot) (page (pack n E) book t j a) x)
    (number (t := t) (j := j)) (fun a m =>
      piece r dst near (trace dst m).1 (trace dst m).2 (h a m))
  apply (z.add (residue r dst near)).congr
  refine .of_forall ?_
  intro
  rw [split_keys (keys t j), pages, map_sum,
    Pi.add_apply, Finset.sum_apply, Pi.add_apply, Finset.sum_apply,
    Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_apply, sub_add_eq_add_sub]

variable [Bench] [Stock] [Colors] [RibbonsOK] [PairAPI]

theorem makeRoute : RouteAPI where
  arrives s t j _ d n E dst v sp e sd fund := by
    have r : Run n E := ⟨v, _, sp, e⟩
    have : ∃ book : Hy Logbook, Sync n t j (pack n E) book := by
      refine finite_choice
        (fun (a : Hy Key) b => Matched n a.g a.i t j a.y (pack n E a.g a.i) b)
        (by unfold Local₂; show_local) number ?_
      intro a m
      obtain ⟨src, em⟩ := trace dst m
      have lit := (fund _ _ src (em.mono fun e => by rw [e]; simp)).2
      exact PairAPI.match_gate v src (m.mono fun m => key_iff.mp m) (primed src em r lit)
    obtain ⟨book, h⟩ := this
    exact ⟨pack n E, log j book, fun _ _ src en => sent src r sd (fund _ _ src en).1,
      fun _ _ _ => h.ok, fun _ => tracks r dst h⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Mapper.makeRoute

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Mapper
