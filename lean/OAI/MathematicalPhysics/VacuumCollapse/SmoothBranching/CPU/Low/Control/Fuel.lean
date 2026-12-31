module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Control.Watch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Playback of force windows

We use a `bus` of force responses, superposed over a finite window of
cycles. For a matching anchor we use the wide window. For causal
construction use the narrow window, which reads far enough into the past
but only slightly ahead into the future (still within `Zone`). At
any time in the near past, this bus remains an accurate substitute for
the wide one.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Control

set_option autoImplicit false

public section
noncomputable section

open scoped FilterAll RealArith Ultra.Grow Ultra.UPar

open Ultra Ultra.Budget Param Cal Weyl
open scoped Matrix.Norms.Elementwise ContDiff

/-! ## Window notions -/

lemma pospart {x y : Hy ℝ} (e : Ev (x ≤ y) := by upar) :
    max x 0 ≲[level YY] y :=
  .of_abs_le <| e.mono fun e => by
    rw [abs_of_nonneg (le_max_right ..)]
    exact max_le (e.trans (le_abs_self _)) (abs_nonneg _)

variable {c t u : Hy ℝ}

section

variable [Scale]

/-- A generously wide time neighborhood; still small enough to fall
within book and bus range. -/
@[expose] def Around (c t : Hy ℝ) : Prop :=
  t - c ≲[level YY] L^2

namespace Around

lemma of_near (ok : Scale.Ok) (h : NearTime c t) : Around c t :=
  Budget.Bound.trans h (by ugrow [ok.one_strict_L])

lemma trans (h : Around c t) (g : Around t u) : Around c u :=
  Budget.Bound.trans (.of_ev_eq (.of_forall (sub_add_sub_cancel _ t _).symm))
    (Budget.Bound.add g h)

lemma symm (h : Around c t) : Around t c :=
  Budget.Bound.trans (.of_ev_eq (.of_forall (neg_sub _ _).symm))
    (Budget.Bound.neg h)

lemma book (h : Around c t) (ok : Scale.Ok) : Ev (|t-c| ≤ L^3) := by
  unfold Around at h
  ugrow [h, ok.one_strict_L, ok.L_pos]

lemma fuel (h : Around c t) (ok : Scale.Ok) : Ev (|t-c| ≤ L^4) := by
  unfold Around at h
  ugrow [h, ok.one_strict_L]

lemma subpow (h : Around c t) (ok : Scale.Ok) : t - c ≲[sub] 1 :=
  (Budget.Bound.mono h level_le_sub).trans (by ugrow [ok.L_sub])

lemma alive [Device] [DeviceOK] (h : Around c t) (hc : Alive c) : Alive t :=
  hc.shift ((h.subpow hc.ok).mono sub_le_powb)

lemma zone (h : Around c t) (ok : Scale.Ok) (e : Ev (t ≤ c)) :
    Zone c t := by
  have s := h.symm
  unfold Around at s
  constructor
  · ugrow [pospart (x := c-t) (y := c-t), s, ok.one_strict_L]
  · ugrow [pospart (show Ev (t-c ≤ 0) by upar [e]), ok.one_strict_L]

end Around
end

/-- Not too far into the future. -/
@[expose] def Heard (c t : Hy ℝ) : Prop := Lim (max (t-c) 0)

lemma Heard.of_lim (h : Lim (t-c)) : Heard c t := by
  exact (pospart (y := t-c)).trans h

lemma Heard.of_le (e : Ev (t ≤ c)) : Heard c t := by
  unfold Heard Lim
  ugrow [pospart (show Ev (t-c ≤ 0) by upar [e])]

lemma Heard.trans (h : Heard c t) (g : Heard t u) : Heard c u := by
  have e : Ev (u-c ≤ max (t-c) 0 + max (u-t) 0) := by
    exact .of_forall ((by ring : u-c = (t-c)+(u-t)).le.trans
      (add_le_add (le_max_left ..) (le_max_left ..)))
  exact (pospart e).trans (Budget.Bound.add h g)

variable [Device] [Scale] {p : Hy ℤ}

/-- Annual logarithm (so no scale argument needed). -/
@[expose] def yearLog : Hy (ℝ → ℝ) :=
  fun c => cal.L (cal.year c)

@[expose] def lead (wide : Bool) : Hy (ℝ → ℝ) :=
  fun c => if wide then yearLog c ^ 2 else √(yearLog c)

/-- Cycle window. -/
@[expose] def spanPages (wide : Bool) : Hy (ℝ → Finset ℤ) :=
  fun c => clip (c - yearLog c ^ 2) (c + lead wide c)

variable {wide : Bool}

omit [Scale] in
lemma in_span [UIdx] (c : ℝ) (p : ℤ) :
    p ∈ spanPages wide c ↔ -(yearLog c ^ 2) < cal.time p - c ∧
      cal.time p - c ≤ lead wide c := by
  rw [spanPages, mem_clip]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> rarith [a, b]

variable [DeviceOK]

lemma log_eqv (hc : Alive c) : yearLog c ≐[level YY] L :=
  (aliveYear_iff_alive.mpr hc).same_L

lemma log_pos (hc : Alive c) : Ev (0 < yearLog c) :=
  (aliveYear_iff_alive.mpr hc).late.huge_L.pos

lemma log_sq (hc : Alive c) : yearLog c ^ 2 ≲[level YY] L^2 := by
  ugrow [log_eqv hc]

lemma lead_width (hc : Alive c) : lead wide c ≲[level YY] L^2 := by
  cases wide
  · change √(yearLog c) ≲[_] _
    ugrow [log_eqv hc, hc.ok.one_strict_L]
  · exact log_sq hc

lemma card_span (wide : Bool) (hc : Alive c) :
    Cost (E := ℝ) 0 (spanPages wide c).card := by
  apply card_clip
  have h := lead_width (wide := wide) hc
  exact Around.subpow (Budget.Bound.trans (.of_ev_eq (by upar)) (h.add (log_sq hc))) hc.ok

lemma around_span (hc : Alive c) (e : Ev (p ∈ spanPages wide c)) :
    Around c (cal.time p) :=
  sandwich (log_sq hc).neg (lead_width (wide := wide) hc)
    (e.mono fun e => let g := (in_span ..).mp e; ⟨g.1.le, g.2⟩)

lemma zone_span (hc : Alive c) (e : Ev (p ∈ spanPages false c)) :
    Zone c (cal.time p) := by
  have h := (around_span hc e).symm
  have g : Ev (cal.time p - c ≤ √(yearLog c)) :=
    e.mono fun e => ((in_span ..).mp e).2
  unfold Around at h
  constructor
  · ugrow [pospart (x := c - cal.time p) (y := c - cal.time p), h, hc.ok.one_strict_L]
  · ugrow [pospart g, hc.ok.one_strict_L, log_eqv hc]

lemma full_span (hc : Alive c) (n : NearTime c (cal.time p))
    (h : wide = false → Heard c (cal.time p)) :
    Ev (p ∈ spanPages wide c) := by
  unfold NearTime at n
  simp only [in_span]
  refine ev_and.mpr ⟨?_, ?_⟩
  · ugrow [n, hc.ok.one_strict_L, log_eqv hc]
  · cases wide
    · have g := h rfl
      unfold Heard Lim at g
      change Ev (_ ≤ √(yearLog c))
      refine Ev.mono (p := max _ _ ≤ _) ?_ (fun e => (le_max_left _ 0).trans e)
      ugrow [g, hc.ok.one_strict_L, log_eqv hc, log_pos hc]
    · change Ev (_ ≤ yearLog c ^ 2)
      ugrow [n, hc.ok.one_strict_L, log_eqv hc]

/-! ## Force windows -/

/-- At this slice both force windows need to be accurate. Wide
windows can look into the future, but narrow windows cover only
the near past. -/
structure Listening (wide : Bool) (c t : Hy ℝ) : Prop where
  near : NearTime c t
  heard : wide = false → Heard c t

omit [Device] [DeviceOK] in
lemma Listening.later (h : Listening wide c t) (ok : Scale.Ok) (g : Lim (u-t)) :
    Listening wide c u :=
  ⟨h.near.trans (.of_lim ok g), fun e => (h.heard e).trans (.of_lim g)⟩

lemma Listening.full (h : Listening wide c t) (hc : Alive c)
    (n : NearTime (cal.time p) t) (e : Heard t (cal.time p)) :
    Ev (p ∈ spanPages wide c) :=
  full_span hc (h.near.trans n.symm) (fun w => (h.heard w).trans e)

/-- Zone cost or, in wide mode, global cost. -/
structure Supplied (wide : Bool) (c a : Hy ℝ) (R : Hy Fld) : Prop where
  alive : Alive c
  smooth : Ev (ContDiff ℝ ∞ R)
  price (t : Hy ℝ) : (wide = false → Zone c t) → FldJet (S+1000) t a R
  std : Std YY a

variable {a : Hy ℝ} {R : Hy Fld} {z : Hy Plate}

omit [DeviceOK] in
lemma Supplied.full (hc : Alive c) (h : Force A R) (wide : Bool) :
    Supplied wide c A R :=
  ⟨hc, h.1.1, fun _ _ x hx _ => Scaled.now h.2 x hx, by upar⟩

omit [DeviceOK] in
lemma Supplied.inherit (h : Supplied wide c a R) (ht : Alive t)
    (e : wide = false → Zone c t) :
    Supplied false t a R :=
  ⟨ht, h.smooth, fun _ g => h.price _ fun w => (e w).trans (g rfl), h.std⟩

variable [Playback]

/-- The bus: superposition of single cycle responses. -/
@[expose] def bus (wide : Bool) : Hy (ℝ → Plate → Fld →ₗ[ℝ] Pair) :=
  fun c z => ∑ p ∈ spanPages wide c, fuel z p

omit [Scale] [DeviceOK] in
lemma bus_apply [UIdx] (wide : Bool) (c : ℝ) (z : Plate) (R : Fld) :
    bus wide c z R = ∑ p ∈ spanPages wide c, fuel z p R :=
  LinearMap.sum_apply ..

abbrev FullView := View health (kReader+1)

variable [FuelOk]

lemma Supplied.single (h : Supplied wide c a R)
    (hz : AlivePlate z) (n : NearTime c t) (e : Ev (p ∈ spanPages wide c)) :
    FullView t a (fuel z p R) := by
  have ok := h.alive.ok
  have g := around_span h.alive e
  refine .of_obs (FuelOk.bound hz (time_alive.mp (g.alive h.alive)) a R h.std h.smooth ?_
    t ((g.symm.trans (.of_near ok n)).fuel ok))
  intro u d
  apply h.price
  rintro rfl
  exact (zone_span h.alive e).trans (.of_lim ok d)

lemma Supplied.view (h : Supplied wide c a R)
    (hz : AlivePlate z) (n : NearTime c t) :
    FullView t a (bus wide c z R) := by
  simp only [bus_apply]
  have := hz.ok.fact
  exact View.sum (card_span wide h.alive) (fun _ e => h.single hz n e)

@[expose] def strip (wide : Bool) : Hy (ℝ → Plate → ℤ → Fld → Pair) :=
  fun c z p R => if p ∈ spanPages wide c then fuel z p R else 0

omit [Scale] [DeviceOK] [FuelOk] in
lemma sum_strip [UIdx] (wide : Bool) (c : ℝ) (z : Plate) (R : Fld) (s : Finset ℤ)
    (e : spanPages wide c ⊆ s) :
    (∑ p ∈ s, strip wide c z p R) = bus wide c z R := by
  unfold strip
  rw [← Finset.sum_subset e (fun _ _ d => ite_eq_right d), bus_apply]
  exact Finset.sum_congr rfl (fun _ h => ite_eq_left h)

lemma strip_fade (hc : Alive c) (hr : Force A R)
    (hz : AlivePlate z) (n : NearTime c t)
    (g : ¬ (NearTime (cal.time p) t ∧ Heard t (cal.time p))) (wide : Bool) :
    LowView t (1000*A) (strip wide c z p R) := by
  have := hc.ok.fact
  by_cases e : Ev (p ∈ spanPages wide c)
  · refine View.of_eq ?_ (e.mono fun e => ite_eq_left e)
    apply View.on_ghost (a := A)
    intro u d
    have m := NearTime.of_lim hc.ok d
    refine ⟨((Supplied.full hc hr wide).single hz (n.trans m) e).lower, ?_⟩
    have a := around_span hc e
    apply FuelOk.fade hz (time_alive.mp (a.alive hc)) hr u
      ((a.symm.trans (.of_near hc.ok (n.trans m))).fuel hc.ok)
    exact not_and_or.mp fun h => g ⟨h.1.trans m.symm, (Heard.of_lim d).trans h.2⟩
  · exact View.zero.of_eq ((ev_not.mpr e).mono fun e => ite_eq_right e)

theorem bus_agree {wide' : Bool} {c' : Hy ℝ} {z' : Hy Plate}
    (hr : Force A R) (hc : Alive c) (hc' : Alive c')
    (hz : AlivePlate z) (hz' : AlivePlate z') (j : Ev (cal.Adj z z'))
    (n : Listening wide c t) (n' : Listening wide' c' t) :
    LowView t (1000*A) (bus wide c z R - bus wide' c' z' R) := by
  have := hc.ok.fact
  refine (View.sum (s := spanPages wide c ∪ spanPages wide' c')
    (f := fun p => strip wide c z p R - strip wide' c' z' p R) ?_ ?_).of_eq ?_
  · apply ((card_span wide hc).add (card_span wide' hc')).of_le
    exact .of_forall (by simp; exact_mod_cast Finset.card_union_le ..)
  · intro p _
    by_cases g : NearTime (cal.time p) t ∧ Heard t (cal.time p)
    · have e := n.full hc g.1 g.2
      have e' := n'.full hc' g.1 g.2
      refine View.of_eq ?_ (filter_all _ => congrArg₂ (· - ·) (ite_eq_left ¡e) (ite_eq_left ¡e'))
      apply View.on_ghost (a := A)
      intro u d
      have m := NearTime.of_lim hc.ok d
      exact ⟨(((Supplied.full hc hr _).single hz (n.near.trans m) e).sub
        ((Supplied.full hc' hr _).single hz' (n'.near.trans m) e')).lower,
        FuelOk.close hz hz' j p u (time_alive.mp ((around_span hc e).alive hc))
          (g.1.trans m) R hr⟩
    · exact (strip_fade hc hr hz n.near g _).sub (strip_fade hc' hr hz' n'.near g _)
  · exact .of_forall (by intro; rw [Finset.sum_sub_distrib,
      sum_strip _ _ _ _ _ Finset.subset_union_left,
      sum_strip _ _ _ _ _ Finset.subset_union_right])

/-! ## Force charge for one job

Charge at the following stack edge (`due`): this allows discerning
every band of the job, while still leaving a long delay before the
effect on tape. We can thus charge, as an addition to the destination
cue, the kick needed to balance the force debt. We will also have to
compensate for echoes (the issue with the stabilizer).
-/

@[expose] def due : Hy (ℤ → ℝ) :=
  fun i => edge (i+1)

/-- The force bus to charge. -/
@[expose] def localBus : Hy (ℤ → Fld →ₗ[ℝ] Pair) :=
  fun i => bus false (due i) (plate i)

variable {i k : Hy ℤ}

section
omit [FuelOk]

omit [Playback] in
lemma due_near (hi : AliveStack i) : NearTime (start i) (due i) :=
  (start_near hi).symm.trans (shift_near hi (succ_limited _))

omit [Playback] in
lemma due_alive (hi : AliveStack i) : Alive (due i) :=
  edge_alive (succ_alive hi)

omit [Playback] in
lemma due_src_near (h : AliveStack k) : NearTime (edge k) (due (src k)) := by
  simpa only [origin, dest_src] using
    (origin_near (src_alive h)).symm.trans (due_near (src_alive h))

omit [Playback] in
lemma adj_write (hc : Alive c) (n : NearTime c (start i)) :
    Ev (cal.Adj (focus c) (plate i)) := by
  simpa only [start_label, plate] using focus_adj hc n

variable [RatesOk]

lemma due_src_early (hz : AlivePlate z) (h : AliveStack k) :
    Ev (0.95 ≤ stamp z (edge k) - stamp z (due (src k)) ∧
      stamp z (edge k) - stamp z (due (src k)) ≤ 1.05) := by
  have g := stamp_flight hz (src_alive h)
  simp only [origin, dest_src] at g
  unfold due
  upar [g, stamp_succ hz (src_alive h), stamp_write hz (src_alive h)]

omit [DeviceOK] in
lemma le_of_stamp (hz : AlivePlate z) (e : Ev (stamp z t ≤ stamp z u)) :
    Ev (t ≤ u) :=
  filter_all _ => (¡(stamp_strictMono hz)).le_iff_le.mp ¡e

lemma scout_due {v : Hy Pair} (hi : AliveStack i)
    (h : ∀ t : Hy ℝ, Listening false (due i) t → ReadView t a v) :
    Scouted i a v := by
  have := hi.ok.fact
  have hz := plate_alive hi
  have s := stamp_succ hz hi
  constructor
  · intro t e
    exact h t ⟨(due_near hi).symm.trans ((dates hi).short _ e), fun _ =>
      .of_le (le_of_stamp hz (by unfold due; upar [s, stamp_dwell hz hi e]))⟩
  · intro l d t e
    exact (h t ⟨(due_near hi).symm.trans ((dates hi).wide d _ e), fun _ =>
      .of_le (le_of_stamp hz (by unfold due; upar [s, stamp_read hz hi d e]))⟩).mono
      (by upar [tab_nonneg hi d])

end

lemma fixed_agree [RatesOk]
    (hr : Force A R) (hc : Alive c) (hi : AliveStack i) (n : NearTime c (start i)) :
    Scouted i (1000*A) (bus true c (focus c) R - localBus i R) :=
  scout_due hi fun _ d => (bus_agree hr hc (due_alive hi) (focus_alive hc)
    (plate_alive hi) (adj_write hc n)
    ⟨(n.trans (due_near hi)).trans d.near, by simp⟩ d).lower

variable [Tables] [Program] [Gram.Solver]

@[expose] def kickback : Hy (ℤ → Fld →ₗ[ℝ] EndW) :=
  fun i => (LinearMap.mulLeft ℝ (Gram.Solver.invert (recv0 i))).comp
    ((debt i).comp (localBus i))

variable [RatesOk] [Meter] [TablesOk] [Tuned] [Gram.SolverOk]

section
omit [FuelOk] [DeviceOK] [RatesOk] [Program] [Tuned]

lemma inverts (hi : AliveStack i) :
    Gram.Inverts (recv0 i) (Gram.Solver.invert (recv0 i)) :=
  Gram.SolverOk.invert hi.ok (recv_base hi).wider.depth (TablesOk.recv hi).nom

lemma pack_invert (hi : AliveStack i) :
    Pack Gram.boxOut 0 (Gram.Solver.invert (recv0 i)) :=
  ⟨(inverts hi).depth, Cost.of_bound (by simpa using (inverts hi).cost)⟩

lemma pack_error (hi : AliveStack i) :
    Pack (colDepth + Gram.boxOut) (10000*A)
      (recv0 i * Gram.Solver.invert (recv0 i) - 1) := by
  have := hi.ok.fact
  exact ⟨((recv_base hi).mul (pack_invert hi)).depth.mono fun d =>
    WOp.depth_sub_le d (by simp), (inverts hi).error⟩

end

omit [Gram.Solver] [Gram.SolverOk] in
lemma local_pack (hi : AliveStack i) (h : Supplied false (due i) a R) :
    Pack (colDepth + Gram.boxOut) (a-11) (debt i (localBus i R)) :=
  (scout_due hi (fun _ d => (h.view (plate_alive hi) d.near).lower)).debt hi

lemma kickback_pack (hi : AliveStack i) (h : Supplied false (due i) a R) :
    Pack rowDepth (a-11) (kickback i R) := by
  have := hi.ok.fact
  exact ((pack_invert hi).mul (local_pack hi h)).relax

/-- At an anchor the local kickback settles the force debt. -/
theorem force_paid (hr : Force A R) (hc : Alive c) (hi : AliveStack i)
    (n : NearTime c (start i)) :
    Cost (900*A) (debt i (bus true c (focus c) R) - recv0 i * kickback i R) := by
  have := hi.ok.fact
  have p := (pack_error hi).mul (local_pack hi (.full (due_alive hi) hr false))
  refine ((((fixed_agree hr hc hi n).debt hi).cost.mono (by upar)).sub
    (p.cost.mono (by upar))).of_eq ?_
  exact .of_forall (by
    intro
    rw [map_sub, sub_mul, one_mul, sub_sub_sub_cancel_right, mul_assoc]
    rfl)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Control
