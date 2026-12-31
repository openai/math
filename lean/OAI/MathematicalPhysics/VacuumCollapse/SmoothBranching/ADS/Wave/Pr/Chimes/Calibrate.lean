module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Chimes.Acoustic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Chimes.Mallet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.PortalTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveMachineEngineAD

/-!
# Calibration, keyboard and the insertion test

Reflecting proof, ADS iprice. Use two of the calibration tests
as clock and angle marks on the regular solution. Authorize the
marked station with the pilot near any reinflation of the pilot
solution; use a finer neighborhood for divided stations. We
track the forecast with these marks on arbitrary tests; in
addition to the hit there's a **four-component** shift.

Also show the regular solution near the pilot one has a nonzero
transverse electric component in the axial frame.

What we export to the pricing problem:
the chime channel mimics a sitewise control column — modulo

* a compensating column (`latch`): itself a test column,
  with small price cost; can detect its amplitude by
  testing against just two physical actions once its
  lateral coefficient is known zero;
* an extra torque row (`sway`) on controls, with leading
  asymptotic the frozen torque row.

We prepare the channel and the two corrections here.
In particular we install a test that's arranged to
have zero kick for the given satellite occupation
array (we'll do this even when **varying** those
occupations in the proof). Thus to leading precision
the resulting potential reading doesn't feel movements
of the calibrated clock or axes; we can recover
control columns by insertion. This completes the channel.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Chimes

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Pack Screen Matrix

variable [Request] [Design] [Block] [Loom]

/-! ## First-order swing -/

section
omit [Loom]

/-- Read axis of the transpose (to first order). -/
private def needle (Q : KMat 3 3) : KV 3 :=
  ![(Q 1 2 - Q 2 1)/2, (Q 2 0 - Q 0 2)/2, (Q 0 1 - Q 1 0)/2]

private theorem skew_needle (Q : KMat 3 3) :
    Lab.skewAxle (needle Q) = (2 : K)⁻¹ • (Qᵀ - Q) := by
  ext i j
  rw [Lab.skewAxle, of_apply, Matrix.smul_apply, Matrix.sub_apply, transpose_apply,
    smul_eq_mul, inv_mul_eq_div]
  fin_cases i <;> fin_cases j <;> simp [needle, cross3, arr3, ← neg_div]

private theorem table_orth (θ : K) :
    (turntable θ)ᵀ * turntable θ = 1 := by
  ext i j
  have d : θ.sin * θ.sin + θ.cos * θ.cos = 1 := by
    simpa only [pow_two] using θ.sin_sq_add_cos_sq
  rw [mul_apply, Fin.sum_univ_three, one_apply]
  fin_cases i <;> fin_cases j <;> simp [turntable, d, (add_comm ..).trans d, mul_comm θ.cos θ.sin]

private theorem table_small {θ : K} (h : Price pitch θ) :
    Price pitch (turntable θ - 1) := by
  have d : Price pitch (θ - 0) := by simpa using h
  have s : Price pitch θ.sin := by simpa using d.sin_sub
  have q : Price pitch (θ.cos - 1) := by simpa using d.cos_sub
  intro i j
  fin_cases i <;> fin_cases j <;> simp [turntable, one_apply] <;> assumption

private theorem needle_price {p} {Q R : KMat 3 3} (h : Price p (Q-R)) :
    Price p (needle Q - needle R) := by
  have f (i j) : Price p ((Q i j - Q j i)/2 - (R i j - R j i)/2) := by
    have d i j : Price p (Q i j - R i j) := h i j
    rw [← sub_div, sub_sub_sub_comm]
    zprice [d i j, d j i]
  intro i; fin_cases i
  exacts [f 1 2, f 2 0, f 0 1]

variable [ArcTheory] [ElemTheory]

private theorem needle_z {θ : K} (h : Price pitch θ) :
    Price (2*pitch) (needle (turntable (-θ)) 2 - θ) := by
  have d : Price pitch (θ - 0) := by simpa using h
  rw [show needle (turntable (-θ)) 2 = θ.sin by simp [needle, turntable]]
  simpa [(hasDifZ_sin _ _).difZ] using
    (hol_sin 0).price_sub_difZ_disc (p := 0) (fun _ _ => by zprice []) (d.high (by zprice [])) d

private theorem needle_turn {θ : K} {R : KMat 3 3} (o : Rᵀ * R = 1)
    (pr : Price (1.05 * pitch) (R-1)) (h : Price pitch θ) :
    let Q := R * turntable (-θ)
    Price pitch (needle Q) ∧ Price (1.05*pitch) (needle Q 2 - θ) ∧
    Price (2*pitch) (Qᵀ - 1 - Lab.skewAxle (needle Q)) := by
  let T := turntable (-θ)
  intro Q
  have t : Price pitch (T-1) := table_small h.neg
  have a : Price (1.05*pitch) (Q-T) := by
    rw [show Q-T = (R-1)*T by rw [sub_mul, one_mul]]
    exact (pr.matMul (show Price 0 T by zprice [t])).mono (by zprice [])
  have b : Price pitch (Q-1) := (a.mono (by zprice [])).sub_trans t
  refine ⟨?_, (needle_price a 2).sub_trans ((needle_z h).mono (by zprice [])), ?_⟩
  · simpa only [show needle 1 = 0 by ext i; fin_cases i <;> simp [needle], sub_zero]
      using needle_price b
  · have e : Qᵀ * Q = 1 := by
      rw [transpose_mul, mul_assoc, ← mul_assoc _ R, o, one_mul, table_orth]
    have w : Qᵀ - 1 - Lab.skewAxle (needle Q) =
        (- (2 : K)⁻¹) • ((Q - 1)ᵀ * (Q - 1)) := by
      rw [skew_needle, transpose_sub, transpose_one, mul_sub, sub_mul, e, one_mul, mul_one]
      module
    rw [w]
    have bt : Price pitch (Q - 1)ᵀ := fun i j => b j i
    zprice [bt.matMul b]

end

/-! ## The marks -/

def key (i : Fin 2) : Lever := ![none, some 2] i

variable [OptNorm] [Loft] [Vapor] [Lit] [Tide] [FloodLaw] [Mallet]

def stamp : Script →ₗ[K] Signal := embed Lit.x.grid

def marks : Marks where
  ticks i := stamp (anchor (key i))
  target i := hit 1 Lit.x.X (anchor (key i))
  radius := mon pitch * Lit.x.grid.u 0
  ang := mon pitch
  inv := mon (-pitch) • (1 : KMat 2 2)

section
variable [Beacon] [Quay]

private theorem radius : ExactPrice (pitch + (Bb + Jj)) marks.radius :=
  (show ExactPrice pitch (mon pitch) by zprice []).mul Quay.full.primary

private theorem radius_pos : 0 < marks.radius :=
  mul_pos (mon_pos _) (Quay.full.pos _)

structure Sets (v : Boat) (g : Lab.LabTen) (z : Dose) : Prop where
  camp : Camp v z
  hall : ∃ w, Hall w v g
  ortho : (getQ (centerConn g))ᵀ * getQ (centerConn g) = 1
  near : Price (1.05 * pitch) (getQ (centerConn g) - 1)

variable {v : Boat} {z : Dose} {g : Lab.LabTen} {β : Script} {b : ℝ}

namespace Sets

variable (s₀ : Sets v g z)
include s₀

variable [ArcTheory] [ElemTheory]

omit [Beacon] [Quay] in
private theorem adjust {x} (p : Price 0 x) :
    ∃ h, Swing v.grid (pose g (marks.step x)) (marks.step x 0) h ∧
      ∀ i, Price (1.05*pitch) (h (key i) - mon pitch * x i) := by
  obtain ⟨_, H⟩ := s₀.hall
  have t (i) : Price pitch (mon pitch * x i) := by zprice [p i]
  let a := needle (pose g (marks.step x))
  obtain ⟨small, az, turn⟩ := needle_turn s₀.ortho s₀.near (t 1)
  let h : Lever → K := fun j => j.elim (mon pitch * x 0) a
  refine ⟨h, ⟨?_, ?_, turn⟩, ?_⟩
  · rintro (_|j)
    · exact t 0
    · exact small j
  · change Price _ (mon pitch * Lit.x.grid.u 0 * x 0 / _ - mon pitch * x 0)
    have u : Price _ (Lit.x.grid.u 0 - v.grid.u 0) := s₀.camp.tick.u 0
    rw [div_sub' (hc := H.full.ne 0), mul_right_comm _ _ (x 0),
      mul_comm (v.grid.u 0), ← mul_sub]
    zprice [u, H.full.primary, t 0]
  · intro i; fin_cases i
    · change Price _ (mon pitch * x 0 - mon pitch * x 0)
      rw [sub_self]
      exact .zero
    · exact az

variable [IntegrationTheory] [GenericTheory] [SiteTheory] [LoftLaws] [Degree.PairTheory]
  [FitTheory] [Damping] [KCartDiff] [TideDetail]

-- Freeze the kick: already paired with a shift,
-- so this incurs only a second-order error.

private theorem first {x} (p : Price 0 x) (hβ : Ink b β) :
    ∃ h, Price pitch h ∧ (∀ i, Price (1.05*pitch) (h (key i) - mon pitch * x i)) ∧
      Price (b+1.9*pitch) (fore g (marks.step x) (stamp β) - hit 1 v.x β -
        h ⬝ᵥ kick (z^2) Lit.x.X β) := by
  obtain ⟨_, H⟩ := s₀.hall
  obtain ⟨h, swing, near⟩ := s₀.adjust p
  have a := H.acoustic swing Quay.full s₀.camp.tick hβ
  rw [← sub_sub] at a
  refine ⟨h, swing.small, near, a.sub_trans ?_⟩
  rw [← dotProduct_sub, ← hβ.kick_inflate lit_plain]
  have d := hβ.kick_sub H.plain (lit_plain.inflate s₀.camp.amp.lifts)
    (.const 1) .one H.price (lit_price_inflate s₀.camp.amp) s₀.camp.x
  exact Price.sum fun j _ => ((swing.small j).mul (d j)).mono (by zprice [])

-- Freeze the score as well. The error is now controlled
-- by distance to the pilot, still smaller than pitch.

private theorem approx {x} (p : Price 0 x) (hβ : Ink b β) :
    ∃ h, Price pitch h ∧ (∀ i, Price (1.05*pitch) (h (key i) - mon pitch * x i)) ∧
      Price (b+1.09*pitch) (fore g (marks.step x) (stamp β) - hit (z^2) Lit.x.X β -
        h ⬝ᵥ kick (z^2) Lit.x.X β) := by
  obtain ⟨_, H⟩ := s₀.hall
  obtain ⟨h, ph, near, f⟩ := s₀.first p hβ
  rw [sub_right_comm] at f
  refine ⟨h, ph, near, ?_⟩
  rw [sub_right_comm, ← hit_inflate]
  exact (f.mono (by zprice [])).sub_trans
    ((hβ.hit_sub H.plain (lit_plain.inflate s₀.camp.amp.lifts)
       (.const 1) .one H.price (lit_price_inflate s₀.camp.amp) s₀.camp.x).mono (by zprice []))

-- Test on either marking signal: the shift component in
-- this formula encodes (to first order) the step taken.

private theorem pred {x} (p : Price 0 x) :
    Price 1 (marks.pred g x - x) := by
  rw [Marks.pred]
  rw [show marks.inv = mon (-pitch) • (1 : KMat 2 2) from rfl, smul_mulVec, one_mulVec]
  intro i
  let a := fore g (marks.step x) (stamp (anchor (key i))) - hit 1 Lit.x.X (anchor (key i))
  change Price 1 (mon (-pitch) * a - x i)
  obtain ⟨h, _, near, f⟩ := s₀.approx p (anchor_ink (key i))
  rw [anchor_hit, anchor_kick, show h ⬝ᵥ pin (key i) = h (key i) by simp [pin]] at f
  have d : Price (1.05*pitch) (a - mon pitch * x i) :=
    (f.mono (by zprice [])).sub_trans (near i)
  rw [mon_neg, inv_mul_eq_div, div_sub' (mon_pos _).ne']
  zprice [d]

end Sets

/-! ## Arc and calibration -/

variable [ArcTheory] [ElemTheory] [IntegrationTheory] {P : Echo.Plan}

omit [ArcTheory] in
private theorem arc_fore (l : Lifts (lamp g)) {χ} (m : marks.Sync P χ)
    {f} (a : Arc f) (p : ∀ t ∈ delta, Price 0 (f t)) :
    Arc (fun t => fore g (marks.step (f t)) χ) := by
  let θ (t) := -(mon pitch * f t 1)
  have aθ : Arc θ := ((Arc.const _).mul (a 1)).neg
  have q t (ht : t ∈ delta) : Price 0 (θ t - θ 0) := by
    unfold θ
    zprice [p t ht 1, p 0 zero_mem_delta 1]
  have atab : Arc (fun t => turntable (θ t)) := by
    intro i j
    fin_cases i <;> fin_cases j
    exacts [aθ.cos q, (aθ.sin q).neg, .const 0,
      aθ.sin q, aθ.cos q, .const 0, .const 0, .const 0, .const 1]
  have r : Arc (fun t => pose g (marks.step (f t))) :=
    fun i j => Arc.sum (s := Finset.univ) fun k _ =>
      (Arc.const (getQ (centerConn g) i k)).mul (atab k j)
  have e (y) : Arc (fun t => χ (y + marks.radius * f t 0)) := by
    refine m.wide y ((Arc.const _).add ((Arc.const _).mul (a 0))) fun t ht => Or.inr ?_
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ radius_pos.ne']
    exact (p t ht 0).high (by norm_num)
  simp only [fore_eq]
  exact arc_integralZ_finite
    (fun y _ => (Spectrum.arc_observe r (.const _)).bilinear (e y) Spectrum.dotB)
    (fun _ _ => (Spectrum.liftsOn_observe (.const _) (l.restrict _)).bilinear
      ((LiftsOn.id.add (.const _)).post m.lifts) Spectrum.dotB)

variable [GenericTheory] [SiteTheory] [LoftLaws] [Degree.PairTheory]
  [FitTheory] [Damping] [KCartDiff] [TideDetail]

private theorem Sets.fit (h : Sets v g z)
    (sync : ∀ i, marks.Sync P (marks.ticks i)) : marks.Fit P g where
  inv_ne := by simp [marks, (mon_pos _).ne']
  inv_cost := by
    change Price _ (mon (-pitch) • (1 : KMat 2 2))
    zprice []
  time_pos := radius_pos
  ang_pos := mon_pos pitch
  time_cost := by zprice [radius]
  ang_cost := show Price _ (mon pitch)⁻¹ by zprice []
  time_small := by zprice [radius]
  ang_small := show Price _ (mon pitch) by zprice []
  ticks_sync := sync
  ticks_cost i t := ((anchor_ink (key i)).price_embed Quay.full t).mono (by zprice [])
  pred_zero := by simpa only [sub_zero] using h.pred (x := 0) .zero
  pred_jac x y px py := by
    obtain ⟨_, H⟩ := h.hall
    have p t (ht : t ∈ delta) : Price 0 (x + t • y) := by zprice [px, ht, py]
    have a : Arc (fun t => marks.pred g (x + t • y)) :=
      fun j => Arc.sum (s := Finset.univ) fun i _ =>
        (Arc.const (marks.inv j i)).mul
          ((arc_fore H.lifts (sync i) (.line x y) p).sub (.const (marks.target i)))
    have d := hasDifZ_of_arc a
    rw [← (d.sub HasDifZ.id).difZ]
    exact price_difZ_of_arc (a.sub (.line ..)) fun _ ht => h.pred (p _ ht)

end

/-! ## Electric component -/

section
variable {β : Script}

omit [Tide] [FloodLaw] [Mallet] in
private theorem stamp_mixed (h : ∀ i, Phosphor.Mixed (β i)) :
    Phosphor.Mixed (stamp β) := by
  intro t
  constructor
  · change LinearMap.snd K _ _ (∫ᶻ i, probe Lit.x.grid β i t ∂siteZ) = 0
    rw [map_integralZ]
    simp [probe, boost_apply, chime, (h _ _).1]
  · intro j k hp
    by_contra d
    have e (i s) : (β i s).1 j k = 0 := not_ne_iff.mp (fun n => d ((h i s).2 _ _ n))
    apply hp
    let L : Spectrum →ₗ[K] K := ⟨⟨fun x => x.1 j k, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    change L (∫ᶻ i, probe Lit.x.grid β i t ∂siteZ) = 0
    rw [map_integralZ]
    change (∫ᶻ i, (probe Lit.x.grid β i t).1 j k ∂siteZ) = 0
    simp [probe, boost_apply, chime, e]

variable [Beacon] [Quay]
variable [IntegrationTheory] [GenericTheory] [SiteTheory] [LoftLaws] [Degree.PairTheory]
  [FitTheory] [Damping] [KCartDiff] [TideDetail] [ArcTheory] [ElemTheory]

private theorem Sets.electric {v g z} (h : Sets v g z) :
    ∃ t j, j ≠ 2 ∧ ¬ High (lumen + c 169)
      ((Spectrum.observe (getQ (centerConn g)) (optic g t)).1 2 j) := by
  obtain ⟨_, H⟩ := h.hall
  obtain ⟨β, ink, mix, non⟩ := Mallet.mixed
  obtain ⟨y, py, _, f⟩ := h.approx (x := 0) .zero ink
  have d : Price 1 (y ⬝ᵥ kick (z^2) Lit.x.X β) := by
    rw [← ink.kick_inflate lit_plain]
    have k := ink.kick_price (lit_plain.inflate h.camp.amp.lifts) (.const 1)
      .one (lit_price_inflate h.camp.amp)
    exact Price.sum fun j _ => ((py j).mul (k j)).mono (by zprice [])
  rw [show marks.step 0 = 0 by ext i; fin_cases i <;> simp [Marks.step]] at f
  by_contra! bad
  suffices p : Price 1 (fore g 0 (stamp β)) by zprice [p, d, f, non (z^2)]
  let Q := getQ (centerConn g)
  have z0 : pose g 0 = Q := by
    have : turntable (-(0 : KV 2) 1) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [turntable]
    rw [pose, this, mul_one]
  have m : Price 0 (boxZ 0 K.pi).mass := by rw [boxZ_mass_k]; zprice []
  simp only [fore_eq, z0, Pi.zero_apply, add_zero]
  have l : Lifts (stamp β) := ink.lifts_embed Quay.full
  refine (price_integralZ_finite m
    (((Spectrum.liftsOn_observe (.const Q) H.lifts).bilinear l Spectrum.dotB).restrict _)
    (q := 1) ?_).mono (by norm_num)
  intro t _
  obtain ⟨a,b⟩ := stamp_mixed mix t
  change Price 1 (Spectrum.dot (Spectrum.observe Q (mon (-lumen) • optic g t)) _)
  rw [Spectrum.observe_smul, Spectrum.dot, a]
  simp only [Ext.EE.pair, Pi.zero_apply, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero, Prod.smul_fst, Matrix.smul_apply, smul_eq_mul]
  refine Price.sum fun i _ => Price.sum fun j _ => ?_
  by_cases e : (stamp β t).1 i j = 0
  · rw [e, mul_zero]
    exact .zero
  obtain ⟨rfl, hj⟩ := b _ _ e
  have E : Price _ ((stamp β t).1 2 j) := (ink.price_embed Quay.full t).1 2 j
  unfold Q
  zprice [E, bad t j hj]

end

/-! ## Calibration interface -/

abbrev launch : ℝ := (s 210 : ℝ) * life

variable [Beacon] [SecNorm] [Tidy]

def cue (β : Script) : Helm := .play Beacon.pilot marks (stamp β)

class Calibrated : Prop where
  admit {v : Boat} {C e p z β} : v.Port C e p → baseTier ≤ p → Camp v z →
    Ink launch β → v.Admit (cue β) C e p
  /-- Balanced reading ≈ score: no need to know how
  the clock or frame vary on a station test arc.
  Prepare the kick at the relevant occupations! -/
  fore_score {v : Boat} {C e p k m l z β b x} :
    v.Port C e p → baseTier ≤ p → Camp v z → v.Berth C e p k m l →
    Ink b β → kick (z^2) Lit.x.X β = 0 → Price 0 x →
    Price (b + 1.9*pitch)
      (fore (regular l v.actual v.target) (marks.step x) (stamp β) - hit 1 v.x β)
  shine {v : Boat} {C p} : v.Port C false p → baseTier ≤ p →
    v.Near Lit.x.boat (2*life) → Bells.Shine v

variable [Quay]
  {v : Boat} {z : Dose} {C : Tray} {p k : ℝ} {e m : Bool} {l : Echo.Strip}
  {β : Script} {b : ℝ}

theorem divide [Calibrated] [FitTheory] (D : v.Deck C e p) (hp : baseTier ≤ p)
    (hn : v.Near Lit.x.day (2*life)) (hβ : Ink launch β) :
    v.Divide (cue β) C e p :=
  ⟨D, fun hz hq ht hs => Calibrated.admit (D.port hz hq ht hs) (hp.trans hq)
    (camp_inflate hn hz) hβ⟩

variable [SiteTheory]

omit [Tide] [FloodLaw] [Mallet] [SecNorm] [Tidy] in
theorem stamp_price (h : Ink b β) : Price (b-Jj) (stamp β) :=
  h.price_embed Quay.full

omit [Tide] [FloodLaw] [Mallet] [Tidy] in
theorem stamp_pierce (h : Ink launch β) :
    Price PierceCost (controlFactor • stamp β) :=
  (exact_controlFactor.price.smul (stamp_price h)).mono (by zprice [])

variable [IntegrationTheory]

omit [SecNorm] [Tidy] in
theorem stamp_sync (hc : Camp v z) (hp : baseTier ≤ p) (hb : v.Berth C e p k m l)
    (h : Ink b β) : marks.Sync (v.grid.plan C m p l) (stamp β) :=
  h.sync Quay.full hb.cert hc.tick hp radius_pos.ne' (radius.price.mono (by zprice []))

variable [Portal] [HubTheory] [Bearing]
  [LoftLaws] [ExpandedTheory] [FitTheory] [TidyTheory] [FrameTheory] [Connector]

omit [Tide] [FloodLaw] [Mallet] [SiteTheory] [IntegrationTheory] in
private theorem sets (hv : v.Port C e p) (hp : baseTier ≤ p) (hc : Camp v z)
    (hb : v.Berth C e p k m l) : Sets v (regular l v.actual v.target) z :=
  let ⟨a,b⟩ := Bearing.stable hv hb hc
  ⟨hc, casting hv hb hp (hc.full hv) hc.price, (getQ_spec a.axial_ne).1, b⟩

theorem makeCalibrated [ArcTheory] [ElemTheory] [GenericTheory] [Degree.PairTheory]
    [Damping] [KmanTheory] [TideDetail] [Echo.Box.MotionTheory] : Calibrated where
  admit {v C e p z β} hv hp hc ink := by
    refine ⟨hv, (fun h => nomatch h), ?_⟩
    intro _ hq k hk hk' m hm l valid
    cases hq
    have hb : v.Berth C e p k m l := ⟨⟨hm, valid⟩, hk, hk'⟩
    refine ⟨HubTheory.door hv hb, Quay.worthy, (Bearing.stable hv hb hc).1,
      (fun h => nomatch h), ?_⟩
    intro _ eqn
    cases eqn
    refine ⟨(sets hv hp hc hb).fit (fun i => stamp_sync hc hp hb (anchor_ink (key i))),
      ?_, stamp_pierce ink⟩
    change marks.Sync _ (controlFactor • stamp β)
    rw [← map_smul]
    exact stamp_sync hc hp hb (ink.smul exact_controlFactor.price)
  fore_score hv hp hc hb ink hk px := by
    obtain ⟨_, _, _, f⟩ := (sets hv hp hc hb).first px ink
    rwa [hk, dotProduct_zero, sub_zero] at f
  shine hv hp hn :=
    ⟨Bearing.sharp hv hn, (sets hv hp (camp_near hn) hv.base).electric⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Pr.Chimes.makeCalibrated

end

section

open ZoomCalc Pack Screen Matrix

variable [Request] [Design] [Block] [Loom]

-- The script and bank spaces are products of some depth.

set_option synthInstance.maxSize 4096

/-! ## Keys -/

variable [Keys] {b : ℝ} {w : Tabs}

def request : Tabs →ₗ[K] Script where
  toFun w i := press (w i) (Keys.probe i)
  map_add' _ _ := funext fun _ => press_add ..
  map_smul' _ _ := funext fun _ => press_smul ..

theorem request_apply (w i) : request w i = ∑ k, w i k • Keys.probe i k := rfl

section

variable [Keys.OK]

theorem request_ink (l : Lifts w) (p : Price b w) : Ink (b-100) (request w) := by
  constructor
  · intro i
    rw [request_apply]
    exact Tide.Test.sum (fun k _ => (Keys.OK.broad i k).test.smul _)
  · change Lifts (fun p : Site × K => request w p.1 p.2)
    simp only [request_apply, Finset.sum_apply, Pi.smul_apply]
    exact LiftsOn.sum fun k _ => ((LiftsOn.id.fst.post l).apply k).smul (Keys.OK.lifts k)
  · exact fun i => price_press (p i) (fun k => (Keys.OK.broad i k).price)

end

theorem arc_request {w} (h : Arc w) : Arc (fun t => request (w t)) := by
  intro i
  simp only [request_apply]
  exact Arc.gsum fun k _ => (h i k).gsmul (.const _)

variable [Tide] [FloodLaw]

theorem write_request (w X i) :
    write (request w) X i = press (w i) (fun k => testCol (Keys.probe i k) (X i)) := by
  rw [write_site, request_apply, ← testColB_apply]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, testColB_apply, press]

theorem arc_write_request {w} (h : Arc w) (X) :
    Arc (fun t => write (request (w t)) X) := by
  intro i
  simp only [write_request, press]
  exact Arc.gsum fun k _ => (h i k).gsmul (.const _)

variable [Lit] [Mallet]

section
omit [Keys]

/-- Compensation script for prescribed kick. -/
def handle : (Lever → K) →ₗ[K] Script where
  toFun a := ∑ j, a j • anchor j
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_assoc, Finset.smul_sum, RingHom.id_apply]

theorem handle_eq (a) : handle a = ∑ j, a j • anchor j := rfl

theorem kick_handle (lam a) : kick lam Lit.x.X (handle a) = a := by
  rw [handle_eq, map_sum]
  funext j
  simp only [map_smul, anchor_kick, Finset.sum_apply, Pi.smul_apply, pin, smul_eq_mul]
  simp [Pi.single_apply, -Fintype.sum_option]

theorem handle_ink {a} (p : Price b a) : Ink (b-c 55) (handle a) :=
  Finset.sum_induction (s := Finset.univ) _ _ (fun _ _ h h' => h.add h') Ink.zero
    (fun j _ => (anchor_ink j).smul (p j))

theorem arc_handle {a} (h : Arc a) : Arc (fun t => handle (a t)) := by
  simp only [handle_eq]
  exact Arc.gsum fun j _ => (h j).gsmul (.const _)

theorem arc_write_handle {a X} (h : Arc a) (hx : ∀ t ∈ delta, Bank.Plain (X t)) (ax : Arc X) :
    Arc (fun t => write (handle (a t)) (X t)) := by
  simp only [handle_eq, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  exact Arc.gsum fun j _ => (h j).gsmul ((anchor_ink j).arc_write hx ax)

end

/-! ## Tuning -/

def impulse (lam : Dose) : Tabs →ₗ[K] (Lever → K) :=
  (kick lam Lit.x.X).comp request

def ballast (lam : Dose) : Tabs →ₗ[K] Script :=
  handle.comp (impulse lam)

def tune (lam : Dose) : Tabs →ₗ[K] Script :=
  request - ballast lam

theorem tune_eq (lam w) : tune lam w = request w - handle (impulse lam w) := rfl

theorem kick_tune (lam w) : kick lam Lit.x.X (tune lam w) = 0 := by
  rw [tune_eq, map_sub, kick_handle]; exact sub_self _

variable [OptNorm] [Loft] [Vapor]

/-- Controls for the pilot. As well as sending a tuned script we enter a
compensating column directly, and introduce torque equations. The column
restores the model asymptotic; the torque equations will help remove
the compensator on an exact solution.
-/
@[instance_reducible] def makeBells : Bells where
  marks := marks
  signal w := stamp (tune Lit.x.lam w)
  latch w X := write (ballast Lit.x.lam w) X
  sway w j := Loom.N⁻¹ * impulse Lit.x.lam w (some j.castSucc)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Pr.Chimes.makeBells

attribute [local instance] makeBells
open Bells

theorem signal_zero : signal 0 = 0 := by
  change stamp (tune _ 0) = _
  rw [LinearMap.map_zero, LinearMap.map_zero]

theorem latch_zero (X) : latch 0 X = 0 := by
  change write (ballast _ 0) X = _
  rw [LinearMap.map_zero, LinearMap.map_zero]; rfl

theorem sway_smul (t : K) (w) : sway (t • w) = t • sway w := by
  funext j
  change Loom.N⁻¹ * impulse _ (t • w) _ = _
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]; rfl

theorem helm_eq [Beacon] (w) : Bells.helm w = cue (tune Lit.x.lam w) := rfl

theorem latch_eq (w X) : latch w X = write (ballast Lit.x.lam w) X := rfl

variable [Keys.OK] [Beacon] [Quay] [LoftLaws] [Degree.PairTheory] [FitTheory]

section
variable {w : K → Tabs} {lam : K → Dose} (b : ℝ)
  (hw : ∀ t ∈ delta, Lifts (w t) ∧ Price b (w t)) (aw : Arc w)
  (hl : ∀ t ∈ delta, Lifts (lam t)) (al : Arc lam)
include hw aw hl al
omit [OptNorm]

omit [Mallet] in
theorem arc_impulse : Arc (fun t => impulse (lam t) (w t)) := fun j =>
  Bank.arc_costPair (fun t ht => (request_ink (hw t ht).1 (hw t ht).2).plain lit_plain)
    (fun _ _ => gesture_plain lit_plain j) (arc_write_request aw _) (.const _) hl al

theorem arc_tune : Arc (fun t => tune (lam t) (w t)) :=
  (arc_request aw).gsub (arc_handle (arc_impulse b hw aw hl al))

theorem arc_write_tune : Arc (fun t => write (tune (lam t) (w t)) Lit.x.X) := by
  simp only [tune_eq, map_sub, LinearMap.sub_apply]
  exact (arc_write_request aw _).gsub (arc_write_handle (arc_impulse b hw aw hl al)
    (fun _ _ => lit_plain) (.const _))

end

variable [SiteTheory] [TideDetail] [ArcTheory] [KCartDiff]

section
variable (l : Lifts w) (p : Price b w) {lam} (hl : lam ∈ occPool)
include l p hl
omit [OptNorm]

omit [Mallet] in
theorem impulse_price : Price (b-1.1*Jj) (impulse lam w) :=
  ((request_ink l p).kick_price lit_plain hl.lifts (hl.price.mono (by zprice [])) lit_price).mono
    (by zprice [])

theorem ballast_ink : Ink (b-2*Jj) (ballast lam w) :=
  (handle_ink (impulse_price l p hl)).mono (by zprice [])

theorem tune_ink : Ink (b-2*Jj) (tune lam w) :=
  ((request_ink l p).mono (by zprice [])).sub (ballast_ink l p hl)

end

theorem signal_lip {w' : Tabs} (l : Lifts w) (l' : Lifts w') (p : Price b (w-w')) :
    Price (b-c 120) (signal w - signal w') := by
  have d : Lifts (w-w') := l.sub l'
  have e : tune Lit.x.lam (w-w') = tune Lit.x.lam w - tune Lit.x.lam w' := map_sub ..
  have pp := stamp_price (tune_ink d p Quay.occ)
  rw [e, map_sub] at pp
  exact pp.mono (by zprice [])

theorem arc [IntegrationTheory] {v e r w}
    (cango : ∀ t ∈ delta, CanPlay (v t) e r (w t)) (m : Boat.Move v) (aw : Arc w) :
    Arc (fun t => signal (w t)) ∧ Arc (fun t => sway (w t)) ∧
      Arc (fun t => latch (w t) (v t).x) := by
  have hw t (ht : t ∈ delta) : Lifts (w t) ∧ Price fee (w t) :=
    ⟨(cango t ht).lifts, (cango t ht).price⟩
  have hl := fun (t : K) (_ : t ∈ delta) => Quay.occ.lifts
  have a := arc_impulse fee hw aw hl (.const _)
  exact ⟨Ink.arc_embed Quay.full (fun t ht => tune_ink (hw t ht).1 (hw t ht).2 Quay.occ)
      (arc_tune fee hw aw hl (.const _)),
    fun _ => (Arc.const _).mul (a _),
    arc_write_handle a (fun t ht => (cango t ht).deck.plain) m.x⟩

end

section
open ZoomCalc Pack Screen Matrix Bells

variable [Request] [Design] [Block] [Loom]
variable [Loft] [Vapor] [Lit] [Beacon] [Quay]
variable [Tide] [FloodLaw] [Mallet]
variable [FitTheory] [Degree.PairTheory] [SiteTheory] [LoftLaws]
variable [ArcTheory] [KCartDiff] [TideDetail]

/-! ## Recovery by testing -/

private theorem retrieve {X : Bank} {g : Grid} {a : Lever → K} {lam} {p : ℝ}
    (hx : X.Plain) (dx : Price (2*life) (X-Lit.x.X)) (f : Full g)
    (hl : lam ∈ occPool) (hz : ∀ j : Fin 2, a (some j.castSucc) = 0)
    (ht : Price p (Bank.costPair lam (write (handle a) X) (Bank.rTime g X)))
    (hr : Price p (Bank.costPair lam (write (handle a) X) (Bank.rTurn axisZ X))) :
    Price p a := by
  by_cases h : a = 0
  · rw [h]; exact .zero
  obtain ⟨q, he⟩ := exists_exact h
  apply he.price.mono
  by_contra! qp

  -- To higher price, the coefficient vector agrees with the physical pairings.
  have px : Price (-c 40 : ℝ) X := by zprice [dx, lit_price]
  have l : Price 0 lam := hl.price.mono (by zprice [])
  let k := kick lam X (handle a)
  have ink := handle_ink he.price
  have d : Price (q+life) (k - a) := by
    have w := ink.kick_sub hx lit_plain hl.lifts l px lit_price dx
    rw [kick_handle] at w
    exact w.mono (by zprice [])
  suffices s : Price (min p (q+1)) a by
    have u : q < min p (q+1) := lt_min qp (lt_add_one q)
    zprice [s, he, u]
  rintro (_|j)
  · have e := Bank.price_costPair (ink.plain hx)
      (((hx.retain.time f.toReg).smul _).sub (gesture_plain hx none))
      (ink.write_price hx px) (clock_price f hx px) hl.lifts l
    rw [Bank.costPair_bilinear.sub_right, Bank.costPair_bilinear.smul_right] at e
    change Price _ (g.u 0 * Bank.costPair lam (write (handle a) X) (Bank.rTime g X) - k none)
      at e
    have dn : Price _ (k none - a none) := d none
    zprice [e, dn, ht, f.primary, min_le_left p (q+1), min_le_right p (q+1)]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · change Price _ (k (some 2)) at hr
      change Price _ (a (some 2))
      have dn : Price _ (k (some 2) - a (some 2)) := d (some 2)
      zprice [hr, dn, min_le_left p (q+1), min_le_right p (q+1)]
    · rw [hz]; exact .zero

variable [Keys] [Keys.OK] [OptNorm]
attribute [local instance] makeBells

theorem rung [SecNorm] [Tidy] [Calibrated] {v e r w} (h : CanPlay v e r w) :
    Rung v e r w := by
  have X := h.deck.plain
  have d : Price (2*life) (v.x - Lit.x.X) := h.near.x
  have px : Price (-c 40 : ℝ) v.x := by zprice [d, lit_price]
  have f : Full v.grid :=
    Quay.full.tick (camp_inflate h.near Quay.amp).tick h.deck.reg
  have buf := fun i => h.deck.buffered i (f.ne i)
  have ink := ballast_ink h.lifts h.price Quay.occ
  exact {
    divide := divide h.deck h.tier h.near
      ((tune_ink h.lifts h.price Quay.occ).mono (by zprice []))
    fits := ink.fits buf h.tier h.deck.fits
    price := (ink.write_price X px).mono (by zprice [])
    tap := fun i j lam => FloodLaw.tap (ink.coarse _) (X.site i) lam j
    closes := by
      intro lam hl hs p ht hr
      have hz (j : Fin 2) : impulse Lit.x.lam w (some j.castSucc) = 0 :=
        (mul_eq_zero.mp (congrFun hs j)).resolve_left (inv_ne_zero Loom.N_price.ne_zero)
      have cost := retrieve X d f hl hz ht hr
      exact ((handle_ink cost).write_price X px).mono (by zprice [])
  }

/-! ## Comparing torque -/

omit [ArcTheory] [KCartDiff] [TideDetail]

theorem sway_axis (d : Price (0.001*Jj) (Lit.x.lam - Loft.o.lam))
    {x : Ticket} (l : Lifts x.ctrl) (p : Price 0 x.ctrl) :
    Price (0.0001*Jj) (sway x.ctrl - Pr.axis x) := by
  let β := request x.ctrl
  have s : Ink (-100) β := by simpa only [zero_sub] using request_ink l p
  have b (i) : BroadAt 1.1 (β i) := .of_test (s.coarse i) (s.price i)
  have u : Price 0 Loft.o.lam := by rw [LoftLaws.lam]; exact .zero
  have ul : Lifts Loft.o.lam := by rw [LoftLaws.lam]; exact LiftsOn.const _
  have v : Price 0 Lit.x.lam := Quay.occ.price.mono (by zprice [])
  intro j
  let k := some j.castSucc
  have e (i) : press (x.ctrl i) (bell i) j = jab i (Loft.o.lam i) (Loft.o.X i) (β i) k := by
    change _ = torqueL _ _ (request x.ctrl i) j
    rw [request_apply, map_sum]
    simp only [map_smul]
    rfl
  have diff : Price (0.0001*Jj - Jj) (kick Lit.x.lam Lit.x.X β k - kick Loft.o.lam Loft.o.X β k) := by
    rw [kick_sum, kick_sum, ← integralZ_sub]
    exact price_siteZ
      ((s.lifts_jab lit_plain Quay.occ.lifts k).sub (s.lifts_jab loft_plain ul k))
      (fun i => ((FloodLaw.torque_lip (b i) (b i) (lit_plain.site i) (loft_plain.site i)
        (v i) (u i) (lit_price i) (loft_price i) (by rw [sub_self]; exact .zero)
        (d i) ((Quay.close i).mono (by zprice []))).mono (by zprice [])) j)
  simp only [Pi.sub_apply, Pr.axis, Pi.smul_apply, smul_eq_mul, integralZ_apply, e,
    ← kick_sum]
  change Price _ (Loom.N⁻¹ * kick Lit.x.lam Lit.x.X β k - _)
  rw [← mul_sub]
  exact (Loom.N_price.inv.price.mul diff).mono (by zprice [])

end

/-!
# The insertion test

Reflecting proof, ADS iprice. Differentiate the gradient at the
lit station in the activated, calibrated channel.

We compare the divided derivative with an explicit test column.
For this comparison let even the satellite occupations vary:
adjust the script anew, analytically. At every reinflation
we use reciprocity and the vanishing of that script's four kicks;
on a short packet test line around the station the reading agrees
accurately with the hit, so *the derivative agrees too*. Pair
positivity gives the reinflated comparison; analytic continuation
with estimates gives the divided comparison.

Completes the channel for pricing (`BellsOK`).
-/

open ZoomCalc Pack Screen Matrix

variable [Request] [Design] [Block] [Loom]

omit [Loom] in
private theorem speed [ArcTheory] {p} {r : K → K} (ar : Arc r) {b c}
    (h : ∀ t ∈ delta, Price p (r t - (b+t*c))) : Price p (difZ r 0 1-c) := by
  let f (t : K) := b+t*c
  have af : Arc f := .line ..
  have df : HasDifZ f 0 1 c := by
    simpa using ((HasDifZ.const b).add ((HasDifZ.id (x := (0 : K)) (v := 1)).mul (.const c)))
  have dr : HasDifZ r 0 1 (difZ r 0 1) := hasDifZ_of_arc (by simpa)
  rw [← (dr.sub df).difZ]
  exact price_difZ_of_arc (by simpa using ar.sub af) (by simpa using h)

private theorem still (v : Boat) : Boat.Move (fun _ => v) :=
  ⟨.const _, .const _, .const _⟩

private theorem quiet (v : Boat) : Boat.Slow (fun _ => v) :=
  fun _ _ => by rw [sub_self]; exact .zero

/-! ## Testing around an undivided input -/

variable {v : Boat} {C : Tray} {e : Bool} {p b : ℝ}

private theorem recover [Degree.PairTheory] [FitTheory]
    (hc : C.Ready e p) {X} (hx : Bank.Tight C e p X)
    (h : ∀ Y, Bank.Tight C e p Y → Price stepSize Y →
      Price (b+1.9*pitch) (Bank.pair X Y)) :
    Price (b+0.7*pitch) X := by
  have hp := hx.plain hc
  by_cases z : Bank.pair X X = 0
  · have d : Price (2*(b+0.8*pitch)) (Bank.pair X X) := z.symm ▸ Price.zero
    exact (hp.price_of_pair d).mono (by zprice [])
  obtain ⟨q, ex⟩ := exists_exact z
  have w := hp.price_of_pair ex.price
  have t := h _ (hx.smul (mon (stepSize-(q/2-20)))) (by zprice [w])
  rw [Bank.pair_bilinear.smul_right] at t
  zprice [ex, t, w]

variable [Loft] [Vapor] [Lit] [Beacon]
  {z : Dose}

omit [Beacon] in
private theorem still_near : Lit.x.day.Near Lit.x.day (2*life) := by
  constructor <;> rw [sub_self] <;> exact .zero

structure Trial (v : Boat) (C : Tray) (e : Bool) (p : ℝ) (z : Dose) : Prop where
  port : v.Port C e p
  tier : baseTier ≤ p
  camp : Camp v z

section Trial
variable [Quay]

private theorem Trial.ready (h : Trial v C e p z) : C.Ready e p :=
  fun i => h.port.ready i ((h.camp.full h.port).ne i)

private theorem Trial.step [FitTheory] (h : Trial v C e p z) {Y}
    (hy : Bank.Tight C e p Y) (py : Price stepSize Y)
    {t} (ht : t ∈ delta) :
    Trial (v.carry (v.x+t • Y)) C e p z where
  port := { h.port with
    tight := h.port.tight.add (hy.smul t)
    absent := fun i hi => ((h.camp.full h.port).ne i hi).elim
    x_price := h.port.x_price.add (by zprice [ht, py])
  }
  tier := h.tier
  camp := { h.camp with
    x := by
      change Price _ (v.x + t • Y - _)
      rw [add_sub_right_comm]
      exact h.camp.x.add (by zprice [ht, py])
  }

end Trial

variable [Tide] [FloodLaw] [Mallet] [OptNorm] [SecNorm] [Tidy] [Portal]
  {β : Script}

/-- Control line at the base pilot with our calibration. -/
def pull (β : Script) (t : K) : Helm := .play Beacon.pilot marks (t • stamp β)

private def stop : Helm := .play Beacon.pilot marks 0

def strike (v : Boat) (β : Script) : Bank :=
  difZ (fun t => v.G (pull β t)) 0 1

variable [Calibrated]

namespace Trial

variable (h : Trial v C e p z)
include h

omit [Portal] in
private theorem admit (u : Ink launch β) {t} (ht : t ∈ delta) :
    v.Admit (pull β t) C e p := by
  rw [pull, ← map_smul]
  exact Calibrated.admit h.port h.tier h.camp (u.smul₀ (by zprice [ht]))

omit [Portal] in
private theorem base : v.Admit stop C e p := by
  simpa only [pull, zero_smul, stop] using h.admit Ink.zero zero_mem_delta

variable [Quay] [SiteTheory] [IntegrationTheory] [PortalTheory]

private theorem read {k m l} (hb : v.Berth C e p k m l)
    (ink : Ink b β) (bal : kick (z^2) Lit.x.X β = 0) :
    Price (b+1.9*pitch) (reading Beacon.pilot l v.actual v.target marks 0 (stamp β)
      - hit 1 v.x β) := by
  have en := h.base.enable hb (q := Beacon.pilot) rfl
  rw [show stop.effective = 0 from smul_zero _] at en
  obtain ⟨x, px, _, rx⟩ := ((PortalTheory.grown en).forecast marks rfl).close
  have w := rx _ (stamp_sync h.camp h.tier hb ink) _ (stamp_price ink)
  exact (w.mono (by zprice [])).sub_trans
    (Calibrated.fore_score h.port h.tier h.camp hb ink bal px)

variable [FitTheory] [Degree.PairTheory] [ArcTheory] [Echo.Box.MotionTheory] [HubTheory]

private theorem test (ink : Ink b β) (size : launch ≤ b)
    (bal : kick (z^2) Lit.x.X β = 0) {Y}
    (hy : Bank.Tight C e p Y) (py : Price stepSize Y) :
    Price (b+1.9*pitch) (Bank.pair (strike v β - write β v.x) Y) := by
  -- Reciprocity on the packet test line.
  let x (t : K) := v.x+t • Y
  let r (t : K) := reading Beacon.pilot v.grid.skim v.actual (v.carry (x t)).target
    marks 0 (stamp β)
  have hb := h.port.skim
  have ins : Arc r ∧ Bank.pair (strike v β) (difZ x 0 1) = difZ r 0 1 :=
    HubTheory.insertion hb (x := x) (.gline ..) (by simp [x])
      (κ := stamp β) (q := Beacon.pilot) (μ := marks)
      (fun _ ht => (h.step hy py ht).base)
      (fun _ ht => h.admit (ink.mono size) ht)
      (stamp_sync h.camp h.tier hb ink)
      (stamp_pierce (ink.mono size))

  -- Thus reduce to comparing the reading along the arc
  -- with an affine line whose slope is the predicted test.
  have ax : difZ x 0 1 = Y := (difZ_line (f := fun z => z)).trans HasDifZ.id.difZ
  rw [ax] at ins
  rw [Bank.pair_bilinear.sub_left, ins.2]
  refine speed ins.1 (b := hit 1 v.x β) fun t ht => ?_

  -- Forecast and hit; discard the quadratic term.
  have w : Price (b+1.9*pitch) (r t - hit 1 (v.x+t • Y) β) :=
    (h.step hy py ht).read (h.step hy py ht).port.skim ink bal
  have pl := (hy.smul t).plain h.ready
  have d : Price stepSize (t • Y) := by zprice [ht, py]
  apply w.sub_trans
  rw [ink.hit_add h.port.plain pl, Bank.costPair_one, Bank.pair_bilinear.smul_right,
    add_sub_cancel_left]
  exact (ink.hit_price pl (.const 1) .one d).mono (by zprice [])

/-- Activated derivative ≈ test column. This only requires
tuning at the occupations corresponding to the reinflation
used to define the camp in this test. -/
theorem approx (ink : Ink b β) (size : launch ≤ b)
    (bal : kick (z^2) Lit.x.X β = 0) :
    Price (b+0.7*pitch) (strike v β - write β v.x) := by
  have adm := fun t ht => h.admit (t := t) (ink.mono size) ht
  have a : Arc (fun t => v.G (pull β t)) :=
    (still v).G (.gsmul .id (.const (stamp β))) adm (fun _ => quiet v)
  have t := (Bank.solid_tight h.ready).dif a (fun _ ht => (adm _ ht).tight_G) zero_mem_delta
  exact recover h.ready (t.sub (ink.tight h.ready h.tier h.port.tight))
    (fun _ => h.test ink size bal)

end Trial

/-! ## Pass to occupations -/

variable [Keys]

def draw (w : Tabs) (t : K) (lam : Dose) : Bank :=
  Lit.x.day.divG (pull (tune lam w) t) lam

def raw (w : Tabs) (t : K) (z : Dose) : Bank :=
  (Lit.x.day.inflate z).G (pull (tune (z^2) w) t)

variable [Quay] [LoftLaws] [FitTheory] [Degree.PairTheory]
  [TideDetail] [ArcTheory] [KCartDiff] [SiteTheory] [Keys.OK]

open Bells

section
variable {w : Tabs} (l : Lifts w) (paid : Price fee w)
include l paid

omit [Portal] in
private theorem play {lam} (hl : lam ∈ occPool) {t} (ht : t ∈ delta) :
    Lit.x.day.Divide (pull (tune lam w) t) Loft.tray false floorTier := by
  rw [pull, ← map_smul]
  exact divide Quay.deck Room.second.hi_mem.1 still_near
    (((tune_ink l paid hl).mono (by zprice [])).smul₀ (by zprice [ht]))

variable [Degree.DivisionTheory] [IntegrationTheory]

private theorem stream : Degree.Stream (raw w) (draw w) where
  fits t ht := {
    hol := by
      intro lam a h
      have k := Ink.arc_embed Quay.full
        (fun _ hs => tune_ink l paid (h hs))
        (arc_tune fee (fun _ _ => ⟨l, paid⟩) (.const _) (fun _ hs => (h hs).lifts) a)
      exact (still Lit.x.day).divG_ctrl (pilot := some Beacon.pilot) (marks := some marks)
        (fun _ hs => play l paid (h hs) ht)
        (fun _ => quiet _) ((Arc.const t).gsmul k) a (fun _ hs => h hs)
    inflate _ hz := (play l paid hz.sq ht).inflate hz
  }
  arc lam hl := (still Lit.x.day).divG_ctrl
    (pilot := some Beacon.pilot) (marks := some marks)
    (fun _ ht => play l paid hl ht) (fun _ => quiet _)
    (.gsmul .id (.const (stamp (tune lam w)))) (.const lam) (fun _ _ => hl)
  plain _ hl _ ht := (play l paid hl ht).plain_divG hl

variable [PortalTheory] [Echo.Box.MotionTheory] [HubTheory]

/-- At the lit station, for arbitrary small occupations, moving the
control in the tuned direction produces the predicted column
to high accuracy (in divided variables). -/
theorem divided {lam} (hl : lam ∈ occPool) :
    Price (fee+0.5*pitch) (difZ (fun t => draw w t lam) 0 1 -
      write (tune lam w) Lit.x.X) := by
  have hol : Hol (fun lam => write (tune lam w) Lit.x.X) occPool :=
    fun _ a h => arc_write_tune fee (fun _ _ => ⟨l, paid⟩) (.const _) (fun _ hs => (h hs).lifts) a
  refine (((stream l paid).dif_fits zero_mem_delta).compare hol
    (p := fee-2*Jj+0.7*pitch) ?_ hl).mono (by zprice [])
  intro z hz
  rw [← write_inflate]
  have h : Trial (Lit.x.day.inflate z) Loft.tray false 1.1 z :=
    ⟨Quay.deck.port_full hz, Room.second.hi_mem.1.trans Quay.deck.tier.2,
      camp_inflate still_near hz⟩
  exact h.approx (tune_ink l paid hz.sq) (by zprice []) (kick_tune ..)

/-! ## Restoring compensation -/

attribute [local instance] makeBells

-- The script and bank spaces are products of some depth.

set_option synthInstance.maxSize 4096

theorem insertion_compare :
    Price (fee+0.5*pitch) (insertion w - write (request w) Lit.x.X) := by
  let f (t : K) := draw w t Lit.x.lam
  let R := write (ballast Lit.x.lam w) Lit.x.X
  have df : HasDifZ f 0 1 (difZ f 0 1) :=
    let s := stream l paid
    Bank.solid_plain.hasDifZ (s.arc _ Quay.occ) (s.plain _ Quay.occ) zero_mem_delta
  have dr : HasDifZ (fun t : K => t • R) 0 1 R := by
    simpa using hasDifZ_line_iff.mpr (HasDifZ.id (x := 0) (v := R))
  have i : insertion w = difZ f 0 1 + R := by
    have pull_t (t : K) : Bells.helm (t • w) = pull (tune Lit.x.lam w) t := by
      rw [helm_eq, map_smul, cue, map_smul]; rfl
    simp only [insertion, pull_t, latch_eq, map_smul, LinearMap.smul_apply]
    exact (df.add dr).difZ
  have e : request w = tune Lit.x.lam w + ballast Lit.x.lam w := (sub_add_cancel ..).symm
  rw [i, e, map_add, LinearMap.add_apply, add_sub_add_right_eq_sub]
  exact divided l paid Quay.occ

theorem compare :
    Price (fee+0.0001*Jj) (insertion w - fun i => press (w i) (chord i)) := by
  have e : (fun i => press (w i) (chord i)) = write (request w) Loft.o.X :=
    funext fun i => (write_request w _ i).symm
  rw [e]
  refine ((insertion_compare l paid).mono (by zprice [])).sub_trans ?_
  have d := (request_ink l paid).write_price (lit_plain.sub loft_plain) Quay.close
  rw [map_sub] at d
  exact d.mono (by zprice [])

end

attribute [local instance] makeBells

omit [KCartDiff] in
theorem makeBellsOK [KmanTheory] [Degree.DivisionTheory] [IntegrationTheory]
    [PortalTheory] [Echo.Box.MotionTheory] [HubTheory]
    [Through] [Turn] [Wish] [Cleared] [LitSuccess] :
    BellsOK where
  signal_zero := signal_zero
  signal_lip l l' _ p := signal_lip l l' p
  sway_smul t w _ := sway_smul t w
  latch_zero := latch_zero
  chime := rung
  arc := arc
  axis := sway_axis (Sh.eye_lam.price LitSuccess.profile.success.regular.price)
  compare l p := compare l p
  shine hv := Calibrated.shine hv base_mem_acres.2

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Pr.Chimes.makeBellsOK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Chimes
