module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Symbol.Plot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.PhaseResonance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice

/-!
# Geometry for an ordinary interaction

Given a nearly balanced playable score, set up the WKB and
stationary phase geometry and localize with a periodic cutoff.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Symbol

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom]

variable [Request] [Design] [Forecast]
open Beam

theorem band_pos (s : Stage) : 0 < s.bandN := by eprice [s.weight_pos]

theorem fine (s : Stage) : s.fy s.geom ≤ s.bandN * 0.001 := by eprice [s.weight_pos]

theorem num (s : Stage) : s.n = mon (-s.bandN) := by
  unfold Params.n Params.fy Params.bandN
  rw [mul_neg]

theorem num_pos (s : Stage) : 0 < s.n := mon_pos _

theorem num_price (s : Stage) : ExactPrice (-s.bandN) s.n := by
  rw [num]; exact .mon _

variable {N : ℕ}

/-- Balanced to sufficient accuracy to use the stripped phase. -/
structure Level (s : Stage) (w : Shape K N) : Prop where
  charge : ∑ i, (w i).q = 0
  pitch : Price (3*s.bandN) (∑ i, (w i).q * (w i).y)

/-- Geometry of an experiment. -/
structure Script (N : ℕ) where
  s : Stage
  valid : s.Valid
  a : Score N
  c : K
  W : Shape ℝ N
  validReed (i) : (a i).Valid
  shadows : Shadows (a.shape s) W
  facts : Hits.Facts s.toPlane (a.shape s) W
  beam : Laws s.toPlane (s.fy s.geom)
  calculus (b) : Hits.Calculus s.toPlane (a.shape s) (s.fy s.geom) b
  arranged : Arranged s.model W
  cut : ∃ C, Shadows c C ∧ Cut s.model W C
  level : Level s (a.shape s)

namespace Script

variable (F : Script N)

abbrev p := F.s.toPlane
abbrev r := F.s.fy F.s.geom
abbrev w := F.a.shape F.s

theorem plane : F.p.Valid F.r := F.valid.frame.plane

theorem ray (i) : RayFacts F.p F.r (F.w i) := F.beam.ray (F.facts.good i)

theorem limited : Limited F.c := F.cut.choose_spec.1.limited

theorem time : Hits.Window F.p F.w F.c :=
  F.facts.window F.cut.choose_spec.1 F.cut.choose_spec.2

theorem exists_of_plays [Stencil] [StencilLaw] [BeamTheory] [HitsTheory]
    {s : Stage} (hs : s.Valid) {a : Score N} {c : K}
    (h : a.Plays s c) (l : Level s (a.shape s)) :
    ∃ F : Script N, F.s = s ∧ F.a = a ∧ F.c = c := by
  obtain ⟨r,W,t,hw⟩ := h.playable
  obtain ⟨W',C,hw',hc,k⟩ := h.cut
  obtain rfl : W = W' := hw.uniq hw'
  have v := hs.frame.plane
  have f := HitsTheory.facts v t hw
  exact ⟨⟨s,hs,a,c,W,r,hw,f,BeamTheory.laws v,
    HitsTheory.calculus v f.good,(StencilLaw.kit v.model_jcond).arranged t,⟨C,hc,k⟩,l⟩,rfl,rfl,rfl⟩

/-- Regular regions, in spacetime and on screen. -/
def D : Set X4 := {X | Price 0 X ∧ Hits.regular F.p F.w (screen F.p X)}

def U : Set Floor := {z | Price 0 z ∧ Hits.regular F.p F.w z}

theorem r_nonneg : 0 ≤ F.r := by unfold r; eprice [F.s.weight_pos]

theorem range : F.r ≤ F.s.bandN * 0.001 := fine _

theorem pos : 0 < F.s.bandN := band_pos _

theorem stays : Stays F.D 0 := by
  intro X hx Y hy
  constructor
  · simpa only [sub_add_cancel] using (mem_disc.mp hy).price.add hx.1
  · intro i; exact ((F.ray i).regular ⟨hx.1,hx.2 i⟩ hy).2

theorem inside {z y : Floor} (hz : z ∈ F.U) (hy : y ∈ disc 0 z) : y ∈ F.U :=
  ⟨by simpa only [sub_add_cancel] using (mem_disc.mp hy).price.add hz.1,
    fun i => (F.ray i).interior (hz.2 i) hy⟩

def coord (i b X) := (screen F.p X, V F.p (F.w i) b (screen F.p X))
def mom (i b X) :=
  momentum F.p (F.w i) (F.coord i b X).1 (F.coord i b X).2

def tune (τ : Cast (Quire N)) : Tune :=
  ⟨Hits.phi F.p F.w τ, Hits.grad F.p F.w τ, fun z => Matrix.toLin' (Hits.hess F.p F.w τ z)⟩

variable [ArcTheory]

section
variable {A B R S : Type} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
variable [Reps A R] [Reps B S] [Prices A] [Prices B] [Arcs A] [Arcs B] [Cart A] [Cart B]

omit [Request] [Design] [Forecast] in
theorem maps {E : A → Prop} {f : A → B} {x : A} {p q r : ℝ}
    (hf : Slow r f E) (d : ∀ y ∈ disc r x, E y)
    (hp : r ≤ p) (hq : q ≤ p-r) :
    Set.MapsTo f (disc p x) (disc q (f x)) :=
  fun _ hy => ((hf.hol (d x mem_disc_self)).high_sub_disc
    (fun _ h => hf.price (d _ h)) (disc_anti hp hy) mem_disc_self
    (mem_disc.mp hy)).mono (by simpa only [zero_add])

end

theorem cue (i b) :
    Cue F.D (F.s.bandN*0.01) (full F.p (F.w i) b) (F.mom i b) := by
  have su : Slow F.r (screen F.p) (Price 0) := F.beam.screen
  have r := F.ray i
  have v := r.velocity b
  have d {X} (hx : X ∈ F.D) : Regular F.p (F.w i) X := ⟨hx.1,hx.2 i⟩
  have pair {X} (hx : X ∈ F.D) : Price 0 (F.coord i b X) :=
    ⟨su.price hx.1, v.price (hx.2 i)⟩
  have us : LiftsOn (screen F.p) F.D := su.lifts.mono (fun _ h => h.1)
  have pw : F.r ≤ F.s.bandN*0.01 := by linarith only [F.range,F.pos]
  have co : LiftsOn (F.coord i b) F.D := us.pair (v.lifts.comp us (fun _ h => h.2 i))
  refine ⟨(r.full b).lifts.mono (fun _ => d), fun _ hx => ((r.full b).hol (d hx)).mono
      (disc_anti pw),
    r.momentum.lifts.comp co (fun _ => pair),
    ?_, fun _ hx => r.momentum.price (pair hx), ?_⟩
  · intro X hx
    have a := (su.hol hx.1).mono (disc_anti pw)
    have two : F.r ≤ 2*F.r := by linarith only [F.r_nonneg]
    have uu := maps su (x := X)
      (fun _ h => (F.stays _ hx (disc_anti F.r_nonneg h)).1) pw
      (show 2*F.r ≤ _ by linarith only [F.range,F.pos])
    have vu := (v.hol (hx.2 i)).comp a (fun _ h => disc_anti two (uu h))
    have aa : Hol (F.coord i b) _ := a.pair vu
    refine (r.momentum.hol (pair hx)).comp aa (fun _ h => ?_)
    rw [disc_prod]
    exact ⟨disc_anti two (uu h),
      maps v (fun _ y => r.interior (hx.2 i) (disc_anti F.r_nonneg y))
        two (by linarith only) (uu h)⟩
  · intro X hx t
    exact (r.eikonal b (d hx) t) ▸ (HolAt.hasDifZ ⟨_,(r.full b).hol (d hx)⟩ t)

def pit : Pit (Quire N) :=
  ⟨F.D, F.stays, F.s.bandN, F.pos, fun i => full F.p (F.w i), F.mom, F.cue⟩

omit [ArcTheory] in
theorem mom_eq (i b X) :
    F.mom i b X = momentum F.p (F.w i) (screen F.p X)
      (V F.p (F.w i) b (screen F.p X)) := by
  unfold mom coord
  rfl

theorem sweet (τ) : (F.tune τ).Sweet F.U F.s.bandN where
  pos := F.pos
  stays _ h _ g := F.inside h (disc_anti (by linarith only [F.pos]) g)
  hol _ h := ((F.calculus τ).phase.hol h.2).mono (disc_anti (by linarith only [F.range,F.pos]))
  price _ h := (F.calculus τ).phase.price h.2
  dif _ h v := (F.calculus τ).pair h.2 v ▸ HolAt.hasDifZ ⟨_,(F.calculus τ).phase.hol h.2⟩ v
  dd _ h v := by
    simp only [tune,Matrix.toLin'_apply]
    exact (F.calculus τ).dif_grad h.2 v ▸ HolAt.hasDifZ ⟨_,(F.calculus τ).gradient.hol h.2⟩ v
  bound _ h _ _ hv := by
    simpa only [tune,Matrix.toLin'_apply,zero_add] using ((F.calculus τ).hessian.price h.2).mulVec hv

theorem strip_gap (τ) (z) (hz : z ∈ F.U) :
    Price (F.pit.a+F.pit.a) (F.pit.carry Finset.univ τ (slice F.p z) -
      (F.tune τ).wave F.pit.N z) := by
  have sh : F.pit.θ Finset.univ τ (slice F.p z) =
      (F.tune τ).φ z + (∑ i, (F.w i).q * (F.w i).y) * shift F.p (slice F.p z) := by
    change ∑ i, full F.p (F.w i) (τ i) (slice F.p z) = _
    have inv : screen F.p (slice F.p z) = z := F.beam.inverse _
    have e : ∑ i, (F.w i).q = 0 := F.level.charge
    simp only [full,inv,Finset.sum_add_distrib,← Finset.sum_mul,e,zero_mul,add_zero]
    rfl
  refine Price.phase_sub ?_
  rw [← mul_sub,sh, add_sub_cancel_left]
  have hshift := F.beam.shift.price (F.beam.slice.price hz.1)
  change Price (F.s.bandN*0.8+F.s.bandN*0.8) (mon (-F.s.bandN) * _)
  exact ((Price.mon _).mul (F.level.pitch.mul hshift)).mono (by linarith only [F.pos])

end Script

/-! ### Periodic cutoff for all oscillators simultaneously -/

namespace Band
omit [Request] [Design] [Forecast]

/-- Positive infinite but of price zero. -/
def threshold : K := K.log (mon (-1))

def fade (x : K) := K.smoothTransition (threshold*x - 1)

theorem high (r : ℝ) : K.real r < threshold := by
  have h := (Price.real (Real.exp r)).high (by norm_num : (-1:ℝ) < 0)
  have p := (Shadows.real (Real.exp r)).pos (Real.exp_pos _)
  simpa only [threshold,K.log_real,Real.log_exp] using
    K.log_lt_log p ((le_abs_self _).trans_lt h.abs_lt_mon)

theorem positive : 0 < threshold := by simpa using high 0

theorem fee : Price 0 threshold := Price.log _

variable {x : K} {r : ℝ}

theorem lit (h : fade x ≠ 0) : 0 < x ∧ Low 0 x := by
  have a : 0 < threshold*x-1 :=
    lt_of_not_ge (fun g => h (K.smoothTransition.zero_of_nonpos g))
  constructor
  · exact pos_of_mul_pos_right (by linarith only [a]) positive.le
  · intro e
    have b : High 0 (threshold*x) := by simpa using fee.mul_high e
    have := (le_abs_self _).trans_lt b.abs_lt_mon
    rw [mon_zero] at this
    linarith only [a,this]

theorem one (hx : Shadows x r) (hp : 0 < r) : fade x = 1 := by
  apply K.smoothTransition.one_of_one_le
  have three := (Shadows.real (3/r)).mul hx
  rw [div_mul_cancel₀ _ hp.ne'] at three
  have a := ((Shadows.ofNat 2).lt three (by norm_num)).trans
    (mul_lt_mul_of_pos_right (high _) (hx.pos hp))
  linarith only [a]

end Band

namespace Script
variable (F : Script N)

def test (i) (X) := rad F.p (F.w i) (screen F.p X)
def veil (X : X4) : KC := ↑(∏ i, Band.fade (F.test i X))

def hall : Hall (Quire N) (Event K N) :=
  ⟨F.c,F.p.ρ,F.veil,F.U,F.tune,Hits.catalog F.p F.w F.c,Hits.branches,Beam.point⟩

variable {X : X4} {z : Floor}

theorem opens (h : F.veil X ≠ 0) (i) : 0 < F.test i X ∧ Low 0 (F.test i X) := by
  apply Band.lit
  intro e; apply h; rw [veil, Finset.prod_eq_zero (Finset.mem_univ i) e, KC.ofK_zero]

theorem open_at (h : ∀ i, ∃ r, Shadows (F.test i X) r ∧ 0 < r) : F.veil X = 1 := by
  rw [veil, Finset.prod_eq_one,KC.ofK_one]
  intro i _; obtain ⟨_,x,p⟩ := h i
  exact Band.one x p

theorem veil_price (X) : Price 0 (F.veil X) :=
  Price.ofK (by
    simpa only [Band.fade,Finset.sum_const_zero] using Price.prod
      (fun i (_ : i ∈ Finset.univ) =>
        (Price.smoothTransition _ : Price 0 (Band.fade (F.test i X)))))

theorem pay_I (i) : Price 0 (2 * (F.w i).I) := by
  zprice [(F.facts.good i).price.snd]

theorem pay_y (i) : Price 0 (F.w i).y := (F.facts.good i).price.fst.snd.fst

omit [Request] [Design] [Forecast] in
theorem price_of_sq {x : K} (h : Price 0 (x^2)) : Price 0 x := by
  have p := h.add Price.one
  rcases le_total 0 x with a|a
  · exact p.of_le a (by nlinarith only [sq_nonneg (x - 1/2)])
  · simpa using (p.of_le (neg_nonneg.mpr a) (by nlinarith only [sq_nonneg (x + 1/2)])).neg

theorem test_eq (i X) :
    F.test i X = 2 * (F.w i).I -
      (X 2 * (F.p.ρ (X 3))⁻¹ - F.p.d (X 3) * (F.w i).y)^2 := by
  rw [← div_eq_mul_inv]; rfl

variable [PlaneTheory]

theorem screen_price (hx : Yard X) : Price 0 (screen F.p X 0) := by
  change Price 0 (X 2 / F.p.ρ (X 3))
  ezprice [show Price 0 (X 2) from hx, (F.plane.bounds.ρ_unit (X 3)).exactPrice]

omit [PlaneTheory] in
theorem screen_id (X) : F.p.ρ (X 3) * screen F.p X 0 = X 2 :=
  mul_div_cancel₀ _ (F.plane.ρ_pos _).ne'

theorem yard (i) (hp : 0 < F.test i X) : Yard X := by
  let d := F.p.d (X 3) * (F.w i).y
  let z := screen F.p X 0
  change 0 < 2 * (F.w i).I - (z-d)^2 at hp
  have hd : Price 0 d := by unfold d; zprice [(F.plane.bounds.d.value (X 3)).price,F.pay_y i]
  have a := price_of_sq ((F.pay_I i).of_le (sq_nonneg _) (sub_nonneg.mp hp.le))
  have hz : Price 0 z := by simpa only [sub_add_cancel] using a.add hd
  rw [Yard, ← F.screen_id X]
  simpa only [z,add_zero] using (F.plane.bounds.ρ.value (X 3)).price.mul hz

theorem test_price (hx : Yard X) (i) : Price 0 (F.test i X) := by
  change Price 0 (2 * (F.w i).I - (screen F.p X 0 - F.p.d (X 3) * (F.w i).y)^2)
  zprice [F.pay_I i,F.screen_price hx,(F.plane.bounds.d.value (X 3)).price,F.pay_y i]

theorem curtain : Still F.veil := by
  intro X u v k wk
  unfold veil
  have e : (X + shift4 u v k) 2 = X 2 := add_zero _
  have t : (X + shift4 u v k) 3 = X 3 + k * (2*K.pi) := by
    simp [shift4,mul_comm]
  simp only [test_eq,e,t,F.plane.ρ_reg.periodic _ _ wk,F.plane.calculus.d.periodic _ _ wk]

variable [ArcTheory] [ElemTheory]

theorem tab (i) : UniformZ F.r (fun X => Band.fade (F.test i X)) := by
  constructor
  · have z : Lifts (fun X : X4 => X 3) := LiftsOn.id.apply 3
    have d := F.plane.calculus.d.lifts.comp z (fun _ _ => trivial)
    have r := (F.plane.ρ_reg.lifts.comp z (fun _ _ => trivial)).inv
      (fun _ _ => (F.plane.ρ_pos _).ne')
    simp only [Band.fade,test_eq]
    exact (((LiftsOn.const _).mul ((LiftsOn.const _).sub
      ((((LiftsOn.id.apply 2).mul r).sub (d.mul (.const _))).pow 2))).sub
      (.const _)).smoothTransition
  intro X
  by_cases y : Yard X
  · have m : Set.MapsTo (fun Y : X4 => Y 3) (disc F.r X) (disc F.r (X 3)) :=
      fun _ hy => (mem_disc.mp hy).apply 3
    have d := (F.plane.calculus.d.hol _).comp (Hol.id.apply _) m
    have r := ((F.plane.ρ_reg.hol _).comp (Hol.id.apply _) m).inv
      (fun _ _ => (F.plane.bounds.ρ_unit _).exactPrice)
    have t : Hol (F.test i) (disc F.r X) := by
      rw [funext (F.test_eq i)]
      exact (Hol.const _).sub ((((Hol.id.apply 2).mul r).sub (d.mul (.const _))).pow 2)
    have g := ((Hol.const Band.threshold).mul t).sub (.const 1)
    exact (hol_smoothTransition _).comp g (g.mapsTo_disc (fun Y hy => by
      zprice [Band.fee,F.test_price (yard_stays X y (disc_anti F.r_nonneg hy)) i]))
  · refine (Hol.const 0).congr (fun Y hy => Eq.symm ?_)
    by_contra nz
    exact y (yard_stays Y (F.yard i (Band.lit nz).1)
      ((disc_eq (disc_anti F.r_nonneg hy)).symm ▸ mem_disc_self))

theorem slow : UniformZ F.r F.veil := by
  have h (S : Finset (Quire N)) :
      UniformZ F.r (fun X => ∏ i ∈ S, Band.fade (F.test i X)) := by
    induction S using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact ⟨.const _,fun _ => .const _⟩
    | @insert i S hi g =>
      simp only [Finset.prod_insert hi]
      exact ⟨(F.tab i).lifts.mul g.lifts,fun X => ((F.tab i).hol X).mul (g.hol X)⟩
  exact ⟨(h _).lifts.ofK,fun X _ a b => ((h _).hol X a b).ofK⟩

abbrev Q := F.s.bandN * 0.01

omit [PlaneTheory] [ArcTheory] [ElemTheory] in
theorem q_pos : 0 < F.Q := mul_pos F.pos (by norm_num)
omit [PlaneTheory] [ArcTheory] [ElemTheory] in
theorem rq : F.r ≤ F.Q := by unfold Q; linarith only [F.range,F.pos]
omit [PlaneTheory] [ArcTheory] [ElemTheory] in
theorem gap : F.Q ≤ F.s.bandN * 0.02 := by unfold Q; linarith only [F.pos]

omit [ArcTheory] [ElemTheory] in
theorem ramp : Ramp F.Q F.c F.p.ρ :=
  ⟨F.q_pos.le,F.limited.price,F.plane.ρ_reg.lifts,F.plane.ρ_pos,
    fun _ => (F.plane.bounds.ρ_unit _).exactPrice⟩

omit [ArcTheory] [ElemTheory] in
theorem supp (h : F.hall.cost F.Q z ≠ 0) :
    z ∈ F.U ∧ z 1 ∈ Set.Icc F.c (F.c + mon F.Q + circuit) := by
  change (↑(weight F.p.ρ F.Q F.c (z 1)) : KC) * F.veil (slice F.p z) ≠ 0 at h
  have hw : weight F.p.ρ F.Q F.c (z 1) ≠ 0 := by simpa using left_ne_zero_of_mul h
  have a := F.opens (right_ne_zero_of_mul h)
  have t := F.yard _ (a (.inl 0)).1
  have p := F.ramp.price_point_inv hw t
  refine ⟨⟨p,fun i => ?_⟩,window_support (left_ne_zero_of_mul hw)⟩
  have g := (a i)
  rw [test,F.beam.inverse] at g
  exact ⟨p,g.1,(F.ray i).rad.price p,g.2⟩

section
variable {e : Event K N}
omit [ArcTheory] [ElemTheory]

omit [PlaneTheory] in
theorem event (he : e ∈ F.hall.S) : e ∈ Hits.events F.p F.w F.c :=
  F.time.mem.mp he

omit [PlaneTheory] in
theorem limited_s (he : e ∈ F.hall.S) : Limited e.s :=
  by obtain ⟨_,g⟩ := F.time.limited (F.event he); exact g.fst.snd.limited

omit [PlaneTheory] in
theorem station (he : e ∈ F.hall.S) : Hits.Station F.p F.w e :=
  F.facts.station (F.event he).1 (F.limited_s he)

omit [PlaneTheory] in
theorem edge : High 0 (mon F.Q) := (Price.mon _).high F.q_pos

omit [PlaneTheory] in
theorem fee (he : e ∈ F.hall.S) :
    F.hall.cost F.Q (Beam.point e) = ↑(F.p.ρ e.s) := by
  obtain ⟨a,lo,hi⟩ := F.event he
  obtain ⟨E,b,c⟩ := F.facts.shadow a (F.limited_s he)
  have e1 : window F.Q F.c e.s = 1 := by
    apply window_one
    refine ⟨?_,hi.le⟩
    obtain ⟨C,hc,d⟩ := F.cut
    have f := hc.add F.edge.shadows
    rw [add_zero] at f
    refine (f.lt c.fst.snd ?_).le
    contrapose! lo
    exact (c.fst.snd.lt hc (lo.lt_of_ne (d _ b))).le
  have e2 : F.veil (slice F.p (Beam.point e)) = 1 := by
    refine F.open_at fun i => ⟨(E.V i)^2, ?_, sq_pos_of_ne_zero (F.arranged.regular b i)⟩
    rw [test,F.beam.inverse]
    change Shadows (F.p.dome.rad (F.w i) e.X e.s) _
    exact (a.oval i) ▸ (c.snd.apply i).pow 2
  change ↑(window F.Q F.c e.s * F.p.ρ e.s) * F.veil (slice _ _) = _
  rw [e1,e2,one_mul,mul_one]

theorem capture (hz : F.hall.cost F.Q z ≠ 0) {τ q} (hp : 0 < q)
    (hk : Price q ((F.tune τ).k z)) :
    ∃ e ∈ F.hall.S, Hits.branches e = τ ∧ Price q (z - Beam.point e) := by
  obtain ⟨d,lo,hi⟩ := F.supp hz
  have l : Limited (z 1) := by
    have cir := ((Shadows.ofNat 2).mul Shadows.pi_const).limited
    have up : Limited (F.c+mon F.Q+circuit) := (F.limited.add F.edge.shadows.limited).add cir
    rcases le_total 0 (z 1) with h|h
    · exact up.of_le h hi
    simpa using (F.limited.neg.of_le (neg_nonneg.mpr h) (neg_le_neg lo)).neg
  obtain ⟨e,b,r,k⟩ := F.facts.capture l (fun i => (d.2 i).pos.le) τ hp hk
  refine ⟨e,F.time.mem.mpr ?_,r,k⟩
  have ne : High 0 (z 1 - e.s) := (k.high hp).apply 1
  rcases le_total (z 1) (F.c+circuit) with h|h
  · exact F.time.clean b ⟨lo,h⟩ ne.shadows
  have j := (Price.mon F.Q).of_le (sub_nonneg.mpr h) (by linarith only [hi])
  refine F.time.clean b (s := F.c+circuit) ⟨by linarith only [circuit_pos], le_rfl⟩ ?_
  exact ((j.high F.q_pos).sub_symm.sub_trans ne).shadows

end

theorem put_on : F.hall.Open F.pit := by
  have chart {z} (h : z ∈ F.U) :
      Hol (slice F.p) (disc (F.s.bandN*0.02) z) :=
    (F.beam.slice.hol h.1).mono (disc_anti (F.rq.trans F.gap))
  have into {z} (h : z ∈ F.U) :
      Set.MapsTo (slice F.p) (disc (F.s.bandN*0.02) z) (disc F.Q (slice F.p z)) :=
    maps F.beam.slice (fun _ hy => (F.inside h (disc_anti F.r_nonneg hy)).1)
      (F.rq.trans F.gap) (by unfold Q; linarith only [F.range,F.pos])
  exact {
    ramp := F.ramp
    zone := fun {z} h => by
      change slice F.p z ∈ F.D
      exact ⟨F.beam.slice.price h.1,by rw [F.beam.inverse]; exact h.2⟩
    small := fun h => h.1
    chart := chart
    chartMap := into
    lifts := (F.ramp.lifts_weight.comp (LiftsOn.id.apply 1) (fun _ _ => trivial)).ofK.mul
      (F.slow.lifts.comp F.ramp.lifts_point (fun _ _ => trivial))
    hol := fun {z} h => by
      have hu : Hol (weight F.p.ρ F.Q F.c) (disc F.Q (z 1)) :=
        (hol_window ..).mul ((F.plane.ρ_reg.hol (z 1)).mono (disc_anti F.rq))
      have ht : Hol (fun s => (weight F.p.ρ F.Q F.c s : KC)) (disc F.Q (z 1)) :=
        fun _ a b => (hu a b).ofK
      have hu' : Hol (fun y : Floor => (weight F.p.ρ F.Q F.c (y 1) : KC)) (disc (F.s.bandN*0.02) z) :=
        ht.comp (Hol.id.apply 1)
        (fun _ hy => ((mem_disc.mp hy).mono F.gap).apply 1)
      exact hu'.mul
        ((F.slow.hol _).comp (chart h) (fun _ hy => disc_anti F.rq (into h hy)))
    price := fun {z} _ => by
      rw [← zero_add (0:ℝ)]
      exact (F.ramp.weight_price (z 1)).ofK.mul (F.veil_price (slice F.p z))
    supp := fun h => (F.supp h).1
    sweet := F.sweet
    liftPhase := fun τ => (F.calculus τ).phase.lifts.mono (fun _ h => h.2)
    strip := F.strip_gap
    event := fun _ h => by
      have g := (F.station h).regular
      exact ⟨(g (.inl 0)).price, g⟩
    fee := fun _ => F.fee
    critical := fun _ h => Hits.grad_zero (F.event h).1
    morse := fun e h => by
      change MorseZ (Matrix.toLin' (Hits.hess F.p F.w (Hits.branches e) (Beam.point e)))
      rw [Hits.hess_at (F.event h).1]
      exact (F.station h).morse
    apart := fun _ h _ g b a =>
      F.facts.unique_branch (F.event h).1 (F.limited_s h) (F.event g).1 b (mem_disc.mp a).shadows
    capture := fun _ _ h => F.capture h (half_pos F.pos)
  }

end Script

/-! ### Intersections of momenta, even at turns -/

omit [Request] [Design] [Forecast] in
theorem char_eq [PlaneTheory] {p : Plane} {r} (hp : p.Valid r) (X k : X4) :
    WF.char p X k = Tree.sq (p.metric X) k := by
  rw [Tree.sq,Tree.dot,hp.geometry.metric_inv]
  simp [WF.char, dotProduct, Matrix.mulVec, Fin.sum_univ_four, Plane.cometric, Plane.k, Plane.f]
  ring

section
omit [Request] [Design] [Forecast]
/-- Agreement at leading price. -/
structure Lead (x y : K) : Prop where
  price : Price 0 x
  high : High 0 (x-y)

namespace Lead

variable {x y z w : K}

theorem refl (h : Price 0 x) : Lead x x :=
  ⟨h,by rw [sub_self]; exact .zero⟩

theorem symm (h : Lead x y) : Lead y x :=
  ⟨by simpa using h.price.sub h.high.price, h.high.sub_symm⟩

theorem add (h : Lead x y) (g : Lead z w) : Lead (x+z) (y+w) :=
  ⟨h.price.add g.price, by rw [add_sub_add_comm]; exact h.high.add g.high⟩

theorem sub (h : Lead x y) (g : Lead z w) : Lead (x-z) (y-w) :=
  ⟨h.price.sub g.price, by rw [sub_sub_sub_comm]; exact h.high.sub g.high⟩

theorem mul (h : Lead x y) (g : Lead z w) : Lead (x*z) (y*w) :=
  ⟨by simpa only [zero_add] using h.price.mul g.price,
    by simpa only [mul_sub,sub_mul,sub_add_sub_cancel,zero_add]
      using (h.price.mul_high g.high).add (h.high.mul_price g.symm.price)⟩

theorem square (h : Lead x y) : Lead (x^2) (y^2) := by rw [sq,sq]; exact h.mul h

theorem low (h : Lead x y) (l : Low 0 y) : Low 0 x :=
  fun e => l (by simpa using e.sub h.high)

theorem char [PlaneTheory] {p : Plane} {r} (hp : p.Valid r)
    {X k l : X4} (hx : Yard X) (h : ∀ i, Lead (k i) (l i)) :
    Lead (WF.char p X k) (WF.char p X l) := by
  have a : Price 0 (p.A (X 3))⁻¹ := by simpa using (hp.bounds.A_unit _).exactPrice.low.inv
  have b := refl (hp.bounds.B.value (X 3)).price
  have c := refl (hp.bounds.C.value (X 3)).price
  have x := refl hx
  simp only [WF.char,div_eq_mul_inv]
  exact ((((refl (by zprice [])).mul (h 1) |>.mul (h 3)).add (h 2).square).add
    (((h 0).sub ((b.mul x).mul (h 1))).mul (refl a)).square).sub
    ((c.mul x.square).mul (h 1).square)

end Lead
end

namespace Script

variable (F : Script N)

/-- Momentum within higher price of a point on the oval. -/
def onOval (X : X4) (i : Quire N) (k : X4) : Prop :=
  Price 0 k ∧ ∃ v,
    High 0 (v^2 - F.test i X) ∧
    High 0 (k - momentum F.p (F.w i) (screen F.p X) v)

def view : View (Quire N) := ⟨F.onOval,F.s.bandN⟩

def bright (X k : X4) : Prop := Low 0 (WF.char F.p X k) ∧ Low 0 (k 1)

variable {X k : X4} {I : Finset (Quire N)}

theorem split (h : F.view.Span I X k) :
    Price 0 k ∧ ∃ v : Quire N → K,
      (∀ i ∈ I, High 0 ((v i)^2 - F.test i X)) ∧
      High 0 (k - ∑ i ∈ I, momentum F.p (F.w i) (screen F.p X) (v i)) := by
  obtain ⟨l,g,n⟩ := h
  refine ⟨?_, ?_⟩
  · simpa only [sub_add_cancel] using n.price.add (.sum fun i hi => (g i hi).1)
  choose! v e using fun i hi => (g i hi).2
  refine ⟨v,fun i hi => (e i hi).1, n.sub_trans ?_⟩
  rw [← Finset.sum_sub_distrib]; exact .sum fun i hi => (e i hi).2

theorem branch [ArcTheory] (hx : X ∈ F.D) (i b) : F.onOval X i (F.mom i b X) :=
  ⟨(F.cue i b).k_price X hx,
    V F.p (F.w i) b (screen F.p X),
    by rw [test,V_sq (hx.2 i).pos.le,sub_self]; exact .zero,
    by rw [mom_eq,sub_self]; exact .zero⟩

theorem slice_metric (X : X4) :
    F.p.metric (slice F.p (screen F.p X)) = F.p.metric X :=
  congrArg (fun x => F.p.metric (section4 x (X 3))) (F.screen_id X)

variable [PlaneTheory]

theorem elliptic (hx : Yard X) (h : F.view.Span I X k)
    (many : 2 ≤ I.card) (few : Quire.count I ≤ 2) :
    F.bright X k := by
  let z := screen F.p X
  obtain ⟨pk,v,yes,e⟩ := F.split h
  let l := ∑ i ∈ I, momentum F.p (F.w i) z (v i)
  have g i : Lead (k i) (l i) := ⟨pk.apply i,e.apply i⟩
  refine ⟨(Lead.char F.plane hx g).low ?_, (g 1).low ?_⟩
  · rw [char_eq F.plane, ← F.slice_metric]
    exact (F.facts.mass I many few z v (fun i hi => (yes i hi).shadows)).exactPrice.low
  · simpa [l,momentum] using (F.facts.charge I
      (Finset.card_pos.mp (by omega)) few).exactPrice.low

/-- If all momenta sum to zero (even just to higher price),
all branch separations are appreciable. -/
theorem regular_at [ArcTheory] {z : Floor} {v : Quire N → K}
    (g : ∀ i, High 0 (v i ^ 2 - rad F.p (F.w i) z))
    (h : High 0 (∑ i, momentum F.p (F.w i) z (v i))) (j : Quire N) :
    ∃ r, Shadows (rad F.p (F.w j) z) r ∧ 0 < r := by
  let f := fun t =>
    (fun i => rad F.p (F.w i) ![z 0,t],
      ∑ i, momentum F.p (F.w i) ![z 0,t] (v i))
  have wrap : Plane.Wraps f := by
    intro s k wk
    have d := F.plane.calculus
    simp only [f,momentum, Matrix.cons_val_zero, Matrix.cons_val_one, Plane.dome, Plane.D,
      px,ps,crossY,rad,Dome.rad,F.plane.A_reg.periodic _ _ wk,
      F.plane.B_reg.periodic _ _ wk,F.plane.C_reg.periodic _ _ wk,
      F.plane.ρ_reg.periodic _ _ wk,F.plane.ρ_reg.wraps.dif _ _ wk,
      F.plane.ξ_reg.periodic _ _ wk,F.plane.ξ_reg.wraps.dif _ _ wk,d.d.periodic _ _ wk]
  obtain ⟨t,lt,e⟩ := wrap.ind_limited (P := fun u => ∃ t, Limited t ∧ f t = u)
    (fun t l => ⟨t,l,rfl⟩) (z 1)
  have ez : ![z 0,z 1] = z := by funext i; fin_cases i <;> rfl
  simp only [f,ez,Prod.mk.injEq,funext_iff] at e
  obtain ⟨E,a,b⟩ := F.facts.total (z := ![z 0,t]) lt v
    (fun i => by rw [e.1]; exact (g i).shadows)
    (by rw [funext e.2]; exact h.shadows)
  refine ⟨E.V j ^ 2, ?_, sq_pos_of_ne_zero (F.arranged.regular a j)⟩
  simpa only [sub_sub_cancel,sub_zero] using ((b.snd.apply j).pow 2).sub (g j).shadows

theorem covers [ArcTheory] (h : F.view.Span Finset.univ X 0) : F.veil X = 1 := by
  obtain ⟨_,v,a,b⟩ := F.split h
  apply F.open_at
  exact F.regular_at (fun i => a i (Finset.mem_univ i))
    (by simpa only [zero_sub,neg_neg] using b.neg)

omit [Request] [Design] [Forecast] in
private theorem null_complete {p : Plane} {r} (hp : p.Valid r)
    (hx : Yard X) (pk : Price 0 k) (hi : High 0 (WF.char p X k))
    {l : X4} (lo : Low 0 (l 1)) (hl : WF.char p X l = 0)
    (b : High 0 (k 0 - l 0)) (q : High 0 (k 1 - l 1)) (x : High 0 (k 2 - l 2)) :
    High 0 (k-l) := by
  let u := ![l 0,l 1,l 2,k 3]
  have g : High 0 (WF.char p X u) := by
    have h (i) : Lead (k i) (u i) := by
      refine ⟨pk.apply i,?_⟩
      fin_cases i
      · exact b
      · exact q
      · exact x
      · change High 0 (k 3 - k 3)
        rw [sub_self]; exact .zero
    simpa using hi.sub (Lead.char hp hx h).high
  apply high_pi_iff.mpr; intro i; fin_cases i
  · exact b
  · exact q
  · exact x
  · have e : WF.char p X u = 2 * l 1 * (k 3 - l 3) := by
      rw [← sub_zero (WF.char p X u),← hl]
      simp [WF.char,u]; ring
    rw [e] at g
    have d : Low 0 (2 * l 1) := by zprice [lo]
    change High 0 (k 3 - l 3)
    simpa only [inv_mul_cancel_left₀ d.ne_zero,zero_add,neg_zero] using d.inv.mul_high g

omit [PlaneTheory] in
private theorem null (X : X4) (i v) :
    WF.char F.p X (momentum F.p (F.w i) (screen F.p X) v) = 0 := by
  simp only [WF.char,momentum,ps,crossY,Pi.smul_apply,smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    show screen F.p X 1 = X 3 by rfl,F.screen_id]
  ring

/-- Comparison with single-carrier packet oval. -/
theorem leaf_of_packet (hx : Yard X) {y : K} {m : Note} (h : WF.Oval F.s y m X k)
    (i : Quire N) (q : (F.w i).q = mon F.s.bandN * m.q)
    (t : High 0 ((F.w i).y - (m.pitch - y)))
    (level : 2 * (F.w i).I = (2*m.level+1)/|m.q|) :
    F.onOval X i k := by
  let c := (F.w i).q
  have pc : ExactPrice 0 c := (F.facts.good i).charge
  have mq : m.q ≠ 0 := right_ne_zero_of_mul (show mon F.s.bandN * m.q ≠ 0 by rw [← q]; exact pc.low.ne_zero)
  let u := screen F.p X
  let v := WF.velocity F.s m y X k
  let l := momentum F.p (F.w i) u v
  have eq : l 1 = c := mul_one _
  refine ⟨h.price,v,?_,null_complete F.plane hx h.price h.char (l := l)
    (eq.symm ▸ pc.low) (F.null ..) ?_ ?_ ?_⟩
  · let d := F.p.d (X 3)
    let a := u 0 - d * (F.w i).y
    let b := WF.abscissa F.p m y X
    have eb : b = u 0 - d * (m.pitch-y) := by
      change _ = X 2 / F.p.ρ (X 3) - _
      unfold b WF.abscissa d Plane.d
      ring
    have g : Lead a b := eb.symm ▸
      (Lead.refl (F.screen_price hx)).sub
        ((Lead.refl (F.plane.bounds.d.value _).price).mul ⟨F.pay_y i,t⟩)
    change High 0 (v^2 - (2*(F.w i).I - a^2))
    rw [level]
    convert h.radial.add g.square.high using 1
    unfold b v
    ring
  · have b : mon F.s.bandN * (m.b - y*m.q) = c*(m.pitch-y) := by
      rw [show c = _ from q, Note.pitch]; field_simp
    have j := h.b; rw [b] at j
    change High 0 (k 0 - c*(F.w i).y)
    exact j.sub_trans (by simpa only [add_zero,mul_sub c ((m.pitch)-y)] using pc.price.mul_high t.sub_symm)
  · rw [eq,show c = _ from q]; exact h.q
  · have e : k 2 - l 2 =
        (-c * (F.p.D (X 3) / F.p.ρ (X 3))) * ((F.w i).y - (m.pitch-y)) := by
      change k 2 - c * (_ * (X 2 / F.p.ρ (X 3)) + _) = _
      unfold v WF.velocity WF.abscissa
      rw [show u 1 = X 3 from rfl, ← show c = _ from q]
      unfold p Plane.D
      generalize m.pitch = t
      field_simp [pc.low.ne_zero,(F.plane.ρ_pos _).ne']
      ring
    rw [e]
    have z := pc.price.neg.mul
      ((F.plane.bounds.D.value (X 3)).price.mul (F.plane.bounds.ρ_unit (X 3)).exactPrice.low.inv)
    rw [div_eq_mul_inv]
    simpa only [neg_zero, zero_add] using z.mul_high t

end Script

/-! ### Action prediction -/

namespace Script
open Resonance
variable (F : Script N) (R : Response) (m : KC)

def solo (e : Event K N) : Leaf N → KC :=
  Option.elim' 0 fun i => scone F.p (F.w i) (F.a i).level (Beam.point e) (e.V i)

/-- Predicted action data. The marker weight includes a small
constant (and imaginary unit); this lets us compute all
coefficients with bounded quantities. -/
def data (e : Event K N) : Overture (Quire N) where
  g := cloth F.p e
  p := momenta F.p F.w e
  h i := F.solo e i • polar F.p F.w e i
  D := minor
  w := Option.elim' 0 fun i =>
    m * ((F.w i).q • R (e.1, (F.w i).y, e.V i))
  vol := F.s.A e.s

omit [Zoom] [Request] [Design] [Forecast] in
theorem leaves :
    bundle (war : Code (Quire N)) = all := bundle_war

variable {e : Event K N}

theorem spin (i) : (F.w i).spin = 1 ∨ (F.w i).spin = -1 :=
  (F.validReed i).spin

theorem ready (ov : ∀ i, e.V i ^ 2 = rad F.p (F.w i) (Beam.point e)) :
    (F.data R m e).Ready := by
  have k := inputs F.beam F.spin e
  constructor
  · rw [leaves]
    change Tree.Inputs (cloth F.p e) (momenta F.p F.w e)
       (fun i => F.solo e i • polar F.p F.w e i) _
    refine ⟨k.metric,fun i h => (k.symm i h).smul _, ?_⟩
    intro i h
    rw [(EE.symbol_linear ..).map_smul,k.symbol i h,smul_zero]
  · intro i
    have u := k.symm _ (some_mem_all i)
    have a : Thin (polar F.p F.w e (some i)) :=
      ⟨u,fun j => by rw [u.apply]; exact polarization_light ..⟩
    exact a.smul _
  · rfl
  · exact lower
  · rw [leaves]
    exact hard F.facts (by rfl) (fun i _ => by rw [ov,sub_self]; exact .zero)
  · rw [leaves]
    intro B h g n
    exact (charge F.facts h g (Finset.card_pos.mp (by omega)) e).ne

def turn (τ X) := Hits.field F.p F.w τ (screen F.p X)

theorem floor (τ X) : Beam.point (F.turn τ X) = screen F.p X :=
  Hits.point_field ..

variable [ArcTheory]

def plot : Plot (Quire N) (Event K N) where
  pit := F.pit
  hall := F.hall
  leaf := F.onOval
  good := F.bright
  minor := {A | Quire.count A ≤ 2}
  overture τ X := F.data R m (F.turn τ X)

abbrev lib := (F.plot R m).lib

theorem prelude (τ) {X} (hx : X ∈ F.D) :
    ((F.plot R m).overture τ X).Ready :=
  F.ready R m (fun i => by rw [F.floor]; exact V_sq (hx.2 i).pos.le (τ i))

theorem volume [PlaneTheory] (τ X) : (F.lib R m τ X).vol = F.p.rest.mu X :=
  congrArg (fun a : K => (a : KC)) (F.plane.geometry.vol X).symm

theorem base (τ X) : (F.lib R m τ X).cell 0 = F.p.rest.gc X := by
  rw [lib,Plot.lib,Overture.head]
  change cloth F.p (F.turn τ X) = _
  rw [cloth,F.floor]
  exact congrArg (fun g => Matrix.map g (algebraMap K KC)) (F.slice_metric _)

theorem vector (τ X I) :
    (F.lib R m τ X).mom I = algebraMap K KC ∘ F.pit.k I.leaves τ X := by
  change ∑ i ∈ bundle I, momenta F.p F.w (F.turn τ X) i = _
  rw [sum_bundle (by rfl)]
  funext j
  rw [Finset.sum_apply,Function.comp_apply,Pit.k,Finset.sum_apply,map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [momenta,F.floor]; rfl

def crate (A : Finset (Quire N)) (τ : Cast (Quire N)) (X : X4) : Box :=
  ⟨F.p.rest.gc X, (F.p.rest.gc X)⁻¹, F.p.rest.mu X, algebraMap K KC ∘ F.pit.k A τ X⟩

/-- Slow background hypothesis. -/
structure Flat : Prop where
  g : FitM F.D F.Q F.p.rest.gc
  u : FitM F.D F.Q (fun X => (F.p.rest.gc X)⁻¹)
  vol : Fit F.D F.Q F.p.rest.mu
  low (X) : Low 0 (F.p.rest.mu X)

theorem clear [PlaneTheory] (g : F.Flat) {A : Finset (Quire N)}
    (many : 2 ≤ A.card) (few : Quire.count A ≤ 2) (τ) :
    Clear F.D F.Q (F.crate A τ) where
  stays := fun X hx _ hy => F.stays X hx (disc_anti F.q_pos.le hy)
  g := g.g
  u := g.u
  p i := (F.pit.cue_sum A τ).coord i
  vol := g.vol
  firm X hx := by
    have met : EE.IsMetric (F.p.rest.gc X) := by
      change EE.IsMetric ((F.p.metric X).map (algebraMap K KC))
      rw [← F.slice_metric]
      exact F.beam.metric _
    have h : F.bright X (F.pit.k A τ X) :=
      F.elliptic (hx.1.apply 2) ⟨(fun i => F.mom i (τ i) X), fun i _ => F.branch hx i _,
        by rw [show F.pit.k A τ X = ∑ i ∈ A, F.mom i (τ i) X from rfl, sub_self]
           exact .zero⟩ many few
    refine ⟨met.isSymm,Matrix.mul_nonsing_inv _ met.isUnit_det,g.low X,h.2.ofK,?_⟩
    change Low 0 (Tree.sq ((F.p.metric X).map (algebraMap K KC)) (algebraMap K KC ∘ F.pit.k A τ X))
    rw [← Tree.map_sq, ← char_eq F.plane]
    exact h.1.ofK

theorem proper [PlaneTheory] [ElemTheory] [SW.Theory]
    (g : F.Flat) : (F.plot R m).Proper where
  yard h := h.1.apply 2
  open_hall := F.put_on
  curtain := F.curtain
  slow := ⟨F.slow.lifts,fun X => (F.slow.hol X).mono (disc_anti F.rq)⟩
  covers _ _ := F.covers
  ready τ _ := F.prelude R m τ
  lower _ _ _ := Iff.rfl
  branch _ := F.branch
  elliptic _ many few _ y _ h := F.elliptic y h many few
  solo I _ d := Pit.solo (F.clear g d.1 d.2)
    (fun σ τ e => funext fun _ => by rw [crate,crate,F.pit.k_on I.leaves σ τ e])
    (fun τ X _ b => by
      change off ((F.lib R m τ X).principal I b) = _
      rw [Libretto.principal,F.base,F.volume,F.vector]
      rfl)

def core (I) (e : Event K N) :=
  fresnelZ (Matrix.toLin' (Hits.second F.p F.w e)) *
    (↑(F.p.ρ e.s) * (F.data R m e).plan.action I *
      KC.phase (F.s.n * Hits.value F.p F.w e))

theorem sum (I) :
    (F.plot R m).response I = ∑ e ∈ F.hall.S, F.core R m I e := by
  unfold Plot.response Hall.applause
  refine Finset.sum_congr rfl (fun e he => ?_)
  change fresnelZ (Matrix.toLin' (Hits.hess F.p F.w (Hits.branches e) (Beam.point e))) *
    (↑(F.p.ρ e.s) * (F.data R m (F.turn (Hits.branches e)
        (slice F.p (Beam.point e)))).plan.action I *
      KC.phase (mon (-F.s.bandN) * Hits.phi F.p F.w (Hits.branches e) (Beam.point e))) = _
  have h := (F.event he).1
  rw [Hits.hess_at h, turn, F.beam.inverse, Hits.field_eq h, ← num]
  rfl

variable [Tree.Theory]

omit [ArcTheory] in
theorem strike_core (he : e ∈ F.hall.S) :
    F.core R m bout e = m * (F.core R m war e * strike R F.w e) := by
  have h := F.ready R m (e := e) (fun i => (F.event he).1.oval i)
  have a : MI.weight (F.data R m e).w war = m * strike R F.w e := by
    rw [← pack Code.war_le_bout,MI.weight_mark,bundle_war,Finset.sum_map,strike,Finset.mul_sum]
    rfl
  rw [core,core,bout,(h.response le_rfl).1,a]
  ring

omit [ArcTheory] in
theorem plain (e : Event K N) : F.core R m war e = note F.s F.a e := by
  let P := ∏ i : Quire N, F.solo e (some i)
  have a := (F.data R m e).factor (fun i => F.solo e (some i))
    (polar F.p F.w e) (fun _ => rfl)
  rw [leaves] at a
  change _ = ↑(F.p.A e.s) * (P * tap F.p F.w e) at a
  change _ = ↑(F.p.A e.s * F.p.ρ e.s) * tap F.p F.w e * P *
    fresnelZ (Matrix.toLin' (Hits.second F.p F.w e)) *
    KC.phase (F.s.n * Hits.value F.p F.w e)
  rw [core,a,KC.ofK_mul]
  ring

variable [Stencil] [Chime] [Det.Resonance]

theorem signal : (F.plot R m).response war = ping F.s F.a F.c := by
  rw [sum,Resonance.sum_ping]
  exact Finset.sum_congr rfl (fun e _ => F.plain R m e)

theorem response : (F.plot R m).response bout = m * echo F.s R F.a F.c := by
  rw [sum,Resonance.sum_echo,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e he => ?_)
  rw [F.strike_core R m he, plain]

end Script

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Symbol
