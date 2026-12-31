module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorTempo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorContrast
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Finite test suite for persistent optical geometry

On a wider band than the equation domain we retain

* position and slope control on the mixed map;
* close-to-frozen hyperbolicity;
* quantitative fold conditions on the equatorial strip used by
  the speakers.

To persist when changing zoom we encode this as ordinary inequalities
on a finite jet. We use both strict and non-strict versions; the
nominal data must achieve strict bounds at the block zoom.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tor.Vitric

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

open ZoomCalc Set
open scoped FastAdd

section
variable [Zoom]

section
variable {α : Type} [Field α] [LinearOrder α]

/-- Test width, in particular `w²` governs latitude range. -/
def width (s : α) := s^20

def under (strict : Bool) (x y : α) : Prop :=
  bif strict then x < y else x ≤ y

def bounds (b : Bool) (d : α) (z : TS α) : Prop :=
  under b |z.1| d ∧ (∀ i, under b |z.2.1 i| d) ∧ ∀ i, under b |z.2.2 i| d

/-- Rough box on which we sample. -/
def scope (b : Bool) (z v : TS α) : Prop :=
  under b |z.2.1 1| 5 ∧ under b |z.2.1 2| 1.55 ∧ under b (z.2.2 0) (-0.15) ∧
    (∀ i, under b |z.2.2 i| 200) ∧ bounds b 4 v

/-- Wide at e=1. -/
def wide (b : Bool) (s : α) (z : TS α) (c I : α) : Prop :=
  under b 0.21 (-z.2.2 0) ∧ under b (-z.2.2 0) 2.49 ∧
    under b |z.2.1 2| 1.5419 ∧ under b 0.0576 c ∧

    under b |z.2.1 1 - 3| (2.99*s) ∧ under b |z.2.2 1| (0.0059*s*I)

/-- Fold probe strip. -/
def strip (b : Bool) (s r y q : α) : Prop :=
  under b |r-3| (2.1*s) ∧ under b |y| (2*width s^2) ∧ under b |q| 17.18

/-- Away from center of the fold (with a sharper option closer to equator). -/
def aside (b : Bool) (w y q : α) : Prop :=
  under b (0.5*w) |q| ∨ (under b (0.5*w^3) |q| ∧ under b |y| (2*w^5))

def angle (v : TS α) : α :=
  min (max v.1 (-2)) 2

end

structure WideSample (α : Type) where
  residual : TS α
  hess : TS α
  freq : α
  rr : α
  rp : α
  pp : α

structure StripSample (α : Type) where
  slope : α
  second : α
  equator : α

structure Sample (α : Type) where
  boosted : α
  c : α
  I : α
  wide : WideSample α
  strip : StripSample α

section
variable {α : Type} [Field α] [LinearOrder α]

def Decent (b : Bool) (s : α) (x : WideSample α) : Prop :=
  bounds b (1e-8 * s) x.residual ∧ bounds b 1e-8 x.hess ∧
    under b |x.freq| 1e-8 ∧ under b |x.rr| 1e-8 ∧
    under b |x.rp| 1e-8 ∧ under b |x.pp| 1e-8

def Fair (b : Bool) (s y q : α) (x : StripSample α) : Prop :=
  (aside (!b) (width s) y q → under b (q*x.slope) (-(s^2)*q^2)) ∧
    (under (!b) |q| (3*width s) → under b x.second (-0.25*s)) ∧
    under b |x.equator| (width s^6)

def Pass (b : Bool) (s a : α) (z : TS α) (x : Sample α) : Prop :=
  under b s (a^9) ∧ under b |x.boosted| (0.5*s) ∧
    (wide (!b) s z x.c x.I → Decent b s x.wide) ∧
    (strip (!b) s (z.2.1 1) (z.2.1 2) (z.2.2 2) → Fair b s (z.2.1 2) (z.2.2 2) x.strip)
end

open TS

def survey (a : Testament K) (z v : TS K) : WideSample K where
  residual := gradTS a.A z - a.offset z • vertical
  hess := difZ (gradTS a.A) z v
  freq := a.roundRate (z.1,z.c) - nu
  rr := -(rr a.Q z.foot) / z.I - nu/3
  rp := rp a.Q z.foot
  pp := z.I * pp a.Q z.foot - 3*nu

def scan (a : Testament K) (t φ r y q : K) : StripSample K where
  slope := dpy (reachFrom a.A) (curve t φ r y q)
  second := dpy (dpy (reachFrom a.A)) (curve t φ r y q)
  equator := (gradTS a.A (curve t φ r 0 q)).2.2 2

def sample (a : Testament K) (z v : TS K) : Sample K where
  boosted := a.boost (angle v)
  c := z.c
  I := z.I
  wide := survey a z v
  strip := scan a z.1 (z.2.1 0) (z.2.1 1) (z.2.1 2) (z.2.2 2)

def Tests (strict : Bool) (a : Testament K) : Prop :=
  ∀ z v, scope (!strict) z v → Pass strict a.scale a.slack z (sample a z v)

/-! ## From block geometry to strict tests -/

theorem angle_le (v : TS K) : |angle v| ≤ 2 :=
  abs_le.mpr ⟨le_min (le_max_right ..) (by karith), min_le_right ..⟩

theorem width_bounds {s : K} (hs : 0 ≤ s) (u : s ≤ 1) :
    0 ≤ width s ∧ width s ≤ s :=
  ⟨pow_nonneg hs _,pow_le_of_le_one hs u (by decide)⟩

variable {t φ r y q : K}

/-- Curve box geometry; the q bound keeps c in range. -/
theorem curve_c (t φ r : K) (k : |y| ≤ 0.01) (l : |q| ≤ 17.18) :
    0.058 ≤ (curve t φ r y q).c := by
  have h := K.abs_cos_sub_cos_le y 0
  rw [K.cos_zero,sub_zero] at h
  have p : 0.99 ≤ K.cos y := by karith [(abs_le.mp (h.trans k)).1]
  set z := curve t φ r y q
  have e : z.I^2 = (-1 / K.cos y)^2 + q^2 := z.I_sq
  have x : 0 < K.cos y := by karith [p]
  have lo : 0 < (-1 / K.cos y)^2 := sq_pos_of_ne_zero (div_ne_zero (by karith) x.ne')
  have hi : (-1 / K.cos y)^2 ≤ 1.03^2 := by
    rw [sq_le_sq,abs_div,abs_of_pos x,abs_neg,abs_one,div_le_iff₀ x,
      abs_of_pos (show (0:K)<1.03 by karith)]
    karith [p]
  have ub : q^2 ≤ 17.18^2 := sq_le_sq.mpr (l.trans (le_abs_self _))

  have a : 0 < z.I := by
    refine lt_of_le_of_ne z.I_nonneg (Ne.symm fun eq => ?_)
    rw [eq] at e
    karith [e,lo,sq_nonneg q]
  change 0.058 ≤ -(-1) / z.I
  refine (le_div_iff₀ a).mpr ((sq_le_sq₀ (mul_nonneg (by karith) a.le) (by karith)).mp ?_)
  karith [e,hi,ub]

theorem curve_wide (b : Booth K) (hs : 0 ≤ b.scale) (he : b.scale ≤ 0.001)
    (t φ : K) (hp : strip false b.scale r y q) :
    curve t φ r y q ∈ b.Wide 2 := by
  obtain ⟨r1,y1,q1⟩ := hp
  have y2 : |y| ≤ 0.01 := by
    refine le_trans y1 ?_
    have w := width_bounds hs (by karith [he])
    karith [pow_le_pow_left₀ w.1 (w.2.trans he) 2]
  refine ⟨show -(-1 : K) ∈ Icc _ _ from ⟨by karith,by karith⟩,y2.trans (by karith),
    le_trans (by karith) (curve_c _ _ _ y2 q1),le_trans r1 (by karith [hs]),?_⟩
  change |(0:K)| ≤ _
  rw [abs_zero]
  exact mul_nonneg (by karith [hs]) (I_nonneg _)

private theorem bounds_high {d : K} {p : ℝ} {w : TS K}
    (h : High p w) (hd : 0 ≤ d) (k : Low p d) : bounds true d w :=
  have g {x : K} (hx : High p x) : |x| < d := (hx.abs_lt k).trans_le (abs_of_nonneg hd).le
  ⟨g h.fst,fun i => g (h.snd.fst.apply i),fun i => g (h.snd.snd.apply i)⟩

private theorem vprice {v : TS K} (h : bounds false 4 v) : Price 0 v :=
  have p {x : K} (k : |x| ≤ 4) : Price 0 x :=
    (Price.ofNat 4).of_abs_le (k.trans (le_abs_self _))
  (p h.1).pair ((price_pi_iff.mpr fun i => p (h.2.1 i)).pair
    (price_pi_iff.mpr fun i => p (h.2.2 i)))

private theorem tiny {x : K} (h : High 0 x) : |x| < 1e-8 :=
  (h.abs_lt (low_coin (by karith))).trans_le (abs_of_pos (by karith)).le

end

section
variable [Request] [Design] [Block]

open TS Orb

private def note : Note :=
  ⟨1,longRate,by rw [abs_le]; exact ⟨by karith, by karith⟩, le_rfl,long_echo⟩

private theorem space : Contrast.Space note := ⟨room (by dsimp [note]; karith)⟩

variable [Aurora] [Aria] [Chart] [Actual] [Aurora.Sound] [Aria.Sound] [Chart.OK] [Actual.OK]
  [ArcTheory] [ElemTheory]

open Actual (pact)

omit [Chart.OK] in
private theorem decent {z v : TS K} (hz : wide false T.sZ z z.c z.I) (hv : bounds false 4 v) :
    Decent true T.sZ (survey pact z v) := by
  have hz' : note.desk.Flat z := by
    refine Booth.of_wide Aria.scale_pos note.aperture ?_
    simp only [wide,under,Bool.cond_false] at hz
    simpa only [Booth.Wide,Aria.Sound.scale_eq,note,mem_ofPred,mem_Icc,and_assoc,
      show (0.2+0.01*1:K)=0.21 by karith,
      show (2.5-0.01*1:K)=2.49 by karith,
      show (1.542-0.0001*1:K)=1.5419 by karith,
      show (0.0575+0.0001*1:K)=0.0576 by karith,
      show (3-0.01*1:K)=2.99 by karith,
      show (0.006-0.0001*1:K)=0.0059 by karith] using hz
  have d := hz'.lower note.aperture .short
  have I := hz'.crown.I_exact
  have now := space.now
  have low := low_coin (x := 1e-8) le_rfl
  simp only [survey,Decent,under,Bool.cond_true]
  refine ⟨?_, bounds_high ((now.script.hessian hz' (vprice hv)).high (by price []))
    (by karith) low, tiny ((now.rate.price d).high (by price [])),
    tiny ?_, tiny ((now.rp_est d).high (by price [])), tiny ?_⟩
  · rw [now.booth]
    exact bounds_high (p:=T.sVal) ((now.script.near z hz').high (by price [])) (by karith [spin_pos])
      (by simpa only [zero_add] using low.mul ((ExactPrice.mon T.sVal).low))

  · have e : -(rr pact.Q z.foot) / z.I - nu / 3 =
        -(rr pact.Q z.foot - -nu * (z.foot.I/3)) / z.I := by
      rw [I_foot]; refine (eq_div_iff I.low.ne_zero).mpr ?_
      rw [sub_mul,div_mul_cancel₀ _ I.low.ne_zero]
      karith
    rw [e]
    exact ((now.rr_est d).neg.div I.low).high (by price [])
  · have e : z.I * pp pact.Q z.foot - 3*nu =
        z.I * (pp pact.Q z.foot - nu * (3/z.foot.I)) := by
      rw [I_foot,mul_sub,mul_left_comm z.I nu,mul_div_cancel₀ _ I.low.ne_zero]; karith
    rw [e]
    exact (I.price.mul (now.pp_est d)).high (by price [])

private structure Twin (p q : ℝ) (f g : TS K → K) : Prop where
  new : Fringe note.desk.flat p f
  old : Fringe note.desk.flat p g
  delta : Fringe note.desk.flat q (f-g)

omit [Chart] [Actual] [Chart.OK] [Actual.OK] in
private theorem Twin.dpy {p q f g} (h : Twin p q f g) :
    Twin (p-Aurora.width) (q-Aurora.width) (dpy f) (dpy g) :=
  ⟨h.new.diff note.desk.cozy (price_ep 2),h.old.diff note.desk.cozy (price_ep 2),
    (h.delta.diff note.desk.cozy (price_ep 2)).congr fun _ hz =>
      (h.new.holAt note.desk.cozy hz).difZ_sub (h.old.holAt note.desk.cozy hz) _⟩

private theorem root :
    Twin 0 (s 800) (reachFrom pact.A) (reachFrom Chart.pact.A) := by
  have a := (Fringe.const (Price.ofNat 3)).sub
    ((space.now.script.grad.snd.snd.apply 1).mono spin_cost.le)
  have b := (Fringe.const (Price.ofNat 3)).sub
    ((space.old.script.grad.snd.snd.apply 1).mono spin_cost.le)
  refine ⟨a,b,(a.sub b).reprice fun z hz => ?_⟩
  rw [sub_sub_sub_cancel_left]
  exact ((space.gradient hz).snd.snd.apply 1).sub_symm.mono (by price [])

section
omit [Chart] [Actual] [Chart.OK] [Actual.OK]

private theorem Twin.compare {p q f g} (h : Twin p q f g)
    {x y : TS K} {r d : ℝ} (hx : note.desk.Flat x) (k : Price r (y-x))
    (rk : Aurora.width < r) (pd : d < r + (p-Aurora.width)) (qd : d < q) :
    High d (f y - g x) :=
  ((h.new.near note.desk.cozy hx rk k).high pd).sub_trans ((h.delta.price hx).high qd)

omit [Aurora] [Aria] [Aurora.Sound] [Aria.Sound] [ArcTheory] [ElemTheory] in
private theorem curve_delta (t φ r : K) {q q' y : K}
    {p : ℝ} (h : Price p y) (g : Price p (q-q')) :
    Price p (curve t φ r y q - curve t φ r 0 q') := by
  have self (x : K) : Price p (x-x) := by rw [sub_self]; exact .zero
  refine Price.pair (show Price p (t-t) from (sub_self t).symm ▸ Price.zero)
    (Price.pair (price_pi_iff.mpr ?_) (price_pi_iff.mpr ?_))
  · intro i
    fin_cases i
    · exact self φ
    · exact self r
    · exact h.sub Price.zero
  · intro i
    fin_cases i
    · exact self (-1)
    · exact self 0
    · exact g

end

section
omit [Chart] [Actual] [Chart.OK] [Actual.OK] [Aurora] [Aria] [Aurora.Sound] [Aria.Sound]
  [ArcTheory] [ElemTheory]

private theorem low_q {q x : K} {p : ℝ} (h : x ≤ |q|) (l : Low p x) (n : 0 ≤ x) :
    Low p q :=
  l.of_abs_le ((abs_of_nonneg n).le.trans h)

private theorem away {y q : K} (hy : Price (40*T.sVal) y)
    (k : aside false (width T.sZ) y q) :
    ∃ d : ℝ, 20*T.sVal ≤ d ∧ d ≤ 60*T.sVal ∧ Low d q ∧ Price (d+10*T.sVal) y := by
  have u : 0 ≤ T.sZ := spin_pos.le
  rcases k with h|⟨h,l⟩
  · exact ⟨_,le_rfl,by price [],low_q h (by unfold width; zprice []) (by unfold width; positivity),
      hy.mono (by price [])⟩
  · refine ⟨_,by price [],le_rfl,low_q h (by unfold width; zprice [])
      (by unfold width; positivity),?_⟩
    exact Price.of_abs_le (by unfold width; zprice []) (le_trans l (le_abs_self _))

private theorem fall {q f g : K} {d : ℝ} (h : Low d q)
    (k : High (d+T.sVal) (f-g)) (l : q*g ≤ -T.sZ / 300000 * q^2) :
    q*f < -(T.sZ^2) * q^2 := by
  have a := k.abs_lt (show Low _ (q * (1e-6*T.sZ)) by zprice [h])
  rw [abs_mul, abs_of_pos (show 0 < 1e-6*T.sZ by karith [spin_pos])] at a

  have b := mul_lt_mul_of_pos_left a (abs_pos.mpr h.ne_zero)
  rw [← abs_mul,← mul_assoc,← sq,sq_abs] at b
  have m : T.sZ ≤ 1e-6 :=
    (le_abs_self _).trans ((spin_high.abs_lt (low_coin (by karith))).le.trans
      (abs_of_pos (by karith)).le)
  have n : T.sZ^2 ≤ (1/300000 - 1e-6) * T.sZ := by karith [m * spin_pos, spin_pos]
  karith [(le_abs_self _).trans_lt b,l,n * sq_nonneg q]

end

variable [Clip]

private theorem fair (t φ r y q : K) (k : strip false T.sZ r y q) :
    Fair true T.sZ y q (scan pact t φ r y q) := by
  have u : 0 < width T.sZ := pow_pos spin_pos _
  have py : Price (40*T.sVal) y :=
    Price.of_abs_le (by unfold width; zprice []) (le_trans k.2.1 (le_abs_self _))
  have base {q : K} (h : |q| ≤ 17.18) :
      note.desk.Flat (curve t φ r 0 q) ∧ Bend Chart.pact.A T.sZ (curve t φ r 0 q) := by
    let x := curve t φ r 0 q
    have a : note.desk.Flat x := by
      have k₀ : strip false Aria.booth.scale r 0 q := by
        rw [Aria.Sound.scale_eq]
        exact ⟨k.1,show |(0:K)| ≤ _ from abs_zero.le.trans (by positivity),h⟩
      have b := curve_wide Aria.booth Aria.scale_pos.le
        (by rw [Aria.Sound.scale_eq]; exact spin_small) t φ k₀
      exact (Booth.of_wide Aria.scale_pos (by rw [abs_le]; exact ⟨by karith,by karith⟩)
        b).mono (show 1 ≤ (2:K) by karith)
    have b : x ∈ Chart.pact.Wide (-1) := by
      rw [space.old.setup.wide]
      exact a.wide Aria.scale_pos (by rw [abs_le]; exact ⟨by karith,by karith⟩)
        (show (-1:K) < 1 by karith) (low_coin (show (1e-8:K) ≤ 1 - -1 by karith))
    have bend := Clip.bent t φ r q b
    rw [space.old.setup.ticks,Aria.Sound.scale_eq] at bend
    exact ⟨a,bend⟩

  obtain ⟨a,b⟩ := base k.2.2
  simp only [Fair,scan,under,Bool.not_true,Bool.cond_false,Bool.cond_true]
  refine ⟨fun h => ?_,fun h => ?_,?_⟩
  · obtain ⟨d,l,r',m,n⟩ := away py h
    refine fall m ?_ b.fall
    exact root.dpy.compare a (curve_delta t φ r n (by rw [sub_self]; exact .zero))
      (by price [l]) (by price []) (by price [r'])
  · obtain ⟨a',b'⟩ := base (show |(0:K)| ≤ _ by rw [abs_zero]; karith)
    have m : Price (20*T.sVal) (q-0) := by
      rw [sub_zero]
      exact Price.of_abs_le (by unfold width; zprice []) (h.trans (le_abs_self _))
    have delta := root.dpy.dpy.compare (d:=T.sVal) a' (curve_delta t φ r (py.mono
      (by price [])) m) (by price []) (by price []) (by price [])
    have c := delta.abs_lt (show Low _ (0.01*T.sZ) by zprice [])
    rw [abs_of_pos (show 0 < 0.01*T.sZ by karith [spin_pos])] at c
    karith [(le_abs_self _).trans_lt c,b'.concave rfl,spin_pos]
  · have h := (space.gradient a).snd.snd.apply 2
    rw [Prod.snd_sub,Prod.snd_sub,Pi.sub_apply,b.equator,sub_zero] at h
    exact ((h.high (show 120*T.sVal < _ by price [])).abs_lt (by unfold width; zprice [])).trans_le
      (abs_of_pos (pow_pos u 6)).le

theorem tests_actual : Tests true pact := by
  intro z v k
  rw [space.now.setup.ticks,Aria.Sound.scale_eq,Aria.Sound.slack_eq]
  refine ⟨?_,?_,fun hz => decent hz k.2.2.2.2, fun hz => fair _ _ _ _ _ hz⟩
  · change T.sZ < mon 10 ^ 9
    have h : High 90 T.sZ := by zprice []
    exact (le_abs_self _).trans_lt ((h.abs_lt (by zprice [])).trans_le
      (abs_of_pos (pow_pos (mon_pos _) 9)).le)
  · change |pact.boost (angle v)| < _
    rw [space.now.setup.boost,Aria.Sound.boost_eq _ (angle_le v)]
    obtain ⟨l,r⟩ := Aurora.Sound.boost_mem (angle v)
    exact abs_lt.mpr ⟨by karith [spin_pos,l],by karith [spin_pos,r]⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tor.Vitric
