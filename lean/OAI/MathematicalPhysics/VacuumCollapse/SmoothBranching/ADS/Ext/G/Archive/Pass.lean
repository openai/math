module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Archive.Aperture
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Archive.Reel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.DrumsRigid

/-!
# G archive: the tests

The pass condition and its rendering.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Archive

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix RealArith

section
open ZoomCalc Ultra AxK
open scoped FastInstances Matrix
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

/-! ## Real tests -/

open Catalyst (Renderer)

namespace Press
variable (p : Press)

def dom := p.u.DomR (retreat p.F)
def lane := p.u.LaneR (retreat p.F)
def rink := rinkR p.u (retreat p.F)
def halo := collarR p.F

def bar := p.F⁻¹ / 2

structure Safe (x : TS ℝ) : Prop where
  metric : p.bar ≤ |(p.u.optMetricR x).det|
  inv : p.bar ≤ |(p.u.optMetricR x)⁻¹ 0 0|
  cos : p.bar ≤ |p.u.optCosR x|
  discr : p.bar ≤ discrR p.u x

structure Guard : Prop where
  det : ∀ x ∈ p.dom, p.bar ≤ |(p.u.g x).det|
  radius : ∀ x ∈ p.dom, ∀ i, p.bar ≤ Ax.srad (p.u.pen.Q i x)
  fabric : ∀ x ∈ p.halo, p.bar ≤ |(Recipe.fabric p.u.drum p.base x).det|
  safe : ∀ x ∈ p.rink, p.Safe x

section
variable {A : Type} [Norm A]

def bound (q : ℝ) (x : A) := ‖x‖ ≤ p.F ^ (-q)
def penny (x : A) := p.bound (Check.penPrice false 1 p.k) x
def coarse (x : A) := p.bound (Check.coarse false 1 p.k) x
def single (x : A) := p.bound (Check.single false 1 p.k) x
def mean (x : A) := p.bound (Check.mean false 1 p.k) x

end

def pen := ScorePR p.u.toBooth p.u.g p.u.pen (retreat p.F) p.penny p.penny

structure Residual : Prop where
  ein : ∀ x ∈ p.lane, p.coarse (p.u.einR x)
  opt : ∀ x ∈ p.rink, p.coarse (p.u.optR x)
  rim : ∀ x, zR x = 0 → p.coarse (p.u.rimR x)

structure Mean : Prop where
  ein : ∀ x ∈ p.lane, p.mean (p.einMean x)
  opt : ∀ x ∈ p.rink, p.mean (p.optMean x)
  fit : ∀ x ∈ p.halo, p.mean (p.fitMean x)
  wave : ∀ x ∈ p.halo, p.mean (p.waveMean x)
  collapse : ∀ x, zR x = 0 → p.mean (p.collapseMean x)

def wide : ℝ := 0.85
def thin : ℝ := 0.575
def onset : ℝ := 0.015

structure Leg (l : Label ℝ) (i : Bool) : Prop where
  phase : ∀ x ∈ p.lane ∪ p.halo, hereR p.u l i wide x →
    p.bound (Check.phaseGain false 1 - 1) (p.phaseError l i x)
  wall : ∀ x, zR x = 0 → hereR p.u l i wide x →
    p.bound (Check.phaseGain false 1) (p.v.phase l x i - p.wallPhase l x)
  ein : ∀ x ∈ p.lane, p.single (p.einLeg l i x)
  gauge : ∀ x ∈ p.lane, onset ≤ zR x → p.single (p.gauge l i x)
  opt : ∀ x ∈ p.rink, p.single (p.optLeg l i x)
  fit : ∀ x ∈ p.halo, p.single (p.fitLeg l i x)
  wave : ∀ x ∈ p.halo, p.single (p.waveLeg l i x)
  g_off : ∀ x ∈ p.lane, (¬ hereR p.u l i thin x) → p.single (p.dg l i x)
  a_off : ∀ x ∈ p.rink, (¬ hereR p.u l i thin (p.u.seatR x)) → p.single (p.da l i x)
  leg_off : ∀ x ∈ p.halo, (¬ hereR p.u l i thin x) → p.single (p.leg l i x)
  mixed_off : ∀ x ∈ p.halo, (¬ hereR p.u l i thin x) → p.mean (p.mixed l x)

structure Wave (l : Label ℝ) : Prop where
  leg : ∀ i, p.Leg l i
  collapse : ∀ x, zR x = 0 → p.single (p.collapse l x)
  mixed : ∀ x ∈ p.halo, p.mean (p.waveMixed l x)

structure OK : Prop where
  stock : Stock p.D p.F p.k p.u p.v p.a
  guard : p.Guard
  pen : p.pen
  residual : p.Residual
  mean : p.Mean
  waves : ∀ l ∈ p.labels, p.Wave l

end Press

instance : Nonempty Reel :=
  ⟨⟨0,0,0,0,0,0⟩⟩

def pass (D : Renderer) : Test :=
  fun F k u a => ∃ v, (Press.mk D F k u v a).OK

/-! ## Checking the final residuals

At an exit zoom the coarse bounds force the real equations
(modulo denominator conditions). In particular we can exit to a
set of constraints that doesn't involve the cache at all.
-/

variable [Zoom]

private theorem exit_bound {p : Hy Press} {A R : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R] [RepsCart A R]
    (hf : Flat p.F⁻¹) (hp : Ev (4 ≤ p.F)) (hk : Ev (0 < p.k))
    {a : A} {r : R} {y : Hy R} (hr : Reads a r) (hy : Reads a y)
    (hb : Ev (p.coarse y)) : r = 0 := by
  have hz : Flat ‖y‖ := by
    refine hf.of_bound (.of_le (.of_forall (norm_nonneg _)) ?_)
    filter_upwards [hp,hk,hb] with _ hF hk hb
    change ‖y‖ ≤ p.F ^ (-Check.coarse false 1 p.k) at hb
    have he : -Check.coarse false 1 p.k ≤ -1 := by simpa [Check.coarse] using (show 1 ≤ p.k from hk)
    exact hb.trans (by rw [←Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) he)
  have ha := hy.flat_norm_iff.mp hz
  have hz' := hr.flat_norm_iff.mpr ha
  exact norm_eq_zero.mp (K.real.injective ((Reads.real _).flat_iff.mp hz' |>.trans (map_zero _).symm))

private theorem exit_ne {x : K} {y : ℝ} (h : Reads x y) (hy : y ≠ 0) : x ≠ 0 :=
  (h.eq (.real y) (.of_forall rfl)) ▸ ((map_ne_zero K.real).mpr hy)

private theorem exit_retreat {F : Hy ℝ} (hf : Flat F⁻¹) (hp : Ev (4 ≤ F)) :
    ∃ b : K, Reads b (retreat F) ∧ -1 ≤ b ∧ b < 1 := by
  have hi : Reads (0:K) F⁻¹ := reads_zero_iff.mpr hf
  have hg : Ev (-1 ≤ retreat F ∧ retreat F ≤ 1/2) := by
    have g : 0 < K.real (Real.exp 1)⁻¹ := by
      simpa using K.real_strictMono (inv_pos.mpr (Real.exp_pos 1))
    filter_upwards [hi.ev_lt (.real _) g,hp] with _ h p
    have hl := Real.lt_log_iff_exp_lt (by linarith : 0 < F) |>.mpr
      ((inv_lt_inv₀ (by linarith) (by positivity)).mp h)
    have hh := inv_lt_one_of_one_lt₀ hl
    have := inv_pos.mpr (zero_lt_one.trans hl)
    unfold retreat
    constructor <;> linarith
  obtain ⟨b,hb⟩ := (mod_of_abs (.const 1)
    (hg.mono fun g => abs_le.mpr ⟨g.1,g.2.trans (by norm_num)⟩)).exists_value
  exact ⟨b,hb, Reads.one.neg.le hb (hg.mono (·.1)),
    (hb.le (.div .one (.ofNat 2) (by norm_num)) (hg.mono (·.2))).trans_lt (by norm_num)⟩

theorem exit_pass [TransferTheory] {D : Renderer}
    {s : Seed K} {u : Hy (Seed ℝ)} {t : Seed ℝ}
    {F : Hy ℝ} {k : Hy ℕ} {a : Hy (Catalyst ℝ)}
    (hu : Printed s u) (ht : Printed s t)
    (hf : Flat F⁻¹) (hp : Ev (4 ≤ F)) (hk : Ev (0 < k))
    (ok : Ev (pass D F k u a)) : t.Exact := by
  obtain ⟨v,hv⟩ := ev_exists.mp ok
  let p : Hy Press := Press.mk D F k u v a
  have res : Ev p.Residual := hv.mono (·.residual)
  obtain ⟨b,hb,hlo,hhi⟩ := exit_retreat hf hp
  have lu : Lens s u b (retreat F) := ⟨hu,hb⟩
  have lt : Lens s t 1 1 := ⟨ht,.one⟩
  have field : FieldOfView s 1 := ⟨hu.good,by norm_num⟩
  constructor
  · intro x hx
    obtain ⟨z,hz⟩ := Moderate.exists_norm_value (A := KV 4) (x:=x) (.const _)
    have hw := sub_eq_zero.mpr hx.symm
    have hz0 : G.z z = 0 := (Spot.zero hz).z.eq .zero (.of_forall hw)
    have hr := wall_rad hz0
    exact exit_bound (p:=p) hf hp hk (ht.plate.rim (.zero hz) hr) (hu.plate.rim (.zero hz) hr)
      (res.mono fun g => g.rim x hw)
  · intro x hx hg
    obtain ⟨z,hz⟩ := Moderate.exists_norm_value (A := KV 4) (x:=x) (.const _)
    have hl := lt.lane le_rfl (.zero hz) (.of_forall hx)
    have hr := field.rad_pos (field.lane hl)
    have hd := exit_ne (ht.plate.gFocus.reads (Spot.zero hz).reads).det hg
    obtain ⟨y,hy,hyl⟩ := lu.lift_lane hhi hl
    exact exit_bound (p:=p) hf hp hk (ht.plate.ein (.zero hz) hr hd) (hu.plate.ein (.zero hy) hr hd)
      ((res.and hyl).mono fun g => g.1.ein _ g.2)
  · intro x hx hl hg
    obtain ⟨z,hz⟩ := Moderate.exists_norm_value (A := TS K) (x:=x) (.const _)
    have hz' := ht.shot hz
    have h1 : (-1:K) ≤ 1 := by norm_num
    have hzR := lt.rink h1 le_rfl hz' (.of_forall ⟨hx,hl⟩)
    have hn := rink_mom h1 hzR
    have hd := exit_ne hz'.metric.det hg.1
    have hr : Regular s z :=
      ⟨hn,hd, exit_ne ((hz'.metric.inv_mat hd).entry 0 0) hg.2.1, exit_ne (hz'.cos hn) hg.2.2⟩
    obtain ⟨y,hy,hyr⟩ := lu.lift_rink hlo hhi hzR
    exact exit_bound (p:=p) hf hp hk (hz'.opt hr) ((hu.shot hy).opt hr)
      ((res.and hyr).mono fun g => g.1.opt _ g.2)

/-! ## Range setting and shared safety -/

variable {D : Renderer} {s : Seed K} {u : Hy (Seed ℝ)} {r : ℝ} {k : ℕ}
  {c : Catalyst K} {a : Hy (Catalyst ℝ)} {w : Cache K KC} {v : Hy Reel}

local notation "LabelPair" => D.Prints c s.beats a u.beats
local notation "imprint" => Imprint D r k s u c a w v
local notation "run" => (Press.mk D (freqR r) k u v a)

structure SetUp (s : Seed K) (u : Hy (Seed ℝ)) (r : ℝ) (e : K) : Prop
    extends FieldOfView s e where
  print : Printed s u
  pos : 0 < r
  room : Room s.toTicks r

variable {e : K}

namespace SetUp
variable (h : SetUp s u r e) {x : KV 4}
include h

theorem lens : Lens s u (iris r) (retreat (freqR r)) :=
  ⟨h.print,reads_iris h.pos⟩

theorem lower : -1 ≤ e := h.retreat.1

theorem iris_lower : -1 ≤ iris r :=
  (by norm_num : (-1:K) ≤ 0).trans (iris_bounds h.pos).1.le

theorem halo {strong : Bool} (hx : x ∈ Check.Collar strong r) : x ∈ s.Dom e :=
  h.toFieldOfView.collar h.pos h.room hx

theorem blank_wall [Drums.FrameTheory] (hx : z x = 0) : (s.drum.blank x).det ≠ 0 :=
  (Drums.FrameTheory.wall (d:=s.drum) hx h.print.dial.rate_pos.ne').frame.det

theorem blank_halo [Drums.FrameTheory] {strong : Bool} (hx : x ∈ Check.Collar strong r) :
    (s.drum.blank x).det ≠ 0 := by
  suffices g : s.drum.RegularAt x from g.frame.det
  refine ⟨h.rad_pos (h.halo hx), ?_, h.print.dial.rate_pos.ne'⟩
  have hp := h.pos
  have hm : 3 * Check.width r < 1 := by
    rw [← mon_zero]
    exact (le_abs_self _).trans_lt
      (((Price.ofNat 3).mul (ExactPrice.mon _).price).high (by rarith [hp])).abs_lt_mon
  have hh : |z x| ≤ (bif strong then 3 else 1)*Check.width r := hx
  have hz := (K.abs_sin_sub_sin_le (K.pi/2) (srad x)).trans_lt
    (hh.trans_lt ((mul_le_mul_of_nonneg_right
      (by cases strong <;> norm_num) (width_pos r).le).trans_lt hm))
  intro hf
  simp [hf] at hz

end SetUp

structure Shield (strong : Bool) (s : Seed K) (r : ℝ) (e : K) (w : Cache K KC) : Prop where
  det : ∀ x ∈ s.Dom e, (s.g x).det ≠ 0
  radius : ∀ x ∈ s.Dom e, ∀ i, 0 < srad (s.pen.Q i x)
  fabric : ∀ x ∈ Check.Collar strong r, (s.drum.fabric w.base x).det ≠ 0
  clear : ∀ x ∈ s.Rink e, Clear s x

private theorem nz {q x : K} (hq : 0 < q) (hx : q ≤ |x|) : x ≠ 0 :=
  abs_pos.mp (hq.trans_le hx)

theorem shield_true (h : SetUp s u r e) (g : Check.Guard s e w r) :
    Shield true s r e w where
  det x hx := nz (mon_pos _) (g.det x hx)
  radius x hx i := (mon_pos _).trans_le (g.radius x hx i)
  fabric x hx := nz (mon_pos _) (g.fabric x hx)
  clear x hx :=
    let p := mon_pos r
    let z := g.opt x hx
    ⟨⟨rink_mom h.lower hx,nz p z.metric,nz p z.inv,nz p z.cos⟩,p.trans_le z.discr⟩

theorem bar_reads : Reads (mon r / 2) (run).bar := by
  refine Reads.div ?_ (.ofNat 2) (by norm_num)
  change Reads (mon r) (freqR r)⁻¹
  simpa only [← Real.rpow_neg_one,freq_pow,mul_one] using Reads.mon r

private theorem clear_ev {x : K} {y : Hy ℝ} (hx : Reads x y) (h : mon r ≤ x) :
    Ev ((run).bar ≤ y) :=
  evLE bar_reads hx ((half_lt_self (mon_pos _)).trans_le h)

variable [TransferTheory]

theorem save_guard (m : imprint) (h : SetUp s u r e) (he : e < iris r)
    (g : Check.Guard s e w r) :
    Ev (run).Guard := by
  ev_ctor
  · refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨t,x,p,z,hx⟩ := h.lens.back_dom he hy
    exact clear_ev (p.gFocus.reads z.reads).det.abs (g.det x hx)
  · refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ev_fin.mpr fun i => ?_
    obtain ⟨t,x,p,z,hx⟩ := h.lens.back_dom he hy
    exact clear_ev (p.recvSpot i z).radius (g.radius x hx i)
  · refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨t,x,p,z,hx⟩ := m.print.back_collar hy
    exact clear_ev (m.fabric p z (h.rad_pos (h.halo hx))).det.abs (g.fabric x hx)
  · refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨t,φ,x,z,hx⟩ := h.lens.back_rink h.iris_lower he hy
    have c := ((shield_true h g).clear x hx).toRegular
    have a := g.opt x hx
    ev_ctor
    · exact clear_ev z.metric.det.abs a.metric
    · exact clear_ev ((z.metric.inv_mat c.metric).entry 0 0).abs a.inv
    · exact clear_ev (z.cos c.mom).abs a.cos
    · exact clear_ev (z.discr c) a.discr

theorem shield_false (m : imprint) (h : SetUp s u r e) (he : iris r < e)
    (g : Ev (run).Guard) : Shield false s r e w := by
  have b : Reads _ (run).bar := bar_reads
  have hp := half_pos (mon_pos r)
  constructor
  · intro x hx
    obtain ⟨y,hy,hy'⟩ := h.lens.lift_dom he hx
    have z := m.print.plate.gFocus.reads (Spot.zero hy).reads
    exact nz hp (b.le z.det.abs ((g.and hy').mono fun p => p.1.det _ p.2))
  · intro x hx i
    obtain ⟨y,hy,hy'⟩ := h.lens.lift_dom he hx
    have z := m.print.plate.recvSpot i (.zero hy)
    exact hp.trans_le (b.le z.radius ((g.and hy').mono fun p => p.1.radius _ p.2 i))
  · intro x hx
    obtain ⟨y,hy,hy'⟩ := lift_collar hx
    have z := m.fabric m.print.plate (.zero hy) (h.rad_pos (h.halo hx))
    exact nz hp (b.le z.det.abs ((g.and hy').mono fun p => p.1.fabric _ p.2))
  · intro x hx
    obtain ⟨y,hy,hy'⟩ := h.lens.lift_rink h.iris_lower he hx
    have z := m.print.shot hy
    have n := rink_mom h.lower hx
    have a := (g.and hy').mono fun p => p.1.safe _ p.2
    have d := nz hp (b.le z.metric.det.abs (a.mono (·.metric)))
    have c : Regular s x := ⟨n,d,
      nz hp (b.le ((z.metric.inv_mat d).entry 0 0).abs (a.mono (·.inv))),
      nz hp (b.le (z.cos n).abs (a.mono (·.cos)))⟩
    exact ⟨c,hp.trans_le (b.le (z.discr c) (a.mono (·.discr)))⟩

namespace SetUp
omit [TransferTheory]
variable (h : SetUp s u r e)
include h

theorem back_union (he : e < iris r) {y : Hy (V 4)}
    (hy : Ev (y ∈ (u.LaneR (retreat (freqR r)) ∪ collarR (freqR r)))) :
    ∃ t : Hy ℝ, ∃ x : KV 4, Plate s u t ∧ Spot x t y ∧
      x ∈ (s.Lane e ∪ Check.Collar true r) ∧ x ∈ s.Dom e := by
  rcases ev_or.mp (show Ev (y ∈ u.LaneR (retreat (freqR r)) ∨ y ∈ collarR (freqR r)) from hy)
    with g|g
  · obtain ⟨t,x,p,z,hx⟩ := h.lens.back_lane he g
    exact ⟨t,x,p,z,Or.inl hx,h.lane hx⟩
  · obtain ⟨t,x,p,z,hx⟩ := h.print.back_collar g
    exact ⟨t,x,p,z,Or.inr hx,h.halo hx⟩

theorem lift_union (he : iris r < e) {x : KV 4} (hx : x ∈ (s.Lane e ∪ Check.Collar false r)) :
    ∃ y : Hy (V 4), Reads x y ∧
      Ev (y ∈ (u.LaneR (retreat (freqR r)) ∪ collarR (freqR r))) ∧ x ∈ s.Dom e := by
  rcases hx with g|g
  · obtain ⟨y,z,hy⟩ := h.lens.lift_lane he g
    exact ⟨y,z,hy.mono (fun g => Or.inl g),h.lane g⟩
  · obtain ⟨y,z,hy⟩ := lift_collar g
    exact ⟨y,z,hy.mono (fun g => Or.inr g),h.halo g⟩
end SetUp

section
omit [TransferTheory]
private theorem wide : Reads (0.85:K) Press.wide := dec ..
private theorem thin : Reads (0.575:K) Press.thin := dec ..
private theorem onset : Reads (0.015:K) Press.onset := dec ..

private theorem at_one {A R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A R] [RepsCart A R]
    {x : A} {y : Hy R} (hy : Reads x y) {p : ℝ}
    (hb : Ev (‖y‖ ≤ (freqR 1)^(-p))) : Price p x :=
  price_in hy (one_mul _).ge hb

end

/-! ## Saving the tests -/

section
variable (m : Imprint D r k s u c a w v)
  (h : SetUp s u r e) (he : e < iris r)
  (g : Shield true s r e w)
  {l : Label K} {l' : Hy (Label ℝ)} {i : Bool}
include m h he g

-- The type ascriptions (price_out ... : _) below are for performance
-- (guide elaboration about expected type).

theorem savePen
    (A : ScoreP s.toBooth s.g s.pen e
      (Price (Check.penPrice true r k)) (Price (Check.penPrice true r k))) :
    Ev ((Press.mk D (freqR r) k u v a).pen) := by
  obtain ⟨_,_,_,_,gap0,_,_,_,_⟩ := prices m.pos m.height
  unfold Press.pen
  ev_ctor
  · refine ev_fin.mpr fun i => ?_
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨t,x,p,z,hx⟩ := h.lens.back_dom he hy
    refine (price_out ((p.sendSpot i z).radius.sub z.radius) gap0 ?_ : _)
    exact A.p_rad i x hx
  · refine ev_fin.mpr fun i => ?_
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨t,x,p,z,hx⟩ := h.lens.back_dom he hy
    refine (price_out ((p.recvSpot i z).radius.sub z.radius) gap0 ?_ : _)
    exact A.q_rad i x hx
  · refine ev_fin.mpr fun i => ?_
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨t,x,p,z,hx⟩ := h.lens.back_dom he hy
    refine (price_out (p.pq i z) gap0 ?_ : _)
    exact A.pq i x hx
  · refine ev_fin.mpr fun i => ?_
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨t,x,p,z,hx⟩ := h.lens.back_dom he hy
    refine (price_out (p.qp i z) gap0 ?_ : _)
    exact A.qp i x hx
  · refine ev_fin.mpr fun i => ?_
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    have hy' : Ev (zR y = 0) := hy.mono fun g => sub_eq_zero.mpr g.symm
    obtain ⟨t,x,p,z,hx⟩ := m.print.back_wall hy'
    have hp := wall_rad hx
    refine (price_out (p.wallDiff i z hp) gap0 ?_ : _)
    exact A.wall i x (sub_eq_zero.mp hx).symm
  · refine ev_fin.mpr fun i => ?_
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ev_imp.mpr fun ho => ?_
    obtain ⟨t,x,p,z,hx⟩ := h.lens.back_dom he hy
    have hp := h.rad_pos hx
    have hd := g.det x hx
    refine (price_out ((p.defect i hp hd (g.radius x hx i)).reads z.reads) gap0 ?_ : _)
    refine A.null i x hx ?_
    exact p.close_back z h.lens.retreat he ho

theorem saveCoarse
    (A : Check.Coarse true s e r k) :
    Ev ((Press.mk D (freqR r) k u v a).Residual) := by
  obtain ⟨_,_,_,_,_,gap1,_,_,_⟩ := prices m.pos m.height
  ev_ctor
  · refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨t,x,p,z,hx⟩ := h.lens.back_lane he hy
    have hp := h.rad_pos (h.lane hx)
    have hd := g.det x (h.lane hx)
    refine (price_out (p.ein z hp hd) gap1 ?_ : _)
    exact A.ein x hx
  · refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨t,φ,x,z,hx⟩ := h.lens.back_rink h.iris_lower he hy
    refine (price_out (z.opt (g.clear x hx).toRegular) gap1 ?_ : _)
    exact A.opt x hx
  · refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨t,x,p,z,hx⟩ := m.print.back_wall hy
    have hp := wall_rad hx
    refine (price_out (p.rim z hp) gap1 ?_ : _)
    exact A.rim x hx

theorem saveMean [Drums.FrameTheory]
    (A : Check.Mean true s e w c r k) :
    Ev ((Press.mk D (freqR r) k u v a).Mean) := by
  obtain ⟨_,_,_,_,_,_,_,gap3,_⟩ := prices m.pos m.height
  ev_ctor
  · refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨t,x,p,z,hx⟩ := h.lens.back_lane he hy
    have hp := h.rad_pos (h.lane hx)
    have hd := g.det x (h.lane hx)
    refine (price_out (m.einMean p z hp hd) gap3 ?_ : _)
    exact A.ein x hx
  · refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨t,φ,x,z,hx⟩ := h.lens.back_rink h.iris_lower he hy
    refine (price_out (m.optMean z (g.clear x hx)) gap3 ?_ : _)
    exact A.opt x hx
  · refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨t,x,p,z,hx⟩ := m.print.back_collar hy
    have hp := h.rad_pos (h.halo hx)
    refine (price_out (m.fitMean p z hp) gap3 ?_ : _)
    exact A.fit x hx
  · refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨t,x,p,z,hx⟩ := m.print.back_collar hy
    have hp := h.rad_pos (h.halo hx)
    have hr := h.blank_halo hx
    refine (price_out (m.waveMean p z hp hr (g.fabric x hx)) gap3 ?_ : _)
    exact A.wave x hx
  · refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨t,x,p,z,hx⟩ := m.print.back_wall hy
    have hp := wall_rad hx
    have hr := h.blank_wall hx
    refine (price_out (m.collapseMean p z hp hr) gap3 ?_ : _)
    exact A.collapse x hx

theorem saveLeg [Drums.FrameTheory] (hl : LabelPair l l')
    (A : Check.Leg true s e w c r k l i) :
    Ev ((Press.mk D (freqR r) k u v a).Leg l' i) := by
  obtain ⟨_,_,_,_,_,_,gap2,gap3,gap4⟩ := prices m.pos m.height
  ev_ctor
  · refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ev_imp.mpr fun ho => ?_
    obtain ⟨t,x,p,z,hx,hx'⟩ := h.back_union he hy
    have hd := g.det x hx'
    have gap : r*(Check.phaseGain false 1 - 1) < Check.phaseGain true r - r := by
      rw [mul_sub,mul_one]; exact sub_lt_sub_right gap4 _
    refine (price_out ((m.phaseError p hl i hd).reads z.reads) gap ?_ : _)
    refine A.phase x hx ?_
    exact p.here_back z (Imprint.chord hl) wide (by norm_num [Check.wide]) ho
  · refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ev_imp.mpr fun ho => ?_
    obtain ⟨t,x,p,z,hx⟩ := m.print.back_wall hy
    have hp := wall_rad hx
    refine (price_out ((((m.phaseFocus p hl).apply i).sub (m.wallPhase p hl hp)).reads z.reads) gap4 ?_ : _)
    refine A.wall x hx ?_
    exact p.here_back z (Imprint.chord hl) wide (by norm_num [Check.wide]) ho
  · refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨t,x,p,z,hx⟩ := h.lens.back_lane he hy
    have hp := h.rad_pos (h.lane hx)
    have hd := g.det x (h.lane hx)
    refine (price_out (m.einLeg p z hp hd hl i) gap2 ?_ : _)
    exact A.ein x hx
  · refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ev_imp.mpr fun ho => ?_
    obtain ⟨t,x,p,z,hx⟩ := h.lens.back_lane he hy
    refine (price_out ((m.gauge p hl i).reads z.reads) gap2 ?_ : _)
    refine A.gauge x hx ?_
    exact le_trans (by norm_num [Check.onset]) (onset.le z.z ho)
  · refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨t,φ,x,z,hx⟩ := h.lens.back_rink h.iris_lower he hy
    refine (price_out (m.optLeg z (g.clear x hx) hl i) gap2 ?_ : _)
    exact A.opt x hx
  · refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨t,x,p,z,hx⟩ := m.print.back_collar hy
    have hp := h.rad_pos (h.halo hx)
    refine (price_out (m.fitLeg p z hp hl i) gap2 ?_ : _)
    exact A.fit x hx
  · refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨t,x,p,z,hx⟩ := m.print.back_collar hy
    have hp := h.rad_pos (h.halo hx)
    have hr := h.blank_halo hx
    refine (price_out (m.waveLeg p z hp hr (g.fabric x hx) hl i) gap2 ?_ : _)
    exact A.wave x hx
  · refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ev_imp.mpr fun ho => ?_
    obtain ⟨t,x,p,z,hx⟩ := h.lens.back_lane he hy
    refine (price_out ((m.dg p hl i).reads z.reads) gap2 ?_ : _)
    refine A.g_off x hx ?_
    exact fun hn => ev_not.mp ho (p.here_ev z (Imprint.chord hl)
      thin (by norm_num [Check.thin]) hn)
  · refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ev_imp.mpr fun ho => ?_
    obtain ⟨t,φ,x,z,hx⟩ := h.lens.back_rink h.iris_lower he hy
    refine (price_out ((m.da z.toStrip hl i).reads z.reads) gap2 ?_ : _)
    refine A.a_off x hx ?_
    exact fun hn => ev_not.mp ho (z.toPlate.here_ev z.spot (Imprint.chord hl)
      thin (by norm_num [Check.thin]) hn)
  · refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ev_imp.mpr fun ho => ?_
    obtain ⟨t,x,p,z,hx⟩ := m.print.back_collar hy
    refine (price_out ((m.leg p hl i).reads z.reads) gap2 ?_ : _)
    refine A.leg_off x hx ?_
    exact fun hn => ev_not.mp ho (p.here_ev z (Imprint.chord hl)
      thin (by norm_num [Check.thin]) hn)
  · refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ev_imp.mpr fun ho => ?_
    obtain ⟨t,x,p,z,hx⟩ := m.print.back_collar hy
    refine (price_out ((m.mixed p hl).reads z.reads) gap3 ?_ : _)
    refine A.mixed_off x hx ?_
    exact fun hn => ev_not.mp ho (p.here_ev z (Imprint.chord hl)
      thin (by norm_num [Check.thin]) hn)

theorem saveWave [Drums.FrameTheory] (hl : LabelPair l l')
    (A : Check.Wave true s e w c r k l) :
    Ev ((Press.mk D (freqR r) k u v a).Wave l') := by
  obtain ⟨_,_,_,_,_,_,gap2,gap3,_⟩ := prices m.pos m.height
  ev_ctor
  · exact ev_fin.mpr fun i => saveLeg m h he g hl (A.leg i)
  · refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨t,x,p,z,hx⟩ := m.print.back_wall hy
    have hp := wall_rad hx
    have hr := h.blank_wall hx
    refine (price_out (m.collapse p z hp hr hl) gap2 ?_ : _)
    exact A.collapse x hx
  · refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨t,x,p,z,hx⟩ := m.print.back_collar hy
    have hp := h.rad_pos (h.halo hx)
    have hr := h.blank_halo hx
    refine (price_out (m.waveMixed p z hp hr (g.fabric x hx) hl) gap3 ?_ : _)
    exact A.mixed x hx

end

/-! ## Reading the tests -/

section
variable (m : Imprint D 1 k s u c a w v)
  (h : SetUp s u 1 e) (he : iris 1 < e)
  (g : Shield false s 1 e w)
  {l : Label K} {l' : Hy (Label ℝ)} {i : Bool}
include m h he g

theorem loadPen
    (A : Ev ((Press.mk D (freqR 1) k u v a).pen)) :
    ScoreP s.toBooth s.g s.pen e
      (Price (Check.penPrice false 1 k)) (Price (Check.penPrice false 1 k)) := by
  constructor
  · intro i x hx
    obtain ⟨y,hz,hy⟩ := h.lens.lift_dom he hx
    have z := Spot.zero hz
    have p := m.print.plate
    refine at_one ((p.sendSpot i z).radius.sub z.radius) ?_
    filter_upwards [A,hy] with _ T B using T.p_rad i y B
  · intro i x hx
    obtain ⟨y,hz,hy⟩ := h.lens.lift_dom he hx
    have z := Spot.zero hz
    have p := m.print.plate
    refine at_one ((p.recvSpot i z).radius.sub z.radius) ?_
    filter_upwards [A,hy] with _ T B using T.q_rad i y B
  · intro i x hx
    obtain ⟨y,hz,hy⟩ := h.lens.lift_dom he hx
    have z := Spot.zero hz
    have p := m.print.plate
    refine at_one (p.pq i z) ?_
    filter_upwards [A,hy] with _ T B using T.pq i y B
  · intro i x hx
    obtain ⟨y,hz,hy⟩ := h.lens.lift_dom he hx
    have z := Spot.zero hz
    have p := m.print.plate
    refine at_one (p.qp i z) ?_
    filter_upwards [A,hy] with _ T B using T.qp i y B
  · intro i x hx
    have hw : z x = 0 := sub_eq_zero.mpr hx.symm
    obtain ⟨y,hz,hy'⟩ := lift_wall hw
    have hy : Ev (Ax.srad y = Real.pi/2) := hy'.mono fun g => (sub_eq_zero.mp g).symm
    have z := Spot.zero hz
    have p := m.print.plate
    have hp := wall_rad hw
    refine at_one (p.wallDiff i z hp) ?_
    filter_upwards [A,hy] with _ T B using T.wall i y B
  · intro i x hx ho
    obtain ⟨y,hz,hy⟩ := h.lens.lift_dom he hx
    have z := Spot.zero hz
    have p := m.print.plate
    have hp := h.rad_pos hx
    have hd := g.det x hx
    have hw := p.close_ev z h.lens.retreat he ho
    refine at_one ((p.defect i hp hd (g.radius x hx i)).reads z.reads) ?_
    filter_upwards [A,hy,hw] with _ T B C using T.null i y B C

theorem loadCoarse
    (A : Ev ((Press.mk D (freqR 1) k u v a).Residual)) :
    Check.Coarse false s e 1 k := by
  constructor
  · intro x hx
    obtain ⟨y,hz,hy⟩ := h.lens.lift_lane he hx
    have z := Spot.zero hz
    have p := m.print.plate
    have hp := h.rad_pos (h.lane hx)
    have hd := g.det x (h.lane hx)
    refine at_one (p.ein z hp hd) ?_
    filter_upwards [A,hy] with _ T B using T.ein y B
  · intro x hx
    obtain ⟨y,hz,hy⟩ := h.lens.lift_rink h.iris_lower he hx
    have z := m.print.shot hz
    refine at_one (z.opt (g.clear x hx).toRegular) ?_
    filter_upwards [A,hy] with _ T B using T.opt y B
  · intro x hx
    obtain ⟨y,hz,hy⟩ := lift_wall hx
    have z := Spot.zero hz
    have p := m.print.plate
    have hp := wall_rad hx
    refine at_one (p.rim z hp) ?_
    filter_upwards [A,hy] with _ T B using T.rim y B

theorem loadMean [Drums.FrameTheory]
    (A : Ev ((Press.mk D (freqR 1) k u v a).Mean)) :
    Check.Mean false s e w c 1 k := by
  constructor
  · intro x hx
    obtain ⟨y,hz,hy⟩ := h.lens.lift_lane he hx
    have z := Spot.zero hz
    have p := m.print.plate
    have hp := h.rad_pos (h.lane hx)
    have hd := g.det x (h.lane hx)
    refine at_one (m.einMean p z hp hd) ?_
    filter_upwards [A,hy] with _ T B using T.ein y B
  · intro x hx
    obtain ⟨y,hz,hy⟩ := h.lens.lift_rink h.iris_lower he hx
    have z := m.print.shot hz
    refine at_one (m.optMean z (g.clear x hx)) ?_
    filter_upwards [A,hy] with _ T B using T.opt y B
  · intro x hx
    obtain ⟨y,hz,hy⟩ := lift_collar hx
    have z := Spot.zero hz
    have p := m.print.plate
    have hp := h.rad_pos (h.halo hx)
    refine at_one (m.fitMean p z hp) ?_
    filter_upwards [A,hy] with _ T B using T.fit y B
  · intro x hx
    obtain ⟨y,hz,hy⟩ := lift_collar hx
    have z := Spot.zero hz
    have p := m.print.plate
    have hp := h.rad_pos (h.halo hx)
    have hr := h.blank_halo hx
    refine at_one (m.waveMean p z hp hr (g.fabric x hx)) ?_
    filter_upwards [A,hy] with _ T B using T.wave y B
  · intro x hx
    obtain ⟨y,hz,hy⟩ := lift_wall hx
    have z := Spot.zero hz
    have p := m.print.plate
    have hp := wall_rad hx
    have hr := h.blank_wall hx
    refine at_one (m.collapseMean p z hp hr) ?_
    filter_upwards [A,hy] with _ T B using T.collapse y B

theorem loadLeg [Drums.FrameTheory] (hl : LabelPair l l')
    (A : Ev ((Press.mk D (freqR 1) k u v a).Leg l' i)) :
    Check.Leg false s e w c 1 k l i := by
  constructor
  · intro x hx ho
    obtain ⟨y,hz,hy,hx'⟩ := h.lift_union he hx
    have z := Spot.zero hz
    have p := m.print.plate
    have hd := g.det x hx'
    have hw := p.here_ev z (Imprint.chord hl) wide (by norm_num [Check.wide]) ho
    refine at_one ((m.phaseError p hl i hd).reads z.reads) ?_
    filter_upwards [A,hy,hw] with _ T B C using T.phase y B C
  · intro x hx ho
    obtain ⟨y,hz,hy⟩ := lift_wall hx
    have z := Spot.zero hz
    have p := m.print.plate
    have hp := wall_rad hx
    have hw := p.here_ev z (Imprint.chord hl) wide (by norm_num [Check.wide]) ho
    refine at_one ((((m.phaseFocus p hl).apply i).sub (m.wallPhase p hl hp)).reads z.reads) ?_
    filter_upwards [A,hy,hw] with _ T B C using T.wall y B C
  · intro x hx
    obtain ⟨y,hz,hy⟩ := h.lens.lift_lane he hx
    have z := Spot.zero hz
    have p := m.print.plate
    have hp := h.rad_pos (h.lane hx)
    have hd := g.det x (h.lane hx)
    refine at_one (m.einLeg p z hp hd hl i) ?_
    filter_upwards [A,hy] with _ T B using T.ein y B
  · intro x hx ho
    obtain ⟨y,hz,hy⟩ := h.lens.lift_lane he hx
    have z := Spot.zero hz
    have p := m.print.plate
    have hw := evLE onset z.z (lt_of_lt_of_le (by norm_num [Check.onset]) ho)
    refine at_one ((m.gauge p hl i).reads z.reads) ?_
    filter_upwards [A,hy,hw] with _ T B C using T.gauge y B C
  · intro x hx
    obtain ⟨y,hz,hy⟩ := h.lens.lift_rink h.iris_lower he hx
    have z := m.print.shot hz
    refine at_one (m.optLeg z (g.clear x hx) hl i) ?_
    filter_upwards [A,hy] with _ T B using T.opt y B
  · intro x hx
    obtain ⟨y,hz,hy⟩ := lift_collar hx
    have z := Spot.zero hz
    have p := m.print.plate
    have hp := h.rad_pos (h.halo hx)
    refine at_one (m.fitLeg p z hp hl i) ?_
    filter_upwards [A,hy] with _ T B using T.fit y B
  · intro x hx
    obtain ⟨y,hz,hy⟩ := lift_collar hx
    have z := Spot.zero hz
    have p := m.print.plate
    have hp := h.rad_pos (h.halo hx)
    have hr := h.blank_halo hx
    refine at_one (m.waveLeg p z hp hr (g.fabric x hx) hl i) ?_
    filter_upwards [A,hy] with _ T B using T.wave y B
  · intro x hx ho
    obtain ⟨y,hz,hy⟩ := h.lens.lift_lane he hx
    have z := Spot.zero hz
    have p := m.print.plate
    have hw : Ev (¬ hereR u l' i Press.thin y) :=
      ev_not.mpr fun hn => ho (p.here_back z (Imprint.chord hl)
        thin (by norm_num [Check.thin]) hn)
    refine at_one ((m.dg p hl i).reads z.reads) ?_
    filter_upwards [A,hy,hw] with _ T B C using T.g_off y B C
  · intro x hx ho
    obtain ⟨y,hz,hy⟩ := h.lens.lift_rink h.iris_lower he hx
    have z := m.print.shot hz
    have hw : Ev (¬ hereR u l' i Press.thin (u.seatR y)) :=
      ev_not.mpr fun hn => ho (z.toPlate.here_back z.spot (Imprint.chord hl)
        thin (by norm_num [Check.thin]) hn)
    refine at_one ((m.da z.toStrip hl i).reads z.reads) ?_
    filter_upwards [A,hy,hw] with _ T B C using T.a_off y B C
  · intro x hx ho
    obtain ⟨y,hz,hy⟩ := lift_collar hx
    have z := Spot.zero hz
    have p := m.print.plate
    have hw : Ev (¬ hereR u l' i Press.thin y) :=
      ev_not.mpr fun hn => ho (p.here_back z (Imprint.chord hl)
        thin (by norm_num [Check.thin]) hn)
    refine at_one ((m.leg p hl i).reads z.reads) ?_
    filter_upwards [A,hy,hw] with _ T B C using T.leg_off y B C
  · intro x hx ho
    obtain ⟨y,hz,hy⟩ := lift_collar hx
    have z := Spot.zero hz
    have p := m.print.plate
    have hw : Ev (¬ hereR u l' i Press.thin y) :=
      ev_not.mpr fun hn => ho (p.here_back z (Imprint.chord hl)
        thin (by norm_num [Check.thin]) hn)
    refine at_one ((m.mixed p hl).reads z.reads) ?_
    filter_upwards [A,hy,hw] with _ T B C using T.mixed_off y B C

theorem loadWave [Drums.FrameTheory] (hl : LabelPair l l')
    (A : Ev ((Press.mk D (freqR 1) k u v a).Wave l')) :
    Check.Wave false s e w c 1 k l := by
  constructor
  · exact fun i => loadLeg m h he g hl (A.mono (·.leg i))
  · intro x hx
    obtain ⟨y,hz,hy⟩ := lift_wall hx
    have z := Spot.zero hz
    have p := m.print.plate
    have hp := wall_rad hx
    have hr := h.blank_wall hx
    refine at_one (m.collapse p z hp hr hl) ?_
    filter_upwards [A,hy] with _ T B using T.collapse y B
  · intro x hx
    obtain ⟨y,hz,hy⟩ := lift_collar hx
    have z := Spot.zero hz
    have p := m.print.plate
    have hp := h.rad_pos (h.halo hx)
    have hr := h.blank_halo hx
    refine at_one (m.waveMixed p z hp hr (g.fabric x hx) hl) ?_
    filter_upwards [A,hy] with _ T B using T.mixed y B

end

end

section
open ZoomCalc Ultra
open scoped FastInstances Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

/-! ## Transfer and conclusion -/

theorem law_pass [TransferTheory] [FilterTheory] [Drums.FrameTheory]
    {D : Catalyst.Renderer} (correct : D.Correct) :
    Law (pass D) := by
  constructor
  · intro _ s u c raw e w r k hr hk room print fits stock hlo he out
    have h : SetUp s u r e :=
      ⟨⟨print.good,(by norm_num : (-1:K) ≤ -1/4).trans hlo,
        he.le.trans ((iris_bounds hr).2.le.trans (by norm_num))⟩,print,hr,room⟩
    have d := correct hr stock fits print.dial.beats (print.dial.raw.mono (·.beats_int))
    obtain ⟨v,m⟩ := save_reel hr hk print d out.tests.bounds
    have g := shield_true h out.guard
    refine ev_exists.mpr ⟨v,?_⟩
    ev_ctor
    · exact m.stock
    · exact save_guard m h he out.guard
    · exact savePen m h he g out.tests.pen
    · exact saveCoarse m h he g out.tests.coarse
    · exact saveMean m h he g out.tests.mean
    · refine ev_forall.mpr fun l' => ev_imp.mpr fun hl => ?_
      obtain ⟨l,hp⟩ := d.sound hl
      exact saveWave m h he g hp (out.tests.waves l hp.mem)
  · intro _ s c raw hk good he fits stock ok
    have h : SetUp s.seed s.raw 1 s.e :=
      ⟨⟨good.ticks,(neg_nonpos.mpr zero_le_one).trans good.e_mem.1,
        good.e_mem.2.trans (by norm_num)⟩,⟨good.traces,good.ticks⟩,one_pos,
        good.frugal.halo.mono (by rarith)⟩
    have he' : iris 1 < s.e := he.symm ▸ entering_gt
    obtain ⟨v,hv⟩ := ev_exists.mp ok
    have d := correct one_pos stock fits h.print.dial.beats (h.print.dial.raw.mono (·.beats_int))
    obtain ⟨w,m,b⟩ := load_reel hk h.print d (hv.mono (·.stock))
    have g := shield_false m h he' (hv.mono (·.guard))
    refine ⟨w,b,
      loadPen m h he' g (hv.mono (·.pen)),
      loadCoarse m h he' g (hv.mono (·.residual)),
      loadMean m h he' g (hv.mono (·.mean)), ?_⟩
    intro l hl
    obtain ⟨l',hp⟩ := lift_label d hl
    exact loadWave m h he' g hp ((hv.and hp.valid).mono fun p => p.1.waves l' p.2)
  · intro _ _ _ _ _ _ _ p q _ hf hp hk ok
    exact exit_pass p q hf hp hk ok

theorem provideArchiveTheory [TransferTheory] [FilterTheory]
    [Drums.FrameTheory] [Catalyst.CodecTheory] : ArchiveTheory := by
  obtain ⟨D,h⟩ := Catalyst.CodecTheory.renderer
  exact ⟨iterate (law_pass h)⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Archive.provideArchiveTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Archive
