module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedImplicit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Crystal.Pane

/-!
# Straightening the bare chime

See ADS `roptic`. Even before making the grazing-angle move, the
background transport has coefficients depending on time. Here we
conjugate it to constant rates by a change in the slow variables of the
chime rectangle (`sigma`). We do **not** move the fast angle. We also
parametrize transport by that angle. This is important for flow stability
in the probe schedule, and will be used in the Fourier solve.

* Time mean rates `F`, `G`.
* `sigma` and its inverse.
* Combined conjugacy with the move; transfer of solutions of the
  inhomogeneous transport equation, modulo its toric defect.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Crystal

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Set

variable [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables]
variable [Zoom] (a : Wave)

/-! ## Time arithmetic -/

abbrev pin (x : Label K) (t : K) : Label K := (x.c,x.v,(0,0),t)
abbrev field : Set (Label K) := slab a.ridge

theorem rect : Pane a.chime a.ridge a.grid := ⟨rfl,rfl⟩

/-- Cheap tests: ignore angles; fast-angle control alone would be
too expensive to control the conjugacy. -/
def listener : Board :=
  { a.chime with
    probe := fun x =>
      Tremor a.mist (fun t => (x t).c) ∧
      Tremor a.mist (fun t => (x t).v) ∧
      Tremor a.crystalTime (fun t => (x t).t) }

structure Tariff : Prop where
  j : 0 ≤ a.j
  cheap : a.j ≤ a.mist
  q : 0 ≤ a.baseCost
  gap : a.w 39 + a.j + a.mist ≤ a.w 40
  spare : 10 * a.mist ≤ a.w 39
  buffer : Buffered a.mist (field a)
  τpos : 0 < a.τ
  period : ∃ l, 0 ≤ l ∧ l ≤ a.j ∧ ExactPrice (-(a.baseCost+l)) a.τ
  chime : a.chime.Open (a.w 40)

namespace Tariff
variable {a} (h : Tariff a)
include h

theorem tj : a.crystalTime ≤ a.j := sub_le_self _ h.q

theorem met : a.mist ≤ a.w 40 := by
  linarith only [h.gap,h.spare,h.j,h.cheap]

theorem save : a.j ≤ a.w 39 :=
  h.cheap.trans (by linarith only [h.spare,h.j,h.cheap])

theorem accept {x} (hx : a.chime.Trial x) : (listener a).Trial x :=
  have p := (rect a).pass hx
  ⟨hx.arc,hx.maps,p.c.mono h.met,p.v.mono h.met,p.t⟩

theorem wage {g : Note} (hg : Wage (listener a) g) : Wage a.chime g :=
  ⟨hg.lifts,fun hx => hg.arc (h.accept hx),fun hxy => hg.eq ⟨hxy.left,hxy.right,hxy.rel⟩⟩

theorem hol {g : Note} (hg : Wage (listener a) g) {x} (hx : x ∈ field a) :
    Hol g (disc a.mist x) := by
  intro z hz hm
  have high {t} (ht : t ∈ delta) := mem_disc.mp ((disc_eq (hm zero_mem_delta)).symm ▸ hm ht :
    z t ∈ disc a.mist (z 0))
  exact hg.arc ⟨hz,fun _ ht => h.buffer hx (hm ht),
    ⟨hz.fst,fun _ ht => (high ht).fst⟩,
    ⟨hz.snd.fst,fun _ ht => (high ht).snd.fst⟩,
    ⟨hz.snd.snd.snd,fun _ ht => (high ht).snd.snd.snd.mono (h.tj.trans h.cheap)⟩⟩

/-- Through chime probes, variation of any cheap field at fixed
time and fixed angles. -/
theorem variation [ArcTheory] {g : Note} (hg : Wage (listener a) g)
    (hp : ∀ y ∈ field a, Price (-a.j) (g y)) {x} (hx : a.chime.Trial x) (t)
    {s} (hs : s ∈ delta) :
    High (a.w 39) (g (pin (x s) t) - g (pin (x 0) t)) := by
  have p := (rect a).pass hx
  have d : High (a.w 40) (pin (x s) t - pin (x 0) t) :=
    .pair (p.c.high _ hs) (.pair (p.v.high _ hs) (.pair
      (by rw [sub_self]; exact .zero) (by rw [sub_self]; exact .zero)))
  have m : pin (x 0) t ∈ field a := hx.maps zero_mem_delta
  exact ((h.hol hg m).high_sub_disc (fun _ hy => hp _ (h.buffer m hy))
    (mem_disc.mpr (d.mono h.met)) mem_disc_self d).mono
      (by linarith only [h.gap])

end Tariff

def row (g : Note) (x : Label K) (t : K) : K := g (pin x t)
def mean (g : Note) : Note := fun x => avg a.τ (row g x)
def wave (g : Note) : Note := fun x => lilt a.τ (row g x) x.t

structure Melody (g : Note) : Prop where
  wage : Wage (listener a) g
  toric : ∀ x ∈ field a, g.toric x
  price : ∀ x ∈ field a, Price 0 (g x)
  slow : ∀ x ∈ field a, ∀ t, Price a.baseCost (row g x t - g x)

variable {a}

omit [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables] in
theorem liftPin {A B : Type} [Reps A B] {x : A → Label K} {t : A → K} {s}
    (hx : LiftsOn x s) (ht : LiftsOn t s) :
    LiftsOn (fun z => pin (x z) (t z)) s :=
  hx.fst.pair (hx.snd.fst.pair (.pair (.const _) ht))

theorem turn_cv {x y} (h : a.Turn (y-x)) : y.c = x.c ∧ y.v = x.v :=
  ⟨sub_eq_zero.mp h.c,sub_eq_zero.mp h.v⟩

theorem row_turn {x y} (h : a.Turn (y-x)) (g : Note) : row g y = row g x := by
  obtain ⟨hc,hv⟩ := turn_cv h
  funext
  simp only [row,pin,hc,hv]

namespace Melody
variable {g} (m : Melody a g)
include m

theorem line {x} (hx : x ∈ field a) : Lifts (row g x) :=
  m.wage.lifts.comp (liftPin (.const _) .id) fun _ _ => hx

theorem joint : LiftsOn (fun z : Label K × K => row g z.1 z.2) (field a ×ˢ univ) :=
  m.wage.lifts.comp (liftPin LiftsOn.id.fst LiftsOn.id.snd) fun _ h => h.1

theorem arc {x} (hx : (listener a).Trial x) {z} (hz : Tremor a.crystalTime z) :
    Arc (fun t => row g (x t) (z t)) :=
  m.wage.arc ⟨hx.arc.fst.pair (hx.arc.snd.fst.pair (.pair (.const _) hz.arc)),
    fun _ ht => hx.maps ht,hx.probe.1,hx.probe.2.1,hz⟩

theorem per (h : Tariff a) {x} (hx : x ∈ field a) (t) :
    row g x (t+a.τ) = row g x t := by
  refine (m.wage.eq (a := pin x t) (b := pin x (t+a.τ)) ⟨hx,hx,?_⟩).symm
  constructor <;> simp only [pin,lab,sub_self,zero_div,add_sub_cancel_left,div_self h.τpos.ne']
  · exact .zero
  · exact .zero
  · exact .one

variable [IntegrationTheory]

theorem meanWage : Wage (listener a) (mean a g) where
  lifts := avg.lifts m.joint
  arc hx := avg.arc (fun _ ht => m.line (hx.maps ht)) (fun _ => m.arc hx (.const _))
  eq hxy := by rw [mean,mean,row_turn hxy.rel]

theorem waveWage (h : Tariff a) : Wage (listener a) (wave a g) where
  lifts := lilt.lifts m.joint LiftsOn.id.snd.snd.snd
  arc hx := lilt.arc (fun _ ht => m.line (hx.maps ht)) (fun _ => m.arc hx) hx.probe.2.2
  eq {x y} hxy := by
    have k : a.Turn (y-x) := hxy.rel
    have z : IntK ((y.t-x.t) / a.τ) := k.t
    rw [wave,wave,row_turn k,
      ← lilt.period (m.line hxy.left) (m.per h hxy.left) h.τpos z,
      mul_div_cancel₀ _ h.τpos.ne',add_sub_cancel]

variable [GenericTheory] (h : Tariff a)
include h

theorem meanPrice {x} (hx : x ∈ field a) : Price 0 (mean a g x) :=
  let ⟨_,_,_,pt⟩ := h.period
  avg.price (m.line hx) pt fun _ => m.price _ hx

theorem deltaMean {x} (hx : x ∈ field a) : Price a.baseCost (g x - mean a g x) := by
  have ⟨_,_,_,pt⟩ := h.period
  have p := avg.price ((m.line hx).sub (.const _)) pt (m.slow x hx)
  rw [avg.sub,avg.const h.τpos] at p
  rw [mean,← neg_sub]
  exact p.neg

theorem center {x} (hx : x ∈ field a) (t) :
    Price a.baseCost (row g x t - avg a.τ (row g x)) :=
  m.deltaMean h (x := pin x t) hx

theorem wavePrice {x} (hx : x ∈ field a) : Price (-a.j) (wave a g x) :=
  let ⟨l,_,le,pt⟩ := h.period
  (lilt.price' (m.line hx) (m.per h hx) h.τpos pt.price (m.center h hx) x.t).mono
    (by linarith only [le])

theorem waveStep {x} (hx : x ∈ field a) {s t} (d : High a.crystalTime (s-t)) :
    High a.j (wave a g (pin x s) - wave a g (pin x t)) := by
  change High _ (lilt a.τ (row g x) s - lilt a.τ (row g x) t)
  have l := (m.line hx).sub (.const (avg a.τ (row g x)))
  rw [lilt,lilt,← cup.add l 0 t s,add_sub_cancel_left]
  exact (cup.high_length l d (m.center h hx)).mono (sub_add_cancel ..).ge

variable [ArcTheory]

theorem meanTremor {x} (hx : a.chime.Trial x) :
    Tremor (a.w 39) (fun t => mean a g (x t)) :=
  ⟨m.meanWage.arc (h.accept hx),fun _ hs =>
    h.variation m.meanWage
      (fun _ hy => (m.meanPrice h hy).mono (neg_nonpos.mpr h.j))
      hx 0 hs⟩

theorem waveTremor {x} (hx : a.chime.Trial x) :
    Tremor a.j (fun t => wave a g (x t)) :=
  ⟨(m.waveWage h).arc (h.accept hx),fun s hs => by
    rw [← sub_add_sub_cancel _ (wave a g (pin (x 0) (x s).t))]
    exact ((h.variation (m.waveWage h) (fun _ => m.wavePrice h)
      hx (x s).t hs).mono h.save).add
      (m.waveStep h (hx.maps zero_mem_delta) (((rect a).pass hx).t.high s hs))⟩

end Melody

/-! ## The slow coordinates -/

variable [Harbor.Legacy]
variable (a)

abbrev F := mean a a.tune.ω
abbrev G := mean a a.tune.Ω

def tick : Note := fun x => (F a x)⁻¹
def yaw : Note := fun x => G a x * tick a x
def U (x : Label K) := drift 1 (yaw a x) (tick a x)

def hour : Note := fun x => wave a a.tune.ω x * tick a x
def bow : Note := fun x => wave a a.tune.Ω x - wave a a.tune.ω x * yaw a x

def sigma (x : Label K) : Label K :=
  (x.c,x.v,(x.θ,x.ψ - bow a x),x.t + hour a x)

structure Temper : Prop extends Tariff a where
  ω : Melody a a.tune.ω
  Ω : Melody a a.tune.Ω
  tempo : ∀ x ∈ field a, a.tune.ω x ∈ Icc 0.18 0.2

variable {a}

namespace Temper

-- Throughout the implementation we allow the arc and integration APIs.

set_option linter.unusedSectionVars false
variable [IntegrationTheory] [GenericTheory] [ArcTheory] (h : Temper a)
include h

theorem bar {x} (hx : x ∈ field a) : F a x ∈ Icc 0.18 0.2 :=
  avg.mem (h.ω.line hx) h.τpos (fun _ => h.tempo _ hx)

theorem bar_pos {x} (hx : x ∈ field a) : 0 < F a x :=
  (by norm_num : (0:K) < 0.18).trans_le (h.bar hx).1

omit h [IntegrationTheory] [GenericTheory] [ArcTheory] [Harbor.Legacy]
    [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables] in
theorem stamp_tempo {c : K} (hc : c ∈ Icc 0.18 0.2) : ExactPrice 0 c := by
  zprice +sign [hc.1,hc.2]

theorem pF {x} (hx : x ∈ field a) : ExactPrice 0 (F a x) := stamp_tempo (h.bar hx)

theorem tickPrice {x} (hx : x ∈ field a) : Price 0 (tick a x) :=
  (h.pF hx).inv.price.mono (neg_zero ..).ge

theorem yawPrice {x} (hx : x ∈ field a) : Price 0 (yaw a x) :=
  ((h.Ω.meanPrice h.toTariff hx).mul (h.tickPrice hx)).mono (zero_add _).ge

theorem hourPrice {x} (hx : x ∈ field a) : Price (-a.j) (hour a x) :=
  ((h.ω.wavePrice h.toTariff hx).mul (h.tickPrice hx)).mono (add_zero _).ge

theorem tickWage : Wage (listener a) (tick a) :=
  ((Wage.const 1).div h.ω.meanWage (fun _ => h.pF)).congr (fun _ _ => one_div _)

theorem yawWage : Wage (listener a) (yaw a) :=
  h.Ω.meanWage.mul h.tickWage

theorem hourWage : Wage (listener a) (hour a) :=
  (h.ω.waveWage h.toTariff).mul h.tickWage

theorem bowWage : Wage (listener a) (bow a) :=
  (h.Ω.waveWage h.toTariff).sub ((h.ω.waveWage h.toTariff).mul h.yawWage)

theorem tickTremor {x} (hx : a.chime.Trial x) :
    Tremor (a.w 39) (fun t => tick a (x t)) :=
  ⟨h.tickWage.arc (h.accept hx),fun _ hs =>
    h.variation h.tickWage (fun _ hy => (h.tickPrice hy).mono (neg_nonpos.mpr h.j)) hx 0 hs⟩

theorem yawTremor {x} (hx : a.chime.Trial x) :
    Tremor (a.w 39) (fun t => yaw a (x t)) :=
  ⟨h.yawWage.arc (h.accept hx),fun _ hs =>
    h.variation h.yawWage (fun _ hy => (h.yawPrice hy).mono (neg_nonpos.mpr h.j)) hx 0 hs⟩

private theorem wave_mul {x} (hx : a.chime.Trial x) {g : Note}
    (hg : Tremor (a.w 39) (fun t => g (x t))) (hp : ∀ y ∈ field a, Price 0 (g y)) :
    Tremor a.j (fun t => wave a a.tune.ω (x t) * g (x t)) :=
  have v := h.ω.waveTremor h.toTariff hx
  ⟨v.arc.mul hg.arc,fun t ht => by
    rw [← sub_add_sub_cancel _ (wave a a.tune.ω (x 0) * g (x t)),← sub_mul,← mul_sub]
    exact (((v.high _ ht).mul_price (hp _ (hx.maps ht))).mono (add_zero _).ge).add
      (((h.ω.wavePrice h.toTariff (hx.maps zero_mem_delta)).mul_high (hg.high _ ht)).mono
        (by linarith only [h.cheap,h.spare,h.j]))⟩

theorem hourTremor {x} (hx : a.chime.Trial x) : Tremor a.j (fun t => hour a (x t)) :=
  h.wave_mul hx (h.tickTremor hx) (fun _ => h.tickPrice)

theorem bowTremor {x} (hx : a.chime.Trial x) : Tremor a.j (fun t => bow a (x t)) :=
  (h.Ω.waveTremor h.toTariff hx).sub
    (h.wave_mul hx (h.yawTremor hx) (fun _ => h.yawPrice))

/-! ## Straightening -/

theorem sigma_shift {x y} (p : a.chime.Pair x y) :
    sigma a y - sigma a x = y - x := by
  simp only [sigma,(h.wage h.hourWage).eq p,(h.wage h.bowWage).eq p,
    lab,sub_sub_sub_cancel_right,add_sub_add_right_eq_sub]

theorem forward : a.chime.Map a.chime (sigma a) where
  lifts := .pair LiftsOn.id.fst (.pair LiftsOn.id.snd.fst
    (.pair (.pair LiftsOn.id.snd.snd.fst.fst (LiftsOn.id.snd.snd.fst.snd.sub h.bowWage.lifts))
      (LiftsOn.id.snd.snd.snd.add h.hourWage.lifts)))
  maps _ hx := hx
  trial hx :=
    have p := (rect a).pass hx
    (rect a).trial
      ⟨p.c,p.v,p.θ,p.ψ.sub (h.bowTremor hx),p.t.add ((h.hourTremor hx).mono h.tj)⟩
      (fun _ ht => hx.maps ht)
  pair p := ⟨p.left,p.right,show a.Turn _ from by rw [h.sigma_shift p];exact p.rel⟩

private theorem wave_der {g} (m : Melody a g) {x} (hx : x ∈ field a) :
    HasDifZ (fun t => wave a g (pin x t)) x.t 1 (g x - mean a g x) :=
  (lilt.dif (m.line hx) x.t).congr_value
    (congrArg (· - mean a g x) (m.toric _ hx 0 0))

abbrev rim (a : Wave) (x : Label K) (t : K) : K := t + hour a (pin x t)

private theorem scale : ∀ {x}, x ∈ field a → F a x * tick a x = 1 :=
  fun hx => mul_inv_cancel₀ (h.bar_pos hx).ne'

theorem rim_der {x} (hx : x ∈ field a) :
    HasDifZ (rim a x) x.t 1 (a.tune.ω x * tick a x) := by
  refine (HasDifZ.id.add
    ((h.wave_der h.ω hx).mul (.const (tick a x)))).congr_value ?_
  change _ + ((a.tune.ω x - F a x) * tick a x + _ * 0) = _
  rw [mul_zero,add_zero,sub_mul,h.scale hx,add_sub_cancel]

theorem bow_der {x} (hx : x ∈ field a) :
    HasDifZ (fun t => bow a (pin x t)) x.t 1
      (a.tune.Ω x - a.tune.ω x * yaw a x) := by
  have fy : F a x * yaw a x = G a x := by
    rw [yaw,mul_left_comm,h.scale hx,mul_one]
  refine ((h.wave_der h.Ω hx).sub
    ((h.wave_der h.ω hx).mul (.const (yaw a x)))).congr_value ?_
  rw [mul_zero,add_zero,sub_mul]
  change _ - (_ - F a x * yaw a x) = _
  rw [fy]
  exact sub_sub_sub_cancel_right ..

theorem sigma_der {x} (hx : x ∈ field a) :
    HasDifZ (sigma a) x (a.tune.X x) (a.tune.ω x • U a x) := by
  have X := HasDifZ.id (x := x) (v := a.tune.X x)
  have T : HasDifZ (fun y => y.t + hour a y) x (a.tune.X x) _ :=
    (h.rim_der hx).congr_line (.of_forall fun t => by
      simp only [Note.X,lab,mul_zero,add_zero,smul_eq_mul]
      rfl)
  have B : HasDifZ (bow a) x (a.tune.X x) _ :=
    (h.bow_der hx).congr_line (.of_forall fun t => by
      simp only [Note.X,lab,mul_zero,add_zero,smul_eq_mul]
      rfl)
  refine (X.fst.pair (X.snd.fst.pair
    ((X.snd.snd.fst.fst.pair (X.snd.snd.fst.snd.sub B)).pair T))).congr_value ?_
  simp only [U,drift,lab,mul_zero,mul_one,Note.X,sub_sub_cancel]

theorem sigma_fast {x} (hx : x ∈ field a) :
    HasDifZ (sigma a) x ((a.tune.ω x)⁻¹ • a.tune.X x) (U a x) :=
  ((h.sigma_der hx).dir_smul _).congr_value
    (inv_smul_smul₀ (stamp_tempo (h.tempo x hx)).ne_zero _)

/-! ## Inverting the clock -/

theorem rim_lifts {x} (hx : x ∈ field a) : Lifts (rim a x) :=
  .add .id (h.hourWage.lifts.comp (liftPin (.const _) .id) fun _ _ => hx)

theorem rim_step {x} (hx : x ∈ field a) {s t} (e : s < t) :
    t-s ≤ 2 * (rim a x t - rim a x s) := by
  obtain ⟨z,-,q⟩ := mean_valueZ (f' := fun z => a.tune.ω (pin x z) * tick a x)
    e ((h.rim_lifts hx).mono (subset_univ _)) (fun y _ => h.rim_der (x := pin x y) hx)
  rw [q,← mul_assoc]
  apply le_mul_of_one_le_left (sub_nonneg.mpr e.le)
  rw [← mul_assoc,tick,← div_eq_mul_inv]
  exact (one_le_div (h.bar_pos hx)).mpr <| (h.bar hx).2.trans <|
    le_trans (by norm_num : (0.2:K) ≤ 2 * 0.18)
      (mul_le_mul_of_nonneg_left (h.tempo (pin x z) hx).1 zero_lt_two.le)

theorem rim_lip {x} (hx : x ∈ field a) (s t) :
    |s-t| ≤ |2 * (rim a x s - rim a x t)| := by
  rcases lt_trichotomy t s with e|rfl|e
  · rw [abs_of_pos (sub_pos.mpr e)]
    exact (h.rim_step hx e).trans (le_abs_self _)
  · rw [sub_self,abs_zero];exact abs_nonneg _
  · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr e),← abs_neg,← mul_neg,neg_sub]
    exact (h.rim_step hx e).trans (le_abs_self _)

theorem rim_inj {x} (hx : x ∈ field a) : Function.Injective (rim a x) := by
  intro s t e
  simpa only [e,sub_self,mul_zero,abs_zero,abs_nonpos_iff,sub_eq_zero] using h.rim_lip hx s t

abbrev cap (a : Wave) := mon (-a.j-1)

theorem rim_root {x} (hx : x ∈ field a) :
    ∃ t ∈ Icc (x.t - cap a) (x.t + cap a), rim a x t = x.t := by
  have pos : 0 < cap a := mon_pos _
  have e : x.t-cap a ≤ x.t+cap a :=
    (sub_le_self _ pos.le).trans (le_add_of_nonneg_right pos.le)
  rw [← uIcc_of_le e]
  have st (t) := ((h.hourPrice (x := pin x t) hx).high
    (sub_lt_self _ zero_lt_one)).abs_lt (ExactPrice.mon _).low
  apply intermediate_valueZ ((h.rim_lifts hx).mono (subset_univ _))
  simp only [abs_of_pos (mon_pos _),abs_lt] at st
  exact mem_uIcc_of_le
    (by
      rw [rim,sub_add_eq_add_sub,sub_le_iff_le_add]
      exact add_le_add_right (st _).2.le _) (by
      rw [rim,add_assoc]
      exact le_add_of_nonneg_right (neg_le_iff_add_nonneg'.mp (st _).1.le))

/-- Original time from new coordinates. -/
def past (a : Wave) (x : Label K) := Function.invFun (rim a x) x.t

theorem now {x} (hx : x ∈ field a) : rim a x (past a x) = x.t :=
  let ⟨_,_,e⟩ := h.rim_root hx
  Function.invFun_eq ⟨_,e⟩

theorem past_lifts : LiftsOn (past a) (field a) := by
  -- A maximum representation exploits the global lower speed.
  let I := Icc (-cap a) (cap a)
  have ci : CompactZ I := by
    have z := (boxZ (-cap a) (cap a)).compact_set
    rw [boxZ_set_k,uIcc_of_le (neg_le_self (mon_pos _).le)] at z
    exact z
  let r (x : Label K) (u : K) := (u+x.t) - |2 * (rim a x (u+x.t) - x.t)|
  refine LiftsOn.maxOn (f := r) ?_ ci (fun x hx => ?_)
  · have v : LiftsOn (fun z : Label K × K => z.1.t) (field a ×ˢ I) :=
      LiftsOn.id.fst.snd.snd.snd
    have l := LiftsOn.id.snd.add v
    exact l.sub ((LiftsOn.const _).mul
      ((l.add (h.hourWage.lifts.comp (liftPin LiftsOn.id.fst l) (fun _ hz => hz.1))).sub v)).abs
  · obtain ⟨t,⟨lt,gt⟩,e⟩ := h.rim_root hx
    have pt := h.rim_inj hx ((h.now hx).trans e.symm)
    rw [pt]
    refine ⟨⟨t-x.t,⟨?_,sub_le_iff_le_add'.mpr gt⟩,?_⟩,?_⟩
    · rw [neg_le,neg_sub,sub_le_comm]
      exact lt
    · simp only [r,sub_add_cancel,e,sub_self,mul_zero,abs_zero,sub_zero]
    · rintro _ ⟨u,-,rfl⟩
      apply sub_le_comm.mp
      exact (le_abs_self _).trans (by simpa only [e] using h.rim_lip hx (u+x.t) t)

theorem rim_wave {x} (hx : x ∈ field a) {s t} (d : High a.crystalTime (s-t)) :
    High a.crystalTime (rim a x s - rim a x t) := by
  rw [rim,rim,add_sub_add_comm]
  refine d.add ?_
  change High _ (_ * tick a x - _ * tick a x)
  rw [← sub_mul]
  exact ((h.ω.waveStep h.toTariff hx d).mul_price (h.tickPrice hx)).mono
    (h.tj.trans (add_zero _).ge)

theorem pin_trial {x} (hx : a.chime.Trial x)
    {z} (hz : Tremor a.crystalTime z) : a.chime.Trial (fun t => pin (x t) (z t)) :=
  have p := (rect a).pass hx
  (rect a).trial ⟨p.c,p.v,.const _,.const _,hz⟩ (fun _ ht => hx.maps ht)

private theorem residual_inv {x} (hx : x ∈ field a) {t p}
    (hp : Price p (rim a x t - x.t)) :
    Price p (past a x - t) := by
  have hp' : Price p (rim a x (past a x) - rim a x t) := by
    rw [h.now hx,← neg_sub]; exact hp.neg
  have b : Price 0 (2 : K) := by zprice []
  exact ((b.mul hp').of_abs_le (h.rim_lip hx _ _)).mono (zero_add _).ge

theorem pastTremor {x} (hx : a.chime.Trial x) :
    Tremor a.crystalTime (fun s => past a (x s)) := by
  let t := past a (x 0)
  have c := (rect a).pass hx
  have rt : Tremor a.crystalTime (fun s => rim a (x s) t - (x s).t) :=
    ((Tremor.const t).add
      ((h.hourTremor (h.pin_trial hx (.const t))).mono h.tj)).sub c.t
  have hi {s} (hs : s ∈ delta) : High a.crystalTime (rim a (x s) t - (x s).t) := by
    have z := rt.high s hs
    rw [h.now (hx.maps zero_mem_delta),sub_self,sub_zero] at z
    exact z
  refine ⟨?_,fun _ hs =>
    let ⟨_,hlt,hp⟩ := hi hs
    ⟨_,hlt,h.residual_inv (hx.maps hs) hp⟩⟩
  exact arc_implicit a.crystalTime a.crystalTime
    (fun s z => rim a (x s) z - (x s).t) (.const t) mem_disc_self
    (fun _ hs => sub_eq_zero.mpr (h.now (hx.maps hs)))
    (fun _ hy hd =>
      have pin := h.pin_trial hx ⟨hy,fun _ hs => mem_disc.mp
        ((disc_eq (hd _ zero_mem_delta)).symm ▸ hd _ hs)⟩
      (hy.add (h.hourTremor pin).arc).sub c.t.arc)
    (fun s hs _ hz => by
      rw [← sub_add_sub_cancel _ (rim a (x s) t)]
      exact ((h.rim_wave (hx.maps hs) (mem_disc.mp hz)).add (hi hs)).price)
    (fun _ hs _ _ _ _ => h.residual_inv (hx.maps hs))

def back (a : Wave) (x : Label K) : Label K :=
  (x.c,x.v,(x.θ,x.ψ + bow a (pin x (past a x))),past a x)

theorem right {x} (hx : x ∈ field a) : sigma a (back a x) = x :=
  extL rfl rfl rfl (add_sub_cancel_right ..) (h.now hx)

theorem then_now {x} (hx : x ∈ field a) : past a (sigma a x) = x.t :=
  h.rim_inj (x := sigma a x) hx (h.now hx)

theorem left {x} (hx : x ∈ field a) : back a (sigma a x) = x := by
  rw [back,h.then_now hx]
  exact extL rfl rfl rfl (sub_add_cancel ..) rfl

theorem backMap_lifts : LiftsOn (back a) (field a) :=
  .pair LiftsOn.id.fst (.pair LiftsOn.id.snd.fst
    (.pair (.pair LiftsOn.id.snd.snd.fst.fst
      (LiftsOn.id.snd.snd.fst.snd.add
        (h.bowWage.lifts.comp (liftPin .id h.past_lifts) (fun _ hx => hx))))
      h.past_lifts))

theorem backMap_trial {x} (hx : a.chime.Trial x) : a.chime.Trial (fun s => back a (x s)) :=
  have p := (rect a).pass hx
  have hp := h.pastTremor hx
  (rect a).trial
    ⟨p.c,p.v,p.θ,p.ψ.add (h.bowTremor (h.pin_trial hx hp)),hp⟩ (fun _ hs => hx.maps hs)

end Temper

section Transport

-- Common background hypotheses, including the arc and integration APIs.

set_option linter.unusedSectionVars false

theorem turn_pair {x k} (hx : x ∈ field a) (hk : a.Turn k) :
    a.chime.Pair x (x+k) :=
  ⟨hx,(rect a).swap hx (by change x.c+k.c=_;rw [hk.c,add_zero]),
    show a.Turn _ from by rw [add_sub_cancel_left];exact hk⟩

variable [IntegrationTheory] [GenericTheory] [ArcTheory]

namespace Temper
variable (h : Temper a)
include h

theorem back_shift {x y} (p : a.chime.Pair x y) :
    back a y - back a x = y - x := by
  have q := turn_pair (x := back a x) p.left p.rel
  have z := h.sigma_shift q
  rw [h.right p.left,add_sub_cancel_left] at z
  rw [← sub_left_inj.mp z,h.left q.right,add_sub_cancel_left]
  exact z.symm

theorem backward : a.chime.Map a.chime (back a) :=
  ⟨h.backMap_lifts,fun _ hx => hx,h.backMap_trial,
   fun p => ⟨p.left,p.right,show a.Turn _ from by rw [h.back_shift p];exact p.rel⟩⟩

end Temper

/-! ## Combined conjugacy -/

open Temper (back)

structure StageOK (m : a.Move) : Prop where
  bare : Temper a
  move : m.Correct

def arch (m : a.Move) := fun x => m.forward (back a x)
def rev (m : a.Move) := fun x => sigma a (m.reverse x)
def rate (m : a.Move) : Note := fun x => m.rate (back a x)

private theorem map_comp {P Q R : Board} {u v} (hu : P.Map Q u) (hv : Q.Map R v) :
    P.Map R (fun x => v (u x)) :=
  ⟨hv.lifts.comp hu.lifts hu.maps,hv.maps.comp hu.maps,
    fun h => hv.trial (hu.trial h),fun h => hv.pair (hu.pair h)⟩

namespace StageOK
variable {m : a.Move} (s : StageOK m)
include s

theorem forth : a.chime.Map m.schedule (arch m) :=
  map_comp (u := back a) s.bare.backward s.move.forth

theorem revMap : m.schedule.Map a.chime (rev m) :=
  map_comp (u := m.reverse) s.move.back s.bare.forward

theorem left {x} (hx : x ∈ field a) : rev m (arch m x) = x := by
  rw [arch,rev,s.move.left _ (s.bare.backward.maps hx),s.bare.right hx]

theorem right {x} (hx : x ∈ field a) : arch m (rev m x) = x := by
  rw [arch,rev,s.bare.left (s.move.back.maps hx),s.move.right x hx]

theorem cv {x} (hx : x ∈ field a) :
    (arch m x).c = x.c ∧ (arch m x).v = x.v :=
  s.move.cv (back a x) hx

theorem revC {x} (hx : x ∈ field a) : (rev m x).c = x.c :=
  (s.cv (s.revMap.maps hx)).1.symm.trans (congrArg Label.c (s.right hx))

theorem shift {x y} (p : a.chime.Pair x y) : arch m y - arch m x = y - x := by
  have e : back a x + (y-x) = back a y := by
    rw [← s.bare.back_shift p,add_sub_cancel]
  rw [arch,arch,← e,s.move.turn (back a x) p.left _ p.rel,add_sub_cancel_left]

theorem rateWage : Wage a.chime (rate m) :=
  s.move.rateWage.pull s.bare.backward

theorem range {x} (hx : x ∈ field a) : rate m x ∈ Icc 1 12 :=
  Icc_subset_Icc_left (by norm_num : (1:K) ≤ 3) (s.move.speed (back a x) hx)

theorem time {x} (hx : x ∈ field a) :
    Price (-a.j) ((arch m x).t - x.t) := by
  have eq := congrArg Label.t (s.bare.right hx)
  change (back a x).t + hour a (back a x) = x.t at eq
  rw [arch,← eq,← sub_sub]
  exact ((s.move.delta (back a x) hx).mono (neg_nonpos.mpr s.bare.j)).sub
    (s.bare.hourPrice (x := back a x) hx)

private theorem arch_dif_aux {x} (hx : x ∈ field a) :
    difZ (arch m) (sigma a x) (U a x) =
      m.rate x • a.tune.X (m.forward x) := by
  have y : sigma a x ∈ field a := s.bare.forward.maps hx
  have ha : HolAt (arch m) (sigma a x) :=
    ⟨_,fun _ hz hd => (s.forth.trial (s.bare.chime.tiny y hz hd)).arc⟩
  have d := (s.bare.sigma_fast hx).comp ha
  rw [← s.move.jac x hx]
  refine ((d.congr_line ?_).difZ).symm
  exact .of_forall fun t => by
    have e : x + t • ((a.tune.ω x)⁻¹ • a.tune.X x) ∈ field a :=
      (rect a).swap hx (by simp only [Note.X,lab,mul_zero,add_zero])
    rw [arch,s.bare.left e]

theorem arch_dif {x} (hx : x ∈ field a) :
    HasDifZ (arch m) x (U a x) (rate m x • a.tune.X (arch m x)) := by
  have ha : HolAt (arch m) x :=
    ⟨_,fun _ hz hd => (s.forth.trial (s.bare.chime.tiny hx hz hd)).arc⟩
  refine (ha.hasDifZ _).congr_value ?_
  have d := s.arch_dif_aux (x := back a x) hx
  rw [s.bare.right hx] at d
  exact d

end StageOK

/-! ## Transport in straight coordinates -/

def wind (a : Wave) (s : K) (x : Label K) := x + s • U a x

theorem wind_c (s : K) (x : Label K) : (wind a s x).c = x.c := by
  simp only [wind,U,drift,lab,mul_zero,add_zero]

theorem wind_mem {x} (hx : x ∈ field a) (s) : wind a s x ∈ field a :=
  (rect a).swap hx (wind_c _ _)

theorem wind_zero (a : Wave) (x) : wind a 0 x = x := by rw [wind,zero_smul,add_zero]

theorem U_cv {x y : Label K} (c : x.c = y.c) (v : x.v = y.v) : U a x = U a y := by
  rw [U,U,yaw,yaw,tick,tick,F,G,mean,mean,mean,mean]
  have e (g) : row g x = row g y := by funext; simp only [row,pin,c,v]
  rw [e,e]

theorem wind_add (a : Wave) (s t x) :
    wind a (s+t) x = wind a s (wind a t x) := by
  have e : (wind a t x).v = x.v := by simp only [wind,U,drift,lab,mul_zero,add_zero]
  rw [wind,wind,U_cv (wind_c _ _) e,wind,add_comm s t,add_smul,add_assoc]

theorem wind_pair {x y} (p : a.chime.Pair x y) (s) : a.chime.Pair (wind a s x) (wind a s y) := by
  refine ⟨wind_mem p.left _,wind_mem p.right _,show a.Turn _ from ?_⟩
  obtain ⟨c,v⟩ := turn_cv p.rel
  rw [wind,wind,U_cv c v,add_sub_add_right_eq_sub]
  exact p.rel

namespace Temper
variable (h : Temper a)
include h

theorem wind_trial {x t} (hx : a.chime.Trial x) (ht : Price 0 t) :
    a.chime.Trial (fun s => wind a t (x s)) := by
  have v : Pass a.grid (fun s => t • U a (x s)) :=
    ⟨.const (t*0),.const (t*0),.const (t*1),
      (((h.yawTremor hx).mul ht).mono (h.save.trans (add_zero _).ge)).congr (fun _ _ => mul_comm ..),
      (((h.tickTremor hx).mul ht).mono (h.tj.trans
        (h.save.trans (add_zero _).ge))).congr (fun _ _ => mul_comm ..)⟩
  exact (rect a).trial (((rect a).pass hx).add v) (fun _ hs => wind_mem (hx.maps hs) _)

theorem wind_lifts :
    LiftsOn (fun z : K × Label K => wind a z.1 z.2) (univ ×ˢ field a) :=
  have u : LiftsOn (U a) (field a) := .pair (.const _) (.pair (.const _)
    (.pair (.pair (.const _) h.yawWage.lifts) h.tickWage.lifts))
  LiftsOn.id.snd.add (LiftsOn.id.fst.smul (u.comp LiftsOn.id.snd (fun _ h => h.2)))

end Temper

def current (m : a.Move) : Sail := fun t x => arch m (wind a t (rev m x))

namespace StageOK
variable {m : a.Move} (s : StageOK m)
include s

theorem route : Route m.schedule a.tune (fun x => rate m (rev m x)) (current m) where
  maps _ _ hx := s.forth.maps (wind_mem (s.revMap.maps hx) _)
  c hx _ := ((s.cv (wind_mem (s.revMap.maps hx) _)).1.trans (wind_c _ _)).trans (s.revC hx)
  zero hx := by rw [current,wind_zero,s.right hx]
  add hx _ _ := by
    rw [current,current,current,wind_add,s.left (wind_mem (s.revMap.maps hx) _)]
  rate := s.rateWage.pull s.revMap
  range hx := s.range (s.revMap.maps hx)
  dif hx := (hasDifZ_line_iff.mpr (s.arch_dif (s.revMap.maps hx))).congr_value (by rw [s.right hx])
  pair p _ := s.forth.pair (wind_pair (s.revMap.pair p) _)
  trial hx ht := s.forth.trial (s.bare.wind_trial (s.revMap.trial hx) ht)
  lifts := s.forth.lifts.comp
    (s.bare.wind_lifts.comp
      (.pair LiftsOn.id.fst (s.revMap.lifts.comp LiftsOn.id.snd (fun _ hz => hz.2)))
      (fun _ hz => ⟨trivial,s.revMap.maps hz.2⟩))
    (fun _ hz => wind_mem (s.revMap.maps hz.2) _)

end StageOK

/-! ## Carrying the toric defect through the conjugacy

Rectangular transport equations may be solved modulo an angle-independent
term (variables remaining: time, and the frozen parameters c and v).
The time in this term is the straightened time. Also, transfer through
the conjugacy would introduce a rate factor. We change gauge once more
to get the allowed defect, at physical time.
-/

/-- Value solvability before the conjugacy. -/
def Rectangular (a : Wave) (w : ℝ) : Prop :=
  ∀ g : Note, Wage a.chime g →
    ∃ v l : Note, Wage a.chime v ∧ Wage a.chime l ∧
    (∀ x ∈ field a, difZ v x (U a x) + l x = g x ∧ l.toric x) ∧
    (∀ p c, Slice a.chime p g c → Slice a.chime (p-w) v c ∧ Slice a.chime (p-w) l c)

def fee (a : Wave) (l : Note) (x : Label K) (t : K) :=
  F a x * l (pin x t)

def carry (m : a.Move) (l : Note) : Note :=
  fun x => cup x.t (arch m x).t (fee a l x)

namespace StageOK
variable {m : a.Move} (s : StageOK m)
include s

theorem peg (θ ψ : K) :
    m.schedule.Map a.chime (fun x => x.atAng θ ψ) where
  maps _ hx := hx
  lifts := .pair LiftsOn.id.fst (.pair LiftsOn.id.snd.fst (.pair (.const _) LiftsOn.id.snd.snd.snd))
  trial {x} hx :=
    have p := (rect a).pass (s.revMap.trial hx)
    (rect a).trial
      ⟨p.c.congr (fun _ ht => s.revC (hx.maps ht)),
        p.v.congr (y := fun t => (x t).v) (fun _ ht => let h := hx.maps ht
          (s.cv (s.revMap.maps h)).2.symm.trans (congrArg Label.v (s.right h))),
        .const _,.const _,⟨hx.arc.snd.snd.snd,s.move.time (x := x) hx⟩⟩
      (fun _ ht => hx.maps ht)
  pair {x y} p :=
    have k : a.Turn (y-x) := p.rel
    ⟨p.left,p.right,k.c,
      show IntK ((θ-θ)/circle) from by rw [sub_self,zero_div]; exact .zero,
      show IntK ((ψ-ψ)/circle) from by rw [sub_self,zero_div]; exact .zero,
      k.v,k.t⟩

theorem anchorWage {v : Note} (hv : Wage m.schedule v) :
    Wage m.schedule (fun x => v x.anchor) :=
  ((hv.pull s.move.forth).pull (s.peg (K.pi/2) 0)).congr
    (fun _ hx => congrArg v (s.move.anchor _ hx))

theorem feeWage {l} (hl : Wage a.chime l) :
    Wage m.schedule (fun x => fee a l x x.t) :=
  ((s.bare.wage s.bare.ω.meanWage).mul hl).pull (s.peg 0 0)

theorem feeLine {l} (hl : Wage a.chime l) {x} (hx : x ∈ field a) :
    Lifts (fee a l x) :=
  .mul (.const _) (hl.lifts.comp (liftPin (.const _) .id) fun _ _ => hx)

theorem feeShift {l} (hl : Wage a.chime l) {x y} (p : a.chime.Pair x y) (t) :
    fee a l y (t+(y.t-x.t)) = fee a l x t := by
  have k : a.Turn (y-x) := p.rel
  have kp : a.Turn (pin y (t+(y.t-x.t)) - pin x t) :=
    ⟨k.c,show IntK ((0-0)/circle) from by rw [sub_self,zero_div]; exact .zero,
      show IntK ((0-0)/circle) from by rw [sub_self,zero_div]; exact .zero,
      k.v,show IntK ((t+_ - t)/_) from by rw [add_sub_cancel_left]; exact k.t⟩
  exact (((s.bare.wage s.bare.ω.meanWage).mul hl).eq
    (a := pin x t) (b := pin y _) ⟨p.left,p.right,kp⟩).symm

theorem carryWage {l} (hl : Wage a.chime l) : Wage a.chime (carry m l) where
  lifts := cup.lifts LiftsOn.id.snd.snd.snd s.forth.lifts.snd.snd.snd
    (((s.bare.wage s.bare.ω.meanWage).mul hl).lifts.comp
      (liftPin LiftsOn.id.fst LiftsOn.id.snd) fun _ h => h.1)
  arc hx :=
    have hy := s.forth.trial hx
    cup.arc_move (fun _ ht => s.feeLine hl (hx.maps ht)) ((rect a).pass hx).t
      ⟨hy.arc.snd.snd.snd,s.move.time hy⟩
      (fun _ hz =>
        ((s.bare.wage s.bare.ω.meanWage).mul hl).arc (s.bare.pin_trial hx hz))
  eq {x y} p := by
    have e : (arch m y).t - (arch m x).t = y.t-x.t := congrArg Label.t (s.shift p)
    have k := cup.shift (s.feeLine hl p.right) x.t (arch m x).t (y.t-x.t)
    rw [add_sub_cancel,← e,add_sub_cancel,e] at k
    exact (cup.congr (fun t => (s.feeShift hl p t).symm)).trans k

theorem feePrice {l : Note} {p c} (hp : Slice a.chime p l c) {x} (hx : x ∈ field a)
    (hc : x.c = c) (t) : Price p (fee a l x t) :=
  ((s.bare.pF hx).price.mul (hp (pin x t) hx hc)).mono (zero_add _).ge

theorem carryPrice {l} (hl : Wage a.chime l) {p c} (hp : Slice a.chime p l c) :
    Slice a.chime (p-a.j) (carry m l) c :=
  fun _ hx hc => (cup.price (s.feeLine hl hx) (s.time hx) (s.feePrice hp hx hc)).mono
    (add_comm ..).le

omit s in
theorem fee_cv {x y : Label K} (c : y.c = x.c) (v : y.v = x.v) (l : Note) :
    fee a l y = fee a l x := by
  have r : row a.tune.ω y = row a.tune.ω x := by funext; simp only [row,pin,c,v]
  funext
  rw [fee,fee,F,mean,mean,r]
  simp only [pin,c,v]

theorem carry_der {l} (hl : Wage a.chime l) {x} (hx : x ∈ field a)
    (ht : Note.toric l x) :
    HasDifZ (carry m l) x (U a x)
      (rate m x * fee a l (arch m x) (arch m x).t - l x) := by
  obtain ⟨c,v⟩ := s.cv hx
  have k : tick a x * fee a l x x.t = l x := by
    rw [fee,tick,inv_mul_cancel_left₀ (s.bare.bar_pos hx).ne']
    exact ht 0 0
  have a' : HasDifZ Label.t x (U a x) (tick a x) :=
    (HasDifZ.id (x := x)).snd.snd.snd
  have b' : HasDifZ (fun y => (arch m y).t) x (U a x) (rate m x) :=
    ((s.arch_dif hx).snd.snd.snd).congr_value (mul_one (rate m x))
  have d := cup.endpoints (s.feeLine hl hx) a' b'
  rw [k] at d
  rw [fee_cv c v]
  exact d.congr_line (.of_forall fun t => by
    rw [carry,fee_cv (y := x+_) (x := x)]
    · exact wind_c t x
    · simp only [U,drift,lab,mul_zero,add_zero])

/-- Transfer the rectangular solve. The carrier integral replaces the
defect as described above. -/
theorem transfer {w} (hw : Rectangular a w)
    {r} (hr : Wage m.schedule r) :
    ∃ v l : Note, Wage m.schedule v ∧ Wage m.schedule l ∧
    (∀ x ∈ field a, difZ v x (a.tune.X x) + l x = r x ∧ l.toric x) ∧
    (∀ p c, Slice m.schedule p r c →
      Slice m.schedule (p-w-a.j) v c ∧ Slice m.schedule (p-w-a.j) l c) := by
  obtain ⟨v,l,hv,hl,eq,cost⟩ := hw _ (s.rateWage.mul (hr.pull s.forth))
  let v' := fun y => v (rev m y) - carry m l (rev m y)
  have hv' : Wage m.schedule v' := (hv.sub (s.carryWage hl)).pull s.revMap
  refine ⟨v',_,hv',s.feeWage hl,fun y hy => ⟨?_,fun _ _ => rfl⟩,?_⟩
  · apply eq_sub_iff_add_eq.mp
    apply s.route.along s.move.openFee hv' hy
    let x := rev m y
    have hx : x ∈ field a := s.revMap.maps hy
    have eqx : arch m x = y := s.right hy
    obtain ⟨e,t⟩ := eq x hx
    have d := hasDifZ_line_iff.mpr (((hv.holAt s.bare.chime hx).hasDifZ _).sub
      (s.carry_der hl hx t))
    rw [eq_sub_iff_add_eq.mpr e,sub_sub_sub_cancel_right,eqx,← mul_sub] at d
    exact d.congr (.of_forall fun t => by
      dsimp only [v',current]
      rw [s.left (wind_mem hx _)]
      rfl)
  · intro p c hp
    have rt (x) (hx : x ∈ field a) : Price 0 (rate m x) :=
      (show Price 0 (12:K) from by zprice []).of_le
        (zero_le_one.trans (s.range hx).1) (s.range hx).2
    obtain ⟨pv,pl⟩ := cost p c fun x hx hc =>
      ((rt x hx).mul (hp _ (s.forth.maps hx) ((s.cv hx).1.trans hc))).mono (zero_add _).ge
    exact ⟨fun y hy hc =>
      have hx := s.revMap.maps hy
      have xc := (s.revC hy).trans hc
      ((pv _ hx xc).mono (sub_le_self _ s.bare.j)).sub (s.carryPrice hl pl _ hx xc),
      fun _ hy hc => (s.feePrice pl hy hc _).mono (sub_le_self _ s.bare.j)⟩

omit s in
theorem anchor_dif (v : Note) (x) :
    difZ (fun y => v y.anchor) x (a.tune.X x) = difZ v x.anchor Label.dt :=
  difZ_congr_line (.of_forall fun _ => by
    simp only [Note.X,Label.dt,lab,mul_zero,add_zero])

variable [TransferTheory] [FilterTheory]

/-- Physical solve with anchoring. -/
theorem solve {w} (hw : Rectangular a w) (pos : 0 ≤ a.w 48)
    {r} (hr : Wage m.schedule r) :
    ∃ v l : Note, Wage m.schedule v ∧ Wage m.schedule l ∧
    (∀ x ∈ field a, difZ v x (a.tune.X x) + l x = r x ∧ l.toric x ∧ v x.anchor = 0) ∧
    (∀ p c, Slice m.schedule p r c →
      Slice m.schedule (p-w-a.j-a.w 48) v c ∧ Slice m.schedule (p-w-a.j-a.w 48) l c) := by
  obtain ⟨v,l,hv,hl,eq,cost⟩ := s.transfer hw hr
  refine ⟨_,_,hv.sub (s.anchorWage hv),
    hl.add (s.anchorWage (hv.dif s.move.openFee Label.dt)),?_,?_⟩
  · intro x hx
    obtain ⟨e,t⟩ := eq x hx
    refine ⟨?_,fun _ _ => congrArg (· + difZ v x.anchor Label.dt) (t _ _),sub_self _⟩
    rw [(hv.holAt s.move.openFee hx).difZ_sub ((s.anchorWage hv).holAt s.move.openFee hx),
      anchor_dif]
    rw [add_comm (l x),← add_assoc,sub_add_cancel,e]
  · intro p c hp
    obtain ⟨pv,pl⟩ := cost p c hp
    exact ⟨fun x hx hc => ((pv x hx hc).sub (pv x.anchor hx hc)).mono (sub_le_self _ pos),
     fun x hx hc => ((pl x hx hc).mono (sub_le_self _ pos)).add
       (cash_drift (x := x.anchor) hv pv s.move.openFee hx hc .zero .zero .one)⟩

end StageOK
end Transport

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Crystal
