module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.YokeSplice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.QuayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.YokeAzure
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Motion
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Sleeve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.ShellTheory

/-!
# From twisted credit to sector checks
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

/-!
## Awarding twisted credit in the era space

From the single-frequency equilibrium (`Splice`) to credit at
a recommended G-wave twist (`Bank`). Includes:

* Making the award itself through the extension of the phase
  through the atmosphere. Exact price check using the availability
  of day probes. Cold-test compatibility.
* The two-way exchange, including passage through activation
  (`Brush`). Putting the credit on **projections** to individual
  pulse frequencies.
* Calendar clearance on a short move.
-/

section
namespace Yoke
open ZoomCalc T.Glide Aurora Place

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {j : Jar b} (hr : b.ann.Regular b.w)
  (hf : j.a.FieldOK)

include hr hf in
theorem near_open {s : Show j} {x y} (hy : y ∈ disc (4*b.d) x)
    (hd : Low b.d b.δ) (hx : s.Open y) :
    s.Open x := by
  rcases hx with he | hm
  · exact .inl he
  right
  let f z := j.a.toFieldData.day b (b.ann.level z) - 0.45
  have hs : Low 0 j.a.stretch := ExactPrice.one.low.of_abs_le hf.long.lt.le
  have h : High 0 (f x - f y) := by
    unfold f FieldData.day Ann.level Ann.x
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_left, ← sub_div, ← mul_sub,
      sub_sub_sub_cancel_right]
    exact ((hr.a.val.mul_high (hr.pitch_high_sub (mem_disc.mp hy))).div
      (hs.mul (hd.pow 2))).mono (by norm_num; linarith only [hf.clear.small, hr.width])
  have h' : High 0 (max (f x) 0 - max (f y) 0) :=
    h.of_abs_le ((abs_max_sub_max_le_max ..).trans (by simp))
  have e := (high_iff_kstrict.mp h').down
  rw [mon_zero] at e
  simpa only [sub_add_cancel] using e.add (show max (f y) 0 ≺ₖ 1 from hm)

/-! ## Soft clock with yaw -/

def slope (j : Jar b) (η : K) :=
  η * j.a.lamp.M / b.ann.red / b.ann.pocketUnit

variable {η : K}

include hr hf in
private theorem slope_price (hc : Price (-b.d) η) :
    Price (- (5*b.d)) (slope j η) := by
  have hm := hf.clear.high.div (hf.clear.price.pow 12).low
  rw [mul_div_cancel_right₀ _ (pow_ne_zero 12 hf.clear.pos.ne')] at hm
  have hd : Low 0 b.ann.red := by
    rw [hr.red]
    have h : ExactPrice 0 (3 : K) := by
      simpa only [map_ofNat] using ExactPrice.real (show (3 : ℝ) ≠ 0 from by norm_num)
    simpa using (h.sqrt (by norm_num)).low
  have hu : Low (b.w - -b.w) b.ann.pocketUnit := hr.len.priceLow.div hr.a.val hr.a.pos.ne'
  exact (((hc.mul hm).div hd).div hu).mono (by linarith only [hf.clear.small, hr.width])

include hf in
theorem yaw_eq (a) {x} (hx : b.Lit x) :
    η * j.yaw a x = slope j η * a 0 + η * j.a.lamp.χ (b.eye x) := by
  rw [Jar.yaw, ite_eq_left hx]
  unfold Lamp.χ Book.fly slope
  rw [hf.clear.slide_eq]
  ring

structure Beam (j : Jar b) (η : K) (z : KV 3 × KV 4 → KC) : Prop where
  wide : UniformZ (5*b.d) z
  wave (a) {x} : b.Lit x → z (a,x) = KC.wave (η * j.yaw a x)
  grad : ∃ r, UniformZ (1000*b.w) r ∧ ∀ a x, b.Lit x → ∀ v,
    difZ (fun x => z (a,x)) x v = z (a,x) * KC.I * ↑(2*K.pi*η*(r x ⬝ᵥ v))

include hr hf in
theorem beam [AzureTheory] [ElemTheory] [ArcTheory] (hw : 0 < b.w)
    (hi : IntK η) (hc : Price (-b.d) η) : ∃ z, Beam j η z := by
  obtain ⟨u,hu⟩ := AzureTheory.extend hr hw hf.clear
  have hv := hu.wide hi hc
  refine ⟨fun p => KC.wave (slope j η * p.1 0) * u.z η p.2,
    ⟨?_,?_⟩, fun a x hx => ?_,u.r,hu.wideGrad,fun a x hx v => ?_⟩
  · exact ((LiftsOn.const _).mul (LiftsOn.id.fst.apply 0)).wave.mul
      (LiftsOn.id.snd.post hv.lifts)
  · intro p q hq hm
    refine (((Arc.const _).mul (hq.fst.apply 0)).wave ?_).mul
      (hv.hol p.2 hq.snd (fun _ ht => (mem_disc.mp (hm ht)).snd))
    intro t ht
    rw [← mul_sub]
    rw [Set.MapsTo, ← disc_eq (hm zero_mem_delta)] at hm
    simpa only [neg_add_cancel] using! (slope_price hr hf hc).mul
      ((mem_disc.mp (hm ht)).fst.apply 0).price
  · have he : b.Shutter (b.eye x) ∧ b.ann.pocketChart (b.eye x) = x :=
      Classical.epsilon_spec hx
    have e := hu.eq hi _ he.1
    rw [he.2] at e
    rw [e, yaw_eq hf _ hx, KC.wave_add]
  · obtain ⟨p,hp,rfl⟩ := hx
    dsimp only
    rw [(HolAt.const _).difZ_mul ((hv.hol _).at_disc mem_disc_self),
      difZ_const, zero_mul, zero_add, hu.diff hi hc _ hp]
    ring

/-! ## Cold criterion -/

open G G.Wx Campaign

include hr in
theorem high_chart {p q} {r : ℝ} (hp : p ∈ b.ann.pocketBand) (hq : q ∈ b.ann.pocketBand)
    (h : High (r + 2*b.w) (p-q)) :
    High r (b.ann.pocketChart p - b.ann.pocketChart q) := by
  have three : ExactPrice 0 (3 : K) := by
    simpa only [map_ofNat] using ExactPrice.real (show (3 : ℝ) ≠ 0 by norm_num)
  have red : Price 0 b.ann.red := by
    rw [hr.red]
    simpa using (three.sqrt (by norm_num)).price
  have u : Price (-(2*b.w)) b.ann.pocketUnit := by
    change Price _ (b.ann.len/b.ann.a)
    simpa only [two_mul,neg_add,div_eq_mul_inv] using hr.len.val.mul hr.a.inv
  refine hr.toCharted.chart_high_sub hp hq (high_pi_iff.mpr fun i => ?_)
  fin_cases i <;> simp [Ann.pocket,Ann.atDepth]
  · rw [← sub_mul,← sub_mul]
    simpa using ((h.apply 0).mul_price u).mul_price red
  · rw [← sub_div,← sub_mul]
    simpa using ((h.apply 1).mul_price u).div three.low
  · rw [← sub_div,div_eq_mul_inv]
    exact ((h.apply 2).mul_price hr.a.inv).mono (by linarith only [hr.width])
  · rw [← sub_div,div_eq_mul_inv]
    exact ((h.apply 3).mul_price hr.a.inv).mono (by linarith only [hr.width])

include hr in
theorem probe_disc (fee : b.w = Book.fare b.yr) {s} (plan : Plan b.yr b.ann s)
    {a p} (hp : Probe b.ann s a p) {t} (ht : t ∈ delta) :
    b.ann.pocketChart (p t) ∈ disc (1000*b.w) (b.ann.pocketChart (p 0)) := by
  have pose := plan.pose hp
  have lo : 0 ≤ kappa b.yr (p 0 2) :=
    (le_kappa _).mpr ⟨by change 0 ≤ 2*b.d; eprice [b.yr.pos],
      pose.depth.mono (by change 0 ≤ Depth.W b.yr.x; eprice [b.yr.pos])⟩
  have e : 1000*b.w + 2*b.w ≤ over b.yr := by
    rw [fee,Book.fare]
    eprice [b.yr.pos]
  refine mem_disc.mpr (high_chart hr (plan.band (plan.stay hp.zone (hp.move ht)))
    (plan.band hp.zone) (high_pi_iff.mpr fun i => ?_))
  refine (pose.move ht i).mono ?_
  fin_cases i <;> simp [poseWidths] <;> linarith only [hr.width,lo,e]

theorem zone {p} (hp : b.Shutter p) : p 2 ∈ field b.yr := by
  refine Fuzzy.of_le ?_
  have gap : Depth.W b.yr.x < 2*b.d := by eprice [b.yr.pos]
  have high := ((hp.depth.high gap).abs_lt (ExactPrice.mon _).low).le
  rw [abs_of_pos (mon_pos _)] at high
  apply high.trans
  change _ ≤ 2.5 * ((c 42 / 2) * mon (Depth.W b.yr.x))
  rw [← mul_assoc]
  have a : (1:ℝ) ≤ c 42 := by eprice []
  have n : 1 ≤ c 42 := by exact_mod_cast a
  have k : (1:K) ≤ c 42 := by exact_mod_cast n
  exact le_mul_of_one_le_left (mon_pos _).le (by linarith only [k])

end Yoke
end

section
namespace Office.Alignment
open ZoomCalc Place G G.Head Geo Aurora Yoke
open scoped Classical

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [Size] [Socket] [Camera] [Flute] [Bank] [Zoom]
variable {i : G.Issue}
variable {o : Office (agenda i)} {s : Show o.toJar} {τ : Season} {g : Wharf i}
variable (H : o.Alignment i s τ g)

/-- Basic inequalities. -/
structure Rates {i} {o : Office (agenda i)} (s : Show o.toJar) : Prop where
  sky : (agenda i).ann.Regular (agenda i).w
  fee : 0 < (agenda i).w
  x : s.x ≤ i.y.f * (db i.menu * 0.01)
  gap : i.y.f * (db i.menu * 0.01) ≤ (agenda i).d
  low : 1000 * (agenda i).w ≤ 5 * (agenda i).d
  toll : 5 * (agenda i).d ≤ i.y.f * (db i.menu * 1e8)
  wide : i.y.f * (db i.menu * 1e8) ≤ o.wide
  short : 3 * (i.y.f * (db i.menu * 1e8)) ≤ i.y.f * (db i.menu * c 7)

include H

theorem rates : Rates (o := o) s where
  sky := H.valid.credible.regular.mono (by
    change i.cost ≤ Book.fare i.y
    unfold Book.fare; eprice [i.y.pos])
  fee := by
    change 0 < Book.fare i.y; unfold Book.fare; eprice [i.y.pos]
  x := by
    rw [← H.x]
    exact H.valid.day.width.2.trans (by eprice [i.y.pos])
  gap := by eprice [i.y.pos]
  low := by
    change 1000 * Book.fare i.y ≤ _
    unfold Book.fare; eprice [i.y.pos]
  toll := by eprice [i.y.pos]
  wide := by rw [H.width]; eprice [i.y.pos]
  short := by eprice [i.y.pos]

theorem dpos : 0 < (agenda i).d := by
  linarith only [H.rates.fee,H.rates.low]

theorem x_wide : s.x ≤ o.wide :=
  H.rates.x.trans (H.rates.gap.trans ((by linarith only [H.dpos] : (agenda i).d ≤ 5*(agenda i).d).trans
    (H.rates.toll.trans H.rates.wide)))

theorem cold [Quay] {f : K4 → KC} (hf : UniformZ (1000*(agenda i).w) f) :
    g.Cold (fun p => f p.2) := by
  refine ⟨⟨LiftsOn.id.snd.post hf.lifts,?_⟩,?_⟩
  · intro p q hq hm
    have c := H.rates.low.trans (H.rates.toll.trans H.rates.wide)
    rw [H.width] at c
    exact hf.hol p.2 hq.snd (fun _ ht => (mem_disc.mp (hm ht)).snd.mono c)
  · intro _ h _ p hp
    have plan := H.valid.scene.plan _ h
    exact hf.hol _ (plan.visits hp.trip).arc fun _ ht =>
      probe_disc H.rates.sky rfl plan hp ht

omit H

/-- The twist is eligible at this schedule. -/
structure Offered {i : G.Issue} (o : Office (agenda i)) (s : Show o.toJar)
    (g : Wharf i) (t : Wharf.Twist) : Prop where
  ready : g.Ready t
  cost : Price (-s.x) t.η
  lit (x) : x ∈ t.lit ↔ t.η = 0 ∨ (agenda i).Lit x
  wave (a x) : x ∈ t.lit → t.z (a,x) = KC.wave (t.η * o.yaw a x)

include H

variable [Bridge]

theorem blank : Offered o s g Wharf.blank where
  ready := H.valid.certified.blank
  cost := .zero
  lit _ := ⟨fun _ => .inl rfl,fun _ => trivial⟩
  wave _ _ _ := by simp [Wharf.blank,KC.wave_zero]

theorem offer [Quay] [ArcTheory] [ElemTheory] [AzureTheory] [RawTheory]
    {η} (hi : IntK η) (hc : Price (-s.x) η) :
    ∃ t, Offered o s g t ∧ t.η = η := by
  by_cases he : η = 0
  · exact ⟨_,H.blank,he.symm⟩
  have hp := hc.mono (neg_le_neg H.rates.x)
  obtain ⟨z,b⟩ := beam H.rates.sky H.field H.rates.fee hi
    (hp.mono (neg_le_neg H.rates.gap))
  refine ⟨⟨η,z,{x | (agenda i).Lit x}⟩, ⟨?_,hc,
    fun _ => (or_iff_right he).symm, fun _ _ hx => b.wave _ hx⟩, rfl⟩
  refine ⟨hi, ⟨hp,fun _ => ?_⟩, b.wide.mono H.rates.toll,
    fun e => (he e).elim, ?_, ?_, fun _ hx => H.apron hx.1, ?_, ?_⟩
  · rfl
  · intro a x hx
    change z _ * starRingEnd KC (z _) = _
    rw [b.wave _ hx,KC.conj_wave,← KC.wave_add,add_neg_cancel,KC.wave_zero]
  · intro x hx
    refine ⟨2.15 * (agenda i).d, fun _ h hy => hx (H.lit hy ?_)⟩
    rw [disc_eq h]
    exact mem_disc_self
  · intro a
    refine ⟨KC.wave (slope o.toJar η * a 0), fun x hx => ?_⟩
    change starRingEnd KC (g.skin.xi η x) * z _ = _
    rw [H.xi hx.1,b.wave _ hx.1,KC.conj_wave,← KC.wave_add,
      yaw_eq H.field _ hx.1, yaw_eq H.field _ hx.1, Pi.zero_apply]
    congr 1; ring
  · intro j
    obtain ⟨r,u,e⟩ := b.grad
    have hf : UniformZ (1000*(agenda i).w) (fun x => KC.I * ↑(2*K.pi*η * r x j)) :=
      ⟨(LiftsOn.const _).mul (((LiftsOn.const _).mul (u.lifts.apply j)).ofK),
        fun x _ ha hm => (Arc.const _).mul (((Arc.const _).mul ((u.hol x ha hm).apply j)).ofK)⟩
    refine ⟨_,H.cold hf,fun a x hx => ?_⟩
    dsimp only
    rw [e _ _ hx,dotProduct_single,mul_one,mul_assoc,mul_comm (z _)]

end Office.Alignment
end

/-! ## Era room and G award through a splice -/

section
namespace Office.Alignment
open ZoomCalc Place G G.Head Geo Aurora Yoke
open scoped Classical ArrayFast

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [Size] [Socket] [Camera] [Flute] [Bank] [Zoom]
variable {i : G.Issue}
variable {o : Office (agenda i)} {s : Show o.toJar} {τ : Season} {g : Wharf i}
variable (H : o.Alignment i s τ g)

variable {y f : Film i.menu}
include H

theorem award {V} (paid : g.Works V) (h : V y) :
    Film.Regular o.wide y := by
  rw [H.width]
  have d := paid.dry h
  exact ⟨d.uniform, fun a x => d.periodic (a,x)⟩

variable [Bridge] [FourierTheory]

theorem ticketed (h : g.Good f) :
    Ticketed s f :=
  ⟨H.award H.valid.certified.toWorks h,
    fun hk hn => H.fit (H.valid.certified.grows h) hk hn⟩

variable {t : Wharf.Twist}

theorem paired (off : Offered o s g t) :
    g.Paints t y ↔ ∃ f, Splice o.toJar t.η f y ∧ g.Good f := by
  have eq (a θ x) (hx : x ∈ t.lit) :
      t.paint (m := i.menu) (a,θ,x) = KC.wave (t.η * (chi θ + o.yaw a x)) := by
    unfold Wharf.Twist.paint
    rw [mul_add,KC.wave_add]
    dsimp only
    rw [off.wave a x hx]; rfl
  constructor
  · intro p
    have r := H.award (H.valid.certified.twist off.ready).paints p
    obtain ⟨f,hf,l,rfl⟩ := p
    have d := H.ticketed hf
    refine ⟨f, ⟨off.ready.int,d.regular,fun _ _ _ hk hn => (d.fit hk hn).no_more.1,
      fun _ _ _ hk hn => (d.fit hk hn).no_more.2,
      fun ne _ hn => ((off.lit _).mp (l _ hn)).resolve_left ne, r, ?_⟩, hf⟩
    intro a θ x
    rw [Pi.mul_apply]
    by_cases h : f (a,θ,x) = 0
    · simp only [h,mul_zero]
    rw [eq a θ x (l _ h)]
  · rintro ⟨f,v,hf⟩
    have l p (hn : f p ≠ 0) := (off.lit _).mpr (or_iff_not_imp_left.mpr fun ne => v.lit ne p hn)
    refine ⟨f,hf,l,?_⟩
    funext ⟨a,θ,x⟩
    rw [Pi.mul_apply,v.wave]
    by_cases h : f (a,θ,x) = 0
    · simp only [h,mul_zero]
    rw [eq a θ x (l _ h)]

variable [IntegrationTheory] [Quay]

omit [Bridge] in
theorem cost (h : o.space s τ y) (he : Still y)
    {a x k} (hk : CartInt k) (hn : tone y a k x ≠ 0) :
    Price (-s.x) (chi k) :=
  day_cost H.zero (fun _ hp => zone hp) (fun a _ _ hg p => H.pay_ne hg p.light a) h.1 he hk hn

variable [Pen.Press] [Heads] [GenericTheory] [ArcTheory] [ElemTheory]

theorem exchange {η} (v : Splice o.toJar η f y) (hc : Price (-s.x) η) :
    o.space s τ y ↔ g.Good f ∧ Zoned s y := by
  constructor
  · intro h
    refine ⟨?_, zoned h.1 v.still_y⟩
    cases hi : g.idle
    · refine H.valid.certified.raw hi ?_ (H.canvas_grows v hc h.1)
      have d := v.bare
      exact ⟨H.width ▸ d.width, (bare d).face_loop⟩
    · have r := h.2 (H.idle.mp hi) 0 .zero 0
      change o.good s τ _ at r
      rwa [v.row H.zero,mul_zero,KC.wave_zero,one_smul,H.good] at r
  · rintro ⟨p,z⟩
    refine ⟨H.canvas_of v hc (H.valid.certified.grows p) z, fun _ e he ξ => ?_⟩
    change o.good s τ _
    rw [H.good]
    by_cases ne : e = 0
    · subst e
      rw [v.row H.zero]
      exact H.valid.certified.stable.smul (KC.wave (η * ξ)) (f := fun _ => f) p
    · have hy := bare v.reg
      rw [row_zero (b := agenda i) (v.still_y.park hy) hy he ne]
      exact H.valid.certified.stable.zero

theorem release (off : Offered o s g t)
    (pay : g.Paints t y) (z : Zoned s y) :
    o.space s τ y := by
  obtain ⟨_,v,h⟩ := (H.paired off).mp pay
  exact (H.exchange v off.cost).mpr ⟨h,z⟩

theorem receive (hi : s.program.stage = .idle) (h : g.Good f) :
    o.space s τ f := by
  have d := H.ticketed h
  have v : Splice o.toJar 0 f f :=
    Splice.blank d.regular
      (fun _ _ _ hk hn => (d.fit hk hn).no_more.1)
      (fun _ _ _ hk hn => (d.fit hk hn).no_more.2)
  exact (H.exchange v .zero).mpr ⟨h,zoned_idle H.sound hi⟩

theorem redeem (h : o.space s τ y) (he : Still y) :
    g.Good (pin y 0) := by
  have p := bare h.1.regular
  have k := room_pin H.zero H.canvas H.stable h he 0
  exact ((H.exchange
    (Splice.blank k.1.regular (he.pin p .zero) (pure_pin p .zero)) .zero).mp k).1

variable [RawTheory] [AzureTheory]

theorem awarded (h : o.space s τ y) (he : Still y)
    (off : Offered o s g t) (hp : Pure t.η y) :
    g.Paints t y := by
  obtain ⟨r,p,e⟩ := H.offer off.ready.int.neg off.cost.neg
  have phase a x (hx : (agenda i).Lit x) :
      r.z (a,x) = KC.wave (-t.η * o.yaw a x) := by
    rw [p.wave a x ((p.lit x).mpr (.inr hx)),e]
  obtain ⟨_,v⟩ := unsplice off.ready.int h.1 he hp
    (off.cost.mono (neg_le_neg H.x_wide))
    (p.ready.uniform.mono H.rates.wide) phase
  exact (H.paired off).mpr ⟨_,v,((H.exchange v off.cost).mp h).1⟩

/-- Film in the transition tranche. -/
structure Lane (o : Office (agenda i)) (s : Show o.toJar) (τ : Season)
    (y : Film i.menu) : Prop where
  room : o.space s τ y
  still : Still y
  loud : Only (fun k => gh k ≠ 0) y

/-- At a certain pulse harmonic: criterion for operation and
reconstitution. -/
structure Ledger (o : Office (agenda i)) (s : Show o.toJar) (τ : Season)
    (g : Wharf i) (η : K) (t : Wharf.Twist) : Prop where
  paid : g.PaidTwist t
  regular {y : Film i.menu} : g.Plays t y → Film.Regular o.wide y
  credit {y : Film i.menu} : Lane o s τ y → g.Plays t (pin y η)
  zoning {y : Film i.menu} : Lane o s τ y → Zoned s (pin y η)
  return_ {y : Film i.menu} : g.Plays t y → Zoned s y → o.space s τ y

structure Registry (o : Office (agenda i)) (s : Show o.toJar) (τ : Season)
    (g : Wharf i) : Prop extends o.Alignment i s τ g where
  ledger (η) : IntK η → ∃ t, Ledger o s τ g η t

theorem registry : Registry o s τ g where
  toAlignment := H
  ledger η hi := by
    obtain ⟨t,p,hc⟩ : ∃ t, Offered o s g t ∧ (Price (-s.x) η → t.η = η) := by
      by_cases hc : Price (-s.x) η
      · obtain ⟨_,p,e⟩ := H.offer hi hc
        exact ⟨_,p,fun _ => e⟩
      · exact ⟨_,H.blank,fun h => (hc h).elim⟩
    have k {y} (h : Lane o s τ y) : Lane o s τ (pin y η) :=
      let d := bare h.room.1.regular
      ⟨room_pin H.zero H.canvas H.stable h.room h.still η,
        h.still.pin d hi, h.loud.pin d hi⟩
    have e := H.valid.certified.twist p.ready
    refine ⟨t,e, fun h => H.award e.plays h, ?_,
      fun h => zoned (k h).room.1 (k h).still, fun h => H.release p h.1⟩
    intro y hy
    have h := k hy
    refine ⟨H.awarded h.room h.still p ?_, ?_⟩
    · intro a x l hl hn
      have e := pure_pin (bare hy.room.1.regular) hi hl hn
      have cost := H.cost h.room h.still hl hn
      rwa [hc (e ▸ cost)]
    · intro l hl hn he
      exact hn (funext fun ⟨a,x⟩ => by_contra fun n => h.loud (a := a) (x := x) hl n he)

end Office.Alignment
end

/-!
## Era operations on the transition tranche, via individual pulse harmonics
-/

section
namespace Yoke

open ZoomCalc Axis
open scoped Classical ArrayFast

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [Size] [Zoom]
variable {m : Menu} {η : K}

section Scalar
variable {y z : Film m}

theorem strip [FourierTheory]
    {w : ℝ} (hy : Film.Regular w y) :
    Clock.Band {k | Price (-w) k} (fun (θ,a,x) => y (a,θ,x)) := by
  refine ⟨(LiftsOn.id.snd.fst.pair (LiftsOn.id.fst.pair LiftsOn.id.snd.snd)).post hy.width.lifts,
    fun _ => hy.loop _ _, fun k hk hs => ?_⟩
  funext ⟨a,x⟩
  exact by_contra (fun ne => hs (hy.freq hk ne))

theorem strip_bare {U} (hy : Clock.Band U (fun (θ,a,x) => y (a,θ,x))) : Bare y :=
  ⟨(LiftsOn.id.snd.fst.pair (LiftsOn.id.fst.pair LiftsOn.id.snd.snd)).post hy.lifts,
    fun a x => hy.periodic (a,x)⟩

/-- Mode multiplier, taking y to z. -/
structure Sent (Kern : Air → Spool m → (K4 → KC) → (K4 → KC)) (y z : Film m) : Prop where
  bare : Bare z
  mode (a) {k} : CartInt k → tone z a k = Kern a k (tone y a k)
  zero (a) {k} : CartInt k → Kern a k 0 = 0

theorem Sent.pin_eq [Place.Socket] [FourierTheory] {kern} (h : Sent kern y z)
    (hy : Bare y) (hi : IntK η) {z'} (h' : Sent kern (pin y η) z') :
    pin z η = z' := by
  refine (h.bare.pin _).ext h'.bare fun a k hk => ?_
  rw [spec h.bare _ hk hi, h.mode _ hk, h'.mode _ hk, spec hy _ hk hi]
  split
  · rfl
  · exact (h.zero a hk).symm

def filter (P : Spool m → K4 → KC) (y : Film m) : Film m :=
  fun (a,p) => Clock.paint (fun k => P k * tone y a k) p

theorem sent_filter [ClockTheory] [FourierTheory]
    {P} (hp : Clock.LiftsSeq P) {w} (hy : Film.Regular w y) :
    Sent (fun _ k f => P k * f) y (filter P y) := by
  have b := strip hy
  let f k (d : Air × K4) := P k d.2 * tone y d.1 k d.2
  have hf : Clock.LiftsSeq f := (hp.comp
    (LiftsOn.id.fst.pair LiftsOn.id.snd.snd) (fun _ h => h)).mul (Clock.lifts_mode_seq b.lifts)
  have hs : Clock.Supported {k | Price (-w) k} f :=
    fun k hk hs => funext fun d => mul_eq_zero_of_right _ (congrFun (b.spectrum k hk hs) d)
  exact ⟨strip_bare (Clock.band_paint hf (Clock.bounded_price _) hs),
    fun a _ hk => funext fun x =>
      congrFun (Clock.mode_paint hf (Clock.bounded_price _) hs hk) (a,x),
    fun _ _ _ => mul_zero _⟩

end Scalar

/-! ## Arrays -/

abbrev Grid (m : Menu) := Site (Fin (G.dim m)) → KM

namespace Grid

abbrev cut (Y : Grid m) (i j : Fin 4) : Film m := fun p => Y p i j
abbrev frame (Y : Grid m) (a) := fun p => Y (a,p)
abbrev row (Y : Grid m) (a k) := Clock.mode (Y.frame a) k

theorem entry (Y : Grid m) (a k x i j) :
    Y.row a k x i j = tone (Y.cut i j) a k x :=
  Clock.mode_entry ..

def pinAll [Place.Socket] (Y : Grid m) (η : K) : Grid m :=
  fun p => Matrix.of fun i j => pin (Y.cut i j) η p

variable {Y Z : Grid m}

section
variable [FourierTheory]

theorem ext (hy : ∀ i j, Bare (Y.cut i j)) (hz : ∀ i j, Bare (Z.cut i j))
    (h : ∀ a k, CartInt k → Y.row a k = Z.row a k) : Y = Z := by
  funext p
  ext i j : 1
  refine congrFun ((hy i j).ext (hz i j) fun a k hk => funext fun x => ?_) p
  rw [← entry, ← entry, h a k hk]

theorem row_pin [Place.Socket] (hy : ∀ i j, Bare (Y.cut i j))
    (hi : IntK η) (a) {k} (hk : CartInt k) :
    (Y.pinAll η).row a k = if chi k = η then Y.row a k else 0 := by
  ext x i j : 2
  rw [entry]
  change tone (pin (Y.cut i j) _) _ _ _ = _
  rw [spec (hy i j) a hk hi]
  split
  · rw [entry]
  · rfl

end

end Grid

namespace Switch

def run (w : Switch) (d : Dock (Fin (G.dim m))) (Y : Grid m) : Grid m :=
  fun (a,p) => w.act d (Y.frame a) p

variable (w : Switch) {d : Dock (Fin (G.dim m))} (h : d.Safe) {Y : Grid m}
include h

variable [ClockTheory] [FourierTheory] {r : ℝ}

theorem bare_run (hy : ∀ i j, Film.Regular r (Y.cut i j)) (i j) :
    Bare ((w.run d Y).cut i j) :=
  strip_bare (Clock.band_matrix.mp (w.band h (Clock.bounded_price _)
    (Clock.band_matrix.mpr (fun i j => strip (hy i j)))) i j)

variable [GraftTheory] [Axis.Theory]

theorem run_pin [Place.Socket]
    (hy : ∀ i j, Film.Regular r (Y.cut i j))
    (hb : ∀ a, d.plan.Basic (Y.frame a))
    (hi : IntK η)
    (hyp : ∀ i j, Film.Regular r ((Y.pinAll η).cut i j))
    (hbp : ∀ a, d.plan.Basic ((Y.pinAll η).frame a)) :
    (w.run d Y).pinAll η = w.run d (Y.pinAll η) := by
  have hf (Z : Grid m) {a} (hz : d.plan.Basic (Z.frame a)) {k} (hk : CartInt k) :
      (w.run d Z).row a k = w.kernel d k (Z.row a k) :=
    w.mode h hz hk
  refine Grid.ext (fun i j => (w.bare_run h hy i j).pin _) (w.bare_run h hyp) ?_
  intro a k hk
  rw [Grid.row_pin (w.bare_run h hy) hi a hk, hf _ (hb _) hk, hf _ (hbp _) hk,
    Grid.row_pin (fun i j => bare (hy i j)) hi a hk]
  split
  · rfl
  · rw [w.zero h hk]

end Switch

/-! ## Calibration -/

variable [Place.Socket] [FourierTheory]

theorem gather_fine (s : G.Lyre.Skin m) {y : Film m} {w}
    (hy : Film.Regular w y) (a)
    (hf : ∀ η, IntK η → s.plan.Fine (fun p => pin y η (a,p))) :
    s.plan.Fine (fun p => y (a,p)) := by
  have tr (k) (hk : CartInt k) :
      ∃ f, s.plan.Fine f ∧ Clock.mode (fun p => y (a,p)) k = Clock.mode f k := by
    have hi := (cartInt_decode.mp hk).2.2
    have eq := spec (bare hy) a hk hi
    rw [ite_eq_left rfl] at eq
    exact ⟨_,hf _ hi,eq.symm⟩
  have hr : UniformZ w (fun p => y (a,p)) := by
    refine ⟨((LiftsOn.const a).pair .id).post hy.width.lifts, ?_⟩
    intro p q hq hm
    refine hy.width.hol (a,p) ((Arc.const a).pair hq) fun t ht => ?_
    simpa [mem_disc, high_prod_iff, High.zero] using hm ht
  refine ⟨⟨hr.lifts, hy.loop _, ?_⟩, ?_, ⟨_,hr⟩, ?_, ?_⟩
  · intro k hk hs
    obtain ⟨_,h,e⟩ := tr k hk
    rw [e,h.band.spectrum k hk hs]
  · intro k hk
    obtain ⟨_,h,e⟩ := tr k hk.1
    rw [e]; exact h.face k hk
  · intro k hk
    obtain ⟨_,h,e⟩ := tr k hk.1
    rw [e]; exact h.soft k hk
  · intro k hk
    obtain ⟨_,h,e⟩ := tr k hk
    rw [e]; exact h.extra k hk

end Yoke
end

section
namespace Office.Alignment
open ZoomCalc Place G G.Head Geo Aurora Yoke
open scoped Classical ArrayFast

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [Size] [Socket] [Camera] [Flute] [Bank] [Zoom]
variable {i : G.Issue}
variable {o : Office (agenda i)} {s : Show o.toJar} {τ : Season} {g : Wharf i}

namespace Registry

variable {y : Film i.menu} (R : Registry o s τ g)
include R

variable [FourierTheory]

theorem fine (h : Lane o s τ y) (a) :
    g.skin.plan.Fine (fun p => y (a,p)) := by
  refine gather_fine _ h.room.1.regular a (fun η hi => ?_)
  obtain ⟨_,l⟩ := R.ledger η hi
  exact l.paid.fine (l.credit h) a

variable [IntegrationTheory]

theorem present (d : Bare y)
    (h : ∀ η, IntK η → ∀ t, Ledger o s τ g η t →
      g.Plays t (pin y η) ∧ Zoned s (pin y η)) :
    o.space s τ y :=
  collect R.stable d (fun _ p => p.1.regular) fun η hi =>
    let ⟨_,l⟩ := R.ledger η hi
    let ⟨p,z⟩ := h η hi _ l
    l.return_ p z

variable [ClockTheory]

/-! ## Movement through an earlier chord -/

section echo
open DSL
variable [ChartTheory]
variable {e : Reel.Weather} {u : Move} (m : g.Mate e) (hu : u.Legal e.band)
include m hu

omit [FourierTheory] R [Socket] [Camera] [Bank] in
private theorem echo_sent {y : Film i.menu} (h : Bare y) :
    Sent (fun a _ => send e u a) y (sendAll e u y) := by
  obtain ⟨_,_,_,q,_⟩ := m.quality
  exact ⟨send_bare q.vision hu h, fun _ _ _ => send_mode q.vision hu h _ _,
    fun _ _ _ => send_zero q.vision hu _⟩

theorem long (hs : Low g.short u.scale) (h : Lane o s τ y) :
    sendAll e u y = 0 := by
  have d := bare h.room.1.regular
  have p := echo_sent m hu d
  refine p.bare.ext Bare.zero fun a k hk => ?_
  have hi := (cartInt_decode.mp hk).2.2
  obtain ⟨_,l⟩ := R.ledger _ hi
  have eq := p.pin_eq d hi (echo_sent m hu (d.pin _))
  have zero : sendAll e u (pin y (chi k)) = 0 := l.paid.long (l.credit h) m hu hs
  have z := spec p.bare a hk hi
  rwa [eq,zero,ite_eq_left rfl,eq_comm] at z

theorem echo (h : Lane o s τ y) :
    o.space s τ (sendAll e u y) := by
  by_cases hs : High g.short u.scale
  swap
  · rw [R.long m hu hs h]
    have j : Hull.Stable _ := R.stable
    exact j.zero
  obtain ⟨q,b,_,w,ql,bl⟩ := m.quality
  have f : 5 * (agenda i).d ≤ g.toll := R.toAlignment.rates.toll
  have short : 3 * g.toll ≤ g.short := R.toAlignment.rates.short
  have dp := R.toAlignment.dpos
  have d := bare h.room.1.regular
  have p := echo_sent m hu d
  apply R.present p.bare
  intro η hi t l
  have j := echo_sent m hu (d.pin η)
  rw [p.pin_eq d hi j]
  refine ⟨l.paid.echo (l.credit h) m hu, ?_⟩
  intro a x k hk hn
  rw [j.mode _ hk] at hn
  obtain ⟨z,hz,hn⟩ := Yoke.short w.vision hu ql
    (add_nonneg (w.nonneg.trans ql) w.fee)
    (hs.mono (by linarith only [short,ql,bl])) hn
  obtain ⟨c,n⟩ := l.zoning h hk hn
  exact ⟨c,fun hx => n fun op => hx (near_open R.toAlignment.rates.sky R.field
    (disc_anti (by linarith only [dp,f]) hz)
    (ExactPrice.mon _).low op)⟩

end echo

/-! ## Optical period multiplier -/

theorem paint [Pen.Press] [Heads]
    {P : Spool i.menu → K4 → KC} (hp : Clock.LiftsSeq P)
    (period : ∀ k, CartInt k → eh k = 0 → gh k ≠ 0 →
      ∀ x, P k x = (Mic.Glocal g.skin).per k x)
    (h : Lane o s τ y) :
    o.space s τ (filter P y) := by
  have d := bare h.room.1.regular
  have p := sent_filter hp h.room.1.regular
  apply R.present p.bare
  intro η hi t l
  have py := l.credit h
  have j := sent_filter hp (l.regular py)
  rw [p.pin_eq d hi j]
  refine ⟨l.paid.plays.blocks j.bare.lifts j.bare.face_loop ?_, ?_⟩
  swap
  · intro a x k hk hn
    rw [j.mode a hk,Pi.mul_apply] at hn
    exact l.zoning h hk (right_ne_zero_of_mul hn)
  have e (k) (hk : CartInt k) :
      Reel.mode (filter P (pin y η)) k =
        (↑(Mic.period i.roll k : K) : KC) • Reel.mode (pin y η) k := by
    funext ⟨a,x⟩
    change tone (filter P (pin y η)) a k x =
      (↑(Mic.period i.roll k : K) : KC) * tone (pin y η) a k x
    rw [j.mode _ hk,Pi.mul_apply]
    by_cases n : tone (pin y η) a k x = 0
    · rw [n,mul_zero,mul_zero]
    have hle := (pin_spec d hi hk n).2
    rw [period k hk (h.still hk hle) (h.loud hk hle)]
    rfl
  have cold : g.Cold 1 :=
    ⟨⟨.const 1, fun _ _ _ _ => .const _⟩, fun _ _ _ _ _ => .const _⟩
  intro k _ _
  refine ⟨_,py,1,cold,?_⟩
  rcases Mic.period_alike R.toAlignment.roster k with ⟨c,p⟩ | ⟨c,j,hj,p⟩
  · exact .inl ⟨c,fun _ hl ha => by rw [e _ hl, p _ hl ha,one_mul]⟩
  · exact .inr ⟨c,j,hj,fun _ hl ha => by rw [e _ hl,p _ hl ha,one_mul,KC.ofK_div]⟩

end Registry

/-! ## Vacuum response -/

open Axis

variable (w : Switch) {Y : Grid i.menu}

omit [Socket] [Camera] in
private theorem run_play {t} (p : g.PaidTwist t)
    (h : Reel.Admit (g.Plays t) Y) :
    Reel.Admit (g.Plays t) (w.run g.skin.dock Y) := by
  let V := Reel.Admit (g.Plays t)
  have buzz (r) {Z} (hz : V Z) :
      V (Reel.play (g.skin.dock.buzz r) Z) := by
    rw [g.skin.dock_buzz]
    split
    · unfold Reel.play
      rw [Kernel.zero_play]
      exact fun _ _ => p.plays.stable.zero
    · exact p.buzz hz
  have sub {Z F} (hz : V Z) (hf : V F) : V (Z - F) := fun i j =>
    p.plays.stable.sub (f := fun _ x => Z x i j) (g := fun _ x => F x i j) (hz i j) (hf i j)
  rcases w with ⟨r,_|(_|_)⟩
  · exact buzz r h
  · exact sub (p.C h) (buzz r (p.C h))
  · exact sub (p.T h) (buzz r (p.T h))

variable [ClockTheory] [Axis.Theory] [GraftTheory]
variable (armor : g.skin.Armor i.ann)
variable (localize : s.program.stage = .late → w.ret = .full → w.solve = none)
include armor localize

omit [Socket] [Bank] [Camera] in
private theorem run_zoned (hy : ∀ a, g.skin.dock.plan.Basic (Y.frame a))
    (hz : ∀ i j, Zoned s (Y.cut i j)) (r t) :
    Zoned s ((w.run g.skin.dock Y).cut r t) := by
  intro a x k hk hn
  have ne : Clock.mode (w.act g.skin.dock (Y.frame a)) k x ≠ 0 := by
    rw [← Grid.entry] at hn
    exact fun e => hn (congrArg (fun y : KM => y r t) e)
  by_contra bad
  have zero z (h : s.Open z → s.Open x) : Clock.mode (Y.frame a) k z = 0 := by
    ext l n : 1
    change Y.row a k z l n = 0
    rw [Grid.entry]
    by_contra n
    obtain ⟨p,q⟩ := hz _ _ hk n
    exact bad ⟨p,fun b => q (fun u => b (h u))⟩
  apply ne
  by_cases h : s.program.stage = .late
  · rw [w.point armor.issued armor.safe (localize h) (hy a) .zero hk
      (by rw [zero x id, Clock.mode_zero]; rfl)]
    rw [w.mode armor.safe .zero hk, Clock.mode_zero, Pi.zero_apply,w.zero armor.safe hk]; rfl
  · rw [w.mode armor.safe (hy a) hk,
      show Clock.mode (Y.frame a) k = 0 from funext fun z => zero z (fun _ => .inl h),
      w.zero armor.safe hk]; rfl

theorem Registry.run [FourierTheory] [IntegrationTheory]
    (R : Registry o s τ g)
    (inc : Dock.Sector g.skin.dock o.rig.dock)
    (h : ∀ i j, Lane o s τ (Y.cut i j)) :
    (o.space s τ).Matrix (w.run o.rig.dock Y) := by
  have reg r t := (h r t).room.1.regular
  have b (a) : g.skin.dock.plan.Basic (Y.frame a) :=
    Axis.Theory.fineM_basic fun i j => R.fine (h i j) a
  have eq : w.run o.rig.dock Y = w.run g.skin.dock Y :=
    funext fun ⟨a,p⟩ => congrFun (w.enlarge armor.safe inc (b a)) p
  rw [eq]
  intro r t
  apply R.present (w.bare_run armor.safe reg r t)
  intro η hi u l
  have c : Reel.Admit (g.Plays u) (Y.pinAll η) := fun i j => l.credit (h i j)
  have q (a) : g.skin.dock.plan.Basic ((Y.pinAll η).frame a) :=
    Axis.Theory.fineM_basic fun i j => l.paid.fine (c i j) a
  have e : pin ((w.run g.skin.dock Y).cut r t) η = (w.run g.skin.dock (Y.pinAll η)).cut r t :=
    congrArg (fun y => Grid.cut y r t)
      (w.run_pin armor.safe reg b hi (fun i j => l.regular (c i j)) q)
  rw [e]
  exact ⟨run_play w l.paid c r t,
    run_zoned w armor localize q (fun i j => l.zoning (h i j)) r t⟩

end Office.Alignment
end

section
namespace Office.Alignment
open ZoomCalc Place G G.Head Geo Aurora Yoke
open scoped Classical ArrayFast

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [Size]

section
variable [IntegrationTheory] [Zoom]

variable [Socket] [FourierTheory] {i : Issue} {o : Office (agenda i)}
variable {s : Show o.toJar} {τ : Season} {y : Film i.menu}

private theorem restrict {reg} (h : o.space s τ y) (hy : Confined reg y) :
    Only (fun k => reg (eh k, gh k)) y := by
  intro a x k hk hn
  obtain ⟨_,ne⟩ := exists_seat_of_mode h.1.regular.width.lifts hn
  obtain ⟨e,g,_⟩ := cartInt_decode.mp hk
  exact hy (cartInt_prod.mpr ⟨e,g⟩) ne

private theorem lane (h : o.space s τ y) (hy : Confined groupG y) :
    Lane o s τ y :=
  ⟨h, fun _ _ _ hk hn => (restrict h hy hk hn).1,
      fun _ _ _ hk hn => (restrict h hy hk hn).2⟩

omit [IntegrationTheory] [FourierTheory] in
private theorem Lane.zero_mode (h : Lane o s τ y) (a x) : tone y a 0 x = 0 :=
  by_contra fun n => h.loud .zero n gh_zero

variable [Camera] [Flute] [Bank]
variable [Shell] [ClockTheory] [Axis.Theory] [GraftTheory] {g : Wharf i}
variable (R : Registry o s τ g) (inc : Dock.Sector g.skin.dock o.rig.dock)
include R inc

private theorem operate (w : Switch)
    (can : s.program.stage = .late → w.ret = .full → w.solve = none)
    {Y : Grid i.menu} (h : (o.space s τ).Matrix Y) (hy : (Confined groupG).Matrix Y) :
    (o.space s τ).Matrix
      (fun z => w.act o.rig.dock (Clock.osc (Y.frame z.1)) z.2) := by
  have l j k : Lane o s τ (Y.cut j k) := lane (h j k) (hy j k)
  have osc a : Clock.osc (Y.frame a) = Y.frame a := by
    apply Clock.osc_of_mean_zero
    rw [← Clock.mode_DC]
    ext x j k : 2
    rw [← Grid.row, Grid.entry]
    exact (l j k).zero_mode a x
  have armor := (R.valid.credible.suite.piece _ R.valid.usage).toArmor
  simp only [osc]
  exact R.run w armor can inc l

variable [Pen.Press] [Heads] [DSL.ChartTheory]

private theorem ready
    (hp : Clock.LiftsSeq o.rig.beacon.per)
    (period : ∀k, CartInt k → eh k = 0 → gh k ≠ 0 →
      ∀ X, o.rig.beacon.per k X = ((Mic.Glocal g.skin).per k X : K))
    {offers : Facing → Prop} (mate : ∀ p, offers p → g.Mate p) :
    o.Sold s τ (s.program.stage ≠ .late) offers where
  fine h hy a := by
    have l := lane h hy
    rw [Clock.osc_of_mean_zero (by rw [← Clock.mode_DC]; exact funext (l.zero_mode a))]
    exact inc.fine (R.fine l a)
  paint h hy := R.paint hp period (lane h hy)
  echo yes leg _ h hy := R.echo (mate _ yes) leg (lane h hy)
  long yes leg hs _ h hy := by
    refine R.long (mate _ yes) leg ?_ (lane h hy)
    rw [Wharf.short, ← mul_assoc]; exact hs
  buzz t _ h hy := operate R inc ⟨t,none⟩ (fun _ _ => rfl) h hy
  C t _ can h hy :=
    operate R inc ⟨t,some .C⟩ (fun e f => (can f e).elim) h hy
  T t _ can h hy :=
    operate R inc ⟨t,some .T⟩ (fun e f => (can f e).elim) h hy

end

variable [Socket] [Camera] [Flute] [Bank]
variable [Bridge] [FourierTheory] [IntegrationTheory] [Quay] [Pen.Press] [Heads]
variable [GenericTheory] [ArcTheory] [ElemTheory] [RawTheory] [AzureTheory]
variable [Shell] [ClockTheory] [Axis.Theory] [GraftTheory] [DSL.ChartTheory]

public theorem yokeTheory : YokeTheory where
  projection H _ h hy := by
    refine ⟨_, H.redeem h (restrict h hy), fun a _ hk _ e => ?_⟩
    have z := spec (bare h.1.regular) a hk (η := 0) .zero
    rw [ite_eq_left e] at z
    exact z
  admits H hi _ hy := H.receive hi hy
  fine H _ h hy := H.registry.fine (lane h hy)
  sold H inc hp period _ mate := ready H.registry inc hp period mate

end Office.Alignment
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Engine.Office.Alignment.yokeTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
