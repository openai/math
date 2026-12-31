module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Weather.Rim
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineArrayFocus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.AuroraWeatherPowder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory

/-!
# Single harmonic pulse transmission

Stability, extraction, and move step for Powder.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Raw Place Aurora Aurora.Weather
open scoped ArrayFast

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

namespace Office

open Hull

variable [Request] [Design] [Forecast] [Zoom] [Size] [Socket]
variable {b : Book} {o : Office b} {s : Show o.toJar} {τ : Season} {g : Gate b.page}
variable (full : (o.bath s τ g).Full o.wide)
include full

variable {η : K} {z : Air × K4 → KC}

omit full [Socket] in
private theorem unfall : z = fun p => snowfall b η z (p.1,0,p.2) := by
  funext p
  simp [snowfall]

theorem coeff_lifts (h : o.coeff s τ g η z) : Lifts z := by
  rw [unfall (z := z) (b := b) (η := η)]
  exact (LiftsOn.id.fst.pair ((LiftsOn.const 0).pair LiftsOn.id.snd)).post (full.width h).lifts

theorem coeff_stable [HullTheory] (η) : (o.coeff s τ g η).Stable := by
  have n : IsNormal (fun z (p : Unit) => snowfall b η (z p)) :=
    (normal_pull id (fun _ => LiftsOn.id.fst.pair LiftsOn.id.snd.snd)).then
      (normal_mul (fun _ => ((LiftsOn.const _).mul (LiftsOn.id.snd.fst.post lifts_chi)).wave))
  exact (stable_good.comap full.stable n).congr fun _ =>
    ⟨fun h => h.2, fun h => ⟨fun _ => coeff_lifts full h,h⟩⟩

variable [ArcTheory]

theorem coeff_hol (h : o.coeff s τ g η z) (p) : HolAt z p := by
  rw [unfall (z := z) (b := b) (η := η)]
  exact HolAt.comp ⟨_,(full.width h).hol _⟩
    (HolAt.id.fst.pair ((HolAt.const 0).pair HolAt.id.snd))

variable (dx : ∀ {y}, o.bath s τ g y → ∀ j, o.bath s τ g (Site.dx j y))

include dx in
theorem coeff_dx (h : o.coeff s τ g η z) (j) :
    o.coeff s τ g η (fun p => difZ (fun x => z (p.1,x)) p.2 (Pi.single j 1)) := by
  unfold coeff
  refine Eq.mpr (congrArg (o.bath s τ g) ?_) (dx h j)
  funext p
  obtain ⟨a,k,X⟩ := p
  symm
  have u : HolAt (fun x => z (a,x)) X :=
    (coeff_hol full h _).comp ((HolAt.const a).pair HolAt.id)
  simpa only [zero_mul, zero_add] using!
    ((HasDifZ.const (KC.wave (η * chi k))).mul (u.hasDifZ (Pi.single j 1))).difZ

omit [ArcTheory] in
theorem coeff_mul (h : o.coeff s τ g η z) (c : Air × K4 → KC)
    (k : o.bath s τ g (fun p => c (p.1,p.2.2))) :
    o.coeff s τ g η (c * z) := by
  unfold coeff
  refine Eq.mpr (congrArg (o.bath s τ g) ?_) (full.mul k h)
  funext p
  exact mul_left_comm ..

namespace Blowing

open DSL Pulse

/-- No clocks. -/
abbrev noneAt (_ : Empty) := Unit
abbrev Leaf := DSL.Sheet Unit noneAt (Fin 3)

def bundle (P : Space (Air × K4)) (z : Leaf) : Prop := P (fun p => z () (0,p))

variable [HullTheory]

omit full [ArcTheory] [Request] [Design] [Forecast] [Size] [Socket] in
theorem stable {P : Space (Air × K4)} (h : P.Stable) : Hull.Stable (bundle P) := by
  have n : IsNormal (fun z : Leaf => fun u p => z u (0,p)) :=
    normal_pull id (fun _ => (LiftsOn.const 0).pair LiftsOn.id)
  refine (stable_good.comap h n).congr fun z => ⟨fun f => f.2, fun f => ⟨fun _ => ?_,f⟩⟩
  have l := h.good (f := fun u p => z u (0,p)) f ()
  exact (LiftsOn.id.snd.post l).congr fun p _ => congrArg (fun θ => z () (θ,p.2))
    (Subsingleton.elim _ _)

include dx

theorem crew {P : DSL.Ground Unit (Fin 3) → Prop} (has : ∀ c, P c → o.bath s τ g (fun p => c () (p.1,p.2.2))) :
    Crew P (bundle (o.coeff s τ g η)) where
  toStable := stable (coeff_stable full _)
  mul {c z} hc h := coeff_mul full (η := η) (z := fun p => z () (0,p)) h (c ()) (has _ hc)
  dx {z} h := coeff_dx full dx (η := η) (z := fun p => z () (0,p)) h
  hol {z} h _ p := by
    rw [show z () = (fun x => z () (0,x)) ∘ Prod.snd from
      funext fun q => congrArg (fun θ => z () (θ,q.2)) (Subsingleton.elim _ _)]
    exact (coeff_hol full (η := η) (z := fun p => z () (0,p)) h _).comp (HolAt.id.snd)

omit full dx [ArcTheory] [HullTheory] in
theorem micro {e : Reel} {lo hi p}
    (fresh : ∀ a, Fresh o.a η (fun X => z (a,X)))
    (still : ∀ {z f}, Still b f → o.coeff s τ g η z →
      o.coeff s τ g η (Function.uncurry f * z))
    (h : TestsPure e o.a η lo hi p) :
    Micro (Pulse.Action.carrier noneAt) lo hi e (bundle (o.coeff s τ g η))
      (fun _ x => z x.2) := by
  intro n
  refine ⟨fun _ x => p x.2.1 x.2.2, ⟨fun _ => LiftsOn.id.snd.post h.lifts, ?_, ?_, ?_⟩⟩
  · intro t β x
    rw [Pulse.Action.shift_carrier]
  · intro ζ m w s ne f hf
    exact still (z := fun x => f () (0,x)) (h.probe (n+1) ζ m w s ne) hf
  · intro _ v l
    refine Or.inr ⟨h.cheap v l, ?_⟩
    intro w hw θ u
    simp only [Pulse.Action.act_carrier]
    exact h.tests _ (fresh v) v l w _ hw

omit full dx [ArcTheory] [HullTheory] [Request] [Design] [Forecast] [Size] [Socket] in
theorem op_zero (m : Move) (r) (x) : m.op r (fun _ => 0) x = 0 := by
  simp [Move.op, Move.onChart, Move.slope, Chart.push, ChirpPair.edge,integralZ_zero]

theorem echo [PulseTheory] [AuroraWeatherTheory] (d : Dawn o.a)
    (fresh : z ≠ 0 → Snow b η ∧ ∀ a, Fresh o.a η (fun X => z (a,X)))
    (still : ∀ {z f}, Still b f → o.coeff s τ g η z →
      o.coeff s τ g η (Function.uncurry f * z))
    (hz : o.coeff s τ g η z) :
    ∀ {e : Reel} {q u cost W P} {m : Move},
      Gust b e → e.Quality q u cost → BasisSet P → e.Installed W P → e.band ≤ W →
      (∀ c, P c → o.bath s τ g (fun p => c () (p.1,p.2.2))) →
      m.Legal e.band →
      o.coeff s τ g η (fun p => m.op (e.rule () p.1) (fun X => z (p.1,X)) p.2) := by
  intro e q u cost W P m gust qual base inst w has legal
  by_cases ne : z = 0
  · subst z
    simp only [Pi.zero_apply, op_zero]
    exact hz
  obtain ⟨snow,f⟩ := fresh ne
  obtain ⟨_,_,_,h⟩ := d.law.testsPure e η gust snow
  let y : Leaf := fun _ x => z x.2
  have hy : bundle (o.coeff s τ g η) y := hz
  have c := crew full dx (η := η) has
  exact Pulse.transmit qual base inst w c hy (rotate_carrier c.toStable) (signal_carrier _)
    (micro (z := z) f still h) h.gap legal.mem_edges

end Blowing
end Office

variable [Request] [Design] [Forecast] [Zoom] {b : Book}

namespace Aurora.Weather.Dawn
open scoped KArith
open Geo T.Glide

theorem yaw {j : Jar b} (d : Dawn j.a) {p} (hp : b.Shutter p) (v) :
    IntK (j.yaw v (b.ann.pocketChart p) - j.a.lamp.χ (b.fly v p)) := by
  have lit : b.Lit (b.ann.pocketChart p) := ⟨_,hp,rfl⟩
  let q := b.eye (b.ann.pocketChart p)
  obtain ⟨hq,e⟩ : b.Shutter q ∧ b.ann.pocketChart q = b.ann.pocketChart p :=
    Classical.epsilon_spec lit
  have peer := Peer.of_chart d.regular (d.band hq) (d.band hp) e
  have t : q 0 = p 0 :=
    mul_right_cancel₀ d.regular.pocketUnit_pos.ne' (mul_right_cancel₀ d.regular.red_pos.ne'
      (sub_eq_zero.mp (((d.regular.chart_eq (d.band hq) (d.band hp)).mp e).1)))
  have s : q = slide 0 (q 1 - p 1) (p + Pi.single 3 (b.ann.a * ((q 3 - p 3) / b.ann.a))) := by
    ext i
    fin_cases i <;> simp [slide,mul_div_cancel₀ _ d.regular.a.pos.ne',peer.depth,t]
  rw [Jar.yaw,ite_eq_left lit,Lamp.χ,Lamp.χ,Book.fly,
    d.field.clear.slide_eq,d.field.clear.slide_eq,mul_add,mul_add,add_sub_add_right_eq_sub]
  change IntK (_ * j.a.lamp.C q - _)
  rw [s,d.field.clear.slide_eq,add_zero]
  exact d.field.clear.period _ peer.turn

open G.Wx

theorem field_zone {p} (hp : b.Shutter p) : p 2 ∈ G.Wx.field b.yr := by
  apply Fuzzy.of_le
  have bill : Depth.W b.yr.x < 2*b.d := by eprice [b.yr.pos]
  have h : |p 2| ≤ b.yr.nextDial.W := (hp.depth.high bill).abs_lt_mon.le
  have c1 : (1 : K) ≤ (c 42 : K) := by
    exact_mod_cast Nat.succ_le_of_lt (c_pos (q := 42) (by decide))
  refine h.trans ?_
  rw [Dial.Hdiam,← mul_assoc]
  exact le_mul_of_one_le_left (mon_pos _).le (by linarith only [c1])

variable {a : Atlas b} (d : Dawn a)
include d

/-- Warm probes that see lit data are entirely lit and
test no more than the blank-width frosted box. -/
theorem warm {s} (hs : s ∈ G.Wx.warm b.yr) {v p} (g : Probe b.ann s v p)
    (h : ∃ t ∈ delta, b.Lit (b.ann.pocketChart (p t))) :
    (∀ t ∈ delta, b.Shutter (p t)) ∧ Set.MapsTo p delta (box (frost b b.blank) (p 0)) := by
  obtain ⟨t,ht,lit⟩ := h
  have m := Focus.margins d.width d.regular
  have q := warmOn_probe.mp ⟨_,hs,g⟩
  have c := m.passage q ht (m.lit_level lit)
  have lo : b.blank ≤ 0.76 * Depth.W b.yr.x := by eprice [b.yr.pos]
  have ex : b.blank ≤ extra b.yr := by eprice [b.yr.pos]
  have mem : Set.MapsTo p delta (box (frost b b.blank) (p 0)) := by
    intro u hu i
    fin_cases i
    · exact (q.move hu 0).mono lo
    · exact (q.move hu 1).mono lo
    · exact (c.x hu).mono (add_le_add le_rfl ex)
    · exact (c.y hu).mono (add_le_add le_rfl ex)
  refine ⟨fun u hu => d.frost_lit (d.shutter (c.band ht) lit) (d.blank_dust _ ?_), mem⟩
  rw [box_eq (mem ht)]
  exact mem hu

theorem pane_frost (p : KV 4) :
    box (pane b) p ⊆ box (frost b (dust b)) p :=
  fun _ h i => (h i).mono (by fin_cases i <;> simp [pane,frost] <;> karith [d.roll])

theorem pane_shutter {p} (hp : b.Shutter p) {q} (m : q ∈ box (pane b) p) : b.Shutter q :=
  d.frost_lit hp (d.pane_frost _ m)

theorem pane_day {j : Jar b} {s : Show j} (sound : s.Sound) {p} (hp : b.Shutter p)
    {q} (arc : Arc q) (mq : Set.MapsTo q delta (box (pane b) p)) (v : KV 3) :
    Probe b.ann s.day (fun _ => v) q where
  fair := Fair.const v
  arc := arc
  zone := field_zone (d.pane_shutter hp (mq zero_mem_delta))
  move := by
    intro t ht i
    have m : q t ∈ box (pane b) (q 0) := by
      rw [box_eq (mq zero_mem_delta)]
      exact mq ht
    apply (m i).mono
    have k : kappa b.yr (q 0 2) ≤ 2*b.d := kappa_le ..
    fin_cases i
    · exact sound.time.2
    · exact sound.time.2
    · change b.d + s.x + kappa b.yr (q 0 2) / 2 ≤ 2*b.d + b.band
      karith [k,sound.x.2]
    · exact add_le_add le_rfl sound.x.2

end Aurora.Weather.Dawn

namespace Office

variable [Size] {o : Office b} {s : Show o.toJar} {τ : Season} {g : Gate b.page}
variable {η : K} {z : Air × K4 → KC}
variable (d : Dawn o.a) (m : o.Mint s τ)
include d m

theorem Clean.fresh (c : o.Clean s τ η z) (sound : s.Sound) (hi : IntK η) (ne : η ≠ 0)
    (nz : z ≠ 0) :
    Snow b η ∧ ∀ a, Fresh o.a η (fun X => z (a,X)) := by
  refine ⟨⟨hi,ne,(c.price nz).mono (neg_le_neg sound.x.2)⟩, fun v =>
    ⟨fun _ n => c.lit n ne, fun p hp q arc mem => ?_⟩⟩
  let offset := o.a.lamp.M * (v 0 / b.ann.red / b.ann.pocketUnit)
  refine ((Arc.const (KC.wave (η * offset))).mul
    (c.test.mono m.day (by exact rfl) (d.pane_day sound hp arc mem v))).congr ?_
  intro t ht
  dsimp only
  have h := hi.neg.mul (d.yaw (d.pane_shutter hp (mem ht)) v)
  rw [← mul_assoc, ← KC.wave_add]
  congr 1
  convert KC.wave_add_int (-(η * o.a.lamp.χ (q t))) h using 2
  rw [Book.fly,Lamp.χ,Lamp.χ,d.field.clear.slide_eq]
  unfold offset
  ring

section

open G.Wx
variable {f : Air → K4 → KC} (k : Still b f)
    (cov : Covers (warm b.yr) (o.scopes s τ))
include k cov

omit m in
theorem still_arc {r} (hr : r ∈ o.scopes s τ) {a p} (g : Probe b.ann r a p)
    (hit : ∃ t ∈ delta, b.Lit (b.ann.pocketChart (p t))) :
    Arc (fun t => f (a t) (b.ann.pocketChart (p t))) := by
  obtain ⟨_,hr',g'⟩ := cov.probe hr g
  obtain ⟨sh,mem⟩ := d.warm hr' g' hit
  exact ((k.clear _ (sh _ zero_mem_delta)).box 0 g.arc mem).congr
    fun t ht => ((k.clear _ (sh _ ht)).sky _).symm

theorem still_wide {p} {u : K → Air × K4} (arc : Arc u)
    (mem : Set.MapsTo u delta (disc o.wide p))
    (hit : ∃ t ∈ delta, b.Lit (u t).2) :
    Arc (fun t => Function.uncurry f (u t)) := by
  obtain ⟨a,_,q,g,_,_,e⟩ := m.tiny (arc.fst.pair ((Arc.const 0).pair arc.snd)) (fun t ht => by
    have w : u t ∈ disc o.wide (u 0) := by rw [disc_eq (mem zero_mem_delta)]; exact mem ht
    rw [disc_prod] at w
    rw [disc_prod,disc_prod]
    exact ⟨w.1,mem_disc_self,w.2⟩) hit
  obtain ⟨_,hr,g'⟩ := m.day.probe (by exact rfl) g
  refine (still_arc d k cov hr g' ?_).congr ?_
  · obtain ⟨t,ht,h⟩ := hit
    exact ⟨t,ht,by rw [← (e t ht).2.1]; exact h⟩
  · intro t ht
    dsimp only
    rw [← (e t ht).1,← (e t ht).2.1]
    rfl

theorem Clean.still (c : o.Clean s τ η z) (ne : η ≠ 0) :
    o.Clean s τ η (Function.uncurry f * z) where
  wide := by
    refine ⟨k.lifts.mul c.wide.lifts, fun p u arc mem => ?_⟩
    by_cases hit : ∃ t ∈ delta, b.Lit (u t).2
    · exact (still_wide d m k cov arc mem hit).mul (c.wide.hol p arc mem)
    · refine (Arc.const 0).congr fun t ht => ?_
      have h : z (u t) = 0 := not_ne_iff.mp fun n => hit ⟨t,ht,c.lit n ne⟩
      simp [h]
  lit n := c.lit (right_ne_zero_of_mul n)
  test := by
    intro r hr a p g
    by_cases hit : ∃ t ∈ delta, b.Lit (b.ann.pocketChart (p t))
    · exact ((still_arc d k cov hr g hit).mul (c.test hr g)).congr fun _ _ => mul_left_comm ..
    · refine (Arc.const 0).congr fun t ht => ?_
      have h : z (a t,b.ann.pocketChart (p t)) = 0 := not_ne_iff.mp fun n => hit ⟨t,ht,c.lit n ne⟩
      simp [h]
  price n := c.price (right_ne_zero_of_mul n)

end
omit d m

/-! ### Gate criterion for single-mode insertion -/

variable (o s τ g η z) in
/-- Explicit characterization of the yaw sector of the gated space. -/
structure Packed : Prop where
  clean : o.Clean s τ η z
  axis {x} : g.axis (0,0,x) → ∀ a c, z (a + Pi.single 1 c, x) = z (a,x)
  quiet {x} : x ∈ g.quiet → η ≠ 0 → ∀ a, z (a,x) = 0

include d m in
theorem Packed.still (cov : G.Wx.Covers (G.Wx.warm b.yr) (o.scopes s τ))
    (h : o.Packed s τ g η z) (ne : η ≠ 0) {f} (k : Still b f) :
    o.Packed s τ g η (Function.uncurry f * z) where
  clean := h.clean.still d m k cov ne
  quiet hx _ a := by rw [Pi.mul_apply,h.quiet hx ne,mul_zero]
  axis {x} hx a c := by
    rw [Pi.mul_apply,Pi.mul_apply,h.axis hx]
    by_cases hz : z (a,x) = 0
    · rw [hz,mul_zero,mul_zero]
    obtain ⟨p,l,rfl⟩ := h.clean.lit hz ne
    exact congrArg (· * _) (((k.clear _ l).sky _).trans ((k.clear _ l).sky _).symm)

open scoped Classical
variable [Socket] [FourierTheory]

theorem seat_snowfall (u) {l} (hl : CartInt l) :
    seat (snowfall b η z) u l =
      if l = 0 then KC.wave (η * u.2.1) * z (u.1,u.2.2) else 0 := by
  simp only [seat,snowfall,chi_enc,fourierCoeffZ_const _ hl]
  congr

theorem mode_snowfall (hi : IntK η) (a x) :
    Clock.mode (fun q => snowfall b η z (a,q)) (hail b η) x = z (a,x) := by
  have i : CartInt (hail b η) := by
    rw [hail_eq]
    exact cartInt_enc.mpr ⟨.zero,.zero,hi⟩
  rw [snowfall_eq]
  simpa only [ite_true] using! fourierCoeffZ_waveZ_smul (z (a,x)) i i

variable [IntegrationTheory] [ArcTheory]
variable (valid : g.Valid s.canvas) (axis : ∀ a θ X, g.axis (a,θ,X) ↔ g.axis (0,0,X))
include m valid axis

theorem Packed.play (h : o.Packed s τ g η z) (hi : IntK η) : o.coeff s τ g η z :=
  ⟨m.play hi h.clean,{
    ok := by
      intro u l hl
      rw [seat_snowfall _ hl]
      split
      · subst l; exact fun _ => valid.zero _
      · exact fun n => (n rfl).elim
    axis := by
      rintro ⟨a,θ,x⟩ l hl hx c
      rw [seat_snowfall _ hl,seat_snowfall _ hl]
      split
      · subst l
        dsimp only [PixelSite.shift]
        rw [valid.weight_zero hx,one_mul,h.axis ((axis ..).mp hx)]
      · rw [mul_zero]
    quiet := by
      intro x hx a k
      dsimp only [snowfall]
      by_cases ne : η = 0
      · rw [ne,zero_mul,zero_mul]
      · rw [h.quiet hx ne,mul_zero,mul_zero] }⟩

theorem packed_mode {y} (hy : o.bath s τ g y) (hi : IntK η) :
    o.Packed s τ g η (fun p => Clock.mode (fun q => y (p.1,q)) (hail b η) p.2) := by
  rw [hail_eq]
  refine ⟨m.clean hy.1 hi, ?_, ?_⟩
  · intro x hx a c
    simp only [mode_enc hy.1.1.regular.width.lifts]
    congr 1
    funext θ
    have l := (axis a θ x).mpr hx
    simpa only [valid.weight_zero l,one_mul] using! hy.2.axis .zero l c
  · intro x hx ne a
    have i : CartInt (enc (m := b.page) 0 0 η) := cartInt_enc.mpr ⟨.zero,.zero,hi⟩
    dsimp only
    rw [Clock.mode,funext (hy.2.quiet hx a),fourierCoeffZ_const _ i,ite_eq_right]
    intro h
    exact ne (by simpa using congrArg chi h)

theorem coeff_iff (hi : IntK η) : o.coeff s τ g η z ↔ o.Packed s τ g η z :=
  ⟨fun h => by
      simpa only [mode_snowfall hi] using! packed_mode m valid axis h hi,
    fun h => h.play m valid axis hi⟩

end Office

open Hull Pulse Office

omit [Zoom] in
theorem flurry [AuroraWeatherTheory] [PulseTheory] [ArcTheory] [IntegrationTheory]
    [FourierTheory] [HullTheory] : SnowTheory where
  powder d sound m cov valid axis full dx := {
    extract hy hi := (packed_mode m valid axis hy hi).play m valid axis hi
    stable := coeff_stable full
    fresh hi ne hz := ((coeff_iff m valid axis hi).mp hz).clean.fresh d m sound hi ne
    still hi ne k hz := (coeff_iff m valid axis hi).mpr
      (((coeff_iff m valid axis hi).mp hz).still d m cov ne k)
    echo hi ne hz := Blowing.echo full dx d
      (((coeff_iff m valid axis hi).mp hz).clean.fresh d m sound hi ne)
      (fun k h => (coeff_iff m valid axis hi).mpr
        (((coeff_iff m valid axis hi).mp h).still d m cov ne k)) hz
  }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Engine.flurry

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
