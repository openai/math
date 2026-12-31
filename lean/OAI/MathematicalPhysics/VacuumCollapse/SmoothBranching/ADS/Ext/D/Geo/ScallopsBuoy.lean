module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsForeshore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Shore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.DGeoMeasure

/-!
# Angular coverage across the interface

Construct the beacons in a D year. Also record some routine extent and scale lemmas about its rows.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Shore

open ZoomCalc

open T.Glide DSL Set Signals

/-! ## Highlighting a shallow point -/

namespace Coil

variable [Zoom] {c : Coil}

namespace Tuned

variable (h : c.Tuned)
include h

theorem crest_germ {l m : Launch K} (a : c.Pure l) (e : High (3*c.fee) (m-l)) :
    c.Pure m ∧ c.spindle.center m = c.spindle.center l ∧ LapEq 1 (c.crest m) (c.crest l) := by
  have d : High (2*c.fee) (m 2 - l 2) :=
    (high_pi_iff.mp e 2).mono (by linarith only [h.pattern.fee_pos])
  obtain ⟨y,hy,k⟩ := a
  have g : c.pure y m := by
    have j := d.price.add k
    rwa [sub_add_sub_cancel] at j
  rw [h.height_eq hy k, h.height_eq hy g, (h.labels hy k).center,(h.labels hy g).center]
  refine ⟨⟨_,hy,g⟩,rfl,LapEq.of_high ?_ ExactPrice.one.low⟩
  rw [Chord.H,Chord.H,Chord.crest,Chord.crest, ← sub_div, ← sub_div,
    sub_sub_sub_cancel_right]
  have low : Low 0 (c.chord y).bx :=
    low_const (by kshore [(h.safe hy).bx])
  exact ((d.div low).div h.pattern.diam.low).mono (by rw [sub_zero,sub_self])

variable [Jump] [Locate] {a : Coord K} {x y z : K}

private def Bright (c : Coil) (a : Coord K) : Prop :=
  c.wing.chart.light a = 1 ∧ c.wing.canvas a = 1 ∧ c.wing.shine a.1 = 1 ∧
  0.03*c.ℓ ≤ a.2 ∧ c.crest a.1 ∈ Icc 1e-4 0.0017

private theorem bright
    (f : c.Face a x y z) (hx : |x| ≤ 1e-4*c.diam) (tx : c.taper.hi ≤ x)
    (hy : mirror c.rev ((y-z)/c.ℓ) ∈ Icc 0.034 0.046) : Bright c a := by
  have sq : ((y-z)/c.ℓ)^2 ∈ Icc 0.0011 0.0022 := by
    unfold mirror at hy; split at hy <;> kshore [hy * hy]
  have range : c.crest a.1 ∈ Icc 1e-4 0.0017 := by
    kshore (units := [h.pattern.diam_pos]) [f.parabola h,hx,f.bend_range h * sq]
  obtain ⟨k,g,s⟩ := f.full h (by kshore [C_range c.roof,M_range c.roof,range]) tx
  refine ⟨k,g,s,?_,range⟩
  obtain ⟨v,hv,d⟩ := f.angle h
  by_contra! low
  have p : 0 < v := by kshore [hv.1]
  kshore (units := [h.pattern.ℓ_pos]) [d,hy.1,low * p,hv.2]

omit [Locate] in
private theorem bright_hinge (g : Bright c a) {b} (e : b ∈ disc (3*c.fee) a) :
    c.wing.hinge b = 1 := by
  rw [disc_prod] at e
  obtain ⟨k,_,_,r,t⟩ := g
  have w := h.lit.wavy (zero_lt_one.trans_eq k.symm)
  obtain ⟨p,_,d⟩ := h.crest_germ w.isPure (mem_disc.mp e.1)
  apply (Jump.coil h).hinge_right p
  have low : c.crest b.1 ≤ 0.990 := by kshore [d,t]
  have lap : LapEq c.ℓ b.2 a.2 :=
    .of_high ((mem_disc.mp e.2).mono (by linarith only [h.pattern.fee_pos])) h.pattern.length.low
  rw [switch,Signals.switch,rise_zero (by norm_num) low,mul_zero]
  unfold half
  kshore (units := [h.pattern.ℓ_pos]) [lap,r,lap_unit (h.pattern.χ.price.high h.pattern.buffer_pos)]

private theorem nearby (g : Bright c a) {b}
    (d : c.d.Admit c.b 246 (c.wing.chart.pos a))
    (k : 0 < c.wing.chart.light b) (e : High (3*c.fee) (b.1-a.1)) :
    c.b.level (c.wing.chart.pos b) ≤ 0.002*c.diam ∧
      c.d.Admit c.b 246 (c.wing.chart.pos b) := by
  have m := zero_lt_one.trans_eq g.1.symm
  obtain ⟨_,eq,v⟩ := h.crest_germ (h.lit.wavy m).isPure e
  have wa := h.lit.wavy m
  have wb := h.lit.wavy k
  rw [(h.place_at wa).pos,cart,Dial.admit_pocket h.pattern.regular (h.band wa),pocket_mer] at d
  rw [h.level wb]
  have f : c.pole b = c.pole a := congrArg (mirror c.rev) eq
  refine ⟨?_, (h.sight wb).admit (h.pattern.ap_nudge d ?_)⟩
  · kshore (units := [h.pattern.diam_pos])
      [(h.spot k).cap h.pattern,v,g.2.2.2.2]
  · have j := (h.spot k).near h.pattern
    rw [f] at j
    have t := j.sub ((h.spot m).near h.pattern)
    rwa [sub_sub_sub_cancel_right] at t

theorem highlight [Scanner] {q : Vec K}
    (hz : c.Shows z) (hx : |q 2| ≤ 1e-4*c.diam) (tx : c.taper.hi ≤ q 2)
    (hy : mirror c.rev ((q 3-z)/c.ℓ) ∈ Icc 0.034 0.046)
    (ap : c.d.Ap c.b 246 (q 3)) :
    c.Highlight (c.b.pocketChart q) := by
  have d : |q 3-z| ≤ c.ℓ := by
    unfold mirror at hy; split at hy <;> kshore (units := [h.pattern.ℓ_pos]) [hy]
  have s : c.short z q :=
    ⟨h.pattern.allowanceD (by kshore [hx]),h.pattern.allowanceℓ (by kshore [d])⟩
  have band := h.pattern.band_region (h.pattern.region s)
  have sight := Sight.of_pocket h.pattern.regular band
  have key {u} (k : 0 < c.wing.chart.light u)
      (pos : c.wing.chart.pos u = c.b.pocketChart q) : Bright c u := by
    have w := h.lit.wavy k
    obtain ⟨z',f⟩ := h.face w (pos.symm ▸ sight)
    have eq : z' = z :=
      h.thread.ribbon.separate h.pattern (f.shows h) hz
        (by kshore [d,(f.spot h k).angle,h.pattern.ℓ_pos])
    rw [eq,← h.level w,pos,Cove.level h.pattern.regular band] at f
    exact h.bright f hx tx hy
  exact
    { lamp := by
        obtain ⟨u,f,pos,_⟩ := h.hit hz s
        exact ⟨u,zero_lt_one.trans_eq (h.bright f hx tx hy).1.symm,pos⟩
      full k pos := by
        have g := key k pos
        exact ⟨g.1,g.2.1,g.2.2.1,h.bright_hinge g mem_disc_self,g.2.2.2.2⟩
      hinge k pos _ e := h.bright_hinge (key k pos) e
      nearby k pos := h.nearby (key k pos) (pos.symm ▸ sight.admit ap) }

end Tuned
end Coil

/-! ## D grids and density -/

theorem fine_pos : 0 < fineness := inv_pos.mpr (pow_pos (by norm_num) _)

theorem fine_limit : fineness ≤ 1e-30 := by
  unfold fineness
  have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 128 ≤ 8192)
  exact (inv_anti₀ (by positivity) h).trans (by norm_num)

theorem fine_sq : fineness ^ 2 ≤ 1e-40 * ((2^(10240:ℕ) : ℝ)⁻¹) := by
  rw [fineness, inv_pow, ← pow_mul, show 8192*2 = 6144 + 10240 from rfl,
      pow_add, mul_inv]
  have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 256 ≤ 6144)
  exact mul_le_mul_of_nonneg_right
    ((inv_anti₀ (by positivity) h).trans (by norm_num))
    (inv_nonneg.mpr (pow_nonneg (by norm_num) _))

variable [Request] [Design] [Forecast] [Zoom] {v : Vintage}

namespace Vintage

abbrev len (v : Vintage) (r : Row) := r.ℓ v.dial
abbrev span (v : Vintage) (r : Row) := r.diam v.dial

theorem len_pos (v : Vintage) (r) : 0 < v.len r := v.slip.ℓ_pos r
theorem span_pos (v : Vintage) (r) : 0 < v.span r := v.slip.diam_pos r

theorem span_sq (v : Vintage) (r) : v.span r = v.len r ^ 2 :=
  (v.slip.sq_ℓ r).symm

theorem pattern_span (v : Vintage) (r) : (v.pattern r).diam = v.span r :=
  v.slip.pattern_diam v.ann r

theorem Fresh.valid (h : v.Fresh) (r) : (v.pattern r).Valid :=
  h.seq.valid h.regular r

namespace Grid

variable {r : Row} {g : Comb} {p} (h : v.Grid r g p)
include h

theorem fine : g.v ≤ 1e-29 * v.len r := by
  change _ ≤ _ * r.ℓ v.dial
  kshore (units := [v.len_pos r]) [fine_limit,h.v_bounds.2]

theorem square : (g.v / v.len r)^2 ≤ 1e-39 * fuzz := by
  rw [← fuzz_real]
  have t : g.v / v.len r ∈ Icc 0 (2 * K.real fineness) := by
    kshore (units := [v.len_pos r]) [h.v_bounds.2,h.pos]
  kshore [fine_sq,t * t,t * fine_pos]

theorem aligned :
    Comb.Aligned (v.pattern r) (v.Has r) Prod.snd (fun i => p i.1 i.2) := by
  have f {a b y z} (ha : v.Has r (a,false)) (hb : v.Has r (b,true))
      (fy : (p a false).Shows v.ann false y) (gz : (p b true).Shows v.ann true z)
      (d : |y-z| ≤ 10*v.len r) : False := by
    kshore [d,h.apart ha.1 ha.2 hb.1 hb.2 fy gz,v.len_pos r]
  rintro ⟨_,e⟩ ⟨_,i⟩ y z ha hb fy gz d
  cases e <;> cases i
  · rfl
  · exact (f ha hb fy gz d).elim
  · exact (f hb ha gz fy ((abs_sub_comm z y).trans_le d)).elim
  · rfl

end Grid
end Vintage

namespace Layout

variable (b : Layout v) {a : Year.Cell} {r : Row}

theorem template (h : row a = r) (crop e) :
    (b.coil crop a e).toPattern = v.pattern r :=
  congrArg v.pattern h

theorem taper (h : row a = r) (crop e) :
    (b.coil crop a e).taper = r.taper v.dial crop := by subst r; rfl

theorem len (h : row a = r) (crop e) : (b.coil crop a e).ℓ = v.len r := by subst r; rfl

theorem span (h : row a = r) (crop e) : (b.coil crop a e).diam = v.span r := by
  rw [b.template h,v.pattern_span]

end Layout

namespace Wiring

variable [Widget] [VisorTheory] [Jump] [Locate] [Scanner] [ElemTheory] (b : Wiring v)

private theorem buoys : ∃ f, Buoys b f := by
  have m := b.grid .low
  have hp := b.fresh.valid .low
  have d := m.display (fun h => by cases h)
  have s : ∀ i, v.Has .low i → i ∈ v.cells ×ˢ Finset.univ :=
    fun _ h => Finset.mem_product.mpr ⟨h.1,Finset.mem_univ _⟩
  obtain ⟨f,hf⟩ := Comb.slices hp m.toGood d s m.aligned
    (j:=246) (a:=0.04) (b:=0.002) (c:=0.004) (by norm_num)
    (show (190 : K) ≤ 246 by norm_num) (by norm_num)
    (by
      change _ ≤ _ * v.len .low
      kshore [m.fine,v.len_pos .low])
    (by norm_num) (by norm_num) (low_const (by kshore))
  refine ⟨fun a e => f (a,e), ?_⟩
  refine ⟨fun _ _ => (hf.blind _).toUniformZ, fun _ _ => hf.turn _, fun _ _ => (hf.blind _).range,
    ?_, ?_, ?_⟩
  · intro y hy
    exact (Finset.sum_product _ _ _).symm.trans
      (hf.sum (hy.mono hp.Δ_pos.le (by norm_num)))
  · intro a e y h
    have g := hf.support h
    exact ⟨g.2.1.1,g.2.1.2,g.1⟩
  · intro a e y h q x u
    obtain ⟨ap,⟨ha,r⟩,z,hz,k⟩ := hf.support h
    change row a = _ at r
    change |(y-z) / v.len .low - mirror e _| ≤ _ at k
    change |q 3-y| ≤ _ * v.len .low at u
    refine (b.tuned false ha e).highlight (z:=z) hz ?_ ?_ ?_ ?_
    · rw [b.span r]
      exact x
    · rw [b.taper r]
      change -0.1*v.dial.Ldiam ≤ _
      kshore [x]
    · rw [b.len r]
      change mirror e _ ∈ _
      cases e <;> simp only [mirror, Bool.false_eq_true, ite_true, ite_false] at k ⊢ <;>
        kshore (units := [v.len_pos .low]) [u,k]
    · exact hp.ap_nudge ap (hp.allowanceℓ (by change _ ≤ _ * v.len .low; kshore [u]))

end Wiring

omit [Request] [Design] [Forecast] [Zoom] in
theorem makeBeacons [VisorTheory] [Jump] [Locate] [Scanner] [ElemTheory] : Beacons where
  buoys _ := Wiring.buoys _

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Geo.makeBeacons

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo
