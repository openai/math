module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Launcher.Weather
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.BigZ

/-!
# Calibrating a palette

Wrap up the chirp and apply the geometry at one color. Given a solid
chart (with e.g. the claimed bounds on the Jacobian determinant), and
given the chirp conditions checked throughout, we get full calibration.
Some accuracy in comparing with the ideal orbit is used, e.g. at long
dates. Finally to implement the lamps of the relay we need our
frequency stamps: pricing and rounding conditions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Launcher

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped ZoomCalc.KGrow
open ZoomCalc Geod DSL Ops Set
open scoped Matrix
open scoped Grease

variable [Zoom]

def Mold.siren (f : Mold K) (z : Param K) : Shaft :=
  f.shaft (f.r.encode z).1 (f.label z)

/-- A few more requirements on a cool palette. -/
structure Sounding (f : Mold K) (z : Param K) : Prop where
  metric : -(f.g (f.place z)).det ∈ Icc f.r.p f.r.p⁻¹
  ringing : Ringing f.r.p (f.siren z) (f.r.encode z).2
  twist : ExactPrice 0 ((f.siren z).twist / (f.siren z).tv)
  kappa : Price 0 ((f.siren z).kappa / (f.siren z).tv)

structure Grand (p : Palette) (σ w : ℝ) : Prop extends Cool p σ w where
  tiny : p.r.p ≤ 1 / 10^8
  thickness : p.r.s ≤ 1
  sound (v) {z} : z ∈ Course.sheet p.r.p → Sounding (p.mix v) z
  solid : Solid p
  plot (v) : ∃ e d, e ≤ 1 ∧ (p.mix v).course.Ready p.r.p p.r.copy e d

theorem sheet_band {p} (hp : (0:K) < p) : Course.sheet p ⊆ band p :=
  fun _ h => ⟨⟨by linarith only [hp,h.1.1], by linarith only [hp,h.1.2]⟩,
    h.2.trans (by norm_num)⟩

theorem sheet_back {f : Mold K} (r : f.r.OK) {z} (h : z ∈ Course.sheet f.r.p) :
    back f z ⊆ Course.sheet f.r.p := by
  rintro y ⟨e,m⟩
  have a := (r.start_abs (z.1 1)).trans (by norm_num : (0.5:K) ≤ 1.158)
  exact ⟨e.symm ▸ h.1, abs_le.mpr
    ⟨(le_min (abs_le.mp a).1 (abs_le.mp h.2).1).trans m.1,
      m.2.trans (max_le (abs_le.mp a).2 (abs_le.mp h.2).2)⟩⟩

theorem abs_j {f : Mold K} (hp : 0 < f.r.p) (l) : |f.guide.j l 0| = f.r.p := by
  change |f.r.copy.sign * _| = _
  cases f.r.copy <;> simp [Copy.sign,abs_of_pos hp]

namespace Grand
variable [ArcTheory] [ElemTheory] [Drizzle.Theory] [ShootAPI]
  {p : Palette} {σ w : ℝ} (g : Grand p σ w) (v : K)
include g

omit [ShootAPI] in
theorem frame {u} (pay : w + σ ≤ u) : Framed (p.mix v) u :=
  g.framed pay (g.solid v)

variable {z} (h : z ∈ Course.sheet p.r.p)
include h

omit [ArcTheory] [ElemTheory] [Drizzle.Theory] [ShootAPI] in
theorem inset : z ∈ field p.r.p := sheet_field g.p_pos h

theorem secure : Secure p.r.p ((p.mix v).siren z) (p.r.encode z).2 := by
  have b := g.burn v (g.inset h)
  have r := g.frame v le_rfl
  exact {
    pos := g.p_pos
    tiny := g.tiny
    price := g.grain
    lo := b.lit.lo
    j := abs_j (f := (p.mix v)) g.p_pos _
    ready := by
      intro t m
      obtain ⟨y,j,e⟩ := parse_back (f := (p.mix v)) m
      have k := field_back g.toOK (g.inset h) j
      obtain ⟨_,d⟩ := r.safe k
      rw [e] at d
      exact ⟨_,_,d,r.fringe (g.inset h),b.lit.axes⟩
    metric := by
      change -((p.mix v).g ((p.mix v).guide.Z ((p.mix v).r.encode z))).det ∈ _
      rw [r.match_place (g.inset h)]
      exact (g.sound v h).metric
    jac := by
      intro t m
      obtain ⟨y,j,e⟩ := parse_back (f := (p.mix v)) m
      have k := r.jac_box r.sound (sheet_back g.toOK h j)
      rw [e] at k
      exact k
    rings := by
      intro t m
      obtain ⟨y,j,e⟩ := parse_back (f := (p.mix v)) m
      have k := (g.sound v (sheet_back g.toOK h j)).ringing
      rw [Mold.siren,e,Mold.label,j.1] at k
      exact k
  }

variable [LensTheory]

theorem square (r) :
    0 < (p.half r v).square (p.r.encode z) ∧
    ExactPrice (2 * -σ) ((p.half r v).square (p.r.encode z)) := by
  have k : ExactPrice (-σ) ((p.mix v).siren z).tv := by
    rw [Mold.siren,Mold.tv]
    change ExactPrice (-σ) (p.r.k / p.r.s)
    zprice [g.laser,g.spin]
  exact (g.secure v h).square k

variable [GenericTheory] [ShaftAPI] [IntegrationTheory]

theorem stamp (r) :
    Stamped p.r.p (p.half r v).shot (p.r.encode z) :=
  (g.secure v h).stamped ((g.frame v le_rfl).token h r) (Eq.refl maskQ)
    (Eq.refl maskP) (Eq.refl (p.r.p^8)) (g.sound v h).twist (g.sound v h).kappa

theorem bare_stamp (r) :
    Stamped p.r.p (p.half r v).bare.shot (p.r.encode z) :=
  (g.secure v h).stamped ((g.frame v le_rfl).bare_token h r) (Eq.refl maskQ)
    (Eq.refl maskP) (Eq.refl (p.r.p^8)) (g.sound v h).twist (g.sound v h).kappa

end Grand

open ZoomCalc.Cart ZoomCalc.BigZ in
theorem Printed.time [ArcTheory] [ShootAPI] [GenericTheory]
    {f : Mold K} {u} (m : Printed f u) {e d}
    (r : f.course.Ready f.r.p f.r.copy e d) (he : e ≤ 1)
    {z} (h : z ∈ band f.r.p) :
    ExactPrice 0 (f.guide.heading (f.r.encode z) 0) := by
  have i := band_field m.rig.p_pos h
  let s : K := if f.r.south then -1 else 1
  have a : ExactPrice 0 s := by unfold s; split <;> zprice []
  have c : HolAt f.course z := ⟨_,r.temper.choose_spec _ h⟩
  have v : difZ f.place z (0,1) 0 = s * (difZ f.course z (0,1)).1 := by
    rw [←(((m.holPlace i).hasDifZ (0,1)).apply 0).difZ]
    have D := (HasDifZ.const s).mul (c.hasDifZ (0,1)).fst
    simp only [zero_mul,zero_add] at D
    exact (D.congr (.of_forall fun x => (flip_date f.r.south (cart _ (f.course x))).symm)).difZ
  have b : ExactPrice 0 (difZ f.course z (0,1)).1 := by
    have k := (r.var z (0,1) h (size_prod_le (by simp [size_zero]) (by simp [size_k]))).trans he
    have j := (size_fst_le _).trans k
    rw [size_k] at j
    change |_ - (0 + K.sqrt 27 * 1)| ≤ _ at j
    refine ⟨?_,?_⟩
    · have t := Price.one.of_abs_le (j.trans (by simp))
      have k : Price 0 (0 + K.sqrt 27 * (1:K)) := by zprice []
      simpa using t.add k
    exact box_low (by zprice []) zero_le_one (by
      linarith only [(abs_le.mp j).1, show (2:K) ≤ K.sqrt 27 by kgrow []])
  rw [m.heading i,Pi.smul_apply,smul_eq_mul,v]
  zprice [a,b,Taut.pace_price f.r (z.1 1)]

/-! ## Dressing -/

open Stave Weft

/-- Pricing conditions collected to wrap up this wing.
Our analytic costs are `σ` (from layer thickness scale) and `w` (metric).
The paint has additional width needs. -/
structure Dress (p : Palette) (σ w : ℝ) (k : Wick K) (mesh : K) (r : Gear) : Prop
    extends Grand p σ w where
  pay : w + σ ≤ bid r
  tiled : r.tiled = true
  allowance : σ ≤ r.η / 100
  allowance_cost : 0 ≤ r.cost
  port : p.r.p ^ 8 = r.port
  offset : 0 ≤ r.offset
  tau : ExactPrice r.pitch k.tau
  tau_pos : 0 < k.tau
  tau_small : 10 ≤ k.tau⁻¹
  stitch : 0 ≤ r.stitch
  thread : ExactPrice r.stitch mesh
  mesh_pos : 0 < mesh
  snap (v) : Snapped (p.mix v) k r.ratio mesh
  wide : Low (ask r) p.r.w
  ν : Low (ask r) p.r.ν

namespace Dress

variable {p : Palette} {σ w : ℝ} {k : Wick K} {mesh} {r : Gear}
    (d : Dress p σ w k mesh r)
include d

theorem bid : 0 ≤ bid r := (add_nonneg d.price d.cost).trans d.pay

theorem gap : Relay.bid r ≤ ask r := by
  have b := (le_div_iff₀ (by positivity : (0:ℝ)<10^75)).mp d.bid
  rw [zero_mul] at b
  exact div_le_div_of_nonneg_left b (by positivity) (by norm_num)

theorem fee : σ ≤ ask r := le_trans (le_add_of_nonneg_left d.price) (d.pay.trans d.gap)

theorem ask_price : 0 ≤ ask r := d.bid.trans d.gap

theorem paid : k.net.Paid r.stitch (ask r) := by
  have i : ExactPrice 0 p.r.ℓ :=
    ⟨d.lean,box_low (by zprice [d.grain]) (mul_nonneg (by norm_num) d.p_pos.le) d.pitch.1⟩
  apply (d.snap 0).mask.paid d.stitch d.mesh_pos d.thread
  · change Price _ (Matrix.diagonal ![_,_,(2*K.pi*p.r.ℓ*p.r.s)⁻¹])
    suffices ∀ {x : Launch K}, Price (-ask r) x → Price (-ask r) (Matrix.diagonal x) from
      this (by zprice [d.fee,d.ask_price,d.spin,i])
    intro x h a b
    rw [Matrix.diagonal_apply]
    split; exact h _; zprice []
  · change Low _ (Matrix.diagonal ![_,_,(2*K.pi*p.r.ℓ*p.r.s)⁻¹]).det
    simp only [Matrix.det_diagonal,Fin.prod_univ_three,Matrix.cons_val]
    zprice [d.cost,d.ask_price,d.spin,i]

theorem grid (v l) : (p.half k v).bare.Grid r l := by
  have m : (p.half k v).bare.shot.mesh l = k.net.matrix := k.net.mesh l
  exact
    ⟨by rw [m]; exact d.paid.price,
     by rw [m]; exact d.paid.det,
     fun _ => by rw [m]; exact k.net.knit_add _ _⟩

theorem fit (v) : (p.half k v).bare.BaseFit r where
  hit := rfl
  origin := rfl
  window := rfl
  tau_pos := d.tau_pos
  tau := d.tau
  port := d.port
  port_pos := pow_pos d.p_pos _
  port_small := le_trans (pow_le_pow_left₀ d.p_pos.le d.tiny _) (by norm_num)
  port_low := (d.grain.low.pow 8).mono (by
    simpa using le_min d.ask_price (div_nonneg d.offset (by norm_num : (0:ℝ)≤100)))
  plain e := by rw [d.tiled] at e; cases e
  bias l := (d.bias v l).mono (neg_nonpos.mpr d.bid)

variable [ArcTheory] [ElemTheory] [Drizzle.Theory] [ShootAPI]
  [GenericTheory] [LensTheory] [ShaftAPI] [IntegrationTheory]

theorem seat (v) {z} (h : z ∈ Course.sheet p.r.p) :
    (p.half k v).bare.Seat r (p.r.encode z) := by
  obtain ⟨_,_,e,i⟩ := d.plot v
  have g := d.frame v d.pay
  have a := g.bare_token h k
  exact {
    pos := a.pos
    guide := a.guide
    fringe := a.fringe
    center := (d.bare_stamp v h k).center d.ask_price
      (by linarith only [d.cost,d.allowance]) d.allowance_cost
    time := (g.time i e (sheet_band d.p_pos h)).low.mono d.ask_price
    square := fun _ =>
      let j := d.square v h k
      ⟨j.1,j.2.low.mono (by linarith only [d.cost,d.ask_price])⟩
    space := by
      change Price 0 (Fin.tail ((p.mix v).guide.Z ((p.mix v).r.encode z)))
      rw [g.match_place (d.inset h)]
      exact (d.burn v (d.inset h)).range
  }

theorem groom (v) : (p.half k v).Groom r := by
  obtain ⟨_,_,e,i⟩ := d.plot v
  have g := d.frame v d.pay
  have c := g.cinch k
  refine c.groom (d.solid v) (fun h => i.periodic (sheet_band d.p_pos h))
    d.ask_price d.tiled (d.fit v) ?_ (d.grid v)
    (fun _ _ h => g.dub (d.snap v) h _) (growth c d.thickness i e d.tau_small)
  rintro a ⟨_,h,b⟩
  rw [← d.encode_parse a]
  exact d.seat v (c.sheet (lt_of_lt_of_le (by simpa using K.real_strictMono h) b))

variable [TransferTheory] [FilterTheory]

theorem broad : Half.Broad r (p.half k) :=
  d.toLamp.broad d.lifts d.pay (d.clip (d.pay.trans d.gap))
    d.ask_price d.wide d.ν d.paid d.groom

omit [GenericTheory] [ShaftAPI] in
theorem sharp : Half.SharpThrough r (p.half k) :=
  d.toCool.sharp d.solid d.allowance k

omit [GenericTheory] [ShaftAPI] [IntegrationTheory] [TransferTheory] [FilterTheory] d in
theorem duo {pair : Bool → Palette} (h : ∀ i, Dress (pair i) σ w k mesh r)
    (side : ∀ i, (pair i).r.south = i) (v) :
    Half.Duo r (fun i => (pair i).half k v) :=
  Framed.duo (g := fun i => (pair i).mix v) (h false).tiled
    (fun i => (h i).frame v le_rfl) side (fun i => (h i).snap v)

end Dress

/-! ## Wax

Tight probing of poses near a haze encounter.
We take the same ruler as for ordinary weather. Cut down
the input motion to protect both angular margins. Through this
shape we can even keep arcs and brightness of markers.
The corresponding region of pin motion can then be stated
in positional chart coordinates.
-/

open Drizzle Heel

def slip (r : Rig K) (a b : K) : Prop :=
  High 0 ((b-a)/(|r.lo a|+r.w)) ∧ High 0 ((b-a)/(|r.hi a|+r.w))

private theorem slips {w : K} (hw : 0 < w) {f : K → K} {a b c : K}
    (e : |f b - f a| = |b-a|)
    (h : High 0 ((b-a)/(|f a|+w))) (k : High 0 ((c-a)/(|f a|+w))) :
    High 0 ((c-b)/(|f b|+w)) := by
  have i : 0 < |f a|+w := by positivity
  have j : 0 < |f b|+w := by positivity
  have d := h.abs_lt (show Low 0 (1/2:K) by zprice [])
  rw [abs_div,abs_of_pos i,div_lt_iff₀ i, abs_of_pos (by norm_num : (0:K)<1/2)] at d
  have p : Price 0 ((|f a|+w)/(|f b|+w)) :=
    (Price.ofNat 2).of_le (by positivity)
      ((div_le_iff₀ j).mpr (by
        linarith only [abs_sub_abs_le_abs_sub (f a) (f b), abs_sub_comm (f a) (f b), d,e]))
  have m := (k.sub h).mul_price p
  rwa [← sub_div,sub_sub_sub_cancel_right,←mul_div_assoc,div_mul_cancel₀ _ i.ne',
    add_zero] at m

namespace Taut
variable {r : Rig K} {σ : ℝ} (o : Taut r σ) {t : ℝ}

def skid (t : ℝ) : Skid := fun x y =>
  (calm r t).skid o.ruler x y ∧ slip r (x.2 1) (y.2 1)

abbrev court (t : ℝ) := cloud (calm r t).grid (o.skid t)

theorem mem {e a} :
    a ∈ o.court t e ↔ o.run t e a ∧ slip r (e.2.1 1) (a.2.1 1) :=
  ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

theorem sub (e) : o.court t e ⊆ o.box t e :=
  fun _ h => (o.mem.mp h).1

theorem here (e) : e ∈ o.court t e :=
  o.mem.mpr ⟨Profile.here,by simp [slip]⟩

theorem pair {e a b} (h : a ∈ o.court t e) (k : b ∈ o.court t e) :
    b ∈ o.court t a := by
  obtain ⟨i,m,n⟩ := o.mem.mp h
  obtain ⟨j,u,v⟩ := o.mem.mp k
  refine o.mem.mpr ⟨(Profile.run.symm i).trans j,
    slips o.w_pos ?_ m u, slips o.w_pos ?_ n v⟩
  · simp [Rig.lo]
  · rw [Rig.hi,Rig.hi,sub_sub_sub_cancel_left,abs_sub_comm]

def sheen (ht : 0 ≤ t) (e : Step) : Sweep Step :=
  { o.shape ht e with U := o.court t e, self := o.here _ }

variable [ArcTheory] [ElemTheory] (ht : 0 ≤ t)
  {e : Step} (zone : r.Zone 44 1.149 (r.parse e.2))

theorem tint (zone : r.Zone 44 1.149 (r.parse e.2)) (k : Low t r.ν) :
    Tint r ((o.sheen ht e).min 0 le_rfl) Prod.snd := by
  have m := o.inside_mono zone.angle (by norm_num : (0:K) ≤ 44)
  exact Tint.relative
    ⟨Hol.id.snd,fun h => (o.holds ht e).snd.cost (o.sub e h)⟩ k o.w_pos
    (ge_trans m.1 (by simp)) (ge_trans m.2 (by simp))
    (fun _ i => (o.mem.mp i).2)

omit [ArcTheory] [ElemTheory] in
theorem down {s} (k : s ≤ t) (e) : o.box t e ⊆ o.box s e := by
  intro a h
  obtain ⟨i,j⟩ := o.run_iff.mp h
  exact o.run_iff.mpr ⟨i.mono k,j.mono k⟩

include ht zone in
theorem edge {a} (h : a ∈ o.box t e) :
    High t (r.parse a.2 - r.parse e.2) ∧ r.parse a.2 ∈ Course.sheet r.p := by
  have m := Court.of_sheet o.p_pos (o.sheet zone (by norm_num) (by norm_num))
  have j := (o.neighbor (a:=a) (v:=e.1) ht m
    (by unfold dial;rw [o.encode_parse];exact h)).2.1
  refine ⟨j, ?_⟩
  have b : |(r.parse a.2).1 1 - (r.parse e.2).1 1| < |0.1*r.p| :=
    ((j.mono ht).fst.apply 1).abs_lt (by zprice [o.grain])
  have c : |(r.parse a.2).2 - (r.parse e.2).2| < |0.009| := (j.mono ht).snd.abs_lt (by zprice [])
  obtain ⟨l,k⟩ := o.lane zone.angle (by norm_num)
  rw [abs_of_pos (mul_pos (by norm_num) o.p_pos)] at b
  rw [abs_of_pos (show (0:K)<0.009 by norm_num)] at c
  exact ⟨⟨by linarith only [l,o.p_pos,(abs_lt.mp b).1],
      by linarith only [k,o.p_pos,(abs_lt.mp b).2]⟩,
    by linarith only [zone.time,(abs_sub_abs_le_abs_sub _ _).trans_lt c]⟩

end Taut

theorem glow_pos {x : K} (h : Bright x) : 0 < x :=
  let ⟨_,i,j⟩ := h
  lt_of_lt_of_le (by simpa using K.real_strictMono i) j

theorem stay_bright {x y : K} (h : Bright x) (k : High 0 (y-x)) : Bright y := by
  obtain ⟨r,i,j⟩ := h
  have z := half_pos i
  refine ⟨r/2,z,?_⟩
  have l : Low 0 (K.real (r/2)) := by zprice [z]
  have a := k.abs_lt l
  rw [abs_of_pos ((by simpa using K.real_strictMono z): (0:K)<K.real (r/2)),map_div₀,map_ofNat] at a
  rw [map_div₀,map_ofNat]
  linarith only [j,(abs_lt.mp a).1]

def Palette.shots (p : Palette) (k : Wick K) := fun v => (p.half k v).shot
def Palette.charts (p : Palette) (k : Wick K) := fun v => (p.half k v).wing.chart
def Palette.pin (p : Palette) (v : K) (z : Param K) : Room.Pin := (v,(p.mix v).place z)

def Palette.sheets (p : Palette) : Set Step :=
  {a | p.r.parse a.2 ∈ Course.sheet p.r.p}

section
variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
  [LensTheory] [ShaftAPI] [ShootAPI] [Drizzle.Theory]
  {p : Palette} {σ w : ℝ} (g : Grand p σ w) (k : Wick K)
include g

namespace Grand

theorem poses {a} (h : a ∈ p.sheets) : Stamped p.r.p (p.shots k a.1) a.2 := by
  rw [← g.encode_parse a.2]
  exact g.stamp _ h k

theorem steps {a} (h : a ∈ p.sheets) {s} (m : s ∈ uIcc 0 a.2.2) :
    Stamped p.r.p (p.shots k a.1) (a.2.1,s) := by
  let f := p.mix a.1
  have r : f.r.encode (f.r.parse a.2) = a.2 := g.encode_parse _
  obtain ⟨y,i,j⟩ := parse_back (f:=f) (b:=f.r.parse a.2) (s:=s) (r.symm ▸ m)
  rw [r] at j
  rw [←j]
  exact g.stamp _ (sheet_back g.toOK h i) k

theorem spry {U} (sub : U ⊆ p.sheets) : Spry (p.shots k) U where
  screen _ i _ j := (g.steps k (sub i) j).screen
  inv _ i _ j := (g.steps k (sub i) j).inverse
  ds _ i _ j := (g.steps k (sub i) j).dif
  q := .const maskQ
  p := .const maskP
  opt := ⟨0,fun _ i => (g.poses k (sub i)).opt⟩
  core := ⟨0,fun _ i => (g.poses k (sub i)).core⟩
  charge := ⟨0,fun _ i => (g.poses k (sub i)).charge⟩
  rate := ⟨0,fun _ i => (g.poses k (sub i)).rate⟩
  ratio _ i := (g.poses k (sub i)).ratio

omit [GenericTheory] [IntegrationTheory] [ShaftAPI] in
theorem cinch (v) : Cinch p.r (p.courses v) (p.half k v) :=
  (g.frame v le_rfl).cinch k

omit [GenericTheory] [IntegrationTheory] [ShaftAPI] in
theorem chart_post {a} (h : a ∈ p.sheets) :
    pin (p.charts k) a = post (pose p.guides) a ∧
    post (pose p.guides) a = p.pin a.1 (p.r.parse a.2) := by
  have i : pose p.guides a = (p.mix a.1).place (p.r.parse a.2) := by
    have j := (g.cinch k a.1).guide h
    rw [g.encode_parse] at j
    exact j
  exact ⟨Prod.ext rfl (((g.cinch k a.1).pos_parse h).trans i.symm), Prod.ext rfl i⟩

theorem fast {v a} (h : Bright ((p.half k v).light a)) :
    Price 0 ((p.half k v).shot.rate a) ∧ p.r.p ≤ (p.half k v).shot.rate a :=
  let j := g.cinch k v
  let i := g.poses k (a:=(v,a)) (j.sheet (by rw [j.ink_light (glow_pos h)]; exact one_pos))
  ⟨i.rate.price,i.low⟩

end Grand
end

/-- Wax tests for one wing. `solo` is a consequence of the ordinary
width-margin criteria, coming separately from the lens API. -/
structure Glaze (p : Palette) (σ w t : ℝ) (k : Wick K) (mesh : K) (r : Gear) : Prop
    extends Dress p σ w k mesh r where
  pos : 0 ≤ t
  guard : Low t p.r.ν
  fee_wax : fee (bid r) ≤ r.pitch / 3
  cap : r.cap = 0
  solo : ∃ u, ∀ v, Lens.Shot.Solo u r (p.shots k v)

namespace Glaze

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
  [LensTheory] [ShaftAPI] [ShootAPI] [Drizzle.Theory]
  {p : Palette} {σ w t : ℝ} {k : Wick K} {m} {r : Gear} (g : Glaze p σ w t k m r)
include g

theorem trim {U} (sub : U ⊆ p.sheets) (silk : Silk p.edges (apron (bid r) U)) :
    Drizzle.Trim (bid r) p.guides p.edges r (p.shots k) U where
  pay := g.fee_wax
  cap := g.cap
  guide a h := by
    refine ⟨_,le_rfl,Drizzle.units,?_⟩
    rw [← g.encode_parse a.2]
    exact g.ready g.pay a.1 (g.inset (sub h))
  fringe a _ := ⟨_,le_rfl,g.fringe g.pay a.1 _⟩
  silk := silk
  spry := g.spry k sub
  overlay _ := ⟨rfl,rfl,rfl,rfl⟩
  tau _ _ := Eq.refl k.tau
  port _ _ := Eq.refl (p.r.p ^ 8)

variable {short : Bool} {e : Step} (lit : Bright ((p.half k e.1).haze short e.2))

include lit

section
omit [GenericTheory] [IntegrationTheory] [ShaftAPI]

theorem zone : p.r.Zone 44 1.149 (p.r.parse e.2) := (g.cinch k _).haze_clear (glow_pos lit)

theorem area : e ∈ p.sheets := g.sheet (g.zone lit) (by norm_num) (by norm_num)

theorem street_pin : pin (p.charts k) e = p.pin e.1 (p.r.parse e.2) :=
  let i := g.chart_post k (g.area lit)
  i.1.trans i.2

theorem fires {a} (h : a ∈ g.court t e) : Bright ((p.half k a.1).haze short a.2) :=
  stay_bright lit (((g.tint g.pos (g.zone lit) g.guard).haze g.toTaut).cost h)

theorem ink {a} (h : a ∈ g.court t e) : 9 / 10 ≤ (p.shots k a.1).ink a.2 := by
  change _ ≤ (p.half k a.1).ink _
  rw [(g.cinch k a.1).ink_haze (glow_pos (g.fires lit h))]
  norm_num

omit lit g [ArcTheory] [ElemTheory] [LensTheory] [ShootAPI] [Drizzle.Theory] in
theorem tile (p : Palette) (k : Wick K) {b : Heel.Path} (h : Arc b) :
    Arc (fun t => (p.half k (b t).1).fringe.tile (b t).2.1) := by
  change Arc (fun t => p.r.k * ((b t).2.1 2 / p.r.s))
  simp only [div_eq_mul_inv]
  exact (Arc.const _).mul ((h.snd.fst.apply _).mul (.const _))

end

variable [TransferTheory] [FilterTheory]
  (sky : Weather p t e.1 (p.r.parse e.2))
include sky

theorem along {b : Heel.Path} (h : Arc b) (i : MapsTo b delta (g.court t e)) :
    Lens.Shot.Along r (fun u => p.shots k (b u).1) (fun u => (b u).2) := by
  let q := min t w
  have a := le_min g.pos g.price
  have j : Weather p q e.1 (p.r.parse e.2) := by
    unfold q
    rcases le_total t w with l|l
    · rwa [min_eq_left l]
    · rw [min_eq_right l]; exact g.normal _ _
  have c := Court.of_sheet g.p_pos (g.area lit)
  have f := g.flight a c j
  have s := g.silk a c j
  have E : dial p.r e.1 (p.r.parse e.2) = e := Prod.ext rfl (g.encode_parse _)
  rw [E] at f s
  have pay : q + σ ≤ bid r := le_trans (add_le_add_left (min_le_right ..) σ) g.pay
  have sub : g.box q e ⊆ p.sheets := fun _ y => (g.edge a (g.zone lit) y).2
  have tray := g.trim sub (s.mono (g.covers pay e))
  have map : MapsTo b delta (g.box q e) :=
    fun _ y => g.down (min_le_left ..) e (g.sub e (i y))
  obtain ⟨_,solo⟩ := g.solo
  exact f.along (g.enough pay) tray h map map (fun _ y => g.ink lit (i y)) solo

theorem arc {b : Heel.Path} (h : Arc b) (i : MapsTo b delta (g.court t e)) :
    Hazy r (fun u => p.half k (b u).1) short (fun u => (b u).2) := by
  have c := g.tint g.pos (g.zone lit) g.guard
  have mesh (u) : (p.half k (b u).1).shot.mesh (b u).2.1 = k.net.matrix := k.net.mesh _
  exact {
    toAlong := g.along lit sky h i
    plus := c.plus.hol.arc h i
    minus := c.minus.hol.arc h i
    shine := c.shine.hol.arc h i
    canvas := (c.canvas g.toTaut).hol.arc h i
    hinge := c.hinge.hol.arc h i
    fires := fun _ j => g.fires lit (i j)
    haze := (c.haze g.toTaut).hol.arc h i
    light := (c.light g.toTaut).hol.arc h i
    mark := (c.mark g.toTaut).hol.arc h i
    mesh := fun _ => by simp only [mesh]; exact .const _
    meshDet := fun _ u _ => by simp [mesh,g.paid.det.ne_zero]
    fine := fun _ d => by
      have diff (x) : difZ k.net.fine x d = k.net.fine d := by
        have a := (HasDifZ.const k.net.tweak).dotZ ((HasDifZ.const k.net.frame).mulVecZ
          (HasDifZ.id (x:=x) (v:=d)))
        simp only [Matrix.zero_mulVec,zero_add,zero_dotProduct] at a
        exact a.difZ
      change Arc (fun u => difZ k.net.fine (b u).2.1 d)
      simp only [diff]; exact .const _
  }

omit [GenericTheory] [ShaftAPI] in
theorem ticket {goal : Set Room.Pin}
    (near : ∀ x ∈ goal, (calm p.r t).grid.near (pin (p.charts k) e) x)
    (cut : ∀ v z, z ∈ Course.sheet p.r.p → High t (z-p.r.parse e.2) →
      (calm p.r t).grid.near (pin (p.charts k) e) (p.pin v z) →
      (p.pin v z ∈ goal ↔ slip p.r (e.2.1 1) (z.1 1))) :
    Ticket (calm p.r t).grid (g.skid t) (p.charts k) e goal := by
  have E := g.area lit
  have h := g.trust g.solid g.pos E sky
  rw [show dial p.r e.1 (p.r.parse e.2) = e from Prod.ext rfl (g.encode_parse _)] at h
  rw [(g.chart_post k E).1] at near cut
  have j {a} := g.edge g.pos (g.zone lit) (a:=a)
  exact h.ticket {
    near := near
    sub := g.sub _
    self := g.here _
    pair := fun _ i _ k => g.pair i k
    pos := fun _ i => congrArg Prod.snd (g.chart_post k (j (g.sub e i)).2).1
    iff_mem := by
      intro a i
      obtain ⟨d,l⟩ := j i
      have m := h.near i
      rw [(g.chart_post k l).2] at m ⊢
      rw [cut _ _ l d m, g.mem]
      exact (and_iff_right i).symm
  }

end Glaze

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Launcher
