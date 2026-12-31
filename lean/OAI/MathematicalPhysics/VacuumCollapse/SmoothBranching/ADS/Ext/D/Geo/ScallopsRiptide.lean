module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsJump
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsPulse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Shore

/-!
# From short-window rates to jumping geometry

In one sector, normalizing meridian displacement by ℓ and depth
by ℓ². We get the unitless parabolic transmission geometry, with
control of secants including for infinitesimal displacements.
Prepare also exact rules for possible movement about the switch,
including at parameters where taper is on its plateau.

Then transfer to a coil to give the Jump estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped Shore

@[expose] public section

open ZoomCalc

namespace Chord.Safe

open DSL

variable [Zoom] {p : Pattern} {q : Chord K} {y k : K}

local notation "κ" => Geo.bend p.b y
local notation "V" => p.start y k 3
local notation "ℓ" => p.ℓ
local notation "Z₀" => q.z p y
local notation "H₀" => q.H p y
local notation "D₀" => q.X p

variable (hp : p.Valid)
include hp
variable {a b : Coord K}

theorem shrink {e : K} (pe : Price (p.fee + p.buffer) e) : Price p.buffer (e / ℓ) :=
  (pe.div hp.length.low).mono (by rw [add_comm, add_sub_cancel_right])

variable (h : q.Safe p y k)
include h

theorem secant (ha : p.wavy y a) (hb : p.wavy y b) (lab : a.1 = b.1) :
    ∃ e f, Price p.buffer e ∧ Price p.buffer f ∧
      Z₀ b - Z₀ a = (V + e) * ((b.2 - a.2) / ℓ) ∧
      D₀ b - D₀ a = (- κ * (Z₀ a + Z₀ b) + f) * (Z₀ b - Z₀ a) := by
  obtain ⟨e,pe,t⟩ := h.sec ha hb lab
  obtain ⟨f,pf,u⟩ := h.parabola ha hb lab
  unfold defect at u
  rw [lab] at u
  unfold X z x Pattern.diam
  exact ⟨_, _, pe, shrink hp pf, by kshore (units := [hp.ℓ_pos]) [t],
    by kshore (units := [hp.ℓ_pos]) [u]⟩

theorem from_vertex (ha : p.wavy y a) :
    Price p.buffer (Z₀ a - V * (a.2 / ℓ)) ∧
      Price p.buffer (D₀ a + κ * Z₀ a^2 - H₀ a.1) := by
  obtain ⟨e,f,pe,pf,t,u⟩ := h.secant hp (a := (a.1,0)) ⟨ha.1,Price.zero⟩ ha rfl
  have start := h.launch (hp.labels ha.1)
  have z0 : Z₀ (a.1,0) = 0 := by
    unfold z Y
    rw [start]
    change (y - y) / _ = _
    rw [sub_self, zero_div]
  have x0 : D₀ (a.1,0) = H₀ a.1 := by
    unfold X x
    rw [start]
    rfl
  simp only [z0, sub_zero] at t
  rw [z0,x0] at u
  have ps : Price 0 (a.2 / ℓ) := (ha.2.div hp.length.low).mono (by rw [sub_self])
  have pz : Price 0 (Z₀ a) := ((h.short ha).2.div hp.length.low).mono
    (by rw [sub_self])
  constructor
  · have e : Z₀ a - V * (a.2 / ℓ) = e * (a.2 / ℓ) := by kshore [t]
    rw [e]
    exact (pe.mul ps).mono (add_zero _).ge
  · have e : D₀ a + κ * Z₀ a^2 - H₀ a.1 = f * Z₀ a := by kshore [u]
    rw [e]
    exact (pf.mul pz).mono (add_zero _).ge

end Chord.Safe

end

section

open ZoomCalc

open Set DSL Signals

variable [Zoom]

namespace Chord

structure Shoreline (q : Chord K) (p : Pattern) (y : K) (r : Thread K) : Prop where
  pattern : p.Valid
  chord : q.Safe p y r.k
  bend : Geo.bend p.b y ∈ Icc 0.499 0.501
  speed : p.start y r.k 3 ∈ Icc 0.99 1.01
  side : |r.ribbon.side y| ≤ 1

end Chord

namespace Chord.Shoreline

variable {p : Pattern} {q : Chord K} {y : K} {r : Thread K} (h : q.Shoreline p y r)
include h

local notation "κ" => Geo.bend p.b y
local notation "V" => p.start y r.k 3
local notation "ℓ" => p.ℓ
local notation "Z₀" => q.z p y
local notation "H₀" => q.H p y
local notation "D₀" => q.X p

theorem bend_pos : 0 < κ := by kshore [h.bend.1]
theorem speed_pos : 0 < V := by kshore [h.speed.1]
theorem chi : LapEq 1 p.d.χ 0 :=
  lap_unit (h.pattern.χ.price.high h.pattern.buffer_pos)

theorem switch_eq (v : K) :
    V * (Signals.switch p r y v / ℓ) = swing p r y v := by
  unfold Signals.switch swing
  kshore (units := [h.speed_pos, h.pattern.ℓ_pos])

theorem switch_size (v : K) :
    |Signals.switch p r y v| ≤ 1.5 * ℓ := by
  have z : |swing p r y v| ≤ 1.41 := by
    kshore [swing_bound (v:=v) h.bend_pos h.side, h.bend.1 * sq_nonneg (swing p r y v),
      sq_nonneg (swing p r y v + 1.4), sq_nonneg (swing p r y v - 1.4)]
  rw [abs_le]
  constructor <;> apply (mul_le_mul_iff_right₀ h.speed_pos).mp <;>
    kshore (units := [h.pattern.ℓ_pos]) [h.switch_eq v, abs_le.mp z, h.speed]

/-! ## Secants -/

variable {a b : Coord K}

theorem slope (ha : p.wavy y a) (hb : p.wavy y b) (lab : a.1 = b.1) (le : a.2 ≤ b.2) :
    q.Y b - q.Y a ∈ Icc (0.97 * (b.2-a.2)) (1.03 * (b.2-a.2)) := by
  obtain ⟨e,pe,t⟩ := h.chord.sec ha hb lab
  kshore [t, le * h.speed, lap_unit (pe.high h.pattern.buffer_pos) * (b.2-a.2)]

theorem mono (ha : p.wavy y a) (hb : p.wavy y b) (lab : a.1 = b.1) (le : a.2 ≤ b.2) :
    Z₀ a ≤ Z₀ b :=
  div_le_div_of_nonneg_right (by kshore [h.slope ha hb lab le, le]) h.pattern.ℓ_pos.le

theorem from_section (ha : p.wavy y a) :
    LapEq 1 (Z₀ a) (V * (a.2 / ℓ)) ∧ LapEq 1 (D₀ a + κ * Z₀ a^2) (H₀ a.1) := by
  obtain ⟨e,f⟩ := h.chord.from_vertex h.pattern ha
  kshore [lap_unit (e.high h.pattern.buffer_pos), lap_unit (f.high h.pattern.buffer_pos)]

theorem velocity (ha : p.wavy y a) :
    q.vel a 3 ∈ Icc 0.97 1.03 ∧
    LapEq 1 (q.vel a 2 / ℓ) (-2 * κ * Z₀ a * q.vel a 3) := by
  constructor
  · have py : Price p.buffer (q.vel a 3 - V) := h.chord.velocity ha 3
    kshore [lap_unit (py.high h.pattern.buffer_pos), h.speed]
  · unfold z
    kshore (units := [h.pattern.ℓ_pos])
      [lap_unit ((Safe.shrink h.pattern (h.chord.depth ha)).high h.pattern.buffer_pos)]

theorem size (ha : p.wavy y a) (hi : H₀ a.1 ≤ 3) (lo : -0.25 * p.diam ≤ q.x a) :
    |q.Y a - y| ≤ 3 * ℓ ∧ |a.2| ≤ 3 * ℓ ∧ |q.vel a 2| ≤ 4 * ℓ := by
  have lo' : -0.25 ≤ D₀ a := (le_div_iff₀ h.pattern.diam_pos).mpr lo
  obtain ⟨ang,x⟩ := h.from_section ha
  have g : |Z₀ a| ≤ 2.6 := by
    kshore [lo', x, hi, h.bend.1 * sq_nonneg (Z₀ a),
      sq_nonneg (Z₀ a + 2.6), sq_nonneg (Z₀ a - 2.6)]
  obtain ⟨v,d⟩ := h.velocity ha
  refine ⟨?_, ?_, ?_⟩
  · unfold z at g; kshore (units := [h.pattern.ℓ_pos]) [g]
  · rw [abs_le]
    constructor <;> apply (mul_le_mul_iff_right₀ h.speed_pos).mp <;>
      kshore (units := [h.pattern.ℓ_pos]) [ang, h.speed, abs_le.mp g]
  · kshore (units := [h.pattern.ℓ_pos]) [d, h.bend * (abs_le.mp g) * v]

/-! ## The bridge -/

omit h in
theorem low {l} (range : H₀ l ∈ Icc (0.5 * C r.roof) 3) :
    cut r.roof ≤ H₀ l - 3e-7 := by
  unfold cut
  kshore [range, C_range r.roof]

omit h in
theorem high : cut r.roof ≤ 0.009 := by kshore [cut_range r.roof]

theorem around (ha : p.wavy y a) :
    (q.σ p y r a.1 - 2 * half p ≤ a.2 →
      Lap 1 (swing p r y (H₀ a.1)) (Z₀ a)) ∧
    (a.2 ≤ q.σ p y r a.1 + 2 * half p →
      Lap 1 (Z₀ a) (swing p r y (H₀ a.1))) := by
  unfold σ half
  constructor <;> intro g <;>
    kshore (units := [h.pattern.ℓ_pos])
      [g * h.speed_pos, h.chi * V, h.speed, h.switch_eq (H₀ a.1), (h.from_section ha).1]

theorem swell {l} (range : H₀ l ∈ Icc (0.5 * C r.roof) 3)
    {s t} (hs : p.wavy y (l,s)) (ht : p.wavy y (l,t)) (g : sends p (q.σ p y r l) s t) :
    Swell κ (H₀ l) (swing p r y (H₀ l)) (D₀ (l,s)) (D₀ (l,t)) (Z₀ (l,s)) (Z₀ (l,t)) where
  bend := h.bend
  launch := by kshore [range, C_range r.roof]
  par := (h.from_section hs).2
  par' := (h.from_section ht).2
  secant := by
    obtain ⟨_,f,_,pf,_,u⟩ := h.chord.secant h.pattern hs ht rfl
    kshore [u, lap_unit (pf.high h.pattern.buffer_pos) * (Z₀ (l,t) - Z₀ (l,s))]
  swing := Lap.of_le (swing_bound h.bend_pos h.side)
  centered b := swing_zero (.inl b)
  branch := g.imp
    (fun a => ⟨(h.around hs).1 a.1, h.mono hs ht rfl a.2⟩)
    (fun a => ⟨(h.around hs).2 a.1, h.mono ht hs rfl a.2⟩)

theorem signs (ha : p.wavy y a) (range : H₀ a.1 ∈ Icc (0.5 * C r.roof) 3)
    (lo : q.x a ≤ cut r.roof * p.diam) :
    (q.σ p y r a.1 - 2 * half p ≤ a.2 → q.vel a 2 ≤ -1e-4 * ℓ) ∧
    (a.2 ≤ q.σ p y r a.1 + 2 * half p → 1e-4 * ℓ ≤ q.vel a 2) := by
  have self : sends p (q.σ p y r a.1) a.2 a.2 := by
    rw [← behind_iff h.pattern]
    exact ⟨min_le_left .., le_max_left ..⟩
  have w := h.swell range ha ha self
  obtain ⟨v,d⟩ := h.velocity ha
  have lo' : D₀ a ≤ cut r.roof := (div_le_iff₀ h.pattern.diam_pos).mpr lo
  have coef : 0.9 ≤ 2 * κ * q.vel a 3 := by kshore [h.bend * v]
  constructor <;> intro e
  · have z : 7e-4 < Z₀ a :=
      w.endpoint_start high (low range) ((h.around ha).1 e) lo'
    kshore (units := [h.pattern.ℓ_pos]) [z * coef, d]
  · have z : 7e-4 < -Z₀ a :=
      w.flip.endpoint_start high (low range) ((h.around ha).2 e).neg lo'
    kshore (units := [h.pattern.ℓ_pos]) [z * coef, d]

theorem price {l s t} (ht : Price p.fee t)
    (hs : s ∈ behind p (q.σ p y r l) t) : Price p.fee s := by
  have hi : half p ≤ ℓ := by
    unfold half
    kshore (units := [h.pattern.ℓ_pos]) [h.chi]
  have P : Price p.fee (4 * ℓ) :=
    ((Price.ofNat 4).mul h.pattern.length.price).mono (zero_add _).symm.le
  have lo : |s| ≤ |t| + 4 * ℓ := by
    unfold behind σ at hs
    kshore [abs_le.mp (h.switch_size (H₀ l)), hs, hi, h.pattern.ℓ_pos]
  exact (ht.abs.add P).of_abs_le (lo.trans (le_abs_self _))

theorem bridge {l} (hl : p.pure y l) (range : H₀ l ∈ Icc (0.5 * C r.roof) 3) :
    q.Bridge p y r l where
  swell := h.swell range
  right hs g d := (h.signs hs range d).1 g
  left hs g d := (h.signs hs range d).2 g
  middle {s} g := by
    have s₁ : q.σ p y r l - 2 * half p ≤ s := by kshore [g]
    have s₂ : s ≤ q.σ p y r l + 2 * half p := by kshore [g]
    have e : s ∈ behind p (q.σ p y r l) 0 := by
      unfold behind
      kshore [s₁,s₂]
    have f : p.wavy y (l,s) := ⟨hl, h.price Price.zero e⟩
    refine ⟨f, le_of_not_gt fun low => ?_⟩
    have a := h.signs f range low.le
    kshore [a.1 s₁, a.2 s₂, h.pattern.ℓ_pos]
  behind {s t} ht g := by
    have hs : p.wavy y (l,s) := ⟨hl, h.price ht.2 g⟩
    refine ⟨hs, le_of_not_gt fun lo => ?_⟩
    obtain ⟨u,v⟩ := lt_min_iff.mp lo
    have cutoff : D₀ (l,s) ≤ cut r.roof := (div_le_iff₀ h.pattern.diam_pos).mpr u.le
    have lt : D₀ (l,s) < D₀ (l,t) := (div_lt_div_iff_of_pos_right h.pattern.diam_pos).mpr v
    have w := h.swell range hs ht ((behind_iff h.pattern).mp g)
    kshore [w.gap high (low range) (.inl cutoff), lt]

theorem rise : q.Rise p y r where
  bend := h.bend
  speed := h.speed
  half_pos := Signals.half_pos h.pattern
  switch_size := h.switch_size
  slope := h.slope
  secant := h.chord.secant h.pattern
  angle ha := (h.from_section ha).1
  parabola ha := (h.from_section ha).2
  velocity := h.velocity
  size := h.size
  bridge := h.bridge

end Chord.Shoreline

end

/-!
## Transferring jump estimates to a coil

Work with the chord at the active center; motions in the coil
inherit parabolic movement and the switch rule. Posting depth and
velocity estimates, and getting the canvas marker all the way
back from observation.
-/

section

open ZoomCalc

open DSL Set Signals

namespace Coil

variable [Zoom]

structure Supported (c : Coil) : Prop extends Tuned c where
  rise {y} : c.Center y → (c.chord y).Rise c.toPattern y c.toThread
  belt {a} : c.Wavy a →
    c.pocket a ∈ c.b.pocketBand ∧ c.b.level (c.wing.chart.pos a) = c.depth a

namespace Supported

variable {c : Coil} (h : c.Supported)
variable {l : Launch K} {a b : Coord K}

include h

theorem bridge (hl : c.Pure l) (hi : c.crest l ∈ Icc (0.5 * C c.roof) 3) :
    (c.chord (c.spindle.center l)).Bridge c.toPattern (c.spindle.center l) c.toThread l :=
  (h.rise (h.pure_center hl)).bridge (h.pure_at hl)
    (by rwa [← h.height_eq (h.pure_center hl) (h.pure_at hl)])

theorem high (ha : 0 < c.wing.chart.light a) :
    c.crest a.1 ∈ Icc (0.5 * C c.roof) 3 := by
  rw [h.lit.light (h.lit.wavy ha)] at ha
  exact heights_of_light h.taper ha

theorem bridge_lit (ha : 0 < c.wing.chart.light a) :
    (c.chord (c.spindle.center a.1)).Bridge c.toPattern (c.spindle.center a.1) c.toThread a.1 :=
  h.bridge (h.lit.wavy ha).isPure (h.high ha)

theorem glint (ha : 0 < c.wing.chart.light a) : c.Glint a := by
  have w := h.lit.wavy ha
  have y := h.pure_center w.isPure
  have f := h.wavy_at w
  have i := h.high ha
  have g := h.bridge_lit ha
  rw [h.lit.light w] at ha
  obtain ⟨seat,d⟩ := light_support h.taper ha
  have low : -0.25 * c.diam ≤ c.depth a := by
    kshore [h.taper.lo, d.le, h.pattern.diam_pos]
  rw [h.depth_eq y f] at low
  rw [h.height_eq y f.1] at i
  obtain ⟨u,v,t⟩ := (h.rise y).size f i.2 low
  rw [← h.Y_eq y f] at u
  obtain ⟨band,level⟩ := h.belt w
  refine ⟨y, f, d.le, band, level, seat_support seat, u, v, ?_, ((h.rise y).velocity f).1,
    t, ?_, ?_⟩
  · rw [h.relX_eq y f, h.relY_eq y f, h.height_eq y f.1]
    exact (h.rise y).parabola f
  · rw [h.switch_eq y f.1, h.depth_eq y f]
    exact g.right f
  · rw [h.switch_eq y f.1, h.depth_eq y f]
    exact g.left f

theorem full (hs : 0 < c.wing.shine a.1) (w : c.Wavy a) (d : c.taper.hi ≤ c.depth a) :
    c.wing.canvas a = 1 := by
  rw [h.lit.beam w.isPure] at hs
  rw [h.lit.canvas w]
  exact canvas_one h.taper hs d

theorem middle (hs : 0 < c.wing.shine a.1)
    (e : |a.2 - c.switch a.1| ≤ 2 * half c.toPattern) :
    c.wing.canvas a = 1 ∧ c.floor ≤ c.depth a := by
  have f := h.lit.pure hs
  have y := h.pure_center f
  have i := h.bridge f (heights_of_beam (by rwa [← h.lit.beam f]))
  rw [h.switch_eq y (h.pure_at f)] at e
  obtain ⟨w,d⟩ := i.middle e
  have high : c.floor ≤ c.depth a := le_trans d (h.depth_eq y w).ge
  exact ⟨h.full hs ⟨_,y,w⟩ ((h.taper.cut _).trans high), high⟩

theorem earlier {s t} (ht : 0 < c.wing.canvas (l,t))
    (g : s ∈ behind c.toPattern (c.switch l) t) :
    c.wing.canvas (l,t) ≤ c.wing.canvas (l,s) ∧
    min c.floor (c.depth (l,t)) ≤ c.depth (l,s) := by
  have hi : 0 < c.wing.chart.light (l,t) := (h.canvas_implies_lit ht).symm ▸ zero_lt_one
  have w := h.lit.wavy hi
  have y : c.Center (c.spindle.center l) := h.pure_center w.isPure
  have f : c.wavy (c.spindle.center l) (l,t) := h.wavy_at w
  rw [h.switch_eq y f.1] at g
  obtain ⟨w',d⟩ := (h.bridge_lit hi).behind f g
  rw [← h.depth_eq y f, ← h.depth_eq y w'] at d
  rw [h.lit.canvas w, h.lit.canvas ⟨_,y,w'⟩]
  exact ⟨canvas_mono h.taper d,d⟩

theorem swell (ha : 0 < c.wing.chart.light a) (hb : 0 < c.wing.chart.light b)
    (lab : a.1 = b.1) (g : sends c.toPattern (c.switch a.1) a.2 b.2) :
    Swell (bend c.b (c.spindle.center a.1)) (c.crest a.1)
      (swing c.toPattern c.toThread (c.spindle.center a.1) (c.crest a.1))
      (c.relX a) (c.relX b) (c.relY a) (c.relY b) := by
  obtain ⟨y,s,t⟩ := h.waves_together (h.lit.wavy ha) (h.lit.wavy hb) lab
  rw [h.switch_eq y s.1] at g
  rw [h.height_eq y s.1, h.relX_eq y s, h.relX_eq y t, h.relY_eq y s, h.relY_eq y t]
  obtain ⟨l,v⟩ := b
  change a.1 = l at lab
  subst l
  exact (h.bridge_lit ha).swell s t g

omit h in
theorem span (lab : a.1 = b.1) :
    c.relY b - c.relY a = (c.Y b - c.Y a) / c.ℓ := by
  rw [relY, relY, lab, ← sub_div, sub_sub_sub_cancel_right]

theorem offset_range (ha : 0 < c.wing.chart.light a) : c.relY a ∈ Icc (-3) 3 := by
  unfold relY
  kshore (units := [h.pattern.ℓ_pos]) [abs_le.mp (h.glint ha).angle]

theorem upper (ha : 0 < c.wing.chart.light a) (hb : 0 < c.wing.chart.light b)
    (lab : a.1 = b.1) :
    |c.depth b - c.depth a| ≤ 4 * c.ℓ * |c.Y b - c.Y a| := by
  obtain ⟨y,s,t⟩ := h.waves_together (h.lit.wavy ha) (h.lit.wavy hb) lab
  obtain ⟨_,f,_,pf,_,d⟩ := (h.rise y).secant s t lab
  rw [← h.relX_eq y s, ← h.relX_eq y t, ← h.relY_eq y s, ← h.relY_eq y t] at d
  have sum : c.relY a + c.relY b ∈ Icc (-6) 6 := by
    kshore [h.offset_range ha, h.offset_range hb]
  have coef : |-bend c.b (c.spindle.center a.1) * (c.relY a + c.relY b) + f| ≤ 4 := by
    kshore [(h.rise y).bend * sum, lap_unit (pf.high h.pattern.buffer_pos)]
  have g : |c.relX b - c.relX a| ≤ 4 * |c.relY b - c.relY a| := by
    rw [d, abs_mul]
    exact mul_le_mul_of_nonneg_right coef (abs_nonneg _)
  rw [span lab, abs_div, abs_of_pos h.pattern.ℓ_pos] at g
  unfold relX Pattern.diam at g
  kshore (units := [h.pattern.ℓ_pos]) [abs_le.mp g]

theorem gap (ha : 0 < c.wing.chart.light a) (hb : 0 < c.wing.chart.light b)
    (lab : a.1 = b.1) (g : sends c.toPattern (c.switch a.1) a.2 b.2)
    (low : c.depth a ≤ c.floor ∨ c.depth b ≤ c.floor) :
    c.depth b ≤ c.depth a - 1e-4 * c.ℓ * |c.Y b - c.Y a| := by
  have hi : cut c.roof ≤ 0.009 := by kshore [cut_range c.roof]
  have lo : cut c.roof ≤ c.crest a.1 - 3e-7 := by
    unfold cut
    kshore [h.high ha, C_range c.roof]
  have d := (h.swell ha hb lab g).gap hi lo
    (low.imp ((div_le_iff₀ h.pattern.diam_pos).mpr) ((div_le_iff₀ h.pattern.diam_pos).mpr))
  rw [span lab, abs_div, abs_of_pos h.pattern.ℓ_pos] at d
  unfold relX Pattern.diam at d
  kshore (units := [h.pattern.ℓ_pos]) [d]

theorem rising : c.Rising where
  half_pos := half_pos h.pattern
  glint := h.glint
  minus f g := by
    rw [h.lit.minus f] at g
    unfold Coil.offset at g
    kshore [rise_support (by kshore [half_pos h.pattern]) g]
  plus f g := by
    rw [h.lit.plus f] at g
    unfold Coil.offset at g
    kshore [fall_support (by kshore [half_pos h.pattern]) g]
  hinge_left f g := by
    rw [h.lit.hinge f]
    unfold Coil.offset
    exact rise_zero (by kshore [half_pos h.pattern]) (by kshore [g])
  hinge_right f g := by
    rw [h.lit.hinge f]
    unfold Coil.offset
    exact rise_one (by kshore [half_pos h.pattern]) (by kshore [g])
  middle := h.middle
  full := h.full
  behind := h.earlier
  slope ha hb e le := by
    obtain ⟨y,s,t⟩ := h.waves_together (h.lit.wavy ha) (h.lit.wavy hb) e
    rw [h.Y_eq y s,h.Y_eq y t]
    exact (h.rise y).slope s t e le
  upper := h.upper
  gap := h.gap
  swell := h.swell

end Supported

end Coil

end

public section

/-! ## Jump estimates -/

open ZoomCalc

theorem makeJump [Locate] [MeridianTheory] : Jump := by
  have side : ∀ [Zoom] (r : Ribbon K) y, |r.side y| ≤ 1 := by
    intro _ r y
    unfold Ribbon.side
    split_ifs <;> norm_num
  have build [Zoom] {p : Pattern} {q : Chord K} {y} (r : Thread K)
      (hp : p.Valid) (k : r.k ∈ Set.Icc 0 5) (hy : p.b.Pocket (y / p.b.a))
      (f : q.Safe p y r.k) : q.Rise p y r :=
    Chord.Shoreline.rise
      ⟨hp, f, (Locate.bend_ok hp.regular).range hy, hp.start_speed _ k, side ..⟩
  refine ⟨build, fun h => Coil.Supported.rising
    ⟨h, fun hy => build _ h.pattern h.thread.k (h.thread.ribbon.pocket hy) (h.safe hy),
       fun w => ⟨h.band w, h.level w⟩⟩⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Geo.makeJump

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo
