module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx.RatesWatch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Shelter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Raster
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast

/-! # Screens on a chamber

We use masks depending on angle (between two aperture cutoffs) or
depth (between two edges). Price bounds, widths, and regions where
they're exactly zero or one are the important properties.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Place
open scoped ZoomCalc.Fast

/-! ## Depth -/

variable [Zoom]

def screen (l u x : K) : K :=
  K.smoothTransition (3 * (x-l) / (u-l) - 1)

namespace screen

variable {l u x : K}

lemma price (l u x : K) : Price 0 (screen l u x) := .smoothTransition _

lemma low (h : l < u) (g : 3 * (x-l) ≤ u-l) : screen l u x = 0 :=
  K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one (sub_pos.mpr h)).mpr g))

lemma high (h : l < u) (g : 3 * (u-x) ≤ u-l) : screen l u x = 1 :=
  K.smoothTransition.one_of_one_le (le_sub_iff_add_le.mpr
    ((le_div_iff₀ (sub_pos.mpr h)).mpr (by linarith only [g])))

lemma lifts (l u : K) : Lifts (screen l u) := by
  unfold screen; simp only [div_eq_mul_inv]
  exact ((((LiftsOn.const 3).mul (.sub .id (.const l))).mul (.const _)).sub
    (.const 1)).smoothTransition

lemma uniform [ElemTheory] {w : ℝ} (h : Low w (u-l)) :
    UniformZ w (screen l u) where
  lifts := lifts ..
  hol x := by
    unfold screen; simp only [div_eq_mul_inv]
    refine (hol_smoothTransition (3 * (x-l) * (u-l)⁻¹ - 1)).comp
      ((((Hol.const 3).mul (.sub .id (.const l))).mul (.const _)).sub (.const 1)) ?_
    intro y hy
    change High 0 (3 * _ * _ - 1 - (_ - 1))
    rw [sub_sub_sub_cancel_right, ← sub_mul, ← mul_sub, sub_sub_sub_cancel_right]
    simpa using ((Price.ofNat 3).mul_high hy).mul_price h.inv

private lemma third (h : ¬Fuzzy u l) (g : Fuzzy x l) : 3 * (x-l) ≤ u-l := by
  by_contra! z
  apply h
  intro ε he
  have k := g (ε / 3) (by positivity)
  rw [map_div₀, map_ofNat] at k
  linarith only [k,z]

lemma fuzzy_low (h : ¬Fuzzy u l) (g : Fuzzy x l) : screen l u x = 0 :=
  low (lt_of_not_ge (fun i => h (.of_le i))) (third h g)

lemma fuzzy_high (h : ¬Fuzzy u l) (g : Fuzzy u x) : screen l u x = 1 :=
  high (lt_of_not_ge (fun i => h (.of_le i)))
    (by simpa only [neg_sub_neg] using third (mt Fuzzy.neg_iff.mp h) g.neg)

end screen

/-! ## Angle -/

variable [Request] [Design] [Forecast] {b : Book} {a : Atlas b}

theorem sector_move {x y : K} {α : K} (hy : y ∈ disc (apCost b) x) :
    b.dial.Ap b.ann α x ↔ b.dial.Ap b.ann α y :=
  let s := b.yr.nextScale
  ⟨fun g => g.perturb s.Δ_pos.le s.Δ.low hy,
    fun g => g.perturb s.Δ_pos.le s.Δ.low (High.sub_symm hy)⟩

private def lip (b : Book) (t : ℝ) : K :=
  b.dial.edge b.ann (K.real t)

private theorem lip_sub (b : Book) (α β : ℝ) :
    lip b α - lip b β = K.real (β-α) * b.dial.Δ := by
  rw [lip, lip, Dial.edge, Dial.edge, sub_sub_sub_cancel_left, map_sub, sub_mul]

private theorem lip_strict (b : Book) : StrictAnti (lip b) := by
  intro α β k
  rw [← sub_pos, lip_sub]
  exact mul_pos (map_zero K.real ▸ K.real_strictMono (sub_pos.mpr k)) b.yr.nextScale.Δ_pos

private theorem lip_low (b : Book) {α β : ℝ} (k : α < β) :
    Low (apCost b) (lip b α - lip b β) := by
  rw [lip_sub]
  simpa only [zero_add] using! (ExactPrice.real (sub_pos.mpr k).ne').low.mul b.yr.nextScale.Δ.low

namespace Shelter
variable (h : Shelter a)

private abbrev r (b : Book) := b.ann.a * b.ann.door

include h

private theorem r_pos : 0 < r b := mul_pos h.regular.a.pos h.regular.door.pos

private theorem inside {x : K} (hx : Price (apCost b) x) :
    |x| < r b / 4 := by
  have low {y : K} (s : Pos b.w y) : Low b.w y := by
    simpa using s.inv.inv (inv_ne_zero s.pos.ne')
  have lr : Low (b.w+b.w) (r b / 4) := by
    simpa using ((low h.regular.a).mul (low h.regular.door)).div (Price.ofNat 4) (by norm_num)
  have z := (hx.high (by linarith only [h.w_ap, h.w_pos])).abs_lt lr
  rwa [abs_of_pos (div_pos h.r_pos (by norm_num))] at z

private theorem lip_bounds (t : ℝ) :
    r b / 4 ≤ lip b t ∧ lip b t ≤ r b := by
  have hy : Price (apCost b) (K.real t * b.dial.Δ) := by
    simpa only [zero_add] using! (Price.real t).mul b.yr.nextScale.Δ.price
  obtain ⟨g,l⟩ := abs_lt.mp (h.inside hy)
  change _ ≤ r b / 2 - _ ∧ r b / 2 - _ ≤ _
  constructor <;> linarith only [g,l]

private theorem hol_abs {x z : K} (lo : r b / 4 ≤ |x-z|) :
    Hol (fun y => |y-z|) (disc (apCost b) x) := by
  rcases le_total z x with e|e
  · rw [abs_of_nonneg (sub_nonneg.mpr e)] at lo
    refine (Hol.id.sub (Hol.const z)).congr fun y hy => Eq.symm (abs_of_nonneg ?_)
    have k := (abs_lt.mp (h.inside (High.price hy))).1
    linarith only [lo,k]
  · rw [abs_of_nonpos (sub_nonpos.mpr e)] at lo
    refine (Hol.id.sub (Hol.const z)).neg.congr fun y hy => Eq.symm (abs_of_nonpos ?_)
    have k := (abs_lt.mp (h.inside (High.price hy))).2
    linarith only [lo,k]

end Shelter

private theorem screen_third {x : K} {α β : ℝ} (k : α < β)
    (hx : ∀ s : ℝ, 0 < s → x ≤ lip b β + K.real s * b.dial.Δ) :
    3 * (x - lip b β) ≤ lip b α - lip b β := by
  rw [lip_sub]
  have y := hx ((β-α)/3) (by positivity)
  rw [map_div₀, map_ofNat] at y
  linarith only [y]

structure Angle (b : Book) (g : K → K) : Prop where
  turn (y : K) {t} : Turn t → g (y+b.ann.a*t) = g y
  wide : UniformZ (apCost b) g
  price : Price 0 g

open Geo

open Classical in
@[no_expose] def shades (b : Book) (α β : ℝ) (x : K) : K :=
  if b.ann.orient = 1 then 1
  else 1 - screen (lip b β) (lip b α) (apGap b.ann x)

namespace Shelter
variable (h : Shelter a) [PostTheory]
include h

private theorem posts : Posts b.ann := PostTheory.posts h.regular

private theorem near_sector {x : K} {α : ℝ} (g : apGap b.ann x ≤ lip b α) :
    b.dial.Ap b.ann (K.real α) x :=
  (h.posts.ap ..).mpr (.inr fun _ s => g.trans (le_add_of_nonneg_right
    (mul_nonneg ((map_zero K.real).symm.trans_lt (K.real_strictMono s)).le
      b.yr.nextScale.Δ_pos.le)))

variable {α β : ℝ} (k : α < β)
include k

theorem shades_one {x : K} (hx : b.dial.Ap b.ann (K.real β) x) :
    shades b α β x = 1 := by
  rw [shades]
  split
  · rfl
  · rw [screen.low (lip_strict b k) (screen_third k
      (((h.posts.ap ..).mp hx).resolve_left ‹_›)), sub_zero]

theorem shades_supp {x : K} (hx : shades b α β x ≠ 0) :
    b.dial.Ap b.ann (K.real α) x := by
  rw [shades] at hx
  split at hx
  · exact .inl ‹_›
  · refine h.near_sector (le_of_not_ge fun z => hx ?_)
    rw [screen.high (lip_strict b k) (by linarith only [z,lip_strict b k]), sub_self]

omit k in
private theorem gap_hol {x : K} (hi : b.dial.Ap b.ann (K.real α) x)
    (lo : ¬ b.dial.Ap b.ann (K.real β) x) :
    Hol (apGap b.ann) (disc (apCost b) x) := by
  obtain ⟨z,p,e⟩ := h.posts.nearest x
  have f := (((h.posts.ap ..).mp hi).resolve_left (fun a => lo (.inl a))) 1 zero_lt_one
  rw [e, map_one, one_mul] at f
  change |x-z| ≤ lip b α + _ at f
  have m : lip b β ≤ |x-z| := by
    rw [←e]
    exact le_of_not_ge (mt (h.near_sector (α := β)) lo)
  refine (h.hol_abs ((h.lip_bounds _).1.trans m)).congr fun y d =>
    (h.posts.near p ((abs_sub_le _ x _).trans ?_)).symm
  have g := (abs_lt.mp (h.inside b.yr.nextScale.Δ.price)).2
  change _ ≤ 4 * r b
  linarith only [h.inside (High.price d), (h.lip_bounds α).2, g, f,h.r_pos]

private theorem shades_hol [ElemTheory] (x : K) :
    Hol (shades b α β) (disc (apCost b) x) := by
  by_cases hi : b.dial.Ap b.ann (K.real α) x
  · by_cases lo : b.dial.Ap b.ann (K.real β) x
    · exact (Hol.const 1).congr fun _ d => (h.shades_one k ((sector_move d).mp lo)).symm
    · have n : b.ann.orient ≠ 1 := fun i => lo (.inl i)
      unfold shades
      simp only [ite_eq_right n]
      exact (Hol.const 1).sub (((screen.uniform (lip_low b k)).hol (apGap b.ann x)).comp
        (h.gap_hol hi lo) fun y d => High.of_abs_le d (h.posts.lip y x))
  · exact (Hol.const 0).congr fun _ d =>
      (by_contra fun v => hi ((sector_move d).mpr (h.shades_supp k v))).symm

theorem angle [ElemTheory] : Angle b (shades b α β) where
  turn _ _ t := by rw [shades,shades,h.posts.turn _ t]
  price x := by
    rw [shades]
    split
    · exact Price.one
    · exact Price.one.sub (screen.price ..)
  wide := ⟨by
    unfold shades
    by_cases p : b.ann.orient = 1
    · simp only [ite_eq_left p]; exact .const _
    · simp only [ite_eq_right p]
      exact (LiftsOn.const _).sub ((screen.lifts ..).comp h.posts.lifts (fun _ _ => trivial)),
    h.shades_hol k⟩

end Shelter

/-! ## Weather probes -/

open G.Wx

theorem field_large {x : K} (h : x ∈ field b.yr) : Price (largeCost b) x := by
  have p : Price (largeCost b) |x| := by
    apply Fuzzy.price h (abs_nonneg _)
    rw [← real_scientific]
    simpa only [zero_add] using! (Price.real 2.5).mul b.yr.nextScale.Hdiam.price
  exact p.of_abs_le (le_abs_self |x|)

def DayProbe (b : Book) (p : K → KV 4) : Prop :=
  ∃ T B, b.blank ≤ B ∧ ∃ z, Probe b.ann (dayScope b.yr T B) z p

namespace DayProbe

variable {p : K → KV 4} (hp : DayProbe b p)
include hp

private theorem probe :
    ∃ T B, b.blank ≤ B ∧ ∃ z, Probe b.ann (dayScope b.yr T B) z p := hp

theorem arc : Arc p := by
  obtain ⟨_,_,_,_,P⟩ := hp.probe
  exact P.arc

theorem k0 : largeCost b ≤ kappa b.yr (p 0 2) := by
  obtain ⟨_,_,_,_,P⟩ := hp.probe
  exact (le_kappa _).mpr ⟨small_cost b,field_large P.zone⟩

variable {t : K}

theorem radial (ht : t ∈ delta) :
    High (kappa b.yr (p 0 2) + b.blank) (p t 2 - p 0 2) := by
  obtain ⟨_,B,hB,_,P⟩ := hp.probe
  have a : High (b.d + B + kappa b.yr (p 0 2)/2) (p t 2 - p 0 2) := P.move ht 2
  have k : kappa b.yr (p 0 2) ≤ 2*b.d := kappa_le ..
  exact a.mono (by linarith only [k,hB])

theorem level (ht : t ∈ delta) : kappa b.yr (p t 2) = kappa b.yr (p 0 2) :=
  kappa_congr _ ((hp.radial ht).mono (le_add_of_nonneg_right (blank_pos b).le))

theorem inside (h : Shelter a) (ht : t ∈ delta) : p t ∈ b.ann.pocketBand :=
  h.pocket ((price_kappa ..).mono ((hp.level ht).symm ▸ hp.k0))

theorem angle (ht : t ∈ delta) : High (b.d + b.blank) (p t 3 - p 0 3) := by
  obtain ⟨_,B,hB,_,P⟩ := hp.probe
  exact (show High (b.d + B) _ from P.move ht 3).mono (by gcongr)

theorem depth (touch : ∃ u ∈ delta, Price (2*b.d) (p u 2)) (ht : t ∈ delta) :
    High (2*b.d + b.blank) (p t 2 - p 0 2) := by
  obtain ⟨_,hu,y⟩ := touch
  have v : kappa b.yr (p 0 2) = 2*b.d :=
    (hp.level hu).symm.trans (kappa_of_price _ y)
  exact v ▸ hp.radial ht

end DayProbe

/-! ## Covers of Cartesian fields -/

abbrev cid (b : Book) := 2.08 * b.d

/-- Scalar cover with admissible widths. -/
structure Lid (b : Book) (f : KV 4 → K) : Prop where
  wx (T B : ℝ) : b.blank ≤ B → Test b.ann (day b.yr T B) (fun _ => f)
  wide : UniformZ (cid b) f
  period (t z X) : f (AxK.shiftT t (AxK.rot z X)) = f X
  price : Price 0 f

namespace Lid

variable {f g : KV 4 → K}

theorem const {c : K} (hc : Price 0 c) : Lid b (fun _ => c) where
  wx _ _ _ _ _ _ _ _ := .const _
  wide := ⟨.const _,fun _ => .const _⟩
  period _ _ _ := rfl
  price _ := hc

theorem one : Lid b 1 := const .one

theorem add (h : Lid b f) (k : Lid b g) : Lid b (f+g) where
  wx _ _ z _ i _ _ p := (h.wx _ _ z i p).add (k.wx _ _ z i p)
  wide := ⟨h.wide.lifts.add k.wide.lifts,
    fun x => (h.wide.hol x).add (k.wide.hol x)⟩
  period t z X := congrArg₂ (·+·) (h.period t z X) (k.period t z X)
  price := h.price.add k.price

theorem neg (h : Lid b f) : Lid b (-f) where
  wx _ _ z _ i _ _ p := (h.wx _ _ z i p).neg
  wide := ⟨h.wide.lifts.neg,fun x => (h.wide.hol x).neg⟩
  period t z X := congrArg (-·) (h.period t z X)
  price := h.price.neg

theorem sub (h : Lid b f) (k : Lid b g) : Lid b (f-g) :=
  sub_eq_add_neg f g ▸ h.add k.neg

theorem mul (h : Lid b f) (k : Lid b g) : Lid b (f*g) where
  wx _ _ z _ i _ _ p := (h.wx _ _ z i p).mul (k.wx _ _ z i p)
  wide := ⟨h.wide.lifts.mul k.wide.lifts,
    fun x => (h.wide.hol x).mul (k.wide.hol x)⟩
  period t z X := congrArg₂ (·*·) (h.period t z X) (k.period t z X)
  price x := by simpa only [zero_add] using! (h.price x).mul (k.price x)

end Lid

/-! ### Radial screens

Use a depth transition between two prices at cost ≤ 2d+B. Very far
before or after it the screen is constant; this deals with larger
weather discs, and with the part outside the geometry tube.
-/

def radial (b : Book) (l u : K) : KV 4 → K :=
  fun X => screen l u (b.ann.level X)

namespace Shelter

theorem level_shift (h : Shelter a) (t z : K) (X) :
    b.ann.level (AxK.shiftT t (AxK.rot z X)) = b.ann.level X := by
  rw [Ann.level, h.regular.pitch_time, h.regular.pitch_rot]
  rfl

theorem level_lifts (h : Shelter a) : Lifts b.ann.level :=
  (.mul (.const _) (h.regular.pitch_lifts.sub (.const _)))

theorem level_hol (h : Shelter a) {X} (hx : X ∈ b.ann.tube) :
    Hol b.ann.level (disc b.w X) :=
  (.mul (.const _) ((h.regular.pitch_reg.hol X hx).sub (.const _)))

variable (h : Shelter a)
include h

theorem cid_room : 2 * b.d + b.blank + b.w ≤ cid b := by
  obtain ⟨_, _, c, d, _, _⟩ := fee_order b
  unfold cid
  linarith only [h.w_d, h.w_pos, c,d,large_d b]

theorem cid_w : b.w ≤ cid b :=
  le_trans (le_add_of_nonneg_left (by linarith only [d_pos b, blank_pos b])) h.cid_room

section
variable [ElemTheory] {s : ℝ} {l u : K} (sa : largeCost b ≤ s) (sb : s ≤ 2*b.d)
  (hl : Price s l) (hu : Price s u) (lt : l < u)
  (pad : Low (s + b.blank) (u-l))

omit h [ElemTheory] [Request] [Design] [Forecast] in
private theorem steady' {x y : K} {p : ℝ} (lx : Low p x) (hl : High p l) (hu : High p u)
    (lt : l < u) (hy : High p (y - x)) :
    screen l u y = screen l u x := by
  rcases le_total x 0 with sign|sign
  · have g := neg_abs_le l
    have a := hl.abs_lt lx
    have e := (hy.sub hl).abs_lt lx
    rw [abs_of_nonpos sign] at a e
    exact (screen.low lt (by linarith only [lt, (abs_lt.mp e).2])).trans
      (screen.low lt (by linarith only [g,a,lt])).symm
  · have g := le_abs_self u
    have a := hu.abs_lt lx
    have e := (hu.sub hy).abs_lt lx
    rw [abs_of_nonneg sign] at a e
    exact (screen.high lt (by linarith only [lt, (abs_lt.mp e).2])).trans
      (screen.high lt (by linarith only [g,a,lt])).symm

include sb hl hu lt

omit h [ElemTheory] in
private theorem steady {x y : K} (kx : kappa b.yr x < s)
    (hy : High (kappa b.yr x + b.blank) (y-x)) :
    screen l u y = screen l u x :=
  steady' (low_kappa _ (kx.trans_le sb)) (hl.high kx) (hu.high kx) lt
    (hy.mono (le_add_of_nonneg_right (blank_pos b).le))

include sa pad

private theorem radial_hol (X : KV 4) :
    Hol (radial b l u) (disc (cid b) X) := by
  rcases lt_or_ge (kappa b.yr (b.ann.level X)) s with k|k
  · refine (Hol.const (screen l u (b.ann.level X))).congr fun Y d => Eq.symm ?_
    refine steady sb hl hu lt k (Door.high_level h.regular ?_)
    exact disc_anti ((add_le_add_left (add_le_add_left (k.le.trans sb) _) _).trans h.cid_room) d
  · have tube := h.tube ((price_kappa ..).mono (sa.trans k))
    refine ((screen.uniform pad).hol (b.ann.level X)).comp
      ((h.level_hol tube).mono (disc_anti h.cid_w)) fun Y d => Door.high_level h.regular ?_
    exact disc_anti ((add_le_add_left (add_le_add_left sb _) _).trans h.cid_room) d

theorem lid_radial : Lid b (radial b l u) where
  wx T B le := by
    rintro _ rfl g p hp
    have d : DayProbe b p := ⟨T,B,le,g,hp⟩
    have e : Arc (fun t => screen l u (p t 2)) := by
      rcases lt_or_ge (kappa b.yr (p 0 2)) s with k|k
      · exact (Arc.const _).congr fun _ i => (steady sb hl hu lt k (d.radial i)).symm
      · exact ((screen.uniform pad).hol (p 0 2)) (arc_pi_iff.mp hp.arc 2)
          fun _ i => (d.radial i).mono (add_le_add_left k _)
    exact e.congr fun _ i => congrArg _ (Door.level_chart h.regular (d.inside h i)).symm
  wide := ⟨(screen.lifts ..).comp h.level_lifts (fun _ _ => trivial),
    h.radial_hol sa sb hl hu lt pad⟩
  period _ _ _ := congrArg (screen l u) (h.level_shift ..)
  price _ := screen.price ..

end

theorem radial_gap [ElemTheory] {l u} (d : Gap b l u) :
    Lid b (radial b l u) :=
  h.lid_radial (small_cost b) le_rfl d.left.cost.price d.right.cost.price d.lt
    (d.cost.low.mono (le_add_of_nonneg_right (blank_pos b).le))

end Shelter

namespace Gap
variable {l u : K} (d : Gap b l u) {X : KV 4}
include d

theorem radial_zero (x : Fuzzy (b.ann.level X) l) :
    radial b l u X = 0 := screen.fuzzy_low d.separate x

theorem radial_one (x : Fuzzy u (b.ann.level X)) :
    radial b l u X = 1 := screen.fuzzy_high d.separate x

end Gap

/-! ### Angle masks on Cartesian fields

We can multiply such masks in as long as we're restricted to the
chamber depth.
-/

open Classical in
def angleMask (b : Book) (g : K → K) (X : KV 4) : K :=
  if h : ∃ q ∈ b.ann.band, b.ann.chart q = X then
    g (b.ann.a * h.choose 3)
  else 0

/-- Lifting pocket formulas on a tube. -/
def Frames (b : Book) : Prop :=
  ∀ f : KV 4 → K, (∀ X, f X ≠ 0 → Price (2*b.d) (b.ann.level X)) →
    LiftsOn (f ∘ b.ann.pocketChart) {p | High b.d (p 2)} → Lifts f

namespace Shelter
variable (h : Shelter a) {g : K → K} (w : Angle b g)
include h w

private theorem angle_in {q : KV 4} (hq : q ∈ b.ann.band) :
    angleMask b g (b.ann.chart q) = g (b.ann.a * q 3) := by
  have ex : ∃ t ∈ b.ann.band, b.ann.chart t = b.ann.chart q := ⟨q,hq,rfl⟩
  rw [angleMask, dite_eq_left ex]
  have m := (h.regular.chart_eq ex.choose_spec.1 hq).mp ex.choose_spec.2
  simpa only [Pi.sub_apply, mul_sub, add_sub_cancel] using w.turn (b.ann.a * q 3) m.2.2.2

theorem angle_pocket {p} (hp : p ∈ b.ann.pocketBand) :
    angleMask b g (b.ann.pocketChart p) = g (p 3) := by
  refine (h.angle_in w (q := b.ann.pocket p) hp).trans (congrArg _ ?_)
  exact mul_div_cancel₀ _ h.regular.a.pos.ne'

omit w in
private theorem angle_out {X} (hx : X ∉ b.ann.tube) :
    angleMask b g X = 0 := by
  unfold angleMask
  refine dite_eq_right ?_
  rintro ⟨q,hq,rfl⟩
  exact hx (h.regular.toCharted.into hq)

theorem angle_shift (t z : K) (X : KV 4) :
    angleMask b g (AxK.shiftT t (AxK.rot z X)) = angleMask b g X := by
  by_cases hx : X ∈ b.ann.tube
  · obtain ⟨q,hq,rfl⟩ := h.regular.onto hx
    have ha : slide t z q ∈ b.ann.band := by
      change b.ann.Wide (q 2 + 0)
      rwa [add_zero]
    rw [← h.regular.chart_slide hq, h.angle_in w ha, h.angle_in w hq]
    change g (_ * (q 3 + 0)) = _
    rw [add_zero]
  rw [h.angle_out hx, h.angle_out]
  change ¬ b.ann.Wide _
  rwa [h.regular.pitch_time, h.regular.pitch_rot]

omit h in
theorem angle_price : Price 0 (angleMask b g) := by
  intro X
  unfold angleMask
  split
  · exact w.price _
  · exact Price.zero

omit w in
theorem chart_around {X} (hx : Price (largeCost b) (b.ann.level X)) :
    ∃ q : KV 4 → KV 4, Hol q (disc (cid b) X) ∧
      ∃ q₀, ∀ Y ∈ disc (cid b) X,
        q Y ∈ b.ann.band ∧ b.ann.chart (q Y) = Y ∧ High (2*b.d) (q Y - q₀) := by
  obtain ⟨q,hq,rfl⟩ := h.regular.onto (h.tube hx)
  let c : K × K := (q 1, q 3)
  have m : b.ann.Branch c (b.ann.chart q) :=
    ⟨q,hq,by simp [c],by simp [c],rfl⟩
  refine ⟨b.ann.unchart c,?_,q,?_⟩
  · refine (h.regular.unchart_reg.hol (c,_) m).comp (f := fun y => (c,y)) ?_ ?_
    · exact fun _ hg _ => arc_prod_iff.mpr ⟨.const _,hg⟩
    · intro Y i
      exact high_prod_iff.mpr ⟨by change High _ (c-c); rw [sub_self]; exact .zero,disc_anti h.cid_w i⟩
  intro Y d
  have d' := disc_anti (le_trans (add_le_add_left (le_add_of_nonneg_right (blank_pos b).le) _)
    h.cid_room) d
  have gy : Y ∈ b.ann.tube :=
    h.tube (by simpa using ((Door.high_level h.regular d').price.mono (small_cost b)).add hx)
  obtain ⟨p,hp,rfl,n⟩ := Door.chart_near h.regular (by linarith only [d_pos b]) hq gy d'
  have ne (i) : |p i - q i| < 2 := by
    have v := ((high_pi_iff.mp n) i)
    have vy := (v.mono (by linarith only [d_pos b])).abs_lt ExactPrice.one.low
    rw [abs_one] at vy
    exact vy.trans (by norm_num)
  rw [h.regular.unchart_chart hp (ne 1) (ne 3)]
  exact ⟨hp,rfl,n⟩

theorem angle_hol {X} (hx : Price (largeCost b) (b.ann.level X)) :
    Hol (angleMask b g) (disc (cid b) X) := by
  obtain ⟨q,hq,p,around⟩ := h.chart_around hx
  refine ((w.wide.hol (b.ann.a * p 3)).comp ((Hol.const b.ann.a).mul (hq.apply 3)) ?_).congr ?_
  · intro Y d
    have v := high_pi_iff.mp (around Y d).2.2 3
    change High _ (_ - _)
    rw [← mul_sub]
    exact (h.regular.a.val.mul_high v).mono
      (by linarith only [ap_large b, large_d b, h.w_d, d_pos b])

  · intro Y d
    obtain ⟨y,eq,_⟩ := around Y d
    exact (h.angle_in w y).symm.trans (congrArg _ eq)

omit w in
private theorem pocket_lifts :
    LiftsOn b.ann.pocketChart b.ann.pocketBand := by
  have hb : LiftsOn b.ann.pocket b.ann.pocketBand := by
    apply LiftsOn.pi
    intro i
    simp only [Ann.pocket, Ann.atDepth, div_eq_mul_inv]
    fin_cases i
    · exact ((LiftsOn.id.apply 0).mul (.const _)).mul (.const _)
    · exact ((LiftsOn.id.apply 1).mul (.const _)).mul (.const _)
    · exact (LiftsOn.const _).add ((LiftsOn.id.apply 2).mul (.const _))
    · exact (LiftsOn.id.apply 3).mul (.const _)
  exact h.regular.chart_reg.lifts.comp hb (fun _ hp => hp)

theorem angle_wx (T B : ℝ) (k : b.blank ≤ B) :
    Test b.ann (day b.yr T B) (fun _ => angleMask b g) := by
  rintro _ rfl c p hp
  have d : DayProbe b p := ⟨T,B,k,c,hp⟩
  refine ((w.wide.hol (p 0 3)) (hp.arc.apply 3)
    (fun _ i => (d.angle i).mono ?_)).congr (fun _ i => (h.angle_pocket w (d.inside h i)).symm)
  linarith only [blank_pos b, ap_large b, large_d b, d_pos b]

/-- Can multiply in an angle mask when restricted to depth. -/
theorem lid_angle (hf : Frames b) {f} (l : Lid b f)
    (depth : ∀ X, f X ≠ 0 → Price (2*b.d) (b.ann.level X)) :
    Lid b (f * angleMask b g) where
  wx _ _ k _ i _ _ p := (l.wx _ _ k i p).mul (h.angle_wx w _ _ k i p)
  wide := by
    constructor
    · refine hf _ (fun X z => depth X (left_ne_zero_of_mul z)) ?_
      have wa : LiftsOn (angleMask b g ∘ b.ann.pocketChart) b.ann.pocketBand :=
        (w.wide.lifts.comp (LiftsOn.id.apply 3) (fun _ _ => trivial)).congr
          fun _ i => (h.angle_pocket w i).symm
      refine ((l.wide.lifts.comp h.pocket_lifts (fun _ _ => trivial)).mul wa).mono ?_
      exact fun _ i => h.pocket ((High.price i).mono (by linarith only [large_d b, d_pos b]))
    · intro X
      by_cases e : ∃ Y ∈ disc (cid b) X, f Y ≠ 0
      · obtain ⟨Y,d,y⟩ := e
        rw [← disc_eq d]
        exact (l.wide.hol Y).mul (h.angle_hol w ((depth Y y).mono (small_cost b)))
      · push Not at e
        exact (Hol.const 0).congr fun _ i => by rw [Pi.mul_apply, e _ i, zero_mul]
  period _ _ _ := congrArg₂ (·*·) (l.period ..) (h.angle_shift w ..)
  price X := by simpa only [zero_add] using! (l.price X).mul (angle_price w X)

end Shelter

/-! ## Chamber blocks -/

/-- A depth-angle block. -/
def block (b : Book) (l u : K) (α : ℝ) : Set (KV 4) :=
  {X | Fuzzy l (b.ann.level X) ∧ Fuzzy (b.ann.level X) u ∧
       b.dial.Admit b.ann (K.real α) X}

theorem block_mono {l u l' u' : K} {α β : ℝ}
    (sl : l ≤ l') (su : u' ≤ u) (sa : α ≤ β) :
    block b l' u' β ⊆ block b l u α :=
  fun _ x => ⟨x.1.trans_left sl, x.2.1.trans_right su,
    x.2.2.mono b.yr.nextScale.Δ_pos.le (K.real_strictMono.monotone sa)⟩

namespace Shelter
variable (h : Shelter a)
variable {l u l' u' : K} {α β : ℝ}

include h in
theorem block_width (hl : Mark b l) (hu : Mark b u) {X} (x : X ∈ block b l u α) :
    disc (radius b) X ⊆ block b l u α :=
  fun _ d => ⟨h.lower_width hl.cost.low x.1 d, h.upper_width hu.cost.low x.2.1 d,
    h.admit_of_near (span hl hu x.1 x.2.1).earn.price x.2.2 d⟩

private def strip (b : Book) (l u l' u' : K) :=
  radial b l l' * (1 - radial b u' u)

variable (L : Gap b l l') (U : Gap b u' u)
include L U

private theorem strip_supp {X} (hn : strip b l u l' u' X ≠ 0) :
    Fuzzy l (b.ann.level X) ∧ Fuzzy (b.ann.level X) u := by
  change radial _ _ _ X * (1 - radial _ _ _ X) ≠ 0 at hn
  constructor
  · refine .of_le (le_of_not_ge fun k => hn ?_)
    rw [L.radial_zero (.of_le k), zero_mul]
  · refine .of_le (le_of_not_ge fun k => hn ?_)
    rw [U.radial_one (.of_le k), sub_self,mul_zero]

include h in
private theorem pack [ElemTheory] (hf : Frames b) {g} (hg : Angle b g)
    (one : ∀ x, b.dial.Ap b.ann (K.real β) x → g x = 1)
    (supp : ∀ x, g x ≠ 0 → b.dial.Ap b.ann (K.real α) x) :
    ∃ f, Lid b f ∧
      (∀ X ∈ block b l' u' β, f X = 1) ∧ (∀ X, f X ≠ 0 → X ∈ block b l u α) := by
  have s X (n : strip b l u l' u' X ≠ 0) : Mark b (b.ann.level X) :=
    let p := strip_supp L U n; span L.left U.right p.1 p.2
  refine ⟨strip b l u l' u' * angleMask b g,h.lid_angle hg hf
    ((h.radial_gap L).mul (.sub .one (h.radial_gap U))) (fun X n => (s X n).cost.price),?_,?_⟩
  · rintro X ⟨xl,xu,p⟩
    obtain ⟨y,q,rfl,k⟩ := p
    rw [Pi.mul_apply, h.angle_in hg q, one _ k, mul_one, strip, Pi.mul_apply,
      Pi.sub_apply, Pi.one_apply, L.radial_one xl, U.radial_zero xu, sub_zero, mul_one]
  · intro X n
    rw [Pi.mul_apply] at n
    have nx := left_ne_zero_of_mul n
    exact ⟨(strip_supp L U nx).1,(strip_supp L U nx).2,by
      obtain ⟨y,q,rfl⟩ := h.regular.onto (h.tube (s X nx).earn.price)
      rw [h.angle_in hg q] at n
      exact ⟨y,q,rfl,supp _ (right_ne_zero_of_mul n)⟩⟩

end Shelter

namespace Shelter

theorem radial_cover [ElemTheory] (h : Shelter a) :
    ∃ f, Lid b f ∧
      (∀ X ∈ fund a, f X = 1) ∧
      (∀ X, f X ≠ 0 → Fuzzy (rear b) (b.ann.level X) ∧
        Fuzzy (b.ann.level X) (a.depth (-2))) := by
  have L := rear_floor b
  have U : Gap b (a.depth (-1)) (a.depth (-2)) := by
    have ht : (-1 : ℝ) < Rung.steps b.page + 2 :=
      lt_trans (by norm_num : (-1 : ℝ) < 0) (by positivity)
    simpa only [map_neg,map_one,map_ofNat] using h.day_gap (t' := -2) ht (by norm_num)
  refine ⟨strip b _ _ _ _,(h.radial_gap L).mul (.sub .one (h.radial_gap U)),
    ?_,fun _ => strip_supp L U⟩
  intro X x
  rw [strip, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, L.radial_one x.1,
    U.radial_zero x.2.1, sub_zero, mul_one]

theorem exists_lid (h : Shelter a) [PostTheory] [ElemTheory] {α β : ℝ} (k : α < β)
    (hf : Frames b) {l u l' u'}
    (L : Gap b l l') (U : Gap b u' u) :
    ∃ f, Lid b f ∧
      (∀ X ∈ block b l' u' β, f X = 1) ∧ (∀ X, f X ≠ 0 → X ∈ block b l u α) :=
  h.pack L U hf (h.angle k) (fun _ => h.shades_one k) (fun _ => h.shades_supp k)

end Shelter

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band
