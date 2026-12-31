module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Admiralty.Gem
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow.Sails

/-!
# Edge transport

* Aperture signals in dry geometry
* Travel signatures and estimates
* Luminosity under intrinsic edge travel
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Admiralty.Tower

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

/-!
## Aperture signals

On wires the impact parameter and time vary infinitesimally in
ring units. This gives brilliance for aperture signals even with
cutoffs at ring scale. We use these signals without walls here.

-/

section

open ZoomCalc Luma Split Bow Duhamel
open scoped Matrix

variable [Request] [Design] [Block]

open scoped KBnd

variable {b : Tower} {U U' a : K4} {z z' : Here} {v v' : Param} {t s : K}

open Silo Silo.Tabs

open Relay.Lens DSL Stave

structure Even (b : Tower) (f : Fn) : Prop extends b.Gleam f where
  disc {z z' : Here} : b.On z → High b.width (z'-z) → High εVal (f z' - f z)
  wire {S : Scale} {u} : b.Live true S u →
    ∀ i ∈ S.dom, High εVal (f (u i) - f (u S.o))

section
private theorem x_close (d : High 0 (b.Z U' - b.Z U)) : High 0 (b.X U' - b.X U) := by
  have e : ∀ U, b.c.a ⬝ᵥ b.Z U = b.X U := b.c.a_mer
  rw [← e, ← e, ← dotProduct_sub]
  zprice [d,b.c.aPrice]

private theorem Emerald.common [GenericTheory] (h : b.Emerald z) (k : b.Emerald z')
    (d : High 0 (b.Z z'.2 - b.Z z.2)) :
    High εVal (b.time z' - b.time z) ∧ High εVal (b.astern z' 2 - b.astern z 2) := by
  have w := (k.short.x.sub_symm.sub_trans (x_close d)).sub_trans h.short.x
  have p := (k.short.y.sub_symm.sub_trans (y_close d)).sub_trans h.short.y
  unfold lead at w
  unfold aim at p
  rw [←mul_sub, ←sub_div] at w
  rw [←sub_div] at p
  constructor
  · zprice [w,b.speed_exact,b.l_exact]
  · zprice [p,b.l_exact]

variable [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory]

theorem Live.edges {S u} (h : b.Live true S u) {i} (d : i ∈ S.dom) :
    High εVal (b.time (u i) - b.time (u S.o)) ∧
      High εVal (b.astern (u i) 2 - b.astern (u S.o) 2) := by
  by_cases k : b.Emerald (u S.o)
  · exact k.common (h.emerald k d) (h.wire.close i d)
  · have e := (h.loose k).stitch d
    rw [e.clock h.origin,e.impact h.origin,sub_self,sub_self]
    exact ⟨.zero,.zero⟩

theorem time_even (b : Tower) : b.Even b.time :=
  ⟨b.time_gem.toGleam,
    fun _ d => ((b.back_stable le_rfl d).apply 3).mono b.width_ring,fun h _ d => (h.edges d).1⟩

theorem impact_even (b : Tower) : b.Even (fun z => b.astern z 2) :=
  ⟨b.impact_gem.toGleam,
    fun _ d => ((b.back_stable le_rfl d).apply 2).mono b.width_ring,fun h _ d => (h.edges d).2⟩

end

/-- Bounded postcomposition on a quiet probe is temperate. -/
theorem temper_post [ArcTheory] {S : Scale} {f : S.I → K}
    (h : Fair S) {p} (q : S.Quiet p f)
    {r : K → K} (l : Hol r (disc p (f S.o))) (cost : ∀ t ∈ disc p (f S.o), Price 0 (r t)) :
    Temper S (fun i => r (f i)) where
  price := cost _ mem_disc_self
  ok := by
    have k : Hol (fun x => (r x : KC)) (disc p (f S.o)) :=
      fun _ e m => (l e m).ofK
    simpa only [KC.ofK_re] using (h.post k q).1
  little := h.little (fun i d => mem_disc.mp (l.mapsTo_disc cost (q.2.1 i d)))

section
variable {f : Fn}
variable [ArcTheory] [IntegrationTheory] [FourierTheory]

theorem Even.post (x : b.Even f) {r : K → K} (l : UniformZ εVal r)
    (cost : ∀ t, Price 0 (r t)) : b.Gem (fun z => r (f z)) := by
  have bright : b.Brilliant true (fun z => r (f z)) :=
    fun _ u h => temper_post h.fair (f := fun i => f (u i))
      ⟨x.lum h,h.fair.little (x.wire h)⟩ (l.hol _) (fun _ _ => cost _)
  exact ⟨⟨l.lifts.comp x.lift (fun _ _ => trivial),
    fun h => (l.hol _).comp (x.hol h) (fun _ d => x.disc h d),
    bright.luminous⟩, bright⟩

theorem Even.neg (x : b.Even f) : b.Even (fun z => -f z) where
  lift := x.lift.neg
  hol h := (x.hol h).neg
  lum := x.lum.neg
  disc h d := by rw [neg_sub_neg]; exact (x.disc h d).sub_symm
  wire h i d := by rw [neg_sub_neg]; exact (x.wire h i d).sub_symm

variable [ElemTheory]

theorem Even.ramp (x : b.Even f) (k : Low εVal (t-s)) :
    b.Gem (fun z => Bow.ramp ops s t (f z)) := by
  let c := (t-s)⁻¹
  simp only [Bow.ramp,ops,div_eq_mul_inv]
  refine x.post (r := fun y => K.smoothTransition ((y-s) * c)) ⟨?_,?_⟩
    (fun _ => Price.smoothTransition _)
  · exact ((LiftsOn.id.sub (.const _)).mul (.const _)).smoothTransition
  · intro y
    refine (hol_smoothTransition ((y-s)*c)).comp ((Hol.id.sub (.const _)).mul (.const _))
      (fun u d => ?_)
    rw [mem_disc,←sub_mul,sub_sub_sub_cancel_right]
    unfold c; zprice [mem_disc.mp d,k]

theorem Even.cutoff (x : b.Even f) (k : Low εVal (s-t)) :
    b.Gem (fun z => Bow.cutoff ops s t (f z)) :=
  (x.ramp k).mul (x.neg.ramp k)

end

/-! ## Raw aperture -/

def cloth (b : Tower) (z) :=
  b.cfg.awakeVal * b.m.canvas ops (b.astern z)
def glows (b : Tower) (z) :=
  b.cfg.awakeVal * b.m.light ops (b.astern z)
def hinge (b : Tower) (z) :=
  b.m.hinge ops (b.time z)
def shine (b : Tower) (z) :=
  b.cfg.awakeVal * b.m.shine ops (b.astern z 2)

/-- Gate for increasing (`forward`) or decreasing slope from child to root. -/
def gate (b : Tower) (forward : Bool) (z) :=
  b.m.gate ops (if forward then -(b.time z) else b.time z)

section
variable (b)

private theorem gap {i j : K} (k : Low 0 (i-j)) : Low εVal (i*b.l - j*b.l) := by
  rw [←sub_mul]
  zprice [k,b.l_exact]

theorem awake_price : Price 0 b.cfg.awakeVal := by
  unfold Setup.awakeVal; split; exact .one; exact .zero

variable [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory]

private theorem band_gem {i j p q r s : K} (h : Low 0 (i-j)) (k : Low 0 (p-q))
    (l : Low εVal (r-s)) :
    b.Gem (fun z => b.m.band ops i j p q r s (b.astern z 2)) := by
  unfold Mount.band
  cases b.m.inner
  · exact (b.impact_even.neg.ramp (b.gap k)).mul (b.impact_even.neg.ramp l)
  · exact b.impact_even.cutoff (b.gap h)

theorem cloth_gem : b.Gem b.cloth :=
  (Gem.const b.awake_price).mul
    ((b.band_gem (by norm_num; zprice []) (by norm_num; zprice []) (by norm_num; zprice [])).mul
      (b.time_even.cutoff (by norm_num; zprice [])))

theorem glows_gem : b.Gem b.glows :=
  (Gem.const b.awake_price).mul
    ((b.band_gem (by norm_num; zprice []) (by norm_num; zprice []) (by norm_num; zprice [])).mul
      (b.time_even.cutoff (by norm_num; zprice [])))

theorem shine_gem : b.Gem b.shine :=
  (Gem.const b.awake_price).mul (b.band_gem (by norm_num; zprice []) (by norm_num; zprice []) (by norm_num; zprice []))

theorem hinge_gem : b.Gem b.hinge :=
  b.time_even.ramp (b.gap (by norm_num; zprice []))

theorem gate_gem (forward) : b.Gem (b.gate forward) := by
  cases forward
  · exact b.time_even.ramp (b.gap (by norm_num; zprice []))
  · exact b.time_even.neg.ramp (b.gap (by norm_num; zprice []))

end

/-- Closed lighting aperture rectangle. -/
structure Mark (b : Tower) (a : K4) : Prop where
  band : b.m.Band 0.52 1.65 0.77 (a 2)
  time : |a 3| ≤ 1.5

theorem mark_of_light (h : b.m.light ops a ≠ 0) : b.Mark a := by
  have k := lt_of_le_of_ne (Shade.light ..).1 (Ne.symm h)
  unfold Mount.light at k
  have d := Shade.wide k b.pos (by norm_num)
  exact ⟨d.1,d.2⟩

theorem Mark.lineup (h : b.Mark a) : b.Lineup a where
  inner i := by
    have k := h.band; rw [Mount.Band, ite_eq_left i] at k
    apply slim_of
    rw [abs_div,abs_of_pos b.pos,div_le_iff₀ b.pos]
    exact k.trans (by karith [b.pos])
  outer i := by
    have k := h.band; rw [Mount.Band, ite_eq_right (by simp [i])] at k
    intro x d
    have l : Low εVal (0.01*b.l) := by zprice [b.l_exact]
    have p := d.abs_lt l
    rw [abs_of_pos (show 0 < 0.01*b.l by karith [b.pos]), abs_lt] at p
    constructor
    · karith [k.1,p.2,b.pos]
    · karith [k.2,p.1,show b.l ≤ 0.001 from b.ready.radius]
  time := slot_of (by kbnd [h.time])

theorem Lineup.ink (h : b.Lineup a) : b.m.ink ops a = 1 := by
  unfold Mount.ink
  apply Shade.full b.pos (by norm_num)
  refine ⟨?_, by kbnd [slot_bound h.time]⟩
  unfold Mount.Band
  split
  · rw [← div_le_iff₀ b.pos, ←abs_of_pos b.pos,←abs_div]
    exact (h.inner ‹_›).lt.le.trans (by norm_num)
  next i =>
    have ⟨p,q⟩ := (h.outer (by simpa using i)).range
    exact ⟨by karith [p,b.pos],q.le.trans (by norm_num)⟩

theorem gate_end (h : b.m.gate ops t ≠ 0) : t ≤ 0.1*b.l :=
  Shade.ramp_end (by karith [b.pos]) (lt_of_le_of_ne (Shade.ramp_range ..).1 (Ne.symm h))

end

/-!
## Travel data for a movement instruction

We need bounds and a memory plan for an edge move on the stage.
The edge goes up or down in slope, and the memory orientation
`σ` is *opposite*: we remember the motion from child to root.

-/

section

open ZoomCalc Luma Split Bow Duhamel
open scoped Matrix

variable [Request] [Design] [Block]

variable {b : Tower} {U U' a : K4} {z z' : Here} {v v' : Param} {t s : K}

open Silo Silo.Tabs

open Relay.Lens DSL Stave

open ChirpPair

open Set

def shade (i : Bool) : KC →ₗ[K] K :=
  match i with
  | false => KC.reₗ
  | true => KC.imₗ

theorem shade_price {x : KC} {p} (h : Price p x) (i) : Price p (shade i x) :=
  match i with
  | false => h.re
  | true => h.im

theorem compact_range [IntegrationTheory] {t : K} (k : 0 ≤ t) : CompactZ (Icc (-t) t) := by
  rw [← uIcc_of_le (neg_le_self k), ← boxZ_set_k]
  exact MeasureZ.compact_set _

structure Travel extends Move where
  legal : toMove.Legal 0

namespace Travel

variable (m : Travel) {q : KV 2}

def σ := -m.side.sign
def forward := match m.side with | .plus => false | .minus => true

theorem sign : m.σ = 1 ∨ m.σ = -1 := by
  unfold σ
  cases m.side
  · exact .inr rfl
  · exact .inl (neg_neg 1)

theorem sq : m.σ ^ 2 = 1 := by rcases m.sign with h|h <;> rw [h] <;> ring
theorem price : Price 0 m.σ := by rcases m.sign with h|h <;> rw [h] <;> zprice []

theorem gate_clock (h : b.gate m.forward z ≠ 0) : -0.1*b.l ≤ m.σ*b.time z := by
  have r := gate_end h
  unfold forward at r
  unfold σ
  cases eq : m.side <;> rw [eq] at r
  · change b.time z ≤ _ at r
    rw [Side.sign]
    karith [r]
  · change -b.time z ≤ _ at r
    rw [Side.sign]
    karith [r]

def read (q : KV 2) := (-m.σ*q 0, -m.σ*q 1)

def clip (t : K) :=
  K.smoothTransition (4000 + t) * K.smoothTransition (4000 - t)

def part (i : Bool) (q : KV 2) : K :=
  shade i (m.kernel (m.read q)) * clip (q 1)

theorem clip_in (k : |t| ≤ 3000) : clip t = 1 := by
  rw [clip, K.smoothTransition.one_of_one_le (by karith [abs_le.mp k]),
    K.smoothTransition.one_of_one_le (by karith [abs_le.mp k]), mul_one]

theorem clip_out (k : clip t ≠ 0) : |t| ≤ 4000 := by
  obtain ⟨l,r⟩ := mul_ne_zero_iff.mp k
  apply abs_le.mpr
  constructor
  · by_contra! p
    exact l (K.smoothTransition.zero_of_nonpos (by karith [p]))
  · by_contra! p
    exact r (K.smoothTransition.zero_of_nonpos (by karith [p]))

theorem support (k : m.kernel (m.read q) ≠ 0) : q 0 ∈ Icc (1/2) 2 := by
  have h : 1/2 ≤ -m.σ * (-m.σ * q 0) := by
    rw [show -m.σ = m.side.sign from neg_neg _]
    simpa only [read, σ, neg_neg] using m.legal.kernel.separation k
  have h' : |-m.σ * q 0| ≤ 2 := m.legal.kernel.support k
  rcases m.sign with e|e <;> rw [e] at h h' <;> constructor <;> karith [abs_le.mp h',h]

theorem kernel_ne {i} (h : m.part i q ≠ 0) : m.kernel (m.read q) ≠ 0 := by
  intro e
  exact h (by rw [part,e,map_zero,zero_mul])

theorem part_end (i) (k : 2 < q 0) : m.part i q = 0 :=
  not_ne_iff.mp fun h => k.not_ge (m.support (m.kernel_ne h)).2

theorem part_uniform [ElemTheory] (i) : UniformZ 0 (m.part i) where
  lifts := by
    have rd : Lifts m.read := LiftsOn.pair
      (.mul (.const _) (.apply .id _)) (.mul (.const _) (.apply .id _))
    exact LiftsOn.mul
      (.linear (m.legal.kernel.uniform.lifts.comp rd (mapsTo_univ ..)) _)
      (.mul (.smoothTransition (.add (.const _) (.apply .id _)))
        (.smoothTransition (.sub (.const _) (.apply .id _))))
  hol x := by
    have rd : Hol m.read (disc 0 x) := .pair
      (.mul (.const _) (.apply .id _)) (.mul (.const _) (.apply .id _))
    have pd : MapsTo m.read (disc 0 x) (disc 0 (m.read x)) := by
      rintro y (d : High 0 (y-x))
      have h j : High 0 (-m.σ*y j - -m.σ*x j) := by
        rw [← mul_sub]
        zprice [m.price, show High 0 (y j - x j) from d.apply j]
      exact (h 0).pair (h 1)
    refine .mul (.linear ((m.legal.kernel.uniform.hol _).comp rd pd) _) (.mul ?_ ?_)
    · refine (hol_smoothTransition (4000 + x 1)).comp
        (.add (.const _) (.apply .id _)) ?_
      rintro y (d : High 0 (y-x))
      change High 0 (_ - _)
      rw [add_sub_add_left_eq_sub]
      exact d.apply 1
    · refine (hol_smoothTransition (4000 - x 1)).comp
        (.sub (.const _) (.apply .id _)) ?_
      rintro y (d : High 0 (y-x))
      change High 0 (_ - _)
      rw [show 4000-y 1 - (4000-x 1) = -(y 1-x 1) by ring]
      exact (d.apply 1).neg

theorem part_price [GenericTheory] [ElemTheory] [IntegrationTheory] (i) :
    ∃ p, ∀ q, Price p (m.part i q) := by
  have k : CompactZ {x : KV 2 | ∀ j, x j ∈ Icc (-4000) 4000} :=
    CompactZ.pi fun _ => compact_range (by karith)
  obtain ⟨p,c⟩ := k.exists_price_image ((m.part_uniform i).lifts.mono (subset_univ _))
  refine ⟨p,fun q => ?_⟩
  by_cases h : m.part i q = 0
  · rw [h]; exact Price.zero
  refine c _ fun j => ?_
  fin_cases j
  · obtain ⟨l,r⟩ := m.support (m.kernel_ne h)
    change q 0 ∈ _
    exact ⟨(by karith : (-4000 : K) ≤ 1/2).trans l,r.trans (by karith)⟩
  · exact abs_le.mp (clip_out (mul_ne_zero_iff.mp h).2)

end Travel

theorem secant [IntegrationTheory] {D : Set K} {f g : K → K} (v : uIcc s t ⊆ D)
    (l : LiftsOn f D) (d : ∀ x ∈ D, HasDifZ f x 1 (g x)) :
    ∃ x ∈ D, f t - f s = g x * (t-s) := by
  rcases lt_trichotomy s t with h|h|h
  · rw [uIcc_of_le h.le] at v
    obtain ⟨x,m,e⟩ := mean_valueZ h (l.mono v) (fun _ m => d _ (v (Ioo_subset_Icc_self m)))
    exact ⟨x,v (Ioo_subset_Icc_self m),e⟩
  · exact ⟨_,v left_mem_uIcc,by rw [h,sub_self,sub_self,mul_zero]⟩
  · rw [uIcc_of_ge h.le] at v
    obtain ⟨x,m,e⟩ := mean_valueZ h (l.mono v) (fun _ m => d _ (v (Ioo_subset_Icc_self m)))
    exact ⟨x,v (Ioo_subset_Icc_self m),by rw [← neg_sub,e,← mul_neg,neg_sub]⟩

section
variable [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory] [TransferTheory] [FilterTheory]

theorem On.tilt_secant (h : b.On z) (x : s ∈ slot) (y : t ∈ slot) :
    ∃ r ∈ Icc (0.001 : K) 0.004, b.tilt (b.atTime z t) - b.tilt (b.atTime z s)
      = b.step * r * (t-s) := by
  obtain ⟨u,v,e⟩ := secant (slot_sub x y) (b.tilt_gem.slot_lift h) (fun _ => h.has_tilt)
  exact ⟨_, (h.atTime v).rate,e⟩

theorem On.abscissa_secant (h : b.On z) (x : s ∈ slot) (y : t ∈ slot) :
    ∃ r ∈ Icc (0.4 : K) 0.6, b.abscissa (b.atTime z t) - b.abscissa (b.atTime z s)
      = b.step * r * (t-s) := by
  obtain ⟨u,v,e⟩ := secant (slot_sub x y) (b.abscissa_gem.slot_lift h) (fun _ => h.has_abscissa)
  exact ⟨_, (h.atTime v).charge,e⟩

theorem On.increasing (h : b.On z) :
    StrictMonoOn (fun s => b.tilt (b.atTime z s)) slot := by
  intro s x t y k
  obtain ⟨r,⟨p,-⟩,e⟩ := h.tilt_secant x y
  apply sub_pos.mp
  rw [e]
  exact mul_pos (mul_pos b.pos_step (by karith [p])) (sub_pos.mpr k)

end

namespace Travel

variable (m : Travel) (b)

def zoom := b.step / m.scale
theorem zoom_pos : 0 < m.zoom b := div_pos b.pos_step m.legal.scale

def sig (z : Here) : KV 2 :=
  ![m.σ / m.scale * b.tilt z, m.σ / m.scale * b.abscissa z]

def diff (z : Here) (s : K) := m.sig b z - m.sig b (b.atTime z s)
def span (z : Here) (s : K) := m.zoom b * (m.σ * b.time z - m.σ*s)

def χ (z : Here) (s : K) := m.kernel (m.read (m.diff b z s))

theorem at_slope (z s) :
    m.read (m.diff b z s) = m.scale⁻¹ •
      ((b.tilt (b.atTime z s), b.abscissa (b.atTime z s)) -
        (b.tilt z,b.abscissa z)) := by
  simp only [diff,sig,read,Pi.sub_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    Prod.mk_sub_mk, Prod.smul_mk, smul_eq_mul]
  rcases m.sign with h|h <;> rw [h] <;> congr 1 <;> ring

variable {b}

section
variable [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory] [TransferTheory] [FilterTheory]

theorem diff_rate (h : b.On z) (x : s ∈ slot) :
    ∃ r ∈ Icc (0.001 : K) 0.004, m.diff b z s 0 = r * m.span b z s := by
  obtain ⟨r,v,e⟩ := h.tilt_secant x h.time
  rw [b.now] at e
  refine ⟨r,v,?_⟩
  change m.σ / _ * _ - m.σ / _ * _ = _
  rw [← mul_sub, e]
  unfold span zoom
  ring

theorem diff_charge (h : b.On z) (x : s ∈ slot) :
    ∃ r ∈ Icc (0.4 : K) 0.6, m.diff b z s 1 = r * m.span b z s := by
  obtain ⟨r,v,e⟩ := h.abscissa_secant x h.time
  rw [b.now] at e
  refine ⟨r,v,?_⟩
  change m.σ / _ * _ - m.σ / _ * _ = _
  rw [← mul_sub, e]
  unfold span zoom
  ring

theorem advance (h : b.On z) (x : s ∈ slot) (d : m.σ*s ≤ m.σ*b.time z) :
    m.sig b (b.atTime z s) 0 ≤ m.sig b z 0 := by
  obtain ⟨r,⟨p,-⟩,e⟩ := m.diff_rate h x
  exact sub_nonneg.mp (show 0 ≤ m.diff b z s 0 from
    e.symm ▸ mul_nonneg (by karith [p]) (mul_nonneg (m.zoom_pos b).le (sub_nonneg.mpr d)))

theorem near (h : b.On z) (x : s ∈ slot) (k : m.χ b z s ≠ 0) :
    0 < m.span b z s ∧ m.span b z s ≤ 2000 := by
  obtain ⟨r,⟨p,-⟩,e⟩ := m.diff_rate h x
  obtain ⟨l,u⟩ := m.support k
  rw [e] at l u
  have pos := pos_of_mul_pos_right (show 0 < r * m.span b z s from lt_of_lt_of_le (by karith) l)
    (by karith [p])
  exact ⟨pos, by karith [mul_le_mul_of_nonneg_right p pos.le,u]⟩

theorem order (h : b.On z) (x : s ∈ slot) (k : m.χ b z s ≠ 0) :
    m.σ*s < m.σ*b.time z :=
  sub_pos.mp (pos_of_mul_pos_right (m.near h x k).1 (m.zoom_pos b).le)

theorem part_eq (h : b.On z) (x : s ∈ slot) (i) :
    m.part i (m.diff b z s) = shade i (m.χ b z s) := by
  change shade i (m.χ b z s) * clip _ = _
  by_cases k : m.χ b z s = 0
  · rw [k,map_zero,zero_mul]
  obtain ⟨p,q⟩ := m.near h x k
  obtain ⟨r,⟨l,u⟩,e⟩ := m.diff_charge h x
  rw [e,clip_in,mul_one]
  have rp : 0 ≤ r := by karith [l]
  rw [abs_of_nonneg (mul_nonneg rp p.le)]
  karith [mul_le_mul u q p.le (by karith)]

end

/-! ## Flight plan -/

variable (b)

def factor := b.c.scale * m.zoom b

theorem factor_pos : 0 < m.factor b := by
  have e : b.c.m = b.m.speed := by unfold Duhamel.Chart.m; rw [b.pitch]; rfl
  have p : 0 < b.c.m := e.symm ▸ lt_of_le_of_ne (K.sqrt_nonneg _) b.speed_exact.2.ne_zero.symm
  exact mul_pos (div_pos b.cpos p) (m.zoom_pos b)

private theorem budget_exists :
    ∃ p, 0 ≤ p ∧ Price (-p) (m.factor b) ∧ (0 < p → Low (-p) (m.factor b)) := by
  obtain ⟨p,e⟩ := exists_exact (m.factor_pos b).ne'
  rcases le_or_gt 0 p with k|k
  · exact ⟨0,le_rfl,by zprice [e,k], fun i => (lt_irrefl _ i).elim⟩
  · exact ⟨-p,neg_nonneg.mpr k.le,by rw [neg_neg]; exact e.1,
      fun _ => by rw [neg_neg]; exact e.2⟩

@[no_expose] def budget := (m.budget_exists b).choose

theorem budget_cost : 0 ≤ m.budget b := (m.budget_exists b).choose_spec.1
theorem budget_price : Price (-m.budget b) (m.factor b) :=
  (m.budget_exists b).choose_spec.2.1
theorem budget_low : 0 < m.budget b → Low (-m.budget b) (m.factor b) :=
  (m.budget_exists b).choose_spec.2.2

def plan : Chart.Plan true where
  σ := m.σ
  sign := m.sq
  M := m.budget b
  cost := m.budget_cost b
  c := ![m.factor b * b.rate0, m.factor b * b.charge0]
  price := fun i => by
    fin_cases i
    · change Price _ (_ * b.rate0)
      zprice [m.budget_price b, b.rate0_exact]
    · change Price _ (_ * b.charge0)
      zprice [m.budget_price b, b.charge0_exact]
  forward := mul_nonneg (m.factor_pos b).le b.rate0_pos.le
  speed k := by
    change Low _ (_ * b.rate0)
    zprice [m.budget_low b k, b.rate0_exact]
  free := by simp

def motion (z : Here) := ![m.factor b * b.rate z, m.factor b * b.charge z]

variable [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory] [TransferTheory] [FilterTheory]

theorem sig_gleam (i : Fin 2) : b.Gleam (fun z => m.sig b z i) := by
  fin_cases i
  · exact .mul (.const _) b.tilt_gem.toGleam
  · exact .mul (.const _) b.abscissa_gem.toGleam

theorem motion_gleam (i : Fin 2) : b.Gleam (fun z => m.motion b z i) := by
  fin_cases i
  · exact .mul (.const _) b.rate_gem.toGleam
  · exact .mul (.const _) b.charge_gem.toGleam

theorem error (i) :
    b.Paint true (-(m.plan b).M + εVal/2) (fun z => m.motion b z i - (m.plan b).c i) where
  lum := (m.motion_gleam b i).lum.sub (.const _)
  lift := .sub ((m.motion_gleam b i).lift.mono (fun _ e => e.on)) (.const _)
  price {z} e := by
    change Price (-m.budget b + εVal/2) _
    fin_cases i
    · change Price _ (_ * b.rate z - _ * b.rate0)
      rw [← mul_sub]
      zprice [e.rate_cost, m.budget_price b, εVal_pos]
    · change Price _ (_ * b.charge z - _ * b.charge0)
      rw [← mul_sub]
      zprice [e.charge_cost, m.budget_price b, εVal_pos]

variable {b}

theorem derivative (e : b.Emerald (b.atTime z t)) :
    ∃ v, HasDifZ (fun s => m.sig b (b.atTime z s)) t 1 v ∧
      (m.σ * b.c.scale) • v = m.motion b (b.atTime z t) := by
  have v : t ∈ slot := by simpa only [b.time_at] using e.on.time
  have x := e.on.has_tilt v
  have y := e.on.has_abscissa v
  simp only [b.at_at] at x y
  refine ⟨![m.σ/m.scale * (b.step*b.rate (b.atTime z t)),
    m.σ/m.scale * (b.step*b.charge (b.atTime z t))],?_,?_⟩
  · refine hasDifZ_pi_iff.mpr fun i => ?_
    fin_cases i
    · exact x.const_smul (m.σ/m.scale)
    · exact y.const_smul (m.σ/m.scale)
  · have u (a : K) :
        (m.σ * b.c.scale) * (m.σ/m.scale * (b.step*a)) = m.factor b * a := by
      unfold factor zoom
      rcases m.sign with h|h <;> rw [h] <;> ring
    funext i
    fin_cases i <;> exact u _

end Travel

end

/-!
## Travel preserves shimmer in dry geometry

Form the intrinsic affine-variable travel, with a child-light
signal, and use memory transport to prove shimmer. Only this
travel in dry geometry has to pass the sharp core tests.

-/

open ZoomCalc Luma Split Bow Duhamel
open scoped Matrix

variable [Request] [Design] [Block]

variable {b : Tower} {U U' a : K4} {z z' : Here} {v v' : Param} {t s : K}

open Silo Silo.Tabs

open Relay.Lens DSL Stave

open Set

/-- Integration range, inside the stage slot but including all light. -/
def hour : K := 1.52

theorem lo : -hour ∈ slot := slot_of (by unfold hour; exact abs_le.mpr ⟨by karith,by karith⟩)
theorem hi : hour ∈ slot := slot_of (by unfold hour; exact abs_le.mpr ⟨by karith,by karith⟩)

theorem hour_gt : 1.5 < hour := by unfold hour; karith

def watch := Icc (-hour) hour
def dial := boxZ (-hour) hour

theorem watch_eq : uIcc (-hour) hour = watch :=
  uIcc_of_le (by karith [hour_gt])

theorem dial_set : dial.set = watch := (boxZ_set_k ..).trans watch_eq

theorem watch_sub : watch ⊆ slot := watch_eq ▸ slot_sub lo hi

theorem watch_in (h : |t| ≤ 1.5) : t ∈ watch := abs_le.mp (h.trans hour_gt.le)

/-- Change both ends in an oriented integral using strict support. -/
theorem dial_oriented [IntegrationTheory] {f : K → K}
    (l : LiftsOn f slot) (st : s ∈ slot) (en : t ∈ slot)
    {σ : K} (sign : σ = 1 ∨ σ = -1)
    (band : ∀ x ∈ slot, f x ≠ 0 → |x| < hour ∧ σ*s < σ*x ∧ σ*x < σ*t) :
    σ * integralZ (boxZ s t) f = integralZ dial f := by
  let a := σ * -hour
  let b := σ * hour
  have av : a ∈ slot := by
    rcases sign with rfl|rfl <;> simp only [a,one_mul,neg_mul,neg_neg] <;>
      [exact lo; exact hi]
  have bv : b ∈ slot := by
    rcases sign with rfl|rfl <;> simp only [b,one_mul,neg_mul] <;> [exact hi; exact lo]
  have left : integralZ (boxZ a s) f = 0 := by
    refine (box_congr ?_).trans (integralZ_zero _)
    intro x k
    by_contra p
    obtain ⟨lt,h,-⟩ := band _ (slot_sub av st k) p
    unfold a at k
    rcases mem_uIcc.mp k with k|k <;> rcases sign with rfl|rfl <;>
      karith [h,k,abs_lt.mp lt]
  have right : integralZ (boxZ t b) f = 0 := by
    refine (box_congr ?_).trans (integralZ_zero _)
    intro x k
    by_contra p
    obtain ⟨lt,-,h⟩ := band _ (slot_sub en bv k) p
    unfold b at k
    rcases mem_uIcc.mp k with k|k <;> rcases sign with rfl|rfl <;>
      karith [h,k,abs_lt.mp lt]
  have r := boxZ_add_k (l.mono (union_subset (slot_sub st en) (slot_sub en bv)))
  rw [right,add_zero] at r
  have k := boxZ_add_k (l.mono (union_subset (slot_sub av st) (slot_sub st bv)))
  rw [left,zero_add] at k
  rw [r,k]
  unfold a b dial
  rcases sign with rfl|rfl
  · rw [one_mul,one_mul,one_mul]
  · rw [neg_one_mul,neg_one_mul,neg_one_mul,neg_neg,
      boxZ_symm_k (l.mono (slot_sub lo hi)),neg_neg]

namespace Travel

variable (m : Travel) (b) {hard : Bool}

/-- Signal from a weighted child source f. -/
def travel (f : Here → KC) (z : Here) :=
  integralZ dial (fun s => f (b.atTime z s) * m.χ b z s)

def travelPart (f : Fn) (i : Bool) (z : Here) :=
  integralZ dial (fun s => f (b.atTime z s) * shade i (m.χ b z s))

variable {b}
variable [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory] [TransferTheory] [FilterTheory]

theorem travel_lum {f : Fn} {p} (lum : b.Luminous hard f) (l : LiftsOn f b.stage)
    (price : ∀ z, b.Emerald z → Price p (f z))
    (support : ∀ z, b.On z → f z ≠ 0 → |b.time z| ≤ 1.5 ∧ -0.1*b.l ≤ m.σ*b.time z)
    (i) : b.Luminous hard (m.travelPart b f i) := by
  obtain ⟨q,cost⟩ := m.part_price i
  have off : ∀ z, b.On z → m.σ*b.time z ≤ -0.2*b.l → f z = 0 := by
    intro z h k
    by_contra e
    karith [b.l_pos,k,(support _ h e).2]
  let A : b.Film hard true := {
    plan := m.plan b
    f := f
    p := p
    lum := lum
    lift := l
    price := price _
    off := fun _ => off _
    χ := m.part i
    r := q
    uniform := m.part_uniform i
    cost := cost
    support := fun _ => m.part_end i
    sig := m.sig b
    sharp := fun j => (m.sig_gleam b j).lum
    sig_lift := .pi (fun j => (m.sig_gleam b j).lift)
    advance := fun _ => m.advance
    drift := m.motion b
    error := m.error b
    derivative := m.derivative
  }
  refine ((Luminous.const m.σ).mul (A.luminous (q := 0) ?_)).congr ?_
  · exact fun _ => ⟨-1/2,by norm_num,by change K.real _ < 0; rw [map_div₀,map_neg,map_one,map_ofNat]; karith⟩
  intro z h
  have eq (s) (v : s ∈ slot) :
      A.line 0 z s = f (b.atTime z s) * shade i (m.χ b z s) := by
    rw [Film.line,Film.val,zero_add,← m.part_eq h v]
    rfl
  refine (dial_oriented (A.line_lift h) A.start_slot h.time m.sign ?_).trans
    (box_congr (fun s v => eq _ (slot_sub lo hi v)))
  intro s v k
  rw [eq _ v] at k
  obtain ⟨k₁,k₂⟩ := mul_ne_zero_iff.mp k
  have hit : m.χ b z s ≠ 0 := fun e => k₂ (by rw [e,map_zero])
  have w := support _ (h.atTime v) k₁
  rw [time_at] at w
  have start : m.σ*A.start = _ := A.start_early rfl
  exact ⟨w.1.trans_lt hour_gt,by karith [b.l_pos,start,w.2],m.order h v hit⟩
end Travel

def Azure (b : Tower) (hard : Bool) (f : Here → KC) :=
  ∀ ⦃S u⦄, b.Live hard S u → S.blue (fun i => f (u i))

variable {hard : Bool}

section
variable {f g : Here → KC}

theorem Azure.re (h : b.Azure hard f) : b.Luminous hard (fun z => (f z).re) :=
  fun _ _ l => (h l).1

theorem Azure.im (h : b.Azure hard f) : b.Luminous hard (fun z => (f z).im) :=
  fun _ _ l => (h l).2

theorem azure (r : b.Luminous hard (fun z => (f z).re)) (i : b.Luminous hard (fun z => (f z).im)) :
    b.Azure hard f :=
  fun _ _ l => ⟨r l,i l⟩

variable [ArcTheory] [IntegrationTheory] [FourierTheory]

theorem Luminous.cast {f} (h : b.Luminous hard f) : b.Azure hard (fun z => ↑(f z)) :=
  azure (by simpa using h) (by simp; exact .const _)

theorem Azure.mul (x : b.Azure hard f) (y : b.Azure hard g) :
    b.Azure hard (fun z => f z * g z) :=
  fun _ _ l => l.fair.toLegal.mul_blue (x l) (y l)

end

namespace Travel
variable (m : Travel)
variable [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory] [TransferTheory] [FilterTheory]

theorem travel_azure {f} {p} (lum : b.Azure hard f) (l : LiftsOn f b.stage)
    (price : ∀ z, b.Emerald z → Price p (f z))
    (support : ∀ z, b.On z → f z ≠ 0 → |b.time z| ≤ 1.5 ∧ -0.1*b.l ≤ m.σ*b.time z) :
    b.Azure hard (m.travel b f) := by
  have part (i j) : b.Luminous hard (m.travelPart b (fun z => shade i (f z)) j) := by
    refine m.travel_lum ?_ (l.linear _) (fun z h => shade_price (price z h) i)
      (fun z h k => support z h (fun e => k (by rw [e,map_zero]))) j
    cases i
    · exact lum.re
    · exact lum.im
  refine azure (((part false false).sub (part true true)).congr ?_)
    (((part false true).add (part true false)).congr ?_)
  · intro z _
    change _ = KC.reₗ _
    rw [travel,map_integralZ,travelPart,travelPart,← integralZ_sub]
    exact congrArg _ (funext fun _ => (KC.mul_re ..).symm)
  · intro z _
    change _ = KC.imₗ _
    rw [travel,map_integralZ,travelPart,travelPart,← integralZ_add]
    exact congrArg _ (funext fun _ => (KC.mul_im ..).symm)
end Travel

/-! ## Signals -/

def flash (n : ℕ) (x : K) : K :=
  K.smoothTransition (2^(n+1) * x - 1)

theorem flash_ne {n} (h : flash n s ≠ 0) : s ≠ 0 := by
  rintro rfl
  unfold flash at h
  exact h (K.smoothTransition.zero_of_nonpos (by karith))

theorem glows_mark (h : b.glows z ≠ 0) : b.Mark (b.astern z) :=
  mark_of_light (mul_ne_zero_iff.mp h).2

theorem stage_glows (h : b.glows z ≠ 0) : b.On z := (glows_mark h).lineup

theorem lifts_flash {A R : Type} [Reps A R] {f : A → K} {D : Set A}
    (x : LiftsOn f D) (n) : LiftsOn (fun z => flash n (f z)) D :=
  .smoothTransition (.sub (.mul (.const _) x) (.const _))

theorem Brilliant.flash [ArcTheory] [IntegrationTheory] [FourierTheory] [ElemTheory] {f : Fn}
    (x : b.Brilliant hard f) (n) : b.Brilliant hard (fun z => flash n (f z)) :=
  .smoothTransition (.sub (.mul (.const (by zprice [])) x) .one)

namespace Travel
variable (m : Travel) (b)

/-- Intrinsic child density with possible wall `w`. -/
def density (w : Fn) (z) :=
  (b.step * b.rate z) *
    (flash m.child (b.glows z * w z) * flash m.guard (b.gate m.forward z))

def lamp (w : Fn) (z) := flash m.root (b.glows z * w z)

def trace (w : Fn) (f : Here → KC) (z) :=
  (m.lamp b w z : KC) * m.travel b (fun u => (m.density b w u : KC) * f u) z

variable {b}
variable {w : Fn}

theorem lamp_mark (k : m.lamp b w z ≠ 0) : b.Mark (b.astern z) :=
  glows_mark (mul_ne_zero_iff.mp (flash_ne k)).1

theorem density_hit (k : m.density b w z ≠ 0) :
    b.Mark (b.astern z) ∧ -0.1*b.l ≤ m.σ*b.time z ∧ w z ≠ 0 := by
  obtain ⟨l,g⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp k).2
  obtain ⟨p,a⟩ := mul_ne_zero_iff.mp (flash_ne l)
  exact ⟨glows_mark p,m.gate_clock (flash_ne g),a⟩

variable [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory] [TransferTheory] [FilterTheory]

theorem density_lift (w' : LiftsOn w b.stage) :
    LiftsOn (m.density b w) b.stage :=
  .mul (.mul (.const _) b.rate_gem.lift)
    (.mul (lifts_flash (.mul b.glows_gem.lift w') _)
      (lifts_flash (b.gate_gem _).lift _))

theorem density_bright (w' : b.Brilliant hard w) :
    b.Brilliant hard (m.density b w) :=
  .mul (.mul (.const b.step_price) (b.rate_gem.bright.relax _))
    (.mul (.flash ((b.glows_gem.bright.relax _).mul w') _)
      (.flash ((b.gate_gem _).bright.relax _) _))

/-- Trace in shimmering geometry. Use with constant wall. -/
theorem trace_azure (wf : LiftsOn w b.stage) (w' : b.Brilliant hard w)
    {f} {p} (lum : b.Azure hard f) (l : LiftsOn f b.stage)
    (price : ∀ z, b.Emerald z → Price p (f z)) :
    b.Azure hard (m.trace b w f) := by
  have la : b.Luminous hard (m.lamp b w) :=
    (((b.glows_gem.bright.relax _).mul w').flash _).luminous
  have de := m.density_bright w'
  refine la.cast.mul (m.travel_azure (p := 0 + p) (de.luminous.cast.mul lum)
    ((m.density_lift wf).ofK.mul l) ?_ ?_)
  · exact fun z h => (de.price h.on).ofK.mul (price z h)
  intro z _ k
  obtain ⟨mark,g,-⟩ := m.density_hit (b := b) (w := w) (z := z)
    (fun e => k (by simp [e]))
  exact ⟨mark.time,g⟩
end Travel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Admiralty.Tower
