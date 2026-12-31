module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens.Floor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedWeak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens.Offset

/-!
# The relative displacement map

A shot has several congruences (`μ` nearby). We need a controlled way
to relocate positions between them. Use a slightly modified congruence,
fading the displacement parameter in an (unused) ink margin so that the
registration can be made identity outside.

Implementation by coordinate Newton step, fixed linearization at
the central congruence. Exact mutual inverses; price expansion.
We don't require any global injectivity of the central chart or of the
displaced shots. Correctness uses uniqueness **inside the local basin**.

`slide μ ν a` is the shift of ruling coordinates (source displacement
`μ`, target `ν`) for which **positions agree**.
Later this gives skew and unskew using `ν = 0` and `μ = 0`
respectively. This also lets us prove drift control for the
corresponding offset maps, including joints via the inversion
lemmas of `Offset`. Taking the global-width and sharp-probe perspectives
separately, this file proves arc stability in a form applicable also
to sharp paths.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens.Shot

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith RealArith
open DSL Stave Wing ZoomCalc Ultra Set
open scoped Matrix

variable [Zoom]

attribute [local irreducible] High Low Hol

section

variable {ρ : Type}
local notation "V" => (ρ → K)
local notation "B" => (V × Coord K)

variable {h : ℝ} {r : Gear} {f : (ρ → K) → Shot K} {g : Shot K}
  {μ ν : K} {a : Coord K}

/-! ## Fading -/

/-- One at ink ≥ 0.6, zero at ≤ 0.4 -/
def shutter (ink : K) : K :=
  K.smoothTransition (5*ink-2)

def Recipe.shutter (ink : ℝ) : ℝ :=
  Real.smoothTransition (5*ink-2)

open ZoomCalc.K.smoothTransition in
theorem shutter_mem (i : K) : shutter i ∈ Icc 0 1 :=
  ⟨nonneg _, le_one _⟩

theorem shutter_price (i : K) : Price 0 (shutter i) :=
  price01 (shutter_mem _)

theorem open_of {i : K} (hi : 6/10 ≤ i) : shutter i = 1 :=
  K.smoothTransition.one_of_one_le (by karith [hi])

theorem closed_of {i : K} (hi : i ≤ 4/10) : shutter i = 0 :=
  K.smoothTransition.zero_of_nonpos (by karith [hi])

theorem dim {a : Coord K} (ha : ¬g.Filled a) : g.ink a < 1/10 :=
  lt_of_not_ge (fun h => ha (bright_of_tenth h))

theorem dark {a : Coord K} (ha : ¬g.Filled a) : shutter (g.ink a) = 0 :=
  closed_of (by karith [dim ha])

theorem read_shutter {i : K} {j : Hy ℝ} (hj : Reads i j) :
    Reads (shutter i) (Recipe.shutter j) :=
  (((Reads.ofNat 5).mul hj).sub (.ofNat 2)).smoothTransition

theorem ev_shut {i : K} {j : Hy ℝ} (hj : Reads i j) (hi : i < 4/10) :
    Ev (Recipe.shutter j = 0) :=
  (((Reads.ofNat 5).mul hj).sub (.ofNat 2) |>.ev_lt Reads.zero (by karith [hi] : 5*i-2<0)).mono
    fun h => Real.smoothTransition.zero_of_nonpos h.le

theorem opens {i j : K} (hi : 7/10 ≤ i) (hj : High 0 (j-i)) : shutter j = 1 := by
  have h := hj.abs_lt (by zprice [] : Low 0 (1/10:K))
  rw [abs_of_pos (by karith : (0:K) < 1/10)] at h
  exact open_of (by karith [hi, (abs_lt.mp h).1])

theorem Quality.shutter_hol [ElemTheory] (q : Quality h r f) (x : B) :
    Hol (fun y : B => shutter ((f y.1).ink y.2)) (disc h x) := by
  unfold Hol
  intro c hc m
  have p (t : K) : Price 0 (5*(f (c t).1).ink (c t).2 - 2) :=
    (((Price.ofNat 5).mul (price01 ((q.meets _).aperture.ink _))).mono (by rarith)).sub (.ofNat 2)
  exact (((Arc.const 5).mul ((q.ink.hol x).arc hc m)).sub
    (.const 2)).smoothTransition fun _ _ => (p _).sub (p _)

theorem Quality.dark_near [ArcTheory] [Finite ρ] {x y : B} (q : Quality h r f)
    (hd : ¬ (f x.1).Filled x.2) (hy : Near h x y) : ¬ (f y.1).Filled y.2 :=
  fun i => hd <| (Site.near ⟨q, i⟩ (mem_disc.mpr hy.hi.sub_symm)).ink

/-! ## Faded congruence and registration -/

/-- Faded positions -/
def mist (g : Shot K) (μ : K) (a : Coord K) : K4 :=
  g.hit (μ * shutter (g.ink a)) a

def adjust (g : Shot K) (a : Coord K) : K4 →ₗ[K] Coord K :=
  unpackEquiv.toLinearMap.comp (Matrix.mulVecLin (g.core a)⁻¹)

def step (g : Shot K) (μ ν : K) (a d : Coord K) : Coord K :=
  d - g.adjust a (g.mist ν (a+d) - g.mist μ a)

def wavelength (g : Shot K) : ℝ :=
  Classical.epsilon (fun p => ExactPrice p g.tau)

open Classical in
/-- Relative displacement shift, in chart coordinates. -/
def slide (g : Shot K) (μ ν : K) (a : Coord K) : Coord K :=
  if g.Filled a then fixedZ (g.step μ ν a) (disc (g.wavelength/2) 0) else 0

theorem Solo.pitch (q : Solo h r g) : g.wavelength = r.pitch :=
  (show ExactPrice g.wavelength g.tau from
    Classical.epsilon_spec (show ∃ p, ExactPrice p g.tau from ⟨_, (q.meets 0).tau⟩)).uniq (q.meets 0).tau

theorem Quality.safe (q : Quality h r f) : 10^5*h < r.pitch :=
  by rarith [q.pitch_high, q.nonneg]

theorem Solo.half (q : Solo h r g) : h < r.pitch/2 :=
  by rarith [q.safe, q.nonneg]

theorem mist_zero (g : Shot K) : g.mist 0 = g.hit 0 :=
  funext fun _ => by rw [mist, zero_mul]

theorem dark_slide (ha : ¬g.Filled a) : g.slide μ ν a = 0 :=
  ite_eq_right ha

theorem high_shutter {p} {i} (h : High p μ) : High p (μ * shutter i) :=
  (h.mul_price (shutter_price i)).mono (by rarith)

variable [ArcTheory]

theorem split_dif (F : K → Coord K → K4) (hf : HolAt (Function.uncurry F) (0,a)) (μ d) :
    difZ (Function.uncurry F) (0,a) (μ,d) =
    difZ (F 0) a d + μ • difZ (fun z => F z a) 0 1 := by
  have e : (μ,d) = (0,d) + μ • ((1,0) : K × Coord K) := by simp [Prod.smul_mk]
  rw [e, hf.difZ_dir_add, hf.difZ_dir_smul, difZ_left, difZ_right]
  rfl

namespace Spot

theorem adjust_pos (s : Spot h r g a) (d) :
    g.adjust a (difZ g.chart.pos a d) = d := by
  rw [dif_pos (s.pos_inc.hol.at_disc mem_disc_self)]
  change unpack ((g.core a)⁻¹ *ᵥ (g.core a *ᵥ pack d)) = _
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr s.center.core_low.ne_zero), Matrix.one_mulVec, unpack_pack]

theorem pos_adjust (s : Spot h r g a) (v) :
    difZ g.chart.pos a (g.adjust a v) = v := by
  rw [dif_pos (s.pos_inc.hol.at_disc mem_disc_self)]
  change g.core a *ᵥ pack (unpack ((g.core a)⁻¹ *ᵥ v)) = _
  rw [pack_unpack, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr s.center.core_low.ne_zero), Matrix.one_mulVec]

theorem fixed_iff (s : Spot h r g a) (d) :
    g.step μ ν a d = d ↔ g.mist ν (a+d) = g.mist μ a := by
  rw [step, sub_eq_self, map_sub, sub_eq_zero,
    (Function.LeftInverse.injective s.pos_adjust).eq_iff]

variable [ElemTheory]

theorem mist_inc (s : Spot h r g a) :
    Inc h ((0:K),a) (Function.uncurry g.mist) := by
  have hs := (s.good.shutter_hol (0,a)).comp
    ((Hol.const 0).pair Hol.id.snd) (U := disc h ((0:K), a))
    (fun _ hy => Near.pair .self (Near.snd hy))
  have hi := (Hol.id.fst.mul hs).pair Hol.id.snd
  refine Inc.pull (g := Function.uncurry g.hit) ?_ hi ?_
  · simpa only [zero_mul] using s.hit_inc
  · intro y hy
    simp only [zero_mul]
    exact Near.pair (.zero (high_shutter (Near.fst hy).high)) (.snd hy)

theorem cancel (s : Spot h r g a) (μ d) :
    g.adjust a (difZ (Function.uncurry g.mist) (0,a) (μ,d)) =
      d + (μ * shutter (g.ink a)) • g.correction a := by
  have e : difZ (fun z => g.mist z a) 0 1 =
      difZ (Function.uncurry g.hit) (0,a) (shutter (g.ink a),0) :=
    difZ_congr_line (Filter.Eventually.of_forall fun t => by
      simp [mist, Prod.smul_mk])
  rw [split_dif _ (s.mist_inc.hol.at_disc mem_disc_self), mist_zero, difZ_congr s.match_hit, e,
    dif_hit (s.hit_inc.hol.at_disc mem_disc_self) s.match_hit, difZ_dir_zero, zero_add,
    map_add, s.adjust_pos, smul_smul, map_smul]
  rfl

variable {p : ℝ} {d : Coord K}

theorem mist_price (s : Spot h r g a) (hm : Price p μ) (hd : Price p d) (hp : h < p) :
    Price (2*p-20*h)
      (g.adjust a (g.mist μ (a+d) - g.mist 0 a) -
        (d + (μ * shutter (g.ink a)) • g.correction a)) := by
  rw [←s.cancel, ←map_sub]
  have ht := s.mist_inc.taylor ((hm.pair hd).high hp) (hm.pair hd)
  rw [Prod.mk_add_mk, zero_add] at ht
  exact (unpack_price (s.inv_core.price.mulVec ht)).mono (by rarith)

theorem step_price (s : Spot h r g a) (hm : Price p μ) (hn : Price p ν) (hd : Price p d)
    (hp : h < p) :
    Price (2*p-20*h) (g.step μ ν a d - ((μ-ν)*shutter (g.ink a)) • g.correction a) := by
  have h₀ := s.mist_price hm Price.zero hp
  rw [add_zero, zero_add] at h₀
  rw [step, ←sub_sub_sub_cancel_right (g.mist ν _) (g.mist μ _) (g.mist 0 a),
    map_sub, sub_mul, sub_smul]
  convert h₀.sub (s.mist_price hn hd hp) using 1
  abel

end Spot

/-- Price-budgeted offsets in a filled shot. -/
structure Pairing (h : ℝ) (r : Gear) (g : Shot K) (a : Coord K) (μ ν : K) : Prop where
  spot : Spot h r g a
  src : Price r.pitch μ
  tgt : Price r.pitch ν

namespace Pairing

variable [ElemTheory]

theorem step (c : Pairing h r g a μ ν) {d} (hd : Near (r.pitch/2) 0 d) :
    Price (r.pitch-20*h) (g.step μ ν a d) := by
  have s := c.spot
  have h₂ := Solo.half s.good
  have wl : r.pitch/2 ≤ r.pitch := by rarith [h₂, s.nonneg]
  have h₁ := s.step_price (c.src.mono wl) (c.tgt.mono wl) hd.high.price h₂
  have h₀ := ((c.src.sub c.tgt).mul (shutter_price (g.ink a))).smul s.correction.price
  simpa only [sub_add_cancel] using
    (h₁.mono (by rarith : r.pitch-20*h ≤ _)).add (h₀.mono (by rarith))

theorem basin (c : Pairing h r g a μ ν) :
    BasinZ (g.step μ ν a) (disc (r.pitch/2) 0) := by
  have s := c.spot
  have h₂ := (Solo.half s.good).le
  have hn := c.tgt.high (by rarith [s.nonneg, s.good.safe] : h < _)
  have hm := s.mist_inc.hol.comp (U := disc (r.pitch/2) 0)
    ((Hol.const ν).pair ((Hol.const a).add .id))
    (fun _ hd => Near.pair (.zero hn) (.add ((Near.high hd).mono h₂)))
  exact .of_hol (p := r.pitch-20*h)
    (Hol.id.sub ((hm.sub (.const _)).linear (g.adjust a)))
    (fun d hd => by rw [sub_zero]; exact c.step hd)
    (by rarith [s.nonneg, s.good.safe])

omit [ArcTheory] [ElemTheory] in
theorem slide (c : Pairing h r g a μ ν) :
    g.slide μ ν a = fixedZ (g.step μ ν a) (disc (r.pitch/2) 0) := by
  rw [Shot.slide, ite_eq_left c.spot.ink, Solo.pitch c.spot.good]

theorem price (c : Pairing h r g a μ ν) : Price (r.pitch-20*h) (g.slide μ ν a) := by
  rw [c.slide, ←c.basin.fixed]
  exact c.step c.basin.mem

theorem high (c : Pairing h r g a μ ν) : High (r.pitch/2) (g.slide μ ν a) := by
  rw [c.slide]
  exact Near.high c.basin.mem

theorem fix (c : Pairing h r g a μ ν) :
    g.step μ ν a (g.slide μ ν a) = g.slide μ ν a := by
  rw [c.slide]
  exact c.basin.fixed

theorem position (c : Pairing h r g a μ ν) :
    g.mist ν (a + g.slide μ ν a) = g.mist μ a :=
  (c.spot.fixed_iff _).mp c.fix

theorem expansion (c : Pairing h r g a μ ν) :
    Price (2*r.pitch-60*h) (g.slide μ ν a - ((μ-ν)*shutter (g.ink a)) • g.correction a) := by
  have w : r.pitch-20*h ≤ r.pitch := by rarith [c.spot.nonneg]
  rw [←c.fix]
  exact (c.spot.step_price (c.src.mono w) (c.tgt.mono w) c.price
    (by rarith [c.spot.good.safe, c.spot.nonneg])).mono (by rarith)

theorem unique (c : Pairing h r g a μ ν) {d} (hd : High (r.pitch/2) d)
    (he : g.mist ν (a+d) = g.mist μ a) : g.slide μ ν a = d :=
  c.slide.trans (c.basin.eq (Near.zero hd) ((c.spot.fixed_iff _).mpr he))

theorem eq_zero (c : Pairing h r g a μ ν) (he : g.mist ν a = g.mist μ a) :
    g.slide μ ν a = 0 :=
  c.unique .zero (by rwa [add_zero])

theorem back (c : Pairing h r g a μ ν) :
    Pairing h r g (a + g.slide μ ν a) ν μ :=
  ⟨c.spot.shift (.add (c.high.mono (Solo.half c.spot.good).le)), c.tgt, c.src⟩

theorem reverse (c : Pairing h r g a μ ν) :
    g.slide ν μ (a + g.slide μ ν a) = -g.slide μ ν a :=
  c.back.unique c.high.neg (by rw [add_neg_cancel_right]; exact c.position.symm)

end Pairing

/-! ## Effects of the registration -/

section
variable {X A : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {x y z w : X} {F : X → A} {p q u e : ℝ}

omit [ArcTheory] in
theorem inc_of (f : FairZ p x F) : Inc p x F :=
  ⟨f.nonneg, f.hol, fun _ hy => (f.bound _ hy).sub f.price⟩

theorem Inc.d_price (f : Inc p x F) (hw : Price u w) :
    Price (u-2*p) (difZ F x w) := by
  have h := f.fair.price_difZ hw
  rw [(f.hol.at_disc mem_disc_self).difZ_sub (.const _), difZ_const, sub_zero] at h
  exact h.mono (by rarith)

theorem parallax (f : Inc p x F)
    (hy : Price q y) (hz : Price q z) (h : Price u (y-z-w))
    (hp : p < q) (he : e ≤ 2*q-3*p) (hu : e ≤ u-2*p) :
    Price e (F (x+y) - F (x+z) - difZ F x w) := by
  have i := ((f.taylor (hy.high hp) hy).sub (f.taylor (hz.high hp) hz)).mono he
  have a := f.hol.at_disc mem_disc_self
  convert i.add ((f.d_price h).mono hu) using 1
  rw [a.difZ_dir_sub, a.difZ_dir_sub]
  abel

end

variable [ElemTheory]

theorem Pairing.tile (c : Pairing h r g a μ ν) :
    Price (2*r.pitch-100*h)
      (g.tile (a.1 + (g.slide μ ν a).1) - g.tile a.1 -
        ((μ-ν)*shutter (g.ink a)) * (g.ratio a-1)) := by
  have s := c.spot
  have n := s.nonneg
  have e := ((c.expansion).fst :
    Price (2*r.pitch-60*h) (_ - _ • (g.correction a).1))
  rw [s.ratio_eq, add_sub_cancel_left, ←smul_eq_mul _ (difZ _ _ _),
    ←(s.tile_inc.hol.at_disc mem_disc_self).difZ_dir_smul]
  simpa only [add_zero] using parallax (e := 2*r.pitch-100*h) s.tile_inc
    c.price.fst Price.zero (by rwa [sub_zero])
    (by rarith [s.good.safe, n]) (by rarith [n]) (by rarith [n])

theorem Pairing.heading (c : Pairing h r g a μ ν) (ho : shutter (g.ink a) = 1) :
    Price (2*r.pitch-100*h)
      (g.head ν (a+g.slide μ ν a) - g.head μ a - (ν-μ) • g.mismatch a) := by
  have s := c.spot
  have n := s.nonneg
  have w : r.pitch-20*h ≤ r.pitch := by rarith [n]
  have e : Price (2*r.pitch-60*h)
      ((ν, g.slide μ ν a) - (μ, 0) - (ν-μ, (μ-ν) • g.correction a)) := by
    have i := c.expansion
    rw [ho, mul_one] at i
    rw [Prod.mk_sub_mk, Prod.mk_sub_mk, sub_zero, sub_self]
    exact .pair .zero i
  have f : FairZ (4*h) (0,a) (Function.uncurry g.head) := dropV s.head
  have i := parallax (e := 2*r.pitch-100*h) (inc_of f)
    ((c.tgt.mono w).pair c.price) ((c.src.mono w).pair .zero) e
    (by rarith [s.good.safe, n]) (by rarith [n]) (by rarith [n])
  have j : HolAt (g.head 0) a := (slice f).hol.at_disc mem_disc_self
  simp only [Prod.mk_add_mk, zero_add, add_zero] at i
  rw [split_dif _ (f.hol.at_disc mem_disc_self), j.difZ_dir_smul, ←neg_sub ν μ,
    neg_smul, neg_add_eq_sub, ←smul_sub] at i
  exact i

namespace Solo

theorem slide_price (q : Solo h r g) (hm : Price r.pitch μ) (hn : Price r.pitch ν) (a) :
    Price (r.pitch-20*h) (g.slide μ ν a) := by
  by_cases i : g.Filled a
  · exact Pairing.price ⟨q.spot i, hm, hn⟩
  · rw [dark_slide i]
    exact .zero

theorem slide_reverse (q : Solo h r g) (hm : Price r.pitch μ) (hn : Price r.pitch ν) (a) :
    g.slide ν μ (a + g.slide μ ν a) = -g.slide μ ν a := by
  by_cases i : g.Filled a
  · exact Pairing.reverse ⟨q.spot i, hm, hn⟩
  · rw [dark_slide i, add_zero, dark_slide i, neg_zero]

theorem slide_zero (q : Solo h r g) (a) : g.slide 0 0 a = 0 := by
  by_cases i : g.Filled a
  · exact Pairing.eq_zero ⟨q.spot i, .zero, .zero⟩ rfl
  · exact dark_slide i

end Solo

/-! ## Arc stability -/

theorem arc_slide {g : K → Shot K} {a : K → Coord K} {μ ν : K → K}
    (c : ∀ t ∈ delta, Pairing h r (g t) (a t) (μ t) (ν t))
    (ha : Arc (fun t => ((g t).core (a t))⁻¹))
    (hm : ∀ d, Arc d → (∀ t ∈ delta, High (r.pitch/2) (d t)) →
      Arc (fun t => (g t).mist (ν t) (a t + d t) - (g t).mist (μ t) (a t))) :
    Arc (fun t => (g t).slide (μ t) (ν t) (a t)) :=
  (arc_fixedZ (fun t ht => (c t ht).basin)
    ⟨_, Arc.const 0, fun _ _ => mem_disc_self⟩
    (fun _ hd hd' => hd.sub (unpack_arc (ha.mulVecZ
      (hm _ hd fun t ht => Near.high (hd' t ht)))))).congr fun t ht => (c t ht).slide.symm

namespace Quality

variable [Finite ρ]

theorem slide_arc (q : Quality h r f) {x : B}
    {y : K → B} (hy : Arc y) (my : MapsTo y delta (disc (17*h) x))
    {μ ν : K → K} (hm : Arc μ) (hn : Arc ν)
    (pm : ∀ t ∈ delta, Price r.pitch (μ t))
    (pn : ∀ t ∈ delta, Price r.pitch (ν t)) :
    Arc (fun t => (f (y t).1).slide (μ t) (ν t) (y t).2) := by
  have m : MapsTo y delta (disc h x) :=
    fun _ ht => disc_anti (by rarith [q.nonneg]) (my ht)
  by_cases i : (f x.1).Filled x.2
  swap
  · exact (Arc.const 0).congr fun _ ht => (dark_slide (q.dark_near i (m ht))).symm
  have s : Site h r f x := ⟨q, i⟩
  refine arc_slide (fun t ht => ⟨(q.snapshot _).spot (s.near (m ht)).ink,
    pm t ht, pn t ht⟩) (s.inv_core.hol.arc hy my) ?_
  have half : h ≤ r.pitch/2 := by rarith [q.safe, q.nonneg]
  have mist' {z : K → B} (hz : Arc z) (mz : MapsTo z delta (disc h x)) {u}
      (hu : Arc u) (pu : ∀ t ∈ delta, Price r.pitch (u t)) :
      Arc (fun t => (f (z t).1).mist (u t) (z t).2) :=
    s.hit.hol.arc ((hu.mul ((q.shutter_hol _).arc hz mz)).pair hz)
      fun t ht => Near.pair (.zero (high_shutter
        ((pu t ht).high (by rarith [q.safe, q.nonneg])))) (mz ht)
  intro d hd hd'
  exact (mist' (hy.fst.pair (hy.snd.add hd)) (fun t ht => disc_subset (m ht)
    (Near.pair .self (.add ((hd' t ht).mono half)))) hn pn).sub (mist' hy m hm pm)

end Quality

/-! ## Rendering -/

namespace Recipe
variable (F : Shot ℝ)

def mist (u : ℝ) (A : Coord ℝ) : Fin 4 → ℝ :=
  F.hit (u * shutter (F.ink A)) A

def step (u v : ℝ) (A D : Coord ℝ) : Coord ℝ :=
  let x := (core F A)⁻¹ *ᵥ (mist F v (A+D) - mist F u A)
  D - (fun i => x i.castSucc, x 3)

def slide (u v : ℝ) (A : Coord ℝ) : Coord ℝ :=
  shutter (2*F.ink A) • Render.fixed (step F u v A) 0

end Recipe

namespace View
variable {F : Hy (Shot ℝ)} {A : Hy (Coord ℝ)} {u w : Hy ℝ}

omit [ArcTheory] [ElemTheory] in
theorem mist (v : View h r g F) (s : Spot h r g a) (hm : Price r.pitch μ)
    (ha : Reads a A) (hu : Reads μ u) :
    Reads (g.mist μ a) (Recipe.mist F u A) :=
  v.showData.hit.reads (a := (μ * shutter (g.ink a), a))
    ⟨high_shutter (hm.high (by rarith [s.good.safe, s.nonneg])), s.ink⟩
    ((hu.mul (read_shutter (v.showData.ink.reads trivial ha))).pair ha)

variable [TransferTheory] [FilterTheory]

omit [ElemTheory] in
theorem step (v : View h r g F) (c : Pairing h r g a μ ν)
    (ha : Reads a A) (hu : Reads μ u) (hw : Reads ν w) :
    ModelsOn (g.step μ ν a) (Recipe.step F u w A) (disc (r.pitch/2) 0) := by
  intro d hd D hD
  have r := (v.core c.spot ha).inv_mat c.spot.center.core_low.ne_zero
  have s := c.spot.shift (.add ((Near.high hd).mono (Solo.half c.spot.good).le))
  have x := r.mulVec ((v.mist s c.tgt (ha.add hD) hw).sub (v.mist c.spot c.src ha hu))
  exact hD.sub ⟨fun i => x.apply i.castSucc, x.apply 3⟩

theorem slide [GenericTheory] (v : View h r g F) (hm : Price r.pitch μ) (hn : Price r.pitch ν)
    (ha : Reads a A) (hu : Reads μ u) (hw : Reads ν w) :
    Reads (g.slide μ ν a) (Recipe.slide F u w A) := by
  have hi : Reads (2*g.ink a) (2*F.ink A) :=
    (Reads.ofNat 2).mul (v.showData.ink.reads trivial ha)
  by_cases i : g.Filled a
  · have c : Pairing h r g a μ ν := ⟨v.solo.spot i, hm, hn⟩
    have k := c.basin.render (v.step c ha hu hw) mem_disc_self Reads.zero
    rw [←c.slide] at k
    have y := (read_shutter hi).smul k
    rcases le_total (g.ink a) (4/10) with b | b
    · have z := c.eq_zero (by rw [Shot.mist, Shot.mist, closed_of b, mul_zero, mul_zero])
      rw [z, smul_zero, ←z] at y
      exact y
    · rw [open_of (by karith [b]), one_smul] at y
      exact y
  · rw [dark_slide i]
    exact Reads.zero.congr <| (ev_shut hi (by karith [dim i])).mono fun h => by
      rw [Recipe.slide, h, zero_smul]

end View

end

/-! ## Tile displacement and strip offsets -/

variable {ρ : Type}
local notation "V" => (ρ → K)
local notation "B" => (V × Coord K)

variable {h : ℝ} {r : Gear} {f : (ρ → K) → Shot K} {g : Shot K}
  {μ ν : K} {a : Coord K}

def sliver (h : ℝ) (r : Gear) : ℝ :=
  min h (r.offset / 100)

namespace Quality

theorem sliver_nonneg (q : Quality h r f) : 0 ≤ sliver h r :=
  le_min q.nonneg (by rarith [q.valid.offset_nonneg])

theorem sliver_le (q : Quality h r f) : sliver h r ≤ r.offset :=
  (min_le_right ..).trans (by rarith [q.valid.offset_nonneg])

end Quality

def ray (g : Shot K) (z : K) : K :=
  g.tau * FoldBack.fold g.port z

def Recipe.ray (F : Shot ℝ) (u : ℝ) : ℝ :=
  F.tau * FoldBack.render F.port u

theorem Solo.meet (q : Solo h r g) : Meets h r g :=
  q.meets 0

theorem Quality.same_ray (q : Quality h r f) (v w) : (f v).ray = (f w).ray :=
  funext fun z => by rw [ray, ray, q.tau v w, q.port v w]

theorem Meets.margin (m : Meets h r g) : g.port ≤ 1/100 :=
  by karith [m.port_small]

variable [IntegrationTheory]

namespace Meets

theorem ray_port (m : Meets h r g) {z} (hz : |z| ≤ 2*g.port) :
    g.ray z = g.tau*z :=
  congrArg _ (FoldBack.portal m.port_pos m.margin hz)

theorem ray_zero (m : Meets h r g) : g.ray 0 = 0 := by
  rw [m.ray_port (by rw [abs_zero]; karith [m.port_pos]), mul_zero]

theorem ray_period (m : Meets h r g) : PeriodicZ g.ray :=
  fun z i hi => congrArg (g.tau * ·) (FoldBack.periodic m.port_pos m.margin z i hi)

theorem fold_price (m : Meets h r g) (z) : Price 0 (FoldBack.fold g.port z) :=
  Price.one.of_abs_le ((FoldBack.small m.port_pos z).trans (by rw [abs_one]; karith [m.margin]))

theorem ray_price (m : Meets h r g) (z) : Price r.pitch (g.ray z) :=
  (m.tau.price.mul (m.fold_price z)).mono (by rarith)

end Meets

variable {F : Hy (Shot ℝ)} {u : Hy ℝ} {A : Hy (Coord ℝ)} {z : K}

theorem View.ray [RenderIntegrationTheory] (v : View h r g F) (hu : Reads z u) :
    Reads (g.ray z) (Recipe.ray F u) :=
  v.showData.tau.mul (FoldBack.reads v.solo.meet.port_pos v.solo.meet.margin v.showData.port hu)

namespace Solo

theorem small_ray (q : Solo h r g) (z) : High (10^5*h) (g.ray z) :=
  (q.meet.ray_price z).high q.safe

variable [ElemTheory]

theorem hol_fold (q : Solo h r g) (z) : Hol (FoldBack.fold g.port) (disc (sliver h r) z) :=
  FoldBack.hol q.meet.port_pos q.meet.margin q.sliver_nonneg q.meet.port_low z

theorem hol_ray (q : Solo h r g) (z) : Hol g.ray (disc (sliver h r) z) :=
  (Hol.const _).mul (q.hol_fold z)

theorem fold [RenderIntegrationTheory] (q : Solo h r g) :
    Fold g.port r.offset (FoldBack.fold g.port) where
  port hz := FoldBack.portal q.meet.port_pos q.meet.margin
    (hz.trans (by karith [q.meet.port_pos]))
  period := FoldBack.periodic q.meet.port_pos q.meet.margin
  small := FoldBack.small q.meet.port_pos
  regular :=
    let ⟨_, v⟩ := q.render
    ⟨⟨_, fun _ _ _ => FoldBack.reads q.meet.port_pos q.meet.margin v.port⟩,
      fun z => (q.hol_fold z).mono (disc_anti q.sliver_le)⟩

end Solo

/-! ## The strip displacement and the induced offset map -/

section

variable (g)

def skew (z : K) : Coord K → Coord K :=
  slide g (ray g z) 0

def unskew (z : K) : Coord K → Coord K :=
  slide g 0 (ray g z)

def drift (z : K) (a : Coord K) : K :=
  g.theta a.1 - g.theta (a + unskew g z a).1

def undrift (z : K) (a : Coord K) : K :=
  Offset.undo (fun t => drift g t a) z

end

namespace Recipe

variable (H : Shot ℝ)

def skew (z : ℝ) : Coord ℝ → Coord ℝ :=
  slide H (ray H z) 0

def unskew (z : ℝ) : Coord ℝ → Coord ℝ :=
  slide H 0 (ray H z)

def drift (z : ℝ) (a : Coord ℝ) : ℝ :=
  H.theta a.1 - H.theta (a + unskew H z a).1

def undrift (z : ℝ) (a : Coord ℝ) : ℝ :=
  Offset.render (fun t => drift H t a) z

end Recipe

theorem Meets.skew_period (m : Meets h r g) : PeriodicZ g.skew :=
  fun z i hi => by rw [skew, skew, m.ray_period z i hi]

theorem Meets.unskew_period (m : Meets h r g) : PeriodicZ g.unskew :=
  fun z i hi => by rw [unskew, unskew, m.ray_period z i hi]

theorem Meets.drift_period (m : Meets h r g) : PeriodicZ g.drift :=
  fun z i hi => funext fun a => by rw [drift, drift, m.unskew_period z i hi]

variable [ArcTheory] [ElemTheory]

namespace View
variable [GenericTheory] [TransferTheory] [FilterTheory] [RenderIntegrationTheory]

theorem skew (v : View h r g F) (hu : Reads z u) (ha : Reads a A) :
    Reads (g.skew z a) (Recipe.skew F u A) :=
  v.slide (v.solo.meet.ray_price z) .zero ha (v.ray hu) .zero

theorem unskew (v : View h r g F) (hu : Reads z u) (ha : Reads a A) :
    Reads (g.unskew z a) (Recipe.unskew F u A) :=
  v.slide .zero (v.solo.meet.ray_price z) ha .zero (v.ray hu)

omit [IntegrationTheory] [ArcTheory] [ElemTheory] [GenericTheory]
  [TransferTheory] [FilterTheory] [RenderIntegrationTheory] in
theorem theta (v : View h r g F) : Models g.theta F.theta :=
  fun _ _ _ hl =>
    (v.showData.tile.reads trivial hl).div v.showData.tau v.solo.meet.tau_pos.ne'

theorem drift (v : View h r g F) (hu : Reads z u) (ha : Reads a A) :
    Reads (g.drift z a) (Recipe.drift F u A) :=
  (v.theta.reads trivial ha.fst).sub
    (v.theta.reads trivial (ha.add (v.unskew hu ha)).fst)

end View

namespace Solo

theorem skew_zero (q : Solo h r g) (a) : g.skew 0 a = 0 := by
  rw [skew, q.meet.ray_zero, q.slide_zero]

theorem drift_zero (q : Solo h r g) (a) : g.drift 0 a = 0 := by
  rw [drift, unskew, q.meet.ray_zero, q.slide_zero, add_zero, sub_self]

theorem skew_price (q : Solo h r g) (z a) : Price (r.pitch-r.b) (g.skew z a) :=
  (q.slide_price (q.meet.ray_price z) Price.zero a).mono (by rarith [q.room, q.nonneg])

theorem unskew_price (q : Solo h r g) (z a) : Price (r.pitch-r.b) (g.unskew z a) :=
  (q.slide_price Price.zero (q.meet.ray_price z) a).mono (by rarith [q.room, q.nonneg])

end Solo

namespace Spot

omit [ArcTheory] [ElemTheory] in
theorem forward (s : Spot h r g a) (z) : Pairing h r g a (g.ray z) 0 :=
  ⟨s, s.meet.ray_price z, .zero⟩

omit [ArcTheory] [ElemTheory] in
theorem backward (s : Spot h r g a) (z) : Pairing h r g a 0 (g.ray z) :=
  ⟨s, .zero, s.meet.ray_price z⟩

omit [ArcTheory] [ElemTheory] in
theorem orbit (s : Spot h r g a) (z) : Halo h r g (g.ray z) a :=
  ⟨s, (Solo.small_ray s.good z).mono (by rarith [s.nonneg])⟩

theorem land (s : Spot h r g a) (z) (ho : shutter (g.ink a) = 1) :
    g.chart.pos (a + g.skew z a) = g.hit (g.ray z) a := by
  have i := (s.forward z).position
  rw [mist_zero, mist, ho, mul_one, (s.forward z).back.spot.center.zero] at i
  exact i

end Spot

namespace Quality

omit [IntegrationTheory] [ArcTheory] [ElemTheory] in
theorem theta_hol (q : Quality h r f) (x : V × Launch K) :
    Hol (fun y => (f y.1).theta y.2) (disc h x) :=
  ((q.tile.hol x).mul (.const (f x.1).tau⁻¹)).congr
    fun y _ => by beta_reduce; rw [theta, div_eq_mul_inv, q.tau x.1 y.1]

variable [Finite ρ]

theorem ray_arc (q : Quality h r f) (v : K → V) {w : K → K} (hw : Arc w)
    (mw : MapsTo w delta (disc (sliver h r) z)) :
    Arc (fun t => (f (v t)).ray (w t)) :=
  (((q.snapshot 0).hol_ray z).arc hw mw).congr fun t _ =>
    congrFun (q.same_ray 0 (v t)) (w t)

theorem skew_hol (q : Quality h r f) (z x) :
    Hol (fun y : K × B => (f y.2.1).skew y.1 y.2.2)
      (disc (sliver h r) z ×ˢ disc (17*h) x) := by
  unfold Hol
  intro y hy m
  exact q.slide_arc hy.snd (fun _ ht => (m ht).2)
      (q.ray_arc _ hy.fst fun _ ht => (m ht).1) (.const 0)
      (fun _ _ => (q.meets _).ray_price _) (fun _ _ => .zero)

theorem unskew_hol (q : Quality h r f) (z x) :
    Hol (fun y : K × B => (f y.2.1).unskew y.1 y.2.2)
      (disc (sliver h r) z ×ˢ disc (17*h) x) := by
  unfold Hol
  intro y hy m
  exact q.slide_arc hy.snd (fun _ ht => (m ht).2)
      (.const 0) (q.ray_arc _ hy.fst fun _ ht => (m ht).1)
      (fun _ _ => .zero) (fun _ _ => (q.meets _).ray_price _)

theorem drift_hol (q : Quality h r f) (z x) :
    Hol (fun y : K × B => (f y.2.1).drift y.1 y.2.2)
      (disc (sliver h r) z ×ˢ disc (17*h) x) := by
  have w := q.theta_hol (x.1, x.2.1)
  unfold Hol
  intro y hy m
  have d {t} (ht : t ∈ delta) : Near h x (y t).2 :=
    disc_anti (by rarith [q.nonneg]) (m ht).2
  have j := (q.unskew_hol z x).arc hy m
  have y₁ := hy.snd.fst
  have y₂ := hy.snd.snd
  refine (w.arc (y₁.pair y₂.fst) (fun _ ht => (d ht).fst.pair (d ht).snd.fst)).sub
    (w.arc (y₁.pair (y₂.add j).fst) ?_)
  intro t ht
  have u := ((q.snapshot (y t).2.1).unskew_price (y t).1 (y t).2.2).high
    (by rarith [q.valid.lt_pitch, q.room, q.nonneg] : h < _)
  exact (d ht).fst.pair (Near.fst (disc_subset (d ht).snd (Near.add u)))

end Quality

/-! ## Inversion of the offset map

`kink` is dimensionless: to leading order, the offset shift is this
times the fold profile. The leading coefficient can approach -1;
the offset inversion lemmas use the port and fold-profile margins.
-/

def kink (g : Shot K) (a : Coord K) : K :=
  shutter (g.ink a) * (g.ratio a - 1)

omit [ArcTheory] [ElemTheory] [IntegrationTheory] in
theorem Meets.kink (m : Meets h r g) (a) :
    -1 + 10^6*g.port ≤ g.kink a ∧ 10^6*g.port*g.kink a ≤ 1 := by
  have l : -1 + 10^6*g.port ≤ 0 := by karith [m.port_small]
  unfold Shot.kink
  by_cases i : g.Filled a
  · obtain ⟨h₀, h₁⟩ := shutter_mem (g.ink a)
    constructor
    · exact (by karith [mul_le_mul_of_nonpos_right h₁ l] :
        _ ≤ shutter (g.ink a) * (-1 + 10^6*g.port)).trans
        (mul_le_mul_of_nonneg_left (by karith [(m.center i).ratio_lower]) h₀)
    · rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left
        (by karith [(m.center i).ratio_upper, m.port_pos] : _ ≤ (1:K)) h₀).trans
        (by rwa [mul_one])
  · rw [dark i, zero_mul, mul_zero]
    exact ⟨l, zero_le_one⟩

theorem Solo.drift_expansion (q : Solo h r g) (z a) :
    Price (r.pitch-100*h) (g.drift z a - g.kink a * FoldBack.fold g.port z) := by
  by_cases i : g.Filled a
  · have w := ((q.spot i).backward z).tile.neg
    let d := g.unskew z a
    let u := g.tile a.1
    let v := g.tile (a+d).1
    change Price _ (-(v-u - _)) at w
    change Price _ (u/g.tau - v/g.tau - _)
    convert (w.div q.meet.tau.low).mono (by rarith : r.pitch-100*h ≤ _) using 1
    unfold kink
    rw [ray]
    field_simp [q.meet.tau_pos.ne']
    ring
  · rw [drift, unskew, dark_slide i, add_zero, sub_self, kink, dark i,
      zero_mul, zero_mul, sub_zero]
    exact .zero

variable [GenericTheory] [TransferTheory] [FilterTheory] [RenderIntegrationTheory]

theorem Solo.good_offset (q : Solo h r g) (a) :
    Offset.Good (sliver h r) (fun z => g.drift z a) where
  nonneg := q.sliver_nonneg
  lifts := by
    obtain ⟨F, hf⟩ := q.render
    obtain ⟨A, ha⟩ := exists_reads a
    exact ⟨fun z => Recipe.drift F z A, fun _ _ _ hz => View.drift ⟨q, hf⟩ hz ha⟩
  hol z := (q.drift_hol z (0,a)).comp (Hol.id.pair (.const _))
    (fun _ hz => ⟨hz, mem_disc_self⟩)
  main :=
    ⟨g.port, g.kink a, r.pitch-100*h, q.meet.port_pos, q.meet.port_small, q.meet.port_low,
      (q.meet.kink a).1, (q.meet.kink a).2,
      by rarith [show sliver h r ≤ h from min_le_left .., q.safe, q.nonneg],
      fun z => q.drift_expansion z a⟩

theorem Solo.undrift_period (q : Solo h r g) : PeriodicZ g.undrift :=
  fun z i hi => funext fun a =>
    (q.good_offset a).period (fun w => congrFun (q.meet.drift_period w i hi) a) z

theorem View.undrift (v : View h r g F) (hu : Reads z u) (ha : Reads a A) :
    Reads (g.undrift z a) (Recipe.undrift F u A) :=
  (v.solo.good_offset a).reads (D := fun t => Recipe.drift F t A)
    (fun _ _ _ ht => v.drift ht ha) hu

theorem Quality.undrift_hol [Finite ρ] (q : Quality h r f) (z x) :
    Hol (fun y : K × B => (f y.2.1).undrift y.1 y.2.2) (disc r.offset z ×ˢ disc r.b x) :=
  Offset.hol_undo (D := fun y : B => fun w => (f y.1).drift w y.2)
    (fun y => (q.snapshot y.1).good_offset y.2) q.drift_hol
    (by rarith [show sliver h r ≤ h from min_le_left .., q.nonneg, q.room])
    (by rarith [show sliver h r ≤ r.offset/100 from min_le_right .., q.valid.offset_nonneg])
    z x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens.Shot
