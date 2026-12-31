module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.ORibbonField
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisBlind

/-!
# Looms

A scalar language for posed envelopes.

* `Weft`: over pose space and tone clocks, obeying support/light
  rules, rotation covariance, sharp width and tone charge.
* `Cloth`: simpler version independent of tone clocks.
* `Housed`, `Touch`: images of pose support.
* `Stilt`: scalar multiplier suitable for weft; only has to be
  good sufficiently deep in the light.
* `Crop`: criterion for capturing response profiles into this
  language.

Operations include publication with no lease loss, and ruling
differentiation. For these and others we assume the geometry via
the bundle `Loom`. This isn't an extra hypothesis in applications:
we obtain it from the venue and a working spool supplied by `Pass`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ribbon

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open DSL ZoomCalc

open Credit
variable [Request] [Design] [Forecast] [Zoom]
variable {e : Venue} (w : e.Wings)
local notation "G" => e.gear (Subtype.val (Prod.fst w))
local notation "F" => e.wing w
local notation "T" => e.y.aim e.j 135000

open Pass (Spool)

/-- Light of a pose as indicated by the spool. Constant along the ruling. -/
def glow (s : Spool) (p : Pos) : K := s p.1 p.2.1 p.2.2.1

def clk (p : Pos) : K := Pass.slot e w p.1 p.2.1 p.2.2

open SlotAperture
open scoped ComplexConjugate

variable (s : Spool) (g c : K)

/-- Pose guard at glow and canvas thresholds. -/
structure Lit (p : Pos) : Prop where
  glow : ShadeLE g (glow s p)
  canvas : ShadeLE c (canvas w p)

/-- Spatial support in central coordinates. -/
def Occupy (f : Signal) : Prop :=
  ∀ v X z x, f v X (z, x) ≠ 0 →
    ∃ a, (F v).chart.pos a = x ∧ Lit w s g c (v, z, a)

def Housed (f : Item e.y) : Prop :=
  ∀ q neg, Occupy w s g c (f q neg)

/-- Spatial and clock support in actual coordinates. -/
def Touch (v : K) (x : K4) (t : K) : Prop :=
  ∃ z a, actual F (v, z, a) = x ∧ IntK (t - clk w (v, z, a)) ∧ Lit w s g c (v, z, a)

/-- Envelopes with tone dials. -/
structure Weft (l : Lease) (k : Rate e.y) (f : Fiber) : Prop where
  twin (X) : Twinly w (f X)
  shade (X p) : f X p ≠ 0 → Lit w s g c p
  dials (p) : PeriodicZ (fun X => f X p)
  spun : Spun w l.S l.u f
  song (p) : Chorus w l k f p

/-- Envelopes independent of tone dials. -/
structure Cloth (S u : ℝ) (f : Pos → KC) : Prop where
  twin : Twinly w f
  shade (p) : f p ≠ 0 → Lit w s g c p
  woven : Woven F S u f

variable {w s g c} {g' c' : K}

theorem Lit.mono {p} (h : Lit w s g c p) (hg : g' ≤ g) (hc : c' ≤ c) :
    Lit w s g' c' p :=
  ⟨(ShadeLE.of_le hg).trans h.glow, (ShadeLE.of_le hc).trans h.canvas⟩

theorem Occupy.mono {f} (h : Occupy w s g c f) (hg : g' ≤ g) (hc : c' ≤ c) :
    Occupy w s g' c' f := by
  intro v X z x n
  obtain ⟨a, ha, m⟩ := h v X z x n
  exact ⟨a, ha, m.mono hg hc⟩

theorem Housed.mono {f} (h : Housed w s g c f) (hg : g' ≤ g) (hc : c' ≤ c) :
    Housed w s g' c' f :=
  fun q b => (h q b).mono hg hc

theorem Touch.mono {v x t} (h : Touch w s g c v x t) (hg : g' ≤ g) (hc : c' ≤ c) :
    Touch w s g' c' v x t :=
  let ⟨z, a, ha, i, m⟩ := h
  ⟨z, a, ha, i, m.mono hg hc⟩

theorem Occupy.zero : Occupy w s g c 0 :=
  fun _ _ _ _ n => (n rfl).elim

theorem Housed.zero : Housed w s g c 0 :=
  fun _ _ => Occupy.zero

theorem Occupy.add {f f'} (h : Occupy w s g c f) (h' : Occupy w s g c f') :
    Occupy w s g c (f + f') := by
  intro v X z x n
  by_cases hn : f v X (z, x) = 0
  · apply h' v X z x
    simpa [hn] using n
  · exact h _ _ _ _ hn

theorem Housed.add {f f'} (h : Housed w s g c f) (h' : Housed w s g c f') :
    Housed w s g c (f + f') :=
  fun q b => (h q b).add (h' q b)

variable {l l' : Lease} {k : Rate e.y} {S u : ℝ}

namespace Weft
variable {f f' : Fiber}

theorem mono (h : Weft w s g c l k f) (hg : g' ≤ g) (hc : c' ≤ c) :
    Weft w s g' c' l k f :=
  { h with shade := fun X p n => (h.shade X p n).mono hg hc }

theorem zero : Weft w s g c l k 0 :=
  ⟨fun _ _ _ _ => rfl, fun _ _ n => (n rfl).elim, fun _ _ _ _ => rfl,
   Threads.const 0, fun _ => Tuning.Song.zero⟩

theorem widen (h : Weft w s g c l k f) (hl : l.Widens l') :
    Weft w s g c l' k f := by
  refine { h with spun := WovenX.mono h.spun hl.S hl.u le_rfl, song := ?_ }
  intro p
  refine ⟨fun t => ?_, fun hx => (h.song p).mute (fun hx' => hx (hl.air _ hx'))⟩
  rcases (h.song p).morph t with h0 | ⟨j, hj, hm⟩
  · exact .inl h0
  refine .inr ⟨j, ?_, hm⟩
  rcases hj with h0 | ⟨i, hi, hi'⟩
  · exact .inl h0
  · exact .inr ⟨i, hl.keys hi, hi'⟩

theorem add (hd : e.badge.Disjoint) (h : Weft w s g c l k f) (h' : Weft w s g c l k f') :
    Weft w s g c l k (f + f') where
  twin X _ _ t := congrArg₂ (· + ·) (h.twin X t) (h'.twin X t)
  shade X p n := by
    by_cases hz : f X p = 0
    · exact h'.shade X p (by simpa [hz] using n)
    · exact h.shade X p hz
  dials p X z hz := congrArg₂ (· + ·) (h.dials p X z hz) (h'.dials p X z hz)
  spun := h.spun.add h'.spun
  song p := Tuning.Song.add hd (h.song p) (h'.song p)

theorem smul (h : Weft w s g c l k f) (a : KC) : Weft w s g c l k (a • f) where
  twin X _ _ t := congrArg (a * ·) (h.twin X t)
  shade X p n := h.shade X p (right_ne_zero_of_mul n)
  dials p X z hz := congrArg (a * ·) (h.dials p X z hz)
  spun := (Threads.const a).mul h.spun
  song p := Tuning.Song.smul a (h.song p)

theorem neg (h : Weft w s g c l k f) : Weft w s g c l k (-f) := by
  simpa using h.smul (-1)

theorem sub (hd : e.badge.Disjoint) (h : Weft w s g c l k f) (h' : Weft w s g c l k f') :
    Weft w s g c l k (f - f') := by
  rw [sub_eq_add_neg]
  exact h.add hd h'.neg

theorem sum {ι : Type*} {I : Finset ι} {f : ι → Fiber}
    (hd : e.badge.Disjoint) (h : ∀ i ∈ I, Weft w s g c l k (f i)) :
    Weft w s g c l k (∑ i ∈ I, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add hd) zero h

end Weft

omit [Request] [Design] [Forecast] in
theorem Threads.«conj» {A A' : Type} [Reps A A'] {P : (K → A) → Prop}
    {f : A → KC} (h : Threads P f) : Threads P (fun a => conj (f a)) :=
  ⟨h.lifts.conj, fun _ ht => by
    simpa only [arc_kc_iff, KC.conj_re, KC.conj_im] using And.intro (h.arc ht).re (h.arc ht).im.neg⟩

theorem Weft.«conj» {f} (h : Weft w s g c l k f) :
    Weft w s g c l (-k) (fun X p => conj (f X p)) where
  twin X _ _ t := congrArg _ (h.twin X t)
  shade X p n := h.shade X p (by simpa using n)
  dials p X z hz := congrArg _ (h.dials p X z hz)
  spun := h.spun.conj
  song p := Tuning.Song.conj (h.song p)

namespace Cloth

variable {f f' : Pos → KC}

theorem mono (h : Cloth w s g c S u f) (hg : g' ≤ g) (hc : c' ≤ c) :
    Cloth w s g' c' S u f :=
  { h with shade := fun p n => (h.shade p n).mono hg hc }

theorem widen {S' u'} (h : Cloth w s g c S u f) (hS : S ≤ S') (hu : u ≤ u') :
    Cloth w s g c S' u' f :=
  { h with woven := Woven.mono h.woven hS hu }

theorem weft (h : Cloth w s g c l.S l.u f) : Weft w s g c l 0 (fun _ => f) :=
  ⟨fun _ => h.twin, fun _ => h.shade, fun _ _ _ _ => rfl, Woven.toX h.woven,
   fun p => Tuning.Song.const (f p)⟩

theorem of_weft (h : Weft w s g c l k (fun _ => f)) : Cloth w s g c l.S l.u f :=
  ⟨h.twin 0, h.shade 0, WovenX.slice h.spun 0⟩

theorem zero : Cloth w s g c S u 0 :=
  ⟨fun _ _ _ => rfl, fun _ n => (n rfl).elim, Threads.const 0⟩

theorem add (h : Cloth w s g c S u f) (h' : Cloth w s g c S u f') :
    Cloth w s g c S u (f + f') where
  twin _ _ t := congrArg₂ (· + ·) (h.twin t) (h'.twin t)
  shade p n := by
    by_cases hz : f p = 0
    · exact h'.shade p (by simpa [hz] using n)
    · exact h.shade p hz
  woven := h.woven.add h'.woven

theorem smul (h : Cloth w s g c S u f) (a : KC) : Cloth w s g c S u (a • f) where
  twin _ _ t := congrArg (a * ·) (h.twin t)
  shade p n := h.shade p (right_ne_zero_of_mul n)
  woven := (Threads.const a).mul h.woven

theorem neg (h : Cloth w s g c S u f) : Cloth w s g c S u (-f) := by
  simpa using h.smul (-1)

theorem sub (h : Cloth w s g c S u f) (h' : Cloth w s g c S u f') :
    Cloth w s g c S u (f - f') := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

theorem «conj» (h : Cloth w s g c S u f) : Cloth w s g c S u (fun p => conj (f p)) where
  twin _ _ t := congrArg _ (h.twin t)
  shade p n := h.shade p (by simpa using n)
  woven := h.woven.conj

end Cloth

/-! ### Lighted geometry -/

variable (w s)

/-- Broad region for multipliers. -/
abbrev Day := Lit w s 0.022 0.062

/-- Threshold lower bounds for weft operations. -/
structure Mid (g c : K) : Prop where
  glow : 0.03 ≤ g
  canvas : 0.11 ≤ c

def Hum (l : Lease) (k : Rate e.y) (v : K) (x : K4) (f : Dials → KC) : Prop :=
  Tuning.Song (e.tone v) e.badge (l.keys e.y) (l.air v) k x
    (fun X => f (X - clocking e x))

/-- A pose cutoff with width. -/
structure Paint (f : Pos → K) : Prop where
  twin : Twinly w f
  lifts : Lifts f
  price (p) : Price 0 (f p)
  arc {S u : ℝ} {γ} (r : Range e S u) : Probe F S u γ → Arc (fun t => f (γ t))

/-- Workstation for weaving. -/
structure Loom : Prop extends LoomBase w where
  slow : SlowRoll e
  relocate {l : Lease} {k : Rate e.y} {v x y f} :
    High (e.y.aim e.j 800000) (y - x) → (x ∉ l.air v → y ∉ l.air v) →
    Hum l k v y f → Hum l k v x f
  latches : Latches w
  glowPaint : Paint w (glow s)
  canvasPaint : Paint w (canvas w)
  on {p} : Day w s p → On F p
  blinks {g c : K} {p} : Mid g c → Lit w s g c p → Blinks w p
  near_lit {S u : ℝ} (r : Range e S u) {p q g c} :
    Near F S u p q → Lit w s g c p → Lit w s g c q

variable {w s} {p q : Pos}

theorem Lit.mk_le (hg : g ≤ Ribbon.glow s p) (hc : c ≤ Ribbon.canvas w p) :
    Lit w s g c p :=
  ⟨.of_le hg, .of_le hc⟩

theorem Lit.day (h : Lit w s g c p) (m : Mid g c) : Day w s p :=
  h.mono (le_trans (by norm_num) m.glow) (le_trans (by norm_num) m.canvas)

namespace Loom

variable (L : Loom w s)
include L

theorem twin_lit (t : Twin w p q) (h : Lit w s g c p) : Lit w s g c q :=
  ⟨(L.glowPaint.twin t).symm ▸ h.glow, (L.canvasPaint.twin t).symm ▸ h.canvas⟩

theorem lifts {A A' B B' : Type} [Reps A A'] [Reps B B'] [Zero B]
    {p : A → Pos} (hp : Lifts p) {f : A → B}
    (hl : LiftsOn f {a | Lit w s g c (p a)})
    (hg : g < g') (hc : c < c')
    (hs : ∀ a, f a ≠ 0 → g' ≤ glow s (p a) ∧ c' ≤ canvas w (p a)) : Lifts f := by
  have kg := L.glowPaint.lifts.comp hp (Set.mapsTo_univ ..)
  have kc := L.canvasPaint.lifts.comp hp (Set.mapsTo_univ ..)
  refine LiftsOn.glue₂ ((DetectOn.lt (.const g) kg).and (.lt (.const c) kc))
    ((DetectOn.lt kg (.const g')).or (.lt kc (.const c'))) ?_ ?_ ?_
  · intro _ _
    refine or_iff_not_imp_right.mpr fun n => ?_
    push Not at n
    exact ⟨hg.trans_le n.1, hc.trans_le n.2⟩
  · exact hl.mono fun _ h => Lit.mk_le h.2.1.le h.2.2.le
  · refine (LiftsOn.const 0).congr fun a ha => Eq.symm ?_
    by_contra n
    exact ha.2.elim (hs a n).1.not_gt (hs a n).2.not_gt

theorem lifts_day {A A' B B' : Type} [Reps A A'] [Reps B B'] [Zero B]
    {p : A → Pos} (hp : Lifts p) {f : A → B}
    (hl : LiftsOn f {a | Day w s (p a)})
    (m : Mid g c)
    (hs : ∀ a, f a ≠ 0 → Lit w s g c (p a)) : Lifts f :=
  L.lifts hp hl (g' := 0.025) (c' := 0.065) (by norm_num) (by norm_num) fun a n =>
    let d := (hs a n).mono m.glow m.canvas
    ⟨(d.glow.gt (.milli (by norm_num))).le, (d.canvas.gt (.milli (by norm_num))).le⟩

end Loom

/-! ### Multipliers -/

section

variable (w s)
variable {A A' : Type} [Reps A A'] [Arcs A]

/-- Pose width in the day region. -/
structure Daytime (f : Pos → A) : Prop where
  lifts : LiftsOn f {p | Day w s p}
  arc {S u : ℝ} {γ} (r : Range e S u) :
    Probe F S u γ → Day w s (γ 0) → Arc (fun t => f (γ t))

/-- A pose multiplier with width and symmetries in the day region. -/
structure Stilt (f : Pos → A) : Prop extends Daytime w s f where
  twin {p q : Pos} : Twin w p q → Day w s p → f q = f p

namespace Stilt

variable {w s}

theorem const (a : A) : Stilt w s (fun _ => a) where
  lifts := .const a
  arc _ _ _ := .const a
  twin _ _ := rfl

theorem ofK {f : Pos → K} (h : Stilt w s f) : Stilt w s (fun p => (f p : KC)) where
  lifts := h.lifts.ofK
  arc r hp d := (h.arc r hp d).ofK
  twin t d := congrArg _ (h.twin t d)

theorem entry {i j : Type} {f : Pos → Matrix i j A} (h : Stilt w s f) (m : i) (n : j) :
    Stilt w s (fun p => f p m n) where
  lifts := h.lifts.entry m n
  arc r hp d := (h.arc r hp d).entry m n
  twin t d := by rw [h.twin t d]

theorem apply {i : Type} {f : Pos → i → A} (h : Stilt w s f) (m : i) :
    Stilt w s (fun p => f p m) where
  lifts := h.lifts.apply m
  arc r hp d := (h.arc r hp d).apply m
  twin t d := by rw [h.twin t d]

theorem mul [Ring A] [Module K A] [Prices A] [Cart A] [IsScalarTower K A A]
    [SMulCommClass K A A] [Mul A'] [RepsMul A A']
    {f f' : Pos → A} (h : Stilt w s f) (h' : Stilt w s f') :
    Stilt w s (fun p => f p * f' p) where
  lifts := h.lifts.mul h'.lifts
  arc r hp d := (h.arc r hp d).mul (h'.arc r hp d)
  twin t d := congrArg₂ (· * ·) (h.twin t d) (h'.twin t d)

end Stilt
end

section
variable {a : Pos → KC}
variable {B B' : Type} [Reps B B']

/-- Multiply width by a daytime coefficient, using support. -/
theorem Daytime.weight (L : Loom w s) (r : Range e S u) (m : Mid g c)
    (ha : Daytime w s a) {p : B → Pos} (hp : Lifts p)
    {P : (K → B) → Prop} (hP : ∀ γ, P γ → Probe F S u (p ∘ γ))
    {f : B → KC} (hf : Threads P f)
    (hs : ∀ b, f b ≠ 0 → Lit w s g c (p b)) :
    Threads P (fun b => a (p b) * f b) := by
  constructor
  · refine L.lifts_day hp ?_ m fun b n => hs b (right_ne_zero_of_mul n)
    exact (ha.lifts.comp (hp.mono (Set.subset_univ _)) (fun _ => id)).mul
      (hf.lifts.mono (Set.subset_univ _))
  · intro γ hγ
    by_cases hm : ∃ t ∈ delta, f (γ t) ≠ 0
    · obtain ⟨t, ht, n⟩ := hm
      have d := (hs _ n).day m
      exact (ha.arc r (hP γ hγ) (L.near_lit r ((hP γ hγ).near ht).symm d)).mul (hf.arc hγ)
    · push Not at hm
      exact (Arc.const 0).congr fun t ht => by rw [hm _ ht, mul_zero]

theorem Woven.weight (L : Loom w s) (r : Range e S u) (m : Mid g c)
    {f : Pos → KC} (hf : Woven F S u f)
    (hs : ∀ p, f p ≠ 0 → Lit w s g c p) (ha : Daytime w s a) :
    Woven F S u (fun p => a p * f p) :=
  ha.weight L r m .id (fun _ h => h) hf hs

theorem Stilt.scale {f : Pos → KC} (ha : Stilt w s a) (hf : Twinly w f)
    (hs : ∀ p, f p ≠ 0 → Day w s p) :
    Twinly w (fun p => a p * f p) := by
  intro p q t
  dsimp only
  rw [hf t]
  by_cases n : f p = 0
  · rw [n, mul_zero, mul_zero]
  rw [ha.twin t (hs p n)]

theorem Cloth.mul (L : Loom w s) (r : Range e S u) (m : Mid g c)
    {f} (h : Cloth w s g c S u f) (ha : Stilt w s a) :
    Cloth w s g c S u (fun p => a p * f p) where
  twin := ha.scale h.twin fun p n => (h.shade p n).day m
  shade p n := h.shade p (right_ne_zero_of_mul n)
  woven := Woven.weight L r m h.woven h.shade ha.toDaytime

theorem Weft.mul (L : Loom w s) (r : Range e l.S l.u) (m : Mid g c)
    {f} (h : Weft w s g c l k f) (ha : Stilt w s a) :
    Weft w s g c l k (fun X p => a p * f X p) where
  twin X := ha.scale (h.twin X) fun p n => (h.shade X p n).day m
  shade X p n := h.shade X p (right_ne_zero_of_mul n)
  dials p X z hz := congrArg (a p * ·) (h.dials p X z hz)
  spun := ha.toDaytime.weight L r m (.snd .id) (fun _ h => h.probe) h.spun
    (fun b n => h.shade _ b.2 n)
  song p := Tuning.Song.smul (a p) (h.song p)

end

/-! ### Publication -/

namespace Weft

variable {f : Fiber} (L : Loom w s) (m : Mid g c) (h : Weft w s g c l k f)
include L m h

theorem on (X p) (n : f X p ≠ 0) : On F p :=
  L.on ((h.shade X p n).day m)

theorem blinks (X p) (n : f X p ≠ 0) : Blinks w p :=
  L.blinks m (h.shade X p n)

variable [ChartTheory]

theorem dressed : Dressed w f :=
  L.toLoomBase.dressed_of_twin h.twin (h.blinks L m)

theorem occupy : Occupy w s g c (dye w f) := by
  intro v X z x n
  obtain ⟨a, rfl, b⟩ := L.toLoomBase.pose_of_dye n
  rw [h.dressed L m b] at n
  exact ⟨a, rfl, h.shade _ _ n⟩

theorem turns : Signal.Turns e.group (dye w f) :=
  L.toLoomBase.turns h.twin (h.blinks L m) L.latches

/-- Publish with unchanged lease. -/
theorem sticker [ArcTheory] (r : Range e l.S l.u) {a} (hp : Price a f) :
    Sticker e.desk l (G).tiled k a (dye w f) :=
  L.toLoomBase.sticker r h.spun h.twin (h.blinks L m) h.dials h.song hp

end Weft

/-! ### Ruling derivative

Preservation of sharp width was treated in Field. Here we need
to see preservation of charge. At each nearby pose on the ruling,
recenter tone demodulation at the original pose. This is allowed
since the center varies continuously (valuation topology), the
complement of air is open and the tone rule at the center is
robust to such displacements. The resulting germ has a fixed
charge at a fixed center, so differentiation respects it (use
badge disjointness).
-/

section

open Filter
variable [ArcTheory]

omit [Request] [Design] [Forecast] in
private theorem song_tangent
    {ι : Type} {b : Tuning.Badge ι} {d : Tuning.Scene} {keys : Set ι} {air : Set K4}
    {rate : ι → ℤ} {x : K4} (hd : b.Disjoint)
    {f : K → Dials → KC} {a : K} (hf : ∀ X, HolAt (fun t => f t X) a)
    (hs : ∀ᶠ t in nhdsZ a, Tuning.Song d b keys air rate x (f t)) :
    Tuning.Song d b keys air rate x (fun X => difZ (fun t => f t X) a 1) := by
  refine ⟨fun u => ?_, fun hx X => difZ_congr (hs.mono fun _ h => h.mute hx X) 1⟩
  by_cases hh : ∃ j, Tuning.Paid d b keys rate x u j
  · obtain ⟨j, hj⟩ := hh
    refine .inr ⟨j, hj, fun y => ?_⟩
    dsimp only
    have mul := (HolAt.const (waveZ j y)).difZ_mul (hf (Tuning.roll u 0)) 1
    rw [difZ_const, zero_mul, zero_add] at mul
    rw [← mul]
    apply difZ_congr
    filter_upwards [hs] with t ht
    rcases ht.morph u with hz | ⟨j', hj', hm⟩
    · exact (congrFun hz y).trans (by simp only [congrFun hz 0, Pi.zero_apply, mul_zero])
    · rw [hj.unique hd hj']
      exact hm y
  · refine .inl (funext fun y => Eq.trans ?_ (difZ_const (0 : KC) a 1))
    apply difZ_congr
    filter_upwards [hs] with t ht
    rcases ht.morph u with hz | ⟨j, hj, _⟩
    · exact congrFun hz y
    · exact (hh ⟨j, hj⟩).elim

namespace Loom

variable (L : Loom w s)
include L

theorem hol_center (p : Pos) : HolAt (center F) p :=
  (L.toLoomBase.quality.chart.pos.holAt (coords p)).comp
    ⟨0, fun _ a _ => Arc.pair (fun _ => a.fst) a.snd.snd⟩

theorem often_lit (r : Range e S u) (g c p) :
    ∀ᶠ q in nhdsZ p, Lit w s g c q ↔ Lit w s g c p := by
  filter_upwards [disc_mem_nhdsZ S, (L.hol_center p).contAtZ.tendsto (disc_mem_nhdsZ S)] with q h x
  have m := mem_disc.mp h
  have n : Near F S u p q :=
    ⟨m.fst, m.snd.fst.mono r.u_le, m.snd.snd.mono r.half_le, x⟩
  exact ⟨L.near_lit r n.symm, L.near_lit r n⟩

theorem shade_dot (r : Range e S u) {f : Pos → KC} (hs : ∀ p, f p ≠ 0 → Lit w s g c p)
    (p : Pos) : dot f p ≠ 0 → Lit w s g c p := by
  contrapose!
  intro h
  have a : HolAt (fun t => (p.1, p.2.1, p.2.2.1, t)) p.2.2.2 :=
    .pair (.const _) (.pair (.const _) (.pair (.const _) .id))
  refine Eq.trans (difZ_congr ?_ _) (difZ_const 0 _ _)
  filter_upwards [a.contAtZ.tendsto.eventually (L.often_lit r g c p)] with t ht
  exact not_ne_iff.mp fun n => h (ht.mp (hs _ n))

private theorem chorus_dot
    (hl : l.Good e.y e.j) {f : Fiber} (hf : ∀ q, HolAt (fun z : Dials × Pos => f z.1 z.2) q)
    (h : ∀ p, Chorus w l k f p) (p : Pos) :
    Chorus w l k (fun X => dot (f X)) p := by
  let a := p.2.2.2
  let Q (t : K) : Pos := (p.1, p.2.1, p.2.2.1, t)
  let x := center F p
  have aq : HolAt Q a := .pair (.const _) (.pair (.const _) (.pair (.const _) .id))
  refine song_tangent L.ok.badge.good.disjoint (a := a)
    (f := fun t X => f (X - clocking e x) (Q t)) (fun X =>
      (hf _).comp (f := fun t => (X - clocking e x, Q t)) (.pair (.const _) aq)) ?_
  have c := ((L.hol_center (Q a)).comp (f := Q) (x := a) aq).contAtZ.tendsto
  have air : ∀ᶠ t in nhdsZ a, x ∉ l.air p.1 → center F (Q t) ∉ l.air p.1 := by
    by_cases hx : x ∉ l.air p.1
    · filter_upwards [c (mem_nhdsZ.mpr (hl.open_compl _ _ hx))] with t ht _ using ht
    · exact Eventually.of_forall fun _ h => (hx h).elim
  filter_upwards [c (disc_mem_nhdsZ (e.y.aim e.j 800000)), air] with t m n
  exact L.relocate (x := x) (y := center F (Q t)) (f := fun X => f X (Q t)) m n (h (Q t))

end Loom

variable [ChartTheory]

theorem Weft.wide (L : Loom w s) (r : Range e l.S l.u) (m : Mid g c)
    {f} (h : Weft w s g c l k f) (i) :
    UniformZ (e.y.pen w.1 i) (fun z : Dials × Pos => f z.1 z.2) :=
  (L.toLoomBase.uniform_data L.slow r h.spun (h.on L m)).mono' (before w _ i).le

omit [ArcTheory] in
theorem Cloth.wide (L : Loom w s) (r : Range e S u) (m : Mid g c)
    {f} (h : Cloth w s g c S u f) (i) :
    UniformZ (e.y.pen w.1 i) f :=
  (L.toLoomBase.uniform r h.woven (fun p n => L.on ((h.shade p n).day m))).mono'
    ((r.add_b w).trans (before w _ i).le)

variable [TransferTheory] [FilterTheory]

theorem Weft.dot (L : Loom w s) (hl : l.Good e.y e.j) (m : Mid g c)
    {f} (h : Weft w s g c l k f) :
    Weft w s g c l k (fun X => Ribbon.dot (f X)) where
  twin X := (h.twin X).dot L.latches (h.blinks L m X)
  shade X := L.shade_dot hl.range (h.shade X)
  dials p X z hz := congrArg (fun g => Ribbon.dot g p) (funext fun q => h.dials q X z hz)
  spun := L.toLoomBase.spun_dot L.slow hl.range h.spun (h.on L m)
  song := L.chorus_dot hl (h.wide L hl.range m 0).holAt h.song

theorem Cloth.dot (L : Loom w s) (r : Range e S u) (m : Mid g c)
    {f} (h : Cloth w s g c S u f) :
    Cloth w s g c S u (Ribbon.dot f) where
  twin := h.twin.dot L.latches (fun p n => L.blinks m (h.shade p n))
  shade := L.shade_dot r h.shade
  woven :=
    let sh : Spun w S u (fun _ => f) := Woven.toX h.woven
    WovenX.slice (L.toLoomBase.spun_dot L.slow r sh
      (fun _ p n => L.on ((h.shade p n).day m))) 0

end

/-! ### Cut and capture -/

namespace Paint

variable {a b : Pos → K}

theorem woven (r : Range e S u) (h : Paint w a) : Woven F S u a :=
  ⟨h.lifts, fun _ hp => h.arc r hp⟩

theorem stilt (h : Paint w a) : Stilt w s a where
  lifts := h.lifts.mono (Set.subset_univ _)
  arc r hp _ := h.arc r hp
  twin t _ := h.twin t

theorem mul (h : Paint w a) (k : Paint w b) : Paint w (fun p => a p * b p) where
  twin _ _ t := congrArg₂ (· * ·) (h.twin t) (k.twin t)
  lifts := h.lifts.mul k.lifts
  price p := by simpa using (h.price p).mul (k.price p)
  arc r hp := (h.arc r hp).mul (k.arc r hp)

theorem ramp [ElemTheory] (h : Paint w a) (lo hi : ℝ) :
    Paint w (fun p => SlotAperture.ramp (K.real lo) (K.real hi) (a p)) := by
  let b (p : Pos) := (a p - K.real lo) * K.real (hi - lo)⁻¹
  have bp (p) : Price 0 (b p) := by
    simpa only [add_zero] using ((h.price p).sub (Price.real lo)).mul (Price.real (hi-lo)⁻¹)
  simp only [SlotAperture.ramp, div_eq_mul_inv, ← map_sub, ← map_inv₀]
  refine ⟨fun _ _ t => congrArg (fun x => K.smoothTransition
      ((x - K.real lo) * K.real (hi - lo)⁻¹)) (h.twin t),
    ((h.lifts.sub (.const _)).mul (.const _)).smoothTransition, fun _ => Price.smoothTransition _,
    fun r hp => ?_⟩
  exact (((h.arc r hp).sub (.const _)).mul (.const _)).smoothTransition
    (fun _ _ => (bp _).sub (bp _))

end Paint

/-- Guarded ramp: plateau already through the high threshold in shadow. -/
def screen (lo hi : ℝ) : K → K :=
  ramp (K.real lo) (K.real ((lo + hi)/2))

omit [Request] [Design] [Forecast] in
theorem screen_lo {lo hi : ℝ} (h : lo < hi) {x} (hx : screen lo hi x ≠ 0) :
    K.real lo ≤ x :=
  (lt_of_ramp hx (K.real_strictMono (by linarith))).le

omit [Request] [Design] [Forecast] in
theorem screen_hi {lo hi : ℝ} (h : lo < hi) {x} (hx : ShadeLE (K.real hi) x) :
    screen lo hi x = 1 :=
  ramp_eq_one (K.real_strictMono (by linarith))
    (hx.gt (by rw [← map_sub]; exact .real (by linarith))).le

variable (w s)

def veil (lo hi : ℝ) (p : Pos) : K :=
  screen lo hi (glow s p) * screen 0.615 0.65 (canvas w p)

def clip (lo hi : ℝ) (f : Fiber) : Fiber :=
  fun X p => (veil w s lo hi p : KC) * f X p

variable {w s} {lo hi : ℝ}

theorem Loom.veilPaint [ElemTheory] (L : Loom w s) (lo hi) : Paint w (veil w s lo hi) :=
  (L.glowPaint.ramp _ _).mul (L.canvasPaint.ramp _ _)

theorem veil_lo (h : lo < hi) (n : veil w s lo hi p ≠ 0) :
    K.real lo ≤ glow s p ∧ 0.615 ≤ canvas w p := by
  refine ⟨screen_lo h (left_ne_zero_of_mul n), ?_⟩
  have hc := screen_lo (by norm_num) (right_ne_zero_of_mul n)
  norm_num [map_ofNat] at hc ⊢
  exact hc

theorem veil_hi (h : lo < hi) (d : Lit w s (K.real hi) 0.65 p) :
    veil w s lo hi p = 1 := by
  have hc : ShadeLE (K.real 0.65) (canvas w p) := by
    have := d.canvas
    norm_num [map_ofNat] at this ⊢
    exact this
  rw [veil, screen_hi h d.glow, screen_hi (by norm_num) hc, one_mul]

theorem clip_eq (h : lo < hi) (d : Lit w s (K.real hi) 0.65 p) (f X) :
    clip w s lo hi f X p = f X p := by
  rw [clip, veil_hi h d, KC.ofK_one, one_mul]

theorem clip_active {f X} (n : clip w s lo hi f X p ≠ 0) : veil w s lo hi p ≠ 0 :=
  fun h => n (by rw [clip, h, KC.ofK_zero, zero_mul])

theorem clip_shade (h : lo < hi) {f X} (n : clip w s lo hi f X p ≠ 0) :
    Lit w s (K.real lo) 0.615 p :=
  let a := veil_lo h (clip_active n)
  Lit.mk_le a.1 a.2

variable (w s)

abbrev Noon := Lit w s 0.03 0.61

/-- Air condition for capture. -/
def Safe (l : Lease) : Prop :=
  ∀ p, Noon w s p → center F p ∉ l.air p.1 → actual F p ∉ l.air p.1

/-- Capture criterion for a profile reading. Requires width and
song after demodulation at the **actual** position. Only need
the criterion in an inner day region; liftability can be restricted
even slightly further. -/
structure Crop (l : Lease) (k : Rate e.y) (f : Fiber) : Prop where
  twin {p q : Pos} (X) : Twin w p q → Noon w s p → f X q = f X p
  dials {p : Pos} : Noon w s p → PeriodicZ (fun X => f X p)
  lifts : LiftsOn (fun z : Dials × Pos => f z.1 z.2) {z | Lit w s 0.031 0.611 z.2}
  arc {X p} : Flight T X → Probe F l.S l.u p → Noon w s (p 0) →
    Arc (fun t => f (X t - clocking e (actual F (p t))) (p t))
  song {p : Pos} : Noon w s p → Hum l k p.1 (actual F p) (fun X => f X p)

variable {w s} {f : Fiber}

theorem veil_noon (h : lo < hi) (hl : 0.04 ≤ lo) (n : veil w s lo hi p ≠ 0) : Noon w s p :=
  let a := veil_lo h n
  Lit.mk_le (le_trans (by norm_num [map_ofNat]) ((K.real_strictMono.monotone hl).trans a.1))
    (le_trans (by norm_num) a.2)

theorem day_of_noon (d : Noon w s p) : Day w s p :=
  d.mono (by norm_num) (by norm_num)

section
variable [ChartTheory] [ArcTheory] (L : Loom w s)
include L

omit [ArcTheory] in
theorem Loom.parallax (d : Noon w s p) :
    High (e.y.aim e.j 800000) (actual F p - center F p) :=
  (L.toLoomBase.drift (L.on (day_of_noon d))).mono
    (le_trans (show _ ≤ e.y.aim e.j 900001 from e.y.width_mono _ (by decide))
      (by linarith [pitch_big w, b_pos w]))

theorem Loom.slip (r : Range e S u) {γ} (hp : Probe F S u γ) (d : Noon w s (γ 0)) :
    Flight T (fun t => clocking e (actual F (γ t)) - phase w (γ t)) where
  arc :=
    let a := L.toLoomBase.flight_actual r hp (L.on (day_of_noon d))
    ((a.mono r.dawn).arc_comp (uniform_clocking L.ok)).sub ((L.toLoomBase.woven_phase r).arc hp)
  high _ ht :=
    (L.slow (L.parallax (L.near_lit r (hp.near ht) d))).sub (L.slow (L.parallax d))

private theorem Crop.arc_center (r : Range e l.S l.u) (h : Crop w s l k f)
    {γ : K → Dials × Pos} (hp : ProbeX F l.S l.u T γ) (d : Noon w s (γ 0).2) :
    Arc (fun t => pluck w f (γ t)) := by
  have b : Flight T (fun t => (γ t).1) := ⟨hp.arc.fst, hp.shift⟩
  simpa only [pluck, add_sub_assoc, sub_sub_cancel_left, ← sub_eq_add_neg] using
    h.arc (b.add (L.slip r hp.probe d)) hp.probe d

/-- Capture a profile as a weft, without further lease loss. -/
theorem Crop.weft [ElemTheory] (r : Range e l.S l.u) (h : Crop w s l k f)
    (ha : Safe w s l) (hl : 0.04 ≤ lo) (hh : lo < hi) :
    Weft w s (K.real lo) 0.615 l k (clip w s lo hi f) := by
  have v := L.veilPaint lo hi
  refine ⟨?_, fun _ _ => clip_shade hh, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro X p q t
    dsimp only [clip]
    rw [v.twin t]
    by_cases n : veil w s lo hi p = 0
    · rw [n, KC.ofK_zero, zero_mul, zero_mul]
    · rw [h.twin X t (veil_noon hh hl n)]
  · intro p X z hz
    dsimp only [clip]
    by_cases n : veil w s lo hi p = 0
    · rw [n, KC.ofK_zero, zero_mul, zero_mul]
    · exact congrArg ((veil w s lo hi p : KC) * ·) (h.dials (veil_noon hh hl n) X z hz)
  · let D := {z : Dials × Pos | Lit w s 0.031 0.611 z.2}
    have a : LiftsOn (fun z => z.1 - phase w z.2) D :=
      .sub (.fst .id) ((L.toLoomBase.woven_phase r).lifts.comp (.snd .id) (Set.mapsTo_univ ..))
    have b : LiftsOn (pluck w (clip w s lo hi f)) D :=
      (v.lifts.comp (.snd .id) (Set.mapsTo_univ ..)).ofK.mul
        (h.lifts.comp (a.pair (.snd .id)) (fun _ => id))
    have gl : 0.031 < K.real lo :=
      lt_of_lt_of_le (by norm_num [map_ofNat]) (K.real_strictMono.monotone hl)
    exact L.lifts (.snd .id) b gl (by norm_num)
      (fun _ n => veil_lo hh (clip_active n))
  · intro γ hp
    by_cases d : Noon w s (γ 0).2
    · exact (v.arc r hp.probe).ofK.mul (h.arc_center L r hp d)
    refine (Arc.const 0).congr fun _ ht => Eq.symm ?_
    by_contra n
    exact d (L.near_lit r (hp.probe.near ht).symm (veil_noon hh hl (clip_active n)))
  · intro p
    by_cases d : Noon w s p
    · have c : Chorus w l k f p :=
        L.relocate (f := fun X => f X p) (L.parallax d) (ha p d) (h.song d)
      exact Tuning.Song.smul (veil w s lo hi p) c
    have z := not_ne_iff.mp fun n => d (veil_noon hh hl n)
    simp only [Chorus, pluck, clip, z, KC.ofK_zero, zero_mul]
    exact Tuning.Song.zero

end

theorem Weft.reclip [ElemTheory] (L : Loom w s) (r : Range e l.S l.u)
    (h : Weft w s g c l k f) (hh : lo < hi) :
    Weft w s (K.real lo) 0.615 l k (clip w s lo hi f) where
  twin X _ _ t :=
    congrArg₂ (fun v a => (v : KC) * a)
      (congrArg (fun v : K => (v : KC)) ((L.veilPaint lo hi).twin t)) (h.twin X t)
  shade _ _ := clip_shade hh
  dials p X z hz := congrArg ((veil w s lo hi p : KC) * ·) (h.dials p X z hz)
  spun := (Woven.toX ((L.veilPaint lo hi).woven r)).ofK.mul h.spun
  song p := Tuning.Song.smul (veil w s lo hi p) (h.song p)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ribbon
