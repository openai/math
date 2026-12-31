module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Hero.Account
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Podium
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK.Calculus

/-!
# Keyway Credit: signals

Introduce the sticker geometry, analyze mask slots and amplitudes.
Both mean charges through exact optical brackets in the actual
coefficient account.

* Fourier/cut law: vertical profiles of proper squarefree
  coefficients are audible through the ticket slot only with a
  particular pitch. They demodulate on arcs.
* At top degree only the one mask clock is needed. This yields
  both charge formulas and the support conclusion.
* For optics use light through the slit even at non-null momenta.
  Get the exact raw coefficient **including its gain term**.
  This also uses proper-degree facts: no means => precise raw
  equations; amplitudes after stripping through the slit have width.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Hero

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc E.Engine E.Engine.Butterfly
open scoped Classical FastAdd

variable [Zoom]

/-!
## Audit of a single packet

Put the purified bare coefficients under a lamp (the G booth).
Each coefficient carries the visible charge of its leaves. We track
these statements both on the metric side (ground) and the optical
side (on Ω).
-/

section

open Head Lyre

variable [Request] [Design] [Forecast] [E.Size]
variable {m : Menu} {n : ℕ}

structure Studio (m : Menu) (n : ℕ) extends Booth m where
  g : Ticket m n
  hue : Hue m
  ink : SkyInk

namespace Studio

variable (s : Studio m n)

abbrev lot : Batch (Fin (dim m)) n where
  toShop := s.toShop
  w := s.g.seed s.y s.post s.hue s.ink
  j := s.g.mark

abbrev o := s.lot.slip

abbrev podium := Podium s.y s.hue

abbrev echo := s.g.Echoes s.hue

structure Ready : Prop extends s.Agency where
  planted : s.g.Planted s.y s.post s.hue s.ink
  usable (i) : s.Usable (s.lot.w i)

def key (I : Finset (Fin n)) (j : Knob s.hue) (t : K) :=
  KC.wave (s.g.chord I j * t)

lemma key_prod (I j t) : ∏ i ∈ I, s.key {i} j t = s.key I j t :=
  s.g.char_prod ..

lemma key_mul {I J} (d : Disjoint I J) (j t) :
    s.key I j t * s.key J j t = s.key (I ∪ J) j t := by
  rw [← key_prod, ← key_prod s J, ← Finset.prod_union d, key_prod]

def Color (I : Finset (Fin n)) (f : Mode m K → KC) : Prop :=
  ∀ j t θ, f (θ + j.shift t) = s.key I j t * f θ

structure Audio (I : Finset (Fin n)) (f : Sky → MP (Fin (dim m))) : Prop where
  has : s.hearth.Has f
  color (σ x a c) : s.Color I (fun θ => f σ (θ, x) a c)

structure Light (I : Finset (Fin n)) (f : Sky → OP (Fin (dim m))) : Prop where
  nice : s.hearth.Nice s.stove f
  color (σ) {x} : x ∈ s.Ω → s.Color I (fun θ => f σ (θ, x))

/-- The seed to be echoed together with y and F. -/
def seed (I) := (slot s.lot.till s.lot.token I).2

lemma seed_one (i) : s.seed {i} = s.lot.w i := by
  rw [seed, slot_singleton]
  rfl

lemma seed_off {I : Finset (Fin n)} (h : I.card ≠ 1) : s.seed I = 0 := by
  unfold seed slot
  simp only [h, ite_false]
  split <;> rfl

lemma size (s : Studio m n) : n = 2 ∨ n = 24 := by
  cases s with
  | mk _ g => cases g <;> simp

namespace Ready

variable {s} (h : s.Ready)
include h

lemma lot : s.lot.Ready where
  toOpen := h.toOpen
  usable := h.usable
  size := by rcases s.size with rfl|rfl <;> decide

lemma turns : s.lot.Turns := by
  rintro θ _ _ p p' rfl
  have w := h.shift θ (.inr rfl) p p' rfl (fun _ _ _ => rfl)
  exact ⟨w.eff, w.J⟩

variable [ButterflyTheory]

lemma feedback (I) : s.hearth.Feedback s.stove (s.seed I) (s.o I).y (s.o I).F :=
  (h.lot.burn I).feedback

lemma seed (I) : s.Audio I (s.seed I) where
  has := (h.feedback I).seed.has
  color σ x a c j t θ := by
    by_cases hc : I.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
      rw [seed_one]
      exact congrArg (fun y : KM => y a c)
        (s.g.seed_shift s.y s.post s.ink i j t σ θ x)
    · simp [seed_off _ hc]

variable [Axis.Theory] [GenericTheory]

private lemma rotate_read (I) (j : Knob s.hue) (t : K)
    (r r' : Output (Fin (dim m)) → KC)
    (hr : Spark s.hearth s.stove .bare (fun k => r' (s.stove.solve .bare k)))
    (e : ∀ {v v'}, s.Revolves (j.shift t) v v' → r v = r' v') :
    variation (fun k => r (s.stove.solve .bare k)) s.lot.till s.lot.token I =
      s.key I j t * variation (fun k => r' (s.stove.solve .bare k)) s.lot.till s.lot.token I := by
  let lit := h.lit .bare
  have bare : s.hearth.Paid s.stove .bare s.lot.till := h.lot.bare
  have w (i) : s.hearth.Wild (s.lot.token i) := h.lot.wild i
  rw [← key_prod]
  refine Eq.trans ?_ (variation_factors lit bare hr w (fun i => s.key {i} j t) _)
  refine rotate lit bare w (fun i => lit.wild_smul (w i) _) (θ:=j.shift t) ?_ rfl ?_ I
  · rintro _ _ p p' rfl
    exact e (h.shift _ (.inl rfl) p p' rfl (fun _ _ _ => rfl))
  · intro i
    refine wind_eq _ ?_ (fun σ θ x => s.g.seed_shift ..)
    simp [Batch.token]

lemma y (I) : s.Audio I (s.o I).y where
  has := (h.feedback I).wave.has
  color σ x a c j t θ :=
    h.rotate_read I j t
      (fun v => v.y σ (θ+j.shift t, x) a c) (fun v => v.y σ (θ, x) a c)
      (((h.lit .bare).plume_y a c).spark (x := (σ, θ, x)) trivial)
      (fun w => congrArg (fun y : KM => y a c) (w.y σ θ x))

lemma F (I) : s.Audio I (s.o I).F where
  has := (h.feedback I).has
  color σ x a c j t θ :=
    h.rotate_read I j t
      (fun v => v.F σ (θ+j.shift t, x) a c) (fun v => v.F σ (θ, x) a c)
      (((h.lit .bare).plume_F a c).spark (x := (σ, θ, x)) trivial)
      (fun w => congrArg (fun y : KM => y a c) (w.F σ θ x))

lemma H (I) : s.Light I (s.o I).H where
  nice := (h.lot.graded I).H
  color σ x hx j t θ :=
    h.rotate_read I j t (fun v => v.H σ (θ+j.shift t, x)) (fun v => v.H σ (θ, x))
      ((h.lit .bare).plume_H.spark (x := (σ, θ, x)) hx)
      (fun w => w.H σ θ x hx)

lemma generator (I ℓ) : s.Light I ((s.o I).G ℓ) where
  nice := (h.lot.graded I).G _
  color σ x hx j t θ :=
    h.rotate_read I j t
      (fun v => v.G ℓ σ (θ+j.shift t, x)) (fun v => v.G ℓ σ (θ, x))
      (((h.lit .bare).plume_G ℓ).spark (x := (σ, θ, x)) hx)
      (fun w => w.through ℓ σ θ x hx)

end Ready
end Studio

end

/-!
## Listening to a clock profile

For a passive trajectory in spacetime we will sometimes need to
observe the entire trajectory, not just the spacetime point. Here is
how to transport arc tests on families of observations through the
tensor grammar (and the closure on the cone Ω). Key device: for a
family of normal scalar tests on the clock fiber indexed by points
of δ, the condition that the readings make an arc still cuts out a
closed space of profiles. Though limits are nets, the limiting object
is a single profile on the full space; we can pass to a sequence in
the locally uniform topology before applying any of the tests.

We also use a simpler, static deduction: the vertical fiber profile
itself is in the closed hull of the vertical fibers from the ground.
-/

section

open Hull Filter
variable {X R Y S : Type}
variable [Prices X] [Reps X R] [Prices Y] [Reps Y S]

/-- Normal scalar test on profiles. -/
def Probe (T : (X → KC) → KC) : Prop :=
  IsNormal (fun (f : Unit → X → KC) (_ : Unit) (_ : K) => T (f ()))

lemma Probe.limit {F : (X → KC) → KC} (p : Probe F)
    {f : ℕ → Unit → X → KC} {g}
    (h : LocLim f g) (hf : ∀ n, Good (f n)) (hg : Good g) :
    Convs (fun n => F (f n ())) (F (g ())) := by
  intro r
  filter_upwards [p.map_lim h hf hg () r 0] using fun _ he => he 0 .zero

lemma Probe.integrate {F : (X → KC) → KC} (p : Probe F)
    {I J} [Reps I J] {μ : MeasureZ I} [μ.Finite] {f}
    (h : Joint μ f) (hf : ∀ i ∈ μ.set, Good (f i)) (hg : Good (bary μ f)) :
    LiftsOn (fun i => F (f i ())) μ.set ∧
    F (bary μ f ()) = ∫ᶻ i, F (f i ()) ∂μ := by
  obtain ⟨a, b⟩ := p.map_bary h hf hg
  exact ⟨(a ()).comp (.pair .id (.const 0)) (fun _ hi => ⟨hi, trivial⟩), congrFun (congrFun b ()) 0⟩

section Tests

variable [AddCommGroup X] [Module K X] [Arcs X] [Cart X] [AddCommGroup R]
  [Module ℝ R] [RepsCart X R]
variable [AddCommGroup Y] [Module K Y] [Arcs Y] [Cart Y] [AddCommGroup S]
  [Module ℝ S] [RepsCart Y S]
variable [HullTheory]

lemma Probe.smul {T : (X → KC) → KC} (p : Probe T) (z : KC) {g} (hg : Lifts g) :
    T (z • g) = z * T g :=
  congrFun (congrFun (p.map_smul (f:=fun _ => g) z (fun _ => hg)
    (stable_good.smul z (fun _ => hg))) ()) 0

lemma Probe.kernel {I J} [Reps I J] (μ : MeasureZ I) [μ.Finite]
    {c : I → KC} {u : I → X} (hc : Lifts c) (hu : Lifts u) :
    Probe (fun f => ∫ᶻ i, c i * f (u i) ∂μ) :=
  normal_kernel μ id (u:=fun _ _ => u) (k:=fun _ _ => c)
    (fun _ => LiftsOn.id.snd.post hc) (fun _ => LiftsOn.id.snd.post hu)

omit [AddCommGroup X] [Module K X] [Arcs X] [Cart X] [AddCommGroup R]
    [Module ℝ R] [RepsCart X R] in
lemma Probe.mul {T : (X → KC) → KC} (p : Probe T) (c : KC) :
    Probe (fun f => c*T f) :=
  p.then (normal_mul (g:=fun _ _ => c) (fun _ => .const c))

lemma Probe.pull {T : (Y → KC) → KC} (p : Probe T) {v : Y → X} (hv : Lifts v) :
    Probe (fun f => T (f ∘ v)) :=
  IsNormal.seq p (normal_pull id (u:=fun _ => v) (fun _ => hv))

lemma stable_read [ArcTheory] [IntegrationTheory] {T : K → (X → KC) → KC}
    (p : ∀ t, Probe (T t)) :
    Stable (fun f : Unit → X → KC => Good f ∧ Arc (fun t => T t (f ()))) where
  good h := h.1
  zero := ⟨stable_good.zero, (Arc.const 0).congr (fun t _ =>
    (congrFun (congrFun ((p t).map_zero stable_good.zero) ()) 0).symm)⟩
  add h k :=
    let m := stable_good.add h.1 k.1
    ⟨m, (h.2.add k.2).congr (fun t _ =>
      (congrFun (congrFun ((p t).map_add h.1 k.1 m) ()) 0).symm)⟩
  smul z h :=
    ⟨stable_good.smul z h.1, ((Arc.const z).mul h.2).congr (fun t _ =>
      ((p t).smul _ (h.1 ())).symm)⟩
  limNet := by
    intro I l _ F f h hf
    have g i := (hf i).1
    have a := stable_good.limNet h g
    refine ⟨a, ?_⟩
    choose i hi using fun n : ℕ => (h () n (-n)).exists
    have s : LocLim (F ∘ i) f := by
      rintro _ r q
      filter_upwards [eventually_ge_atTop ⌈max r (-q)⌉₊] with n hn x hx
      obtain ⟨hr, hq⟩ := max_le_iff.mp (Nat.ceil_le.mp hn)
      exact (hi n x (hx.mono (neg_le.mp hq))).mono hr
    exact arc_of_convs (fun n => (hf (i n)).2)
      (fun t _ => (p t).limit s (fun n => g (i n)) a)
  integral := by
    intro I J _ μ _ F h hf
    have g x hx := (hf x hx).1
    have a := stable_good.integral h g
    have v t := (p t).integrate h g a
    exact ⟨a, (arc_integralZ_finite (fun x hx => (hf x hx).2)
      (fun t _ => (v t).1)).congr (fun t _ => (v t).2.symm)⟩

variable {U : Unit → Set X} {P : (Unit → X → KC) → Prop} {f : Unit → X → KC}

lemma shade_static (h : Lucid.Shade U (Hull P) f)
    {v : Y → X} (hv : Lifts v) (hu : ∀ y, v y ∈ U ())
    {Q} (q : Stable Q) (m : ∀ g, P g → Good g → Q (fun _ => g () ∘ v)) :
    Q (fun _ : Unit => f () ∘ v) := by
  refine q.approx (fun _ r _ => ?_)
  obtain ⟨g, w, a⟩ := h.approx r
  exact ⟨_, w.mapElim q (normal_pull id (u:=fun _ => v) (fun _ => hv)) m,
    fun _ _ y _ => (show Price r (f () (v y) - g () (v y)) from a _ _ (hu y)).sub_symm⟩

lemma shade_arc [ArcTheory] [IntegrationTheory] (h : Lucid.Shade U (Hull P) f)
    {v : K → Y → X} (hv : ∀ t, Lifts (v t)) (hu : ∀ t ∈ delta, ∀ y, v t y ∈ U ())
    {T : K → (Y → KC) → KC} (p : ∀ t, Probe (T t))
    (m : ∀ g, P g → Good g → Arc (fun t => T t (g () ∘ v t))) :
    Arc (fun t => T t (f () ∘ v t)) := by
  choose g w a using fun n : ℕ => h.approx n
  have seq n : Arc (fun t => T t (g n () ∘ v t)) :=
    ((w n).elim (stable_read (fun t => (p t).pull (hv t)))
      (fun _ b c => ⟨c, m _ b c⟩)).2
  refine arc_of_convs seq (fun t ht => ?_)
  have s : LocLim (fun n j => g n j ∘ v t) (fun _ => f () ∘ v t) := by
    intro _ r _
    filter_upwards [eventually_ge_atTop ⌈r⌉₊] with n hn y _
    exact (Price.sub_symm (a n _ _ (hu t ht y))).mono (Nat.ceil_le.mp hn)
  have d n : Good (fun j => g n j ∘ v t) := fun _ => (hv t).post ((w n).lifts ())
  exact (p t).limit s d (stable_good.lim s d)

end Tests

open Head Lyre

variable [Request] [Design] [Forecast] [E.Size]
variable {m : Menu} {n : ℕ}

namespace Studio
variable (s : Studio m n)

/-- A clock fiber at site σ x. -/
def ear (σ : Sky) (x : K4) (g : Site (Fin (dim m)) → KC) (θ : Mode m K) :=
  g (σ, θ, x)

structure Tone (I : Finset (Fin n)) (σ : Sky) (x : K4) (f : Mode m K → KC) : Prop where
  color : s.Color I f
  static : Hull (fun g => ∃ h, s.hearth.space h ∧ g () = ear σ x h) (fun _ => f)

/-- Testing along paths x; arguments matter only on δ. -/
structure Song (I : Finset (Fin n)) (σ : Sky) (x : K → K4)
    (f : K → Mode m K → KC) : Prop where
  tone : ∀ t ∈ delta, s.Tone I σ (x t) (f t)
  note {T : K → (Mode m K → KC) → KC} : (∀ t, Probe (T t)) →
    (∀ g, s.hearth.space g → Arc (fun t => T t (ear σ (x t) g))) →
    Arc (fun t => T t (f t))

variable {s} {σ : Sky} {I : Finset (Fin n)}

namespace Tone

variable [HullTheory] {x} {f} (a : s.Tone I σ x f)
include a

lemma lifts : Lifts f := a.static.lifts ()

lemma pair (θ η)
    (p : ∀ g, s.hearth.space g → ear σ x g θ = ear σ x g η) :
    f θ = f η :=
  (a.static.elim (stable_eqAt () θ () η) (by
    rintro g ⟨_, h, e⟩ w
    exact ⟨w, by rw [e]; exact p _ h⟩)).2

lemma zero {T} (p : Probe T) (m : ∀ g, s.hearth.space g → T (ear σ x g) = 0) :
    T f = 0 :=
  (a.static.mapElim (stable_zeroAt () 0) p (by
    rintro g ⟨_, h, e⟩ w
    refine ⟨p.good w, ?_⟩
    change T (g ()) = 0
    rw [e]
    exact m _ h)).2

end Tone

variable (h : s.Ready)
include h

lemma Ready.lifts_ear (σ x) {g} (hg : s.hearth.space g) : Lifts (ear σ x g) :=
  (LiftsOn.pair (.const _) (.pair .id (.const _))).post
    (stable_lifts (h.lit .bare).full.stable hg)

lemma Audio.tone {f} (a : s.Audio I f) (σ x b c) :
    s.Tone I σ x (fun θ => f σ (θ, x) b c) where
  color := a.color σ x b c
  static := Hull.mem ⟨_, a.has b c, rfl⟩ (fun _ => h.lifts_ear σ x (a.has b c))

lemma Audio.song {f} (a : s.Audio I f) (σ x b c) :
    s.Song I σ x (fun t θ => f σ (θ, x t) b c) where
  tone _ _ := a.tone h ..
  note _ m := m _ (a.has b c)

variable [HullTheory]

lemma Light.tone {f} (a : s.Light I f) (σ) {x} (hx : x ∈ s.Ω) :
    s.Tone I σ x.1 (fun θ => f σ (θ, x)) where
  color := a.color σ hx
  static := by
    refine shade_static a.nice (v := fun θ => (σ, θ, x))
      (.pair (.const _) (.pair .id (.const _))) (fun _ => hx) Hull.stable ?_
    rintro g ⟨c, g₀, _, hg, e⟩ _
    rw [e]
    exact Hull.smul (c σ x)
      (Hull.mem ⟨_, hg, rfl⟩ (fun _ => h.lifts_ear σ x.1 hg))

lemma Light.song [ArcTheory] [IntegrationTheory] {f} (a : s.Light I f) (σ)
    {x} (hx : Set.MapsTo x delta s.Ω)
    (hc : ∀ c, s.hearth.ether c → Arc (fun t => c σ (x t))) :
    s.Song I σ (fun t => (x t).1) (fun t θ => f σ (θ, x t)) where
  tone _ ht := a.tone h σ (hx ht)
  note {T} p m := by
    refine shade_arc a.nice (v := fun t θ => (σ, θ, x t))
      (fun _ => .pair (.const _) (.pair .id (.const _))) (fun _ ht _ => hx ht) p ?_
    rintro g ⟨c, g₀, he, hg, e⟩ _
    rw [e]
    exact ((hc _ he).mul (m _ hg)).congr (fun t _ =>
      ((p t).smul _ (h.lifts_ear σ (x t).1 hg)).symm)

end Studio

end

/-!
## Knob charges and exact vertical invariances

This part doesn't yet use a selected slot. Visible clock shifts act
monochromatically. Proper terms have zero mean; what's more, any
active mode shows that we are on the patch. And at full degree, which
could a priori detect the slot tick clocks, the spectral law shows
that only the mask clock can remain.
-/

section

private lemma wave_ext {x y : K} (h : ∀ t, KC.wave (x*t) = KC.wave (y*t)) : x = y := by
  by_contra ne
  have e := h ((1/2)/(x-y))
  have v : KC.wave (1/2) = -1 := by
    rw [KC.wave, ← KC.phase_pi]
    congr 1; ring
  have : KC.wave (1/2) = 1 := by
    rw [← div_mul_cancel₀ (1/2) (sub_ne_zero.mpr ne), mul_comm]
    rw [sub_mul, sub_eq_add_neg, KC.wave_add, e, ← KC.wave_add]
    simp
  exact (by norm_num : (-1:KC) ≠ 1) (v.symm.trans this)

open Head Lyre

variable [Request] [Design] [Forecast] [E.Size]
variable {m : Menu} {n : ℕ}

namespace Studio

variable {s : Studio m n}
variable {I : Finset (Fin n)} {σ : Sky} {x : K4} {f : Mode m K → KC}

abbrev mask (s : Studio m n) := Yard.clock s.hue .mask

lemma wave (k θ : Mode m K) :
    waveZ k θ = KC.wave (k ⬝ᵥ θ) := by
  simp only [waveZ, pairZ_pi, pairZ_k, dotProduct]

lemma wave_lifts (k : Mode m K) : Lifts (waveZ k) := by
  rw [funext (wave k)]
  exact (LiftsOn.sum (fun i _ => (LiftsOn.const (k i)).mul (LiftsOn.id.apply i))).wave

variable [HullTheory] [IntegrationTheory]

lemma probe (k : Mode m K) : Probe (fun f : Mode m K → KC => fourierCoeffZ f k) := by
  simp only [fourierCoeffZ_apply]
  exact Probe.kernel unitZ (wave_lifts _) LiftsOn.id

namespace Tone
variable (a : s.Tone I σ x f) (h : s.Ready)
include a h

omit [IntegrationTheory] in
lemma per : PeriodicZ f :=
  fun θ _ hn => a.pair _ _ (fun _ hg => (h.prim hg σ).periodic x θ _ hn)

variable [FourierTheory] {k : Mode m K}

omit [IntegrationTheory] in
lemma echoes (ik : CartInt k) (ne : fourierCoeffZ f k ≠ 0) : s.echo I k := by
  intro j
  apply wave_ext
  intro t
  have e := fourierCoeffZ_translate a.lifts (a.per h) (j.shift t) ik
  have b : (fun θ => f (θ+j.shift t)) = fun θ => s.key I j t • f θ :=
    funext (a.color j t)
  rw [b, fourierCoeffZ_smul, wave, Knob.shift, dotProduct_single] at e
  exact mul_right_cancel₀ ne e.symm

variable (ik : CartInt k) (ne : fourierCoeffZ f k ≠ 0)
include ik ne

lemma on_face (nz : k ≠ 0) : s.SoloMode k ∧ x ∈ s.skin.plan.face k := by
  obtain ⟨g, w, e⟩ : ∃ g, s.hearth.space g ∧
      Clock.mode (fun z => g (σ, z)) k x ≠ 0 := by
    by_contra! no
    exact ne (a.zero (probe k) no)
  have p := h.prim w σ
  have solo := (a.echoes h ik ne).extras
  have m : s.SoloMode k :=
    ⟨ik, solo, p.legal ik solo nz (fun b => e (congrFun b x))⟩
  exact ⟨m, by_contra fun hx => e (p.face m x hx).mem⟩

lemma active (p : Solo.Proper I) : s.SoloMode k ∧ x ∈ s.y.patch s.hue := by
  have q := a.echoes h ik ne
  obtain ⟨w, hx⟩ := a.on_face h ik ne (q.mode_ne p)
  have play : ((score k).hard s.hue).play := by
    rw [Hard.play, q.knot]
    exact s.g.hard_play p _
  have fire : (score k s.hue).play := Bool.or_eq_true_iff.mpr (.inl play)
  exact ⟨w, w.legal.enjoys _ fire, hx.1, hx.2.2 _ fire⟩

omit ik ne

omit [IntegrationTheory] in
lemma mode_zero (p : Solo.Proper I) : fourierCoeffZ f 0 = 0 := by
  by_contra n
  exact (a.echoes h .zero n).mode_ne p rfl

lemma away (p : Solo.Proper I) (hx : x ∉ s.y.patch s.hue) : f = 0 := by
  refine fourierCoeffZ_inj a.lifts (a.per h) (.const _) (fun _ _ _ => rfl) (fun k ik => ?_)
  exact (by_contra fun ne => hx (a.active h ik ne p).2 : fourierCoeffZ f k = 0).trans
    (fourierCoeffZ_zero _).symm

lemma tight (top : I = Finset.univ) {k} (ik : CartInt k) (ne : fourierCoeffZ f k ≠ 0)
    {j} (hj : j ≠ s.mask) : k j = 0 := by
  subst I
  by_cases nz : k = 0
  · rw [nz]; rfl
  have u := ((a.on_face h ik ne nz).1.legal.range.hard s.hue).2
  have e (i : Knob s.hue) : k i.idx = 0 :=
    (a.echoes h ik ne i).trans (s.g.chord_univ i)
  obtain ⟨⟨⟨c, b⟩⟩|⟨b⟩, rfl⟩ := (dial m).surjective j
  · by_cases hc : c = s.hue
    · subst c
      cases b with
      | knot p i => exact e (.knot p i)
      | mask => exact (hj rfl).elim
      | tick p i =>
        have z : ((score k).hard s.hue).knot p i = 0 := e (.knot p i)
        exact (u.tick p i).trans (by rw [z, mul_zero])
    · exact e (.away c hc b)
  · exact e (.other b)

lemma masked (top : I = Finset.univ) {θ η : Mode m K}
    (e : θ s.mask = η s.mask) : f θ = f η := by
  let z := θ - η
  have inv : (fun t => f (t+z)) = f := by
    have l := a.lifts
    have p := a.per h
    have q : PeriodicZ (fun t => f (t+z)) := fun t n hn => by
      dsimp only; rw [add_right_comm, p _ _ hn]
    refine fourierCoeffZ_inj ((LiftsOn.id.add (.const _)).post l) q l p (fun k ik => ?_)
    rw [fourierCoeffZ_translate l p z ik, wave]
    by_cases ne : fourierCoeffZ f k = 0
    · rw [ne, smul_zero]
    have hz : k ⬝ᵥ z = 0 := Finset.sum_eq_zero (fun i _ => by
      by_cases hi : i = s.mask
      · simp [hi, z, e]
      · rw [a.tight h top ik ne hi, zero_mul])
    rw [hz, KC.wave_zero, one_smul]
  simpa [z] using congrFun inv η

end Tone

/-! ## Through the clocks after withholding -/

variable (s)

/-- Suitable for reduction to one-dimensional mask average. -/
structure Single {A B : Type} [Reps A B] (f : Mode m K → A) : Prop where
  lifts : Lifts f
  per : PeriodicZ f
  masked {θ η} : θ s.mask = η s.mask → f θ = f η

variable [FourierTheory] {s} (h : s.Ready)
include h

lemma Audio.single {v} (a : s.Audio Finset.univ v) (σ x) :
    s.Single (fun θ => v σ (θ, x)) where
  lifts := .matrix fun b c => (a.tone h σ x b c).lifts
  per θ k ik := Matrix.ext (fun b c => (a.tone h σ x b c).per h θ k ik)
  masked e := Matrix.ext (fun b c => (a.tone h σ x b c).masked h rfl e)

lemma Light.single {v} (a : s.Light Finset.univ v) (σ) {x} (hx : x ∈ s.Ω) :
    s.Single (fun θ => v σ (θ, x)) :=
  let t := a.tone h σ hx
  ⟨t.lifts, t.per h, t.masked h rfl⟩

omit [IntegrationTheory] in
lemma Light.mean {v} (a : s.Light I v) (p : Solo.Proper I) (σ) {x} (hx : x ∈ s.Ω) :
    Clock.mean (v σ) x = 0 := by
  have n := (a.tone h σ hx).mode_zero h p
  simpa [Clock.mean, fourierCoeffZ_apply] using n

lemma Light.away {v} (a : s.Light I v) (p : Solo.Proper I) (σ) {x} (hx : x ∈ s.Ω)
    (hz : x.1 ∉ s.y.patch s.hue) (θ) :
    v σ (θ, x) = 0 :=
  congrFun ((a.tone h σ hx).away h p hz) θ

namespace Ready

open Finset

variable [ButterflyTheory] [Axis.Theory] [GenericTheory] [Cal.ZoomTheory] [Solo.FolioTheory]

lemma outside (σ θ) {x} (hx : NearZ x (s.y.patch s.hue)ᶜ) :
    s.lot.net univ σ (θ, x) = 0 ∧ ∀ p, s.lot.gleam univ σ (θ, x, p) = 0 :=
  s.lot.outside σ θ x fun I hi => Filter.eventually_of_mem hx (fun y hy =>
    Matrix.ext (fun b c => congrFun (((h.y I).tone h σ y b c).away h hi hy) θ))

variable [BoilerTheory] [RawTheory]

lemma net (σ x) : s.Single (fun θ => s.lot.net univ σ (θ, x)) := by
  have y y := (h.y univ).single h σ y
  have f := (h.F univ).single h σ x
  have e {θ η} (g : (s.o univ).F σ (θ, x) = (s.o univ).F σ (η, x))
      (d : ∀ z, (s.o univ).y σ (θ, z) = (s.o univ).y σ (η, z)) :
      s.lot.net univ σ (θ, x) = s.lot.net univ σ (η, x) := by
    have d : freeze ((s.lot.slip univ).y σ) θ = freeze ((s.lot.slip univ).y σ) η := funext d
    rw [h.lot.net]
    exact congrArg₂ (· - ·) g
      (congrArg (fun p => Raw.L s.lot.oracle.Λ (s.lot.nominal σ) p x) d)
  exact ⟨h.lot.net_lifts σ x,
    fun θ k ik => e (f.per θ k ik) (fun z => (y z).per θ k ik),
    fun w => e (f.masked w) (fun z => (y z).masked w)⟩

lemma flash (σ) {x} (hx : x ∈ s.Ω) :
    s.Single (fun θ => s.lot.gleam univ σ (θ, x)) := by
  obtain ⟨x, p⟩ := x
  have w := (h.H univ).single h σ hx
  have y := (h.y univ).single h σ x
  let L := s.lot.loss σ x p
  simp only [h.lot.gleam]
  exact ⟨w.lifts.sub (y.lifts.linear L),
    fun θ k ik => congrArg₂ (· - ·) (w.per θ k ik) (congrArg L (y.per θ k ik)),
    fun e => congrArg₂ (· - ·) (w.masked e) (congrArg L (y.masked e))⟩

lemma invoice_away (σ) {x} (hx : NearZ x (s.y.patch s.hue)ᶜ) :
    s.lot.invoice.1 σ x = 0 := by
  rw [← h.lot.net_mean]
  simp [Clock.mean, (h.outside σ _ hx).1]

end Ready

/-! ## Reducing an average -/

omit h [HullTheory] [FourierTheory]

def angle (s : Studio m n) (p : s.podium) (t : K) := p.angle s.g t

omit [IntegrationTheory] in
lemma angle_lifts (s : Studio m n) (p : s.podium) : Lifts (s.angle p) := by
  refine .pi (fun j => ?_)
  by_cases e : j = s.mask
  · subst j
    simp only [angle, Mount.angle, mask, Pi.single_eq_same]
    exact ((LiftsOn.const _).mul .id).add (.const _)
  · change j ≠ Yard.clock s.hue .mask at e
    simp only [angle, Mount.angle, Pi.single_eq_of_ne e]
    exact .const _

variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B]

theorem Single.avg {f : Mode m K → A} (a : s.Single f) (p : s.podium)
    (ht : s.y.b.tau ≠ 0) :
    integralZ unitZ f = s.y.b.tau •
      ∫ᶻ t in (-Tape.rad s.y.b)..(Tape.rad s.y.b), f (s.angle p t) := by
  let r := Tape.rad s.y.b
  have e : s.y.b.tau * (r - -r) = 1 := by
    unfold r Tape.rad
    field_simp
    ring
  let i : Cart.Index (Mode m K) := ⟨s.mask, ()⟩
  let z := s.angle p (-r)
  rw [boxZ_eq_unitZ (((s.angle_lifts p).post a.lifts).mono (Set.subset_univ _)),
    Cart.content_k, smul_smul, e, one_smul, ← unitZ_translate z a.per a.lifts,
    unitZ_update i ((LiftsOn.id.add (.const z)).post a.lifts)]
  congr 1
  funext t
  have he (x) :
      f (Cart.update x i t + z) = f (s.angle p (Cart.boxMap (-r) r t)) := by
    apply a.masked
    have u : Cart.update x i t s.mask = t := Cart.coord_update_same x i t
    rw [Pi.add_apply, u]
    simp only [z, angle, Mount.angle, mask, Pi.single_eq_same]
    rw [show Cart.boxMap (-r) r t = -r + (r - -r)*t by rfl,
      mul_add, ← mul_assoc _ (r - -r), e, one_mul]
    abel
  simp only [he, unitZ_const]
  rfl

end Studio

end

/-!
## Optical lights: Knob colors through optical brackets
-/

section

open Head Lyre

variable [Request] [Design] [Forecast] [E.Size]
variable {m : Menu} {n : ℕ}

namespace Studio

open Avg

/-- NiceAux abstraction at zero auxiliary dimension. -/
def Baton (s : Studio m n) : Prop :=
  ∃ P : Space (Aux Empty), P.Full s.oracle.w ∧
    ∀ f, s.hearth.Nice s.stove f ↔ s.hearth.NiceAux s.stove P (fun _ => f)

def frame (s : Studio m n) : Avg.Frame Sky Unit (Mode m K) where
  Ω _ := s.Ω
  G _ := s.hearth.Nice s.stove
  degrees := Set.univ
  w := s.oracle.w
  ε := s.hearth.gain

def up {X Y Z : Type} (f : Y → Z) : X × Y → Z := fun z => f z.2

variable {s : Studio m n}

lemma Ready.master (h : s.Ready) (b : s.Baton) : s.frame.Master := by
  obtain ⟨P, l, e⟩ := b
  have t := (((h.lit .bare).amp l).single (fun _ => s.nominal)
    (fun _ => h.lot.bare.metric)).master
  let F := s.hearth.frame s.stove P
  have w {i f} : s.frame.G i f ↔ F.G i (up f) := e _
  exact
    { ε_pos := t.ε_pos
      ε_le := t.ε_le
      down := t.down
      wide := fun σ => t.wide (0, σ)
      zero := fun d => w.mpr (t.zero d)
      one := w.mpr t.one
      add := fun d x y => w.mpr (t.add d (w.mp x) (w.mp y))
      smul := fun d x c => w.mpr (t.smul d (w.mp x) c)
      mul := fun d x y => w.mpr (t.mul d (w.mp x) (w.mp y))
      deriv_x := fun d x j => w.mpr (t.deriv_x d (w.mp x) j)
      deriv_p := fun d x j => w.mpr (t.deriv_p d (w.mp x) j)
      limit := fun d x y => w.mpr (t.limit d (fun k => w.mp (x k))
        (fun p => (y p).mono (fun _ u z => u z.2)))
      bound := fun d x => (t.bound d (w.mp x)).imp fun _ g σ => g (0, σ)
      well := fun d x σ => t.well d (w.mp x) (0, σ) }

variable (ma : s.frame.Master)
variable {I J : Finset (Fin n)}
variable {f g : Sky → OP (Fin (dim m))}

private lemma zero_mem (s : Studio m n) : 0 ∈ s.frame.degrees := trivial

lemma Ready.near (h : s.Ready) {x} (hx : x ∈ s.Ω) : NearZ x s.Ω :=
  (.disc .. : NearZ x _).mono (h.lot.valid.wide x hx)

namespace Light

include ma

lemma bound (a : s.Light I f) : ∃ p, ∀ σ, Raw.Above s.Ω p (f σ) :=
  ma.bound (zero_mem _) a.nice

lemma zero : s.Light I 0 where
  nice := ma.zero (zero_mem _)
  color := by intros; intro j t θ; simp

lemma add (a : s.Light I f) (b : s.Light I g) : s.Light I (f + g) where
  nice := ma.add (zero_mem _) a.nice b.nice
  color σ x hx j t θ := by
    simp only [Pi.add_apply, a.color σ hx j t, b.color σ hx j t, mul_add]

lemma sub (a : s.Light I f) (b : s.Light I g) : s.Light I (f - g) where
  nice := by
    rw [sub_eq_add_neg, ← neg_one_smul KC]
    exact ma.add (zero_mem _) a.nice (ma.smul (zero_mem _) b.nice _)
  color σ x hx j t θ := by
    simp only [Pi.sub_apply, a.color σ hx j t, b.color σ hx j t, mul_sub]

lemma sum {ι : Type} {f : ι → _} {l : Finset ι} (a : ∀ i ∈ l, s.Light I (f i)) :
    s.Light I (∑ i ∈ l, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add ma) (zero ma) a

variable [ArcTheory]

lemma hol (a : s.Light I f) (σ θ) {x} (hx : x ∈ s.Ω) :
    HolAt (freeze (f σ) θ) x :=
  HolAt.comp (g := f σ) (f := fun x => (θ, x)) ⟨_, (ma.well (zero_mem _) a.nice σ).hol (θ, x) hx⟩
    ((HolAt.const _).pair .id)

lemma br (a : s.Light I f) (b : s.Light J g) (d : Disjoint I J) :
    s.Light (I ∪ J) (fun σ => Avg.br (f σ) (g σ)) where
  nice := by
    let X j (f : Sky → OP (Fin (dim m))) σ := Avg.dx j (f σ)
    let P j (f : Sky → OP (Fin (dim m))) σ := Avg.dp j (f σ)
    have : (fun σ => Avg.br (f σ) (g σ)) =
        ∑ j, (P j f * X j g - X j f * P j g) := by
      funext σ ⟨θ, x⟩
      simp only [Finset.sum_apply]
      rfl
    rw [this]
    have z := zero_mem s
    have m {f g} (hf : s.frame.G 0 f) (hg : s.frame.G 0 g) :
        s.frame.G 0 (f*g) := ma.mul trivial hf hg
    change s.frame.G 0 _
    refine Finset.sum_induction _ _ (fun _ _ => ma.add z) (ma.zero z) (fun j _ => ?_)
    rw [sub_eq_add_neg, ← neg_one_smul KC]
    exact ma.add z (m (ma.deriv_p z a.nice j) (ma.deriv_x z b.nice j))
      (ma.smul z (m (ma.deriv_x z a.nice j) (ma.deriv_p z b.nice j)) _)
  color σ x hx j t θ := by
    have u : NearZ x s.Ω := (.disc .. : NearZ x _).mono (ma.wide σ x hx)
    simp only [Avg.br]
    refine (OpticK.brC_congr (F' := fun y => s.key I j t * freeze (f σ) θ y)
      (G' := fun y => s.key J j t * freeze (g σ) θ y)
      (Filter.eventually_of_mem u (fun _ h => a.color σ h j t θ))
      (Filter.eventually_of_mem u (fun _ h => b.color σ h j t θ))).trans ?_
    rw [OpticK.brC_mul_left (.const _) (a.hol ma σ θ hx), OpticK.brC_const_left,
      OpticK.brC_mul_right _ (.const _) (b.hol ma σ θ hx), OpticK.brC_const_right,
      ← key_mul _ d]
    simp [mul_assoc]

end Light
end Studio

end

/-!
## The primitive bias at squarefree degree

Before boost: read off the raw optical equations exactly on the lit port.
-/

section

open Avg Finset

section
variable {i σ : Type} [Finite σ] [DecidableEq σ]

lemma split_brS (a b : Series σ (OP i)) (I) (z) :
    brS a b (MI.mark I) z =
      ∑ J ∈ I.powerset, br (a (MI.mark J)) (b (MI.mark (I \ J))) z := by
  simp only [brS, MI.split_mark_sum, Finset.sum_apply]

section
omit [Zoom] [Finite σ] [DecidableEq σ]

lemma proper_smaller [Fintype σ] {J I : Finset σ} (e : J ⊆ I) (ne : J ≠ I) (nz : J ≠ ∅) :
    Solo.Proper J :=
  ⟨card_pos.mpr (nonempty_iff_ne_empty.mpr nz),
    (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨e, ne⟩)).trans_le (card_le_univ _)⟩

lemma proper_mid [Fintype σ] {I : Finset σ} (p : Pole.Mid I) : Solo.Proper I :=
  proper_smaller (subset_univ _) p.2 p.1.ne_empty

end
end

open Head Lyre

variable [Request] [Design] [Forecast] [E.Size]
variable {m : Menu} {n : ℕ}

namespace Studio

variable (s : Studio m n)
variable {I : Finset (Fin n)}

abbrev hs := HSeries s.o
abbrev gs := GSeries s.o

def Δ (I ℓ) := diff (s.o I).G ℓ

lemma hs_mark (σ I) : s.hs σ (MI.mark I) = (s.o I).H σ :=
  Series.squarefree_mark ..

lemma gs_mark (σ ℓ I) : s.gs σ ℓ (MI.mark I) = (s.o I).G ℓ σ :=
  Series.squarefree_mark ..

lemma diff_mark (σ ℓ I) : diff (s.gs σ) ℓ (MI.mark I) = s.Δ I ℓ σ := by
  cases ℓ <;> simp [Δ, diff, gs_mark]

def raw (σ : Sky) (θ : Mode m K) : Pole.Raw (Fin n) where
  H I := freeze ((s.o I).H σ) θ
  G I ℓ := freeze ((s.o I).G ℓ σ) θ

def bias (I ℓ) :=
  ∑ J ∈ Pole.cuts I, fun σ => br ((s.o J).H σ) (s.Δ (I \ J) ℓ σ)

lemma raw_bias (σ θ I ℓ x) : (s.raw σ θ).bias I ℓ x = s.bias I ℓ σ (θ, x) := by
  simp only [Pole.Raw.bias, bias, Finset.sum_apply]
  cases ℓ <;> rfl

namespace Ready

variable {s} (h : s.Ready)
include h

variable [ButterflyTheory]

lemma gleam (I σ) : Gleam s.Ω (s.stove.dev σ) s.o I σ :=
  (h.lit .bare).gleam h.lot.bare h.lot.wild rfl
    ((I.card_le_univ.trans (Fintype.card_fin _).le).trans (h.lot.size.trans h.cap)) σ

lemma Δ_zero (ℓ σ θ) {x} (hx : x ∈ s.Ω) : s.Δ ∅ ℓ σ (θ, x) = 0 := by
  have e ℓ : (s.o ∅).G ℓ σ (θ, x) = 0 :=
    (h.gleam ∅ σ).lateG ℓ (by simp) hx
  cases ℓ <;> simp [Δ, diff, e]

omit [ButterflyTheory] in
lemma empty (σ θ) {x} (hx : x ∈ s.Ω) :
    Clock.mean ((s.o ∅).H σ) x = (s.o ∅).H σ (θ, x) := by
  refine (Clock.mean_congr (g := inert (freeze ((s.o ∅).H σ) θ)) (y := x)
    (fun z => ?_)).trans ?_
  · have b := h.lot.bare
    change (s.o ∅).H _ _ = (s.o ∅).H _ _
    unfold Studio.o Batch.slip
    rw [Furnace.response_empty]
    simpa using (h.shift (z-θ) (.inl rfl) b b rfl (fun _ _ _ => rfl)).H σ θ x hx
  · rw [Clock.mean_inert]; rfl

section

variable [ArcTheory] [Axis.Theory] [GenericTheory] (ma : s.frame.Master)
include ma

lemma bias (I ℓ) : s.Light I (s.bias I ℓ) := by
  apply Light.sum ma
  intro J hj
  have e := mem_powerset.mp (mem_filter.mp hj).1
  have v (K) : s.Light K (s.Δ K ℓ) := by
    cases ℓ
    · exact h.generator ..
    · exact (h.generator ..).sub ma (h.generator ..)
  simpa [union_sdiff_of_subset e] using (h.H J).br ma (v (I \ J)) disjoint_sdiff

end

variable [Axis.Theory] [GenericTheory] [HullTheory] [FourierTheory]

lemma osc (p : Solo.Proper I) (σ θ) {x} (hx : x ∈ s.Ω) :
    Clock.osc ((s.o I).H σ) (θ, x) = (s.o I).H σ (θ, x) := by
  simp [Clock.osc, inert, (h.H I).mean h p σ hx]

lemma residual (I ℓ σ θ) {x} (hx : x ∈ s.Ω) :
    brS (oscS (s.hs σ)) (diff (s.gs σ) ℓ) (MI.mark I) (θ, x) = s.bias I ℓ σ (θ, x) := by
  simp only [split_brS, oscS, Series.map_apply, hs_mark, diff_mark, Studio.bias, Pole.cuts,
    Finset.sum_apply, sum_filter, br]
  refine sum_congr rfl (fun J hj => ?_)
  split
  next e =>
    exact OpticK.brC_congr (Filter.eventually_of_mem (h.near hx) (fun _ hy =>
      h.osc (proper_smaller (mem_powerset.mp hj) e.2 e.1.ne_empty) σ θ hy))
      Filter.EventuallyEq.rfl
  next e =>
    by_cases hj : J = ∅
    · subst J
      refine (OpticK.brC_congr ?_ Filter.EventuallyEq.rfl).trans
        (OpticK.brC_const_left 0 _ _)
      exact Filter.eventually_of_mem (h.near hx)
        (fun _ hy => sub_eq_zero.mpr (h.empty σ θ hy).symm)
    · obtain rfl : J = I := not_not.mp fun ne => e ⟨nonempty_iff_ne_empty.mpr hj, ne⟩
      rw [sdiff_self]
      refine (OpticK.brC_congr Filter.EventuallyEq.rfl ?_).trans
        (OpticK.brC_const_right _ 0 _)
      exact Filter.eventually_of_mem (h.near hx) (fun _ hy => h.Δ_zero ℓ σ θ hy)

lemma mean_br (p : Pole.Mid I) (σ ℓ θ) {x} (hx : x ∈ s.Ω) :
    brS ((meanS (s.hs σ)).map inert) (s.gs σ ℓ) (MI.mark I) (θ, x) =
      OpticK.brC ((s.raw σ θ).H ∅) ((s.raw σ θ).G I ℓ) x := by
  simp only [split_brS, meanS, Series.map_apply, hs_mark, gs_mark, br]
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _)), sdiff_empty]
  · exact OpticK.brC_congr (Filter.eventually_of_mem (h.near hx)
      (fun _ hy => h.empty σ θ hy)) Filter.EventuallyEq.rfl
  · intro J hj e
    have pj : Solo.Proper J := proper_smaller (subset_univ J)
      (by rintro rfl; exact p.2 (Subset.antisymm (subset_univ I) (mem_powerset.mp hj))) e
    refine (OpticK.brC_congr ?_ Filter.EventuallyEq.rfl).trans
      (OpticK.brC_const_left 0 _ _)
    exact Filter.eventually_of_mem (h.near hx) (fun _ hy => (h.H J).mean h pj σ hy)

lemma residual_mean (I ℓ σ) {x} (hx : x ∈ s.Ω) :
    Clock.mean (brS (oscS (s.hs σ)) (diff (s.gs σ) ℓ) (MI.mark I)) x =
      Clock.mean (s.bias I ℓ σ) x :=
  Clock.mean_congr fun _ => h.residual _ _ _ _ hx

lemma flux (I ℓ σ) {x} (hx : x ∈ s.Ω) :
    flux (s.hs σ) (s.gs σ) ℓ (MI.mark I) x =
      ((ℓ : KC)+1)⁻¹ * Clock.mean (s.bias I ℓ σ) x := by
  rw [← h.residual_mean _ _ _ hx]; rfl

variable [ArcTheory] (ma : s.frame.Master)
include ma

lemma flux_zero (p : I ≠ univ) (ℓ σ) {x} (hx : x ∈ s.Ω) :
    Avg.flux (s.hs σ) (s.gs σ) ℓ (MI.mark I) x = 0 := by
  by_cases e : I = ∅
  · subst I
    have g := h.gleam ∅ σ
    exact (g.flux ℓ hx).symm.trans (g.lateV ℓ (by simp) hx)
  have pi := proper_smaller (subset_univ I) p e
  rw [h.flux _ _ _ hx, (h.bias ma ..).mean h pi σ hx, mul_zero]

lemma flux_br (p : Pole.Mid I) (σ ℓ j θ) {x} (hx : x ∈ s.Ω) :
    brS ((Avg.flux (s.hs σ) (s.gs σ) ℓ).map inert) (s.gs σ j) (MI.mark I) (θ, x) = 0 := by
  simp only [split_brS, Series.map_apply, br]
  refine sum_eq_zero (fun J hj => ?_)
  have e : J ≠ univ := by
    rintro rfl
    exact p.2 (Subset.antisymm (subset_univ I) (mem_powerset.mp hj))
  refine (OpticK.brC_congr ?_ Filter.EventuallyEq.rfl).trans
    (OpticK.brC_const_left 0 _ _)
  exact Filter.eventually_of_mem (h.near hx) (fun _ hy => h.flux_zero ma e ℓ σ hy)

lemma optical (p : Pole.Mid I) (σ ℓ θ) {x} (hx : x ∈ s.Ω)
    (χ : (s.stove.dev σ).χ x = 1) :
    let r := s.raw σ θ
    OpticK.brC (r.H ∅) (r.G I ℓ) x =
      -((if ℓ = 0 then r.H I x else 0) + r.bias I ℓ x) := by
  dsimp only
  have e : (s.stove.dev σ).fault (s.hs σ) (s.gs σ) ℓ (MI.mark I) (θ, x) = 0 :=
    (h.gleam I σ).fault ℓ hx
  simp only [Device.fault, Series.add_apply, Series.sum_apply, Series.map_apply,
    Pi.add_apply, Finset.sum_apply, h.flux_br ma p _ _ _ θ hx, sum_const_zero, add_zero,
    h.mean_br p _ _ θ hx, Pi.mul_apply] at e
  have eχ : inert (s.stove.dev σ).χ (θ, x) = 1 := χ
  have o :
      oscS (brS (oscS (s.hs σ)) (diff (s.gs σ) ℓ)) (MI.mark I) (θ, x) =
        (s.raw σ θ).bias I ℓ x := by
    simp only [oscS, Series.map_apply, Clock.osc, Pi.sub_apply, inert]
    rw [← oscS, h.residual _ _ _ _ hx, h.residual_mean _ _ _ hx,
      (h.bias ma ..).mean h (proper_mid p) σ hx, sub_zero, raw_bias]
  rw [eχ, one_mul, o] at e
  have : (if ℓ = 0 then oscS (s.hs σ) else 0) (MI.mark I) (θ, x) =
      if ℓ = 0 then (s.raw σ θ).H I x else 0 := by
    split
    · rw [oscS, Series.map_apply, hs_mark, h.osc (proper_mid p) σ θ hx]
      rfl
    · rfl
  rw [this] at e
  exact eq_neg_of_add_eq_zero_left e

end Ready
end Studio

end

/-!
## Cash out the raw optical observable, as a one-clock average
-/

section

open Head Lyre

variable [Request] [Design] [Forecast] [E.Size]
variable {m : Menu} {n : ℕ}

namespace Studio

open Avg Finset

variable (s : Studio m n)

/-- We add to the front optical metric response its exact generator gain.
At n = 24 the latter is precisely the pole observable. -/
def spot (σ : Sky) : OP (Fin (dim m)) :=
  s.lot.gleam univ σ + ∑ ℓ ∈ range n, ((ℓ : KC)+1)⁻¹ • s.bias univ ℓ σ

lemma spot_gain (full : n = 24) (σ θ x) :
    s.spot σ (θ, x) = s.lot.gleam univ σ (θ, x) + (s.raw σ θ).gain x := by
  subst n
  simp [spot, Pole.Raw.gain, raw_bias]

namespace Ready

variable {s} (h : s.Ready)
include h

variable [ButterflyTheory] [Axis.Theory] [GenericTheory] [HullTheory] [FourierTheory]
variable [Cal.ZoomTheory] [Solo.FolioTheory] [BoilerTheory] [RawTheory] [IntegrationTheory]

omit [IntegrationTheory] in
lemma ray (σ) {x} (hx : x ∈ s.Ω) :
    s.lot.invoice.2 σ x = Clock.mean (s.spot σ) x := by
  let a := gain (s.hs σ) (s.gs σ)
  have e : a.map (Avg.trace (s.stove.dev σ).M) = 0 := by
    rw [h.trace]
    refine Series.ext (fun i => funext (fun y => ?_))
    simp [Avg.trace]
  refine ((h.gleam univ σ).result hx).trans ?_
  change (s.stove.dev σ).result (s.hs σ) (s.gs σ) _ x = _
  rw [Device.result, e, sub_zero, one_mul]
  have sm (c : KC) (f : OP (Fin (dim m))) : Clock.mean (c • f) = c • Clock.mean f :=
    funext fun _ => integralZ_csmul _ _ _
  simp only [meanS, gain, Series.add_apply, Series.map_apply, hs_mark, MI.size_mark,
    card_univ, Fintype.card_fin, spot, Clock.mean_add, h.lot.gleam_mean, Clock.mean_sum,
    sm, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h.flux _ _ _ hx]

variable [ArcTheory] (ma : s.frame.Master)
include ma

lemma single (σ) {x} (hx : x ∈ s.Ω) : s.Single (fun θ => s.spot σ (θ, x)) := by
  have f := h.flash σ hx
  have b ℓ := (h.bias ma univ ℓ).single h σ hx
  simp only [spot, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  constructor
  · exact f.lifts.add (.sum (fun ℓ _ => (LiftsOn.const _).mul (b ℓ).lifts))
  · intro θ k ik
    exact congrArg₂ (· + ·) (f.per θ k ik) (sum_congr rfl (fun ℓ _ =>
      congrArg (_ • ·) ((b ℓ).per θ k ik)))
  · intro θ η e
    exact congrArg₂ (· + ·) (f.masked e) (sum_congr rfl (fun ℓ _ =>
      congrArg (_ • ·) ((b ℓ).masked e)))

omit ma [ArcTheory]

lemma ray_away (σ) {x} (hx : x ∈ s.Ω) (hz : NearZ x.1 (s.y.patch s.hue)ᶜ) :
    s.lot.invoice.2 σ x = 0 := by
  rw [h.ray σ hx]
  suffices ∀ θ, s.spot σ (θ, x) = 0 by simp [Clock.mean, this]
  intro θ
  simp only [spot, Pi.add_apply, (h.outside σ θ hz).2, Finset.sum_apply, Pi.smul_apply]
  rw [zero_add]
  refine sum_eq_zero fun ℓ _ => smul_eq_zero_of_right _ ?_
  simp only [Studio.bias, Finset.sum_apply, br]
  refine sum_eq_zero fun J hj => (OpticK.brC_congr ?_ Filter.EventuallyEq.rfl).trans
    (OpticK.brC_const_left 0 _ _)
  have p := proper_mid (mem_filter.mp hj).2
  have away : NearZ x ((s.y.patch s.hue)ᶜ ×ˢ Set.univ) := hz.prod .univ
  exact Filter.eventually_of_mem ((h.near hx).inter away) fun _ hy =>
    (h.H J).away h p σ hy.1 hy.2.1 θ

end Ready

abbrev lane (p : s.podium) := p.strip s.post s.g s.ink
abbrev dress (p : s.podium) := p.reel.wave s.g

/-- Light through an aperture; established by peeling the slot. -/
def Clean (p : s.podium) : Prop :=
  ∀ {d u}, s.Lens p d u → ∀ {t}, t ∈ Tape.window s.y.b →
    ∀ {I}, Solo.Proper I → ∀ {f}, s.Light I f →
      Hol (fun z => f p.σ (s.angle p t, p.plate.launch z) / s.dress p t I z.1) (d.inset u)

/-- Metric response read through an aperture. -/
def Flash (p : s.podium) (Y : K → Mount.Track n) : Prop :=
  ∀ {d u}, s.Lens p d u → ∀ I t, ∀ z ∈ d.inset u,
    p.plate.scale * s.lot.gleam I p.σ (s.angle p t, p.plate.launch z) =
      Pole.quad (((s.lane p Y).line t).up I z.1) z.2

variable {s} (h : s.Ready)

variable [ButterflyTheory] [Axis.Theory] [GenericTheory] [HullTheory] [FourierTheory]
variable [Cal.ZoomTheory] [Solo.FolioTheory] [BoilerTheory] [RawTheory] [IntegrationTheory]

variable [ArcTheory]

include h

theorem Ready.viewed (ma : s.frame.Master) (p : s.podium) (Y) (tau : s.y.b.tau ≠ 0)
    (clean : s.Clean p) (flash : s.Flash p Y) :
    s.Viewed p s.g s.ink Y s.lot.invoice := by
  intro full d u l
  have core : (d.z, u) ∈ d.inset u :=
    ⟨fun i => by rw [sub_self]; exact .zero, fun i => by rw [sub_self]; exact .zero⟩
  let x := p.phase d u
  have hx : x ∈ s.Ω := l.Ω core
  have a := h.single ma p.σ hx
  refine ⟨fun t => p.plate.scale • s.spot p.σ (s.angle p t, x), ?_, ?_, ?_⟩
  · exact (LiftsOn.const _).mul
      (((s.angle_lifts p).post a.lifts).mono (Set.subset_univ _))
  · rw [h.ray p.σ hx, Clock.mean, a.avg p tau, Solo.Lane.avg, integralZ_csmul, smul_eq_mul,
      KC.smul_def, mul_left_comm]
    rfl
  · intro t ht
    let θ := s.angle p t
    refine ⟨s.raw p.σ θ, ?_, ?_⟩
    · exact
        { plate := l.plate
          kinetic := fun _ hz => (h.H _).hol ma p.σ θ (l.Ω hz)
          gen := fun _ _ hz => (h.generator ..).hol ma p.σ θ (l.Ω hz)
          hol := fun i _ => clean l ht (proper_mid i) (h.generator ..)
          bounded := fun {I ℓ} _ _ => by
            obtain ⟨b, v⟩ := (h.generator I ℓ).bound ma
            refine ⟨b-0, fun z hz => (v p.σ (θ, _) (l.Ω hz)).div ?_⟩
            change Low 0 (p.reel.wave s.g t I z.1)
            rw [Reel.wave_sum]; exact (ExactPrice.phase _).low
          equation := fun i _ hz => h.optical ma i _ _ _ (l.Ω hz) (l.χ hz)
          ties := fun {I _} i hz => by
            have e := flash l I t _ hz
            rw [h.lot.gleam_below i] at e
            simp only [Pi.one_apply, prod_const_one, one_mul]
            exact e }
    · dsimp only
      rw [s.spot_gain full, smul_eq_mul, mul_add]
      exact congrArg (· + _) (flash l univ t _ core)

end Studio

end

/-!
## Splitting off the mask clock

We use the Yard slicing projector and its Fourier formula (via `Split`).
-/

section

open Head Lyre

variable [Request] [Design] [Forecast] [E.Size]
variable {m : Menu} {n : ℕ}

namespace Studio

open Yard

variable (s : Studio m n)
def part (k : Mode m K) (f : Mode m K → KC) (θ : Mode m K) :=
  fourierCoeffZ (fun x => f (θ + trim s.hue x)) k

structure Split : Prop where
  lifted {f} : Lifts f → ∀ k, Lifts (s.part k f)
  mode {f k l} : Lifts f → PeriodicZ f → CartInt k → CartInt l →
    fourierCoeffZ (s.part k f) l =
      if trim s.hue l = k then fourierCoeffZ f l else 0

variable {f : Mode m K → KC} {k θ : Mode m K}

lemma comb (θ) : Lifts (fun x => θ + trim s.hue x) := by
  refine (LiftsOn.const _).add (.pi (fun j => ?_))
  by_cases e : j = clock s.hue .mask
  · subst j; simp only [trim, Function.update_self]; exact .const _
  · simp only [trim, Function.update_of_ne e]; exact LiftsOn.id.apply _

lemma part_per (p : PeriodicZ f) (k) : PeriodicZ (s.part k f) := by
  intro θ n' i
  have e x := calc
    f (θ+n'+x) = f (θ+x+n') := by rw [add_right_comm]
    _ = f (θ+x) := p _ _ i
  simp [part, e]

lemma part_probe [HullTheory] [IntegrationTheory] (θ k) :
    Probe (fun f => s.part k f θ) :=
  (probe k).pull (s.comb θ)

variable [FourierTheory]

/-- If only one slice can contribute at θ, it's everything. -/
lemma peel (l : Lifts f) (p : PeriodicZ f) (ik : CartInt k)
    (off : ∀ j, CartInt j → s.part j f θ ≠ 0 → j = k) :
    f θ = s.part k f θ := by
  have u : PeriodicZ (fun x => f (θ + trim s.hue x)) := by
    intro x y i
    dsimp only
    have q : trim s.hue (x+y) = trim s.hue x + trim s.hue y := by
      funext j; by_cases e : j = clock s.hue .mask <;> simp [e, trim]
    rw [q, ← add_assoc]
    refine p _ _ ?_
    rintro ⟨j, _⟩
    change IntK (trim s.hue y j)
    by_cases e : j = clock s.hue .mask
    · rw [trim, e, Function.update_self]; exact .zero
    · rw [trim, Function.update_of_ne e]; exact i ⟨j, ()⟩
  have : (fun x => f (θ + trim s.hue x)) = fun x => waveZ k x • s.part k f θ := by
    refine fourierCoeffZ_inj ((s.comb θ).post l) u ((wave_lifts k).smul (.const _)) ?_ ?_
    · intro x y i; dsimp only; rw [periodicZ_waveZ ik _ _ i]
    · intro j ij
      rw [fourierCoeffZ_waveZ_smul _ ik ij]
      split
      next e => subst j; rfl
      next e => exact by_contra fun ne => e (off j ij ne)
  have z : trim s.hue 0 = 0 := by funext j; by_cases e : j = clock s.hue .mask <;> simp [trim, e]
  simpa [z] using congrFun this 0

lemma peel_zero (l : Lifts f) (p : PeriodicZ f)
    (off : ∀ j, CartInt j → s.part j f θ = 0) :
    f θ = 0 :=
  (s.peel l p .zero (fun j i ne => False.elim (ne (off j i)))).trans (off 0 .zero)

variable {s}

lemma Split.audible (u : s.Split) (l : Lifts f) (p : PeriodicZ f)
    (ik : CartInt k) (ne : s.part k f θ ≠ 0) :
    ∃ j, CartInt j ∧ trim s.hue j = k ∧ fourierCoeffZ f j ≠ 0 := by
  by_contra! no
  have : s.part k f = fun _ => 0 := by
    refine fourierCoeffZ_inj (u.lifted l k) (s.part_per p k) (.const 0)
      (fun _ _ _ => rfl) (fun j ij => ?_)
    rw [u.mode l p ik ij, fourierCoeffZ_zero]
    split
    · exact no j ij ‹_›
    · rfl
  exact ne (congrFun this θ)

variable {p : s.podium} {I : Finset (Fin n)} {t : K}

abbrev matchesSlot (s : Studio m n) (p : s.podium) (I) (t) :=
  s.g.Carries s.hue I (p.reel.code t)

variable [Pen.Press] [HullTheory] [IntegrationTheory]

variable (h : s.Ready) (u : s.Split) (r : p.Room s.post) (hi : Solo.Proper I)
variable (ht : t ∈ Tape.window s.y.b)
include h u r hi ht

/-- A slice audible at the slot belongs to its pitch. -/
lemma Tone.pitch {z} (a : s.Tone I p.σ (p.hit z) f) (hz : z ∈ p.s.D)
    (ik : CartInt k) (ne : s.part k f (s.angle p t) ≠ 0) :
    s.matchesSlot p I t k ∧ trim s.hue k = k := by
  obtain ⟨j, ij, e, v⟩ := u.audible a.lifts (a.per h) ik ne
  have e0 : trim s.hue k = k := by rw [← e]; simp [trim]
  have q := (a.echoes h ij v).congr (e.trans e0.symm)
  obtain ⟨g, w, m⟩ : ∃ g, s.hearth.space g ∧
      s.part k (ear p.σ (p.hit z) g) (s.angle p t) ≠ 0 := by
    by_contra! no
    exact ne (a.zero (s.part_probe ..) no)
  have sat := (h.prim w p.σ).sat s.hue (θ := s.angle p t)
    ik q.extras ⟨r.mark hz, rfl⟩ (r.watch hz) m
  exact ⟨⟨q, ((r.setup.frame hz).orbit s.g ht hi sat q.knot).1⟩, e0⟩

/-- Peel along an arc in the sleeve. Use at the angle of the slot. -/
lemma Song.peel {z : K → K4} {ψ}
    (a : s.Song I p.σ (p.hit ∘ z) ψ)
    (az : Arc z) {x} (hx : x ∈ p.s.D)
    (mz : Set.MapsTo z delta (box p.r.cost x)) :
    Arc (fun b => star (s.dress p t I (z b)) * ψ b (s.angle p t)) := by
  let θ := s.angle p t
  let c b := star (s.dress p t I (z b))
  have hz b hb := p.r.stable hx (mz (x := b) hb)
  have l b hb := (a.tone b hb).lifts
  have per b hb := (a.tone b hb).per h
  have off b hb k (ik : CartInt k) (ne : s.part k (ψ b) θ ≠ 0) :=
    (a.tone b hb).pitch h u r hi ht (hz b hb) ik ne
  by_cases pitch : ∃ k, CartInt k ∧ s.matchesSlot p I t k ∧ trim s.hue k = k
  swap
  · exact (Arc.const 0).congr (fun b hb => (mul_eq_zero_of_right _ (s.peel_zero
      (l b hb) (per b hb) (fun k ik => by_contra fun ne =>
        pitch ⟨_, ik, off b hb k ik ne⟩))).symm)
  obtain ⟨k, ik, w, e⟩ := pitch
  have eq b (hb : b ∈ delta) : ψ b θ = s.part k (ψ b) θ := by
    refine s.peel (l b hb) (per b hb) ik (fun j ij ne => ?_)
    obtain ⟨v, d⟩ := off b hb j ij ne
    exact d.symm.trans ((v.unique w).trans e)
  let φ b v := c b • s.part k (ψ b) v
  suffices ∀ v, Arc (fun b => φ b v) from
    (this θ).congr fun b hb => congrArg (c b * ·) (eq b hb).symm
  refine (arc_iff_fourierCoeffZ (f := φ)
    (fun b hb => (LiftsOn.const _).smul (u.lifted (l b hb) k))
    (fun b hb v j ij => congrArg (c b • ·) (s.part_per (per b hb) k v j ij))).mpr ?_
  intro j ij
  have m b (hb : b ∈ delta) : fourierCoeffZ (φ b) j =
      c b • (if trim s.hue j = k then fourierCoeffZ (ψ b) j else 0) := by
    rw [← u.mode (l b hb) (per b hb) ik ij]; exact fourierCoeffZ_smul ..
  by_cases j0 : trim s.hue j = k
  swap
  · exact (Arc.const 0).congr fun b hb => by rw [m b hb, ite_eq_right j0, smul_zero]
  have v := w.congr (e.trans j0.symm)
  suffices Arc (fun b => c b * fourierCoeffZ (ψ b) j) from
    this.congr fun b hb => by rw [m b hb, ite_eq_left j0]; rfl
  refine a.note (fun b => (probe j).mul (c b)) (fun g hg => ?_)
  let F := Clock.mode (fun y => g (p.σ, y)) j
  change Arc fun b => c b * F (p.hit (z b))
  by_cases ne : F = 0
  · exact (Arc.const 0).congr fun b _ => by rw [ne, Pi.zero_apply, mul_zero]
  have leg := (h.prim hg p.σ).legal ij v.echoes.extras (v.echoes.mode_ne hi) ne
  exact r.wipe hi ht leg v ((h.prim hg p.σ).breadth ⟨ij, v.echoes.extras, leg⟩) hx az mz

lemma Audio.wipe {f} (a : s.Audio I f) :
    p.r.Covers (fun z => star (s.dress p t I z) • f p.σ (s.angle p t, p.hit z)) :=
  fun _ hx z az mz => (fun i j =>
    (a.song h p.σ (p.hit ∘ z) i j).peel h u r hi ht az hx mz)

omit hi ht

lemma Ready.clean [ArcTheory] : s.Clean p := by
  intro d v l t ht I hi f a z az mz
  obtain ⟨x, hx, b⟩ := l.room
  have e := a.song h p.σ (l.Ω.comp mz) (fun c g => l.ether g az mz)
  have q := Song.peel h u r hi ht (z := fun b => (z b).1) e az.fst hx
    (fun _ hw => b (mz hw).1)
  refine q.congr (fun y _ => ?_)
  have j : star (s.dress p t I (z y).1) = (s.dress p t I (z y).1)⁻¹ :=
    eq_inv_of_mul_eq_one_left (p.reel.wave_unit ..)
  dsimp only [Function.comp_apply]
  rw [j, div_eq_inv_mul]

end Studio

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Hero
