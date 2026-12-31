module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Clip.Arcade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareWind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloAlmanac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Tabs.BinderPassportTabs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Counter.Pool

/-!
# Probe family and synchronization for the low chamber

Definitions for setting up a studio in the low chamber
(ADS dann and dstations). The air
(watched scalar coefficients of the recipe) will be set using a family
of analytic probes. Besides the usual probes for isotropic width,
we include probes `extra` through pocket poses from `Arcade`. In particular
these admit arbitrary dependence of the spectator (the sky) on the probe
parameter, so can be used to check **exact independence**.

Similarly `eye_pool` for propagating optical probes to an entire
algebra of coefficients.

`Sync`: requested synchronizations. Given data such as the era's time spacing
and axial periodicity, we specify pairs of skies with an exact match of poses
up to the isometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Clip

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc T.Glide Silo.Tabs

variable [Zoom]

/-- Rotation-and-lattice relation on skies, with the corresponding isometry. -/
def Sync (s : Spacing K) (mz : K) (a b : Sky) (i : Rotate.Iso) : Prop :=
  ∃ t z, Round s.inherited s.slow (b 2 - a 2) t ∧ IntK (mz*z/(2*K.pi)) ∧
    i = ((a.turn.trans (.az t z)).trans b.turn.symm)

/-! ## Rigidity via spikes -/

/-- An observable taking sky values as parameter, passing the arc test even when we
switch skies arbitrarily as a function of test time, must be independent of sky. -/
theorem still_of_arc [ArcTheory] {B : Type} (f : B → KC)
    (h : ∀ b : K → B, Arc (fun t => f (b t))) (a b : B) : f a = f b := by
  classical
  by_contra hne
  let q (t : K) := f (if t = 0 then a else b)
  have hq : Arc q := h _
  obtain ⟨r, hr⟩ := exists_exact (sub_ne_zero.mpr (Ne.symm hne))
  have hp : ∀ t ∈ delta, Price r (q t - q 0) := by
    intro t _
    by_cases he : t = 0
    · rw [he, sub_self]
      exact Price.zero
    simpa [q, he] using hr.price
  have ht := hq.high_sub_zero hp (mem_delta.mpr ((ExactPrice.mon _).price.high zero_lt_one))
  apply lt_irrefl r
  apply hr.high_iff.mp
  simpa [q, (mon_pos _).ne'] using ht

/-! ## Probe family -/

section

variable [Request] [Design] [Forecast] (g : Ann K) (s : Slip)

/-- Additional probes for chamber regularity. Arbitrary sky variation. -/
def extra : Weather (Fin 3) :=
  ray '' {p | ∃ u, Post g s u ∧ ∀ t ∈ delta, (p t).2 = g.pocketChart (u t)}

/-- Air of admissible geometric coefficients comprises those passing
these probes. -/
def weather (r : ℝ) : Weather (Fin 3) :=
  iso r ∪ extra g s

/-- Probe condition on a rotation family. -/
abbrev Hears (r : ℝ) (f : Sky → K4 → KC) : Prop :=
  Cue (weather g s r) (Function.uncurry f)

theorem weather_valid (r : ℝ) : Weather.Valid (weather g s r) :=
  (iso_valid r).union (rays_valid _)

variable {g s} {r : ℝ} {u : K → K4} {f : Sky → K4 → KC}

theorem extra_of {p : Probe (Fin 3)}
    (hp : p ∈ weather g s r \ iso r) : p ∈ extra g s :=
  hp.1.resolve_left hp.2

theorem post_of {p : K → State (Fin 3)}
    (hp : ray p ∈ weather g s r \ iso r) :
    ∃ u, Post g s u ∧ ∀ t ∈ delta, (p t).2 = g.pocketChart (u t) := by
  obtain ⟨q, hq, e⟩ := extra_of hp
  cases e
  exact hq

theorem Post.mem (hu : Post g s u) (r : ℝ) (a : K → Sky) :
    ray (fun t => (a t, g.pocketChart (u t))) ∈ weather g s r :=
  Or.inr ⟨_, ⟨u, hu, fun _ _ => rfl⟩, rfl⟩

theorem Hears.width (h : Hears g s r f) : UniformZ r (Function.uncurry f) :=
  h.uniform Set.subset_union_left

theorem Hears.post (h : Hears g s r f) (hu : Post g s u) (a : K → Sky) :
    Arc (fun t => f (a t) (g.pocketChart (u t))) :=
  h.ray (hu.mem _ a)

variable {x y : K} {a : K4}

theorem Post.const (ha : InRange s (a 2)) :
    Post g s (fun _ => a) where
  obs := .const _
  pose := ⟨a 2, a 3, ha, fun _ _ => alcove_center ..⟩
  ht _ _ := by rw [sub_self]; exact High.zero

theorem Hears.still [ArcTheory] (h : Hears g s r f)
    (ha : a ∈ Atrium g s) (b c : Sky) : f b a = f c a := by
  obtain ⟨q, hq, rfl⟩ := ha
  exact still_of_arc (fun b => f b (g.pocketChart q)) (h.post (.const hq)) b c

/-- Air membership gives the chamber coefficient condition. -/
theorem Hears.clear [ArcTheory] (h : Hears g s r f) (hx : InRange s x) :
    Geo.Echo.ClearTone g.pocketChart (alcove g s x y) f where
  still b c _ ha := h.still ⟨_, alcove_range hx ha, rfl⟩ b c
  hol b _ ha _ hu hd := h.post (.of_box hx ha hu hd) (fun _ => b)

/-- To achieve membership one can check the ordinary width
and test along each pose post. -/
theorem Hears.mk
    (hw : UniformZ r (Function.uncurry f))
    (hp : ∀ u, Post g s u → ∀ a : K → Sky,
      Arc (fun t => f (a t) (g.pocketChart (u t)))) :
    Hears g s r f := by
  have hi := cue_iso.mpr hw
  refine cue_union.mpr ⟨hi, ⟨hi.lifts, ?_⟩⟩
  rintro _ ⟨p, ⟨u, hu, he⟩, rfl⟩
  have h : Arc (fun t => f (p t).1 (p t).2) :=
    (hp u hu _).congr fun t ht => congrArg _ (he t ht).symm
  exact h

end

/-! ## Optical probes and their propagation

For optical width conditions we need to allow differentiation
on phase space. If the moving angular seed responds well along the
test curves (`Ray` plus glider gap condition), this property should
survive taking derivatives of the seed at fixed spectators.

To get such a conclusion, we'll slightly translate the curves by
constants. The assumptions on the start of a curve may include quite
fine price conditions; the point of the stability lemma is that sticking
to a single positive-price accuracy suffices. Here "Close" means that we
can get arbitrarily good accuracy, uniformly on the curve, by taking the
translation small enough.
-/

open Filter

section Close

variable {I : Type} {l : Filter I}

private def Close (l : Filter I) {V : Type} [Prices V] [Sub V] (u : K → V)
    (v : I → K → V) : Prop :=
  ∀ q, ∀ᶠ i in l, ∀ t ∈ delta, High q (v i t - u t)

variable {V W : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
  [AddCommGroup W] [Module K W] [Prices W] [Arcs W] [Cart W] {u : K → V}
  {v : I → K → V} {p q : ℝ}

private theorem Close.maps {a} (h : Close l u v) (hu : Set.MapsTo u delta (disc p a)) :
    ∀ᶠ i in l, Set.MapsTo (v i) delta (disc p a) := by
  filter_upwards [h p] with i hi t ht
  exact (hi t ht).sub_trans (hu ht)

private theorem Close.comp [ArcTheory] {f : V → W} {a}
    (h : Close l u v) (hu : Set.MapsTo u delta (disc q a))
    (hf : Hol f (disc p a)) (lt : p < q)
    {z : K → W} (e : ∀ t ∈ delta, f (u t) = z t) :
    Close l z (fun i t => f (v i t)) := by
  obtain ⟨b, hb⟩ := hf.exists_price lt
  intro r
  filter_upwards [h (r-b+q), h.maps hu] with i hi hi' t ht
  rw [← e t ht]
  convert (hf.mono (disc_anti lt.le)).high_sub_disc (fun y hy => hb y (High.price hy))
    (hi' ht) (hu ht) (hi t ht) using 1
  ring

private theorem Close.high (h : Close l u v) (hu : ∀ t ∈ delta, High p (u t - u 0)) :
    ∀ᶠ i in l, ∀ t ∈ delta, High p (v i t - v i 0) := by
  filter_upwards [h p] with i hi t ht
  exact (hi t ht).sub_trans ((hu t ht).sub_trans (hi 0 zero_mem_delta).sub_symm)

private theorem Close.exact (h : Close l u v) (hu : ∀ t ∈ delta, ExactPrice p (u t)) :
    ∀ᶠ i in l, ∀ t ∈ delta, ExactPrice p (v i t) := by
  filter_upwards [h p] with i hi t ht
  simpa using (hu t ht).add (hi t ht)

private theorem Close.price (h : Close l u v) (hu : ∀ t ∈ delta, Price p (u t)) :
    ∀ᶠ i in l, ∀ t ∈ delta, Price p (v i t) := by
  filter_upwards [h p] with i hi t ht
  simpa using (hu t ht).add (hi t ht).price

end Close

variable [Request] [Design] [Forecast] {g : Ann K} {s : Slip}
variable {x : K} {e : ℝ} {u p : K → K4}

section

variable {I : Type} {l : Filter I} {u' p' : I → K → K4}

private theorem Ray.stable (h : Ray s x e u p) (hu : Close l u u') (hp : Close l p p') :
    ∀ᶠ i in l, Arc (u' i) → Arc (p' i) → Ray s x e (u' i) (p' i) := by
  filter_upwards [hu.high h.ht, hp.high h.hp, hp.exact h.pe, hu (X s x + ζ s),
    hu (span s + ζ s)] with i ht hm pe hx hy au ap
  refine ⟨au, ap, h.depth, ht, ?_, ?_, pe, hm⟩
  · exact fun t dt => High.sub_trans ((hx t dt).apply _) (h.hx t dt)
  · intro t dt
    exact High.sub_trans ((hy t dt).apply _) <| (h.hy t dt).sub_trans
      (High.sub_symm ((hy 0 zero_mem_delta).apply _))

private theorem AGap.stable (h : AGap g s x e u p)
    (hu : Close l u u') (hp : Close l p p')
    (hd : Close l (fun t => defect g (u t) (p t)) (fun i t => defect g (u' i t) (p' i t)))
    (hk : Close l (fun t => p t ⬝ᵥ kc g (u t)) (fun i t => p' i t ⬝ᵥ kc g (u' i t))) :
    ∀ᶠ i in l, AGap g s x e (u' i) (p' i) := by
  rcases h with hv | ⟨hv, ha | ⟨r, hr, ha⟩⟩
  · filter_upwards [hu.high (fun t ht => (hv t ht).1), hp.high (fun t ht => (hv t ht).2)]
      with i h1 h2
    exact Or.inl fun t ht => ⟨h1 t ht, h2 t ht⟩
  · filter_upwards [hd.price hv, hk.price ha] with i h1 h2
    exact Or.inr ⟨h1, Or.inl h2⟩
  · filter_upwards [hd.price hv, hk.exact ha] with i h1 h2
    exact Or.inr ⟨h1, Or.inr ⟨r, hr, h2⟩⟩

end

/-- Room for the chart and metric at a chamber pose.
The discs leave room to move the entire ray. -/
structure Console (g : Ann K) (s : Slip) (a : K4) (back : K4 → K4) : Prop where
  hol : Hol g.pocketChart (disc (4 * pit s) a)
  maps : Set.MapsTo g.pocketChart (disc (4 * pit s) a) (disc (2 * pit s) (g.pocketChart a))
  out : Set.LeftInvOn back g.pocketChart (disc (4 * pit s) a)
  center : Set.LeftInvOn g.pocketChart back (disc (pit s) (g.pocketChart a))
  inv : Hol back (disc (pit s) (g.pocketChart a))
  metric : Hol (fun y => (g.gCart (g.pocketChart (back y)))⁻¹)
    (disc (pit s) (g.pocketChart a))
  vel : Hol (kc g ∘ back) (disc (pit s) (g.pocketChart a))

def Benches (g : Ann K) (s : Slip) : Prop :=
  ∀ a : K4, InRange s (a 2) → ∃ back, Console g s a back

local notation "P4" => K4 × K4

/- To handle arbitrary momentum magnitudes using only one holomorphic
disc in phase space, normalize the momenta. -/

section
omit [Request] [Design] [Forecast]

private def normed (e : ℝ) (z : P4) : P4 := (z.1, mon (-e) • z.2)

private theorem normed_close (e : ℝ) (z : K → P4) :
    Close (nhdsZ 0) (normed e ∘ z) (fun h t => normed e (z t + h)) := by
  intro q
  filter_upwards [disc_mem_nhdsZ q, disc_mem_nhdsZ (e + q)] with h h1 h2 t _
  have hf : High q h.1 := by simpa using High.fst h1
  have hs : High q (mon (-e) • h.2) := by
    simpa using (ExactPrice.mon (-e)).price.smul_high (High.snd h2)
  simpa [normed, smul_add] using hf.pair hs

private theorem hol_dot {f g : P4 → K4} {S} (hf : Hol f S) (hg : Hol g S) :
    Hol (fun z => f z ⬝ᵥ g z) S :=
  Hol.sum fun i _ => (hf.apply i).mul (hg.apply i)

private theorem hol_vec {m : P4 → Matrix (Fin 4) (Fin 4) K} {f : P4 → K4} {S}
    (hm : Hol m S) (hf : Hol f S) : Hol (fun z => (m z).mulVec (f z)) S :=
  hol_pi_iff.mpr fun i => hol_dot (hm.apply i) hf

end

variable [ArcTheory]

/-- Slightly translating an optical probe by a constant displacement in
phase space gives another legal probe. -/
theorem Console.slide {back} (h : Console g s (u 0) back) (hp : 0 < pit s)
    (hr : Ray s x e u p) (hg : AGap g s x e u p) :
    ∀ᶠ m : P4 in nhdsZ 0, ∃ v r, Ray s x e v r ∧ AGap g s x e v r ∧
      ∀ t ∈ delta, (g.pocketChart (u t), p t) + m = (g.pocketChart (v t), r t) := by
  have lt : pit s < 2 * pit s := by linarith
  let z : K → P4 := fun t => (g.pocketChart (u t), p t)
  let z₀ := normed e (z 0)
  let Z (m : P4) (t : K) := normed e (z t + m)
  have closed : Close (nhdsZ 0) (normed e ∘ z) Z := normed_close e z
  have big : Set.MapsTo (normed e ∘ z) delta (disc (2 * pit s) z₀) := by
    intro t ht
    have high : High (4 * pit s) (mon (-e) • p t - mon (-e) • p 0) := by
      rw [← smul_sub]
      simpa using (ExactPrice.mon (-e)).price.smul_high (hr.hp t ht)
    exact High.pair (h.maps (hr.ht t ht)) (high.mono (by linarith))
  have holz : Arc z := (h.hol.arc hr.obs (fun _ => hr.ht _)).pair hr.mom
  have hZ (m) : Arc (Z m) :=
    let k := holz.add (Arc.const m)
    k.fst.pair ((Arc.const _).smul k.snd)
  -- Work on the larger disc, to get uniform control.
  let D := disc (pit s) z₀
  have proj : Set.MapsTo Prod.fst D (disc (pit s) (g.pocketChart (u 0))) :=
    fun _ => High.fst
  let V : P4 → K4 := fun y => back y.1
  let R : P4 → K4 := fun y => (mon (-e))⁻¹ • y.2
  have hv : Hol V D := h.inv.comp Hol.id.fst proj
  have hR : Hol R D := (Hol.const _).smul Hol.id.snd
  have hk : Hol (fun y => R y ⬝ᵥ kc g (V y)) D :=
    hol_dot hR (h.vel.comp Hol.id.fst proj)
  have hd : Hol (fun y => defect g (V y) (R y)) D :=
    hol_dot hR (hol_vec (h.metric.comp Hol.id.fst proj) hR)
  have idR (y : P4) : R (normed e y) = y.2 := inv_smul_smul₀ (mon_pos _).ne' _
  have ev : ∀ t ∈ delta, V ((normed e ∘ z) t) = u t := fun _ ht => h.out (hr.ht _ ht)
  have er : ∀ t ∈ delta, R ((normed e ∘ z) t) = p t := fun _ _ => idR _
  have cv := closed.comp big hv lt ev
  have cr := closed.comp big hR lt er
  -- The two glider tests (pairing and defect) are also holomorphic
  -- on D; no uniform price estimates in terms of pit are needed here.
  have good := hg.stable cv cr
    (closed.comp big hd lt fun _ ht => by rw [ev _ ht, er _ ht])
    (closed.comp big hk lt fun _ ht => by rw [ev _ ht, er _ ht])
  filter_upwards [closed.maps big, hr.stable cv cr, good] with m pose ready gap
  have hm := pose.mono_right (disc_anti lt.le)
  exact ⟨_, _, ready (hv.arc (hZ _) hm) (hR.arc (hZ _) hm), gap,
    fun _ ht => Prod.ext (h.center (proj (hm ht))).symm (idR _).symm⟩

variable {B : Type}

/-- To satisfy the chamber optics condition it suffices to take
a pool of seed coefficients which pass the probes. -/
theorem eye_pool {S : Set (B → OH)} (hb : Benches g s) (hp : 0 < pit s)
    (hol : ∀ f ∈ S, ∀ a y, HolAt (f a) y)
    (test : ∀ f ∈ S, ∀ {x e u p}, Ray s x e u p → AGap g s x e u p →
      ∀ a : K → B, Arc (fun t => f (a t) (g.pocketChart (u t), p t))) :
    Eye g s {f | Counter.Pool S f} := by
  have key {f} (hf : Counter.Pool S f) {x e u p}
      (hr : Ray s x e u p) (hg : AGap g s x e u p) (a : K → B) :
      Arc (fun t => f (a t) (g.pocketChart (u t), p t)) := by
    apply hf.arc (z := fun t => (g.pocketChart (u t), p t)) hr.mom hol
    obtain ⟨_, hc⟩ := hb (u 0) (hr.depth.perturb ((hr.hx 0 zero_mem_delta).mono <|
      hr.depth.le_X.trans (le_add_of_nonneg_right (ζ_pos s).le)))
    intro q hq
    filter_upwards [hc.slide hp hr hg] with m hm
    obtain ⟨v, r, hr', hg', eq⟩ := hm
    exact (test q hq hr' hg' a).congr fun t ht => congrArg _ (eq t ht).symm
  refine ⟨fun hf => key hf, ?_⟩
  rintro f _ p hf ⟨u, hu, rfl⟩ hn
  obtain ⟨e, he⟩ := exists_exact hn
  have hr : Ray s (u 2) e (fun _ => u) (fun _ => p) := by
    refine ⟨.const _, .const _, hu, ?_, ?_, ?_, fun _ _ => he, ?_⟩ <;>
      intro _ _ <;> rw [sub_self] <;> exact High.zero
  apply still_of_arc (fun a => f a (g.pocketChart u, p)) (key hf hr (Or.inl ?_))
  intro _ _
  rw [sub_self, sub_self]
  exact ⟨High.zero, High.zero⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Clip
