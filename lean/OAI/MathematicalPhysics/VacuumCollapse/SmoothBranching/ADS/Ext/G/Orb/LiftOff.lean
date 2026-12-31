module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRSiloWardenLowTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Orb.Swing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorRotor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Aurora.GeoAurora

/-!
# Preparing the stationary normalization

Analytic estimates on shifted phase space and through the logarithmic
layer of the polar metric. We test the two sharpened derivatives using
paths (`Swing`). Latitude oscillations will be rotated; the alignment
condition in `Sway` keeps all these rotations within the regime of our
estimates. Key calculus rules are in `Air`. Uniform estimates on a
region are called `Keen`.

`Tank` handles directly composing a path with the polar metric
(freeze time and longitude). `Spot` and `Depth` specify the price of
the distance scale; admissible paths stay at the arc width, while
the sharpened derivatives take account of this distance scale.
`via_here` applies this to the radial centering of the photon band.

Includes lemmas treating the null root for nearby metrics, notably
the exact `cross` and `velocity`. `Coat` estimates pairs of a metric
and a momentum along a path.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Orb

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Rule
section

open ZoomCalc Set
open scoped FastAdd

section
variable [Zoom]

/- Instance shortcuts for the most-used shapes. -/

namespace Rapid

local macro "install " T:term : command => `(
  section
    @[reducible] scoped instance (priority := 1200) : AddCommGroup $T := inferInstance
    @[reducible] scoped instance (priority := 1200) : Module K $T := inferInstance
    @[reducible] scoped instance (priority := 1200) : Prices $T := inferInstance
    @[reducible] scoped instance (priority := 1200) : Arcs $T := inferInstance
    @[reducible] scoped instance (priority := 1200) : Cart $T := inferInstance
  end)

install K

variable (n : ℕ)

install (Fin n → K)
install ((Fin 3 → K) × (Fin 3 → K))
install (TS K)
install (KMat n n)

end Rapid

open scoped Rapid

variable [ArcTheory] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

variable {k : Tempo} {p q r : ℝ} {x y : K → A} {F : A → B}

/-- A swing estimate on all small perturbations of a path. -/
structure Air (r : ℝ) (k : Tempo) (p : ℝ) (x : K → A) (F : A → B) : Prop where
  hol : ∀ i ∈ delta, Hol F (disc r (x i))
  test {y : K → A} : Swing k r (fun i => y i - x i) → High r
    (y 0 - x 0) → Swing k p (fun i => F (y i))

namespace Air

omit [ArcTheory] [Cart B] in
theorem self (h : Air r k p x F) : Swing k p (fun i => F (x i)) := h.test
    (by simpa only [sub_self] using (Swing.zero (k := k) (p := r) (A := A)))
      (by rw [sub_self]; exact .zero)

omit [Cart B] in
theorem via_line (h : Air r k p x F) (d : Swing k r y) :
    Swing.Family k p (fun i t => F (x i + t • y i)) := by
  refine ⟨fun t ht => h.test ?_ ?_, fun i hi => (h.hol i hi).line (d.bound i hi)⟩
  · simp only [add_sub_cancel_left]; swing [d, mem_delta.mp ht|>.price]
  · rw [add_sub_cancel_left]; zprice [ht, d.front]

theorem dif (h : Air r k p x F) (d : Swing k q y) :
    Swing k (p + q - r) (fun i => difZ F (x i) (y i)) := by
  let u := mon (q - r)
  have e := h.via_line (y := fun i => u⁻¹ • y i) (by unfold u; swing [d])
  have a := e.dif
  suffices Swing k (p + q - r) (fun i => u • d1 (fun t => F (x i + t • (u⁻¹ • y i)))) by
    apply this.congr; intro i hi
    simp only [d1, difZ_line]
    rw [((h.hol i hi).at_disc mem_disc_self).difZ_dir_smul, smul_inv_smul₀ (by unfold u; zprice [])]
  exact (a.scale _).mono (by price [])

theorem taylor (h : Air r k p x F) (d : Swing k q (fun i => y i - x i)) (e : r < q) :
    Swing k (p + 2 * (q - r)) (fun i => F (y i) - F (x i) - difZ F (x i) (y i - x i)) := by
  let u := mon (q - r)
  have un : u ≠ 0 := by unfold u; zprice []
  have g := h.via_line (y := fun i => u⁻¹ • (y i - x i)) (by unfold u; swing [d])
  refine (g.taylor (t := u) (by unfold u; zprice [e]) (by unfold u; zprice [])).congr ?_
  intro i hi
  simp only [smul_inv_smul₀ un, add_sub_cancel, zero_smul, add_zero, d1, difZ_line]
  rw [((h.hol i hi).at_disc mem_disc_self).difZ_dir_smul, smul_inv_smul₀ un]

theorem diff (h : Air r k p x F) (d : Swing k q (fun i => y i - x i)) (e : r < q) :
    Swing k (p + q - r) (fun i => F (y i) - F (x i)) := by
  simpa only [sub_add_cancel] using
    ((h.taylor d e).mono (q := p + q - r) (by price [e])).add (h.dif d)

/-- Get the estimate from fixed disc width and the same cost of path movement. -/
theorem of_disc (m : Swing k r (fun i => x i - x 0)) (a : Hol F (disc r (x 0)))
    (b : ∀ z ∈ disc r (x 0), Price p (F z)) : Air r k p x F := by
  have g : ∀ i ∈ delta, x i ∈ disc r (x 0) := by
    intro i hi; simpa[mem_disc] using m.moves i hi
  refine ⟨fun _ hi => a.mono (disc_subset (g _ hi)), ?_⟩
  intro y u e
  have n : Swing k r (fun i => y i - x 0) := by simpa using u.add m
  have l : MapsTo (fun z => z + x 0) (disc r (y 0 - x 0)) (disc r (x 0)) := fun _ hz => by
    rw [mem_disc, add_sub_cancel_right]; zprice [e, hz]
  simpa only [sub_add_cancel] using n.bind (a.comp (Hol.id.add (.const _)) l)
    (fun _ hz => b _ (l hz))

end Air

/-- Path of a given tempo, also staying within the requested width. -/
structure Ride (w : ℝ) (k : Tempo) (x : K → A) : Prop where
  diff : Swing k 0 (fun i => x i - x 0)
  moves : MapsTo x delta (disc w (x 0))

variable {w : ℝ}

namespace Ride

omit [ArcTheory] in
theorem arc (h : Ride w k x) : Arc x := by simpa using h.diff.arc.add (.const (x 0))

theorem zero (h : Ride w k x) : MapsTo x delta (disc 0 (x 0)) := by
  intro i hi; simpa [mem_disc] using h.diff.moves i hi

theorem air (h : Ride w k x) (a : Hol F (disc 0 (x 0)))
    (b : ∀ z ∈ disc 0 (x 0), Price p (F z)) : Air 0 k p x F :=
  Air.of_disc h.diff a b

theorem follow (h : Ride w k x) (a : Hol F (disc 0 (x 0)))
    (b : ∀ z ∈ disc 0 (x 0), Price 0 (F z - F (x 0))) : Ride w k (fun i => F (x i)) := by
  have p := a.sub (.const (F (x 0)))
  refine ⟨(h.air p b).self, fun i hi => ?_⟩
  simpa [mem_disc] using p.high_sub_disc b (h.zero hi) mem_disc_self (h.moves hi)

section
variable {A' B' : Type} [Reps A A'] [Reps B B'] {M : Mesh A}

theorem light (h : Ride w k x) (a : Tor.Light M.pad 0 F) (m : M.Cozy)
    (c : M.cost = 0) (e : x 0 ∈ M.s) :
    Ride w k (fun i => F (x i)) := by
  have d := m.disc e
  rw [c] at d
  refine h.follow (fun _ hg ht => a.arc (m.path e hg (fun _ t => d (ht t)))) ?_
  intro z hz
  obtain ⟨q, p, b⟩ := mem_disc.mp hz
  let g (i : K) := x 0 + i • ((mon q)⁻¹ • (z - x 0))
  have t : M.pad.Path g := m.path e ((Arc.const _).add (.smul .id (.const _)))
    (fun i hi => d (add_mem_disc (by zprice [hi, b])))
  have u := (a.change t (show mon q ∈ delta by zprice [p])).price
  simpa [g, smul_inv_smul₀ (show mon q ≠ 0 by zprice [])] using u

theorem fringe (h : Ride w k x) (a : Fringe M.pad p F) (m : M.Cozy)
    (c : M.cost = 0) (e : x 0 ∈ M.s) :
    Air 0 k p x F := by
  have d := m.disc e
  have g := a.hol_disc m e
  rw [c] at d g
  exact h.air g (fun _ hz => a.price (m.sub e (d hz)))
end

theorem rest (hw : 0 ≤ w) (a : Arc x) (m : MapsTo x delta (disc w (x 0))) : Ride w 0 x :=
  ⟨Swing.rest (a.sub (.const _)) (fun _ hi => ((mem_disc.mp (m hi)).mono hw).price), m⟩

theorem adjust (h : Ride w k x) (hw : 0 ≤ w) (d : Swing k w (fun i => y i - x i)) : Ride w k y := by
  have f := d.sub (.const d.front)
  have g (i) : y i - y 0 = (y i - x i - (y 0 - x 0)) + (x i - x 0) := by abel
  refine ⟨((f.mono hw).add h.diff).congr (fun i _ => (g i).symm), fun i hi => ?_⟩
  rw [mem_disc, g i]; exact (d.moves i hi).add (h.moves hi)

theorem pair {y : K → B} (h : Ride w k x) (d : Ride w k y) : Ride w k (fun i => (x i, y i)) :=
  ⟨h.diff.pair d.diff, fun _ hi => (mem_disc.mp (h.moves hi)).pair (d.moves hi)⟩

omit [ArcTheory] in
theorem const (z : A) : Ride w k (fun _ => z) :=
  ⟨by simp only [sub_self]; exact .zero, fun _ _ => mem_disc_self⟩

end Ride

@[swing_rule]
theorem Swing.arctan [ElemTheory] {x : K → K} (a : Swing k p x) (h : 0 ≤ p) :
    Swing k p (fun i => K.arctan (x i)) :=
  a.bind (hol_arctan_width (.inl h))
    (fun _ ht => (show Price p _ from by zprice [a.front, ht]).of_abs_le (K.abs_arctan_le_abs _))

@[swing_rule]
theorem Swing.vec3 {z : K → A} (a : Swing k p x) (b : Swing k q y) (c : Swing k r z) :
    Swing k (min p (min q r)) (fun i => vec3 (x i) (y i) (z i)) := by
  apply Swing.pi
  intro j
  fin_cases j
  · exact a.mono (by price [])
  · exact b.mono (by price [])
  · exact c.mono (by price [])

@[swing_rule]
theorem Swing.vec4 {z v : K → A} (a : Swing k p x) (b : Swing k q y)
    (c : Swing k r z) (d : Swing k w v) :
    Swing k (min p (min q (min r w))) (fun i => vec4 (x i) (y i) (z i) (v i)) := by
  apply Swing.pi
  intro j
  fin_cases j
  · exact a.mono (by price [])
  · exact b.mono (by price [])
  · exact c.mono (by price [])
  · exact d.mono (by price [])

@[swing_rule]
theorem Swing.ofTS {t a b c d e f : K → K} {u v w m : ℝ}
    (h : Swing k m t) (A : Swing k p a) (B : Swing k q b) (C : Swing k r c)
    (D : Swing k u d) (E : Swing k v e) (F : Swing k w f) :
    Swing k (min m (min (min p (min q r)) (min u (min v w))))
      (fun i => TS.of (t i) (a i) (b i) (c i) (d i) (e i) (f i)) :=
  h.pairₘ ((A.vec3 B C).pairₘ (D.vec3 E F))

end
open scoped Rapid

/-! ## Paths on the photon band -/

namespace Slots

scoped notation:max "lat " x:max => (x).2.1 2
scoped notation:max "radial " x:max => (x).2.1 1
scoped notation:max "lon " x:max => (x).2.1 0
scoped notation:max "pφ " x:max => (x).2.2 0
scoped notation:max "pr₁ " x:max => (x).2.2 1
scoped notation:max "py " x:max => (x).2.2 2

end Slots

open scoped Slots
variable [Request] [Design] [Block]

abbrev W := Aurora.width

abbrev S := T.sVal

abbrev H := T.hVal

abbrev spin := T.sZ

/-- Through the path, the amplitude pair has aligned motion: linear
forms in (u,v) small at the starting point remain small, with swing
estimates. We cap the requirement at the price of spin. -/
structure Sway (k : Tempo) (x : K → TS K) : Prop where
  ride : Ride W k x
  crown : (x 0).Crown
  radial_shift : Swing k S (fun i => radial (x i) - 3)
  normal : Swing k S (fun i => pr₁ (x i))
  align {a b : K} {p : ℝ} : Price 0 a → Price 0 b → p ≤ S → Price p
    (a * (x 0).u + b * (x 0).v) → Swing k p (fun i => a * (x i).u + b * (x i).v)

variable {k : Tempo} {x y : K → TS K}

namespace Sway
open Tor TS

theorem const {z : TS K} (c : z.Crown) (p : Price S (radial z - 3)) (q : Price S (pr₁ z)) :
    Sway k (fun _ => z) :=
  ⟨.const _, c, .const p, .const q, fun _ _ _ h => .const h⟩

variable [ArcTheory]

theorem throughout (h : Sway k x) : ∀ i ∈ delta, (x i).Crown :=
  fun _ h' => h.crown.near (h.ride.zero h')

theorem glare {A A' : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A A']
    {p : ℝ} {F : TS K → A}
    (h : Sway k x) (a : Fringe daylight.pad p F) : Air 0 k p x F :=
  h.ride.fringe a cozy_daylight rfl h.crown

theorem foot (h : Sway k x) : Sway k (fun i => (x i).foot) := by
  refine ⟨h.ride.light Light.id.foot cozy_daylight rfl h.crown, h.crown.foot,
  ?_, Swing.zero, h.align⟩
  change Swing k S (fun _ => 3 - (3 : K))
  simp only [sub_self]; exact Swing.zero

variable [ElemTheory]

theorem adjust (h : Sway k x) (d : Swing k W (fun i => y i - x i)) : Sway k y := by
  refine ⟨h.ride.adjust (by price []) d, h.crown.near (by zprice [d.front]), ?_, ?_, ?_⟩
  · exact (( (d.snd.fst.apply 1).mono (by price [])).add h.radial_shift).congr
      (fun i _ => sub_add_sub_cancel _ _ _)
  · exact (((d.snd.snd.apply 1).mono (by price [])).add h.normal).congr
      (fun i _ => sub_add_cancel _ _)
  · intro a b p A B l e
    have s : Swing k p (fun i => a * (y i).u + b * (y i).v - (a * (x i).u + b * (x i).v)) := by
      have t : Swing k p (fun i => a * ((y i).u - (x i).u) + b * ((y i).v - (x i).v)) := by
        swing [(h.glare sky_daylight.u.fringe).diff d (by price []),
          (h.glare sky_daylight.v.fringe).diff d (by price []), A, B, l]
      exact t.congr (by intro i _; dsimp; ring)
    exact (s.add (h.align A B l (by zprice [s.front, e]))).congr (fun _ _ => sub_add_cancel _ _)

theorem rotor (h : Sway k x) (j l : K) : Sway k (fun i => (x i).rotor j l) := by
  refine ⟨h.ride.light
    (Light.id.rotor sky_daylight (.const j) (.const l)) cozy_daylight rfl h.crown,
  h.crown.crown_rotor j l, h.radial_shift, h.normal, ?_⟩
  intro a b p ha hb ps f
  let c := a * K.cos j - b * K.sin j
  let d := a * K.sin j + b * K.cos j
  have e : EqOn (fun i => c * (x i).u + d * (x i).v)
    (fun i => a * ((x i).rotor j l).u + b * ((x i).rotor j l).v) delta := by
    intro i hi; have g := (h.throughout i hi).aim_rotor j l
    dsimp only; rw [g.u, g.v]; unfold c d rx ry; ring
  exact (h.align (a := c) (b := d) (by unfold c; zprice [ha, hb]) (by unfold d; zprice [ha, hb]) ps
    (Eq.mpr (congrArg _ (e zero_mem_delta)) f)).congr e

theorem rest (c : (x 0).Crown) (p : Price S (radial (x 0) - 3)) (q : Price S (pr₁ (x 0)))
    (a : Arc x) (m : MapsTo x delta (disc W (x 0))) : Sway 0 x :=
  (const c p q).adjust (.rest (a.sub (.const _)) (fun _ hi => (mem_disc.mp (m hi)).price))

theorem angle (h : Sway k x) {p : ℝ} (a : 0 ≤ p) (b : p ≤ S) (e : Price p (x 0).u) :
    Swing k p (fun i => lat (x i)) := by
  have m : Swing k p (fun i => (x i).u) := by
    simpa using h.align Price.one Price.zero b (by simpa using e)
  have j : Swing k p (fun i => K.arctan ((x i).u / K.cos (lat (x i)))) := by
    swing [m, (h.glare sky_daylight.cos.fringe).self, h.crown.cos_low, a]
  exact j.congr (fun i hi => K.arctan_tan (h.throughout i hi).lat)

end Sway

/-! ## Estimates on thick regions -/

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Here the functions can be either on target coordinates or on
mixed coordinates with the radial centering shift understood.
`false` tests only tempo zero (baseline arc regularity/price);
`true` also tracks two derivatives. The region is for the
base point; all paths move within the width. -/
def Keen (D : Set (TS K)) (sharp : Bool) (p : ℝ) (F : TS K → A) : Prop :=
  ∀ ⦃k : Tempo⦄, (k = 0 ∨ sharp) → ∀ ⦃x : K → TS K⦄,
    x 0 ∈ D → Sway k x → Swing k p (fun i => F (x i))

structure Region (D : Set (TS K)) : Prop where
  crown : ∀ z ∈ D, z.Crown
  rad : ∀ z ∈ D, Price S (radial z - 3)
  normal : ∀ z ∈ D, Price S (pr₁ z)
  thick : ∀ z ∈ D, disc W z ⊆ D

variable {D : Set (TS K)}

theorem Region.along (r : Region D) (e : x 0 ∈ D) (a : Sway k x) :
    MapsTo x delta D := fun _ i => r.thick _ e (a.ride.moves i)

namespace Keen
variable {p q : ℝ} {f g : TS K → A} {b : Bool}

omit [Cart A] in
theorem mono (h : Keen D b p f) (e : q ≤ p) : Keen D b q f := fun _ t _ m a => (h t m a).mono e

omit [Cart A] in
theorem price (h : Keen D b p f) (r : Region D) {z : TS K} (m : z ∈ D) : Price p (f z) :=
  (h (.inl rfl) (x := fun _ => z) m (.const (r.crown _ m) (r.rad _ m) (r.normal _ m))).front

variable [ArcTheory] [ElemTheory]

section

omit [Cart A]

theorem hol (h : Keen D b p f) (r : Region D) {z : TS K} (m : z ∈ D) : Hol f (disc W z) := by
  intro g a e
  have t := e zero_mem_delta
  have v := r.thick _ m t
  exact (h (.inl rfl) v (.rest (r.crown _ v) (r.rad _ v) (r.normal _ v) a (by rwa[disc_eq t]))).arc

theorem air (h : Keen D b p f) (r : Region D) (t : k = 0 ∨ b = true)
    (m : x 0 ∈ D) (a : Sway k x) : Air W k p x f :=
  ⟨fun _ i => h.hol r (r.along m a i), fun d c => h t (r.thick _ m c) (a.adjust d)⟩

variable {A' : Type} [Reps A A']

theorem fringe (h : Keen D b p f) (r : Region D) (l : LiftsOn f D) :
    Fringe (Mesh.disc W D).pad p f :=
  ⟨l, h.price r, fun u => h.hol r (u.maps zero_mem_delta) u.plot.1 u.plot.2⟩

end
variable {A' : Type} [Reps A A']

omit [ElemTheory] in
theorem mild (h : Fringe (Mesh.disc W D).pad p f) (r : Region D) : Keen D false p f := by
  rintro _ (rfl | q) x m a
  · exact .rest (h.arc ⟨⟨a.ride.arc, a.ride.moves⟩, r.along m a⟩)
      (fun _ i => h.price (r.along m a i))
  · cases q

end Keen

namespace Air
variable [ArcTheory] {f : TS K → K} {p r : ℝ}

theorem grad (h : Air r k p x f) : Swing k (p - r) (fun i => gradTS f (x i)) := by
  have e (v : TS K) (a : Price 0 v) : Swing k (p - r) (fun i => difZ f (x i) v) :=
    (h.dif (.const a)).mono (by price [])
  refine Swing.pair (e _ (by zprice [])) (.pair (.pi (fun j => e _ ?_)) (.pi (fun j => e _ ?_)))
  all_goals
    have g : Price 0 (Pi.single j (1 : K) : Fin 3 → K) := price_pi_iff.mpr
      (fun i => by simp only [Pi.single_apply]; split; exact .one; exact .zero)
    zprice [g]

end Air

/-! ## Logarithmic stationary metric -/
open scoped Matrix
open Aurora

variable [ArcTheory] [ElemTheory]

section
variable {p q : ℝ}

omit [ElemTheory] in
@[swing_rule]
theorem Swing.rows4 {x y z v : K → KV 4} {r w : ℝ}
    (a : Swing k p x) (b : Swing k q y) (c : Swing k r z) (d : Swing k w v) : Swing k
      (min p (min q (min r w))) (fun i => rows4 (x i) (y i) (z i) (v i)) := a.vec4 b c d
end

def stage (a r y : K) : KMat 4 4 := KerrK.polarBL a (vec4 0 0 r y)

omit [ArcTheory] [ElemTheory] in
theorem radii {a r : K} (f : High 0 a) (g : High 0 (r - 3)) (y : K) :
    ExactPrice 0 (KerrK.delta a r) ∧ ExactPrice 0 (KerrK.sigmaPolar a r y) := by
  unfold KerrK.delta KerrK.sigmaPolar
  have h : High 0 (r ^ 2 - 2 * r - 3) :=
    by rw [show r ^ 2 - 2 * r - 3 = (r - 3) * (r + 1) by ring]; zprice [g]
  zprice [f, g, h]

theorem sail {a r y : K → K}
    (f : Swing k 0 a) (g : Swing k 0 r) (h : Swing k 0 y)
      (e : High 0 (a 0)) (d : High 0 (r 0 - 3)) :
    Swing k 0 (fun i => stage (a i) (r i) (y i)) := by
  simp only [stage, KerrK.polarBL, KerrK.polarMatrix, show ∀ x y : K, vec4 0 0 x y 2 = x from fun _
    _ => rfl, show ∀ x y : K, vec4 0 0 x y 3 = y from fun _ _ => rfl, KerrK.delta, KerrK.sigmaPolar]
  obtain ⟨u, v⟩ := radii e d (y 0)
  unfold KerrK.delta at u
  unfold KerrK.sigmaPolar at v
  swing [f, g, h, u, v]

theorem sail_disc {z : K × K × K} (e : High 0 z.1) (d : High 0 (z.2.1 - 3)) (h : Price 0 z.2.2) :
    Hol (fun x : K × K × K => stage x.1 x.2.1 x.2.2) (disc 0 z) ∧
    ∀ x ∈ disc 0 z, Price 0 (stage x.1 x.2.1 x.2.2) := by
  have localize {x} (m : x ∈ disc 0 z) :
    High 0 x.1 ∧ High 0 (x.2.1 - 3) ∧ Price 0 x := by
    have p : Price 0 z := .pair e.price (.pair (show Price 0 z.2.1 by zprice [d]) h)
    have f := (mem_disc.mp m).fst
    have g := (mem_disc.mp m).snd.fst
    change High 0 (x.1 - z.1) at f
    change High 0 (x.2.1 - z.2.1) at g
    zprice [m, p, e, d, f, g, sub_add_sub_cancel x.2.1 z.2.1 3]
  have test {x} (a : Arc x) (m : MapsTo x delta (disc 0 z)) :
    Swing 0 0 (fun i => stage (x i).1 (x i).2.1 (x i).2.2) :=
    let v := Swing.rest a (fun _ j => (localize (m j)).2.2)
    let w := localize (m zero_mem_delta)
    sail v.fst v.snd.fst v.snd.snd w.1 w.2.1
  exact ⟨fun _ a m => (test a m).arc, fun _ u => (test (.const _) (fun _ _ => u)).front⟩

/-- Polar Schwarzschild screen value at a latitude. -/
def screen (y : K) : KMat 4 4 := Matrix.diagonal (vec4 (-(1 / 3)) (9 * K.cos y ^ 2) 3 9)

omit [ArcTheory] [ElemTheory] in
theorem stage_zero (y : K) : stage 0 3 y = screen y := by
  simp only [stage, KerrK.polarBL, KerrK.polarMatrix, KerrK.delta, KerrK.sigmaPolar,
    show vec4 0 0 3 y 2 = 3 by rfl, show vec4 0 0 3 y 3 = y by rfl]
  norm_num
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

omit [ArcTheory] [ElemTheory] in
theorem black_exact : ExactPrice S blackSpin := by unfold blackSpin; zprice []

theorem sail_swing {r y : K → K}
    (g : Swing k S (fun i => r i - 3)) (h : Swing k 0 y) :
    Swing k 0 (fun i => screen (y i)) ∧
    Swing k S (fun i => stage blackSpin (r i) (y i) - screen (y i)) := by
  rw [show screen = stage 0 3 from (funext stage_zero).symm]
  let x (i : K) : K × K × K := (0, 3, y i)
  have u : Swing k 0 (fun i => x i - x 0) := by unfold x; swing [h, h.front]
  have e := sail_disc (z := x 0) High.zero (by simp [x]) h.front
  have v := Air.of_disc u e.1 e.2
  refine ⟨v.self, (v.diff (q := S) (y := fun i => (blackSpin, r i, y i)) ?_ (by price [])).mono
    (by price [])⟩
  simp only [x, Prod.mk_sub_mk, sub_zero, sub_self]
  swing [g, black_exact]

section

omit [ArcTheory] [ElemTheory]

theorem healthy_diagonal (u : KV 4) (b : ∀ i, ExactPrice 0 (u i))
    (c : u 0 < 0) (d : ∀ i : Fin 3, 0 < u i.succ) :
    Healthy (Matrix.diagonal u) := by
  have p {u : KV 4} (e : ∀ i, Price 0 (u i)) : Price 0 (Matrix.diagonal u) := by
    refine price_pi_iff.mpr (fun i => price_pi_iff.mpr (fun j => ?_))
    rw [Matrix.diagonal_apply]
    split
    · exact e i
    exact .zero
  have r : (Matrix.diagonal u)⁻¹ = Matrix.diagonal (fun i => (u i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    simp
    funext i
    exact mul_inv_cancel₀ (by zprice [b i])
  have l (v : KV 3) (i : Fin 3) : v i ^ 2 * (u i.succ)⁻¹ ≤ quadForm
    (Matrix.diagonal u) (Fin.cons 0 v) := by
    rw [quadForm, r, dotProduct, Fin.sum_univ_succ]
    simp only [Matrix.mulVec_diagonal, Fin.cons_zero, mul_zero, zero_add, Fin.cons_succ]
    simp_rw [show ∀ (a b : K), a * (b * a) = a ^ 2 * b from fun _ _ => by ring]
    exact Finset.single_le_sum (fun j _ => mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (d j).le))
      (Finset.mem_univ i)
  constructor
  · exact Matrix.isSymm_diagonal _
  · exact p (fun i => (b i).price)
  · rw [r]; exact p (fun i => by zprice [b i])
  · rw [Matrix.det_diagonal, Fin.prod_univ_succ]
    exact mul_neg_of_neg_of_pos c (Finset.prod_pos (fun i _ => d i))
  · rw [Matrix.det_diagonal, Fin.prod_univ_four]
    zprice [b 0, b 1, b 2, b 3]
  · rw [r, Matrix.diagonal_apply_eq]; exact inv_neg''.mpr c
  · rw [r, Matrix.diagonal_apply_eq]; zprice [b 0]
  · intro v hv
    obtain ⟨i, e⟩ : ∃ i, v i ≠ 0 := not_forall.mp (fun z => hv (funext z))
    exact lt_of_lt_of_le (mul_pos (sq_pos_of_ne_zero e) (inv_pos.mpr (d i))) (l v i)
  · intro v hv
    have : ¬ ∀ i, High 0 (v i) := fun h => by zprice [high_pi_iff.mpr h, hv]
    obtain ⟨i, e⟩ := not_forall.mp this
    zprice +sign [l v i, d i, b i.succ, e]

theorem healthy_screen {y : K} (e : Low 0 (K.cos y)) : Healthy (screen y) := by
  apply healthy_diagonal
  · intro i; fin_cases i
    · change ExactPrice 0 (-(1 / 3) : K); zprice []
    · change ExactPrice 0 (9 * K.cos y ^ 2); zprice [e]
    · change ExactPrice 0 (3 : K); zprice []
    · change ExactPrice 0 (9 : K); zprice []
  · change -(1 / 3 : K) < 0; norm_num
  · intro i; fin_cases i
    · change 0 < 9 * K.cos y ^ 2; zprice +sign[e]
    · change 0 < (3 : K); norm_num
    · change 0 < (9 : K); norm_num

end

/-- Distance price via the latitude, capped by the spin price. -/
structure Depth (p : ℝ) (u : K) : Prop where
  small : 0 ≤ p
  le : p ≤ S
  price : Price p u
  low : p < S→Low p u

variable {p : ℝ}
section

omit [ArcTheory] [ElemTheory]

theorem depth_exists {u : K} (a : Price 0 u) : ∃ p, Depth p u := by
  by_cases b : Price S u
  · exact ⟨S, by price [], le_rfl, b, by simp⟩
  obtain ⟨p, c⟩ := exists_exact (show u ≠ 0 by zprice [b])
  exact ⟨p, by zprice [a, c], by zprice [b, c], c.price, fun _ => c.low⟩

theorem Depth.near {u v : K} (a : Depth p u) (h : High p (v - u)) : Depth p v :=
  ⟨a.small, a.le, by zprice [a.price, h], fun t => by zprice [a.low t, h]⟩

end

variable [Aurora] [Sound]

def core : K := Sound.log.choose

def magnet : KMat 4 4 := Sound.log.choose_spec.choose

omit [ArcTheory] [ElemTheory] in
theorem core_ok : LogEst sky core magnet := Sound.log.choose_spec.choose_spec

abbrev rest := error sky core magnet

def well (x : KV 4) : K := 3 * (x 2 - core) ^ 2 + 9 * (x 3) ^ 2

def stain (x : KV 4) : KMat 4 4 := sky x - stage blackSpin (x 2) (x 3)

/-- Front of an admissible local swing test. -/
structure Spot (p : ℝ) (x : KV 4) : Prop where
  rad : Price S (x 2 - 3)
  offset : ExactPrice S (x 2 - core)
  depth : Depth p (x 3)

section
variable {z : KV 4}

omit [ArcTheory] [ElemTheory]

theorem spot (h : z ∈ yard) (l : Depth p (z 3)) : Spot p z := by
  have a := h.1.1
  have b := h.1.2
  have t : Price S (z 2 - 3) := by zprice +sign [a, b]
  have f : 0.021 * T.sZ ≤ z 2 - core := by
    have u : 0.045 * T.sZ ≤ z 2 - 3 := (le_div_iff₀ (mon_pos _)).mp a
    linarith only [u, (abs_le.mp core_ok.center).2]
  have g : Price S (core - 3) := by zprice +sign [core_ok.center]
  exact ⟨t, by zprice +sign [f, g, t, mon_pos T.sVal, sub_add_sub_cancel (z 2) core 3], l⟩

omit [Aurora] [Sound] in
theorem yard_lat (h : z ∈ yard) : Price 0 (z 3) := by zprice +sign [h.2]

theorem Spot.near {v : KV 4} (a : Spot p z) (h : v ∈ disc W z) : Spot p v := by
  have t : High S (v 2 - z 2) := ((mem_disc.mp h).apply 2).mono (by price [])
  exact ⟨by zprice [t, a.rad, sub_add_sub_cancel (v 2) (z 2) 3],
    by zprice [t, a.offset, sub_add_sub_cancel (v 2) (z 2) core],
      a.depth.near (((mem_disc.mp h).apply 3).mono (by price [a.depth.le]))⟩

theorem Spot.well_exact (a : Spot p z) : ExactPrice (2 * p) (well z) ∧ 0 < well z := by
  unfold well; zprice +sign [a.offset, a.depth.price, a.depth.le, a.depth.low]

theorem Spot.dist (a : Spot p z) : ExactPrice p (distTo core z) := by
  change ExactPrice p (K.sqrt (well z)); zprice [a.well_exact]
end

omit [ArcTheory] [ElemTheory] in
theorem stain_eq (x : KV 4) :
    stain x = rest x - (T.hZ ^ 2 * (K.log (well x) / 2)) • magnet := by
  have e : K.log (well x) / 2 = K.log (distTo core x) := by
    have u : (distTo core x) ^ 2 = well x := K.sq_sqrt (by positivity)
    nth_rw 1 [← u]
    rw [K.log_pow]; norm_num
  rw [e]
  unfold rest error
  rw [K.log_inv, mul_neg, neg_smul, sub_neg_eq_add, add_sub_cancel_right]
  rfl

structure Tank (k : Tempo) (p : ℝ) (x : K → KV 4) : Prop where
  spot : Spot p (x 0)
  diff : Swing k p (fun i => x i - x 0)
  rad : Swing k S (fun i => x i 2 - 3)
  moves : MapsTo x delta (disc W (x 0))

namespace Tank
variable {f : K → KV 4} (a : Tank k p f)
include a

section

omit [ElemTheory]

omit [ArcTheory] in
theorem arc : Arc f := by simpa using a.diff.arc.add (.const (f 0))

theorem lat_swing : Swing k p (fun i => f i 3) :=
  ((a.diff.apply 3).add (.const a.spot.depth.price)).congr (fun _ _ => sub_add_cancel _ _)

theorem well_swing : Swing k (2 * p) (fun i => well (f i)) := by
  have t : Swing k p (fun i => f i 2 - core) :=
    ((a.diff.apply 2).add (.const (a.spot.offset.price.mono a.spot.depth.le))).congr
      (fun _ _ => sub_add_sub_cancel _ _ _)
  unfold well; swing [t, a.lat_swing]
end

theorem log_swing : Swing k 0 (fun i => K.log (well (f i))) :=
  a.well_swing.log a.spot.well_exact.1.low

theorem both : Swing k 0 (fun i => screen (f i 3)) ∧ Swing k S (fun i => stage blackSpin (f i 2)
    (f i 3) - screen (f i 3)) := sail_swing a.rad (a.lat_swing.mono a.spot.depth.small)

end Tank

section
variable {z : KV 4}

omit [ElemTheory] in
theorem Spot.tank {f : K → KV 4} (h : Spot p z) (a : Arc f) (m : MapsTo f delta (disc W z)) :
    Tank 0 p f := by
  have e := m zero_mem_delta
  have s := h.near e
  rw [← disc_eq e] at m
  refine ⟨s, Swing.rest (a.sub (.const _))
    (fun _ i => ((mem_disc.mp (m i)).mono (by price [h.depth.le])).price),
    Swing.rest ((a.apply 2).sub (.const _)) (fun _ i => (s.near (m i)).rad), m⟩

theorem hol_rest (a : Spot p z) (h : z ∈ yard) : Hol rest (disc W z) := by
  intro f b m
  have s : Hol sky (disc W z) := by rw [← kBall_eq_disc]; exact Sound.reg.hol z h
  have t := a.tank b m
  have c : Arc (fun i => stage blackSpin (f i 2) (f i 3)) :=
    by simpa using t.both.2.arc.add t.both.1.arc
  have r : Arc (fun i => stain (f i)) := (s b m).sub c
  have d : Arc (fun i => T.hZ ^ 2 * (K.log (well (f i)) / 2)) :=
    by simp only [div_eq_mul_inv]; exact (.mul (.const _) (t.log_swing.arc.mul (.const _)))
  exact (r.add (d.smul (.const magnet))).congr
    (fun _ _ => by dsimp only; rw [stain_eq, sub_add_cancel])

omit [ArcTheory] [ElemTheory] in
theorem price_rest (h : z ∈ yard) : Price (2 * H) (rest z) := by
  simpa only [pow_zero, one_smul, iterZ_zero] using core_ok.rough z h 0 (by decide) 0 Price.zero

def bonus (p : ℝ) : ℝ := if s 350 ≤ p then s 280 else 0

omit [ArcTheory] [ElemTheory] [Aurora] [Sound] in
theorem bonus_nonneg : 0 ≤ bonus p := by unfold bonus; split<;> price []

omit [ArcTheory] [ElemTheory] in
private theorem raw_rest (a : Spot p z) (h : z ∈ yard) (j : ℕ) (e : 1 ≤ j)
    (f : j ≤ 2) (v : Fin j → KV 4) (g : Price 0 v) :
    Price (2 * H + bonus p - j * p) (iterZ j rest z v) := by
  have r : Price (2 * H + bonus p) ((distTo core z) ^ j • iterZ j rest z v) := by
    unfold bonus
    split
    · rename_i l; exact core_ok.sharp z h (a.depth.price.mono l) j f e v g
    rw [add_zero]; exact core_ok.rough z h j f v g
  zprice [r, a.dist]

theorem dif_rest {q : ℝ} {v : KV 4} (a : Spot p z) (h : z ∈ yard) (u : Price q v) :
    Price (2 * H + bonus p + q - p) (difZ rest z v) := by
  have r := raw_rest a h 1 (by decide) (by decide) (fun _ => mon (-q) • v)
    (price_pi_iff.mpr (fun _ => by zprice [u]))
  rw [iterZ_succ] at r
  simp only [iterZ_zero] at r
  rw [((hol_rest a h).at_disc mem_disc_self).difZ_dir_smul] at r
  zprice [r]

theorem dif2_rest {q r : ℝ} (a : Spot p z) (h : z ∈ yard) (v : Fin 2 → KV 4)
    (u : Price q (v 0)) (f : Price r (v 1)) :
    Price (2 * H + bonus p + q + r - 2 * p) (iterZ 2 rest z v) := by
  let c (i : Fin 2) : K := if i = 0 then mon (-q) else mon (-r)
  have b : Price 0 (fun i => c i • v i) := price_pi_iff.mpr (fun i => by
    fin_cases i
    · change Price 0 (mon (-q) • v 0); zprice [u]
    · change Price 0 (mon (-r) • v 1); zprice [f])
  have t := raw_rest a h 2 (by decide) (by decide) _ b
  rw [((hol_rest a h).at_disc mem_disc_self).iterZ_dir_smul, Fin.prod_univ_two] at t
  simp only [c, ite_eq_left, ite_false, one_ne_zero] at t
  zprice [t]

end

namespace Tank
variable {f : K → KV 4} (a : Tank k p f)
include a

omit [ElemTheory] in
theorem d1_full : Price (p + k.one) (d1 f) := by
  simpa only [d1, (a.arc.atZ zero_mem_delta).difZ_sub (.const _),
    difZ_const, sub_zero] using a.diff.one

omit [ElemTheory] in
theorem d2_full : Price (p + k.two) (d2 f) := by
  have e : Price (p + k.two) (iterZ 2 (fun i => f i - f 0) 0 (fun _ => 1)) := a.diff.two
  rw [(a.arc.atZ zero_mem_delta).iterZ_sub (.const _),
    show iterZ 2 (fun _ : K => f 0) 0 (fun _ => 1) = 0 by simp [iterZ_succ], sub_zero] at e
  exact e

theorem d1_rest (h : f 0 ∈ yard) : Price (2 * H + bonus p + k.one) (d1 (fun i => rest (f i))) := by
  rw [d1, ((hol_rest a.spot h).at_disc mem_disc_self).difZ_comp (a.arc.atZ zero_mem_delta)]
  exact (dif_rest a.spot h a.d1_full).mono (by price [])

theorem dif_rest_swing (h : MapsTo f delta yard) (e : k.two ≤ 0) (v : KV 4) (u : Price 0 v) :
    Swing k (2 * H + bonus p - p) (fun i => difZ rest (f i) v) := by
  have b := hol_rest a.spot (h zero_mem_delta)
  have c := b.hol_difZ_const (.disc ..) v
  apply Swing.first (c a.arc a.moves)
    (fun _ i => (dif_rest (a.spot.near (a.moves i)) (h i) u).mono (by price [])) _ e
  rw [d1, (c.at_disc mem_disc_self).difZ_comp (a.arc.atZ zero_mem_delta)]
  exact (dif2_rest a.spot (h zero_mem_delta) (fun i => if i = 0 then d1 f else v) a.d1_full u).mono
    (by price [])

theorem rest_swing (h : MapsTo f delta yard) : Swing k (2 * H) (fun i => rest (f i)) := by
  have n := bonus_nonneg (p := p)
  have u := h zero_mem_delta
  have b := hol_rest a.spot u
  refine ⟨b a.arc a.moves, fun _ i => price_rest (h i), (a.d1_rest u).mono (by price [n]), ?_⟩
  rw [Swing.d2_comp (a.arc.atZ zero_mem_delta) (b.at_disc mem_disc_self)]
  exact ((dif2_rest a.spot u _ a.d1_full a.d1_full).mono (by price [n, k.le])).add
    ((dif_rest a.spot u a.d2_full).mono (by price [n]))

theorem stain_swing (h : MapsTo f delta yard) : Swing k (2 * H) (fun i => stain (f i)) := by
  simp only [stain_eq]
  swing [a.rest_swing h, a.log_swing, show Price H T.hZ by zprice [], core_ok.coeff]

theorem sub_swing (h : MapsTo f delta yard) :
    Swing k S (fun i => sky (f i) - screen (f i 3)) := by
  have t := ((a.stain_swing h).mono (q := S) (by price [])).add a.both.2
  exact t.congr (fun _ _ => sub_add_sub_cancel _ _ _)

theorem sky_swing (h : MapsTo f delta yard) : Swing k 0 (fun i => sky (f i)) := by
  simpa only[sub_add_cancel] using ((a.sub_swing h).mono (by price [])).add a.both.1

end Tank

theorem price_sky {z : KV 4} (h : z ∈ yard) : Price S (sky z - screen (z 3)) := by
  obtain ⟨p, b⟩ := depth_exists (yard_lat h)
  exact (((spot h b).tank (.const z) (fun _ _ => mem_disc_self)).sub_swing (fun _ _ => h)).front

theorem healthy_sky [Silo.Warden.LowTheory] {z : KV 4} (h : z ∈ yard)
    (u : Low 0 (K.cos (z 3))) : Healthy (sky z) :=
  (healthy_screen u).transfer (Sound.symm _ h) (by zprice [price_sky h])

/-! ## Sway in shifted coordinates -/
open Tor

open TS
/-- Frozen time and longitude; feed shifted radius to BL. -/
def here (z : TS K) : KV 4 := vec4 0 0 (radial z + spin * z.c) (lat z)

omit [Aurora] [Aurora.Sound] in
theorem light_here : Light daylight.pad 0 here :=
  (Light.const 0).vector4 (.const 0) ((Light.id.snd.fst.apply 1).add
    (sky_daylight.c.toLight.const_mul (by zprice []))) sky_daylight.y.toLight

namespace Sway
variable (a : Sway k x)
include a

omit [Aurora] [Aurora.Sound] in
theorem c : Swing k 0 (fun i => (x i).c) := (a.glare sky_daylight.c.fringe).self

theorem via_here (h : here (x 0) ∈ yard) (l : Depth p (lat (x 0))) :
    Tank k p (fun i => here (x i)) := by
  have m : Price p (x 0).u := show Price p (K.sin (lat (x 0))) from by simpa using
    (show Price p (lat (x 0) - 0) from by simpa using l.price).sin_sub
  have y := a.angle l.small l.le m
  have r : Swing k S (fun i => here (x i) 2 - 3) := by
    have u : Swing k S (fun i => radial (x i) - 3 + spin * (x i).c) :=
      by swing [a.radial_shift, a.c, show Price S spin by zprice []]
    exact u.congr (fun _ _ => sub_add_eq_add_sub ..)
  refine ⟨spot h l, Swing.pi (?_), r, (a.ride.light light_here cozy_daylight rfl a.crown).moves⟩
  intro j
  fin_cases j
  · change Swing k p (fun _ => (0 : K) - 0); rw [sub_zero]; exact .zero
  · change Swing k p (fun _ => (0 : K) - 0); rw [sub_zero]; exact .zero
  · exact (((r.sub (.const r.front)).mono l.le)).congr (fun _ _ => sub_sub_sub_cancel_right ..)
  · exact y.sub (.const y.front)

end Sway
end

open ZoomCalc Set
open scoped FastAdd Rapid Matrix

/-! ## The future root -/

variable [Zoom]

open OpticK

def cov (p : KV 3)(e : K) : KV 4 := ktx (-e) p

def raise (g : KMat 4 4)(v : KV 4) : KV 4 := g⁻¹ *ᵥ v

def ray (g : KMat 4 4)(p : KV 3) : KV 4 := raise g (cov p (root g p))

section
variable {g : KMat 4 4} (h : Healthy g)
include h

theorem ray_lower (p : KV 3) : g *ᵥ ray g p = cov p (root g p) := by
  rw [ray, raise, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det_neg.ne), Matrix.one_mulVec]

theorem ray_eq (p : KV 3) (v : KV 4) (u : g *ᵥ v = cov p (root g p)) : ray g p = v := by
  rw [ray, raise, ← u, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det_neg.ne), Matrix.one_mulVec]

variable [Silo.Warden.LowTheory]

theorem ray_null (p : KV 3) : cov p (root g p) ⬝ᵥ ray g p = 0 := h.root_quad _

/-- Compare with trial energy and trial vector, allowing a defect
of the lowering relation and a null defect. -/
theorem cross (p : KV 3) (e : K) (Y : KV 4) :
    (root g p - e) * (ray g p 0 + Y 0) = cov p e ⬝ᵥ Y - ray g p ⬝ᵥ (g *ᵥ Y - cov p e) := by
  have d (v : KV 4) : cov p e ⬝ᵥ v = cov p (root g p) ⬝ᵥ v + (root g p - e) * v 0 := by
    simp only [cov, ktx, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]; ring
  rw [dotProduct_sub, Matrix.dotProduct_mulVec, show ray g p ᵥ* g = cov p (root g p) by
    nth_rw 2 [← h.symm.eq]; rw [Matrix.vecMul_transpose, ray_lower h],
    dotProduct_comm (ray g p), d Y, d (ray g p), ray_null h]
  ring

theorem root_trial (p : KV 3) (e : K) (Y : KV 4) (n : p ≠ 0) (low : g *ᵥ Y = cov p e)
    (nul : cov p e ⬝ᵥ Y = 0) (f : 0 ≤ Y 0) :
    root g p = e := by
  have c := cross h p e Y
  rw [low, nul, sub_self, dotProduct_zero, sub_zero] at c
  exact sub_eq_zero.mp
    ((mul_eq_zero.mp c).resolve_right (add_pos_of_pos_of_nonneg (h.root_transverse n) f).ne')

theorem change_root {g' : KMat 4 4} (h' : Healthy g') (p : KV 3) :
    (root g p - root g' p) * (ray g p 0 + ray g' p 0) = -(ray g p ⬝ᵥ (g - g') *ᵥ ray g' p) := by
  rw [cross h, ray_null h', zero_sub, Matrix.sub_mulVec, ray_lower h']

theorem ray_price {p : KV 3} (e : ExactPrice 0 p) : Price 0 (ray g p) := by
  have a : Price 0 (cov p (root g p)) := Price.ktx (h.root_exact e).price.neg e.price
  unfold ray raise
  zprice [a, h.inv_price]

end

section
variable [ArcTheory] {k : Tempo} {m n : ℕ} {p q : ℝ}

@[swing_rule]
theorem Swing.dot {x y : K → KV n} (a : Swing k p x) (b : Swing k q y) :
    Swing k (p + q) (fun i => x i ⬝ᵥ y i) :=
  a.act₂ (G := dotProduct) b (Hol.id.fst.dotZ Hol.id.snd) (fun _ _ u v => by zprice [u, v])

@[swing_rule]
theorem Swing.mulVec {x : K → KMat m n} {y : K → KV n} (a : Swing k p x) (b : Swing k q y) :
    Swing k (p + q) (fun i => x i *ᵥ y i) :=
  a.act₂ (G := Matrix.mulVec) b (Hol.id.fst.mulVecZ Hol.id.snd) (fun _ _ u v => by zprice [u, v])

@[swing_rule]
theorem Swing.ktx {x : K → K} {y : K → KV n} (a : Swing k p x) (b : Swing k q y) :
    Swing k (min p q) (fun i => ktx (x i) (y i)) :=
  a.act₂ (G := ADS.ktx) b (fun _ f _ => f.fst.ktx f.snd)
    (fun _ _ u v => Price.ktx (u.mono (min_le_left ..)) (v.mono (min_le_right ..)))

end

variable [ArcTheory] [Silo.Warden.LowTheory]

section
variable {g : K → KMat 4 4} {p : K → KV 3}

omit [Silo.Warden.LowTheory] in
theorem arc_healthy_inv (a : Arc g) (h : ∀ i ∈ delta, Healthy (g i)) : Arc (fun i => (g i)⁻¹) :=
  a.matrix_invZ (fun _ i => by simpa using (h _ i).price.detZ) (h _ zero_mem_delta).det_low

theorem arc_ray (a : Arc g) (b : Arc p) (h : ∀ i ∈ delta, Healthy (g i))
    (e : ∀ i ∈ delta, ExactPrice 0 (p i)) :
    Arc (fun i => ray (g i) (p i)) := (arc_healthy_inv a h).mulVecZ ((a.opticRoot b h e).neg.ktx b)
end

theorem hol_constant {g : KMat 4 4} {p : KV 3} (h : Healthy g) (e : ExactPrice 0 p) :
    Hol (root g) (disc 0 p) ∧ Hol (ray g) (disc 0 p) :=
  ⟨fun _ a m => Arc.opticRoot (.const _) a (fun _ _ => h) (fun _ i => by zprice [e, m i]),
    fun _ a m => arc_ray (.const _) a (fun _ _ => h) (fun _ i => by zprice [e, m i])⟩

private def polish (g : KMat 4 4) : KMat 4 4 := (1 / 2 : K) • (g + gᵀ)

omit [ArcTheory] [Silo.Warden.LowTheory] in
private theorem polish_of {g : KMat 4 4} (h : Healthy g) : polish g = g := by
  unfold polish; rw [h.symm.eq, smul_add, ← add_smul]; norm_num

omit [ArcTheory] in
private theorem healthy_polish {g f : KMat 4 4} (h : Healthy g)
    (m : High 0 (f - g)) : Healthy (polish f) := by
  apply h.transfer
  · rw [Matrix.IsSymm, polish, Matrix.transpose_smul, Matrix.transpose_add,
      Matrix.transpose_transpose, add_comm]
  · rw [← polish_of h]
    unfold polish
    rw [← smul_sub, add_sub_add_comm, ← Matrix.transpose_sub]
    zprice [m]

private def book (g : KMat 4 4) (p : KV 3) := (root g p, ray g p, g⁻¹)

private def library (x : KMat 4 4 × KV 3) := book (polish x.1) x.2

/-- A metric-momentum pair staying near a healthy front. -/
structure Coat (k : Tempo) (g : K → KMat 4 4) (p : K → KV 3) : Prop where
  metric : Swing k 0 g
  momentum : Swing k 0 p
  healthy : ∀ i ∈ delta, Healthy (g i)
  live : Low 0 (p 0)

namespace Coat
variable {k : Tempo} {g f : K → KMat 4 4} {p q : K → KV 3}
  (a : Coat k g p)
include a

omit [Silo.Warden.LowTheory] in
theorem exact_momentum : ∀ i ∈ delta,
    ExactPrice 0 (p i) := fun _ i => by zprice [a.momentum.front, a.momentum.moves _ i, a.live]

private theorem air : Air 0 k 0 (fun i => (g i, p i)) library := by
  have t := a.metric.pair a.momentum
  have e : ∀ x ∈ disc 0 (g 0, p 0), Healthy (polish x.1) ∧ ExactPrice 0 x.2 := fun _ m =>
    ⟨healthy_polish (a.healthy _ zero_mem_delta) (mem_disc.mp m).fst, by
      have d := (mem_disc.mp m).snd
      change High 0 (_ - p 0) at d; zprice [d, a.exact_momentum _ zero_mem_delta]⟩
  apply Air.of_disc (t.sub (.const t.front))
  · intro x b m
    have h := fun j (i : j ∈ delta) => (e _ (m i)).1
    have l := fun j (i : j ∈ delta) => (e _ (m i)).2
    have u : Arc (fun i => polish (x i).1) := (Arc.const _).smul (b.fst.add b.fst.transposeZ)
    exact (u.opticRoot b.snd h l).pair ((arc_ray u b.snd h l).pair (arc_healthy_inv u h))
  · intro x hx
    obtain ⟨h, l⟩ := e x hx
    exact (h.root_exact l).price.pair ((ray_price h l).pair h.inv_price)

private theorem pack : Swing k 0 (fun i => book (g i) (p i)) := by
  apply a.air.self.congr
  intro i hi; simp only [library, polish_of (a.healthy i hi)]

theorem root_swing : Swing k 0 (fun i => root (g i) (p i)) := a.pack.fst

theorem ray_swing : Swing k 0 (fun i => ray (g i) (p i)) := a.pack.snd.fst

theorem inv_swing : Swing k 0 (fun i => (g i)⁻¹) := a.pack.snd.snd

theorem ray_diff {r : ℝ} (r0 : 0 < r) (b : Coat k f q)
    (h : Swing k r (fun i => f i - g i)) (m : Swing k r (fun i => q i - p i)) :
    Swing k r (fun i => ray (f i) (q i) - ray (g i) (p i)) := by
  apply ((a.air.diff (y := fun i => (f i, q i)) (h.pair m) r0).snd.fst.mono (by price [])).congr
  intro i hi
  simp only [library, polish_of (a.healthy i hi), polish_of (b.healthy i hi)]
  rfl

end Coat

theorem velocity {g : KMat 4 4} {p : KV 3} (h : Healthy g) (e : ExactPrice 0 p) (v : KV 3) :
    difZ (root g) p v * ray g p 0 =ktx 0 v ⬝ᵥ ray g p := by
  have x (q : KV 3) :
    (root g q - root g p) * (ray g q 0 + ray g p 0)=
      (cov q (root g p) - cov p (root g p)) ⬝ᵥ (ray g q + ray g p) := by
    rw [cross h, ray_lower h, dotProduct_comm (ray g q), ← neg_sub (cov q _), neg_dotProduct,
      dotProduct_add, sub_dotProduct _ _ (ray g p), ray_null h]
    ring
  have c : HasDifZ (fun q => cov q (root g p)) p v (ktx 0 v) := by
    apply hasDifZ_pi_iff.mpr
    exact Fin.cases (.const _) (by
      intro i; simp only [cov, ktx, Fin.cons_succ]; exact HasDifZ.id.apply i)
  obtain ⟨a, b⟩ := hol_constant h e
  have d := (b.at_disc mem_disc_self).hasDifZ v
  have u := (((a.at_disc mem_disc_self).hasDifZ v).sub (.const (root g p))).mul
    ((d.apply 0).add (.const (ray g p 0)))
  have w := ((c.sub (.const (cov p (root g p)))).dotZ (d.add (.const (ray g p))))
  rw [funext x] at u
  have t := u.difZ.symm.trans w.difZ
  simp only [sub_zero, sub_self, zero_mul, zero_dotProduct, add_zero, dotProduct_add] at t
  linear_combination t / 2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Orb
