module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorShell
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Paths for optical coordinates

We work with functions on a Pad, with a variation bound
on paths: this lets us evaluate fields on varying coordinates.
Some coordinates, e.g. time, may be unbounded. We use:

* `Light P r f` – liftable, analytic on paths, variation
  more than r (in valuation)
* `Star P r f` – also has price at least 0

This file gives some fast arithmetic for them.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open Set
open scoped FastAdd

namespace Tor

variable [Zoom]
variable {A A' B B' C C' : Type}
variable [Reps A A'] [Reps B B'] [Prices B] [Arcs B]
variable {P : Pad A} {r s : ℝ} {f g : A → B}

structure Light [Sub B] (P : Pad A) (r : ℝ) (f : A → B) : Prop where
  lift : LiftsOn f P.s
  arc {g : K → A} : P.Path g → Arc (fun t => f (g t))
  change {g : K → A} : P.Path g → ∀ ⦃t⦄, t ∈ delta → High r (f (g t) - f (g 0))

structure Star [Sub B] (P : Pad A) (r : ℝ) (f : A → B) : Prop extends Light P r f where
  price {x} : x ∈ P.s → Price 0 (f x)

section
variable [Sub B]

theorem Light.fringe (h : Light P r f) (p : ∀ x ∈ P.s, Price s (f x)) :
    Fringe P s f :=
  ⟨h.lift, p _, h.arc⟩

theorem Light.star (h : Light P r f) (p : ∀ x ∈ P.s, Price 0 (f x)) :
    Star P r f :=
  ⟨h, p _⟩

theorem Star.fringe (h : Star P r f) : Fringe P 0 f :=
  h.toLight.fringe fun _ => h.price

end

section
variable [AddCommGroup B] [PriceGroup B]

theorem light_map_iff {S : Set B} :
    P.Map (Mesh.disc r S).pad f ↔ Light P r f ∧ MapsTo f P.s S :=
  ⟨fun h => ⟨⟨h.lift, fun hg => (h.path hg).plot.1,
        fun hg _ ht => (h.path hg).plot.2 ht⟩, h.maps⟩,
   fun ⟨h, m⟩ => ⟨h.lift, fun hg => ⟨⟨h.arc hg, h.change hg⟩, m.comp hg.maps⟩⟩⟩

theorem Light.map {S : Set B} (h : Light P r f) (m : MapsTo f P.s S) :
    P.Map (Mesh.disc r S).pad f :=
  light_map_iff.mpr ⟨h,m⟩

theorem Light.id {S : Set B} : Light (Mesh.disc r S).pad r (fun x => x) :=
  (light_map_iff.mp .id).1

end

section
variable [Sub B]

theorem Light.comp [Reps C C'] {Q : Pad C} {i : C → A}
    (h : Light P r f) (k : Q.Map P i) : Light Q r (fun x => f (i x)) :=
  ⟨h.lift.comp k.lift k.maps, fun e => h.arc (k.path e), fun e => h.change (k.path e)⟩

theorem Star.comp [Reps C C'] {Q : Pad C} {i : C → A}
    (h : Star P r f) (k : Q.Map P i) : Star Q r (fun x => f (i x)) :=
  ⟨h.toLight.comp k, fun hx => h.price (k.maps hx)⟩

theorem Light.mono (h : Light P r f) (k : s ≤ r) : Light P s f :=
  ⟨h.lift, h.arc, fun e _ ht => (h.change e ht).mono k⟩

theorem Star.mono (h : Star P r f) (k : s ≤ r) : Star P s f :=
  ⟨h.toLight.mono k, h.price⟩

variable [Reps C C'] [Prices C] [Arcs C] [Sub C]
variable {g : A → C} {k : A → B × C}

theorem Light.pair (h : Light P r f) (k : Light P r g) :
    Light P r (fun a => (f a, g a)) :=
  ⟨h.lift.pair k.lift, fun e => (h.arc e).pair (k.arc e),
    fun e _ ht => (h.change e ht).pair (k.change e ht)⟩

theorem Star.pair (h : Star P r f) (k : Star P r g) :
    Star P r (fun a => (f a, g a)) :=
  ⟨h.toLight.pair k.toLight, fun hx => (h.price hx).pair (k.price hx)⟩

theorem Light.fst (h : Light P r k) : Light P r (fun a => (k a).1) :=
  ⟨h.lift.fst, fun e => (h.arc e).fst, fun e _ ht => (h.change e ht).fst⟩

theorem Star.fst (h : Star P r k) : Star P r (fun a => (k a).1) :=
  ⟨h.toLight.fst, fun hx => (h.price hx).fst⟩

theorem Light.snd (h : Light P r k) : Light P r (fun a => (k a).2) :=
  ⟨h.lift.snd, fun e => (h.arc e).snd, fun e _ ht => (h.change e ht).snd⟩

theorem Star.snd (h : Star P r k) : Star P r (fun a => (k a).2) :=
  ⟨h.toLight.snd, fun hx => (h.price hx).snd⟩

variable {ι : Type} {F : A → ι → B}

theorem Light.apply (h : Light P r F) (i : ι) : Light P r (fun a => F a i) :=
  ⟨h.lift.apply i, fun e => (h.arc e).apply i, fun e _ ht => (h.change e ht).apply i⟩

theorem Star.apply (h : Star P r F) (i : ι) : Star P r (fun a => F a i) :=
  ⟨h.toLight.apply i, fun hx => (h.price hx).apply i⟩

theorem Light.pi [Finite ι] (h : ∀ i, Light P r (fun a => F a i)) : Light P r F :=
  ⟨.pi (fun i => (h i).lift), fun e i => (h i).arc e,
    fun e _ ht => high_pi_iff.mpr fun i => (h i).change e ht⟩

theorem Star.pi [Finite ι] (h : ∀ i, Star P r (fun a => F a i)) : Star P r F :=
  ⟨.pi (fun i => (h i).toLight), fun hx i => (h i).price hx⟩

end

section
variable [AddCommGroup B] [PriceGroup B]

theorem Light.const (b : B) : Light P r (fun _ => b) :=
  ⟨.const _, fun _ => .const _, fun _ _ _ => (sub_self b).symm ▸ High.zero⟩

theorem Star.const {b : B} (h : Price 0 b) : Star P r (fun _ => b) :=
  ⟨.const _, fun _ => h⟩

theorem Star.zero : Star P r (fun _ => (0 : B)) := .const .zero

end

section Scalars

variable {u v : A → K}

theorem Light.add (h : Light P r u) (k : Light P r v) :
    Light P r (fun a => u a + v a) where
  lift := h.lift.add k.lift
  arc e := (h.arc e).add (k.arc e)
  change e _ ht := by rw [add_sub_add_comm]; exact (h.change e ht).add (k.change e ht)

theorem Light.sub (h : Light P r u) (k : Light P r v) :
    Light P r (fun a => u a - v a) where
  lift := h.lift.sub k.lift
  arc e := (h.arc e).sub (k.arc e)
  change e _ ht := by rw [sub_sub_sub_comm]; exact (h.change e ht).sub (k.change e ht)

theorem Light.neg (h : Light P r u) :
    Light P r (fun a => -u a) where
  lift := h.lift.neg
  arc e := (h.arc e).neg
  change e _ ht := by simpa only [neg_sub_neg, neg_sub] using (h.change e ht).neg

theorem Star.add (h : Star P r u) (k : Star P r v) :
    Star P r (fun a => u a + v a) :=
  ⟨h.toLight.add k.toLight, fun hx => (h.price hx).add (k.price hx)⟩

theorem Star.sub (h : Star P r u) (k : Star P r v) :
    Star P r (fun a => u a - v a) :=
  ⟨h.toLight.sub k.toLight, fun hx => (h.price hx).sub (k.price hx)⟩

theorem Star.neg (h : Star P r u) : Star P r (fun a => -u a) :=
  ⟨h.toLight.neg, fun hx => (h.price hx).neg⟩

theorem Star.one : Star P r (fun _ => (1 : K)) := .const .one

theorem Star.mul (h : Star P r u) (k : Star P r v) :
    Star P r (fun a => u a * v a) where
  lift := h.lift.mul k.lift
  arc e := (h.arc e).mul (k.arc e)
  price hx := ((h.price hx).mul (k.price hx)).mono (zero_add _).ge
  change e _ ht := by
    have a := ((h.change e ht).mul_price (k.price (e.maps ht))).mono (add_zero _).ge
    have b := ((h.price e.zero).mul_high (k.change e ht)).mono (zero_add _).ge
    rw [sub_mul] at a
    rw [mul_sub] at b
    simpa only [sub_add_sub_cancel] using a.add b

theorem Light.const_mul (h : Light P r u) {c : K} (k : Price 0 c) :
    Light P r (fun a => c * u a) where
  lift := (LiftsOn.const c).mul h.lift
  arc e := (Arc.const c).mul (h.arc e)
  change e _ ht := by
    rw [← mul_sub]
    exact (k.mul_high (h.change e ht)).mono (zero_add _).ge

theorem Star.pow (h : Star P r u) (n : ℕ) : Star P r (fun a => u a ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .one
  | succ n ih => simp only [pow_succ]; exact ih.mul h

variable [ArcTheory]

section
variable [AddCommGroup B] [Module K B] [Cart B]

theorem fringe_light (h : Fringe P s f) : Light P s f :=
  ⟨h.lift, h.arc, fun e _ ht => (h.arc e).high_sub
    (fun _ hx => h.price (e.maps hx)) ht zero_mem_delta⟩

variable [Reps C C'] [Prices C] [Arcs C] [AddCommGroup C] [Module K C] [Cart C]
variable {S : Set B} {k : B → C}

/-- Locally holomorphic on valuation balls of price 0, with price 0 values,
gives Lipschitz at all higher prices. -/
theorem fringe_high (h : Fringe (Mesh.disc 0 S).pad 0 k)
    (cozy : (Mesh.disc 0 S).Cozy) (hr : 0 ≤ r) {x y : B}
    (hx : x ∈ S) (hy : High r (y-x)) :
    High r (k y - k x) := by
  have H : Hol k (disc 0 x) := h.hol cozy hx
  have p : ∀ z ∈ disc 0 x, Price 0 (k z) :=
    fun _ hz => h.price (cozy.sub hx hz)
  simpa only [zero_add, sub_zero] using
    H.high_sub_disc p (mem_disc.mpr (hy.mono hr)) mem_disc_self hy

theorem Light.evaluate (h : Light P r f) (hr : 0 ≤ r)
    (m : MapsTo f P.s S) (g : Fringe (Mesh.disc 0 S).pad 0 k)
    (cozy : (Mesh.disc 0 S).Cozy) : Star P r (fun a => k (f a)) :=
  let j := g.comp ((h.mono hr).map m)
  { lift := j.lift
    arc := j.arc
    price := j.price
    change := fun e _ ht => fringe_high g cozy hr (m e.zero) (h.change e ht) }

end

omit [ArcTheory] in
private theorem exact_domain :
    (Mesh.disc 0 {x : K | ExactPrice 0 x}).Cozy :=
  Mesh.cozy_disc fun _ hx _ hy => by
    simpa only [add_sub_cancel, mem_ofPred] using ExactPrice.add hx (mem_disc.mp hy)

theorem Star.inv (h : Star P r u) (hr : 0 ≤ r) (k : ∀ a ∈ P.s, Low 0 (u a)) :
    Star P r (fun a => (u a)⁻¹) :=
  h.toLight.evaluate (S := {x | ExactPrice 0 x}) (k := fun x => x⁻¹) hr
    (fun _ hx => ⟨h.price hx, k _ hx⟩)
    (.mesh (.inv .id fun _ hx => ExactPrice.ne_zero hx)
      (fun _ hx => (Low.inv (ExactPrice.low hx)).mono (neg_zero).ge)
      (fun _ hx => Hol.id.inv fun _ hy => exact_domain.sub hx hy))
    exact_domain

theorem Star.div (h : Star P r u) (k : Star P r v)
    (hr : 0 ≤ r) (l : ∀ a ∈ P.s, Low 0 (v a)) :
    Star P r (fun a => u a / v a) := by
  simp only [div_eq_mul_inv]; exact h.mul (k.inv hr l)

variable [ElemTheory]

theorem Star.sqrt (h : Star P r u) (hr : 0 ≤ r) (k : ∀ a ∈ P.s, Low 0 (u a)) :
    Star P r (fun a => K.sqrt (u a)) :=
  h.toLight.evaluate (S := {x | ExactPrice 0 x}) (k := K.sqrt) hr
    (fun _ hx => ⟨h.price hx, k _ hx⟩)
    (.mesh (.sqrt .id)
      (fun _ hx => (ExactPrice.price hx).sqrt.mono (zero_div _).ge)
      (fun _ hx => hol_sqrt (ExactPrice.low hx)))
    exact_domain

theorem Light.sin (h : Light P r u) (hr : 0 ≤ r) : Star P r (fun a => K.sin (u a)) :=
  h.evaluate (k := K.sin) hr (mapsTo_univ ..)
    (.mesh (.sin .id) (fun _ _ => Price.sin _) (fun _ _ => hol_sin _))
    Mesh.cozy_disc_univ

theorem Light.cos (h : Light P r u) (hr : 0 ≤ r) : Star P r (fun a => K.cos (u a)) :=
  h.evaluate (k := K.cos) hr (mapsTo_univ ..)
    (.mesh (.cos .id) (fun _ _ => Price.cos _) (fun _ _ => hol_cos _))
    Mesh.cozy_disc_univ

theorem Light.flatGlue (h : Light P r u) (hr : 0 ≤ r) : Star P r (fun a => K.flatGlue (u a)) :=
  h.evaluate (k := K.flatGlue) hr (mapsTo_univ ..)
    (.mesh (.flatGlue .id) (fun _ _ => Price.flatGlue _) (fun _ _ => hol_flatGlue _))
    Mesh.cozy_disc_univ

theorem Light.smoothTransition (h : Light P r u) (hr : 0 ≤ r) : Star P r (fun a => K.smoothTransition (u a)) :=
  h.evaluate (k := K.smoothTransition) hr (mapsTo_univ ..)
    (.mesh (.smoothTransition .id) (fun _ _ => Price.smoothTransition _) (fun _ _ => hol_smoothTransition _))
    Mesh.cozy_disc_univ

end Scalars

open TS

variable {z : A → TS K}

/-- Regularities of the coordinates for spherical motion.
Longitude, time and radial coordinates can be uncontrolled. -/
structure Sky (P : Pad A) (r : ℝ) (z : A → TS K) : Prop where
  crown {x} : x ∈ P.s → (z x).Crown
  nn : 0 ≤ r
  y : Star P r (fun a => (z a).2.1 2)
  pp : Star P r (fun a => (z a).2.2 0)
  py : Star P r (fun a => (z a).2.2 2)

theorem Light.sky (h : Light P r z) (hr : 0 ≤ r)
    (m : ∀ x ∈ P.s, (z x).Crown) : Sky P r z where
  crown := m _
  nn := hr
  y := (h.snd.fst.apply 2).star fun _ hx => (m _ hx).y_price
  pp := (h.snd.snd.apply 0).star fun _ hx => (m _ hx).unit.price
  py := (h.snd.snd.apply 2).star fun _ hx => (m _ hx).py_price

variable [ArcTheory] [ElemTheory]

namespace Sky

variable (h : Sky P r z)
include h

theorem cos : Star P r (fun a => K.cos ((z a).2.1 2)) :=
  h.y.cos h.nn

theorem I : Star P r (fun a => (z a).I) := by
  have d := h.pp.div h.cos h.nn (fun _ hx => (h.crown hx).cos_low)
  refine ((d.pow 2).add (h.py.pow 2)).sqrt h.nn fun x hx => ?_
  rw [← I_sq]
  simpa only [mul_zero] using ((h.crown hx).I_exact.pow 2).low

theorem c : Star P r (fun a => (z a).c) :=
  h.pp.neg.div h.I h.nn fun _ hx => (h.crown hx).I_exact.low

theorem u : Star P r (fun a => (z a).u) :=
  h.y.sin h.nn

theorem v : Star P r (fun a => (z a).v) :=
  (h.cos.mul h.py).div h.I h.nn fun _ hx => (h.crown hx).I_exact.low

end Sky

end Tor

namespace TS

open Tor
variable [Zoom]

def daylight : Mesh (TS K) :=
  Mesh.disc 0 {x | x.Crown}

theorem cozy_daylight : daylight.Cozy :=
  Mesh.cozy_disc fun _ hx _ hy => Crown.near hx hy

theorem sky_daylight : Sky daylight.pad 0 (fun x => x) :=
  Light.id.sky le_rfl fun _ hx => hx

variable [ArcTheory] [ElemTheory]

theorem fringe_I : Fringe daylight.pad 0 I :=
  sky_daylight.I.fringe

theorem fringe_c : Fringe daylight.pad 0 c :=
  sky_daylight.c.fringe

namespace Crown

variable {x y : TS K} {r : ℝ} (h : x.Crown)
include h

theorem high_I (hr : 0 ≤ r) (hy : High r (y-x)) :
    High r (y.I - x.I) :=
  fringe_high fringe_I cozy_daylight hr h hy

theorem high_c (hr : 0 ≤ r) (hy : High r (y-x)) :
    High r (y.c - x.c) :=
  fringe_high fringe_c cozy_daylight hr h hy

theorem holAt_I : HolAt I x :=
  fringe_I.holAt cozy_daylight h

theorem holAt_c : HolAt c x :=
  fringe_c.holAt cozy_daylight h

end Crown

end TS

namespace Tor

open AxK TS
variable [Zoom] {A A' : Type} [Reps A A'] {P : Pad A} {r : ℝ}
variable {f g h j : A → K} {p : A → KV 3} {z : A → TS K}

omit [Zoom] in
private theorem four {P : Fin 4 → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) :
    ∀ i, P i := by
  intro i
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d

theorem Light.vector (a : Light P r f) (b : Light P r g) (c : Light P r h) :
    Light P r (fun x => vec3 (f x) (g x) (h x)) :=
  .pi (three a b c)

theorem Light.vector4 (a : Light P r f) (b : Light P r g) (c : Light P r h)
    (d : Light P r j) : Light P r (fun x => vec4 (f x) (g x) (h x) (j x)) :=
  .pi (four a b c d)

theorem Light.event (a : Light P r f) (b : Light P r p) :
    Light P r (fun x => ktx (f x) (p x)) :=
  .pi (four a (b.apply 0) (b.apply 1) (b.apply 2))

theorem Star.vector (a : Star P r f) (b : Star P r g) (c : Star P r h) :
    Star P r (fun x => vec3 (f x) (g x) (h x)) :=
  .pi (three a b c)

theorem Star.vector4 (a : Star P r f) (b : Star P r g) (c : Star P r h)
    (d : Star P r j) : Star P r (fun x => vec4 (f x) (g x) (h x) (j x)) :=
  .pi (four a b c d)

theorem Star.event (a : Star P r f) (b : Star P r p) :
    Star P r (fun x => ktx (f x) (p x)) :=
  .pi (four a (b.apply 0) (b.apply 1) (b.apply 2))

theorem Light.loc (h : Light P r z) : Light P r (fun x => (z x).loc) :=
  h.fst.event h.snd.fst

theorem Star.scale {ι : Type} [Finite ι] {v : A → ι → K}
    (h : Star P r f) (k : Star P r v) :
    Star P r (fun x => f x • v x) :=
  .pi fun i => h.mul (k.apply i)

theorem Light.foot (h : Light P r z) : Light P r (fun x => (z x).foot) :=
  let y := h.snd.fst
  let p := h.snd.snd
  h.fst.pair (((y.apply 0).vector (.const 3) (y.apply 2)).pair
    ((p.apply 0).vector (.const 0) (p.apply 2)))

variable [ArcTheory]

theorem Light.west (h : Light P r z) (hr : 0 ≤ r)
    (k : ∀ x ∈ P.s, (z x).Well) : Light P r (fun x => (z x).west) :=
  let p := h.snd.snd.star fun x hx => (k x hx).mom
  let s := (p.apply 0).neg.inv hr fun x hx => (k x hx).crown.unit.low.neg
  h.fst.pair (h.snd.fst.pair (s.scale p).toLight)

variable [ElemTheory]

theorem Light.unit (h : Light P r f) (k : Light P r g) (hr : 0 ≤ r) :
    Star P r (fun x => AxK.unit (f x) (g x)) :=
  .vector ((k.cos hr).mul (h.cos hr)) ((k.cos hr).mul (h.sin hr)) (k.sin hr)

variable {v : A → KV 4}

theorem Light.polar (h : Light P r v) (hr : 0 ≤ r)
    (k : ∀ x ∈ P.s, Price 0 (v x 2)) : Light P r (fun x => AxK.polar (v x)) :=
  (h.apply 0).event
    (((h.apply 2).star k).scale ((h.apply 1).unit (h.apply 3) hr)).toLight

theorem Light.seat {b : Ticks K} (h : Light P r z)
    (hr : 0 ≤ r) (p : Price 0 b.m)
    (k : ∀ x ∈ P.s, Price 0 ((z x).2.1 1)) :
    Light P r (fun x => b.seat (z x)) :=
  .pi fun i => ((h.loc.polar hr k).apply i).const_mul p

omit [ArcTheory] [ElemTheory] in
theorem Star.rows {a b c d : A → KV 4}
    (k : Star P r a) (l : Star P r b) (m : Star P r c) (n : Star P r d) :
    Star P r (fun x => rows4 (a x) (b x) (c x) (d x)) :=
  Star.pi (four k l m n)

theorem Light.polarJac (h : Light P r v) (hr : 0 ≤ r)
    (k : ∀ x ∈ P.s, Price 0 (v x 2)) :
    Star P r (fun x => AxK.polarJac (v x)) :=
  let a := (h.apply 2).star k
  let cx := (h.apply 1).cos hr
  let sx := (h.apply 1).sin hr
  let cy := (h.apply 3).cos hr
  let sy := (h.apply 3).sin hr
  .rows
    (.vector4 .one .zero .zero .zero)
    (.vector4 .zero ((a.neg.mul cy).mul sx) (cy.mul cx) ((a.neg.mul sy).mul cx))
    (.vector4 .zero ((a.mul cy).mul cx) (cy.mul sx) ((a.neg.mul sy).mul sx))
    (.vector4 .zero .zero sy (a.mul cy))

end Tor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
