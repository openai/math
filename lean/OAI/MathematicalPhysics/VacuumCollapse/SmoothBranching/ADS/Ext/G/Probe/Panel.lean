module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Probe.Knocks
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Probe.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Metre.Acoustics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Respond.Surf

/-!
# The flow of variations

Fix the aim of the probe (solo or guest), label and base command.
This determines our flow (to apply separation). Here we set up
analytic observation of the responses. The `Mic` tests are continuous
linear operations on real reports with the given profile structure,
taking values in a Cartesian space. This will include sector projections
and jet extraction at a point.

We show:

* A finite-dimensional equation tested by these operations on
  shifted responses leads to a lamp. Consequently the splitting
  procedure will preserve the corresponding chain rule.
* This is particularly simple in the case of an affine equation:
  each response component must satisfy the corresponding linear
  equation.
* We apply this to various constraints (symmetry, slicing, collar,
  true periods). This gives `Mounted.decent`; after imposing tone
  hypotheses, the slicing and gauge equations give `Mounted.single`
  and `Mounted.calm`.
* To have readiness to split in the sense of `Probe.Split`, we only
  need to check the nonlinear rows (even just their linearization)
  and a diagonal-frequency condition: see `Mounted.ready`. Indeed,
  by the argument of `Diagonal.ready`, it suffices to rule out
  nonzero kernel elements with no one-sided signals in the collar
  gauge field `y`; once we have differentiated equations for that
  field, for the metric and for the optical action, kernel criteria
  from each of the three solvers apply in sequence.
* Diagonal frequencies come directly from equivariance
  (`Mounted.diagonal_one`, etc.).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Probe

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section

open ZoomCalc Respond Profile Bell Metre
open scoped FastAdd Metre.Quick

variable [Zoom]

/-- Fixed setting of the probe. -/
structure Panel where
  d : Day
  c : Scope
  j : Label K
  W : Cmd K

namespace Panel

variable (p : Panel)

abbrev concert := p.c.concert

abbrev F := p.d.act p.concert p.j

abbrev home := p.F p.W

abbrev CmdShift {X} (q : Ang) := @Cmd.shift _ X (p.c.shift q)

abbrev move {X} (q : Ang) := @Report.shift _ X (p.c.shift q)

abbrev Fit := Ordered p.d p.concert p.j (F := K)

/-- Commands we vary: arbitrary allowed wall inputs, retaining
the tail (soft commands) and tiling. -/
structure Range (U : Cmd K) : Prop where
  fit : p.Fit U
  tiled : U.Tiled p.d
  tail : U.2 = p.W.2

end Panel

variable {p : Panel}

/-- Ready setting. The base command and response do not see
the shifts (on the apertures). Later we will work with a solo
panel at zero or a guest panel with guest-free base command. -/
structure Mounted (p : Panel) : Prop where
  day : p.d.Sound
  big : 10^200 ≤ p.d.k
  valid : p.d.Valid p.concert p.j
  clear : Clear p.d p.c p.j
  wall : (p.d.wallPrism p.concert p.j).Good (yardM p.concert)
  fit : p.Fit p.W
  tiled : p.W.Tiled p.d
  shift (q) : (p.CmdShift q p.W).Same p.d p.W
  home (q) : p.move q p.home = p.home

theorem Mounted.works [Respond.Theory] (h : Mounted p) : Works p.d p.concert p.j :=
  Respond.Theory.works h.day h.big h.valid

variable [Profile.Theory]

namespace Panel
variable (p)

abbrev scale := p.d.scale p.concert p.j
abbrev roll := p.d.roll p.concert p.j
abbrev palette := p.d.palette p.concert p.j

/-- Real directions of the probe: admissible wall inputs. -/
def dirs : Submodule K (Cmd K) where
  carrier := {u | u ∈ p.scale.space ∧ u.Tiled p.d ∧ u.2 = 0}
  zero_mem' := ⟨p.scale.space.zero_mem, Cmd.wired_tiled.zero, rfl⟩
  add_mem' := fun ha hb => ⟨p.scale.space.add_mem ha.1 hb.1, Cmd.wired_tiled.add ha.2.1 hb.2.1,
    (congrArg₂ (· + ·) ha.2.2 hb.2.2).trans (add_zero _)⟩
  smul_mem' := fun r _ ha => ⟨p.scale.space.smul_mem r ha.1, Cmd.wired_tiled.smul r ha.2.1,
    smul_eq_zero_of_right r ha.2.2⟩

/-- Oriented variations in these directions, followed by any
angle shifts in the scope of the probe. -/
def flow : Flow (Cmd KC) Ang (Report KC) :=
  .variations (pigment p.roll) (· ∈ pigment p.dirs) p.move p.F p.W

variable {p} {u : Cmd KC}

theorem valid_mem (h : p.flow.valid u) : u ∈ p.palette :=
  ⟨h.1.1,h.2.1⟩

theorem bar_valid (h : p.flow.valid u) : p.flow.valid (Tint.bar u) :=
  bar_mem_pigment h

theorem bar_mem {R} (h : R ∈ p.flow.space) : Tint.bar R ∈ p.flow.space :=
  bar_mem_pigment h

theorem mk_valid (h : u ∈ p.palette) (t : u.Tiled p.d) (e : u.2 = 0) : p.flow.valid u :=
  let ⟨r,i⟩ := Cmd.dyed_tiled.mp t
  ⟨⟨h.1,r,(congrArg Tint.re e).trans Tint.re_zero⟩,⟨h.2,i,(congrArg Tint.im e).trans Tint.im_zero⟩⟩

theorem spun_mem {r R} (h : Spun p.d p.concert p.j r R) : R ∈ p.flow.space :=
  ⟨h.re.roll,h.im.roll⟩

theorem spun {R} (h : R ∈ p.flow.space) : ∃ r, Spun p.d p.concert p.j r R :=
  let ⟨_,a⟩ := Skein.of_roll h.1
  let ⟨_,b⟩ := Skein.of_roll h.2
  ⟨_,.of_parts (a.mono (min_le_left ..)) (b.mono (min_le_right ..))⟩

end Panel

namespace Mounted
variable (h : Mounted p)
include h

theorem roll {R : Report K} (e : R ∈ p.roll) (q : Ang) : p.move q R ∈ p.roll :=
  let ⟨_,s⟩ := Skein.of_roll e
  Skein.roll ⟨h.clear.console.shift s.toHemline q, fun _ _ =>
    ⟨fun _ => s.off.yard _, fun _ => s.off.ice _, fun _ => s.off.reel _⟩⟩

theorem move {R : Report KC} (e : R ∈ p.flow.space) (q : Ang) : p.move q R ∈ p.flow.space :=
  ⟨h.roll e.1 q,h.roll e.2 q⟩

theorem toroidal {R : Report KC} (e : R ∈ p.flow.space) : Toroidal R :=
  let ⟨_,s⟩ := Panel.spun e
  h.clear.toroidal s.toHemline s.off

variable [Respond.Theory]

theorem scroll : Scroll p.scale p.d.tickCost 0 p.F p.roll :=
  h.day.act_scroll h.big h.valid

omit [Profile.Theory] in
theorem spun {U} (e : p.Fit U) : Spun p.d p.concert p.j 0 (p.F U) :=
  h.day.spun h.big h.valid e

variable [ArcTheory]

variable {u v w : Cmd KC} {a b c : ℝ}

theorem v1 (hu : Allowed p.d p.concert p.j a u) :
    Spun p.d p.concert p.j (a - p.d.tickCost) (var1 p.F p.W u) :=
  h.day.skein_v1 h.big h.valid.visible h.fit hu

theorem v2 (hv : Allowed p.d p.concert p.j a v) (hw : Allowed p.d p.concert p.j b w) :
    Spun p.d p.concert p.j (a + b - 2 * p.d.tickCost) (var2 p.F p.W v w) :=
  h.day.skein_v2 h.big h.valid.visible h.fit hv hw

theorem v3 (hu : Allowed p.d p.concert p.j a u) (hv : Allowed p.d p.concert p.j b v)
    (hw : Allowed p.d p.concert p.j c w) :
    Spun p.d p.concert p.j (a + b + c - 3 * p.d.tickCost) (var3 p.F p.W u v w) :=
  h.day.skein_v3 h.big h.valid.visible h.fit hu hv hw

theorem regular : p.flow.Regular where
  one hu :=
    let ⟨_,a⟩ := Order.of_pigment (Panel.valid_mem hu)
    h.move (Panel.spun_mem (h.v1 a))
  two hv hw :=
    let ⟨_,a⟩ := Order.of_pigment (Panel.valid_mem hv)
    let ⟨_,b⟩ := Order.of_pigment (Panel.valid_mem hw)
    h.move (Panel.spun_mem (h.v2 a b))
  three hu :=
    let ⟨_,a⟩ := Order.of_pigment (Panel.valid_mem (hu 0))
    let ⟨_,b⟩ := Order.of_pigment (Panel.valid_mem (hu 1))
    let ⟨_,c⟩ := Order.of_pigment (Panel.valid_mem (hu 2))
    h.move (Panel.spun_mem (h.v3 a b c))

theorem triadic : Triadic p.F p.W p.scale.space :=
  h.day.triad h.big h.valid h.fit

end Mounted

/-! ## Observation -/

open Flow Filter

namespace Panel

/-- An observation, with arbitrary loss. -/
def Read (p : Panel) {X : Type} [AddCommGroup X] [Module K X] [Prices X] (J : Report K → X) :=
  ∃ l, Mic p.roll l J

end Panel

section
variable {X Y : Type} [AddCommGroup X] [Module K X] [Prices X]
  [AddCommGroup Y] [Module K Y] [Prices Y]

variable {J : Report K → X} {M : Report K → Y}

namespace Panel.Read

theorem lin (h : p.Read J) : LinOn p.roll J :=
  let ⟨_,a⟩ := h
  a.toLinOn

theorem zero [PriceGroup X] : p.Read (fun _ => (0 : X)) :=
  ⟨0, ⟨⟨fun _ _ => (add_zero _).symm, fun _ _ => (smul_zero _).symm⟩, fun _ _ => .zero⟩⟩

theorem pair (h : p.Read J) (k : p.Read M) : p.Read (fun R => (J R, M R)) := by
  obtain ⟨i,j⟩ := h
  obtain ⟨n,m⟩ := k
  exact ⟨max i n, {
    add := fun a b => Prod.ext (j.add a b) (m.add a b)
    smul := fun r a => Prod.ext (j.smul r a) (m.smul r a)
    listens := fun a b =>
      ⟨(j.listens a b).mono (sub_le_sub_left (le_max_left ..) _),
       (m.listens a b).mono (sub_le_sub_left (le_max_right ..) _)⟩ }⟩

theorem shift (h : p.Read J) (g : Mounted p) (q) :
    p.Read (fun R => J (p.move q R)) :=
  let ⟨_,j⟩ := h
  ⟨_, {
    add := fun a b => j.add (g.roll a q) (g.roll b q)
    smul := fun r a => j.smul r (g.roll a q)
    listens := fun a b => j.listens (g.roll a q)
      ⟨fun _ => b.1 _, fun _ => b.2.1 _, fun _ => b.2.2 _⟩ }⟩

theorem map [Arcs X] [Cart X] [Arcs Y] [Cart Y] (h : p.Read J)
    (f : X → Y) (e : IsLinearMap K f) :
    p.Read (fun R => f (J R)) := by
  obtain ⟨i,j⟩ := h
  obtain ⟨q,c⟩ := exists_price (fun n => f (Cart.unit n))
  refine ⟨i-q, {
    add := fun a b => by rw [j.add a b, e.map_add]
    smul := fun r a => by rw [j.smul r a, e.map_smul]
    listens := ?_ }⟩
  classical
  let := Fintype.ofFinite (Cart.Index X)
  intro r x a b
  rw [← Cart.sum_coord (J x), ← sub_add, show f = ⇑(e.mk' f) from rfl, map_sum]
  refine Price.sum fun n _ => ?_
  rw [map_smul]
  exact (Cart.price_iff.mp (j.listens a b) n).smul (c n)

theorem sub [Arcs X] [Cart X] (h : p.Read J) {J' : Report K → X} (k : p.Read J') :
    p.Read (fun R => J R - J' R) :=
  (h.pair k).map (fun x => x.1 - x.2)
    ⟨fun _ _ => add_sub_add_comm .., fun _ _ => (smul_sub ..).symm⟩

end Panel.Read

variable [Arcs X] [Cart X] [Arcs Y] [Cart Y]

namespace Panel

abbrev vary (p : Panel) (u : Fin 3 → Cmd KC) (t : Six K) := p.W + sixMap u t

theorem six_space {u : Fin 3 → Cmd KC} (hu : ∀ i, p.flow.valid (u i)) (t) :
    sixMap u t ∈ p.scale.space :=
  (sixMap_mem p.dirs hu t).1

end Panel

namespace Mounted
variable (h : Mounted p)
include h
variable {u : Fin 3 → Cmd KC}

theorem vary (hu : ∀ i, p.flow.valid (u i)) :
    ∀ᶠ t in nhdsZ 0, p.Range (p.vary u t) := by
  obtain ⟨r,a⟩ := Scale.range_small (Panel.six_space hu) p.d.tickCost
  refine mem_nhdsZ_iff.mpr ⟨r, fun t ht => ?_⟩
  rw [sub_zero] at ht
  have k := sixMap_mem p.dirs hu t
  exact ⟨p.scale.add h.fit (a t ht), Cmd.wired_tiled.add h.tiled k.2.1,
    (congrArg (p.W.2 + ·) k.2.2).trans (add_zero _)⟩

variable [Respond.Theory] [ArcTheory]

theorem session (hu : ∀ i, p.flow.valid (u i)) (j : p.Read J) :
    Session p.F p.W J (sixMap u) :=
  let ⟨_,a⟩ := j
  h.scroll.session a h.fit (Panel.six_space hu)

private theorem six_iter {u : Fin 3 → Cmd KC} (hu : ∀ i, p.flow.valid (u i))
    (n : ℕ) (v : Fin n → Six K) :
    iterZ n p.F p.W (sixMap u ∘ v) ∈ p.roll := by
  choose r k using (show ∀ i, ∃ r, p.scale.fits r (sixMap u (v i)) from
    fun _ => Panel.six_space hu _)
  exact (h.scroll.iter n k).mem h.fit

variable {A Z : Type} [Tint A X] [Hue X A]

/-- A function in six real parameters agreeing with an observation
records the oriented variations, through order three. -/
theorem records (j : p.Read J) (hu : ∀ i, p.flow.valid (u i)) {q} {g : Six K → X}
    (e : g =ᶠ[nhdsZ 0] fun t => J (p.move q (p.F (p.vary u t)))) :
    p.flow.Records u q (tint J) g :=
  let k := j.shift h q
  record k.lin (h.six_iter hu)
    (fun n v => (iterZ_congr e n v).trans ((h.session hu k).iter n v)) (fun _ => rfl)

variable [Tint Z Y] [Hue Y Z]
  [AddCommGroup A] [Module KC A] [Tint.Plus A X] [Tint.Turns A X]
  [AddCommGroup Z] [Module KC Z] [Tint.Plus Z Y] [Tint.Turns Z Y]

/-- A finite-dimensional test gives a lamp for the probe. -/
theorem light (j : p.Read J) (m : p.Read M) {g : X → Y}
    (hg : HolAt g (J p.home))
    (e : ∀ U, p.Range U → ∀ q, g (J (p.move q (p.F U))) = M (p.move q (p.F U))) :
    p.flow.Lit (testing (tint J) (tint M) g (J p.home)) := by
  refine Flow.light j.lin.tinted m.lin.tinted hg (fun u hu q => ?_)
  refine ⟨_, (h.session hu (j.shift h q)).hol, ?_, h.records j hu .rfl, h.records m hu ?_⟩
  · rw [map_zero, add_zero]
    exact congrArg J (h.home q)
  · exact (h.vary hu).mono fun _ a => e _ a q

end Mounted
end

/-! ## The affine case -/

namespace Panel

/-- Real admissible report preserving all affine constraints tested
by our observations. -/
structure Loose (p : Panel) (v : Report K) : Prop where
  mem : v ∈ p.roll
  affine {M : Report K → K} : p.Read M →
    ∀ a, (∀ U, p.Range U → ∀ q, M (p.move q (p.F U)) = a) → M v = 0

namespace Loose
variable {v : Report K}

theorem spun (hv : p.Loose v) : ∃ r, Spun p.d p.concert p.j r v :=
  Skein.of_roll hv.mem

variable {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  {J M : Report K → X}

theorem zero (hv : p.Loose v) (m : p.Read M) (a)
    (e : ∀ U, p.Range U → ∀ q, M (p.move q (p.F U)) = a) : M v = 0 := by
  apply Cart.coord.injective
  rw [map_zero]
  funext i
  exact hv.affine (m.map (fun x => Cart.coord x i)
    ⟨fun x y => congrFun (map_add Cart.coord x y) i,
     fun r x => congrFun (map_smul Cart.coord r x) i⟩)
    (Cart.coord a i) fun U h q => congrArg (fun x => Cart.coord x i) (e U h q)

theorem eq (hv : p.Loose v) (j : p.Read J) (m : p.Read M)
    (e : ∀ U, p.Range U → ∀ q, J (p.move q (p.F U)) = M (p.move q (p.F U))) :
    J v = M v :=
  sub_eq_zero.mp (hv.zero (j.sub m) 0 (fun _ a q => sub_eq_zero.mpr (e _ a q)))

end Loose
end Panel

omit [Profile.Theory] [Zoom] in
private theorem Source.zero {R Z : Type} [AddCommGroup Z] {g : Lamp R Z}
    (s : Source R) (bar : R → R)
    (hb : ∀ v w, g.B v w = 0) (ht : ∀ u v w, g.T u v w = 0) :
    s.force bar g = 0 := by
  cases s <;> simp [Source.force, trioForce, hb, ht]

/-- The real and imaginary parts of a component of the split
satisfy all linear constraints coming from differentiation of
fixed affine constraints on the shifted responses. These are
just a special case of the lamp construction: to carry out this
reduction we only need scalar-valued tests (the general case
follows by linearity on Cartesian spaces). -/
theorem Mounted.loose [Respond.Theory] [ArcTheory] (h : Mounted p)
    {R s} (k : p.flow.Rule R s) :
    p.Loose (Tint.re R) ∧ p.Loose (Tint.im R) := by
  have aux {M : Report K → K} (m : p.Read M) (a)
      (e : ∀ U, p.Range U → ∀ q, M (p.move q (p.F U)) = a) : tint M R = 0 := by
    have ha : HolAt (fun _ : K => a) 0 := .const _
    have l := k.eqn (h.light .zero m ha (fun U hr q => (e U hr q).symm))
    rw [show tint (fun _ : Report K => (0 : K)) = (fun _ => 0) by
      funext; apply Tint.ext <;> simp [tint]] at l
    rw [s.zero _ (fun _ _ => (ha.var2_left 0).map_zero)
      (fun _ _ _ => (ha.var3_left 0 0).map_zero)] at l
    exact (sub_eq_zero.mp l).trans ha.var1_linear.map_zero
  exact ⟨⟨k.mem.1, fun m a e => by simpa [tint] using congrArg Tint.re (aux m a e)⟩,
    ⟨k.mem.2, fun m a e => by simpa [tint] using congrArg Tint.im (aux m a e)⟩⟩

/-! ## Observation through angle operations -/

namespace Panel

/-- An angle-dependent observation. -/
structure Channel (p : Panel) {X X₀ : Type} [AddCommGroup X] [Module K X] [Prices X]
    [Reps X X₀] (J : Report K → Ang → X) : Prop where
  read : p.Read J
  torus {R} : R ∈ p.roll → Torus (J R)

namespace Channel
open scoped RealArith

variable {X X₀ : Type} [AddCommGroup X] [Module K X] [Prices X] [Reps X X₀]
  {J : Report K → Ang → X}

@[elab_without_expected_type]
theorem eval (j : p.Channel J) (θ) : p.Read (fun R => J R θ) :=
  let ⟨_,m⟩ := j.read
  ⟨_, ⟨⟨fun a b => congrFun (m.add a b) θ, fun r a => congrFun (m.smul r a) θ⟩,
    fun a b => m.listens a b θ⟩⟩

variable [Arcs X] [Cart X] [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀]

section
variable {Y Y₀ : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Reps Y Y₀]
  [Arcs Y] [Cart Y] [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀]

theorem project_field (j : p.Channel J) (f : X →ₗ[K] Y)
    (b : ∀ {t x}, Price t x → Price t (f x)) :
    p.Channel (fun R θ => f (J R θ)) :=
  let ⟨_,m⟩ := j.read
  ⟨⟨_, {
    add := fun a c => by rw [m.add a c]; exact funext fun _ => map_add f ..
    smul := fun r a => by rw [m.smul r a]; exact funext fun _ => map_smul f ..
    listens := fun a c θ => b (m.listens a c θ) }⟩,
    fun a => (j.torus a).linear f⟩

variable {B : Report K → Ang → X × Y}

@[elab_without_expected_type]
theorem fst (j : p.Channel B) : p.Channel (fun R θ => (B R θ).1) :=
  j.project_field (.fst ..) fun k => k.1

@[elab_without_expected_type]
theorem snd (j : p.Channel B) : p.Channel (fun R θ => (B R θ).2) :=
  j.project_field (.snd ..) fun k => k.2

end

theorem gap (j : p.Channel J) {M} (m : p.Channel M) (a : K) :
    p.Channel (fun R => J R - a • M R) := by
  obtain ⟨b,hb⟩ := exists_price a
  obtain ⟨l,u⟩ := j.read
  obtain ⟨n,v⟩ := m.read
  refine ⟨⟨max l (n-b), ⟨⟨?_,?_⟩, ?_⟩⟩, fun k => (j.torus k).sub
    ((m.torus k).linear (LinearMap.lsmul K X a))⟩
  · intro _ _ c d
    rw [u.add c d, v.add c d, smul_add, add_sub_add_comm]
  · intro _ r c
    rw [u.smul r c, v.smul r c, smul_sub, smul_comm a]
  · intro t _ c d
    exact ((u.listens c d).mono (sub_le_sub_left (le_max_left ..) _)).sub
      ((hb.smul (v.listens c d)).mono (by rarith [le_max_right l (n-b)]))

variable [IntegrationTheory] [GenericTheory]
attribute [local irreducible] Profile.avg

@[elab_without_expected_type]
theorem mean (j : p.Channel J) : p.Read (fun R => avg (J R)) :=
  let ⟨_,m⟩ := j.read
  ⟨_, {
    add := fun a b => by rw [m.add a b, map_add]
    smul := fun r a => by rw [m.smul r a, map_smul]
    listens := fun a b => price_avg (j.torus a).lift (m.listens a b) }⟩

@[elab_without_expected_type]
theorem project (j : p.Channel J) (s θ) : p.Read (fun R => slice s (J R) θ) :=
  let ⟨_,m⟩ := j.read
  ⟨_, {
    add := fun a b => by rw [m.add a b, map_add]; rfl
    smul := fun r a => by rw [m.smul r a, map_smul]; rfl
    listens := fun a b => price_slice (j.torus a).lift (m.listens a b) s θ }⟩

end Channel
end Panel

namespace Mounted

private theorem field
    {X X₀ Y Y₀ : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    [Reps X X₀] [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀]
    [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
    [Reps Y Y₀] [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀]
    {F : Report K → Ang → X → Y} (l : IsLinearMap K F)
    {M : Mesh X} {a : Profile.Prism X} (g : a.Good M)
    (pat : ∀ {R t}, Spun p.d p.concert p.j t R → Pat M a t (F R))
    (zero : ∀ {R}, R.Neutral p.d → ∀ θ x, x ∉ M.s → F R θ x = 0)
    (x) :
    p.Channel (fun R θ => F R θ x) := by
  refine ⟨⟨0, {
    add := fun _ _ => funext fun θ => congrFun (congrFun (l.map_add ..) θ) x
    smul := fun _ _ => funext fun θ => congrFun (congrFun (l.map_smul ..) θ) x
    listens := ?_ }⟩, ?_⟩
  · intro _ _ c d θ
    have k := Skein.of_price c d
    rw [sub_zero]
    by_cases e : x ∈ M.s
    · exact (pat k).price 0 trivial _ _ e
    · dsimp only; rw [zero k.off θ _ e]; exact .zero
  · intro _ c
    obtain ⟨_,k⟩ := Skein.of_roll c
    by_cases e : x ∈ M.s
    · exact (pat k).torus g (Set.mem_univ 0) e
    · simp_rw [zero k.off _ _ e]; exact .zero

variable (h : Mounted p)
include h

@[elab_without_expected_type]
theorem yard (x) : p.Channel (fun R θ => R.1 θ x) :=
  field (F := fun R => R.1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ h.clear.yard
    (fun k => k.yard) (fun k => k.yard) x

@[elab_without_expected_type]
theorem y (x) : p.Channel (fun R θ => R.y θ x) :=
  (h.yard x).fst

@[elab_without_expected_type]
theorem m (x) : p.Channel (fun R θ => R.m θ x) :=
  (h.yard x).snd

@[elab_without_expected_type]
theorem ice (x) : p.Channel (fun R θ => R.2.1 θ x) :=
  field (F := fun R => R.2.1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ h.clear.ice
    (fun k => k.ice) (fun k => k.ice) x

@[elab_without_expected_type]
theorem g (x) : p.Channel (fun R θ => R.g θ x) :=
  (h.ice x).fst

@[elab_without_expected_type]
theorem E (x) : p.Channel (fun R θ => R.E θ x) :=
  (h.ice x).snd.fst

@[elab_without_expected_type]
theorem ξ (x) : p.Channel (fun R θ => R.ξ θ x) :=
  (h.ice x).snd.snd

@[elab_without_expected_type]
theorem reel (x) : p.Channel (fun R θ => R.2.2 θ x) :=
  field (F := fun R => R.2.2) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ h.clear.reel
    (fun k => k.reel) (fun k => k.reel) x

@[elab_without_expected_type]
theorem a (x) : p.Channel (fun R θ => R.a θ x) :=
  (h.reel x).fst

@[elab_without_expected_type]
theorem O (x) : p.Channel (fun R θ => R.O θ x) :=
  (h.reel x).snd

end Mounted

/-! ## Linear constraints -/

/-- Linear part of the metric difference from stencil. -/
def gap {F : Type} [Sub F] [SMul K F] (R : Report F) (x : KV 4) (θ : Ang) :=
  R.g θ x - yardCurtain x • R.m θ x

@[elab_without_expected_type]
theorem Mounted.gap (h : Mounted p) (x) : p.Channel (fun R => gap R x) :=
  (h.g x).gap (h.m x) _

namespace Panel.Range
variable [Respond.Theory] (h : Mounted p) {U} (a : p.Range U)

include a
section
omit [Profile.Theory]

omit [Respond.Theory] in
theorem β : U.β = p.W.β := congrArg Prod.fst a.tail

omit [Respond.Theory] in
theorem opt_tail : U.a = p.W.a := congrArg (fun v => v.2.1) a.tail

omit [Respond.Theory] in
theorem q : U.q = p.W.q := congrArg (fun v => v.2.2) a.tail

include h

theorem returns : Returns p.d p.concert p.j U (p.F U) :=
  h.works.reply a.fit

theorem reply_tiled : (p.F U).Tiled p.d :=
  (a.returns h).tiled a.tiled

end

include h

theorem roll : p.F U ∈ p.roll :=
  (h.spun a.fit).roll

end Panel.Range

namespace Panel.Loose

open scoped Matrix

variable [Respond.Theory] {v} (hv : p.Loose v) (h : Mounted p)
include hv h

theorem tiled : v.Tiled p.d where
  yard θ _ j x := hv.eq ((h.yard _).eval θ) ((h.yard x).eval θ)
    (fun _ a _ => (a.reply_tiled h).yard _ j _)
  ice θ _ j x := hv.eq ((h.ice _).eval θ) ((h.ice x).eval θ)
    (fun _ a _ => (a.reply_tiled h).ice _ j _)
  reel θ _ j x := hv.eq ((h.reel _).eval θ) ((h.reel x).eval θ)
    (fun _ a _ => (a.reply_tiled h).reel _ j _)

theorem skew (θ x) (hx : x ∈ Yard) : Drum.skew (v.y θ x) = v.y θ x :=
  let j := (h.y x).eval θ
  hv.eq (j.map Drum.skew Drum.skewLinear.isLinear) j (fun _ a _ => (a.returns h).collar.skew _ _ hx)

theorem symm (θ x) (hx : x ∈ p.d.booth.Ice p.d.ret) : (v.g θ x).IsSymm :=
  let j := (h.g x).eval θ
  hv.eq (j.map Matrix.transpose ⟨fun _ _ => rfl, fun _ _ => rfl⟩) j
    (fun _ a _ => (a.returns h).symm _ _ hx)

theorem ein_symm (θ x) (hx : x ∈ p.d.booth.Ice p.d.ret) : (v.E θ x).IsSymm :=
  let j := (h.E x).eval θ
  hv.eq (j.map Matrix.transpose ⟨fun _ _ => rfl, fun _ _ => rfl⟩) j
    (fun _ a _ => (a.returns h).ein_symm _ _ hx)

omit [Respond.Theory] in
private theorem through_of {k} (e : ∀ U, p.Range U → Through p.d k (p.F U)) :
    Through p.d k v where
  g θ x a b := hv.eq ((h.g x).eval θ) ((h.m x).eval θ) (fun _ i _ => (e _ i).g _ _ a b)
  E θ x a b := hv.zero ((h.E x).eval θ) 0 (fun _ i _ => (e _ i).E _ _ a b)
  ξ θ x a b := hv.zero ((h.ξ x).eval θ) 0 (fun _ i _ => (e _ i).ξ _ _ a b)

theorem through : Through p.d (1/4) v :=
  hv.through_of h (fun _ a => (a.returns h).through)

theorem deep (e : p.W = 0) : Through p.d 1 v :=
  hv.through_of h fun _ a => (a.returns h).deeper ⟨by norm_num,le_rfl⟩
    (fun _ _ _ => by rw [a.β, e]; rfl)

theorem soft (θ ρ z) (hz : z ∈ p.d.booth.Reel p.d.ret) : v.O θ z = v.O ρ z :=
  hv.eq ((h.O z).eval θ) ((h.O z).eval ρ) fun _ a _ =>
    ((a.returns h).soft _ _ hz).trans ((a.returns h).soft _ _ hz).symm

variable [IntegrationTheory] [GenericTheory]

attribute [local irreducible] Profile.avg

theorem avg_a (z) (hz : z ∈ p.d.booth.Reel p.d.ret) : average v.a z = 0 :=
  hv.zero (h.a z).mean (p.d.seed.a z + p.W.a z) fun _ a q =>
    (((h.a z).torus (a.roll h)).avg_translate (p.c.shift q)).trans
      (a.opt_tail ▸ (a.returns h).avg_a z hz)

theorem avg_ξ (x) (hx : x ∈ p.d.booth.Ice p.d.ret) : average v.ξ x = 0 :=
  hv.zero (h.ξ x).mean 0 fun _ a q =>
    (((h.ξ x).torus (a.roll h)).avg_translate (p.c.shift q)).trans
      ((a.returns h).sliced.zero x hx)

omit [Profile.Theory] [Respond.Theory] [IntegrationTheory] [GenericTheory] hv h in
private theorem split_gap (d : Day) (R : Report K) (x) :
    gap R x = (fun θ => (R.g - stencil d R.m) θ x) + (fun _ => stencil d 0 0 x) := by
  funext θ
  simp only [gap, Pi.sub_apply, Pi.add_apply, stencil, Pi.zero_apply, smul_sub, smul_zero]
  abel

theorem avg_gap (x) (hx : x ∈ p.d.booth.Ice p.d.ret) : avg (gap v x) = 0 := by
  refine hv.zero (h.gap x).mean (p.W.β x + stencil p.d 0 0 x) fun U a q =>
    (((h.gap x).torus (a.roll h)).avg_translate (p.c.shift q)).trans ?_
  rw [split_gap p.d, map_add, avg_const, ← a.β]
  exact congrArg (· + _) ((a.returns h).avg_g x hx)

theorem gauge (s : Signal) (hs : s ≠ .low) (θ x) (hx : x ∈ p.d.booth.Ice p.d.ret) :
    slice s (gap v x) θ *ᵥ p.d.stem s x = 0 := by
  refine hv.zero (((h.gap x).project s θ).map (· *ᵥ p.d.stem s x)
    ⟨fun _ _ => Matrix.add_mulVec .., fun _ _ => Matrix.smul_mulVec ..⟩) 0 ?_
  intro U a q
  change slice s (fun ρ => gap (p.F U) x (ρ + _)) θ *ᵥ _ = _
  rw [slice_translate, split_gap p.d, map_add, slice_const, ite_eq_right hs, add_zero]
  exact (a.returns h).gauge s hs _ x hx

omit [Profile.Theory] [Respond.Theory] [IntegrationTheory] [GenericTheory] hv h in
private theorem linear_sym (u : KV 4) : IsLinearMap K (EE.sym u) where
  map_add _ _ := Matrix.ext fun _ _ => by
    simp only [EE.sym, Matrix.of_apply, Matrix.add_apply, Pi.add_apply, mul_add, add_mul]
    rw [add_add_add_comm]
  map_smul r _ := Matrix.ext fun _ _ => by
    simp only [EE.sym, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm _ r, mul_assoc, mul_add]

theorem sliced : Respond.Sliced p.d (p.d.booth.Ice p.d.ret) v.E v.ξ where
  zero := hv.avg_ξ h
  jump s hs θ x hx := by
    let t := p.d.g x *ᵥ p.d.stem s x
    apply eq_neg_iff_add_eq_zero.mp
    refine hv.eq ((h.E x).project s θ)
      ((((h.ξ x).project s θ).map _ (linear_sym t)).map Neg.neg
        ⟨fun _ _ => neg_add .., fun _ _ => (smul_neg ..).symm⟩)
      ?_
    intro U a q
    change slice s (fun ρ => (p.F U).E (ρ + p.c.shift q) x) θ =
      -EE.sym t (slice s (fun ρ => (p.F U).ξ (ρ + p.c.shift q) x) θ)
    rw [slice_translate s (fun ρ => (p.F U).E ρ x),
      slice_translate s (fun ρ => (p.F U).ξ ρ x)]
    exact eq_neg_iff_add_eq_zero.mpr ((a.returns h).sliced.jump s hs _ x hx)

end Panel.Loose

/-! ## Constraints on a component -/

section
omit [Profile.Theory]

open scoped Matrix

private theorem half : (2:KC)⁻¹ = KC.ofK ((2:K)⁻¹) := by simp

private theorem skew_parts (a : Paint KC) :
    Tint.re (Drum.skew a) = Drum.skew (Tint.re a) ∧
    Tint.im (Drum.skew a) = Drum.skew (Tint.im a) := by
  constructor
  · refine funext fun i => Matrix.ext fun j k => ?_
    change KC.re (Drum.sk (a i) j k) = Drum.sk (Matrix.of fun r s => (a i r s).re) j k
    simp only [Drum.sk,Drum.form,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.of_apply, half]
    simp [-KC.ofK_inv, apply_ite KC.re, apply_ite KC.im]
  · refine funext fun i => Matrix.ext fun j k => ?_
    change KC.im (Drum.sk (a i) j k) = Drum.sk (Matrix.of fun r s => (a i r s).im) j k
    simp only [Drum.sk,Drum.form,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.of_apply, half]
    simp [-KC.ofK_inv, apply_ite KC.re, apply_ite KC.im]

private theorem mul_parts (a : Sq 4 KC) (t : KV 4) :
    Tint.re (a *ᵥ Tint.wash t) = Tint.re a *ᵥ t ∧
    Tint.im (a *ᵥ Tint.wash t) = Tint.im a *ᵥ t := by
  have r (j) : (Tint.wash t j).re = t j := Tint.re_wash (t j)
  have b (j) : (Tint.wash t j).im = 0 := Tint.im_wash (t j)
  constructor
  · funext i
    change KC.re (∑ j, a i j * Tint.wash t j) = ∑ j, (a i j).re * t j
    simp [r,b]
  · funext i
    change KC.im (∑ j, a i j * Tint.wash t j) = ∑ j, (a i j).im * t j
    simp [r,b]

private theorem sym_parts (t : KV 4) (g : Sq 4 K) (x : Col 4 KC) :
    let y := EE.sym (Tint.wash g *ᵥ Tint.wash t) x
    Tint.re y = EE.sym (g *ᵥ t) (Tint.re x) ∧
    Tint.im y = EE.sym (g *ᵥ t) (Tint.im x) := by
  obtain ⟨r,b⟩ := mul_parts (Tint.wash g) t
  rw [Tint.re_wash] at r
  rw [Tint.im_wash, Matrix.zero_mulVec] at b
  let z := Tint.wash g *ᵥ Tint.wash t
  have hr i : (z i).re = (g *ᵥ t) i := congrFun r i
  have hb i : (z i).im = 0 := congrFun b i
  constructor
  · refine Matrix.ext fun i j => ?_
    change KC.re (z i * x j + x i * z j) = _
    simp [hr,hb]
    rfl
  · refine Matrix.ext fun i j => ?_
    change KC.im (z i * x j + x i * z j) = _
    simp [hr,hb]
    rfl

variable {X Y : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]

/-- No signal active with equal layers. -/
def Dry (f : Ang → X) : Prop :=
  ∀ s : Signal, s true = s false → ∀ θ, slice s f θ = 0

namespace Dry

variable {f : Ang → X}

theorem gap (hf : Dry f) {g : Ang → X} (hg : Dry g) (c : K) :
    Dry (f - c • g) := by
  intro s hs θ
  rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, hf _ hs _, hg _ hs _, smul_zero, sub_self]

theorem map (hf : Dry f) (L : X →ₗ[K] Y) : Dry (fun θ => L (f θ)) := by
  intro s hs θ
  rw [← map_slice, hf _ hs _, map_zero]

@[elab_without_expected_type]
theorem fst {g : Ang → X × Y} (h : Dry g) : Dry (fun θ => (g θ).1) := h.map (.fst ..)

@[elab_without_expected_type]
theorem snd {g : Ang → X × Y} (h : Dry g) : Dry (fun θ => (g θ).2) := h.map (.snd ..)

variable [Tint X Y] [Tint.Plus X Y] [Tint.Via K X Y]

@[elab_without_expected_type]
theorem re (hf : Dry f) : Dry (fun θ => Tint.re (f θ)) :=
  (hf.map (Tint.axes K X).toLinearMap).fst

@[elab_without_expected_type]
theorem im (hf : Dry f) : Dry (fun θ => Tint.im (f θ)) :=
  (hf.map (Tint.axes K X).toLinearMap).snd

end Dry

end

open scoped Matrix

variable [Respond.Theory]

namespace Panel.Loose

variable [IntegrationTheory] [GenericTheory] {v} (hv : p.Loose v) (h : Mounted p)
include hv h

theorem single_gauge (θ) {x} (hx : x ∈ p.d.booth.Ice p.d.ret)
    (i : Dry (fun ρ => v.2.1 ρ x)) (j : Dry (fun ρ => v.1 ρ x)) :
    gap v x θ *ᵥ p.d.booth.T x = 0 := by
  have b : Dry (gap v x) := i.fst.gap j.snd _
  rw [← sum_slice_apply (gap v x), Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases e : s true = s false
  · rw [b _ e, Matrix.zero_mulVec]
  have k := hv.gauge h s (by rintro rfl; exact e rfl) θ _ hx
  rwa [Day.stem, ite_eq_right e] at k

theorem single_jump (θ) {x} (hx : x ∈ p.d.booth.Ice p.d.ret)
    (i : Dry (fun ρ => v.2.1 ρ x)) :
    v.E θ x + EE.sym (p.d.g x *ᵥ p.d.booth.T x) (v.ξ θ x) = 0 := by
  let u := p.d.g x *ᵥ p.d.booth.T x
  let L := (linear_sym u).mk' _
  change v.E θ x + L _ = 0
  rw [← sum_sectionOf_apply v.E, ← sum_sectionOf_apply v.ξ, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases e : s true = s false
  · rw [show sectionOf s v.E θ x = 0 from i.snd.fst _ e θ,
      show sectionOf s v.ξ θ x = 0 from i.snd.snd _ e θ, map_zero, add_zero]
  have k := (hv.sliced h).jump s (by rintro rfl; exact e rfl) θ _ hx
  rw [Day.stem, ite_eq_right e] at k
  exact k

end Panel.Loose

variable [ArcTheory]

omit [Zoom] [Profile.Theory] [Respond.Theory] [ArcTheory] in
private theorem both_zero {A Z : Type} [AddCommGroup A] [AddCommGroup Z] [Tint Z A] [Tint.Plus Z A]
    {z : Z} (r : Tint.re z = 0) (i : Tint.im z = 0) : z = 0 :=
  Tint.ext (r.trans Tint.re_zero.symm) (i.trans Tint.im_zero.symm)

namespace Mounted
variable (h : Mounted p) {R s} (k : p.flow.Rule R s)
include h k

theorem decent {r} (w : Hemmed p.d p.concert p.j r R) : Decent p.d r (center R) := by
  obtain ⟨a,b⟩ := h.loose k
  have t : R.Tiled p.d := Report.dyed_tiled.mpr ⟨a.tiled h,b.tiled h⟩
  refine ⟨h.clear.raw w, fun _ j _ _ => t.yard 0 j _, fun _ j _ _ => t.ice 0 j _,
    fun _ j _ _ => t.reel 0 j _, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨u,v⟩ := skew_parts ((center R).y x)
    exact Tint.ext (u.trans (a.skew h 0 x hx)) (v.trans (b.skew h 0 x hx))
  · intro x hx
    exact ⟨Tint.ext (a.symm h 0 x hx) (b.symm h 0 x hx),
      Tint.ext (a.ein_symm h 0 x hx) (b.ein_symm h 0 x hx)⟩
  · intro _ j l
    have u := a.through h
    have v := b.through h
    exact ⟨Tint.ext (u.g 0 _ j l) (v.g 0 _ j l),
      both_zero (u.E 0 _ j l) (v.E 0 _ j l), both_zero (u.ξ 0 _ j l) (v.ξ 0 _ j l)⟩

theorem deep (e : p.W = 0) (x) (hx : x ∈ p.d.booth.Ice p.d.ret) (l : x ∈ Foam 1) :
    (center R).E x = 0 :=
  let ⟨a,b⟩ := h.loose k
  both_zero ((a.deep h e).E 0 _ hx l) ((b.deep h e).E 0 _ hx l)

variable [IntegrationTheory] [GenericTheory]

/-- For a pure tone, all possible signals use the `T` gauge
(as they cannot have equal layers); also the optical residual
must vanish as it has only the zero frequency. -/
theorem single {l t} (f : Sung p.c l R) (hl : Plain l t) :
    Single p.d yardCurtain (center R) := by
  obtain ⟨a,b⟩ := h.loose k
  have u := h.toroidal k.mem
  have i x : Dry (fun θ => R.2.1 θ x) := fun _ e => by
    rw [(f.ice x).same_layer (u.ice x) hl e]; exact fun _ => rfl
  have j x : Dry (fun θ => R.1 θ x) := fun _ e => by
    rw [(f.yard x).same_layer (u.yard x) hl e]; exact fun _ => rfl
  constructor
  · intro x hx
    apply both_zero
    · rw [(mul_parts ..).1,Tint.re_sub,Tint.re_smul]
      exact a.single_gauge h 0 hx (i x).re (j x).re
    · rw [(mul_parts ..).2,Tint.im_sub,Tint.im_smul]
      exact b.single_gauge h 0 hx (i x).im (j x).im
  · intro x hx
    let ⟨v,w⟩ := sym_parts (p.d.booth.T x) (p.d.g x) (R.ξ 0 x)
    apply both_zero
    · erw [Tint.re_add,Waves.jump,v]
      exact a.single_jump h 0 hx (i x).re
    · erw [Tint.im_add,Waves.jump,w]
      exact b.single_jump h 0 hx (i x).im
  · intro x hx
    have note : Note p.c l (fun θ => R.O θ x) :=
      fun q θ => congrArg Prod.snd (f.reel x q θ)
    exact note.zero hl.blare (Tint.ext (a.soft h _ _ x hx) (b.soft h _ _ x hx))

omit [Profile.Theory] [Respond.Theory] [ArcTheory] [IntegrationTheory] [GenericTheory] h k in
@[elab_without_expected_type]
private theorem avg_fixed {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X]
    [Cart X] (f : Report K → Ang → X)
    (eq : ∀ v q, f (v.shift q) 0 = f v (0 + q)) {v}
    (e : ∀ q, v.shift q = v) (z : avg (f v) = 0) :
    f v 0 = 0 := by
  have b q : f v 0 = f v q := by simpa only [e, zero_add] using eq v q
  rw [← z, show f v = fun _ => f v 0 from funext fun q => (b q).symm, avg_const]

theorem calm (f : Sung .solo 0 R) : Calm p.d yardCurtain (center R) := by
  obtain ⟨a,b⟩ := h.loose k
  have e (q) : R.shift q = R := by simpa [orbit] using f q
  have u q : (Tint.re R).shift q = Tint.re R := congrArg Tint.re (e q)
  have w q : (Tint.im R).shift q = Tint.im R := congrArg Tint.im (e q)
  constructor
  · intro x hx
    apply Tint.ext
    · rw [Tint.re_smul]
      exact sub_eq_zero.mp
        (avg_fixed (fun v => Probe.gap v x) (fun _ _ => rfl) u (a.avg_gap h x hx))
    · rw [Tint.im_smul]
      exact sub_eq_zero.mp
        (avg_fixed (fun v => Probe.gap v x) (fun _ _ => rfl) w (b.avg_gap h x hx))
  · intro x hx
    exact both_zero
      (avg_fixed (fun v θ => v.ξ θ x) (fun _ _ => rfl) u (a.avg_ξ h x hx))
      (avg_fixed (fun v θ => v.ξ θ x) (fun _ _ => rfl) w (b.avg_ξ h x hx))
  · intro x hx
    exact both_zero
      (avg_fixed (fun v θ => v.a θ x) (fun _ _ => rfl) u (a.avg_a h x hx))
      (avg_fixed (fun v θ => v.a θ x) (fun _ _ => rfl) w (b.avg_a h x hx))

end Mounted

end

/-! ## Kernel test -/

section

open ZoomCalc Respond Profile Bell Metre
open scoped FastAdd Metre.Quick

variable [Zoom]

variable {p : Panel}

namespace Panel

abbrev hi (p : Panel) := clean (p.d.seed.loft + p.W.q)

/-- Actual base at any angle. -/
abbrev actual (p : Panel) (θ : Ang) : Base :=
  ⟨p.home.y θ,p.home.g θ,p.home.a θ,p.hi⟩

/-- Real part or imaginary part of a kernel element has to
satisfy the linearized equations at each angle. -/
structure Null (p : Panel) (v : Report K) : Prop where
  cross : ∀ s : Signal, ¬ s.both → ∀ θ, ∀ x ∈ Yard, sectionOf s v.y θ x = 0
  wave : ∀ θ, ∀ x ∈ Yard,
    difZ (fun y => p.d.seed.drum.wave p.d.seed.ink y x) (p.home.y θ) (v.y θ) = 0
  fabric : ∀ θ, ∀ x ∈ Yard,
    difZ (fun y => p.d.seed.drum.fabric y x) (p.home.y θ) (v.y θ) = v.m θ x
  ein : ∀ θ, ∀ x ∈ p.d.booth.Ice p.d.ret,
    difZ (fun g => WAction.B omega g x) (p.home.g θ) (v.g θ) = v.E θ x
  opt : ∀ θ, ∀ x ∈ p.d.booth.Reel p.d.ret,
    difZ (fun w => p.d.booth.kl w.1 w.2 p.hi x)
      (p.home.g θ, p.home.a θ) (v.g θ, v.a θ) = v.O θ x

omit [Zoom] in
private theorem left {X Z : Type} [Tint Z X] {x y : X} {z : Z}
    (e : Tint.pack x y = z) : x = Tint.re z :=
  e ▸ (Tint.re_pack x y).symm

omit [Zoom] in
private theorem right {X Z : Type} [Tint Z X] {x y : X} {z : Z}
    (e : Tint.pack x y = z) : y = Tint.im z :=
  e ▸ (Tint.im_pack x y).symm

private theorem null_parts {R} (x : CrossOnly R)
    (e : ∀ θ, Rows p.d (p.actual θ) (view R θ) .none) :
    Null p (Tint.re R) ∧ Null p (Tint.im R) := by
  have cross (L : Paint KC →ₗ[K] Paint K) s (j : ¬ Signal.both s) θ y (hy : y ∈ Yard) :
      sectionOf s (fun ρ z => L (R.y ρ z)) θ y = 0 := by
    rw [← map_sectionOf, x s j _ _ hy, map_zero]
  let parts := (Tint.axes K (Paint KC)).toLinearMap
  constructor
  · exact {
      cross := cross ((LinearMap.fst ..).comp parts)
      wave := fun θ y hy => (left ((e θ).wave y hy)).trans Tint.re_zero
      fabric := fun θ y hy => left ((e θ).fabric y hy)
      ein := fun θ y hy => left ((e θ).ein y hy)
      opt := fun θ y hy => left ((e θ).opt y hy) }
  · exact {
      cross := cross ((LinearMap.snd ..).comp parts)
      wave := fun θ y hy => (right ((e θ).wave y hy)).trans Tint.im_zero
      fabric := fun θ y hy => right ((e θ).fabric y hy)
      ein := fun θ y hy => right ((e θ).ein y hy)
      opt := fun θ y hy => right ((e θ).opt y hy) }

end Panel

variable [Respond.Theory]

namespace Mounted
variable (h : Mounted p)
include h

theorem returns : Returns p.d p.concert p.j p.W p.home :=
  h.works.reply h.fit

theorem nearMetric : NearMetric p.d p.concert p.j (p.d.booth.Ice p.d.ret) p.home.g :=
  ⟨h.returns.hem.ice.fst,h.returns.symm,h.returns.small.g⟩

end Mounted

variable [Profile.Theory] [SurfTheory]

namespace Panel

variable (h : Mounted p) {v} (hv : p.Loose v) (n : Null p v)
include h hv n

/-- Only cross signals can be present. Hence the collar kernel
test applies without wall trace data. -/
private theorem kernelY (θ) : v.1 θ = 0 := by
  obtain ⟨_,s⟩ := hv.spun
  have z := SurfTheory.mixed h.day h.big h.valid
    h.returns.hem.yard.fst h.returns.small.y h.returns.collar.skew
    s.yard.fst (hv.skew h) n.cross n.wave θ
  have ey : v.y θ = 0 := by
    funext x
    by_cases k : x ∈ Yard
    · exact z x k
    · exact congrArg Prod.fst (s.off.yard θ x k)
  funext x
  by_cases k : x ∈ Yard
  · have a := Null.fabric n θ x k
    rw [ey, difZ_dir_zero] at a
    exact Prod.ext (z x k) a.symm
  · exact s.off.yard θ x k

variable [IntegrationTheory] [GenericTheory]

private theorem kernelG (θ) : v.2.1 θ = 0 := by
  obtain ⟨r,s⟩ := hv.spun
  have m (ρ x) : v.m ρ x = 0 := congrArg Prod.snd (congrFun (kernelY h hv n ρ) x)
  have gap_eq x : gap v x = fun ρ => v.g ρ x := by
    funext ρ; rw [gap, m, smul_zero, sub_zero]
  have test : MetricKernelData p.d p.concert p.j p.home.g v.g v.ξ r := {
    base := h.nearMetric
    pat_v := s.ice.fst
    pat_ξ := s.ice.snd.snd
    symm := hv.symm h
    mean := fun x j => by rw [average_apply, ← gap_eq]; exact hv.avg_gap h x j
    foam := fun ρ x j b =>
      ⟨((hv.through h).g ρ x j b).trans (m ..), (hv.through h).ξ ρ x j b⟩
    gauge := fun _ i _ _ j => by rw [sectionOf_apply, ← gap_eq]; exact hv.gauge h _ i _ _ j
    sliced := ⟨hv.avg_ξ h, fun _ i _ x j => by
      rw [sectionOf_congr _ (fun ρ => n.ein ρ x j)]
      exact (hv.sliced h).jump _ i _ _ j⟩
  }
  have z := h.works.metric_kernel test θ
  have eg : v.g θ = 0 := by
    funext x
    by_cases j : x ∈ p.d.booth.Ice p.d.ret
    · exact (z x j).1
    · exact congrArg Prod.fst (s.off.ice θ x j)
  funext x
  by_cases j : x ∈ p.d.booth.Ice p.d.ret
  · have a := n.ein θ x j
    rw [eg, difZ_dir_zero] at a
    exact Prod.ext (z x j).1 (Prod.ext a.symm (z x j).2)
  · exact s.off.ice θ x j

theorem kernel_real : v = 0 := by
  have g := kernelG h hv n
  have eg (θ) : v.g θ = 0 := funext fun x => congrArg Prod.fst (congrFun (g θ) x)
  obtain ⟨r,s⟩ := hv.spun
  have opt θ x (j : x ∈ p.d.booth.Reel p.d.ret) :
      difZ (fun a => p.d.booth.kl (p.home.g θ) a p.hi x)
        (p.home.a θ) (v.a θ) = v.O θ x := by
    refine Eq.trans ?_ (n.opt θ x j)
    refine difZ_congr_line (.of_forall fun t => ?_)
    rw [eg]
    simp
  have test : OptKernelData p.d p.concert p.j p.home.g p.W.q p.home.a v.a r := {
    base := h.nearMetric
    loft := h.fit.q.fixLeft (Set.mem_univ 0)
    pat := h.returns.hem.reel.fst
    near := h.returns.small.a
    pat_v := s.reel.fst
    mean := hv.avg_a h
    soft := ⟨v.O 0, fun θ x j => (opt θ x j).trans (hv.soft h θ 0 x j)⟩ }
  refine Report.ext (funext (kernelY h hv n)) (funext g) ?_
  funext θ
  have z := h.works.opt_kernel test θ
  have ea : v.a θ = 0 := by
    funext x
    by_cases j : x ∈ p.d.booth.Reel p.d.ret
    · exact z x j
    · exact congrArg Prod.fst (s.off.reel θ x j)
  funext x
  by_cases j : x ∈ p.d.booth.Reel p.d.ret
  · have b := opt θ x j
    rw [ea,difZ_dir_zero] at b
    exact Prod.ext (z x j) b.symm
  · exact s.off.reel θ x j

end Panel

variable [IntegrationTheory] [GenericTheory] [ArcTheory]

/-- A criterion to be ready to split a response `R` with known
diagonal tones. The last ingredient (rows) is that the equations
must have been tested by the lamps; for this kernel argument
we only need the resulting *linear* rows (`Feed.none`). -/
theorem Mounted.ready (h : Mounted p)
    (rows : ∀ v, p.flow.Rule v .none → ∀ θ, Rows p.d (p.actual θ) (view v θ) .none)
    {R l} (e : Diagonal p.c l R)
    (m : ∀ q, orbit p.c R q ∈ p.flow.space)
    {I : Type} [Fintype I] {r : I → Tone} (hr : ∀ s, ∃ i, r i = l s) :
    p.flow.Ready r (orbit p.c R) := by
  have k := m 0
  rw [orbit_zero] at k
  refine e.ready p.flow (fun x _ => (h.toroidal k).y x) m ?_ hr
  intro v hv x
  obtain ⟨a,b⟩ := h.loose hv
  obtain ⟨c,d⟩ := Panel.null_parts x (rows v hv)
  exact both_zero (Panel.kernel_real h a c) (Panel.kernel_real h b d)

end

/-! ## Diagonal covariance -/

open ZoomCalc Respond Profile Bell Metre
open scoped FastAdd Metre.Quick

variable [Zoom]

variable {p : Panel}

namespace Panel

/-- Eigencondition on a direction. -/
def Sings (p : Panel) (l : Bool → Tone) (v : Cmd KC) :=
  ∀ s q, p.CmdShift (echo s q) v = KC.wave (l s q) • v

/-- Only depends on values on the apertures. -/
def Local (p : Panel) {X : Type} (f : Cmd K → X) :=
  ∀ ⦃U V⦄, p.Fit U → U.Same p.d V → f U = f V

namespace Local

variable [Profile.Theory]
variable {f : Cmd K → Report K}

theorem dif (h : p.Local f) {v} (hv : v ∈ p.scale.space) :
    p.Local (fun U => difZ f U v) := by
  intro U V k e
  refine difZ_congr_line ((p.scale.eventually k hv).mono fun t j =>
    h j ⟨fun θ x r => congrArg (· + _) (e.μ θ r),
      fun _ r => congrArg (· + _) (e.β r), fun _ r => congrArg (· + _) (e.a r),
      congrArg (· + _) e.q⟩)

theorem v1 (h : p.Local f) {v} (hv : v ∈ p.palette) :
    p.Local (fun U => var1 f U v) :=
  fun _ _ k e => congrArg₂ Tint.pack (h.dif hv.1 k e) (h.dif hv.2 k e)

theorem v2 (h : p.Local f) {v w} (hv : v ∈ p.palette) (hw : w ∈ p.palette) :
    p.Local (fun U => var2 f U v w) := by
  intro U V k e
  have i {x y} (a : x ∈ p.scale.space) (b : y ∈ p.scale.space) :
      difZ (fun S => difZ f S y) U x = difZ (fun S => difZ f S y) V x :=
    (h.dif b).dif a k e
  simp only [var2, tint2, i, hv.1, hv.2, hw.1, hw.2]

theorem v3 (h : p.Local f) {u v w} (hu : u ∈ p.palette) (hv : v ∈ p.palette) (hw : w ∈ p.palette) :
    p.Local (fun U => var3 f U u v w) := by
  intro U V k e
  have i {x y z} (a : x ∈ p.scale.space) (b : y ∈ p.scale.space) (c : z ∈ p.scale.space) :
      difZ3 f U x y z = difZ3 f V x y z :=
    ((h.dif c).dif b).dif a k e
  change tint3 (difZ3 f U) u v w = tint3 (difZ3 f V) u v w
  simp only [tint3, i, hu.1, hu.2, hv.1, hv.2, hw.1, hw.2]

end Local
end Panel

variable {l r t : Bool → Tone} {u v w : Cmd KC}

theorem Panel.Sings.bar (f : p.Sings l u) : p.Sings (-l) (Tint.bar u) := by
  intro s q
  change Tint.bar (p.CmdShift (echo s q) u) = _
  rw [f, bar_cmul, KC.conj_wave]
  rfl

namespace Mounted
variable [Respond.Theory]
variable (h : Mounted p)
include h

theorem local_act : p.Local p.F :=
  fun _ _ => h.works.congr

variable [Profile.Theory]

private theorem switch (s q) :
    Switch p.d p.concert p.j p.concert p.j
      (p.CmdShift (echo s q)) (p.move (echo s q)) (p.CmdShift (echo s q)) (p.move (echo s q)) :=
  h.day.spin_switch h.big h.valid h.wall (p.c.spin s q)

variable [ArcTheory]

theorem diagonal_one (f : p.Sings l u) (hu : u ∈ p.palette) :
    Diagonal p.c l (var1 p.F p.W u) := by
  intro s q
  have a := h.switch s q
  refine (a.v1 h.fit hu).trans ((h.local_act.v1 (a.color hu)
    (a.allows h.fit) (h.shift _)).trans ?_)
  rw [f]
  exact h.triadic.v1.smul _ hu

theorem diagonal_two (f : p.Sings l v) (g : p.Sings r w)
    (hv : v ∈ p.palette) (hw : w ∈ p.palette) :
    Diagonal p.c (l + r) (var2 p.F p.W v w) := by
  intro s q
  have a := h.switch s q
  refine (a.v2 h.fit hv hw).trans ((h.local_act.v2 (a.color hv) (a.color hw)
    (a.allows h.fit) (h.shift _)).trans ?_)
  dsimp only
  rw [f, (h.triadic.v2.left (a.color hw)).smul _ hv, g]
  rw [(h.triadic.v2.right hv).smul _ hw, ← mul_smul, ← KC.wave_add]
  rfl

theorem diagonal_three (f : p.Sings l u) (g : p.Sings r v) (i : p.Sings t w)
    (hu : u ∈ p.palette) (hv : v ∈ p.palette) (hw : w ∈ p.palette) :
    Diagonal p.c (l + r + t) (var3 p.F p.W u v w) := by
  intro s q
  have a := h.switch s q
  have j := h.triadic.v3
  refine (a.v3 h.fit hu hv hw).trans ((h.local_act.v3 (a.color hu) (a.color hv) (a.color hw)
    (a.allows h.fit) (h.shift _)).trans ?_)
  dsimp only
  rw [f, (j.left (a.color hv) (a.color hw)).smul _ hu, g, (j.middle hu (a.color hw)).smul _ hv,
    i, (j.right hu hv).smul _ hw, ← mul_smul, ← KC.wave_add, ← mul_smul, ← KC.wave_add]
  rfl

end Mounted

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Probe
