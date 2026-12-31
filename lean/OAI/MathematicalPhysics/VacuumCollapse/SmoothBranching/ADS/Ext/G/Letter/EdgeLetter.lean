module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Day
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI

/-!
# Finite jet formulas and regularity tubes for four nonlinear operators

This interface is used to differentiate the residual equations with
respect to parameters. They are pointwise equations of the form
`f u x = ψ x (jet x u)`, with a linear jet map on regular fields.
In particular the higher variations also factor through the same
finite space. This lets us do Taylor estimates (and manipulate e.g.
complex multilinear extensions of the variations) with ordinary
finite-dimensional zoom calculus.

The four operators here are the compact Einstein and optical
operators, the fabric map, and the Yang–Mills wave operator.
We give control of the corresponding `ψ` on a tube around the day's
background jet, jointly with `x` in the appropriate aperture.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Letter

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix RealArith

open ZoomCalc Set
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped FastAdd

variable [Zoom]

/-! ## Two jets -/

abbrev Bundle (Y : Type) :=
  Y × (Fin 4 → Y) × (Fin 4 → Fin 4 → Y)

section Bundle

variable {Y : Type} [AddCommGroup Y] [Module K Y] [Prices Y]

/-- The two jet in spacetime, with outermost derivative first. -/
def bundle (x : KV 4) (f : KV 4 → Y) : Bundle Y :=
  (f x, fun i => difZ f x (Pi.single i 1),
    fun i j => difZ (fun y => difZ f y (Pi.single j 1)) x (Pi.single i 1))

variable [Arcs Y] [Cart Y] {f g : KV 4 → Y} {x : KV 4}

open Filter

local notation "E" i => (Pi.single i 1 : KV 4)

theorem bundle_congr (h : f =ᶠ[nhdsZ x] g) :
    bundle x f = bundle x g := by
  have e := of_eventually_nhdsZ h
  refine Prod.ext e (Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_))
  · exact iterZ_congr h 1 (fun _ => E i)
  · exact iterZ_congr h 2 ![E i, E j]

variable [ArcTheory]

theorem bundle_add (hf : HolAt f x) (hg : HolAt g x) :
    bundle x (f + g) = bundle x f + bundle x g := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_))
  · exact hf.difZ_add hg (E i)
  · exact hf.iterZ_add hg 2 ![E i, E j]

theorem bundle_sub (hf : HolAt f x) (hg : HolAt g x) :
    bundle x (f - g) = bundle x f - bundle x g := by
  rw [eq_sub_iff_add_eq, ← bundle_add (f := f - g) (hf.sub hg) hg, sub_add_cancel]

theorem bundle_smul (hf : HolAt f x) (c : K) :
    bundle x (c • f) = c • bundle x f := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_))
  · exact hf.iterZ_const_smul c 1 (fun _ => E i)
  · exact hf.iterZ_const_smul c 2 ![E i, E j]

theorem bundle_zero (x : KV 4) :
    bundle x (0 : KV 4 → Y) = 0 := by
  simpa using (bundle_smul (x := x) (Y := Y) (f := 0) (.const _) 0)

theorem bundle_neg (hf : HolAt f x) :
    bundle x (-f) = -bundle x f := by
  simpa using bundle_smul hf (-1)

theorem bundle_linear {Z : Type} [AddCommGroup Z] [Module K Z]
    [Prices Z] [Arcs Z] [Cart Z] (hf : HolAt f x) (L : Y →ₗ[K] Z) :
    bundle x (fun y => L (f y)) =
      (L (bundle x f).1, fun i => L ((bundle x f).2.1 i), fun i j => L ((bundle x f).2.2 i j)) := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_))
  · exact hf.difZ_linear L (E i)
  · exact hf.iterZ_linear L 2 ![E i, E j]

theorem bundle_price {p r : ℝ} (hr : 0 ≤ r) (hf : Hol f (disc r x))
    (hp : ∀ y ∈ disc r x, Price p (f y)) :
    Price (p - 2*r) (bundle x f) := by
  have v (i : Fin 4) : Price 0 (E i) := by
    intro j
    by_cases h : j = i
    · rw [h, Pi.single_eq_same]; exact .one
    · rw [Pi.single_eq_of_ne h]; exact .zero
  refine ⟨(hp _ mem_disc_self).mono (by rarith [hr]), fun i => ?_, fun i j => ?_⟩
  · exact (hf.price_difZ_disc hp mem_disc_self (v i)).mono (by rarith [hr])
  · have h := hf.price_iterZ_disc hp mem_disc_self 2 (v := ![E i, E j]) (q := fun _ => 0)
      (fun k => by fin_cases k; exact v i; exact v j)
    exact h.mono (by rw [Fin.sum_univ_two]; rarith)

section

variable {Z : Type} [AddCommGroup Z] [Module K Z] [Prices Z] [Arcs Z] [Cart Z]
  [Tint Z Y] [Tint.Plus Z Y] [Tint.Via K Z Y] {h : KV 4 → Z}

theorem bundle_re (hh : HolAt h x) :
    bundle x (Tint.re h) = Tint.re (bundle x h) :=
  bundle_linear hh ((LinearMap.fst ..).comp (Tint.axes K Z).toLinearMap)

theorem bundle_im (hh : HolAt h x) :
    bundle x (Tint.im h) = Tint.im (bundle x h) :=
  bundle_linear hh ((LinearMap.snd ..).comp (Tint.axes K Z).toLinearMap)

omit [Prices Y] [Arcs Y] [Cart Y] in
theorem bundle_bar (hh : HolAt h x) :
    bundle x (Tint.bar h) = Tint.bar (bundle x h) := by
  let C := Tint.axes K Z
  let L : Z →ₗ[K] Z := C.symm.toLinearMap.comp
    (((LinearMap.fst K Y Y).prod (-LinearMap.snd K Y Y)).comp C.toLinearMap)
  exact bundle_linear hh L

theorem tint_bundle [Hue Y Z] (hh : HolAt h x) :
    tint (bundle (Y := Y) x) h = bundle x h := by
  rw [tint, bundle_re hh, bundle_im hh, Tint.pack_both]

theorem bundle_wash [Hue Y Z] (hf : HolAt f x) :
    bundle x (Tint.wash f) = Tint.wash (bundle x f) :=
  bundle_linear hf ((Tint.axes K Z).symm.toLinearMap.comp (LinearMap.inl ..))

end
end Bundle

theorem bundle_eq_jet [ArcTheory] {E : Type} [AddCommGroup E] [Module K E]
    [Prices E] [Arcs E] [Cart E]
    {x : KV 4} {g : KV 4 → Sq 4 E} (hg : HolAt g x) :
    bundle x g = WAction.jet g x := by
  let L (a b : Fin 4) : Sq 4 E →ₗ[K] E :=
    { toFun := fun A => A a b
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · ext i a b
    exact (hg.difZ_linear (L a b) (Pi.single i 1)).symm
  · ext i j a b
    exact (hg.iterZ_linear (L a b) 2 ![Pi.single i 1, Pi.single j 1]).symm

/-- Finite-jet compact Einstein operator. -/
def ein (x : KV 4) (J : Bundle (Sq 4 K)) : Sq 4 K :=
  WAction.Raw.B (WAction.Raw.weight (omega x)
    (WAction.dz K omega x) (WAction.ddz K omega x) J, J.1⁻¹, 0)

theorem ein_eq [ArcTheory] {x : KV 4} {g : KV 4 → Sq 4 K} (hg : HolAt g x) :
    WAction.B omega g x = ein x (bundle x g) := by
  rw [bundle_eq_jet hg]; rfl

def fabric (s : Stage) (x : KV 4) (J : Bundle (Paint K)) : Sq 4 K :=
  s.seed.drum.fabricAt x J.1

theorem fabric_eq (s : Stage) (x : KV 4) (y : KV 4 → Paint K) :
    s.seed.drum.fabric y x = fabric s x (bundle x y) :=
  rfl

/-! ## Optical jets -/

abbrev BundleOpt (α : Type) := Sq 4 α × TS α
abbrev OptFields (α : Type) := (KV 4 → Sq 4 α) × (TS K → α)

section Opt

variable {Y : Type} [AddCommGroup Y] [Module K Y] [Prices Y]

/-- Value of the compact metric at the seat, and gradient of the generator. -/
def bundleOpt (s : Stage) (x : TS K) (v : OptFields Y) : BundleOpt Y :=
  (v.1 (s.booth.seat x), difZ v.2 x (1, 0, 0),
    fun i => difZ v.2 x (0, Pi.single i 1, 0),
    fun i => difZ v.2 x (0, 0, Pi.single i 1))

/-- Loft is the *raw* one (to be cleaned in this formula). -/
def opt (s : Stage) (loft : TS K → K) (x : TS K) (J : BundleOpt K) : K :=
  s.booth.klAlg J.1 (clean loft) x J.2

theorem opt_eq (s : Stage) (loft : TS K → K) (x : TS K) (v : OptFields K) :
    s.booth.kl v.1 v.2 (clean loft) x = opt s loft x (bundleOpt s x v) :=
  rfl

variable [Arcs Y] [Cart Y] (s : Stage) {x : TS K} {v w : OptFields Y}

open Filter

theorem bundleOpt_congr (e : v.1 (s.booth.seat x) = w.1 (s.booth.seat x))
    (h : v.2 =ᶠ[nhdsZ x] w.2) :
    bundleOpt s x v = bundleOpt s x w := by
  rw [bundleOpt, bundleOpt, e]
  simp only [difZ_congr h]

variable [ArcTheory]

theorem bundleOpt_add (hv : HolAt v.2 x) (hw : HolAt w.2 x) :
    bundleOpt s x (v + w) = bundleOpt s x v + bundleOpt s x w := by
  refine Prod.ext rfl (Prod.ext (hv.difZ_add hw (1, 0, 0)) (Prod.ext ?_ ?_))
  · exact funext fun i => hv.difZ_add hw (0, Pi.single i 1, 0)
  · exact funext fun i => hv.difZ_add hw (0, 0, Pi.single i 1)

theorem bundleOpt_sub (hv : HolAt v.2 x) (hw : HolAt w.2 x) :
    bundleOpt s x (v - w) = bundleOpt s x v - bundleOpt s x w := by
  rw [eq_sub_iff_add_eq, ← bundleOpt_add s (v := v - w) (hv.sub hw) hw, sub_add_cancel]

theorem bundleOpt_smul (hv : HolAt v.2 x) (c : K) :
    bundleOpt s x (c • v) = c • bundleOpt s x v := by
  have h := hv.difZ_linear (c • LinearMap.id)
  refine Prod.ext rfl (Prod.ext (h (1, 0, 0)) (Prod.ext ?_ ?_))
  · exact funext fun i => h (0, Pi.single i 1, 0)
  · exact funext fun i => h (0, 0, Pi.single i 1)

theorem bundleOpt_zero (x : TS K) :
    bundleOpt s x (0 : OptFields Y) = 0 := by
  simpa using bundleOpt_smul s (x := x) (Y := Y) (v := 0) (.const _) 0

theorem bundleOpt_neg (hv : HolAt v.2 x) :
    bundleOpt s x (-v) = -bundleOpt s x v := by
  simpa using bundleOpt_smul s hv (-1)

theorem bundleOpt_price {p r : ℝ} (hg : Price (p-r) (v.1 (s.booth.seat x)))
    (hv : Hol v.2 (disc r x)) (hp : ∀ y ∈ disc r x, Price p (v.2 y)) :
    Price (p-r) (bundleOpt s x v) := by
  have one (i : Fin 3) : Price 0 (Pi.single i 1 : KV 3) := by
    intro j
    by_cases h : j = i
    · rw [h, Pi.single_eq_same]; exact .one
    · rw [Pi.single_eq_of_ne h]; exact .zero
  have h z (hz : Price 0 z) := hv.price_difZ_disc hp mem_disc_self hz
  rw [add_zero] at h
  exact ⟨hg, h (1, 0, 0) ⟨.one, .zero, .zero⟩,
    fun i => h (0, Pi.single i 1, 0) ⟨.zero, one i, .zero⟩,
    fun i => h (0, 0, Pi.single i 1) ⟨.zero, .zero, one i⟩⟩

theorem bundleOpt_linear {Z : Type} [AddCommGroup Z] [Module K Z]
    [Prices Z] [Arcs Z] [Cart Z] (hv : HolAt v.2 x) (L : Y →ₗ[K] Z) :
    bundleOpt s x (fun y => (v.1 y).map L, fun y => L (v.2 y)) =
      ((bundleOpt s x v).1.map L, L (bundleOpt s x v).2.1,
        fun i => L ((bundleOpt s x v).2.2.1 i), fun i => L ((bundleOpt s x v).2.2.2 i)) := by
  have h := hv.difZ_linear L
  refine Prod.ext rfl (Prod.ext (h (1, 0, 0)) (Prod.ext ?_ ?_))
  · exact funext fun i => h (0, Pi.single i 1, 0)
  · exact funext fun i => h (0, 0, Pi.single i 1)

variable {Z : Type} [AddCommGroup Z] [Module K Z] [Prices Z] [Arcs Z] [Cart Z]
  [Tint Z Y] [Tint.Plus Z Y] [Tint.Via K Z Y] {h : OptFields Z}

theorem bundleOpt_re (hh : HolAt h.2 x) :
    bundleOpt s x (Tint.re h) = Tint.re (bundleOpt s x h) :=
  bundleOpt_linear s hh ((LinearMap.fst ..).comp (Tint.axes K Z).toLinearMap)

theorem bundleOpt_im (hh : HolAt h.2 x) :
    bundleOpt s x (Tint.im h) = Tint.im (bundleOpt s x h) :=
  bundleOpt_linear s hh ((LinearMap.snd ..).comp (Tint.axes K Z).toLinearMap)

omit [Prices Y] [Arcs Y] [Cart Y] in
theorem bundleOpt_bar (hh : HolAt h.2 x) :
    bundleOpt s x (Tint.bar h) = Tint.bar (bundleOpt s x h) := by
  let C := Tint.axes K Z
  let L : Z →ₗ[K] Z := C.symm.toLinearMap.comp
    (((LinearMap.fst K Y Y).prod (-LinearMap.snd K Y Y)).comp C.toLinearMap)
  exact bundleOpt_linear s hh L

theorem tint_bundleOpt [Hue Y Z] (hh : HolAt h.2 x) :
    tint (bundleOpt (Y := Y) s x) h = bundleOpt s x h := by
  rw [tint, bundleOpt_re s hh, bundleOpt_im s hh, Tint.pack_both]

theorem bundleOpt_wash [Hue Y Z] (hv : HolAt v.2 x) :
    bundleOpt s x (Tint.wash v) = Tint.wash (bundleOpt s x v) :=
  bundleOpt_linear s hv ((Tint.axes K Z).symm.toLinearMap.comp (LinearMap.inl ..))

end Opt

/-! ## Sleeves (at a point) and tubes (in families)

A common allowance for estimates at finite jets. The price
`-1000` and width `1000` here are small compared with the losses
allowed in the application.
-/

section Tube

variable {A X Y A₀ X₀ Y₀ : Type} [AddCommGroup X]
  [Prices X] [Arcs X] [Prices Y] [Arcs Y]

structure Sleeve (x : X) (f : X → Y) : Prop where
  hol : Hol f (disc 1000 x)
  price : ∀ y ∈ disc 1000 x, Price (-1000) (f y)

namespace Sleeve

variable {x : X} {f : X → Y}

theorem holAt (h : Sleeve x f) :
    HolAt f x := ⟨_, h.hol⟩

theorem shift [Module K X] [Cart X] (h : Sleeve x f) {y} (hy : y ∈ disc 1000 x) :
    Sleeve y f where
  hol := by rw [disc_eq hy]; exact h.hol
  price := by rw [disc_eq hy]; exact h.price

end Sleeve

variable [Reps A A₀] [Reps X X₀] [Reps Y Y₀]

/-- The center section of the tube, and the operator evaluated
on center plus displacement, are both controlled. -/
structure Tube (P : Pad A) (c : A → X) (f : A → X → Y) : Prop where
  center : Fringe P (-1000) c
  fringe : Fringe (P.prod (.whole (disc 1000 0))) (-1000) (fun j => f j.1 (c j.1 + j.2))

namespace Tube

variable {P : Pad A} {c : A → X} {f : A → X → Y}

theorem comp {I I₀ : Type} [Reps I I₀] (h : Tube P c f) {Q : Pad I} {g : I → A}
    (hg : Q.Map P g) :
    Tube Q (fun i => c (g i)) (fun i => f (g i)) where
  center := h.center.comp hg
  fringe := h.fringe.comp (.pair (hg.comp .left) .right)

theorem restrict (h : Tube P c f) {Q : Pad A} (hg : Q ≤ P) : Tube Q c f :=
  h.comp (.of_le hg)

variable [Module K X] [Cart X]

theorem sleeve (h : Tube P c f) {a} (ha : a ∈ P.s) :
    Sleeve (c a) (f a) := by
  have hs := h.fringe.fixLeft ha
  have hy (y) (hy : y ∈ disc 1000 (c a)) : y - c a ∈ (Pad.whole (disc 1000 0)).s := by
    change y - c a ∈ disc _ _
    rw [mem_disc, sub_zero]; exact hy
  constructor
  · intro v hv k
    refine (hs.arc (g := fun t => v t - c a) ⟨hv.sub (.const _), fun _ ht => hy _ (k ht)⟩).congr ?_
    intro t _
    exact congrArg (f a) (add_sub_cancel _ _)
  · intro y ty
    have := hs.price (hy _ ty)
    simpa only [add_sub_cancel] using this

variable [AddCommGroup X₀] [RepsGroup X X₀]

theorem eval (h : Tube P c f) {g} (hg : Fringe P (-1000) g)
    (hd : ∀ a ∈ P.s, g a ∈ disc 1000 (c a)) :
    Fringe P (-1000) (fun a => f a (g a)) := by
  refine (h.fringe.comp (.pair .id ((hg.sub h.center).map ?_))).congr ?_
  · intro a ha
    rw [mem_disc, sub_zero]
    exact hd a ha
  · intro a _
    exact congrArg (f a) (add_sub_cancel _ _)

theorem shift (h : Tube P c f) {g} (hg : Fringe P (-1000) g)
    (hd : ∀ a ∈ P.s, g a ∈ disc 1000 (c a)) :
    Tube P g f where
  center := hg
  fringe := by
    have idf : Fringe (.whole (disc 1000 0)) (-1000) (fun x : X => x) := by
      refine .whole .id (fun x hx => ?_) .id
      rw [mem_disc, sub_zero] at hx
      exact hx.price.mono (by rarith)
    refine (h.comp .left).eval (hg.left.add idf.right) ?_
    intro j hj
    rw [← disc_eq (hd _ hj.1)]
    rw [mem_disc, add_sub_cancel_left]
    have hm : j.2 ∈ disc 1000 (0 : X) := hj.2
    rwa [mem_disc, sub_zero] at hm

end Tube
end Tube

/-! ## Yang–Mills

Work first at stage level. We keep the finite-jet formula abstract,
specifying it via factorization and its regularity on a convenient
domain. This is also useful *before* the day's data are fully available.
-/

/-- Geometry for spacetime arguments near the wall. -/
def nearWall : Pad (KV 4) :=
  (Mesh.disc (σG/1000) {x | High 0 (z x)}).pad

structure Ready (s : Stage) (x : KV 4) (J : Bundle (Paint K)) : Prop where
  value : Price 0 J.1
  total : Price (-1) J
  det : ExactPrice 0 (fabric s x J).det

/-- Convenient domain for spacetime and jet. -/
def page (s : Stage) : Pad (KV 4 × Bundle (Paint K)) :=
  (nearWall.prod (.whole univ)).cut {p | Ready s p.1 p.2}

/-- Factorization and regularity. -/
structure Written (s : Stage) (f : KV 4 → Bundle (Paint K) → Paint K) : Prop where
  eq {x} {y : KV 4 → Paint K} (hx : High 0 (z x)) (hy : HolAt y x)
      (hd : (s.seed.drum.fabric y x).det ≠ 0) :
    s.seed.drum.wave s.seed.ink y x = f x (bundle x y)
  fringe : Fringe (page s) (-2) (fun p => f p.1 p.2)

/-- Yang–Mills reduced wave operator on finite jets. -/
def yy (s : Stage) : KV 4 → Bundle (Paint K) → Paint K :=
  Classical.epsilon (Written s)

/-! ## Stamps -/

abbrev yJet (d : Day) (x : KV 4) := bundle x d.y
abbrev gJet (d : Day) (x : KV 4) := bundle x d.g
abbrev oJet (d : Day) (x : TS K) := bundleOpt d.toStage x (d.g, d.seed.a)

/-- Tubes for our four operators.

For Einstein, fabric, and the optical equation, the factorization
is available without any tube (see `ein_eq`, `fabric_eq`, `opt_eq`).
For the Yang–Mills wave equation we give factorization in the tube.

For the three spacetime operators we give the results at width σG
(wall mesh), so one can restrict. For the optical operator we allow
a perturbation of the loft (the raw target), and widths from σG to
three times that.
-/
structure Stamps (d : Day) : Prop where
  yy : Tube (Mesh.wall σG Yard).pad (yJet d) (Letter.yy d.toStage)
  yy_eq {x} {y : KV 4 → Paint K} (hx : x ∈ Yard) (hy : HolAt y x)
      (h : bundle x y ∈ disc 1000 (yJet d x)) :
    d.seed.drum.wave d.seed.ink y x = Letter.yy d.toStage x (bundle x y)
  fabric : Tube (Mesh.wall σG Yard).pad (yJet d) (Letter.fabric d.toStage)
  ein : Tube (Mesh.wall σG (d.booth.Ice d.ret)).pad (gJet d) Letter.ein
  opt {r : ℝ} (hr : r ∈ Icc σG (3 * σG)) {u : TS K → K}
      (hu : Fringe (Mesh.disc r univ).pad 1000 u) :
    Tube (Mesh.disc r (d.booth.Reel d.ret)).pad (oJet d)
      (Letter.opt d.toStage (d.seed.loft + u))

theorem Stamps.opt_seed {d : Day} (h : Stamps d) :
    Tube (Mesh.disc σG (d.booth.Reel d.ret)).pad (oJet d)
      (Letter.opt d.toStage d.seed.loft) := by
  have e := h.opt (r := σG) (u := 0) ⟨le_rfl, by rarith⟩ (.const .zero)
  rwa [add_zero] at e

/-- Interface to get the stamps, not requiring that we know the
residual estimates yet. Also includes the wall results in extra
generality. -/
class Theory : Prop where
  yy [Zoom] {s : Stage} (h : s.Good) : Written s (Letter.yy s)
  fabric [Zoom] {s : Stage} (h : s.Good) :
    Fringe (nearWall.prod (.whole {v | Price 0 v})) 0
      (fun p => s.seed.drum.fabricAt p.1 p.2)
  stamp [Zoom] {d : Day}
      (hg : d.toStage.Good)
      (hb : Ground d.booth d.g d.fleet d.ret)
      (hn : d.toStage.Cloth d.g)
      (hh : d.toStage.Hues)
      (hy : Stored 0 (σG/100) d.booth.spacePer d.y)
      (he : ∀ x ∈ Day.hall, d.g x = d.seed.drum.fabric d.y x)
      (hk : (10 : ℝ)^100 ≤ d.k) :
    Stamps d

theorem stamp [Theory] {d : Day} (h : d.Sound) (hk : (10 : ℝ)^100 ≤ d.k) :
    Stamps d :=
  Theory.stamp h.good h.ground h.cloth h.hues h.stored h.fabric hk

/-! ## Useful valuation estimates for the two lowest variations -/

section Estimates

abbrev twice {A B : Type} [Add A] [SMul K A] [Sub B] [SMul K B] [Prices B]
    (f : A → B) (x v w : A) : B :=
  difZ (fun z => difZ f z w) x v

variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [ArcTheory] {f : A → B} {x y v w v' w' : A} {p q r s t u : ℝ}

theorem twice_comm (h : HolAt f x) (v w : A) :
    twice f x v w = twice f x w v :=
  h.difZ_comm v w

def twiceLinear (h : HolAt f x) : A →ₗ[K] A →ₗ[K] B where
  toFun v := {
    toFun w := twice f x v w
    map_add' w w' := by
      simp_rw [twice_comm h v]
      exact (h.holAt_difZ_const v).difZ_dir_add w w'
    map_smul' c w := by
      simp_rw [twice_comm h v]
      exact (h.holAt_difZ_const v).difZ_dir_smul c w }
  map_add' v v' := LinearMap.ext fun w => (h.holAt_difZ_const w).difZ_dir_add v v'
  map_smul' c v := LinearMap.ext fun w => (h.holAt_difZ_const w).difZ_dir_smul c v

theorem twiceLinear_apply (h : HolAt f x) (v w : A) : twiceLinear h v w = twice f x v w :=
  rfl

namespace Sleeve

theorem price_sub (h : Sleeve x f) (hy : y ∈ disc 1000 x) (hd : Price r (y - x)) :
    Price (r - 2000) (f y - f x) :=
  (h.hol.price_sub_disc h.price hy mem_disc_self hd).mono (by rarith)

theorem taylor (h : Sleeve x f) (hy : y ∈ disc 1000 x) (hd : Price r (y - x)) :
    Price (2*r - 3000) (f y - f x - difZ f x (y - x)) :=
  (h.hol.price_sub_difZ_disc h.price hy hd).mono (by rarith)

theorem price_dif (h : Sleeve x f) (hv : Price p v) :
    Price (p - 2000) (difZ f x v) :=
  (h.hol.price_difZ_disc h.price mem_disc_self hv).mono (by rarith)

theorem shift_dif (h : Sleeve x f) (hy : y ∈ disc 1000 x) (hd : Price r (y - x))
    (hv : Price p v) : Price (r+p - 3000) (difZ f y v - difZ f x v) :=
  ((h.hol.hol_difZ_const (.disc ..) v).price_sub_disc
    (fun _ hz => (h.shift hz).price_dif hv) hy mem_disc_self hd).mono (by rarith)

theorem price_twice (h : Sleeve x f) (hv : Price p v) (hw : Price q w) :
    Price (p+q - 3000) (twice f x v w) :=
  ((h.hol.hol_difZ_const (.disc ..) w).price_difZ_disc
    (fun _ hz => (h.shift hz).price_dif hw) mem_disc_self hv).mono (by rarith)

theorem shift_twice (h : Sleeve x f) (hy : y ∈ disc 1000 x) (hd : Price r (y - x))
    (hv : Price p v) (hw : Price q w) :
    Price (r+p+q - 4000) (twice f y v w - twice f x v w) :=
  (((h.hol.hol_difZ_const (.disc ..) w).hol_difZ_const (.disc ..) v).price_sub_disc
    (fun _ hz => (h.shift hz).price_twice hv hw) hy mem_disc_self hd).mono (by rarith)

theorem diff_twice (h : Sleeve x f) (hv : Price p v) (hw' : Price q w')
    (hdv : Price s (v' - v)) (hdw : Price t (w' - w))
    (hs : u ≤ s+q - 3000) (ht : u ≤ p+t - 3000) :
    Price u (twice f x v' w' - twice f x v w) := by
  apply Price.sub_trans (b := twice f x v w')
  · rw [twice_comm h.holAt v', twice_comm h.holAt v]
    change Price _ (twiceLinear h.holAt w' v' - twiceLinear h.holAt w' v)
    rw [← map_sub]
    exact (h.price_twice hw' hdv).mono (by rarith [hs])
  · change Price _ (twiceLinear h.holAt v w' - twiceLinear h.holAt v w)
    rw [← map_sub]
    exact (h.price_twice hv hdw).mono ht

variable {Z W : Type} [Hue A Z] [Tint Z A] [Prices Z] [Tint.Priced Z A]
  [Hue B W] [Tint W B] [Prices W] [Tint.Priced W B]

variable {a b a' b' : Z}

theorem price_var1 (h : Sleeve x f) (ha : Price p a) :
    Price (p - 2000) (var1 f x a) := by
  obtain ⟨ar, ai⟩ := (Tint.price_iff (A := A)).mp ha
  rw [var1, tint, Tint.price_iff (A := B), Tint.re_pack, Tint.im_pack]
  exact ⟨h.price_dif ar, h.price_dif ai⟩

theorem price_var2 (h : Sleeve x f) (ha : Price p a) (hb : Price q b) :
    Price (p+q - 3000) (var2 f x a b) := by
  obtain ⟨ar, ai⟩ := (Tint.price_iff (A := A)).mp ha
  obtain ⟨br, bi⟩ := (Tint.price_iff (A := A)).mp hb
  rw [var2, tint2, Tint.price_iff (A := B), Tint.re_pack, Tint.im_pack]
  exact ⟨(h.price_twice ar br).sub (h.price_twice ai bi),
    (h.price_twice ai br).add (h.price_twice ar bi)⟩

variable [AddCommGroup W] [Tint.Plus W B]

theorem shift_var1 (h : Sleeve x f) (hy : y ∈ disc 1000 x) (hd : Price r (y - x))
    (ha : Price p a) : Price (r+p - 3000) (var1 f y a - var1 f x a) := by
  obtain ⟨ar, ai⟩ := (Tint.price_iff (A := A)).mp ha
  rw [Tint.price_iff (A := B)]
  simp only [var1, tint, Tint.re_sub, Tint.im_sub, Tint.re_pack, Tint.im_pack]
  exact ⟨h.shift_dif hy hd ar, h.shift_dif hy hd ai⟩

theorem shift_var2 (h : Sleeve x f) (hy : y ∈ disc 1000 x) (hd : Price r (y - x))
    (ha : Price p a) (hb : Price q b) :
    Price (r+p+q - 4000) (var2 f y a b - var2 f x a b) := by
  obtain ⟨ar, ai⟩ := (Tint.price_iff (A := A)).mp ha
  obtain ⟨br, bi⟩ := (Tint.price_iff (A := A)).mp hb
  rw [Tint.price_iff (A := B)]
  simp only [var2, tint2, Tint.re_sub, Tint.im_sub, Tint.re_pack, Tint.im_pack]
  rw [add_sub_add_comm, sub_sub_sub_comm]
  exact ⟨(h.shift_twice hy hd ar br).sub (h.shift_twice hy hd ai bi),
    (h.shift_twice hy hd ai br).add (h.shift_twice hy hd ar bi)⟩

variable [AddCommGroup Z] [Tint.Plus Z A]

theorem diff_var1 (h : Sleeve x f) (hd : Price s (a' - a)) :
    Price (s - 2000) (var1 f x a' - var1 f x a) := by
  rw [Tint.price_iff (A := A), Tint.re_sub, Tint.im_sub] at hd
  rw [Tint.price_iff (A := B)]
  simp only [var1, tint, Tint.re_sub, Tint.im_sub, Tint.re_pack, Tint.im_pack,
    ← h.holAt.difZ_dir_sub]
  exact ⟨h.price_dif hd.1, h.price_dif hd.2⟩

theorem diff_var2 (h : Sleeve x f) (ha : Price p a) (hb' : Price q b')
    (hda : Price s (a' - a)) (hdb : Price t (b' - b))
    (hs : u ≤ s+q - 3000) (ht : u ≤ p+t - 3000) :
    Price u (var2 f x a' b' - var2 f x a b) := by
  obtain ⟨ar, ai⟩ := (Tint.price_iff (A := A)).mp ha
  obtain ⟨br, bi⟩ := (Tint.price_iff (A := A)).mp hb'
  rw [Tint.price_iff (A := A), Tint.re_sub, Tint.im_sub] at hda hdb
  rw [Tint.price_iff (A := B)]
  simp only [var2, tint2, Tint.re_sub, Tint.im_sub, Tint.re_pack, Tint.im_pack]
  rw [add_sub_add_comm, sub_sub_sub_comm]
  exact ⟨(h.diff_twice ar br hda.1 hdb.1 hs ht).sub (h.diff_twice ai bi hda.2 hdb.2 hs ht),
    (h.diff_twice ai br hda.2 hdb.1 hs ht).add (h.diff_twice ar bi hda.1 hdb.2 hs ht)⟩

end Sleeve

end Estimates

/-! ## The conjugate-pair prepayment estimate -/

section Pay

open Tint (re im)

section

variable {A B Z : Type} [Add A] [SMul K A] [AddCommGroup B] [Module K B]
    [Prices B] [Tint Z A]

/-- A single conjugate-pair correction. -/
def coin (f : A → B) (x : A) (v : Z) : B :=
  twice f x (re v) (re v) + twice f x (im v) (im v)

theorem prepaid_eq [Arcs B] [Cart B] (μ : MeasureZ (Label K)) (f : A → B)
    (x : A) (V : Label K → Bool → Z) :
    prepaid μ f x V = f x + ∫ᶻ l, ∑ i, coin f x (V l i) ∂μ :=
  rfl

end

namespace Sleeve

variable {A B Z : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Tint Z A]
  [ArcTheory] {f : A → B} {x y : A} {p r : ℝ}

section

variable {v v' : Z}

theorem coin_eq {W : Type} [Hue A Z] [Hue B W] [Tint W B]
    (h : Sleeve x f) (v : Z) :
    coin f x v = re (var2 f x v (Tint.bar v)) := by
  rw [var2, tint2, Tint.re_pack, Tint.re_bar, Tint.im_bar]
  change _ = twice f x _ _ - twiceLinear h.holAt _ (-_)
  rw [map_neg, sub_neg_eq_add]
  rfl

variable [Prices Z] [Tint.Priced Z A]

theorem price_coin (h : Sleeve x f) (hv : Price p v) :
    Price (2*p - 3000) (coin f x v) := by
  obtain ⟨vr, vi⟩ := (Tint.price_iff (A := A)).mp hv
  rw [two_mul]
  exact (h.price_twice vr vr).add (h.price_twice vi vi)

theorem shift_coin (h : Sleeve x f) (hy : y ∈ disc 1000 x) (hd : Price r (y - x))
    (hv : Price p v) :
    Price (r + 2*p - 4000) (coin f y v - coin f x v) := by
  obtain ⟨vr, vi⟩ := (Tint.price_iff (A := A)).mp hv
  rw [coin, coin, add_sub_add_comm, two_mul, ← add_assoc]
  exact (h.shift_twice hy hd vr vr).add (h.shift_twice hy hd vi vi)

theorem diff_coin [AddCommGroup Z] [Tint.Plus Z A] (h : Sleeve x f)
    (hv : Price p v) (hv' : Price p v') (hd : Price r (v' - v)) :
    Price (p+r - 3000) (coin f x v' - coin f x v) := by
  obtain ⟨vr, vi⟩ := (Tint.price_iff (A := A)).mp hv
  obtain ⟨vr', vi'⟩ := (Tint.price_iff (A := A)).mp hv'
  rw [Tint.price_iff (A := A), Tint.re_sub, Tint.im_sub] at hd
  rw [coin, coin, add_sub_add_comm]
  exact (h.diff_twice vr vr' hd.1 hd.1 (by rarith) (by rarith)).add
    (h.diff_twice vi vi' hd.2 hd.2 (by rarith) (by rarith))

end

omit [Zoom] [ArcTheory] in
private theorem lin_sum {𝕜 ι X Y : Type} [Field 𝕜] [Fintype ι] [DecidableEq ι]
    [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y]
    (e : X ≃ₗ[𝕜] ι → 𝕜) (L : X →ₗ[𝕜] X →ₗ[𝕜] Y) (a b : X) :
    ∑ i, e a i • L (e.symm (Pi.single i 1)) b = L a b := by
  change ∑ i, e a i • L.flip b (e.symm (Pi.single i 1)) = L.flip b a
  simp only [← map_smul, ← map_sum, ← Pi.single_smul, smul_eq_mul, mul_one,
    Finset.univ_sum_single, LinearEquiv.symm_apply_apply]

variable {A₀ S : Type} [Reps A A₀] [Reps B S]
    [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]
    [AddCommGroup S] [Module ℝ S] [RepsCart B S]

section

variable {I I₀ : Type} [Reps I I₀] {s : Set I}

theorem lifts_twice (h : Sleeve x f) {a b : I → A} (ha : LiftsOn a s) (hb : LiftsOn b s) :
    LiftsOn (fun j => twice f x (a j) (b j)) s := by
  classical
  let := Fintype.ofFinite (Cart.Index A)
  refine LiftsOn.congr ?_ (fun j _ => lin_sum Cart.coord (twiceLinear h.holAt) (a j) (b j))
  exact .sum fun i _ => (ha.coord.apply i).smul (hb.linear _)

end

variable {T : Type} [AddCommGroup Z] [Module K Z] [Prices Z] [Arcs Z] [Cart Z]
    [Tint.Plus Z A] [Tint.Via K Z A] [Reps Z T] [AddCommGroup T] [Module ℝ T] [RepsCart Z T]

include A₀ S

theorem lifts_coin (h : Sleeve x f) {I I₀ : Type} [Reps I I₀] {s : Set I}
    {a : I → Z} (ha : LiftsOn a s) :
    LiftsOn (fun j => coin f x (a j)) s := by
  have r := ha.linear ((LinearMap.fst ..).comp (Tint.axes K Z).toLinearMap)
  have i := ha.linear ((LinearMap.snd ..).comp (Tint.axes K Z).toLinearMap)
  exact (h.lifts_twice r r).add (h.lifts_twice i i)

variable [Tint.Priced Z A] [GenericTheory]
    {μ : MeasureZ (Label K)} [μ.Finite] {m : ℝ} {V : Label K → Bool → Z}

/-- Price of the conjugate-pair correction. -/
theorem prepaid_sub (h : Sleeve x f) (hm : Price m μ.mass)
    (hv : LiftsOn V μ.set) (hp : ∀ l ∈ μ.set, Price p (V l)) :
    Price (m + 2*p - 3000) (prepaid μ f x V - f x) := by
  rw [prepaid_eq, add_sub_cancel_left, add_sub_assoc]
  exact price_integralZ_finite hm (.sum fun i _ => h.lifts_coin (hv.apply i))
    (fun l hl => .sum fun i _ => h.price_coin (hp l hl i))

/-- Compare an effectively corrected expression at x with the prepaid one
at y.

* At x the correction is given as a sum (integral) over labels. For
  each label we have identified it, modulo error, with the conjugate
  pair terms plus the linear effect of a jet correction W.
* So to match prepayment at y, we'd like y to equal `x + ∫ W`.
* If it doesn't, the difference shows up (to our precision) only
  in the first derivative of f at x.

Here the cost t must absorb: (a) the Taylor remainder for x to y,
(b) the cost of changing the base point for the conjugate pair,
and (c) the stated error in the identification.
-/
theorem pay (h : Sleeve x f) (hm : Price m μ.mass)
    (hv : LiftsOn V μ.set) (hp : ∀ l ∈ μ.set, Price p (V l))
    (hy : y ∈ disc 1000 x) (hd : Price r (y - x))
    {R : Label K → B} (hR : LiftsOn R μ.set) {W : Label K → A} (hW : LiftsOn W μ.set)
    {t : ℝ} (htaylor : t ≤ 2*r - 3000) (hpair : t ≤ m + r + 2*p - 4000)
    (hid : ∀ l ∈ μ.set,
      Price (t-m) (R l - (difZ f x (W l) + ∑ i, coin f x (V l i)))) :
    Price t (f x + integralZ μ R - prepaid μ f y V -
      difZ f x (x - y + integralZ μ W)) := by
  let G (l : Label K) := R l - (difZ f x (W l) + ∑ i, coin f y (V l i))
  have hl : LiftsOn G μ.set :=
    hR.sub ((hW.linear h.holAt.difZLinear).add
      (.sum fun i _ => (h.shift hy).lifts_coin (hv.apply i)))
  have hg : Price t (integralZ μ G) := by
    have he : ∀ l ∈ μ.set, Price (t-m) (G l) := by
      intro l hl'
      refine (hid l hl').sub_trans ?_
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      exact .sum fun i _ => (h.shift_coin hy hd (hp l hl' i)).sub_symm.mono (by rarith [hpair])
    exact (price_integralZ_finite hm hl he).mono (by rarith)
  convert hg.sub ((h.taylor hy hd).mono htaylor) using 1
  dsimp only [G]
  have map_lin : difZ f x (integralZ μ W) = ∫ᶻ l, difZ f x (W l) ∂μ :=
    map_integralZ μ W h.holAt.difZLinear
  rw [integralZ_sub, integralZ_add, prepaid_eq, h.holAt.difZ_dir_add, map_lin,
    h.holAt.difZ_dir_sub, h.holAt.difZ_dir_sub]
  abel

end Sleeve

end Pay

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Letter
