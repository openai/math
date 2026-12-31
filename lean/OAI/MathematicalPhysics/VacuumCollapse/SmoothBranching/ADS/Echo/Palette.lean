module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.BoxPatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.RaysPalette
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Echo palettes

Bookkeeping for simultaneous regularity, frequency and torus-charge restrictions.
Used in the inverse construction and for its applications, especially the station
mechanics. See ADS qecho.

Three levels:

* A single charge, tested in box charts (`Paint`, `Brush`).
* Periodic fields tested at each charge (`Plan.Bulk`, `Plan.Face`).
* Families of fields; add (absolute) price bounds and regularity in parameters
  (`Family.Bulk`, `Family.Face`). Our solvers will be deterministic, preserving
  such families.

In all three levels vectors are handled coordinate-wise.

## Price/width notation

`Price w` is size at most d^w in valuation; `High w` means strict. Use `≪` informally
for a strict inequality (left smaller by some positive power-of-d factor).

For a valid plan `P`, `P.s.L` is the null-coordinate width, and the tier `P.p`
sets an additional common factor d^p for chart sizes; see `Echo.Box`. The k-parameter
for validity bounds price-costs of the configuration, in particular how small its
widths can be.

## Definitional equations

For `Plan.Bulk`, `Plan.Face`, `Family.Bulk`, `Family.Face`, the definition just quantifies
over `Cart.Index`, asking for the scalar conditions (`BulkScalar`, `FaceScalar`) for
each component of the vector/tensor. E.g., for a matrix over `K`, after proving the
palette hypotheses entry-wise, putting the matrix together is direct.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab Rays

variable [Request] [Design] [Block]

variable [Loom]

namespace Plan

/-! ## Core and rim widths -/

variable (P : Plan)

/-- Required spatial width in the core (sine of radius ≪ width).
The default (`heat = none`) is a full Cartesian box span. If hot,
say with parameter j:
* inside a ball of radius b=d^j · width, width b;
* outside, angular-width rule (spatial width d^p · radius).
Here inside means strictly in (`≪`).

This spatial allowance will be useful e.g. when cutting to a neck
or allowing high spacelike frequencies from a central source. -/
def coreWidth (x : KESU) : K := by
  classical
  exact match P.heat with
    | none => Box.spanAt P.s.L P.p x.1
    | some j =>
      let b := mon j * P.s.L x.1
      if High 0 (Rays.s x / b) then b else mon P.p * Rays.s x

/-- Through-width on the closed physical half in the core, using
`coreWidth` for space; temporal width always a full box span. -/
def coreDisc (x : KESU) : Set KESU :=
  {y ∈ KESU.half |
    High P.p ((y.1 - x.1) / P.s.L x.1) ∧
    High 0 ((P.coreWidth x)⁻¹ • (y.2.1 - x.2.1))}

/-- Tangential angular cost near the wall: twice tier at a sheet,
single tier otherwise. -/
def rimWidth (x : KESU) : ℝ := by
  classical
  exact if ∃ i, Hit P x i then 2*P.p else P.p

/-- Transverse width near the wall. Off sheets we maintain good width
in the normal direction also (allowing for thin collar cutoffs).
This helps when switching to narrower strips. -/
def rimDepth (x : KESU) : K := by
  classical
  exact if ∃ i, Hit P x i then mon (2*P.p) * P.s.L (mid x)
        else KESU.z x + mon 1.2 * P.s.L (mid x)

/-- Through-width on the closed physical half in the rim. -/
def rimDisc (x : KESU) : Set KESU :=
  {y ∈ KESU.half |
    High (P.rimWidth x) ((y.1 - x.1) / P.s.L (mid x)) ∧
    High (P.rimWidth x) (n y - n x) ∧
    High 0 ((χ y - χ x) / P.rimDepth x)}

/-! ## Single charge -/

/-- Wave-front constraints, including special core rule (neutrality
and through-width). `x` is a cylinder point on the physical half.
In the rim, frequency testing is purely tangential (`Box.Saw`). -/
structure Wash (ν : Phase) (u : KESU → KC) : Prop where
  neutral (x) : x ∈ KESU.half → Core P.s.L x → u x ≠ 0 → ν = 0
  core (x) : x ∈ KESU.half → Core P.s.L x → Hol u (P.coreDisc x)
  allow (x) : x ∈ KESU.half → ¬ Core P.s.L x →
    ∀ η, Box.Saw P.s.L P.p x u η → Allow P x ν (Box.dual P.s.L P.p x η)

/-- Bulk palette for a single charge. Besides `Wash`, we impose
regularity in the rim including the transverse direction. -/
structure Paint (ν : Phase) (u : KESU → KC) : Prop extends Wash P ν u where
  rim (x) : x ∈ KESU.half → Rim P.s.L P.p x → Hol u (P.rimDisc x)

/-- Wall palette for a single charge. -/
def Brush (ν : Phase) (u : KCyl → KC) : Prop :=
  ∀ x : KESU, KESU.z x = 0 → ∀ η,
    Box.Saw P.s.L P.p x (fun y => u (y.1, KSph.toSph (KS3.xyz y.2))) η →
    Allow P x ν (Box.dual P.s.L P.p x η)

/-! ## Lab fields

The domain for bulk fields is all of the closed disk tube.
Like elsewhere for lab fields, the functions are understood to be extended
with regularity through the wall (see `RegularZ`). For construction with
extensions, we can use `kExtend`.
-/

/-- Scalar version of `Plan.Bulk`. -/
structure BulkScalar (k : ℝ) (f : TField K) : Prop where
  perT : PerT f kTube
  regular : RegularZ (2*k) (Function.uncurry f) (Set.univ ×ˢ kTube)
  order (x) : x ∈ kTube → Phase.Order 2 (fun θ => f θ x)
  paint (ν) : Phase.Label ν →
    P.Paint ν (fun x => Phase.coeff (fun θ => (f θ (KESU.stereo x) : KC)) ν)

/-- Scalar version of `Plan.Face`. -/
structure FaceScalar (k : ℝ) (f : WField K) : Prop where
  perW : PerW f
  regular : RegularZ (2*k) (Function.uncurry f) Set.univ
  order (x) : Phase.Order 2 (fun θ => f θ x)
  brush (ν) : Phase.Label ν → P.Brush ν (fun x => Phase.coeff (fun θ => (f θ x : KC)) ν)

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Palette for a bulk lab field. -/
def Bulk (k : ℝ) (f : TField A) : Prop :=
  ∀ i, P.BulkScalar k (fun θ x => Cart.coord (f θ x) i)

/-- Palette for a lab wall field. -/
def Face (k : ℝ) (f : WField A) : Prop :=
  ∀ i, P.FaceScalar k (fun θ x => Cart.coord (f θ x) i)

end Plan

/-! ## Families -/

/-- Family settings. The analytic motions we test are prescribed by `paths`.
Here `paths μ f` calls for testing along curve `μ` in parameter space, with
rephasing motion `f` of null coordinates.

For families, joint lifting over `dom` and arc preservation along these paths
are two separate requirements. For lifting-only problems we can select
no paths; for arc-only problems we can use a constant-representation
instance on `X` to make lifting automatic given pointwise lifting. -/
structure Family (X : Type) where
  k : ℝ
  plan : X → Plan
  dom : Set X
  paths : (K → X) → (K → K → K) → Prop

namespace Family

variable {X R : Type} [Reps X R] (F : Family X)

/-- Actual settings requirements. -/
structure Valid : Prop where
  lower : 10 * Jj ≤ F.k
  plan (a) : a ∈ F.dom → (F.plan a).Valid F.k
  joint : Strip.Joint (fun a => (F.plan a).s) F.dom
  mapsTo {μ f} : F.paths μ f → Set.MapsTo μ delta F.dom
  slide {μ f} : F.paths μ f → Strip.Slide (fun t => (F.plan (μ t)).s) F.k f

/-- Family regularity and price for a single item (like a speed vector). -/
structure Item (w : ℝ) {B T : Type} [Prices B] [Arcs B] [Reps B T] (y : X → B) : Prop where
  price (a) : a ∈ F.dom → Price w (y a)
  lifts : LiftsOn y F.dom
  arc {μ f} : F.paths μ f → Arc (fun t => y (μ t))

/-- Scalar version of `Family.Bulk`. -/
structure BulkScalar (w : ℝ) (u : X → TField K) : Prop where
  bulk (a) : a ∈ F.dom → (F.plan a).BulkScalar F.k (u a)
  price (a) : a ∈ F.dom → ∀ θ x, x ∈ kTube → Price w (u a θ x)
  joint : JointT u F.dom kTube
  arc {μ f} : F.paths μ f → ∀ θ x, x ∈ kTube →
    Arc (fun t => u (μ t) θ (Box.turnT (f t) x))

/-- Scalar version of `Family.Face`. -/
structure FaceScalar (w : ℝ) (u : X → WField K) : Prop where
  face (a) : a ∈ F.dom → (F.plan a).FaceScalar F.k (u a)
  price (a) : a ∈ F.dom → ∀ θ x, Price w (u a θ x)
  joint : JointW u F.dom
  arc {μ f} : F.paths μ f → ∀ θ x, Arc (fun t => u (μ t) θ (Box.turnW (f t) x))

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Palette family of bulk fields. -/
def Bulk (w : ℝ) (u : X → TField A) : Prop :=
  ∀ i, F.BulkScalar w (fun a θ x => Cart.coord (u a θ x) i)

/-- Palette family of wall fields. -/
def Face (w : ℝ) (u : X → WField A) : Prop :=
  ∀ i, F.FaceScalar w (fun a θ x => Cart.coord (u a θ x) i)

end Family

/-! ## Components and accessors -/

namespace Plan

variable {P : Plan} {k k' : ℝ}

theorem Bulk.scalar {f : TField K} (h : P.Bulk k f) : P.BulkScalar k f := h ()

theorem BulkScalar.toBulk {f : TField K} (h : P.BulkScalar k f) : P.Bulk k f := fun _ => h

theorem Face.scalar {f : WField K} (h : P.Face k f) : P.FaceScalar k f := h ()

theorem FaceScalar.toFace {f : WField K} (h : P.FaceScalar k f) : P.Face k f := fun _ => h

variable {A T : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {u : TField A} {v : WField A}

theorem Bulk.paint (h : P.Bulk k u) (i) (ν) (hν : Phase.Label ν) :
    P.Paint ν (fun x => Phase.coeff
      (fun θ => (Cart.coord (u θ (KESU.stereo x)) i : KC)) ν) :=
  (h i).paint ν hν

theorem Face.brush (h : P.Face k v) (i) (ν) (hν : Phase.Label ν) :
    P.Brush ν (fun x => Phase.coeff (fun θ => (Cart.coord (v θ x) i : KC)) ν) :=
  (h i).brush ν hν

theorem Bulk.perT (h : P.Bulk k u) : PerT u kTube where
  phase x hx θ ν hν := Cart.coord.injective (funext fun i =>
    (h i).perT.phase x hx θ ν hν)
  time θ t x hx j hj := Cart.coord.injective (funext fun i =>
    (h i).perT.time θ t x hx j hj)

theorem Face.perW (h : P.Face k v) : PerW v where
  phase x θ ν hν := Cart.coord.injective (funext fun i =>
    (h i).perW.phase x θ ν hν)
  time θ t x j hj := Cart.coord.injective (funext fun i =>
    (h i).perW.time θ t x j hj)

private theorem order_of_coord {f : Phase → A}
    (h : ∀ i, Phase.Order 2 (fun θ => Cart.coord (f θ) i)) : Phase.Order 2 f := by
  have h' : Phase.Order 2 (fun θ => Cart.coord (f θ)) := Phase.order_pi.mpr h
  simpa only [LinearEquiv.symm_apply_apply] using h'.map Cart.coord.symm

theorem Bulk.order (h : P.Bulk k u) (x) (hx : x ∈ kTube) :
    Phase.Order 2 (fun θ => u θ x) :=
  order_of_coord (fun i => (h i).order x hx)

theorem Face.order (h : P.Face k v) (x) : Phase.Order 2 (fun θ => v θ x) :=
  order_of_coord (fun i => (h i).order x)

theorem Bulk.mono (h : P.Bulk k u) (hk : k ≤ k') : P.Bulk k' u :=
  fun i => { h i with
    regular := (h i).regular.weaken
      (mul_le_mul_of_nonneg_left hk (by norm_num)) }

theorem Face.mono (h : P.Face k v) (hk : k ≤ k') : P.Face k' v :=
  fun i => { h i with
    regular := (h i).regular.weaken
      (mul_le_mul_of_nonneg_left hk (by norm_num)) }

variable [Reps A T] [AddCommGroup T] [Module ℝ T] [RepsCart A T]

theorem Bulk.regularZ (h : P.Bulk k u) :
    RegularZ (2*k) (Function.uncurry u) (Set.univ ×ˢ kTube) where
  lifts := LiftsOn.coord_iff.mpr fun i => (h i).regular.lifts
  hol x hx _ hg hm := Cart.arc_iff.mpr fun i => (h i).regular.hol x hx hg hm

theorem Face.regularZ (h : P.Face k v) :
    RegularZ (2*k) (Function.uncurry v) Set.univ where
  lifts := LiftsOn.coord_iff.mpr fun i => (h i).regular.lifts
  hol x hx _ hg hm := Cart.arc_iff.mpr fun i => (h i).regular.hol x hx hg hm

theorem Bulk.smoothT (h : P.Bulk k u) : SmoothT u kTube :=
  ⟨h.perT, h.regularZ.smoothZ⟩

theorem Face.smoothW (h : P.Face k v) : SmoothW v :=
  ⟨h.perW, h.regularZ.smoothZ⟩

end Plan

namespace Family

variable {X R : Type} [Reps X R] {F : Family X} {w w' : ℝ}

theorem Item.mono {B T : Type} [Prices B] [Arcs B] [Reps B T]
    {y : X → B} (h : F.Item w y) (hw : w' ≤ w) : F.Item w' y :=
  { h with price := fun a ha => (h.price a ha).mono hw }

theorem Bulk.scalar {f : X → TField K} (h : F.Bulk w f) :
    F.BulkScalar w f := h ()

theorem BulkScalar.toBulk {f : X → TField K} (h : F.BulkScalar w f) :
    F.Bulk w f := fun _ => h

theorem Face.scalar {f : X → WField K} (h : F.Face w f) :
    F.FaceScalar w f := h ()

theorem FaceScalar.toFace {f : X → WField K} (h : F.FaceScalar w f) :
    F.Face w f := fun _ => h

variable {A T : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {u : X → TField A} {v : X → WField A}

theorem Bulk.bulk (h : F.Bulk w u) (a) (ha : a ∈ F.dom) :
    (F.plan a).Bulk F.k (u a) :=
  fun i => (h i).bulk a ha

theorem Face.face (h : F.Face w v) (a) (ha : a ∈ F.dom) :
    (F.plan a).Face F.k (v a) :=
  fun i => (h i).face a ha

theorem Bulk.price (h : F.Bulk w u) (a) (ha : a ∈ F.dom) (θ x) (hx : x ∈ kTube) :
    Price w (u a θ x) :=
  Cart.price_iff.mpr fun i => (h i).price a ha θ x hx

theorem Face.price (h : F.Face w v) (a) (ha : a ∈ F.dom) (θ x) :
    Price w (v a θ x) :=
  Cart.price_iff.mpr fun i => (h i).price a ha θ x

theorem Bulk.arc (h : F.Bulk w u) {μ f} (hp : F.paths μ f) (θ x) (hx : x ∈ kTube) :
    Arc (fun t => u (μ t) θ (Box.turnT (f t) x)) :=
  Cart.arc_iff.mpr fun i => (h i).arc hp θ x hx

theorem Face.arc (h : F.Face w v) {μ f} (hp : F.paths μ f) (θ x) :
    Arc (fun t => v (μ t) θ (Box.turnW (f t) x)) :=
  Cart.arc_iff.mpr fun i => (h i).arc hp θ x

theorem Bulk.mono (h : F.Bulk w u) (hw : w' ≤ w) : F.Bulk w' u :=
  fun i => { h i with price := fun a ha θ x hx => ((h i).price a ha θ x hx).mono hw }

theorem Face.mono (h : F.Face w v) (hw : w' ≤ w) : F.Face w' v :=
  fun i => { h i with price := fun a ha θ x => ((h i).price a ha θ x).mono hw }

theorem Bulk.reprice (h : F.Bulk w u)
    (hp : ∀ a ∈ F.dom, ∀ θ x, x ∈ kTube → Price w' (u a θ x)) :
    F.Bulk w' u :=
  fun i => { h i with price := fun a ha θ x hx => Cart.price_iff.mp (hp a ha θ x hx) i }

theorem Face.reprice (h : F.Face w v)
    (hp : ∀ a ∈ F.dom, ∀ θ x, Price w' (v a θ x)) : F.Face w' v :=
  fun i => { h i with price := fun a ha θ x => Cart.price_iff.mp (hp a ha θ x) i }

variable [Reps A T] [AddCommGroup T] [Module ℝ T] [RepsCart A T]

theorem Bulk.joint (h : F.Bulk w u) : JointT u F.dom kTube :=
  LiftsOn.coord_iff.mpr fun i => (h i).joint

theorem Face.joint (h : F.Face w v) : JointW v F.dom :=
  LiftsOn.coord_iff.mpr fun i => (h i).joint

theorem Bulk.mk
    (hb : ∀ a ∈ F.dom, (F.plan a).Bulk F.k (u a))
    (hp : ∀ a ∈ F.dom, ∀ θ x, x ∈ kTube → Price w (u a θ x))
    (hj : JointT u F.dom kTube)
    (ha : ∀ {μ f}, F.paths μ f → ∀ θ x, x ∈ kTube →
      Arc (fun t => u (μ t) θ (Box.turnT (f t) x))) :
    F.Bulk w u :=
  fun i => ⟨fun a h => hb a h i,
    fun a h θ x hx => Cart.price_iff.mp (hp a h θ x hx) i,
    LiftsOn.coord_iff.mp hj i,
    fun h θ x hx => Cart.arc_iff.mp (ha h θ x hx) i⟩

theorem Face.mk
    (hb : ∀ a ∈ F.dom, (F.plan a).Face F.k (v a))
    (hp : ∀ a ∈ F.dom, ∀ θ x, Price w (v a θ x))
    (hj : JointW v F.dom)
    (ha : ∀ {μ f}, F.paths μ f → ∀ θ x, Arc (fun t => v (μ t) θ (Box.turnW (f t) x))) :
    F.Face w v :=
  fun i => ⟨fun a h => hb a h i,
    fun a h θ x => Cart.price_iff.mp (hp a h θ x) i,
    LiftsOn.coord_iff.mp hj i,
    fun h θ x => Cart.arc_iff.mp (ha h θ x) i⟩

end Family

/-! ## Single-plan case -/

namespace Family

def singleton (P : Plan) (k : ℝ) : Family Unit where
  k := k
  plan := fun _ => P
  dom := Set.univ
  paths _ _ := False

variable {P : Plan} {k w : ℝ}

theorem valid_singleton : (singleton P k).Valid ↔ P.Valid k :=
  ⟨fun h => h.plan () (Set.mem_univ ()), fun h =>
    ⟨h.lower, fun _ _ => h, h.strip.joint _, fun h => h.elim, fun h => h.elim⟩⟩

theorem item_singleton {B T : Type} [Prices B] [Arcs B] [Reps B T] {b : B} :
    (singleton P k).Item w (fun _ => b) ↔ Price w b :=
  ⟨fun h => h.price () (Set.mem_univ ()),
   fun h => ⟨fun _ _ => h, .const _, fun h => h.elim⟩⟩

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem bulk_singleton {f : TField A} :
    (singleton P k).Bulk w (fun _ => f) ↔
      P.Bulk k f ∧ ∀ θ x, x ∈ kTube → Price w (f θ x) := by
  refine ⟨fun h => ⟨h.bulk () (Set.mem_univ ()), h.price () (Set.mem_univ ())⟩, ?_⟩
  rintro ⟨h, hp⟩ i
  refine ⟨fun _ _ => h i, fun _ _ θ x hx => Cart.price_iff.mp (hp θ x hx) i,
    ?_, fun h => h.elim⟩
  exact (h i).regular.liftsOn.comp LiftsOn.id.snd (fun _ hx => hx.2)

theorem face_singleton {f : WField A} :
    (singleton P k).Face w (fun _ => f) ↔ P.Face k f ∧ ∀ θ x, Price w (f θ x) := by
  refine ⟨fun h => ⟨h.face () (Set.mem_univ ()), h.price () (Set.mem_univ ())⟩, ?_⟩
  rintro ⟨h, hp⟩ i
  refine ⟨fun _ _ => h i, fun _ _ θ x => Cart.price_iff.mp (hp θ x) i, ?_, fun h => h.elim⟩
  exact (h i).regular.liftsOn.comp LiftsOn.id.snd (fun _ hx => hx.2)

end Family

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
