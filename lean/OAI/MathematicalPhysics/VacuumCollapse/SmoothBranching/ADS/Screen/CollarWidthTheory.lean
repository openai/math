module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kiosk.CollarReel

/-!
# Width theory

Closure rules for `Kiosk.Reel.F`. With `[WidthTheory]`:

* Algebra. Dot notation (e.g. `hf.mul hg`). Linear rules also
  propagate packet cancellation.
* Operations of order one, with loss just the width parameter.
* Face trace and angular means.
* Control all the way through the edge halos.
* Specialization: `Kiosk.Plain.reel` for paths of wide fields.
  For localized costing on a tray of times, restrict to `R.tray T`.

All widths here, including those in the time variable, are in
inner units.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc AxK Kin Kiosk Filter
open scoped Matrix

namespace Kiosk

variable [Zoom]

/-! ## Localization -/

namespace Reel

variable {X : Type}

/-- Restrict to a tray; forget probe tests. -/
def tray (R : Reel X) (T₀ : K) : Reel X where
  w := R.w
  p := R.p
  era x := {T ∈ R.era x | Price 0 (T - T₀)}
  legs := {l ∈ R.legs | ∀ z ∈ delta, Price 0 (l.2 z - T₀)}
  sync x T x' T' := R.sync x T x' T' ∧ Price 0 (T - T₀) ∧ Price 0 (T' - T₀)
  probe _ _ _ := False
  hw := R.hw
  hp h := R.hp h.1
  thick h _ g := ⟨R.thick h.1 g, ((High.price g).mono R.hw).sub_trans h.2⟩
  legs_era h z hz := ⟨R.legs_era h.1 z hz, h.2 z hz⟩
  sync_era h := ⟨⟨(R.sync_era h.1).1,h.2.1⟩, ⟨(R.sync_era h.1).2,h.2.2⟩⟩
  probe_ok h := h.elim

theorem tray_subset (R : Reel X) (T₀) (x) :
    (R.tray T₀).set x ⊆ R.set x :=
  fun _ h => ⟨h.1,h.2.1⟩

variable {X' A A' : Type} [Reps X X']
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A A']
variable {R : Reel X} {b : Weight} {u v : ℝ} {f : X → KV 4 → A}

theorem F.tray (hf : R.F b v f) (T₀) : (R.tray T₀).F b v f where
  reg x := (hf.reg x).mono (R.tray_subset T₀ x)
  price x y hy := hf.price x y (R.tray_subset T₀ x hy)
  joint :=
    let ⟨g,h⟩ := hf.joint
    ⟨g, fun _ hp => h (R.tray_subset T₀ _ hp)⟩
  yaw x y hy := hf.yaw x y (R.tray_subset T₀ x hy)
  arc _ _ h := hf.arc _ _ h.1
  eq _ _ _ _ h := hf.eq _ _ _ _ h.1
  probe _ _ _ h := False.elim h

theorem F.reprice (hf : R.F b v f)
    (hp : ∀ x y, y ∈ R.set x → Price u (f x y)) : R.F b u f :=
  { hf with price := hp }

theorem F.mono (hf : R.F b v f) (hu : u ≤ v) : R.F b u f :=
  hf.reprice fun x y hy => (hf.price x y hy).mono hu

end Reel

/-! ## Screen criterion -/

def TestK (b : Weight) (P : K) (q : K → ℝ) (a : Dials) : Prop :=
  match b with
  | .base => ∀ T, ScanK T (q T) a
  | .packet => HollowK P q a

namespace Reel

variable {X X' : Type} [Reps X X']

/-- Criterion for `R.ScreenF`, in intrinsic variables. -/
structure ScreenOK (R : Reel X) (b : Weight) (v : ℝ) (a : X → Dials) : Prop where
  reg (x) : RegularZ R.w (readK (a x)) (R.era x ×ˢ Set.univ)
  price (x T) (h : T ∈ R.era x) (n) : Price v (readK (a x) (T,n))
  joint : LiftsOn (Function.uncurry (readK ∘ a)) {p | p.2.1 ∈ R.era p.1}
  yaw (x T) (h : T ∈ R.era x) (n : KS2) :
    Hol (fun φ => (a x T).1 (pointer (rot φ (ktx 0 n.1)))) (disc (R.p x) 0)
  arc (x T) (h : (x,T) ∈ R.legs) (d) (hd : High R.w d) (n) :
    Arc (fun z => readK (a (x z)) (T z + d, n))
  eq (x T x' T') (h : R.sync x T x' T') (d) (hd : High R.w d) :
    a x (T+d) = a x' (T'+d)
  probe (x P q) (h : R.probe x P q) : TestK b P q (a x)

end Reel

/-! ## Plain profiles -/

/-- Profile of a single wide field (or analytic path). A probe at
width function `q` requires a base field to have temporal width
`q T` at each `T`, or a packet field to be hollow there (i.e.,
annihilate weights having these widths at all `T`). -/
structure Plain where
  P : K
  w : ℝ
  p : ℝ
  probes : Set (K → ℝ)
  pos : 0 < P
  hw : 0 ≤ w
  hp : 0 ≤ p
  le {q} : q ∈ probes → ∀ T, q T ≤ w

namespace Plain

/-- For paths. Besides the legs asking for temporal width 0,
we need only ask for the ordinary parameter path at each time. -/
def reel (σ : Plain) : Reel K where
  w := σ.w
  p _ := σ.p
  era z := {_t | z ∈ delta}
  legs :=
    {l | (∃ T₀, l = (id, fun _ => T₀)) ∨
      ∃ z ∈ delta, l.1 = (fun _ => z) ∧ Arc l.2 ∧ ∃ T₀, Set.MapsTo l.2 delta (disc 0 T₀)}
  sync z T z' T' := z ∈ delta ∧ z' = z ∧ ∃ j, IntK j ∧ T' = T + σ.P*j
  probe z P q := z ∈ delta ∧ P = σ.P ∧ q ∈ σ.probes
  hw := σ.hw
  hp _ := σ.hp
  thick h _ _ := h
  legs_era {x T} h z hz := by
    change x z ∈ delta
    rcases h with ⟨_,e⟩ | ⟨_,h,e,_⟩
    · rw [(Prod.mk.inj e).1]; exact hz
    · change x = _ at e; rw [e]; exact h
  sync_era {z T z' T'} h := by
    change z ∈ delta ∧ z' ∈ delta
    rw [h.2.1]
    exact ⟨h.1,h.1⟩
  probe_ok h := by
    obtain ⟨hz,rfl,hq⟩ := h
    exact ⟨σ.pos, σ.le hq, fun _ j hj => ⟨hz,rfl,j,hj,rfl⟩⟩

theorem leg (σ : Plain) (T) : (id, fun _ => T) ∈ σ.reel.legs :=
  Or.inl ⟨_,rfl⟩

theorem tray_leg (σ : Plain) {T T₀} (h : Price 0 (T - T₀)) :
    (id, fun _ => T) ∈ (σ.reel.tray T₀).legs :=
  ⟨σ.leg T, fun _ _ => h⟩

variable {A A' : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A A']

structure Bulk (σ : Plain) (b : Weight) (v : ℝ) (f : KV 4 → A) : Prop where
  wide : WideF σ.P σ.w f
  cost : CostF v f
  yaw : YawF σ.p f
  probe (q) (hq : q ∈ σ.probes) : Reel.ScanTest b σ.P q f

structure DialsOK (σ : Plain) (b : Weight) (v : ℝ) (a : Dials) : Prop where
  wide : WideK σ.P σ.w a
  cost : CostK v a
  yaw : YawK σ.p a
  probe (q) (hq : q ∈ σ.probes) : TestK b σ.P q a

end Plain

/-! ## Through the edge -/

namespace Reel

variable {X A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {X' A' : Type} [Reps X X'] [Reps A A']

/-- The extra conclusions of the field criterion through the halos.
Here for the spatial halo we use membership in the halo of the
unrestricted cabin (all times). -/
structure Through (R : Reel X) (b : Weight) (v : ℝ) (f : X → KV 4 → A) : Prop where
  price (x y) (hy : y ∈ R.halo x) : Price v (f x y)
  joint : LiftsOn (Function.uncurry f) {p | p.2 ∈ R.halo p.1}
  yaw (x y) (hy : y ∈ R.halo x) : Hol (fun φ => f x (rot φ y)) (disc (R.p x) 0)
  arc (x T) (h : (x,T) ∈ R.legs) (d) (hd : High R.w d) (y)
      (hy : ktx 0 y ∈ kThick R.w cabin) :
    Arc (fun z => f (x z) (ktx (T z + d) y))
  eq (x T x' T') (h : R.sync x T x' T') (d) (hd : High R.w d) (y)
      (hy : ktx 0 y ∈ kThick R.w cabin) :
    f x (ktx (T+d) y) = f x' (ktx (T'+d) y)
  probe (x P q) (h : R.probe x P q) (y) (hy : ktx 0 y ∈ kThick R.w cabin) :
    match b with
    | .base => ∀ T, Hol (fun t => f x (ktx t y)) (disc (q T) T)
    | .packet => Hollow P q (fun t => f x (ktx t y))

end Reel

end Kiosk

/-! ## Interface -/

local macro "∀reel " X:ident R:ident ", " t:term : term =>
  `(∀ [Zoom] {$X raw : Type} [Reps $X raw] {$R : Reel $X}, $t)

local macro "∀cart " A:ident ", " t:term : term =>
  `(∀ {$A raw : Type}
      [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A]
      [Reps $A raw] [AddCommGroup raw] [Module ℝ raw] [RepsCart $A raw], $t)

class WidthTheory : Prop where
  -- Cartesian shapes
  coord_iff : ∀reel X R, ∀cart A, ∀ {b v} {f : X → KV 4 → A},
    R.F b v f ↔ ∀ i, R.F b v (fun x y => Cart.coord (f x y) i)
  congr : ∀reel X R, ∀cart A, ∀ {b v} {f g : X → KV 4 → A},
    R.F b v f → (∀ x y, y ∈ R.halo x → f x y = g x y) → R.F b v g
  through : ∀reel X R, ∀cart A, ∀ {b v} {f : X → KV 4 → A},
    R.F b v f → R.Through b v f
  zero : ∀reel X R, ∀cart A, ∀ {b v},
    R.F b v (fun _ _ => (0 : A))
  const : ∀reel X R, ∀cart A, ∀ {v} {a : A},
    Price v a → R.F .base v (fun _ _ => a)
  add : ∀reel X R, ∀cart A, ∀ {b v} {f g : X → KV 4 → A},
    R.F b v f → R.F b v g → R.F b v (fun x y => f x y + g x y)
  neg : ∀reel X R, ∀cart A, ∀ {b v} {f : X → KV 4 → A},
    R.F b v f → R.F b v (fun x y => -f x y)
  smul : ∀reel X R, ∀cart A, ∀ {b u v} {f : X → KV 4 → K} {g : X → KV 4 → A},
    R.F .base u f → R.F b v g → R.F b (u+v) (fun x y => f x y • g x y)
  smul' : ∀reel X R, ∀cart A, ∀ {b u v} {f : X → KV 4 → K} {g : X → KV 4 → A},
    R.F b u f → R.F .base v g → R.F b (u+v) (fun x y => f x y • g x y)
  -- Scalar operations with a nonvanishing or size condition
  inv : ∀reel X R, ∀ {v} {f : X → KV 4 → K},
    R.F .base v f → (∀ x y, y ∈ R.set x → Low v (f x y)) →
    R.F .base (-v) (fun x y => (f x y)⁻¹)
  sqrt : ∀reel X R, ∀ {v} {f : X → KV 4 → K},
    R.F .base v f → (∀ x y, y ∈ R.set x → Low v (f x y)) →
    R.F .base (v/2) (fun x y => K.sqrt (f x y))
  rt : ∀reel X R, ∀ {v} {f : X → KV 4 → K},
    R.F .base v f → (∀ x y, y ∈ R.set x → Low v (f x y)) →
    R.F .base (v/2) (fun x y => Cal.rt (f x y))
  smoothTransition : ∀reel X R, ∀ {f : X → KV 4 → K},
    R.F .base 0 f → R.F .base 0 (fun x y => K.smoothTransition (f x y))
  -- Geometric fields
  space_part : ∀reel X R, R.F .base 0 (fun _ y => ksp y)
  radius : ∀reel X R, R.F .base 0 (fun _ y => srad y)
  direction : ∀reel X R, R.F .base 0 (fun _ y => (pointer y).val)
  radial_form : ∀reel X R, R.F .base 0 (fun _ y => dr y)
  axial : ∀reel X R, R.F .base 0 (fun _ y => axis y)
  -- Differentiation, trace, and field-to-screen operations
  deriv : ∀reel X R, ∀cart A, ∀ {b v} {f : X → KV 4 → A},
    R.F b v f → ∀ i, R.F b (v - R.w) (fun x y => kDderiv i (f x) y)
  trace_face : ∀reel X R, ∀cart A, ∀ {b v} {f : X → KV 4 → A},
    R.F b v f → R.F b v (fun x y => f x (face (y 0) (pointer y)))
  face_fixed : ∀reel X R, ∀cart A, ∀ {b v} {f : X → KV 4 → A},
    R.F b v f → ∀ n, R.F b v (fun x y => f x (face (y 0) n))
  mean_face : ∀reel X R, ∀cart A, ∀ {b v} {f : X → KV 4 → A},
    R.F b v f → R.F b v (fun x y => ∫ᶻ n, f x (face (y 0) n) ∂kArea2)
  time_knob : ∀reel X R, ∀ {b v} {a : X → Dials},
    R.ScreenF b v a → R.ScreenF b (v - R.w) (fun x T => dTime (a x) T)
  angular_knob : ∀reel X R, ∀ {b v} {a : X → Dials},
    R.ScreenF b v a → R.ScreenF b (v - R.w) (fun x T => angular (a x T))
  -- Equivalences and specialization
  screen_iff : ∀reel X R, ∀ {b v} {a : X → Dials},
    R.ScreenF b v a ↔ R.ScreenOK b v a
  bulk_iff [Zoom] (σ : Plain) : ∀cart A, ∀ {b v} {f : K → KV 4 → A},
    σ.reel.F b v f ↔ PathF f ∧ ∀ z ∈ delta, σ.Bulk b v (f z)
  dials_iff [Zoom] (σ : Plain) {b v} {a : K → Dials} :
    σ.reel.ScreenF b v a ↔ PathK a ∧ ∀ z ∈ delta, σ.DialsOK b v (a z)
  var_bulk [Zoom] (σ : Plain) : ∀cart A, ∀ {b v} {f : K → KV 4 → A},
    σ.reel.F b v f → σ.Bulk b v (varF f)
  var_dials [Zoom] (σ : Plain) {b v} {a : K → Dials} :
    σ.reel.ScreenF b v a → σ.DialsOK b v (varK a)
  -- Automatic bounds
  yaw_bulk [Zoom] : ∀cart A, ∀ {P w} {f : KV 4 → A},
    WideF P w f → 0 ≤ w → YawF w f
  yaw_dials [Zoom] {P w} {a : Dials} : WideK P w a → 0 ≤ w → YawK w a
  cost_bulk [Zoom] : ∀cart A, ∀ {P} {f : KV 4 → A},
    NeatF P f → 0 < P → ∃ v, CostF v f
  cost_dials [Zoom] {P} {a : Dials} : NeatK P a → 0 < P → ∃ v, CostK v a
  -- Geometry
  halo_iff : ∀reel X R, ∀ {x y},
    y ∈ R.halo x ↔ y ∈ kThick R.w cabin ∧ y 0 ∈ R.era x
  face_mem [Zoom] (T n) : face T n ∈ cabin
  pointer_face [Zoom] (T n) : pointer (face T n) = n

namespace Kiosk

export WidthTheory
  (screen_iff yaw_bulk yaw_dials cost_bulk cost_dials halo_iff face_mem pointer_face)

namespace Plain
export WidthTheory (bulk_iff dials_iff var_bulk var_dials)
end Plain

namespace Reel.ScreenF
export WidthTheory (time_knob angular_knob)
end Reel.ScreenF

namespace Reel.F

export WidthTheory
  (coord_iff congr through zero const add neg smul smul'
   inv sqrt rt smoothTransition space_part radius direction radial_form axial deriv
   trace_face face_fixed mean_face)

/-! ## Further algebra

Unprimed multiplication rules admit a base field on the left,
either kind on the right; primed for the other order.
-/

variable [Zoom] [WidthTheory]
variable {X X' : Type} [Reps X X'] {R : Reel X} {b : Weight} {u v : ℝ}
variable {A A' : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A A'] [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']
variable {B B' : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B B'] [AddCommGroup B'] [Module ℝ B'] [RepsCart B B']

theorem fst {f : X → KV 4 → A × B}
    (hf : R.F b v f) : R.F b v (fun x y => (f x y).1) :=
  coord_iff.mpr fun i => coord_iff.mp hf (Sum.inl i)

theorem snd {f : X → KV 4 → A × B}
    (hf : R.F b v f) : R.F b v (fun x y => (f x y).2) :=
  coord_iff.mpr fun i => coord_iff.mp hf (Sum.inr i)

theorem pair {f : X → KV 4 → A} {g : X → KV 4 → B}
    (hf : R.F b v f) (hg : R.F b v g) : R.F b v (fun x y => (f x y,g x y)) := by
  apply coord_iff.mpr
  rintro (i | i)
  · exact coord_iff.mp hf i
  · exact coord_iff.mp hg i

theorem apply {ι : Type} [Finite ι] {f : X → KV 4 → ι → A}
    (hf : R.F b v f) (i : ι) : R.F b v (fun x y => f x y i) :=
  coord_iff.mpr fun j => coord_iff.mp hf ⟨i,j⟩

theorem pi {ι : Type} [Finite ι] {f : X → KV 4 → ι → A}
    (h : ∀ i, R.F b v (fun x y => f x y i)) : R.F b v f :=
  coord_iff.mpr fun i => coord_iff.mp (h i.1) i.2

theorem entry {m n : Type} [Finite m] [Finite n] {f : X → KV 4 → Matrix m n A}
    (hf : R.F b v f) (i j) : R.F b v (fun x y => f x y i j) :=
  coord_iff.mpr fun k => coord_iff.mp hf ⟨i,j,k⟩

theorem matrix {m n : Type} [Finite m] [Finite n] {f : X → KV 4 → Matrix m n A}
    (h : ∀ i j, R.F b v (fun x y => f x y i j)) : R.F b v f :=
  coord_iff.mpr fun i => coord_iff.mp (h i.1 i.2.1) i.2.2

theorem sub {f g : X → KV 4 → A} (hf : R.F b v f) (hg : R.F b v g) :
    R.F b v (fun x y => f x y - g x y) :=
  (hf.add hg.neg).congr fun _ _ _ => (sub_eq_add_neg ..).symm

theorem sum {ι : Type} {s : Finset ι} {f : ι → X → KV 4 → A}
    (h : ∀ i ∈ s, R.F b v (f i)) :
    R.F b v (fun x y => ∑ i ∈ s, f i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (A := A) (R := R) (b := b) (v := v))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem sum_all {ι : Type} [Fintype ι] {f : ι → X → KV 4 → A}
    (h : ∀ i, R.F b v (f i)) :
    R.F b v (fun x y => ∑ i, f i x y) :=
  sum fun i _ => h i

theorem mul {f g : X → KV 4 → K} (hf : R.F .base u f) (hg : R.F b v g) :
    R.F b (u+v) (fun x y => f x y * g x y) :=
  hf.smul hg

theorem mul' {f g : X → KV 4 → K} (hf : R.F b u f) (hg : R.F .base v g) :
    R.F b (u+v) (fun x y => f x y * g x y) :=
  hf.smul' hg

theorem transpose {m n : Type} [Finite m] [Finite n] {f : X → KV 4 → Matrix m n A}
    (hf : R.F b v f) : R.F b v (fun x y => (f x y)ᵀ) :=
  matrix fun i j => hf.entry j i

theorem dot {n : Type} [Fintype n] {f g : X → KV 4 → n → K}
    (hf : R.F .base u f) (hg : R.F b v g) :
    R.F b (u+v) (fun x y => f x y ⬝ᵥ g x y) :=
  sum_all fun i => (hf.apply i).mul (hg.apply i)

theorem mulVec {m n : Type} [Finite m] [Fintype n]
    {f : X → KV 4 → Matrix m n K} {g : X → KV 4 → n → K}
    (hf : R.F .base u f) (hg : R.F b v g) :
    R.F b (u+v) (fun x y => f x y *ᵥ g x y) :=
  pi fun i => sum_all fun j => (hf.entry i j).mul (hg.apply j)

theorem matMul {l m n : Type} [Finite l] [Finite m] [Fintype n]
    {f : X → KV 4 → Matrix l n K} {g : X → KV 4 → Matrix n m K}
    (hf : R.F .base u f) (hg : R.F b v g) :
    R.F b (u+v) (fun x y => f x y * g x y) :=
  matrix fun i j => sum_all fun k => (hf.entry i k).mul (hg.entry k j)

theorem dot' {n : Type} [Fintype n] {f g : X → KV 4 → n → K}
    (hf : R.F b u f) (hg : R.F .base v g) :
    R.F b (u+v) (fun x y => f x y ⬝ᵥ g x y) :=
  sum_all fun i => (hf.apply i).mul' (hg.apply i)

theorem mulVec' {m n : Type} [Finite m] [Fintype n]
    {f : X → KV 4 → Matrix m n K} {g : X → KV 4 → n → K}
    (hf : R.F b u f) (hg : R.F .base v g) :
    R.F b (u+v) (fun x y => f x y *ᵥ g x y) :=
  pi fun i => sum_all fun j => (hf.entry i j).mul' (hg.apply j)

theorem matMul' {l m n : Type} [Finite l] [Finite m] [Fintype n]
    {f : X → KV 4 → Matrix l n K} {g : X → KV 4 → Matrix n m K}
    (hf : R.F b u f) (hg : R.F .base v g) :
    R.F b (u+v) (fun x y => f x y * g x y) :=
  matrix fun i j => sum_all fun k => (hf.entry i k).mul' (hg.entry k j)

theorem vecMulVec {m n : Type} [Finite m] [Finite n]
    {f : X → KV 4 → m → K} {g : X → KV 4 → n → K}
    (hf : R.F .base u f) (hg : R.F b v g) :
    R.F b (u+v) (fun x y => Matrix.vecMulVec (f x y) (g x y)) :=
  matrix fun i j => (hf.apply i).mul (hg.apply j)

theorem vecMulVec' {m n : Type} [Finite m] [Finite n]
    {f : X → KV 4 → m → K} {g : X → KV 4 → n → K}
    (hf : R.F b u f) (hg : R.F .base v g) :
    R.F b (u+v) (fun x y => Matrix.vecMulVec (f x y) (g x y)) :=
  matrix fun i j => (hf.apply i).mul' (hg.apply j)

/-- Determinant, for price-zero fields. -/
theorem det {n : Type} [DecidableEq n] [Fintype n] {f : X → KV 4 → Matrix n n K}
    (hf : R.F .base 0 f) : R.F .base 0 (fun x y => (f x y).det) := by
  simp only [Matrix.det_apply']
  apply sum_all
  intro σ
  have prod (s : Finset n) : R.F .base 0 (fun x y => ∏ i ∈ s, f x y (σ i) i) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact const .one
    | insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact ((hf.entry _ _).mul ih).mono (by rw [zero_add])
  exact ((const (.intCast _)).mul (prod _)).mono (by rw [zero_add])

/-- Invert a field of price zero when the determinant has low price. -/
theorem matrix_inv {n : Type} [DecidableEq n] [Fintype n] {f : X → KV 4 → Matrix n n K}
    (hf : R.F .base 0 f) (h : ∀ x y, y ∈ R.set x → Low 0 (f x y).det) :
    R.F .base 0 (fun x y => (f x y)⁻¹) := by
  have adj : R.F .base 0 (fun x y => (f x y).adjugate) := by
    refine matrix fun i j => ?_
    simp only [Matrix.adjugate_apply]
    apply det
    refine matrix fun k l => ?_
    rcases eq_or_ne k j with rfl|ne
    · simp only [Matrix.updateRow_self]
      apply const
      rw [Pi.single_apply]
      split
      · exact .one
      · exact .zero
    simp only [Matrix.updateRow_ne ne]
    exact hf.entry _ _
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact ((hf.det.inv h).smul adj).mono (by rw [neg_zero,zero_add])

end Reel.F
end Kiosk

/-! ## Operations on pairs -/

variable [Zoom] {P T : K} {p q w u v : ℝ} {c d : Pair}

namespace Kin

theorem Neat.zero : Neat P 0 where
  bulk := ⟨.const 0, fun _ _ _ _ => rfl⟩
  screen := ⟨.const 0, fun _ _ _ => rfl⟩
  sym _ _ := Matrix.isSymm_zero

theorem Neat.add (hc : Neat P c) (hd : Neat P d) : Neat P (c+d) where
  bulk := ⟨hc.bulk.smooth.add hd.bulk.smooth, fun x hx j hj =>
    congrArg₂ (·+·) (hc.bulk.per x hx j hj) (hd.bulk.per x hx j hj)⟩
  screen := ⟨hc.screen.smooth.add hd.screen.smooth, fun t j hj =>
    congrArg₂ (·+·) (hc.screen.per t j hj) (hd.screen.per t j hj)⟩
  sym x hx := (hc.sym x hx).add (hd.sym x hx)

theorem Neat.smul (hc : Neat P c) (a : K) : Neat P (a • c) where
  bulk := ⟨(SmoothZ.const a).smul hc.bulk.smooth,
    fun x hx j hj => congrArg (a • ·) (hc.bulk.per x hx j hj)⟩
  screen := ⟨(SmoothZ.const a).smul hc.screen.smooth,
    fun t j hj => congrArg (a • ·) (hc.screen.per t j hj)⟩
  sym x hx := (hc.sym x hx).smul a

theorem Neat.neg (hc : Neat P c) : Neat P (-c) :=
  neg_one_smul K c ▸ hc.smul (-1)

theorem Neat.sub (hc : Neat P c) (hd : Neat P d) : Neat P (c-d) := by
  rw [sub_eq_add_neg]; exact hc.add hd.neg

theorem EvenPair.zero : EvenPair 0 where
  bulk _ _ := by
    change 0 = parityM * 0 * _
    rw [mul_zero,zero_mul]
  screen _ _ := rfl

theorem EvenPair.add (hc : EvenPair c) (hd : EvenPair d) : EvenPair (c+d) where
  bulk x hx := by
    change c.1 (parity x) + d.1 (parity x) = _ * (c.1 x + d.1 x) * _
    rw [mul_add,add_mul,hc.bulk x hx,hd.bulk x hx]
  screen t n := congrArg₂ (·+·) (hc.screen t n) (hd.screen t n)

theorem EvenPair.smul (hc : EvenPair c) (a : K) : EvenPair (a • c) where
  bulk x hx := by
    change a • c.1 (parity x) = _ * (a • c.1 x) * _
    rw [mul_smul_comm,smul_mul_assoc,hc.bulk x hx]
  screen t n := congrArg (a • ·) (hc.screen t n)

theorem EvenPair.neg (hc : EvenPair c) : EvenPair (-c) :=
  neg_one_smul K c ▸ hc.smul (-1)

theorem EvenPair.sub (hc : EvenPair c) (hd : EvenPair d) : EvenPair (c-d) := by
  rw [sub_eq_add_neg]; exact hc.add hd.neg

variable {f g : K → Pair}

theorem PathPair.const (c) : PathPair (fun _ => c) :=
  ⟨fun _ _ => Arc.const _, fun _ => Arc.const _⟩

theorem PathPair.zero : PathPair (fun _ => 0) :=
  .const _

theorem PathPair.add (hf : PathPair f) (hg : PathPair g) : PathPair (fun z => f z + g z) :=
  ⟨fun x hx => (hf.bulk x hx).add (hg.bulk x hx), fun n => (hf.screen n).add (hg.screen n)⟩

theorem PathPair.neg (hf : PathPair f) : PathPair (fun z => -f z) :=
  ⟨fun x hx => (hf.bulk x hx).neg, fun n => (hf.screen n).neg⟩

theorem PathPair.sub (hf : PathPair f) (hg : PathPair g) : PathPair (fun z => f z - g z) :=
  ⟨fun x hx => (hf.bulk x hx).sub (hg.bulk x hx), fun n => (hf.screen n).sub (hg.screen n)⟩

theorem PathPair.smul {a : K → K} (hf : PathPair f) (ha : Arc a) :
    PathPair (fun z => a z • f z) :=
  ⟨fun x hx => ha.smul (hf.bulk x hx), fun n => ha.smul (hf.screen n)⟩

end Kin

namespace Kiosk

theorem Cost.zero : Cost v 0 :=
  ⟨fun _ _ => .zero, fun _ => .zero⟩

theorem Cost.add (hc : Cost v c) (hd : Cost v d) : Cost v (c+d) :=
  ⟨fun x hx => (hc.bulk x hx).add (hd.bulk x hx), fun n => (hc.screen n).add (hd.screen n)⟩

theorem Cost.neg (hc : Cost v c) : Cost v (-c) :=
  ⟨fun x hx => (hc.bulk x hx).neg, fun n => (hc.screen n).neg⟩

theorem Cost.sub (hc : Cost v c) (hd : Cost v d) : Cost v (c-d) := by
  rw [sub_eq_add_neg]; exact hc.add hd.neg

theorem Cost.smul {a : K} (hc : Cost v c) (ha : Price u a) : Cost (u+v) (a • c) :=
  ⟨fun x hx => ha.smul (hc.bulk x hx), fun n => ha.smul (hc.screen n)⟩

theorem Cost.mono (hc : Cost v c) (hu : u ≤ v) : Cost u c :=
  ⟨fun x hx => (hc.bulk x hx).mono hu, fun n => (hc.screen n).mono hu⟩

theorem Scan.zero : Scan T p 0 where
  bulk _ _ := Hol.const 0
  screen _ := Hol.const 0

theorem Scan.add (hc : Scan T p c) (hd : Scan T p d) : Scan T p (c+d) where
  bulk x hx := (hc.bulk x hx).add (hd.bulk x hx)
  screen n := (hc.screen n).add (hd.screen n)

theorem Scan.smul (hc : Scan T p c) (a : K) : Scan T p (a • c) where
  bulk x hx := (Hol.const a).smul (hc.bulk x hx)
  screen n := (Hol.const a).smul (hc.screen n)

theorem Scan.neg (hc : Scan T p c) : Scan T p (-c) :=
  neg_one_smul K c ▸ hc.smul (-1)

theorem Scan.sub (hc : Scan T p c) (hd : Scan T p d) : Scan T p (c-d) := by
  rw [sub_eq_add_neg]; exact hc.add hd.neg

theorem Scan.mono (hc : Scan T p c) (hp : p ≤ q) : Scan T q c where
  bulk x hx := (hc.bulk x hx).mono (fun _ h => High.mono h hp)
  screen n := (hc.screen n).mono (fun _ h => High.mono h hp)

theorem Yaw.zero : Yaw p 0 where
  bulk _ _ := Hol.const 0
  screen _ _ := Hol.const 0

theorem Yaw.add (hc : Yaw p c) (hd : Yaw p d) : Yaw p (c+d) where
  bulk x hx := (hc.bulk x hx).add (hd.bulk x hx)
  screen t n := (hc.screen t n).add (hd.screen t n)

theorem Yaw.smul (hc : Yaw p c) (a : K) : Yaw p (a • c) where
  bulk x hx := (Hol.const a).smul (hc.bulk x hx)
  screen t n := (Hol.const a).smul (hc.screen t n)

theorem Yaw.neg (hc : Yaw p c) : Yaw p (-c) :=
  neg_one_smul K c ▸ hc.smul (-1)

theorem Yaw.sub (hc : Yaw p c) (hd : Yaw p d) : Yaw p (c-d) := by
  rw [sub_eq_add_neg]; exact hc.add hd.neg

theorem Yaw.mono (hc : Yaw p c) (hp : p ≤ q) : Yaw q c where
  bulk x hx := (hc.bulk x hx).mono (fun _ h => High.mono h hp)
  screen t n := (hc.screen t n).mono (fun _ h => High.mono h hp)

theorem wide_of_reg (hn : Neat P c)
    (hb : RegularZ w c.1 cabin)
    (hs : RegularZ w (readK c.2) Set.univ)
    (ht : ∀ T, Scan T 0 c) :
    Wide P w c where
  bulk := ⟨hb, hn.bulk.per, fun t => (ht t).bulk⟩
  screen := ⟨hs, hn.screen.per, fun t => (ht t).screen⟩
  sym := hn.sym

theorem Wide.zero : Wide P w 0 :=
  wide_of_reg .zero (.const 0) (.const 0) (fun _ => .zero)

theorem Wide.add (hc : Wide P w c) (hd : Wide P w d) : Wide P w (c+d) :=
  wide_of_reg (hc.neat.add hd.neat)
    (hc.bulk.reg.add hd.bulk.reg)
    (hc.screen.reg.add hd.screen.reg)
    (fun t => (hc.scan t).add (hd.scan t))

theorem Wide.smul (hc : Wide P w c) (a : K) : Wide P w (a • c) :=
  wide_of_reg (hc.neat.smul a)
    ((RegularZ.const a).smul hc.bulk.reg)
    ((RegularZ.const a).smul hc.screen.reg)
    (fun t => (hc.scan t).smul a)

theorem Wide.neg (hc : Wide P w c) : Wide P w (-c) :=
  neg_one_smul K c ▸ hc.smul (-1)

theorem Wide.sub (hc : Wide P w c) (hd : Wide P w d) : Wide P w (c-d) := by
  rw [sub_eq_add_neg]; exact hc.add hd.neg

theorem Wide.mono (hc : Wide P w c) (hp : w ≤ p) : Wide P p c :=
  wide_of_reg hc.neat (hc.bulk.reg.weaken hp) (hc.screen.reg.weaken hp) hc.scan

theorem exists_cost [WidthTheory] (hc : Neat P c) (hP : 0 < P) : ∃ v, Cost v c :=
  let ⟨v₁,h₁⟩ := cost_bulk hc.bulk hP
  let ⟨v₂,h₂⟩ := cost_dials hc.screen hP
  ⟨min v₁ v₂, fun x hx => (h₁ x hx).mono (min_le_left ..),
    fun n => (h₂ n).mono (min_le_right ..)⟩

theorem Wide.yaw [WidthTheory] (hc : Wide P w c) (hw : 0 ≤ w) : Yaw w c :=
  ⟨yaw_bulk hc.bulk hw, yaw_dials hc.screen hw⟩

/-! ## Specializing convenience -/

namespace Plain

/-- The pair of profile conditions. No symmetry required. -/
structure PairOK (σ : Plain) (b : Weight) (v : ℝ) (c : Pair) : Prop where
  bulk : σ.Bulk b v c.1
  screen : σ.DialsOK b v c.2

variable {σ : Plain} {b : Weight}

namespace PairOK

theorem wide (h : σ.PairOK b v c) (hs : SymF c.1) : Wide σ.P σ.w c :=
  ⟨h.bulk.wide,h.screen.wide,hs⟩

theorem cost (h : σ.PairOK b v c) : Cost v c :=
  ⟨h.bulk.cost,h.screen.cost⟩

theorem yaw (h : σ.PairOK b v c) : Yaw σ.p c :=
  ⟨h.bulk.yaw,h.screen.yaw⟩

theorem scan (h : σ.PairOK .base v c) {r} (hr : r ∈ σ.probes) (t) : Scan t (r t) c :=
  ⟨h.bulk.probe _ hr t,h.screen.probe _ hr t⟩

theorem hollow (h : σ.PairOK .packet v c) {r} (hr : r ∈ σ.probes) :
    HollowPair σ.P r c :=
  ⟨h.bulk.probe _ hr,h.screen.probe _ hr⟩

theorem base (h : Wide σ.P σ.w c) (hc : Cost v c) (hy : Yaw σ.p c)
    (g : ∀ r ∈ σ.probes, ∀ t, Scan t (r t) c) : σ.PairOK .base v c where
  bulk := ⟨h.bulk,hc.bulk,hy.bulk, fun r hr t => (g r hr t).bulk⟩
  screen := ⟨h.screen,hc.screen,hy.screen, fun r hr t => (g r hr t).screen⟩

theorem packet (h : Wide σ.P σ.w c) (hc : Cost v c) (hy : Yaw σ.p c)
    (g : ∀ r ∈ σ.probes, HollowPair σ.P r c) : σ.PairOK .packet v c where
  bulk := ⟨h.bulk,hc.bulk,hy.bulk, fun r hr => (g r hr).bulk⟩
  screen := ⟨h.screen,hc.screen,hy.screen, fun r hr => (g r hr).screen⟩

end PairOK

variable [WidthTheory]

theorem pair_iff (σ : Plain) {f : K → Pair} :
    σ.reel.PairF b v f ↔ PathPair f ∧ ∀ z ∈ delta, σ.PairOK b v (f z) := by
  constructor
  · intro h
    obtain ⟨p,F⟩ := σ.bulk_iff.mp h.bulk
    obtain ⟨q,G⟩ := σ.dials_iff.mp h.screen
    exact ⟨⟨p,q⟩, fun z hz => ⟨F z hz,G z hz⟩⟩
  · rintro ⟨p,h⟩
    exact ⟨σ.bulk_iff.mpr ⟨p.bulk, fun z hz => (h z hz).bulk⟩,
      σ.dials_iff.mpr ⟨p.screen, fun z hz => (h z hz).screen⟩⟩

theorem var_pair (σ : Plain) {f : K → Pair} (h : σ.reel.PairF b v f) :
    σ.PairOK b v (vary f) :=
  ⟨σ.var_bulk h.bulk,σ.var_dials h.screen⟩

theorem const_pair (σ : Plain) :
    σ.reel.PairF b v (fun _ => c) ↔ σ.PairOK b v c :=
  ⟨fun h => (σ.pair_iff.mp h).2 0 High.zero,
    fun h => σ.pair_iff.mpr ⟨.const _, fun _ _ => h⟩⟩

/-- No probes, no extra yaw. -/
def simple (hP : 0 < P) (hw : 0 ≤ w) : Plain where
  P := P
  w := w
  p := w
  probes := ∅
  pos := hP
  hw := hw
  hp := hw
  le := fun h => False.elim h

theorem simple_pair (hP : 0 < P) (hw : 0 ≤ w)
    (h : Wide P w c) (hc : Cost v c) : (simple hP hw).PairOK .base v c :=
  .base h hc (h.yaw hw) (fun _ hr => False.elim hr)

end Plain

end Kiosk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
