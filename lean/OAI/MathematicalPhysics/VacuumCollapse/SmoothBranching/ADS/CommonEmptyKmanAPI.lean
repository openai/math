module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveChi

/-!
# Zoom manifold calculus: API

Analytic-width calculus over the zoom field, for the reflecting argument.

* `TightZ` geometry on spheres.
* `WidthOp`, `LiftOp` interface for `kEderiv` etc., also iterated:
  a frame derivative preserves holomorphic dependence, losing one width
  in price; it preserves joint liftability with extrinsic parameters.
* Ambient chain rules.
* Extension from the closed tube to full width by analytic continuation,
  and uniqueness there.
* Division across the wall (`kPeel`).

Results organized as subcontracts; use `[KmanTheory]` for them all at once.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc

/-! ## Width invariants -/

section
variable [Zoom] {X B RX RB : Type}

section
variable [Reps X RX] [Reps B RB] [Arcs X] [Arcs B] [KClose X] [KClose B]

/-- Liftable and holomorphic (through the entire width-0 thickening),
preserving all finer widths. -/
structure TightZ (f : X → B) (s : Set X := Set.univ) : Prop where
  lifts : LiftsOn f (kThick 0 s)
  hol : Hol f (kThick 0 s)
  mapsTo_thick : ∀ ⦃r⦄, 0 ≤ r → ∀ x ∈ kThick 0 s, Set.MapsTo f (kBall r x) (kBall r (f x))

end

variable [Arcs X] [Arcs B] [KClose X]

/-- Preserves holomorphic width, with a specified price loss.
Also preserves auxiliary arc dependences. -/
class WidthOp [Prices B] (D : (X → B) → X → B) (d : outParam ℕ) : Prop where
  congr {f g x r} : Set.EqOn f g (kBall r x) → Set.EqOn (D f) (D g) (kBall r x)
  hol {f x r} : 0 ≤ r → Hol f (kBall r x) → Hol (D f) (kBall r x)
  price {f x r p} : 0 ≤ r → Hol f (kBall r x) → (∀ y ∈ kBall r x, Price p (f y)) →
    ∀ y ∈ kBall r x, Price (p - d * r) (D f y)
  arc {f : K → X → B} {x r} : 0 ≤ r → (∀ t ∈ delta, Hol (f t) (kBall r x)) →
    (∀ y ∈ kBall r x, Arc fun t => f t y) →
    ∀ y ∈ kBall r x, Arc fun t => D (f t) y

/-- Preserves joint liftability under a holomorphic width hypothesis.
Arbitrary auxiliary parameters are allowed. -/
class LiftOp [Reps X RX] [Reps B RB] (D : (X → B) → X → B) : Prop where
  liftsOn {A R : Type} [Reps A R] {f : A → X → B} {s : Set (A × X)} {r} :
    0 ≤ r → (∀ a x, (a,x) ∈ s → ∀ y ∈ kBall r x, (a,y) ∈ s) →
    (∀ a x, (a,x) ∈ s → Hol (f a) (kBall r x)) →
    LiftsOn (Function.uncurry f) s → LiftsOn (fun p => D (f p.1) p.2) s

end

local macro "∀Cart " b:ident ", " t:term : term =>
  `(∀ {$b : Type} [AddCommGroup $b] [Module K $b] [Prices $b] [Arcs $b] [Cart $b], $t)

local macro "∀RepsCart " b:ident ", " t:term : term =>
  `(∀Cart $b, ∀ {raw : Type} [Reps $b raw] [AddCommGroup raw] [Module ℝ raw]
      [RepsCart $b raw], $t)

/-! ## Continuation -/

namespace Seeley

section
variable [Zoom]

@[expose] def extendZ {X B : Type}
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    (u : X → K → X) (f : X → B) (x : X) : B :=
  eval fun t => f (u x t)

variable {X : Type} [Arcs X]

/-- A local continuation rule over a region `v` (typically a ball),
extrapolating from values in the closed/half part `s` of that region.
`u` describes the inward sampling maps. -/
structure Through (u : X → K → X) (v s : Set X) : Prop where
  mem : ∀ x ∈ v, ∀ t ∈ Set.Icc 0 1, u x t ∈ v ∩ s
  fix : ∀ x ∈ v ∩ s, ∀ t ∈ Set.Icc 0 1, u x t = x
  hol : ∀Cart B, ∀ {f : X → B}, Hol f (v ∩ s) → Hol (extendZ u f) v
  eqOn : ∀Cart B, ∀ {f : X → B}, Hol f v → Set.EqOn (extendZ u f) f v
  price : ∀Cart B, ∀ {f : X → B} {p}, Hol f (v ∩ s) → (∀ x ∈ v ∩ s, Price p (f x)) →
    ∀ x ∈ v, Price p (extendZ u f x)
  arc : ∀Cart B, ∀ {f : K → X → B}, (∀ t ∈ delta, Hol (f t) (v ∩ s)) →
    (∀ x ∈ v ∩ s, Arc fun t => f t x) →
    ∀ x ∈ v, Arc fun t => extendZ u (f t) x

/-- A liftable sampling map giving continuation on balls at a fixed width. -/
structure ThroughSet [KClose X] {R : Type} [Reps X R]
    (u : X → K → X) (r : ℝ) (s : Set X) : Prop where
  through : ∀ x ∈ s, Through u (kBall r x) s
  lifts : LiftsOn (Function.uncurry u) (kThick r s ×ˢ Set.Icc 0 1)

@[expose] def inwardHalf (x t : K) : K :=
  max 0 x + t * max 0 (-x)

@[expose] def inwardIcc (a b x t : K) : K :=
  min b (max a x) + t * (min (b-a) (max 0 (a-x)) - min (b-a) (max 0 (x-b)))

@[expose] def inwardESU (x : KESU) (t : K) : KESU :=
  KESU.unstereo (inward (KESU.stereo x) t)

@[expose] def inwardS3 (x : KS3) (t : K) : KS3 :=
  (inwardESU (0,x) t).2

end
end Seeley

/-! ## Contracts -/

class KGeom : Prop where
  tightZ_ksph_val [Zoom] (n : ℕ) : TightZ (fun q : KSph n => q.1)
  tightZ_ksph_neg [Zoom] (n : ℕ) : TightZ (fun q : KSph n => -q)
  tightZ_krad [Zoom] (n : ℕ) : TightZ (krad (n := n)) {x | ExactPrice 0 x}
  tightZ_toSph [Zoom] (n : ℕ) : TightZ (KSph.toSph (n := n)) {x | ExactPrice 0 x}
  tightZ_factor [Zoom] (n : ℕ) : TightZ (KSph.factor (n := n)) {x | Price 0 x}
  tightZ_denom [Zoom] (n : ℕ) (b) : TightZ (KSph.denom (n := n) b)
  tightZ_stereo [Zoom] (n : ℕ) (b) :
    TightZ (KSph.stereo (n := n) b) {q | Low 0 (KSph.denom b q)}
  tightZ_unstereo [Zoom] (n : ℕ) (b) : TightZ (KSph.unstereo (n := n) b) {x | Price 0 x}
  tightZ_ks3_mul [Zoom] : TightZ (fun p : KS3 × KS3 => p.1 * p.2)
  tightZ_ks3_inv [Zoom] : TightZ (fun q : KS3 => q⁻¹)
  tightZ_ks3_z [Zoom] : TightZ KS3.z
  tightZ_xyz [Zoom] : TightZ KS3.xyz
  tightZ_equator [Zoom] : TightZ KS3.equator
  tightZ_ks3_mirror [Zoom] : TightZ KS3.mirror
  tightZ_ks3_rotate [Zoom] : TightZ KS3.rotate
  tightZ_ks2_rotate [Zoom] : TightZ (Function.uncurry KS2.rotate)
  tightZ_kesu_z [Zoom] : TightZ KESU.z
  tightZ_kesu_mirror [Zoom] : TightZ KESU.mirror
  tightZ_kesu_opposite [Zoom] : TightZ KESU.opposite
  tightZ_kesu_inversion [Zoom] : TightZ KESU.inversion
  tightZ_kesu_shift [Zoom] : TightZ (Function.uncurry KESU.shift)
  tightZ_mirrorRot [Zoom] : TightZ KESU.mirrorRot
  tightZ_kesu_stereo [Zoom] : TightZ KESU.stereo KESU.half
  tightZ_kesu_unstereo [Zoom] : TightZ KESU.unstereo kTube
  tightZ_kZ [Zoom] : TightZ kZ kTube
  tightZ_kBg [Zoom] : TightZ kBg kTube
  tightZ_kCylMap [Zoom] : TightZ kCylMap
  tightZ_kQframe [Zoom] (i) : TightZ (kQframe i)
  tightZ_kEframe [Zoom] (i) : TightZ (kEframe i)
  tightZ_kRframe [Zoom] (i) : TightZ (kRframe i)
  price_krad_sub [Zoom] {n : ℕ} {x y : Fin n → K} {p} :
    Price p (x - y) → Price p (krad x - krad y)
  lifts_krad [Zoom] (n : ℕ) : Lifts (krad (n := n))
  hol_krad [Zoom] (n : ℕ) (p) : Hol (krad (n := n)) {x | ExactPrice p x}
  hol_toSph [Zoom] (n : ℕ) (p) : Hol (KSph.toSph (n := n)) {x | ExactPrice p x}
  exactPrice_ksph_val [Zoom] {n : ℕ} (q : KSph n) : ExactPrice 0 q.1
  price_kDisk [Zoom] {x} : x ∈ kDisk → Price 0 x
  price_kTube [Zoom] {x} : x ∈ kTube → Price 0 (space x)
  price_kZ [Zoom] (x) : Price 0 (kZ x)
  price_kRframe [Zoom] (i x) : Price 0 (kRframe i x)
  price_kQframe [Zoom] (i x) : Price 0 (kQframe i x)
  price_kEframe [Zoom] (i x) : Price 0 (kEframe i x)

@[expose] def kQco [Zoom] (x : KS3) (v : Fin 4 → K) : Fin 3 → K :=
  imQ (kmulQ v x⁻¹.1)

@[expose] def kEco [Zoom] (x : KESU) (v : K × (Fin 4 → K)) : Fin 4 → K :=
  vecT v.1 (kQco x.2 v.2)

class KSphCalc : Prop where
  widthOp_kQderiv [Zoom] : ∀Cart B, ∀ i, WidthOp (kQderiv (B := B) i) 1
  widthOp_kEderiv [Zoom] : ∀Cart B, ∀ i, WidthOp (kEderiv (B := B) i) 1
  widthOp_kRderiv [Zoom] : ∀Cart B, ∀ i, WidthOp (kRderiv (B := B) i) 1
  widthOp_kDderiv [Zoom] : ∀Cart B, ∀ i, WidthOp (kDderiv (B := B) i) 1
  hasDifZ_pull_ks2 [Zoom] : ∀Cart B, ∀ {f : KS2 → B} {r x},
    Hol f (kBall r x) → ∀ w, HasDifZ (fun a => f (KSph.toSph a)) x.1 w
      (∑ i, cross3 x.1 w i • kRderiv i f x)
  hasDifZ_pull_ks3 [Zoom] : ∀Cart B, ∀ {f : KS3 → B} {r x},
    Hol f (kBall r x) → ∀ w, HasDifZ (fun a => f (KSph.toSph a)) x.1 w
      (∑ i, kQco x w i • kQderiv i f x)
  hasDifZ_pull_kesu [Zoom] : ∀Cart B, ∀ {f : KESU → B} {r x},
    Hol f (kBall r x) → ∀ w, HasDifZ (fun a : K × (Fin 4 → K) => f (a.1, KSph.toSph a.2))
      (x.1, x.2.1) w (∑ i, kEco x w i • kEderiv i f x)

class KSphLift : Prop where
  liftOp_kQderiv [Zoom] : ∀RepsCart B, ∀ i, LiftOp (kQderiv (B := B) i)
  liftOp_kEderiv [Zoom] : ∀RepsCart B, ∀ i, LiftOp (kEderiv (B := B) i)
  liftOp_kRderiv [Zoom] : ∀RepsCart B, ∀ i, LiftOp (kRderiv (B := B) i)
  liftOp_kDderiv [Zoom] : ∀RepsCart B, ∀ i, LiftOp (kDderiv (B := B) i)

class KCartDiff : Prop where
  difZ_snd [Zoom] : ∀RepsCart A, ∀RepsCart B, ∀ {X R : Type} [Arcs X] [KClose X] [Reps X R]
      {f : (X × A) → B} {v : (X × A) → A} {r s},
    RegularZ r f s → RegularZ r v s →
    RegularZ r (fun p => difZ (fun x => f (p.1, x)) p.2 (v p)) s
  difZ_self [Zoom] : ∀RepsCart A, ∀RepsCart B, ∀ {f : A → B} {v : A → A} {r s},
    RegularZ r f s → RegularZ r v s → RegularZ r (fun x => difZ f x (v x)) s

class KSeeGeometry : Prop where
  seeley_spec [Zoom] : Seeley.Spec Seeley.pos Seeley.neg
  lifts_inward [Zoom] : Lifts (Function.uncurry Seeley.inward)
  inward_mem [Zoom] (x) {t} : t ∈ Set.Icc 0 1 → Seeley.inward x t ∈ kTube
  inward_mem_disc [Zoom] {r x y t} : 0 ≤ r → x ∈ kTube → y ∈ disc r x → t ∈ Set.Icc 0 1 →
    Seeley.inward y t ∈ disc r x

class KSee : Prop where
  seeley_eval_arc [Zoom] : ∀Cart B, ∀ {f : K → B} {s}, Arc f → s ∈ delta →
    Seeley.eval (fun t => f (s * t)) = f (-s)
  arc_seeZ [Zoom] : ∀Cart B, ∀ {f : K → B} {c : K}, 0 ≤ c → (Arc fun t => f (c * t ^ 2)) →
    Arc fun t => seeZ f (c * t)
  arc_seeZ_param [Zoom] : ∀Cart B, ∀ {f : K → K → B} {c s : K}, 0 ≤ c → s ∈ delta →
    (∀ t ∈ delta, Arc fun u => f t (c * u ^ 2)) →
    (∀ u ∈ delta, Arc fun t => f t (c * u ^ 2)) →
    Arc fun t => seeZ (f t) (c * s)
  throughSet_half [Zoom] (r : ℝ) : Seeley.ThroughSet Seeley.inwardHalf r (Set.Ici 0)
  throughSet_Icc [Zoom] {a b : K} {r} : a ≤ b → Low r (b - a) →
    Seeley.ThroughSet (Seeley.inwardIcc a b) r (Set.Icc a b)
  throughSet_tube [Zoom] {r} : 0 ≤ r → Seeley.ThroughSet Seeley.inward r kTube
  throughSet_kesu [Zoom] {r} : 0 ≤ r → Seeley.ThroughSet Seeley.inwardESU r KESU.half
  throughSet_ks3 [Zoom] {r} : 0 ≤ r → Seeley.ThroughSet Seeley.inwardS3 r KS3.half

class KPeel : Prop where
  hol_kPeel [Zoom] : ∀Cart B, ∀ {f : (Fin 4 → K) → B} {r x}, 0 ≤ r → x ∈ kTube →
    Hol f (disc r x) → (∀ y ∈ disc r x, kZ y = 0 → f y = 0) →
    Hol (kPeel f) (disc r x)
  kPeel_unique [Zoom] : ∀Cart B, ∀ {f g : (Fin 4 → K) → B} {r x}, 0 ≤ r → x ∈ kTube →
    Hol g (disc r x) → (∀ y ∈ disc r x, kZ y • g y = f y) →
    Set.EqOn (kPeel f) g (disc r x)
  price_kPeel [Zoom] : ∀Cart B, ∀ {f : (Fin 4 → K) → B} {r x p}, 0 ≤ r → x ∈ kTube →
    Hol f (disc r x) → (∀ y ∈ disc r x, kZ y = 0 → f y = 0) →
    (∀ y ∈ disc r x ∩ kTube, Price p (f y)) →
    ∀ y ∈ disc r x, Price (p - r) (kPeel f y)
  arc_kPeel_param [Zoom] : ∀Cart B, ∀ {f : K → (Fin 4 → K) → B} {r x}, 0 ≤ r → x ∈ kTube →
    (∀ t ∈ delta, Hol (f t) (disc r x)) →
    (∀ y ∈ disc r x ∩ kTube, Arc fun t => f t y) →
    ∀ y ∈ disc r x, Arc fun t => kPeel (f t) y

class KPeelLift : Prop where
  liftsOn_kPeel [Zoom] : ∀RepsCart B, ∀ {A R : Type} [Reps A R]
      {f : A → (Fin 4 → K) → B} {s : Set (A × (Fin 4 → K))} {r},
    0 ≤ r → (∀ a x, (a, x) ∈ s → ∀ y ∈ disc r x, (a, y) ∈ s) →
    (∀ a x, (a, x) ∈ s → Hol (f a) (disc r x)) →
    LiftsOn (Function.uncurry f) s → (∀ a x, (a, x) ∈ s → kZ x = 0 → f a x = 0) →
    LiftsOn (fun p => kPeel (f p.1) p.2) s

/-- Contract for assembly. -/
class KmanTheory : Prop where
  geom : KGeom
  sphCalc : KSphCalc
  lift : KSphLift
  cart : KCartDiff
  seeGeometry : KSeeGeometry
  see : KSee
  peel : KPeel
  peelLift : KPeelLift

namespace KmanTheory

attribute [instance] geom sphCalc lift cart seeGeometry see peel peelLift

end KmanTheory

export KGeom (
  tightZ_ksph_val tightZ_ksph_neg tightZ_krad tightZ_toSph tightZ_factor tightZ_denom
  tightZ_stereo tightZ_unstereo tightZ_ks3_mul tightZ_ks3_inv tightZ_ks3_z tightZ_xyz
  tightZ_equator tightZ_ks3_mirror tightZ_ks3_rotate tightZ_ks2_rotate tightZ_kesu_z
  tightZ_kesu_mirror tightZ_kesu_opposite tightZ_kesu_inversion tightZ_kesu_shift tightZ_mirrorRot
  tightZ_kesu_stereo tightZ_kesu_unstereo tightZ_kZ tightZ_kBg tightZ_kCylMap tightZ_kQframe
  tightZ_kEframe tightZ_kRframe price_krad_sub lifts_krad hol_krad hol_toSph
  exactPrice_ksph_val price_kDisk price_kTube
  price_kZ price_kRframe price_kQframe price_kEframe)

attribute [instance]
  KSphCalc.widthOp_kQderiv KSphCalc.widthOp_kEderiv KSphCalc.widthOp_kRderiv
  KSphCalc.widthOp_kDderiv
export KSphCalc (
  hasDifZ_pull_ks2 hasDifZ_pull_ks3 hasDifZ_pull_kesu)

attribute [instance]
  KSphLift.liftOp_kQderiv KSphLift.liftOp_kEderiv KSphLift.liftOp_kRderiv KSphLift.liftOp_kDderiv

namespace RegularZ
export KCartDiff (
  difZ_snd difZ_self)
end RegularZ

export KSeeGeometry (
  seeley_spec lifts_inward inward_mem inward_mem_disc)

export KSee (
  seeley_eval_arc arc_seeZ arc_seeZ_param throughSet_half throughSet_Icc throughSet_tube
  throughSet_kesu throughSet_ks3)

export KPeel (
  hol_kPeel kPeel_unique price_kPeel arc_kPeel_param)

export KPeelLift (
  liftsOn_kPeel)

variable [Zoom]

/-! ## Iteration -/

section
variable {X B : Type} [Arcs X] [Arcs B] [KClose X]
variable {D E : (X → B) → X → B} {d e : ℕ} {ι : Type*}

namespace WidthOp
variable [Prices B]

theorem id : WidthOp (fun f : X → B => f) 0 where
  congr h := h
  hol _ h := h
  price _ _ h := by simpa only [Nat.cast_zero, zero_mul, sub_zero] using h
  arc _ _ h := h

theorem comp (h : WidthOp D d) (k : WidthOp E e) :
    WidthOp (fun f => D (E f)) (e + d) where
  congr hf := h.congr (k.congr hf)
  hol hr hf := h.hol hr (k.hol hr hf)
  price hr hf hp := by
    simp only [Nat.cast_add, add_mul, ← sub_sub]
    exact h.price hr (k.hol hr hf) (k.price hr hf hp)
  arc hr hf ha := h.arc hr (fun _ ht => k.hol hr (hf _ ht)) (k.arc hr hf ha)

theorem foldr (F : ι → (X → B) → X → B)
    (h : ∀ i, WidthOp (F i) 1) (is : List ι) :
    WidthOp (fun f => is.foldr F f) is.length := by
  induction is with
  | nil => exact id
  | cons i is ih => exact (h i).comp ih

end WidthOp

namespace LiftOp
variable {RX RB : Type} [Reps X RX] [Reps B RB]

theorem id : LiftOp (fun f : X → B => f) where
  liftsOn _ _ _ h := h

variable [Prices B]

theorem comp (h : LiftOp D) (k : LiftOp E) (w : WidthOp E e) :
    LiftOp (fun f => D (E f)) where
  liftsOn hr hs hf hl :=
    h.liftsOn hr hs (fun _ _ hx => w.hol hr (hf _ _ hx)) (k.liftsOn hr hs hf hl)

theorem foldr (F : ι → (X → B) → X → B)
    (h : ∀ i, LiftOp (F i)) (w : ∀ i, WidthOp (F i) 1) (is : List ι) :
    LiftOp (fun f => is.foldr F f) := by
  induction is with
  | nil => exact id
  | cons i is ih => exact (h i).comp ih (WidthOp.foldr F w is)

end LiftOp
end

section
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable [KSphCalc]

instance (is : List (Fin 3)) : WidthOp (kQderivs (B := B) is) is.length :=
  WidthOp.foldr kQderiv (fun _ => inferInstance) is

instance (is : List (Fin 4)) : WidthOp (kEderivs (B := B) is) is.length :=
  WidthOp.foldr kEderiv (fun _ => inferInstance) is

instance (is : List (Fin 3)) : WidthOp (kRderivs (B := B) is) is.length :=
  WidthOp.foldr kRderiv (fun _ => inferInstance) is

instance (is : List (Fin 4)) : WidthOp (kDderivs (B := B) is) is.length :=
  WidthOp.foldr kDderiv (fun _ => inferInstance) is

variable {R : Type} [Reps B R] [AddCommGroup R] [Module ℝ R] [RepsCart B R]
variable [KSphLift]

instance (is : List (Fin 3)) : LiftOp (kQderivs (B := B) is) :=
  LiftOp.foldr kQderiv (fun _ => inferInstance) (fun _ => inferInstance) is

instance (is : List (Fin 4)) : LiftOp (kEderivs (B := B) is) :=
  LiftOp.foldr kEderiv (fun _ => inferInstance) (fun _ => inferInstance) is

instance (is : List (Fin 3)) : LiftOp (kRderivs (B := B) is) :=
  LiftOp.foldr kRderiv (fun _ => inferInstance) (fun _ => inferInstance) is

instance (is : List (Fin 4)) : LiftOp (kDderivs (B := B) is) :=
  LiftOp.foldr kDderiv (fun _ => inferInstance) (fun _ => inferInstance) is

end

/-! ## Through calculus -/

namespace Seeley

variable {X B : Type}
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {f g : X → B} {u : X → K → X} {v s : Set X}

private theorem zero_unit : (0 : K) ∈ Set.Icc 0 1 :=
  Set.left_mem_Icc.mpr zero_le_one

theorem eval_congr {f g : K → B} (e : Set.EqOn f g (Set.Icc 0 1)) :
    eval f = eval g :=
  congrArg₂ (· + ·) (e zero_unit) (congrArg₂ (· - ·)
    (integralZ_congr fun _ ht => congrArg₂ (· - ·) (e ht) (e zero_unit))
    (integralZ_congr fun _ ht => congrArg₂ (· - ·) (e ht) (e zero_unit)))

namespace Through

variable [Arcs X]

theorem congr (h : Through u v s) (e : Set.EqOn f g (v ∩ s)) :
    Set.EqOn (extendZ u f) (extendZ u g) v :=
  fun _ hx => eval_congr fun _ ht => e (h.mem _ hx _ ht)

theorem unique (h : Through u v s) (hf : Hol f v) (hg : Hol g v)
    (e : Set.EqOn f g (v ∩ s)) : Set.EqOn f g v :=
  (h.eqOn hf).symm.trans ((h.congr e).trans (h.eqOn hg))

theorem price_of (h : Through u v s) (hf : Hol f v)
    {p} (hp : ∀ x ∈ v ∩ s, Price p (f x)) : ∀ x ∈ v, Price p (f x) :=
  fun _ hx => h.eqOn hf hx ▸ h.price (hf.mono Set.inter_subset_left) hp _ hx

theorem arc_of (h : Through u v s) {f : K → X → B} (hf : ∀ t ∈ delta, Hol (f t) v)
    (ha : ∀ x ∈ v ∩ s, Arc fun t => f t x) : ∀ x ∈ v, Arc fun t => f t x :=
  fun _ hx =>
    (h.arc (fun _ ht => (hf _ ht).mono Set.inter_subset_left) ha _ hx).congr
      fun _ ht => h.eqOn (hf _ ht) hx

theorem hol_param [ArcTheory] {A : Type} [Arcs A] {f : A → X → B} {w : Set A}
    (h : Through u v s) (hf : Hol (Function.uncurry f) (w ×ˢ (v ∩ s))) :
    Hol (fun p => extendZ u (f p.1) p.2) (w ×ˢ v) := by
  have hf' : ∀ a ∈ w, Hol (f a) (v ∩ s) := fun _ ha =>
    hf.comp (.pair (.const _) .id) fun _ hx => ⟨ha, hx⟩
  refine hol_prod (fun _ ha => h.hol (hf' _ ha)) ?_
  intro x hx z hz m
  exact h.arc (f := fun t => f (z t)) (fun _ ht => hf' _ (m ht))
    (fun _ hy => hf (hz.pair (.const _)) fun _ ht => ⟨m ht, hy⟩) _ hx

end Through

variable {R : Type} [Reps X R] {r : ℝ}

namespace ThroughSet
variable [Arcs X] [KClose X]

theorem mem (h : ThroughSet u r s) :
    ∀ x ∈ kThick r s, ∀ t ∈ Set.Icc 0 1, u x t ∈ s :=
  fun _ ⟨_, hx, hy⟩ _ ht => ((h.through _ hx).mem _ hy _ ht).2

theorem agree (h : ThroughSet u r s) (f : X → B) :
    Set.EqOn (extendZ u f) f s :=
  fun x hx => (eval_congr fun _ ht =>
    congrArg f ((h.through x hx).fix _ ⟨mem_kBall, hx⟩ _ ht)).trans (eval_const _)

theorem eqOn (h : ThroughSet u r s) (hf : ∀ x ∈ s, Hol f (kBall r x)) :
    Set.EqOn (extendZ u f) f (kThick r s) :=
  fun _ ⟨_, hx, hy⟩ => (h.through _ hx).eqOn (hf _ hx) hy

end ThroughSet

variable [KSeeGeometry]
variable {S : Type} [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

instance finite_pos : Seeley.pos.Finite := seeley_spec.finite_pos
instance finite_neg : Seeley.neg.Finite := seeley_spec.finite_neg

variable [GenericTheory]

theorem liftsOn_eval {f : X → K → B}
    (h : LiftsOn (Function.uncurry f) (s ×ˢ Set.Icc 0 1)) :
    LiftsOn (fun x => eval (f x)) s := by
  have hz : LiftsOn (fun x => f x 0) s :=
    h.comp (.pair .id (.const _)) fun _ hx => ⟨hx, zero_unit⟩
  have h' := h.sub (hz.comp LiftsOn.id.fst (fun _ hx => hx.1))
  exact hz.add ((LiftsOn.integralZ_finite h').sub (LiftsOn.integralZ_finite h'))

namespace ThroughSet
variable [Arcs X] [KClose X]

theorem liftsOn (h : ThroughSet u r s) (hf : LiftsOn f s) :
    LiftsOn (extendZ u f) (kThick r s) :=
  liftsOn_eval (hf.comp h.lifts fun _ hx => h.mem _ hx.1 _ hx.2)

theorem regularZ (h : ThroughSet u r s) (hf : LiftsOn f s)
    (ha : ∀ x ∈ s, Hol f (kBall r x ∩ s)) : RegularZ r (extendZ u f) s :=
  ⟨h.liftsOn hf, fun _ hx => (h.through _ hx).hol (ha _ hx)⟩

theorem regularZ_of (h : ThroughSet u r s) (hf : LiftsOn f s)
    (ha : ∀ x ∈ s, Hol f (kBall r x)) : RegularZ r f s :=
  ⟨(h.liftsOn hf).congr (h.eqOn ha), ha⟩

variable {A T : Type} [Reps A T] {w : Set A}

theorem liftsOn_param {f : A → X → B} (h : ThroughSet u r s)
    (hf : LiftsOn (Function.uncurry f) (w ×ˢ s)) :
    LiftsOn (fun p => extendZ u (f p.1) p.2) (w ×ˢ kThick r s) :=
  liftsOn_eval (hf.comp
    (LiftsOn.id.fst.fst.pair (h.lifts.comp (.pair LiftsOn.id.fst.snd LiftsOn.id.snd)
      fun _ hx => ⟨hx.1.2, hx.2⟩))
    fun _ hx => ⟨hx.1.1, h.mem _ hx.1.2 _ hx.2⟩)

theorem liftsOn_param_of {f : A × X → B}
    (h : ThroughSet u r s) (hf : LiftsOn f (w ×ˢ s))
    (ha : ∀ a ∈ w, ∀ x ∈ s, Hol (fun y => f (a,y)) (kBall r x)) :
    LiftsOn f (w ×ˢ kThick r s) :=
  (h.liftsOn_param (f := Function.curry f) hf).congr fun _ hx =>
    h.eqOn (ha _ hx.1) hx.2

theorem regularZ_param [ArcTheory] [Arcs A] [KClose A] {f : A → X → B}
    (h : ThroughSet u r s) (hf : LiftsOn (Function.uncurry f) (kThick r w ×ˢ s))
    (ha : ∀ a ∈ w, ∀ x ∈ s, Hol (Function.uncurry f) (kBall r a ×ˢ (kBall r x ∩ s))) :
    RegularZ r (fun p => extendZ u (f p.1) p.2) (w ×ˢ s) := by
  constructor
  · rw [kThick_prod]
    exact h.liftsOn_param hf
  · intro p hp
    rw [kBall_prod]
    exact (h.through _ hp.2).hol_param (ha _ hp.1 _ hp.2)

end ThroughSet
end Seeley

theorem regularZ_kExtend [KSee] [KSeeGeometry] [GenericTheory]
    {B R : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B R] [AddCommGroup R] [Module ℝ R] [RepsCart B R]
    {f : (Fin 4 → K) → B} {r} (hr : 0 ≤ r) (hf : LiftsOn f kTube)
    (ha : ∀ x ∈ kTube, Hol f (disc r x ∩ kTube)) :
    RegularZ r (kExtend f) kTube :=
  (throughSet_tube hr).regularZ hf ha

/-! ## Tight geometry -/

section
variable {X Y B R S T : Type} [Reps X R] [Reps Y S] [Reps B T]
variable [Arcs X] [Arcs Y] [Arcs B] [KClose X] [KClose Y]
variable {s s' : Set X} {t : Set Y} {f : X → Y} {g : Y → B} {r : ℝ}

namespace TightZ

theorem mapsTo (h : TightZ f s) (hr : 0 ≤ r) :
    ∀ x ∈ s, Set.MapsTo f (kBall r x) (kBall r (f x)) :=
  fun _ hx => h.mapsTo_thick hr _ (subset_kThick hx)

theorem thick_maps (h : TightZ f s) (hr : 0 ≤ r) (m : Set.MapsTo f s t) :
    Set.MapsTo f (kThick r s) (kThick r t) :=
  fun _ ⟨_, hx, hy⟩ => ⟨_, m hx, h.mapsTo hr _ hx hy⟩

theorem regularZ (h : TightZ f s) (hr : 0 ≤ r) : RegularZ r f s :=
  let h0 : RegularZ 0 f s :=
    ⟨h.lifts, fun _ hx => h.hol.mono (kBall_subset_kThick hx)⟩
  h0.weaken hr

theorem smoothZ (h : TightZ f s) : SmoothZ f s :=
  (h.regularZ le_rfl).smoothZ

theorem lifts_univ (h : TightZ f) : Lifts f :=
  h.lifts.mono subset_kThick

theorem hol_univ (h : TightZ f) : Hol f Set.univ :=
  h.hol.mono subset_kThick

theorem arc {a : K → X} (h : TightZ f) (ha : Arc a) :
    Arc (fun t => f (a t)) :=
  h.hol_univ ha fun _ _ => Set.mem_univ _

theorem mono (h : TightZ f s) (m : s' ⊆ s) : TightZ f s' :=
  ⟨h.lifts.mono (kThick_mono m), h.hol.mono (kThick_mono m),
    fun _ hr _ hx => h.mapsTo_thick hr _ (kThick_mono m hx)⟩

theorem id : TightZ (fun x => x) s :=
  ⟨.id, .id, fun _ _ _ _ _ hx => hx⟩

theorem const (y : Y) : TightZ (fun _ => y) s :=
  ⟨.const _, .const _, fun _ _ _ _ _ _ => mem_kBall⟩

variable [KClose B]

theorem pair {f' : X → B} (h : TightZ f s) (k : TightZ f' s) :
    TightZ (fun x => (f x, f' x)) s :=
  ⟨h.lifts.pair k.lifts, h.hol.pair k.hol, fun _ hr _ hx _ hy =>
    mem_kBall_prod.mpr ⟨h.mapsTo_thick hr _ hx hy, k.mapsTo_thick hr _ hx hy⟩⟩

theorem fst {f : X → Y × B} (h : TightZ f s) : TightZ (fun x => (f x).1) s :=
  ⟨h.lifts.fst, h.hol.fst, fun _ hr _ hx _ hy =>
    (mem_kBall_prod.mp (h.mapsTo_thick hr _ hx hy)).1⟩

theorem snd {f : X → Y × B} (h : TightZ f s) : TightZ (fun x => (f x).2) s :=
  ⟨h.lifts.snd, h.hol.snd, fun _ hr _ hx _ hy =>
    (mem_kBall_prod.mp (h.mapsTo_thick hr _ hx hy)).2⟩

theorem comp (hg : TightZ g t) (hf : TightZ f s) (m : Set.MapsTo f s t) :
    TightZ (fun x => g (f x)) s :=
  let m' := hf.thick_maps le_rfl m
  ⟨hg.lifts.comp hf.lifts m', hg.hol.comp hf.hol m', fun _ hr _ hx _ hy =>
    hg.mapsTo_thick hr _ (m' hx) (hf.mapsTo_thick hr _ hx hy)⟩

theorem comp_univ (hg : TightZ g) (hf : TightZ f s) :
    TightZ (fun x => g (f x)) s :=
  hg.comp hf fun _ _ => Set.mem_univ _

end TightZ

theorem RegularZ.pre (hg : RegularZ r g t) (hf : TightZ f s) (hr : 0 ≤ r)
    (m : Set.MapsTo f s t) : RegularZ r (fun x => g (f x)) s :=
  hg.comp (hf.regularZ hr) m (hf.mapsTo hr)

theorem SmoothZ.pre (hg : SmoothZ g t) (hf : TightZ f s) (m : Set.MapsTo f s t) :
    SmoothZ (fun x => g (f x)) s :=
  let ⟨_, hr, hg⟩ := hg.exists_regularZ_ge 0
  ⟨_, hg.pre hf hr m⟩

theorem RegularZ.post_tight [KClose B] (hf : RegularZ r f s) (hg : TightZ g) :
    RegularZ r (fun x => g (f x)) s :=
  hf.post hg.lifts_univ hg.hol_univ

theorem SmoothZ.post_tight [KClose B] (hf : SmoothZ f s) (hg : TightZ g) :
    SmoothZ (fun x => g (f x)) s :=
  hf.post hg.lifts_univ hg.hol_univ

end

section
variable {n : ℕ}

theorem ZoomCalc.Arc.kdot {ι : Type} [Fintype ι] {f g : K → ι → K}
    (h : Arc f) (k : Arc g) : Arc (fun t => f t ⬝ᵥ g t) :=
  .sum fun i _ => (Arc.apply h i).mul (Arc.apply k i)

theorem liftsOn_toSph :
    LiftsOn (KSph.toSph (n := n)) {x | x ≠ 0} :=
  ⟨fun x => sph.toSph x, fun _ hx _ h => h.toSph hx⟩

variable [KGeom] {p : ℝ}

theorem ZoomCalc.Arc.krad {f : K → Fin n → K} (h : Arc f)
    (hp : ∀ t ∈ delta, ExactPrice p (f t)) : Arc (fun t => krad (f t)) :=
  hol_krad n p h fun _ => hp _

theorem ZoomCalc.Arc.toSph {f : K → Fin (n+1) → K} (h : Arc f)
    (hp : ∀ t ∈ delta, ExactPrice p (f t)) : Arc (fun t => KSph.toSph (f t)) :=
  hol_toSph n p h fun _ => hp _

omit [KGeom] in
private theorem exact_on_ball {x : Fin n → K} (h : Low p x) :
    ∃ q, kBall p x ⊆ {y | ExactPrice q y} := by
  obtain ⟨q, g⟩ := exists_exact h.ne_zero
  refine ⟨q, fun y (hy : High p (y - x)) => ?_⟩
  exact add_sub_cancel x y ▸ g.add (hy.mono (g.price.le h))

theorem regularZ_krad (n : ℕ) (p : ℝ) : RegularZ p (krad (n := n)) {x | Low p x} :=
  ⟨(lifts_krad n).restrict _, fun _ hx =>
    let ⟨_, h⟩ := exact_on_ball hx
    (hol_krad _ _).mono h⟩

theorem regularZ_toSph (n : ℕ) (p : ℝ) :
    RegularZ p (KSph.toSph (n := n)) {x | Low p x} :=
  ⟨liftsOn_toSph.mono (fun _ ⟨_, hx, hy⟩ =>
    let ⟨_, h⟩ := exact_on_ball hx
    ExactPrice.ne_zero (h hy)), fun _ hx =>
    let ⟨_, h⟩ := exact_on_ball hx
    (hol_toSph _ _).mono h⟩

variable [GenericTheory] {A R : Type} [Reps A R] [Arcs A] [KClose A] [KModel A] {s : Set A}

theorem SmoothZ.krad {f : A → Fin n → K} (h : SmoothZ f s)
    (hs : CompactZ s) (hn : ∀ x ∈ s, f x ≠ 0) :
    SmoothZ (fun x => krad (f x)) s :=
  let ⟨p, hp⟩ := h.exists_low hs hn
  (regularZ_krad n p).smoothZ.comp h hs fun _ => hp _

theorem SmoothZ.toSph {f : A → Fin (n+1) → K} (h : SmoothZ f s)
    (hs : CompactZ s) (hn : ∀ x ∈ s, f x ≠ 0) :
    SmoothZ (fun x => KSph.toSph (f x)) s :=
  let ⟨p, hp⟩ := h.exists_low hs hn
  (regularZ_toSph n p).smoothZ.comp h hs fun _ => hp _

end

namespace KESU

theorem low_denom {x : KESU} (hx : x ∈ half) : Low 0 (1 + z x) :=
  ExactPrice.one.low.of_abs_le (by
    rw [abs_one]; exact (le_add_of_nonneg_right hx).trans (le_abs_self _))

theorem mapsTo_stereo : Set.MapsTo stereo half kTube := by
  intro x hx
  rw [kTube_iff, ← z_unstereo, unstereo_stereo x (low_denom hx).ne_zero]
  exact hx

theorem mapsTo_unstereo : Set.MapsTo unstereo kTube half := by
  intro v hv
  change 0 ≤ z _
  rw [z_unstereo]
  exact (kTube_iff v).mp hv

variable [KGeom] {r : ℝ}

theorem low_denom_thick (hr : 0 ≤ r) {y : KESU} (hy : y ∈ kThick r half) : Low 0 (1 + z y) := by
  obtain ⟨x, hx, m⟩ := hy
  have h : High r (z y - z x) := tightZ_kesu_z.mapsTo hr _ (Set.mem_univ _) m
  simpa only [add_assoc, add_sub_cancel] using (low_denom hx).add (h.mono hr)

theorem unstereo_stereo_thick (hr : 0 ≤ r) {x : KESU} (hx : x ∈ kThick r half) :
    unstereo (stereo x) = x :=
  unstereo_stereo _ (low_denom_thick hr hx).ne_zero

end KESU

section
variable [KGeom] {r : ℝ} {B R : Type} [Reps B R] [Arcs B]

theorem regularZ_unstereo_iff {f : KESU → B} (hr : 0 ≤ r) :
    RegularZ r (fun v => f (KESU.unstereo v)) kTube ↔ RegularZ r f KESU.half :=
  ⟨fun h =>
    (h.pre tightZ_kesu_stereo hr KESU.mapsTo_stereo).congr
      fun _ hx => congrArg f (KESU.unstereo_stereo_thick hr hx),
    fun h => h.pre tightZ_kesu_unstereo hr KESU.mapsTo_unstereo⟩

theorem regularZ_stereo_iff {f : (Fin 4 → K) → B} (hr : 0 ≤ r) :
    RegularZ r (fun x => f (KESU.stereo x)) KESU.half ↔ RegularZ r f kTube := by
  rw [← regularZ_unstereo_iff hr]
  simp only [KESU.stereo_unstereo]

end

/-! ## Width operators and differentiation -/

section
variable {X B : Type} [Arcs X] [Arcs B] [KClose X] [Prices B]
variable {A : Type} {r : ℝ}
variable (D : (X → B) → X → B) {d : ℕ} [w : WidthOp D d]

theorem WidthOp.get : WidthOp D d := w

variable {R S : Type}

section
variable [Reps X R] [Reps B S] [l : LiftOp D] {s : Set X} {f : X → B}

omit [Prices B] w in
theorem LiftOp.get : LiftOp D := l

include w

theorem RegularZ.op (h : RegularZ r f s) (hr : 0 ≤ r) :
    RegularZ r (D f) s := by
  refine ⟨?_, fun _ hx => w.hol hr (h.hol _ hx)⟩
  have k : LiftsOn (fun p : K × X => D f p.2) (Set.univ ×ˢ kThick r s) :=
    l.liftsOn (f := fun _ => f) hr
      (fun _ _ ⟨ha, _, hx, hy⟩ _ hz => ⟨ha, _, hx, kBall_trans hz hy⟩)
      (fun _ _ hx => h.thick.hol _ hx.2)
      (h.lifts.comp LiftsOn.id.snd fun _ hx => hx.2)
  exact k.comp (.pair (.const 0) .id) fun _ hx => ⟨Set.mem_univ _, hx⟩

theorem SmoothZ.op (h : SmoothZ f s) : SmoothZ (D f) s :=
  let ⟨_, hr, h⟩ := h.exists_regularZ_ge 0
  ⟨_, h.op D hr⟩

end

variable [ArcTheory] [AddCommGroup B] [Module K B] [Cart B] [Arcs A]

include w

theorem WidthOp.hol_param {f : A × X → B} {s : Set A} {x}
    (hr : 0 ≤ r) (h : Hol f (s ×ˢ kBall r x)) :
    Hol (fun p => D (fun y => f (p.1,y)) p.2) (s ×ˢ kBall r x) := by
  have ha : ∀ a ∈ s, Hol (fun y => f (a,y)) (kBall r x) :=
    fun _ hx => h.comp (.pair (.const _) .id) fun _ hy => ⟨hx, hy⟩
  refine hol_prod (fun _ hx => w.hol hr (ha _ hx)) ?_
  intro y hy z hz m
  exact w.arc hr (fun _ ht => ha _ (m ht))
    (fun _ hx => h (hz.pair (.const _)) fun _ ht => ⟨m ht, hx⟩) _ hy

variable [KClose A] {U : Type} [Reps X R] [Reps B S] [Reps A U] [l : LiftOp D]
variable {f : A × X → B} {s : Set (A × X)}

theorem RegularZ.op_snd (h : RegularZ r f s) (hr : 0 ≤ r) :
    RegularZ r (fun p => D (fun y => f (p.1,y)) p.2) s := by
  constructor
  · refine l.liftsOn (f := Function.curry f) hr ?_ ?_ h.lifts
    · rintro a x ⟨_, hx, hb⟩ y hy
      exact ⟨_, hx, kBall_trans (y := (a,x)) (mem_kBall_prod.mpr ⟨mem_kBall, hy⟩) hb⟩
    · exact fun _ _ hx => (h.thick.hol _ hx).comp (.pair (.const _) .id)
        fun _ hy => mem_kBall_prod.mpr ⟨mem_kBall, hy⟩
  · intro x hx
    rw [kBall_prod]
    exact WidthOp.hol_param D hr (by rw [← kBall_prod x]; exact h.hol _ hx)

theorem SmoothZ.op_snd (h : SmoothZ f s) :
    SmoothZ (fun p => D (fun y => f (p.1,y)) p.2) s :=
  let ⟨_, hr, h⟩ := h.exists_regularZ_ge 0
  ⟨_, h.op_snd D hr⟩

end

section
variable [KCartDiff] {A B X R S T : Type}
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable [KClose X] [Arcs X] [Reps X T]

theorem SmoothZ.difZ_self {f : A → B} {v : A → A} {s}
    (h : SmoothZ f s) (k : SmoothZ v s) :
    SmoothZ (fun x => difZ f x (v x)) s :=
  h.map₂ k fun _ => RegularZ.difZ_self

theorem SmoothZ.difZ_snd {f : X × A → B} {v : X × A → A} {s}
    (h : SmoothZ f s) (k : SmoothZ v s) :
    SmoothZ (fun p => difZ (fun x => f (p.1,x)) p.2 (v p)) s :=
  h.map₂ k fun _ => RegularZ.difZ_snd

end

/-! ## Chain rules on spheres -/

namespace ZoomCalc.Hol
variable [KGeom] {B : Type} [Arcs B] {r : ℝ}

section
variable {n : ℕ} {f : KSph n → B} {x : KSph n}

theorem pull_ksph (h : Hol f (kBall r x)) (hr : 0 ≤ r) :
    Hol (fun a => f (KSph.toSph a)) (disc r x.1) :=
  h.comp (((tightZ_toSph n).regularZ hr).hol _ (exactPrice_ksph_val x)) (by
    have m := (tightZ_toSph n).mapsTo hr _ (exactPrice_ksph_val x)
    rw [KSph.toSph_val_self] at m
    exact m)

theorem pull_ksph_at (h : Hol f (kBall r x)) :
    HolAt (fun a => f (KSph.toSph a)) x.1 :=
  ⟨_, (h.mono (kBall_anti (le_max_left r 0))).pull_ksph (le_max_right ..)⟩

end

section
variable {f : KESU → B} {x : KESU}

theorem pull_kesu (h : Hol f (kBall r x)) (hr : 0 ≤ r) :
    Hol (fun a : K × (Fin 4 → K) => f (a.1, KSph.toSph a.2)) (disc r (x.1, x.2.1)) := by
  have he := exactPrice_ksph_val x.2
  have hs := ((tightZ_toSph 3).regularZ hr).hol _ he
  have m := (tightZ_toSph 3).mapsTo hr _ he
  rw [KSph.toSph_val_self] at m
  rw [show disc _ _ = _ from kBall_prod (x.1, x.2.1)]
  exact h.comp (.pair (.fst .id) (hs.comp (.snd .id) fun _ ha => ha.2))
    fun _ ha => mem_kBall_prod.mpr ⟨ha.1, m ha.2⟩

theorem pull_kesu_at (h : Hol f (kBall r x)) :
    HolAt (fun a : K × (Fin 4 → K) => f (a.1, KSph.toSph a.2)) (x.1, x.2.1) :=
  ⟨_, (h.mono (kBall_anti (le_max_left r 0))).pull_kesu (le_max_right ..)⟩

end

variable [ArcTheory] [AddCommGroup B] [Module K B] [Prices B] [Cart B]

theorem has_kQderiv {f : KS3 → B} {x} (h : Hol f (kBall r x)) (i) :
    HasDifZ (fun a => f (KSph.toSph a)) x.1 (kQframe i x) (kQderiv i f x) :=
  h.pull_ksph_at.hasDifZ _

theorem has_kRderiv {f : KS2 → B} {x} (h : Hol f (kBall r x)) (i) :
    HasDifZ (fun a => f (KSph.toSph a)) x.1 (kRframe i x) (kRderiv i f x) :=
  h.pull_ksph_at.hasDifZ _

theorem has_kEderiv {f : KESU → B} {x} (h : Hol f (kBall r x)) (i) :
    HasDifZ (fun a : K × (Fin 4 → K) => f (a.1, KSph.toSph a.2))
      (x.1, x.2.1) (kEframe i x) (kEderiv i f x) :=
  h.pull_kesu_at.hasDifZ _

omit [KGeom] in
theorem has_kDderiv {f : (Fin 4 → K) → B} {x} (h : Hol f (disc r x)) (i) :
    HasDifZ f x (Pi.single i 1) (kDderiv i f x) :=
  (show HolAt f x from ⟨_, h⟩).hasDifZ _

variable [KSphCalc] {X : Type} [Add X] [SMul K X] {x v : X}

theorem hasDifZ_comp_ks3 {g : X → KS3} {f : KS3 → B} (h : Hol f (kBall r (g x)))
    {w} (k : HasDifZ (fun y => (g y).val) x v w) :
    HasDifZ (fun y => f (g y)) x v (∑ i, kQco (g x) w i • kQderiv i f (g x)) := by
  simpa only [KSph.toSph_val_self] using
    (k.comp h.pull_ksph_at).congr_value (hasDifZ_pull_ks3 h w).difZ

theorem hasDifZ_comp_ks2 {g : X → KS2} {f : KS2 → B} (h : Hol f (kBall r (g x)))
    {w} (k : HasDifZ (fun y => (g y).val) x v w) :
    HasDifZ (fun y => f (g y)) x v (∑ i, cross3 (g x).1 w i • kRderiv i f (g x)) := by
  simpa only [KSph.toSph_val_self] using
    (k.comp h.pull_ksph_at).congr_value (hasDifZ_pull_ks2 h w).difZ

theorem hasDifZ_comp_kesu {g : X → KESU} {f : KESU → B} (h : Hol f (kBall r (g x)))
    {w} (k : HasDifZ (fun y => ((g y).1, (g y).2.1)) x v w) :
    HasDifZ (fun y => f (g y)) x v (∑ i, kEco (g x) w i • kEderiv i f (g x)) := by
  simpa only [KSph.toSph_val_self] using
    (k.comp h.pull_kesu_at).congr_value (hasDifZ_pull_kesu h w).difZ

end ZoomCalc.Hol

/-! ## Joint wall division -/

section
variable [ArcTheory] [KPeel] {B A : Type}
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Arcs A] {r : ℝ}

theorem hol_kPeel_param {f : A × (Fin 4 → K) → B} {x} {s : Set A} (hr : 0 ≤ r) (hx : x ∈ kTube)
    (h : Hol f (s ×ˢ disc r x))
    (w : ∀ a ∈ s, ∀ y ∈ disc r x, kZ y = 0 → f (a,y) = 0) :
    Hol (fun p => kPeel (fun z => f (p.1,z)) p.2) (s ×ˢ disc r x) := by
  have h' : ∀ a ∈ s, Hol (fun y => f (a,y)) (disc r x) :=
    fun _ ha => h.comp (.pair (.const _) .id) fun _ hy => ⟨ha, hy⟩
  refine hol_prod (fun _ ha => hol_kPeel hr hx (h' _ ha) (w _ ha)) ?_
  intro y hy z hz m
  exact arc_kPeel_param hr hx (fun _ ht => h' _ (m ht))
    (fun _ ha => h (hz.pair (.const _)) fun _ ht => ⟨m ht, ha.1⟩) _ hy

variable [KPeelLift] [KClose A] {R S : Type} [Reps A R]
variable [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

theorem RegularZ.kPeel_snd {f : A × (Fin 4 → K) → B} {s} (h : RegularZ r f s) (hr : 0 ≤ r)
    (m : Set.MapsTo Prod.snd s kTube)
    (w : ∀ p ∈ kThick r s, kZ p.2 = 0 → f p = 0) :
    RegularZ r (fun p => kPeel (fun z => f (p.1,z)) p.2) s := by
  constructor
  · refine liftsOn_kPeel (f := Function.curry f) hr ?_ ?_ h.lifts (fun _ _ => w _)
    · rintro a x ⟨_, hx, hb⟩ y hy
      exact ⟨_, hx, kBall_trans (y := (a,x)) (mem_kBall_prod.mpr ⟨mem_kBall, hy⟩) hb⟩
    · exact fun _ _ hx => (h.thick.hol _ hx).comp (.pair (.const _) .id)
        fun _ hy => mem_kBall_prod.mpr ⟨mem_kBall, hy⟩
  · intro p hp
    have k := h.hol _ hp
    rw [kBall_prod] at k ⊢
    exact hol_kPeel_param hr (m hp) k
      fun a ha y hy => w (a,y) ⟨_, hp, mem_kBall_prod.mpr ⟨ha, hy⟩⟩

theorem RegularZ.kPeel {f : (Fin 4 → K) → B} (h : RegularZ r f kTube) (hr : 0 ≤ r)
    (w : ∀ x, kZ x = 0 → f x = 0) : RegularZ r (kPeel f) kTube := by
  have m : Set.MapsTo Prod.snd ((Set.univ : Set K) ×ˢ kTube) kTube := fun _ hx => hx.2
  exact ((h.pre_snd m).kPeel_snd hr m (fun _ _ => w _)).right (a := 0)
    fun _ hx => ⟨Set.mem_univ _, hx⟩

theorem SmoothZ.kPeel_snd {f : A × (Fin 4 → K) → B} {s} (h : SmoothZ f s)
    (m : Set.MapsTo Prod.snd s kTube)
    (w : ∀ p ∈ kThick r s, kZ p.2 = 0 → f p = 0) :
    SmoothZ (fun p => kPeel (fun z => f (p.1,z)) p.2) s :=
  let ⟨_, hr, h⟩ := h.exists_regularZ_ge (max 0 r)
  let ⟨hr, hq⟩ := max_le_iff.mp hr
  ⟨_, h.kPeel_snd hr m fun _ hp => w _ (kThick_anti hq hp)⟩

theorem SmoothZ.kPeel {f : (Fin 4 → K) → B} (h : SmoothZ f kTube)
    (w : ∀ x, kZ x = 0 → f x = 0) : SmoothZ (kPeel f) kTube :=
  let ⟨_, hr, h⟩ := h.exists_regularZ_ge 0
  ⟨_, h.kPeel hr w⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
