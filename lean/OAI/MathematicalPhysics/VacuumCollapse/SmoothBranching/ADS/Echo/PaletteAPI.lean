module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.PaletteDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.PaletteAxis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Family

/-!
# Palette operations for lab fields

Geometric and differential operations in the echo palettes (ADS qecho).
See `Echo.Palette` for the definitions. Here:

* center rules and criteria with disk-coordinate boxes;
* moving-frame tests at the center and on wider discs;
* refinement of palettes, basic symmetries;
* unit-width factors, collars, wall restriction and extension;
* derivatives and wall division.

This complements the phase calculus (algebra, convergence, charge support,
etc.; see `Rays.PhaseAPI`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab Rays

section

variable [Zoom]

/-- A band near the wall in the closed tube. -/
def band : Set (KV 4) := {x ∈ kTube | kZ x ^ 2 ≤ 1/2}

/-- A broad cutoff to the wall. -/
def apron (x : KV 4) : K := K.smoothTransition (1 - 4 * kZ x ^ 2)

theorem apron_one {x} (hx : High 0 (kZ x)) : apron x = 1 := by
  apply K.smoothTransition.one_of_small
  rw [sub_sub_cancel, mul_comm]
  simpa only [mul_zero, add_zero] using (hx.pow (by decide : 0 < 2)).mul_price (Price.ofNat 4)

end

variable [Request] [Design] [Block]

/-- Offset for radial compression, localized to a broad band. -/
def flap (x : KV 4) : KV 4 := apron x • (kCylMap (brim x) - x)

/-- Compression towards the wall, without cutoff. -/
def compress (a : K) (x : KV 4) : KV 4 :=
  kCylMap (brim x) + a • (x - kCylMap (brim x))

theorem Strip.OK.apron_one {s : Strip} {k x} (hs : s.OK k) (hx : s.fringe x ≠ 0) :
    apron x = 1 :=
  Echo.apron_one ((hs.fringe_depth hx).high (by unfold Jj; positivity))

theorem compress_flap (a : K) {x} (hx : apron x = 1) :
    compress a x = x + (1-a) • flap x := by
  rw [flap, hx, one_smul, compress, sub_smul, one_smul, smul_sub, smul_sub]
  abel

theorem compress_zero_coord (a : K) (x) : compress a x 0 = x 0 := by
  change x 0 + a • (x 0 - x 0) = _
  rw [sub_self, smul_zero, add_zero]

theorem ksp_compress (a : K) (x) :
    ksp (compress a x) = (1 - a * (1 - krad (ksp x))) • (brim x).2.1 := by
  have hen : krad (ksp x) • (brim x).2.1 = ksp x := KSph.krad_smul_toSph _
  have hw : ksp (kCylMap (brim x)) = (brim x).2.1 := space_vecT _ _
  rw [compress, ksp_add, ksp_smul, ksp_sub, hw,
    sub_smul, mul_smul, sub_smul, one_smul, hen, ← neg_sub (ksp x), smul_neg, sub_neg_eq_add]

theorem mapsTo_compress {a : K} (ha : a ∈ Set.Icc 0 1) :
    Set.MapsTo (compress a) kTube kTube := by
  intro x hx
  have hr : krad (ksp x) ≤ 1 := by
    rw [← sq_le_one_iff₀ (krad_nonneg _), krad_sq]
    exact hx
  have hlu : a * (1 - krad (ksp x)) ≤ 1 :=
    (mul_le_of_le_one_left (sub_nonneg.mpr hr) ha.2).trans (sub_le_self _ (krad_nonneg _))
  change ksp _ ⬝ᵥ ksp _ ≤ _
  rw [ksp_compress, smul_dotProduct, dotProduct_smul, (brim x).2.2, smul_eq_mul, smul_eq_mul,
    mul_one, ← sq, sq_le_one_iff₀ (sub_nonneg.mpr hlu)]
  exact sub_le_self _ (mul_nonneg ha.1 (sub_nonneg.mpr hr))

theorem mapsTo_flap {a : K} (ha : a ∈ Set.Icc 0 1) :
    Set.MapsTo (fun x => x + (1-a) • flap x) kTube kTube := by
  intro x hx
  have hf : apron x ∈ Set.Icc 0 1 :=
    ⟨K.smoothTransition.nonneg _, K.smoothTransition.le_one _⟩
  have hb : 1 - (1-a) * apron x ∈ Set.Icc 0 1 :=
    ⟨sub_nonneg.mpr ((mul_le_of_le_one_left hf.1 (sub_le_self _ ha.1)).trans hf.2),
      sub_le_self _ (mul_nonneg (sub_nonneg.mpr ha.2) hf.1)⟩
  have ht := mapsTo_compress hb hx
  rw [compress, sub_smul, one_smul, ← add_sub_assoc, add_sub_cancel,
    ← neg_sub (kCylMap (brim x)), smul_neg, sub_neg_eq_add, mul_smul] at ht
  exact ht

variable [Loom]

namespace Plan

variable (P : Plan)

/-- Core in disk coordinates: spatial radius strictly smaller than
null-coordinate width. -/
def Central (x : KV 4) : Prop :=
  High 0 (krad (ksp x) / P.s.L (x 0))

/-- Disk temporal (and, when cold, spatial) width in a rectangle criterion. -/
def timeWidth (x : KV 4) : K := mon P.p * (P.s.L (x 0) + krad (ksp x))

/-- Disk spatial width in a rectangle criterion. -/
def spaceWidth (x : KV 4) : K := by
  classical
  exact match P.heat with
    | none => P.timeWidth x
    | some j =>
      let b := mon j * P.s.L (x 0)
      if High 0 (krad (ksp x) / b) then b else mon P.p * krad (ksp x)

/-- Rectangle for a simple sufficient regularity condition.
In the core, this gives the exact width. -/
def rect (x : KV 4) : Set (KV 4) :=
  {y | High 0 ((y 0 - x 0) / P.timeWidth x) ∧
       High 0 ((P.spaceWidth x)⁻¹ • (ksp y - ksp x))}

theorem mem_rect (x) : x ∈ P.rect x := by
  constructor
  · rw [sub_self, zero_div]
    exact .zero
  · rw [sub_self, smul_zero]
    exact .zero

theorem spaceWidth_none (h : P.heat = none) (x) :
    P.spaceWidth x = P.timeWidth x := by rw [spaceWidth, h]

open Classical in
theorem spaceWidth_some {j} (h : P.heat = some j) (x) :
    P.spaceWidth x =
      if High 0 (krad (ksp x) / (mon j * P.s.L (x 0))) then mon j * P.s.L (x 0)
      else mon P.p * krad (ksp x) := by rw [spaceWidth, h]

variable {P} {k : ℝ} {x : KV 4}

theorem Central.high (hc : P.Central x) (hP : P.Valid k) :
    High (3 * Jj) (ksp x) := by
  have h : Price (3 * Jj) (P.s.L (x 0)) :=
    (Price.mon _).of_le (hP.strip.pos _).le (hP.strip.bound _)
  unfold Central at hc
  simpa only [zero_add, div_mul_cancel₀ _ (hP.strip.pos _).ne', high_krad_iff] using
    hc.mul_price h

theorem Central.tube (hc : P.Central x) (hP : P.Valid k) : x ∈ kTube :=
  Box.tube_of_high ((hc.high hP).mono (by unfold Jj; positivity))

theorem Valid.central (hP : P.Valid k) (hx : High k (ksp x)) : P.Central x := by
  rw [Central, div_eq_mul_inv]
  simpa only [add_neg_cancel] using
    (high_krad_iff.mpr hx).mul_price (hP.strip.floor (x 0))

end Plan

local macro "∀Cart " A:ident ", " t:term : term =>
  `(∀ {$A : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A], $t)
local macro "∀RC " A:ident ", " t:term : term =>
  `(∀Cart $A, ∀ {T : Type} [Reps $A T] [AddCommGroup T] [Module ℝ T]
      [RepsCart $A T], $t)
local macro "∀Family " F:ident ":" X:ident ", " t:term : term =>
  `(∀ {$X R : Type} [Reps $X R] {$F : Family $X}, $t)

/-- Disk geometry, motion, and palette operations
(paired with the single-charge and phase calculi). -/
class PaletteTheory : Prop where
  -- Band geometry
  tightZ_brim : TightZ brim band
  tightZ_compress : TightZ (Function.uncurry compress) (Set.Icc 0 1 ×ˢ band)
  regularZ_apron : RegularZ 0 apron Set.univ
  regularZ_flap : RegularZ 0 flap Set.univ

  -- Rectangles
  ball_rect {P : Plan} {k x} :
    P.Valid k → kBall (2*k) x ⊆ P.rect x
  radial_ball_rect {P : Plan} {k x r} :
    P.Valid k → ExactPrice r (ksp x) → kBall (r+P.p) x ⊆ P.rect x
  rect_eq {P : Plan} {k x y} :
    P.Valid k → y ∈ P.rect x → P.rect y = P.rect x
  central_rect {P : Plan} {k x y} :
    P.Valid k → P.Central x → y ∈ P.rect x → P.Central y

  -- Single charges
  paint_inversion {P : Plan} {k ν u} :
    P.Paint ν u → P.Valid k → LiftsOn u KESU.half →
    P.Paint ν (fun x => u (KESU.inversion x))
  paint_shift_time {P : Plan} {k ν u a} :
    P.Paint ν u → P.Valid k → LiftsOn u KESU.half → K.sin a = 0 →
    P.Paint ν (fun x => u (KESU.shift a x))
  paint_refine {P Q : Plan} {k k' ν u} :
    P.Paint ν u → P.Valid k → Q.Valid k' → LiftsOn u KESU.half →
    Q.Refines P → Q.Paint ν u
  brush_refine {P Q : Plan} {k k' ν u} :
    P.Brush ν u → P.Valid k → Q.Valid k' → Lifts u →
    Q.Refines P → Q.Brush ν u

  -- Single plan
  to_singleton : ∀Cart A, ∀ {P : Plan} {k} {u : TField A},
    P.Bulk k u → P.Valid k → ∃ w, (Family.singleton P k).Bulk w (fun _ => u)
  face_to_singleton : ∀Cart A, ∀ {P : Plan} {k} {u : WField A},
    P.Face k u → P.Valid k → ∃ w, (Family.singleton P k).Face w (fun _ => u)

  bulk_refine : ∀Cart A, ∀ {P Q : Plan} {k} {u : TField A},
    P.Bulk k u → P.Valid k → Q.Valid k → Q.Refines P → Q.Bulk k u
  face_refine : ∀Cart A, ∀ {P Q : Plan} {k} {u : WField A},
    P.Face k u → P.Valid k → Q.Valid k → Q.Refines P → Q.Face k u

  hol_isoDisc : ∀Cart A, ∀ {P : Plan} {k} {u : TField A} {x},
    P.Bulk k u → P.Valid k → x ∈ KESU.half →
    ∀ θ, Hol (fun y => u θ (KESU.stereo y)) (P.isoDisc x)

  neutral_core : ∀Cart A, ∀ {P : Plan} {k} {u : TField A} {x},
    P.Bulk k u → P.Valid k → P.Central x → ∀ θ, u θ x = u 0 x
  hol_rect : ∀Cart A, ∀ {P : Plan} {k} {u : TField A} {x},
    P.Bulk k u → P.Valid k → P.Central x → ∀ θ, Hol (u θ) (P.rect x)

  /-- A neutral sufficient condition. -/
  of_rect : ∀RC A, ∀ {P : Plan} {k} {u : KV 4 → A},
    P.Valid k → PerT (fun _ => u) kTube →
    LiftsOn u (kThick (2*k) kTube) → (∀ x ∈ kTube, Hol u (P.rect x)) →
    P.Bulk k (fun _ => u)
  /-- Core criterion. -/
  of_core : ∀RC A, ∀ {P : Plan} {k} {u : KV 4 → A},
    P.Valid k → PerT (fun _ => u) kTube → RegularZ (2*k) u kTube →
    (∀ x ∈ kTube, ¬ P.Central x → u x = 0) →
    (∀ x, P.Central x → Hol u (P.rect x)) →
    P.Bulk k (fun _ => u)

  unit_bulk : ∀RC A, ∀ {P : Plan} {k} {u : KV 4 → A},
    P.Valid k → PerT (fun _ => u) kTube → RegularZ 0 u kTube → P.Bulk k (fun _ => u)
  unit_face : ∀RC A, ∀ {P : Plan} {k} {u : KCyl → A},
    P.Valid k → PerW (fun _ => u) → RegularZ 0 u Set.univ → P.Face k (fun _ => u)

  -- Family motions
  /-- Switching to pure time motion in the core. -/
  arc_core_iff : ∀Family F:X, ∀Cart A, ∀ {u : X → TField A} {μ f},
    F.Valid → F.paths μ f → (∀ a ∈ F.dom, (F.plan a).Bulk F.k (u a)) → ∀ θ,
    ((∀ x, (F.plan (μ 0)).Central x → Arc (fun t => u (μ t) θ (Box.turnT (f t) x))) ↔
     (∀ x, (F.plan (μ 0)).Central x → Arc (fun t => u (μ t) θ (Box.center (f t) x))))

  /-- Arc test through the width even outside the tube. -/
  arc_thick : ∀Family F:X, ∀Cart A, ∀ {w} {u : X → TField A} {μ f x y},
    F.Bulk w u → F.Valid → F.paths μ f → x ∈ kTube → Arc y →
    (∀ t ∈ delta, y t ∈ kBall (2*F.k) (Box.turnT (f t) x)) →
    ∀ θ, Arc (fun t => u (μ t) θ (y t))

  /-- Nearby arcs on the physical side (in the box geometry). -/
  arc_near : ∀Family F:X, ∀Cart A, ∀ {w} {u : X → TField A} {μ f x y},
    F.Bulk w u → F.Valid → F.paths μ f → x ∈ KESU.half → Arc y →
    (∀ t ∈ delta, y t ∈ Box.strict (F.strip (μ t)).L 17 (Box.turn (f t) x) ∩ KESU.half) →
    ∀ θ, Arc (fun t => u (μ t) θ (KESU.stereo (y t)))
  arc_near_before : ∀Family F:X, ∀Cart A, ∀ {w} {u : X → TField A} {μ f x y},
    F.Bulk w u → F.Valid → F.paths μ f → x ∈ KESU.half → Arc y →
    Set.MapsTo y delta (Box.strict (F.strip (μ 0)).L 17 x ∩ KESU.half) →
    ∀ θ, Arc (fun t => u (μ t) θ (KESU.stereo (Box.turn (f t) (y t))))

  /-- For propagation along cones. -/
  arc_angular : ∀Family F:X, ∀Cart A, ∀ {w} {u : X → TField A} {μ f},
    F.Bulk w u → F.Valid → F.paths μ f →
    ∀ (θ : Phase) (t₀ r : K), r ∈ Set.Icc 0 (K.pi / 2) → ∀ n : K → KS2, Arc n →
    (∀ t ∈ delta, n t ∈ kBall 18 (n 0)) →
    Arc (fun t => u (μ t) θ (KESU.stereo (Box.turn (f t) (t₀, KS3.polar r (n t)))))

  /-- Rectangle criterion for families supported near the center. -/
  family_of_rect : ∀Family F:X, ∀RC A, ∀ {u : X → KV 4 → A} {w},
    F.Valid → (∀ a ∈ F.dom, PerT (fun _ => u a) kTube) →
    LiftsOn (Function.uncurry u) (F.dom ×ˢ kThick (2*F.k) kTube) →
    (∀ a ∈ F.dom, ∀ x ∈ kTube, Hol (u a) ((F.plan a).rect x)) →
    (∀ a ∈ F.dom, ∀ x ∈ kTube, Price w (u a x)) →
    (∀ a ∈ F.dom, ∀ x ∈ kTube, u a x ≠ 0 → Price (3 * Jj) (ksp x)) →
    (∀ {μ f}, F.paths μ f → ∀ x, Price (3 * Jj) (ksp x) →
      Arc (fun t => u (μ t) (Box.center (f t) x))) →
    F.Bulk w (fun a _ => u a)

  family_of_core : ∀Family F:X, ∀RC A, ∀ {u : X → KV 4 → A} {w},
    F.Valid → (∀ a ∈ F.dom, PerT (fun _ => u a) kTube) →
    (∀ a ∈ F.dom, RegularZ (2*F.k) (u a) kTube) →
    (∀ a ∈ F.dom, ∀ x ∈ kTube, ¬ (F.plan a).Central x → u a x = 0) →
    (∀ a ∈ F.dom, ∀ x, (F.plan a).Central x → Hol (u a) ((F.plan a).rect x)) →
    (∀ a ∈ F.dom, ∀ x ∈ kTube, Price w (u a x)) →
    LiftsOn (Function.uncurry u) (F.dom ×ˢ kTube) →
    (∀ {μ f}, F.paths μ f → ∀ x, (F.plan (μ 0)).Central x →
      Arc (fun t => u (μ t) (Box.center (f t) x))) →
    F.Bulk w (fun a _ => u a)

  -- Basic operations
  unit_scale : ∀Family F:X, ∀RC A, ∀ {w} {u : KV 4 → A},
    F.Valid → PerT (fun _ => u) kTube → RegularZ 0 u kTube →
    (∀ x ∈ kTube, Price w (u x)) → F.Bulk w (fun _ _ => u)
  face_unit_scale : ∀Family F:X, ∀RC A, ∀ {w} {u : KCyl → A},
    F.Valid → PerW (fun _ => u) → RegularZ 0 u Set.univ →
    (∀ x, Price w (u x)) → F.Face w (fun _ _ => u)

  inversion : ∀Family F:X, ∀Cart A, ∀ {w} {u : X → TField A},
    F.Bulk w u → F.Valid → F.Bulk w (fun a θ x => u a θ (ktx (x 0) (-ksp x)))
  shift_time : ∀Family F:X, ∀Cart A, ∀ {w} {u : X → TField A} {b},
    F.Bulk w u → F.Valid → K.sin b = 0 →
    F.Bulk w (fun a θ x => u a θ (ktx (x 0 + b) (ksp x)))
  face_inversion : ∀Family F:X, ∀Cart A, ∀ {w} {u : X → WField A},
    F.Face w u → F.Valid → F.Face w (fun a θ x => u a θ (x.1, -x.2))
  face_shift_time : ∀Family F:X, ∀Cart A, ∀ {w} {u : X → WField A} {b},
    F.Face w u → F.Valid → K.sin b = 0 →
    F.Face w (fun a θ x => u a θ (x.1 + b, x.2))

  wall : ∀Family F:X, ∀Cart A, ∀ {w} {u : X → TField A},
    F.Bulk w u → F.Valid → F.Face w (fun a θ x => u a θ (kCylMap x))

  -- Collar operations
  unit_apron : ∀Family F:X, ∀RC A, ∀ {w} {u : KV 4 → A},
    F.Valid → PerT (fun _ => u) band → RegularZ 0 u band →
    (∀ x ∈ band, Price w (u x)) →
    F.Bulk w (fun _ _ x => apron x • u x)
  valid_flap : ∀Family F:X, F.Valid → F.Bulk 0 (fun _ _ => flap)
  fringe : ∀Family F:X, F.Valid → F.Bulk 0 (fun a _ => (F.strip a).fringe)

  /-- Compression towards the wall, with cutoff. -/
  bulk_compress : ∀Family F:X, ∀Cart A, ∀ {w} {u : X → TField A} {b : X → K},
    F.Bulk w u → F.Valid → Set.MapsTo b F.dom (Set.Icc 0 1) → LiftsOn b F.dom →
    (∀ {μ f}, F.paths μ f → ∀ t ∈ delta, b (μ t) = b (μ 0)) →
    F.Bulk w (fun a θ x => (F.strip a).fringe x • u a θ (compress (b a) x))
  /-- Extension from the wall. -/
  face_brim : ∀Family F:X, ∀Cart A, ∀ {w} {u : X → WField A},
    F.Face w u → F.Valid →
    F.Bulk w (fun a θ x => (F.strip a).fringe x • u a θ (brim x))

  -- Derivatives and division
  deriv : ∀Family F:X, ∀Cart A, ∀ {w} {u : X → TField A},
    F.Bulk w u → F.Valid → ∀ i, F.Bulk (w - 2*F.k) (fun a θ => kDderiv i (u a θ))
  peel : ∀Family F:X, ∀Cart A, ∀ {w} {u : X → TField A},
    F.Bulk w u → F.Valid → (∀ a ∈ F.dom, ∀ θ x, kZ x = 0 → u a θ x = 0) →
    F.Bulk (w - 2*F.k) (fun a θ => kPeel (u a θ))
  strip : ∀Family F:X, ∀ {w} {u : X → TField K} {n : ℕ},
    F.Bulk w u → F.Valid → (∀ a ∈ F.dom, ∀ θ t (ω : KS2), FG.Vanish n (u a θ) t ω.1) →
    F.Bulk (w - 2*n*F.k) (fun a θ => FG.strip n (u a θ))

variable [PaletteTheory]

theorem tightZ_brim : TightZ brim band := PaletteTheory.tightZ_brim
theorem tightZ_compress :
    TightZ (Function.uncurry compress) (Set.Icc 0 1 ×ˢ band) :=
  PaletteTheory.tightZ_compress
theorem regularZ_apron : RegularZ 0 apron Set.univ := PaletteTheory.regularZ_apron
theorem regularZ_flap : RegularZ 0 flap Set.univ := PaletteTheory.regularZ_flap

namespace Plan

namespace Valid
export PaletteTheory (ball_rect radial_ball_rect rect_eq central_rect)
end Valid

namespace Paint
alias inversion := PaletteTheory.paint_inversion
alias shift_time := PaletteTheory.paint_shift_time
alias refine := PaletteTheory.paint_refine
end Paint

namespace Brush
alias refine := PaletteTheory.brush_refine
end Brush

namespace Bulk
export PaletteTheory (to_singleton hol_isoDisc neutral_core hol_rect of_rect of_core)
alias refine := PaletteTheory.bulk_refine
alias unit_scale := PaletteTheory.unit_bulk
end Bulk

namespace Face
alias to_singleton := PaletteTheory.face_to_singleton
alias refine := PaletteTheory.face_refine
alias unit_scale := PaletteTheory.unit_face
end Face

end Plan

namespace Family

namespace Valid
export PaletteTheory (arc_core_iff unit_scale face_unit_scale unit_apron fringe)
alias flap := PaletteTheory.valid_flap
end Valid

namespace Bulk
export PaletteTheory (arc_thick arc_near arc_near_before arc_angular inversion shift_time
  wall strip)
alias of_rect := PaletteTheory.family_of_rect
alias of_core := PaletteTheory.family_of_core
alias compress := PaletteTheory.bulk_compress
alias kDderiv := PaletteTheory.deriv
alias kPeel := PaletteTheory.peel
end Bulk

namespace Face
alias inversion := PaletteTheory.face_inversion
alias shift_time := PaletteTheory.face_shift_time
alias brim := PaletteTheory.face_brim
end Face

end Family

/-! ## Convenient forms -/

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

namespace Family

variable {X R : Type} [Reps X R] {F : Family X} {w : ℝ} {u : X → TField A}

theorem Bulk.arc_core (h : F.Bulk w u) (hF : F.Valid) {μ f} (hp : F.paths μ f) (θ)
    {x} (hx : (F.plan (μ 0)).Central x) :
    Arc (fun t => u (μ t) θ (Box.center (f t) x)) :=
  (hF.arc_core_iff hp h.bulk θ).mp (fun y hy =>
    h.arc hp θ y (hy.tube (hF.plan _ (hF.mapsTo hp zero_mem_delta)))) x hx

theorem Bulk.compress_const (h : F.Bulk w u) (hF : F.Valid)
    {b : K} (hb : b ∈ Set.Icc 0 1) :
    F.Bulk w (fun a θ x => (F.strip a).fringe x • u a θ (Echo.compress b x)) :=
  h.compress hF (fun _ _ => hb) (.const b) (fun _ _ _ => rfl)

/-- Compression with the parameter adjoined, e.g. to integrate. -/
theorem Bulk.compress_over (h : F.Bulk w u) (hF : F.Valid) :
    (F.over (Set.Icc (0 : K) 1)).Bulk w (fun a θ x =>
      (F.strip a.1).fringe x • u a.1 θ (Echo.compress a.2 x)) := by
  refine (h.over _).compress (hF.over _) (fun _ ha => ha.2) LiftsOn.id.snd ?_
  rintro _ _ ⟨ν, _, b, _, rfl⟩ t ht
  exact rfl

end Family

/-! ## Single-plan versions of the operations -/

namespace Plan

variable {P : Plan} {k : ℝ} {u : TField A} {v : WField A}

theorem Bulk.inversion (h : P.Bulk k u) (hP : P.Valid k) :
    P.Bulk k (fun θ x => u θ (ktx (x 0) (-ksp x))) :=
  let ⟨_, h⟩ := h.to_singleton hP
  (h.inversion (Family.valid_singleton.mpr hP)).bulk () (Set.mem_univ _)

theorem Bulk.shift_time (h : P.Bulk k u) (hP : P.Valid k) {b} (hb : K.sin b = 0) :
    P.Bulk k (fun θ x => u θ (ktx (x 0 + b) (ksp x))) :=
  let ⟨_, h⟩ := h.to_singleton hP
  (h.shift_time (Family.valid_singleton.mpr hP) hb).bulk () (Set.mem_univ _)

theorem Face.inversion (h : P.Face k v) (hP : P.Valid k) :
    P.Face k (fun θ x => v θ (x.1, -x.2)) :=
  let ⟨_, h⟩ := h.to_singleton hP
  (h.inversion (Family.valid_singleton.mpr hP)).face () (Set.mem_univ _)

theorem Face.shift_time (h : P.Face k v) (hP : P.Valid k) {b} (hb : K.sin b = 0) :
    P.Face k (fun θ x => v θ (x.1 + b, x.2)) :=
  let ⟨_, h⟩ := h.to_singleton hP
  (h.shift_time (Family.valid_singleton.mpr hP) hb).face () (Set.mem_univ _)

theorem Bulk.wall (h : P.Bulk k u) (hP : P.Valid k) :
    P.Face k (fun θ x => u θ (kCylMap x)) :=
  let ⟨_, h⟩ := h.to_singleton hP
  (h.wall (Family.valid_singleton.mpr hP)).face () (Set.mem_univ _)

theorem Valid.fringe (hP : P.Valid k) : P.Bulk k (fun _ => P.s.fringe) :=
  (Family.valid_singleton.mpr hP).fringe.bulk () (Set.mem_univ _)

theorem Valid.flap (hP : P.Valid k) : P.Bulk k (fun _ => Echo.flap) :=
  (Family.valid_singleton.mpr hP).flap.bulk () (Set.mem_univ _)

theorem Bulk.compress (h : P.Bulk k u) (hP : P.Valid k) {b : K} (hb : b ∈ Set.Icc 0 1) :
    P.Bulk k (fun θ x => P.s.fringe x • u θ (Echo.compress b x)) :=
  let ⟨_, h⟩ := h.to_singleton hP
  (h.compress_const (Family.valid_singleton.mpr hP) hb).bulk () (Set.mem_univ _)

theorem Face.brim (h : P.Face k v) (hP : P.Valid k) :
    P.Bulk k (fun θ x => P.s.fringe x • v θ (Echo.brim x)) :=
  let ⟨_, h⟩ := h.to_singleton hP
  (h.brim (Family.valid_singleton.mpr hP)).bulk () (Set.mem_univ _)

theorem Valid.unit_apron {T : Type} [Reps A T] [AddCommGroup T] [Module ℝ T]
    [RepsCart A T] (hP : P.Valid k)
    {f : KV 4 → A} (hp : PerT (fun _ => f) band)
    (hr : RegularZ 0 f band) {w} (hw : ∀ x ∈ band, Price w (f x)) :
    P.Bulk k (fun _ x => apron x • f x) :=
  ((Family.valid_singleton.mpr hP).unit_apron hp hr hw).bulk () (Set.mem_univ _)

theorem Bulk.kDderiv (h : P.Bulk k u) (hP : P.Valid k) (i) :
    P.Bulk k (fun θ => ADS.kDderiv i (u θ)) :=
  let ⟨_, h⟩ := h.to_singleton hP
  (h.kDderiv (Family.valid_singleton.mpr hP) i).bulk () (Set.mem_univ _)

theorem Bulk.kPeel (h : P.Bulk k u) (hP : P.Valid k)
    (hz : ∀ θ x, kZ x = 0 → u θ x = 0) :
    P.Bulk k (fun θ => ADS.kPeel (u θ)) :=
  let ⟨_, h⟩ := h.to_singleton hP
  (h.kPeel (Family.valid_singleton.mpr hP) (fun _ _ => hz)).bulk () (Set.mem_univ _)

theorem Bulk.strip {f : TField K} (h : P.Bulk k f) (hP : P.Valid k) {n}
    (hz : ∀ θ t (ω : KS2), FG.Vanish n (f θ) t ω.1) :
    P.Bulk k (fun θ => FG.strip n (f θ)) :=
  let ⟨_, h⟩ := h.to_singleton hP
  (h.strip (Family.valid_singleton.mpr hP) (fun _ _ => hz)).bulk () (Set.mem_univ _)

end Plan

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
