module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFLine

/-!
# Kinematics of equatorial packets

Tune a stamp, in the shear coordinates of `AF.Line`, to a row `s`. We
then have an **exact** correspondence

  oscillator radiation in `Tube p s`  ↔  pair of envelopes with
  longitude bandwidth `p`, transverse bandwidth `p-r` and extent `p+r-2e`

(`render`, `recover`). Here `r` is the valuation of our profile scale `ℓ`;
the ray frequencies have valuation `-2e`, which may vary from row to row.
Exactness even at the bandwidth endpoints helps in perturbing the
stationarity equations (ADS hcell).

Contract `Kinematics`. Also recalls single-packet `Line.packOne` and
`unpackOne` (see `AF.Line`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Pack Matrix

section

variable [Zoom]

/-! ## Rendering and tuning -/

/-- Two frequency functions. -/
abbrev Chirps := Fin 2 → K → K

/-- Two scalar envelopes. -/
abbrev Sheets := Fin 2 → Pattern KC

/-- Synthesize a packet from its envelopes, summing over the two
helicity components. Each may have a separate stamp. -/
def Line.render (L : Line) (ℓ : K) (g : Chirps) (u : Sheets) : Rad :=
  ∑ j, L.packOne ℓ j (g j) (u j)

/-- Inverse on envelopes/radiation with bandwidth conditions. -/
def Line.recover (L : Line) (ℓ : K) (g : Chirps) (a : Rad) : Sheets :=
  fun j => L.unpackOne ℓ j (g j) a

def Line.renderLinear (L : Line) (ℓ : K) (g : Chirps) : Sheets →ₗ[KC] Rad where
  toFun := L.render ℓ g
  map_add' _ _ := by simp only [render, Pi.add_apply, packOne_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [render, Pi.smul_apply, packOne_smul, RingHom.id_apply, Finset.smul_sum]

def Line.recoverLinear (L : Line) (ℓ : K) (g : Chirps) : Rad →ₗ[KC] Sheets where
  toFun := L.recover ℓ g
  map_add' _ _ := funext fun _ => L.unpackOne_add ..
  map_smul' _ _ := funext fun _ => L.unpackOne_smul ..

/-- The profile coordinates + (single) stamp follow the row. Only needs to
within frequency tolerances `Price (-p)`. The Lipschitz bound handles the change
from physical longitude to sheared longitude across the whole tube, whose time
thickness has price `2e-p`. -/
structure Tuned (s : RayRow) (p r e : ℝ) (ℓ : K) (L : Line) (g : K → K) : Prop where
  row : RowGood p s
  valid : L.Valid
  frame : L.frm = s.r
  time : L.τ = s.τ
  scale : ExactPrice r ℓ
  freq : ExactPrice (-2*e) (s.F 0)
  ribbon : Ribbon p g
  wind : Wind ℓ g
  lip (ψ : K) : Price (-2*e) (difZ g ψ 1 / ℓ^2)
  closeF (ψ : K) : Price (-p) (g ψ / ℓ^2 - L.β*s.F ψ)
  closeG (ψ : K) : Price (-p) (g ψ / ℓ^2 - s.G ψ)

/-- Envelope bandwidths for `Tuned`. -/
abbrev CutWeb {A R : Type} [Zero A] [Arcs A] [Reps A R] (p r e : ℝ)
    (u : Pattern A) : Prop :=
  Web p (p-r) (p+r-2*e) u

def TunedPair (s : RayRow) (p r e : ℝ) (ℓ : K) (L : Line) (g : Chirps) : Prop :=
  ∀ j, Tuned s p r e ℓ L (g j)

/-! ## Operators -/

/-- Axial angular momentum, `−i∂φ`, on envelope -/
def axle (ℓ : K) (g : K → K) (u : Pattern KC) : Pattern KC :=
  fun ψ y =>
    (g ψ / ℓ^2) • u ψ y + (-KC.I) * difZ (fun x => u x y) ψ 1

/-- Reflect through the equatorial plane -/
def yflip (y : Y) : Y := arr2 (y 0) (-y 1)

namespace Line

variable (L : Line) (ℓ : K)

/-- Energy, `i∂q` -/
def energy (g : K → K) (u : Pattern KC) : Pattern KC :=
  fun ψ y =>
    L.β⁻¹ • axle ℓ g u ψ y +
      (|L.β| * ℓ)⁻¹ • ((-KC.I) * difZ (u ψ) y (arr2 1 0))

/-- Energy-time moment operator, `q i∂q + i/2` -/
def clockOp (g : K → K) (u : Pattern KC) : Pattern KC :=
  fun ψ y =>
    (L.screen ℓ ψ y).1 • L.energy ℓ g u ψ y + (KC.I/2) * u ψ y

/-- Point on the sky sphere -/
def sky (ψ : K) (y : Y) : KS2 :=
  let p := L.screen ℓ ψ y
  lon L.frm p.2.1 p.2.2

/-- Angular momentum along `w` (components in frame).

The coefficients arise from the rates of longitude, sine latitude, and
fiber angle when rotating the spinor point. Only needed away from poles,
as the envelope vanishes otherwise. -/
def ang (hel : Fin 2) (g : K → K) (w : Fin 3 → K) (u : Pattern KC) : Pattern KC :=
  fun ψ y =>
    let φ := (L.screen ℓ ψ y).2.1
    let z := (L.screen ℓ ψ y).2.2
    let h := K.sqrt (1-z^2)
    let b := w 0*K.cos φ + w 1*K.sin φ
    let d := w 1*K.cos φ - w 0*K.sin φ
    (w 2 - z*b/h) • axle ℓ g u ψ y +
      (-(h*d)/ℓ) • ((-KC.I)*difZ (u ψ) y (arr2 0 1)) +
      (winding hel * ((-b)/(2*h))) • u ψ y

theorem ang_axis (hel : Fin 2) (g : K → K) (u : Pattern KC) :
    L.ang ℓ hel g (arr3 0 0 1) u = axle ℓ g u := by
  funext ψ y
  simp [ang]

/-- Spatial rotation, cell dilation (unitary convention) and time shift -/
def relocate (r : KS3) (a t : K) : Line :=
  ⟨r * L.frm, a*L.τ+t, a*L.β⟩

end Line

/-! ## Families -/

/--
To lift a whole family of transforms one needs some uniform bound on the
bandwidths (for instance to uniformly avoid coordinate singularities).
The indexing row, prices, etc. need *not* be liftable.
-/
structure TuneLift {A R : Type} [Reps A R] (S : Set A)
    (s : A → RayRow) (p r e : A → ℝ) (ℓ : A → K)
    (L : A → Line) (g : A → K → K) : Prop where
  tuned (i : A) : i ∈ S → Tuned (s i) (p i) (r i) (e i) (ℓ i) (L i) (g i)
  bound : ∃ b, ∀ i ∈ S, p i + |r i| ≤ b
  liftℓ : LiftsOn ℓ S
  liftL : LiftsOn L S
  liftg : LiftsOn (Function.uncurry g) (S ×ˢ Set.univ)

/-- Family varying analytically with small increments. -/
structure TuneArc (s : K → RayRow) (p r e : ℝ) (ℓ : K → K)
    (L : K → Line) (g : K → K → K) : Prop where
  tuned (i : K) : i ∈ delta → Tuned (s i) p r e (ℓ i) (L i) (g i)
  arcℓ : Arc ℓ
  arcL : Arc L
  arcg : Arc g
  step (i : K) : i ∈ delta →
    High (100*(p+|r|)) (ℓ i - ℓ 0,
      (L i).frm.1 - (L 0).frm.1, (L i).τ - (L 0).τ, (L i).β - (L 0).β,
      g i - g 0)

end

/-!
## Contract

Main coordinates lemmas:
* `TunedPair.render_tube`, `Tuned.unpackOne_web`, `TunedPair.recover_render`,
  `TunedPair.render_recover`, `TunedPair.render_kip2`.
* `Tuned.dens`, `.clock`, `.ang`, `.spin`, `.flip`, `.relocate`.
* Liftability and analytic families. Coarse price estimates on the maps.

In paired results the `CutWeb`s have the **same** bandwidths. No width
losses, in either direction.
-/

-- Telescope abbreviations

local macro "∀tune " s:ident ppSpace p:ident ppSpace r:ident ppSpace e:ident ppSpace
    ℓ:ident ppSpace L:ident ppSpace g:ident ", " c:term : term =>
  `(∀ [Zoom] {$s} {$p} {$r} {$e} {$ℓ} {$L} {$g}, Tuned $s $p $r $e $ℓ $L $g → $c)

local macro "∀tunePair " s:ident ppSpace p:ident ppSpace r:ident ppSpace e:ident ppSpace
    ℓ:ident ppSpace L:ident ppSpace g:ident ", " c:term : term =>
  `(∀ [Zoom] {$s} {$p} {$r} {$e} {$ℓ} {$L} {$g}, TunedPair $s $p $r $e $ℓ $L $g → $c)

class Kinematics : Prop where
  pack_tube : ∀tune s p r e ℓ L g,
    ∀ {u : Pattern Hel}, CutWeb p r e u → Tube p s (L.pack ℓ g u)

  radiation_pack : ∀tune s p r e ℓ L g,
    ∀ {u : Pattern Hel}, CutWeb p r e u →
      radiation L.frm (L.pack ℓ g u) = L.exposeFilm ℓ g u

  unpack_web : ∀tune s p r e ℓ L g,
    ∀ {a}, Tube p s a → CutWeb p r e (L.unpack ℓ g a)

  pack_unpack : ∀tune s p r e ℓ L g,
    ∀ {a}, Tube p s a → L.pack ℓ g (L.unpack ℓ g a) = a

  packOne_tube : ∀tune s p r e ℓ L g,
    ∀ j, ∀ {u : Pattern KC}, CutWeb p r e u → Tube p s (L.packOne ℓ j g u)

  unpackOne_web : ∀tune s p r e ℓ L g,
    ∀ j, ∀ {a}, Tube p s a → CutWeb p r e (L.unpackOne ℓ j g a)

  unpackOne_packOne : ∀tune s p r e ℓ L g,
    ∀ j, ∀ {u}, CutWeb p r e u →
      L.unpackOne ℓ j g (L.packOne ℓ j g u) = u

  render_tube : ∀tunePair s p r e ℓ L g,
    ∀ {u}, (∀ j, CutWeb p r e (u j)) → Tube p s (L.render ℓ g u)

  recover_render : ∀tunePair s p r e ℓ L g,
    ∀ {u}, (∀ j, CutWeb p r e (u j)) →
      L.recover ℓ g (L.render ℓ g u) = u

  render_recover : ∀tunePair s p r e ℓ L g,
    ∀ {a}, Tube p s a →
      L.render ℓ g (L.recover ℓ g a) = a

  render_kip2 : ∀tunePair s p r e ℓ L g,
    ∀ {u v : Sheets}, (∀ j, CutWeb p r e (u j)) → (∀ j, CutWeb p r e (v j)) →
      kip2 (L.render ℓ g u) (L.render ℓ g v) =
        ℓ^2 • ∑ j, ∫ᶻ ψ, kip2 (u j ψ) (v j ψ) ∂circleZ

  packOne_kip2 : ∀tune s p r e ℓ L g,
    ∀ j, ∀ {u v : Pattern KC}, CutWeb p r e u → CutWeb p r e v →
      kip2 (L.packOne ℓ j g u) (L.packOne ℓ j g v) =
        ℓ^2 • ∫ᶻ ψ, kip2 (u ψ) (v ψ) ∂circleZ

  /- Operators. -/

  dens : ∀tune s p r e ℓ L g,
    ∀ j w, ∀ {a}, Tube p s a →
      L.unpackOne ℓ j g (mADens w a) = fun ψ y =>
        w (L.sky ℓ ψ y) * L.energy ℓ g (L.unpackOne ℓ j g a) ψ y

  clock : ∀tune s p r e ℓ L g,
    ∀ j, ∀ {a}, Tube p s a →
      L.unpackOne ℓ j g (mATime 1 a) = L.clockOp ℓ g (L.unpackOne ℓ j g a)

  ang : ∀tune s p r e ℓ L g,
    ∀ j w, ∀ {a}, Tube p s a →
      L.unpackOne ℓ j g (rang (L.frm.rotate *ᵥ w) a) =
        L.ang ℓ j g w (L.unpackOne ℓ j g a)

  -- Active axial rotation; shift the stamp too
  spin : ∀tune s p r e ℓ L g,
    ∀ j (t : K), ∀ {a}, Tube p s a →
      L.unpackOne ℓ j (fun ψ => g (ψ-t))
        (rspin (L.frm * KS3.az t * L.frm⁻¹) a) =
        fun ψ y => KC.phase ((-t) * (integralZ circleZ g / ℓ^2)) *
          L.unpackOne ℓ j g a (ψ-t) y

  flip : ∀tune s p r e ℓ L g,
    ∀ j, ∀ {a}, Tube p s a →
      L.unpackOne ℓ j (fun ψ => g (ψ+K.pi)) (rflip a) =
        fun ψ y => KC.phase (K.pi * (integralZ circleZ g / ℓ^2)) *
          L.unpackOne ℓ j.rev g a (ψ+K.pi) (yflip y)

  relocate : ∀tune s p r e ℓ L g,
    ∀ j R t, ∀ {b : K}, 0 < b → ∀ {a}, Tube p s a →
      (L.relocate R b t).unpackOne ℓ j g (rshift t (rdil b (rspin R a))) =
        L.unpackOne ℓ j g a

  /- Coarse price control (sup), with generous margins. -/

  price_packOne : ∀tune s p r e ℓ L g,
    ∀ j, ∀ {u}, CutWeb p r e u → ∀ {q}, Price q u →
      Price (q - 100*p) (L.packOne ℓ j g u)

  price_unpackOne : ∀tune s p r e ℓ L g,
    ∀ j, ∀ {a}, Tube p s a → ∀ {q}, Price q a →
      Price (q - 100*p) (L.unpackOne ℓ j g a)

  lift_packOne : ∀ [Zoom] {A R : Type} [Reps A R] {S : Set A}
    {s} {p r e} {ℓ} {L} {g}, TuneLift S s p r e ℓ L g →
    ∀ j, ∀ {u : A → Pattern KC},
      (∀ i ∈ S, CutWeb (p i) (r i) (e i) (u i)) →
      LiftsOn (fun z : A × K × Y => u z.1 z.2.1 z.2.2) (S ×ˢ Set.univ) →
      LiftsOn (fun z : A × Sp =>
        (L z.1).packOne (ℓ z.1) j (g z.1) (u z.1) z.2) (S ×ˢ Set.univ)

  lift_unpackOne : ∀ [Zoom] {A R : Type} [Reps A R] {S : Set A}
    {s} {p r e} {ℓ} {L} {g}, TuneLift S s p r e ℓ L g →
    ∀ j, ∀ {a : A → Rad},
      (∀ i ∈ S, Tube (p i) (s i) (a i)) →
      LiftsOn (Function.uncurry a) (S ×ˢ Set.univ) →
      LiftsOn (fun z : A × K × Y =>
        (L z.1).unpackOne (ℓ z.1) j (g z.1) (a z.1) z.2.1 z.2.2) (S ×ˢ Set.univ)

  arc_packOne : ∀ [Zoom] {s} {p r e} {ℓ} {L} {g}, TuneArc s p r e ℓ L g →
    ∀ j, ∀ {u : K → Pattern KC},
      (∀ i ∈ delta, CutWeb p r e (u i)) →
      Arc u →
      Arc (fun i => (L i).packOne (ℓ i) j (g i) (u i))

  arc_unpackOne : ∀ [Zoom] {s} {p r e} {ℓ} {L} {g}, TuneArc s p r e ℓ L g →
    ∀ j, ∀ {a : K → Rad},
      (∀ i ∈ delta, Tube p (s i) (a i)) →
      Arc a →
      Arc (fun i => (L i).unpackOne (ℓ i) j (g i) (a i))

namespace Tuned
export Kinematics (pack_tube radiation_pack unpack_web pack_unpack packOne_tube
  unpackOne_web unpackOne_packOne packOne_kip2 dens clock ang spin flip relocate
  price_packOne price_unpackOne)
end Tuned

namespace TunedPair
export Kinematics (render_tube recover_render render_recover render_kip2)
end TunedPair

namespace TuneLift
export Kinematics (lift_packOne lift_unpackOne)
end TuneLift

namespace TuneArc
export Kinematics (arc_packOne arc_unpackOne)
end TuneArc

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
