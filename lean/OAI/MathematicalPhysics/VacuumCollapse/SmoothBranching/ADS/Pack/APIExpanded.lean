module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackAPITubeAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLongitude
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIMoment

/-!
# Differential-word closure of packet tubes

An intrinsic characterization on the spinor momentum side. For a
gravitational profile in a Tube one can forget the helicity condition
and work directly with scalar components. We call the resulting
microlocal condition `Expanded` (it describes an expanded class):

* Supported over the row in energy and direction.
* In a box of angular bandwidth about any longitude φ, there's an explicit
  spinor carrier τ E + Gφ (longitude − φ). After demodulation, smooth on
  spinor discs of the natural angular resolution.

`Expanded` is convenient for proving preservation statements, especially for
differential operators (individual terms need not have the helicity).

`ExpandedTheory` also collects helpers for radiation formulas and wall regularity.
See ADS qpackwall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

section

variable [Zoom]

namespace RayRow

def view (s : RayRow) (z : Sp) : KS2 := KS2.rotate s.r⁻¹ (dir z)
def lat (s : RayRow) (z : Sp) : K := (s.view z).1 2
def bearing (s : RayRow) (φ : K) (z : Sp) : K := KS2.azimuth φ (s.view z).1

/-- Spinor patch of the tube near longitude φ in row coordinates.
Allow angles of price p. -/
structure Patch (s : RayRow) (p : ℝ) (φ : K) (z : Sp) : Prop where
  energy : Price (-p) (erg z - s.F φ)
  strip : Price (-p) (s.F 0 * s.lat z)
  span : Price p ((s.view z).1 - (KS2.longitude φ (s.lat z)).1)

/-- Local carrier. Subtracting φ keeps the phase itself at the energy price scale. -/
def carrier (s : RayRow) (φ : K) (z : Sp) : K :=
  s.τ * erg z + s.G φ * (s.bearing φ z - φ)

end RayRow

/-- A scalar spinor amplitude in the tube, no helicity condition.

If the energy scale has exponent `-2*b`, use discs with price exponent `p-b` in
spinor coordinates: relative angular resolution with exponent `p`. -/
structure Expanded (p : ℝ) (s : RayRow) (f : Sp → KC) : Prop where
  lifts : Lifts f
  support (z : Sp) : f z ≠ 0 → ∃ φ, s.Patch p φ z
  hol {b : ℝ} (hb : ExactPrice (-2*b) (s.F 0)) {φ : K} {z : Sp} (hz : s.Patch p φ z) :
    Hol (fun w => KC.phase (-s.carrier φ w) * f w) (disc (p-b) z)

namespace Expanded

variable {p : ℝ} {s : RayRow} {f g : Sp → KC}

theorem zero : Expanded p s 0 where
  lifts := LiftsOn.const _
  support _ h := (h rfl).elim
  hol _ _ _ _ := by
    simp only [Pi.zero_apply, mul_zero]
    exact .const _

theorem add (hf : Expanded p s f) (hg : Expanded p s g) : Expanded p s (f+g) where
  lifts := hf.lifts.add hg.lifts
  support z h := by
    by_cases e : f z = 0
    · exact hg.support _ (by simpa only [Pi.add_apply, e, zero_add] using h)
    · exact hf.support _ e
  hol hb _ _ hz := by
    simp only [Pi.add_apply, mul_add]
    exact (hf.hol hb hz).add (hg.hol hb hz)

theorem mul_of_lifts (hf : Expanded p s f)
    (hl : Lifts (fun z => g z * f z))
    (hg : ∀ {b}, ExactPrice (-2*b) (s.F 0) → ∀ {φ z}, s.Patch p φ z → Hol g (disc (p-b) z)) :
    Expanded p s (fun z => g z * f z) where
  lifts := hl
  support z h := hf.support z (right_ne_zero_of_mul h)
  hol hb _ _ hz := by
    simpa only [mul_left_comm (KC.phase _)] using (hg hb hz).mul (hf.hol hb hz)

theorem smul_of_lifts (hf : Expanded p s f) {g : Sp → K}
    (hl : Lifts (fun z => g z • f z))
    (hg : ∀ {b}, ExactPrice (-2*b) (s.F 0) → ∀ {φ z}, s.Patch p φ z → Hol g (disc (p-b) z)) :
    Expanded p s (fun z => g z • f z) := by
  simp only [KC.smul_def] at hl ⊢
  exact hf.mul_of_lifts hl (fun hb _ _ hz _ a b => (hg hb hz a b).ofK)

theorem smul (hf : Expanded p s f) (c : KC) : Expanded p s (c • f) :=
  hf.mul_of_lifts ((LiftsOn.const c).mul hf.lifts) (fun _ _ _ _ => .const c)

theorem locus : CLocus (Expanded p s) := ⟨zero, add, smul⟩

theorem smulK (hf : Expanded p s f) (c : K) : Expanded p s (c • f) :=
  locus.smulK hf c

theorem neg (hf : Expanded p s f) : Expanded p s (-f) :=
  locus.neg hf

theorem sub (hf : Expanded p s f) (hg : Expanded p s g) : Expanded p s (f-g) :=
  locus.sub hf hg

theorem sum {ι : Type*} {t : Finset ι} {h : ι → Sp → KC}
    (hf : ∀ i ∈ t, Expanded p s (h i)) :
    Expanded p s (∑ i ∈ t, h i) :=
  locus.sum hf

theorem smul_coord (hf : Expanded p s f) (i : Fin 4) :
    Expanded p s (fun z => z i • f z) :=
  hf.smul_of_lifts ((LiftsOn.id.apply i).smul hf.lifts) (fun _ _ _ _ => Hol.id.apply i)

theorem smul_erg (hf : Expanded p s f) :
    Expanded p s (fun z => erg z • f z) :=
  hf.smul_of_lifts (lifts_erg.smul hf.lifts) fun _ _ _ _ => by
    unfold erg dotProduct
    simp only [div_eq_mul_inv]
    exact .mul (.sum (fun i _ => (Hol.id.apply i).mul (Hol.id.apply i))) (.const _)

end Expanded

end

class ExpandedTheory : Prop where
  /-- Radiation action formulas, given the first-order formula for mATime. -/
  radiationAct [Zoom] {p : ℝ} {s : RayRow} {x : Rad} (hx : Tube p s x) (hs : RowGood p s)
      (ht : ∀ {w : KS2 → KC}, SmoothZ w Set.univ → ∀ z,
        mATime w x z = w (dir z) • (-KC.I) • (difZ x z (tdir z) + x z)) :
    RadiationAct s.r x

  expanded [Zoom] {p : ℝ} {s : RayRow} {x : Rad} (hx : Tube p s x) (hs : RowGood p s)
      (i : Fin 2) :
    Expanded p s (fun z => x z i)
  of_expanded [Zoom] {p : ℝ} {s : RayRow} {x : Rad} (hs : RowGood p s) (he : helic x)
      (hx : ∀ i, Expanded p s (fun z => x z i)) :
    Tube p s x

  band [Zoom] {p : ℝ} {s : RayRow} {f : Sp → KC}
      (hf : Expanded p s f) (hs : RowGood p s) :
    Band p f

  annular [Zoom] {p : ℝ} {s : RayRow} {f : Sp → KC}
      (hf : Expanded p s f) (hs : RowGood p s) :
    ∀ z, f z ≠ 0 → Low p z

  difZ [Zoom] {p : ℝ} {s : RayRow} {f : Sp → KC}
      (hf : Expanded p s f) (hs : RowGood p s) (v : Sp) :
    Expanded p s (fun z => difZ f z v)

  smul_sqrt_erg [Zoom] {p : ℝ} {s : RayRow} {f : Sp → KC}
      (hf : Expanded p s f) (hs : RowGood p s) (k : ℤ) :
    Expanded p s (fun z => K.sqrt (erg z) ^ k • f z)

  smul_inv_erg [Zoom] {p : ℝ} {s : RayRow} {f : Sp → KC}
      (hf : Expanded p s f) (hs : RowGood p s) :
    Expanded p s (fun z => (erg z)⁻¹ • f z)

  smul_dir [Zoom] {p : ℝ} {s : RayRow} {f : Sp → KC}
      (hf : Expanded p s f) (hs : RowGood p s)
      {w : KS2 → KC} (hw : RegularZ p w Set.univ) :
    Expanded p s (fun z => w (dir z) * f z)

  smulK_dir [Zoom] {p : ℝ} {s : RayRow} {f : Sp → KC}
      (hf : Expanded p s f) (hs : RowGood p s)
      {w : KS2 → K} (hw : RegularZ p w Set.univ) :
    Expanded p s (fun z => w (dir z) • f z)

  regular [Zoom] {p U : ℝ} {q u : K} {s : RayRow} {f : K → KS2 → KC}
      (hf : WallTube q u p s f) (hs : RowGood p s) (hu : ExactPrice U u) (hU : 0 ≤ U) :
    RegularZ (U+2*p) (Function.uncurry f) Set.univ

  polar_eq_fourier [Zoom] (r : KS3) {x : Rad} (hx : RadNice x) (E φ z : K) :
    polar r x (E, φ, z) =
      (K.sqrt (2*K.pi))⁻¹ • ∫ᶻ t, KC.phase (E*t) • radiation r x (t, φ, z)

  regular_angVal_kip [Zoom] {p : ℝ} {s s' : RayRow} (hs : RowPair p s s')
      {x y : Rad} (hx : BlendTube p s s' x) (hy : BlendTube p s s' y) :
    RegularZ p (angVal (fun z => kip (x z) (y z))) Set.univ

namespace Expanded
export ExpandedTheory (band annular smul_sqrt_erg smul_inv_erg smul_dir smulK_dir)
export ExpandedTheory (difZ)
end Expanded

namespace Tube
export ExpandedTheory (expanded of_expanded)
end Tube

namespace WallTube
export ExpandedTheory (regular)
end WallTube

export ExpandedTheory (radiationAct polar_eq_fourier regular_angVal_kip)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
