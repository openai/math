module

public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Tuner
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Thermo
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.DayAbacus
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic

/-!
# A positive beam turns a grown venue into a complete tuner

Take the master mint for reading. The dial reports at the stencil slice
through the beam, going straight through the tube; our Knapsack scenes
will take two such dials on the same rhythm via a twin face.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
open LatticeModifications Supply PIT Emission Sweep DG Probe ArithmeticGeometry.Langlands.Slot UpperHalfPlane

namespace Beam

variable {F : Face}

abbrev stencil (b : Beam F) := (b.lot 0).stencil F

def slice (b : Beam F) (z : ℍ) : F → ℂ := b.stencil.route (fun _ => z)

/-- Unary price station at the venue. -/
def dial (b : Beam F) (V : F.cone.Venue) : Sweep.Dial where
  C := V.C
  price z := V.P.price (b.slice z)

lemma mat_axis (b : Beam F) :
    b.stencil.mat (Euler.axis ()) = b.ray := by
  rw [b.stencil.mat_axis]
  change F.pack (F.extend b.ray) = _
  simp

lemma label (b : Beam F) (x : ℚ) :
    b.stencil.label (fun _ => x) = F.pack (b.width x) := by
  have e : (fun _ => x) = x • Euler.axis (k := ℚ) () := by
    funext ⟨⟩; simp [Euler.axis]
  change (0 : F → ℚ) + b.stencil.mat _ = _
  rw [zero_add, e, map_smul, b.mat_axis, b.pack]

open Lab in
lemma slice_eq (b : Beam F) (z : ℍ) :
    b.slice z = (z : ℂ) • rc (qr b.ray) := by
  have e : (fun _ => (z : ℂ)) = (z : ℂ) • rc (qr (Euler.axis ())) := by
    funext ⟨⟩
    change (z : ℂ) = z * (((Euler.axis (k := ℚ) () () : ℚ) : ℝ) : ℂ)
    simp [Euler.axis]
  rw [slice, Stencil.route_apply, show b.stencil.origin = 0 from rfl, map_zero, map_zero,
    sub_zero, e, map_smul, cx_rc, rx_qr, b.mat_axis]

lemma Positive.slice {b : Beam F} (h : b.Positive) (z : ℍ) :
    b.slice z ∈ F.cone.tube := by
  rw [slice_eq]
  intro c
  change 0 < ((z : ℂ) * ((b.ray c : ℝ) : ℂ)).im
  rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]
  exact mul_pos z.im_pos (by exact_mod_cast h c)

variable {I : Type} {U : UFrame I} {K : Ac.{0}} [Tensor K] {S : Theme I}
variable {x : Years K S} {p : x.Buttons} {m : S.Records} {s : ℕ → ℕ}
    {d : Deck U} {i : ℕ}

lemma pencil [Forge.DialLaw]
    (h : x.Age U p s d F m)
    {b : Beam F} (ok : (b.lot i).Ok F s) :
    Nonempty ((x.edict m U F).program.test.Pencil (fun _ => i) b.stencil) := by
  obtain ⟨_, r, _⟩ := h.freshWheel ok Usage.empty
  exact ⟨(r.calibrated h).pencil⟩

end Beam

def drum [MintLaw] (H : Heart) : Drum H.mint.metal.C :=
  ⟨H.mint.metal.price, H.master.toGood.metal.complete⟩

namespace Beam

variable {F : Face}

/-- Test readout through the studio with its master mint. -/
def tuner (b : Beam F) (W : Studio F) :
    Tuner (b.dial ((W.stage F.cone).sec .direct)) W.test W.heart.mint.metal.C where
  σ := b.stencil
  glance := W.look _ F.cone .direct

lemma reads [CanvasLaw] {b : Beam F} (h : b.Positive)
    {W : Studio F} {i j : ℕ} (v : W.Valid F.cone j)
    (r : Nonempty (W.test.Pencil (fun _ => i) b.stencil)) :
    (b.tuner W).Reads i (drum W.heart) where
  rod := r
  rich := ⟨_, v.rich⟩
  interior z := v.inside (h.slice z)
  prices :=
    let y := W.heart.master.toGood
    ⟨(v.priced y).feasible, fun z =>
      DMap.shows_one.mp ((v.look .direct y).shows (h.slice z))⟩

lemma tuned_iff {b : Beam F} {W : Studio F} {a : W.test.Packet} {x : ℚ} :
    (b.tuner W).Tuned a x ↔ W.test.rank a = 1 ∧ W.test.label a = F.pack (b.width x) := by
  rw [← b.label]; rfl

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
variable {K : Ac.{0}} [Tensor K] {S : Theme I}
variable {x : Years K S} {p : x.Buttons} {m : S.Records} {s : ℕ → ℕ}
    {d : Deck U} {i : ℕ}

lemma read [CanvasLaw] [DayLaw] [CastLaw] [Forge.DialLaw]
    {b : Beam F} (h : b.Positive)
    (e : F.light s = i)
    (a : x.Age U p s d F m) :
    (b.tuner ((x.stage U).bill F m).studio).Reads i
      (drum (((x.viewer m).reader (D := Idle) U).heart)) :=
  reads h a.prod.valid (pencil a (h.lot e))

end Beam
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
