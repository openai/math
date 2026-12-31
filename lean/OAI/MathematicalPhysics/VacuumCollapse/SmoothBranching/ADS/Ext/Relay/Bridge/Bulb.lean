module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Mount

/-!
# Coordinates for the bridge

Two labels:

* standard `Coord`: launch (T, z, ρ), affine time.
* `KV 4` slab label: **physical** time and longitude, **scaled** radius, affine.

Here T is oriented by wing, measured in units √27; z oriented longitude;
ρ radius relative to 3 in units √3. This means the standard `Coord`
works in units near-isometric to ordinary spacetime (not radially
expanded by `1/spin`). That will be useful to maintain sharp conditioning
for the lenses.

Also `KV 4` **points**: ordinary t and longitude, scaled radius, latitude.
`cart` gives Cartesian physical coordinates.

Angles unwrapped.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open DSL Ultra ZoomCalc
open scoped Matrix

section

variable {A : Type} [Field A] [Hall.Scalar A]

def enc (s : A) (e : Bool) (q : Fin 4 → A) : Coord A :=
  (vec3 (Wing.sign e * q 0 / Hall.Scalar.sqrt 27) (Wing.sign e * q 1)
    (s * q 2 / Hall.Scalar.sqrt 3), q 3)

def dec (s : A) (e : Bool) (a : Coord A) : Fin 4 → A :=
  vec4 (Wing.sign e * Hall.Scalar.sqrt 27 * a.1 0) (Wing.sign e * a.1 1)
    (Hall.Scalar.sqrt 3 * a.1 2 / s) a.2

lemma dec_add (s : A) (e : Bool) (a b : Coord A) :
    dec s e (a + b) = dec s e a + dec s e b := by
  ext i
  fin_cases i <;> simp [dec, mul_add, add_div]

lemma enc_add (s : A) (e : Bool) (a b : Fin 4 → A) :
    enc s e (a + b) = enc s e a + enc s e b := by
  ext i
  · fin_cases i <;> simp [enc, mul_add, add_div]
  rfl

lemma dec_smul (s : A) (e : Bool) (t : A) (a : Coord A) :
    dec s e (t • a) = t • dec s e a := by
  ext i
  fin_cases i <;> simp [dec] <;> ring

lemma enc_smul (s : A) (e : Bool) (t : A) (a : Fin 4 → A) :
    enc s e (t • a) = t • enc s e a := by
  ext i
  · fin_cases i <;> simp [enc] <;> ring
  rfl

end

section

variable [Zoom] {s : K}

lemma sqrt3_ne : (Hall.Scalar.sqrt 3 : K) ≠ 0 :=
  (K.sqrt_pos.mpr (by norm_num : (0:K)<3)).ne'

lemma sqrt27_ne : (Hall.Scalar.sqrt 27 : K) ≠ 0 :=
  (K.sqrt_pos.mpr (by norm_num : (0:K)<27)).ne'

lemma dec_enc (hs : s ≠ 0) (e : Bool) (q : KV 4) :
    dec s e (enc s e q) = q := by
  ext i
  cases e <;> fin_cases i <;> simp [dec, enc, Wing.sign] <;> field_simp [hs, sqrt3_ne, sqrt27_ne]

lemma enc_dec (hs : s ≠ 0) (e : Bool) (a : Coord K) :
    enc s e (dec s e a) = a := by
  ext i
  · cases e <;> fin_cases i <;> simp [dec, enc, Wing.sign] <;> field_simp [hs, sqrt3_ne, sqrt27_ne]
  rfl

lemma sign_reads (e : Bool) : Reads (Wing.sign e : K) (Wing.sign e) := by
  cases e
  · exact Reads.one (A := K)
  · exact (Reads.one (A := K)).neg

lemma enc_reads (e : Bool) {q : KV 4} {u : Hy (Fin 4 → ℝ)} {r : Hy ℝ}
    (hs : Reads s r) (h : Reads q u) : Reads (enc s e q) (enc r e u) := by
  refine Reads.pair ?_ (h.apply 3)
  intro i
  fin_cases i
  · exact ((sign_reads e).mul (h.apply 0)).div (Reads.ofNat 27).sqrt sqrt27_ne
  · exact (sign_reads e).mul (h.apply 1)
  · exact (hs.mul (h.apply 2)).div (Reads.ofNat 3).sqrt sqrt3_ne

lemma dec_reads (e : Bool) {a : Coord K} {u : Hy (Coord ℝ)} {r : Hy ℝ} (hs : Reads s r)
    (hs' : s ≠ 0) (h : Reads a u) : Reads (dec s e a) (dec r e u) := by
  intro i
  fin_cases i
  · exact ((sign_reads e).mul (Reads.ofNat 27).sqrt).mul (h.fst.apply 0)
  · exact (sign_reads e).mul (h.fst.apply 1)
  · exact ((Reads.ofNat 3).sqrt.mul (h.fst.apply 2)).div hs hs'
  · exact h.snd

lemma enc_arc (s : K) (e : Bool) {q : K → KV 4} (h : Arc q) :
    Arc (fun t => enc s e (q t)) := by
  unfold enc
  simp only [div_eq_mul_inv]
  refine Arc.pair ?_ (h.apply _)
  intro i
  fin_cases i
  · exact ((Arc.const _).mul (h.apply _)).mul (.const _)
  · exact (Arc.const _).mul (h.apply _)
  · exact ((Arc.const _).mul (h.apply _)).mul (.const _)

lemma dec_arc (s : K) (e : Bool) {q : K → Coord K} (h : Arc q) :
    Arc (fun t => dec s e (q t)) := by
  unfold dec
  simp only [div_eq_mul_inv]
  intro i
  fin_cases i
  · exact (Arc.const _).mul (h.fst.apply _)
  · exact (Arc.const _).mul (h.fst.apply _)
  · exact ((Arc.const _).mul (h.fst.apply _)).mul (.const _)
  · exact h.snd

def physical (s : K) (x : KV 4) := vec4 (x 0) (x 1) (3 + s * x 2) (x 3)

def bodily (s : K) (x : KV 4) := vec4 (x 0) (x 1) (s * x 2) (x 3)

def cart (s : K) (x : KV 4) := AxK.polar (physical s x)

def tangent (s : K) (x v : KV 4) := AxK.polarJac (physical s x) *ᵥ bodily s v

/-- Translation of a label or point. -/
def shift (t z : K) (q : KV 4) : KV 4 :=
  vec4 (q 0 + t) (q 1 + z) (q 2) (q 3)

/-- At the bridge, reversing affine time gets the opposite wing's label. -/
def back (q : KV 4) : KV 4 := vec4 (q 0) (q 1) (q 2) (-q 3)

end

/-! ## Pencils before painting -/

/-- The geometry and calibration, before making any paint decisions.
Also an unwrapped version of the position, to be studied on the slab.
(Arbitrary behavior off the slab, subject to width requirements.) -/
structure Bulb (A : Type) where
  half : Half A
  run : (Fin 4 → A) → Fin 4 → A
  /-- Scale factor near unity in the tile phase. -/
  gain : A

variable [Request] [Design] [Forecast]

/-- Which pencil (before choosing a hemisphere). -/
structure Stick where
  plate : Plate
  cell : Year.Cell

/-- Our choice of pencils (before painting), in raw and zoomed form. -/
class Tube where
  slope : Stick → ℝ
  port : Stick → ℝ
  raw : Print → Ledger ℝ → Stick → Bool → Bulb ℝ
  fire [Zoom] : Hy Print → Ledger K → Stick → Bool → Bulb K

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge
