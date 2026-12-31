module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Stave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkSnap

/-!
# Symmetry criterion for pens

Suppose we're comparing two solutions of the effective exterior
equations; e.g., we might want symmetry under a spacetime motion, or
exact matching on a region common to two constructions with cropped
apertures elsewhere. We use orthogonal affine motions `Iso`, optionally
coupled with complex conjugation (`Map`); `StaveMatch` is the local
criterion on ruling geometry.

Here we give vocabulary for **further** criteria on the pen inputs:

* The reference metric transforms tensorially (`NomMatch`).
* The optical cutoff is unchanged and the reciprocal speed
  matches with appropriate scale and sign (`GlassMatch`).
* The programs agree on sample sets. In particular,
  for programs using whole-ruling sampling in slope coordinates:
  either use *full* geometric pairing for remote slope samples
  (and match the programs there), or have zero programs on sample
  sets on both sides. See `InkMatch`.
* A coin matching rule for series bookkeeping (`StampMatch`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open DSL Stave
open scoped Matrix

variable [Zoom]

/-- Comparing nominal metrics. -/
def NomMatch (i : Iso) (U : Set K4) (f g : K4 → RM) : Prop :=
  ∀ ⦃x⦄, x ∈ U → g (i.pos x) = i.m * f x * i.mᵀ

/-- Comparing optics on a set of phases. The phase-space action uses a
(possibly trivial) dilation in momentum. In case `flip`, we're exchanging
wings; the tile speed changes sign. -/
structure GlassMatch (φ : Map) (Y : Set (K4 × K4)) (c : K) (flip : Bool)
    (s t : Pen.Glass K) : Prop where
  χH {z} : z ∈ Y → t.χH (φ.lift c z) = s.χH z
  χT {z} : z ∈ Y → t.χT (φ.lift c z) = s.χT z
  ih (e) {z} : z ∈ Y → c * t.ih (xor e flip) (φ.lift c z) = s.ih e z
  it {z} : z ∈ Y → c * t.it (φ.lift c z) = Wing.sign flip * s.it z

/-- Comparing programs at sample positions. See `StaveMatch` for `flip`
and `full`. Uses offset set of `s` throughout; in applications the two
offset sets agree. -/
structure InkMatch (φ : Map) (U : Set K4) (pitch : ℝ) (flip full : Bool)
    (s t : Stave K) (m : Pen.Staff) (f g : Pen.Ink K KC) : Prop where
  solo (l : m.Lane) (e b) {z x} : m.solo l = true →
    z ∈ offsets s → x ∈ Centers (offsets s) U (s.wing e) →
      g l (xor e flip) (xor b φ.star) (z, φ.iso.pos x) = φ.scalar (f l e b (z, x))
  txn (l : m.Lane) (e b) {z x} : full = true → m.solo l = false →
    z ∈ offsets s → x ∈ Samples pitch (offsets s) U (s.wing e) →
      g l (xor e flip) (xor b φ.star) (z, φ.iso.pos x) = φ.scalar (f l e b (z, x))
  left (l : m.Lane) (e b) {z x} : full = false → m.solo l = false →
    z ∈ offsets s → x ∈ Samples pitch (offsets s) U (s.wing e) →
      f l e b (z, x) = 0
  right (l : m.Lane) (e b) {z x} : full = false → m.solo l = false →
    z ∈ offsets s → x ∈ Samples pitch (offsets s) (φ.iso.symm.pos ⁻¹' U) (t.wing e) →
      g l e b (z, x) = 0

/-- Stamp correspondence: reindex series variables according to a
permutation, flipping signs on coin labels under complex conjugation. -/
def StampMatch {σ : Type} (φ : Map) (π : σ ≃ σ) {n : ℕ}
    (f g : Pen.Coin n → σ) : Prop :=
  ∀ k, g (bif φ.star then k.flip else k) = π (f k)

/-- Comparing amplitudes. -/
def DrumMatch (φ : Map) (flip : Bool) (f g : Pen.Drum KC) : Prop :=
  ∀ l e j b, g l (xor e flip) j (xor b φ.star) = φ.scalar (f l e j b)

/-- Comparing light data at a matched pair of points. -/
structure LightPair (i : Iso) (f g : DSL.Chart K) (a b : Coord K) : Prop where
  light : g.light b = f.light a
  pos : g.pos b = i.pos (f.pos a)
  vel : difZ g.pos b (0, 1) = i.m *ᵥ difZ f.pos a (0, 1)

/-- Comparing wherever the chart is bright. This can be useful as
part of verifying `GlassMatch` for devices built from geometry:
the optical cutoff can extend beyond the flash region. -/
structure LightMatch (i : Iso) (U : Set K4) (f g : DSL.Chart K) : Prop where
  left {a} : f.pos a ∈ U → Bright (f.light a) → ∃ b, LightPair i f g a b
  right {b} : i.symm.pos (g.pos b) ∈ U → Bright (g.light b) → ∃ a, LightPair i f g a b

/-! ### Helpers -/

theorem LightPair.refl (f : DSL.Chart K) (a) : LightPair .ident f f a a := by
  constructor
  · rfl
  · rw [Iso.pos_ident]
  · rw [Iso.m_ident, Matrix.one_mulVec]

theorem LightMatch.refl (U) (f : DSL.Chart K) : LightMatch .ident U f f where
  left _ _ := ⟨_, .refl ..⟩
  right _ _ := ⟨_, .refl ..⟩

theorem NomMatch.ident {U} {f g : K4 → RM} (h : Set.EqOn g f U) :
    NomMatch .ident U f g := by
  intro _ hx
  simpa using h hx

theorem NomMatch.refl (U) (f : K4 → RM) : NomMatch .ident U f f := .ident fun _ _ => rfl

theorem GlassMatch.refl {φ} (hi : φ.iso = Iso.ident) (Y) (g : Pen.Glass K) :
    GlassMatch φ Y 1 false g g := by
  constructor <;> simp [Map.lift, hi, Wing.sign]

theorem DrumMatch.refl (d : Pen.Drum KC) : DrumMatch .ident false d d := by simp [DrumMatch]

theorem StampMatch.refl {σ : Type} {n} (f : Pen.Coin n → σ) :
    StampMatch .ident (Equiv.refl _) f f := by simp [StampMatch]

variable {φ : Map} {U : Set K4} {pitch : ℝ} {flip : Bool} {s t : Stave K} {m : Pen.Staff}

theorem InkMatch.global {f g : Pen.Ink K KC}
    (h : ∀ (l : m.Lane) e b z x,
      g l (xor e flip) (xor b φ.star) (z, φ.iso.pos x) = φ.scalar (f l e b (z, x))) :
    InkMatch φ U pitch flip true s t m f g where
  solo _ _ _ _ _ _ _ _ := h ..
  txn _ _ _ _ _ _ _ _ _ := h ..
  left _ _ _ _ _ hh := by contradiction
  right _ _ _ _ _ hh := by contradiction

theorem InkMatch.self (f : Pen.Ink K KC) :
    InkMatch .ident U pitch false true s t m f f := .global (by simp)

theorem InkMatch.zero (full : Bool) :
    InkMatch φ U pitch flip full s t m 0 0 where
  solo _ _ _ _ _ _ _ _ := (map_zero φ.scalar).symm
  txn _ _ _ _ _ _ _ _ _ := (map_zero φ.scalar).symm
  left _ _ _ _ _ _ _ _ _ := rfl
  right _ _ _ _ _ _ _ _ _ := rfl

theorem NomMatch.mono {i f g U'} (h : NomMatch i U f g) (hu : U' ⊆ U) :
    NomMatch i U' f g := fun _ hx => h (hu hx)

theorem LightMatch.mono {i f g U'} (h : LightMatch i U f g) (hu : U' ⊆ U) :
    LightMatch i U' f g where
  left hx := h.left (hu hx)
  right hx := h.right (hu hx)

theorem GlassMatch.mono {Y c f g Y'} (h : GlassMatch φ Y c flip f g) (hy : Y' ⊆ Y) :
    GlassMatch φ Y' c flip f g where
  χH hz := h.χH (hy hz)
  χT hz := h.χT (hy hz)
  ih e _ hz := h.ih e (hy hz)
  it hz := h.it (hy hz)

theorem GlassMatch.empty (φ : Map) (c : K) (flip : Bool) (f g : Pen.Glass K) :
    GlassMatch φ ∅ c flip f g := by constructor <;> simp

private theorem samples_subset {zs f U'} (hu : U' ⊆ U) :
    Samples pitch zs U' f ⊆ Samples pitch zs U f := by
  rintro x ⟨a, z, hz, ha, hx, h⟩
  exact ⟨a, z, hz, ha, hu hx, h⟩

theorem InkMatch.mono {full f g U'} (h : InkMatch φ U pitch flip full s t m f g) (hu : U' ⊆ U) :
    InkMatch φ U' pitch flip full s t m f g where
  solo l e b _ _ hs hz hx := by
    apply h.solo l e b hs hz
    rcases hx with ⟨a, z, hz, ha, hx, e⟩
    exact ⟨a, z, hz, ha, hu hx, e⟩
  txn l e b _ _ hf hs hz hx := h.txn l e b hf hs hz (samples_subset hu hx)
  left l e b _ _ hf hs hz hx := h.left l e b hf hs hz (samples_subset hu hx)
  right l e b _ _ hf hs hz hx := h.right l e b hf hs hz (samples_subset (Set.preimage_mono hu) hx)

theorem InkMatch.of_solo {f g : Pen.Ink K KC}
    (solo : ∀ (l : m.Lane) e b z x, m.solo l = true → z ∈ offsets s →
      x ∈ Centers (offsets s) U (s.wing e) →
      g l (xor e flip) (xor b φ.star) (z, φ.iso.pos x) = φ.scalar (f l e b (z, x)))
    (left : ∀ l, m.solo l = false → f l = 0)
    (right : ∀ l, m.solo l = false → g l = 0) :
    InkMatch φ U pitch flip false s t m f g where
  solo := solo
  txn _ _ _ _ _ h := by contradiction
  left l e b _ _ _ h _ _ := by rw [left l h]; rfl
  right l e b _ _ _ h _ _ := by rw [right l h]; rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate
