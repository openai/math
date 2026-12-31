module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Palace.Mooring
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Carousel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Orb.Folio
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Crystal

/-!
# Ferry

Credentials for the first leg of comparison: from a temperature solution module to
raw adiabatic solutions.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Palace

open Crown Studio Function CX

variable {K : Type} [Group K] [TopologicalSpace K]

section
variable [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  {I : Scale.Batch} {R : Type} [Ring R] {F : Fabric R (HD I K)}
  {S : Finset (Place ℚ)} {J : Type} {spin : F.Spin}

/-- Read stamp at depth d on finite pins, e on infinity. -/
def stamp (x : ℕ) (d e : ℝ) :
    Carousel.seat S J spin x →ₗ[R] J → (F.slot ∅ (Arc.float S x d e)).H 1 :=
  LinearMap.pi fun j ↦ (F.up ∅ (Arc.port_le_float ..)).H 1 ∘ₗ
    LinearMap.proj j ∘ₗ LinearMap.proj 6 ∘ₗ (Carousel.seat ..).subtype

lemma stamp_apply (x : ℕ) (d e : ℝ) (u : Carousel.seat S J spin x) j :
    stamp x d e u j = (F.up ∅ (Arc.port_le_float ..)).H 1 (u.val 6 j) := rfl

end

variable [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J]
  {A : Aura K} {h : A.Sound R} {S : Finset (Place ℚ)} {l : LieQuotient K}
  {X : Type} [AddCommGroup X] [Module A.Z.R X]

/--
The link:

* Solution iso to observed;
* vis-à-vis the adiabatic equations, the vertex projections respect
  individual tie incidences;
* moreover an exact kernel law on the fixed prefix truncations
  of those projections.

No claim of iso to *raw* solutions.
-/
structure Floats (a : Axes A.b) (f : Orb h l S) (v : Rotor K p J)
    (m : Mooring A.Z (Seam K) X)
    (seat : ∀ x, m.cabin x →ₗ[A.Z.R] Carousel.seat S J f.spin x)
    (listen : X →ₗ[A.Z.R] f.Folio a v) : Prop where
  localizes : ∀ z x, (seat x (m.tag x z)).val = (listen z).val x
  iso : Bijective ((f.gaze a v).showing ∘ₗ listen)
  ties : ∀ x ∈ a.J, ∀ y ∈ a.J, x ≠ y → ∀ e, Postcard e →
    (∀ z, m.tie x y e (m.tag x z) (m.tag y z)) ∧
    (∀ u w, m.tie x y e u w →
      REC.Ride S (f.fleet.roll v) 0 y x (turn e) (seat y w).val (seat x u).val)
  preview : ∀ x ∈ a.J, ∀ d, 1 ≤ d →
    Surjective (m.through x d) ∧
    A.Z.Stone (m.box x d) ∧
    A.Z.length (m.box x d) =
      ENNReal.ofReal ((Fintype.card J : ℝ) * 2 * (S.card * d.val - 1)) ∧
    (stamp x d d ∘ₗ seat x).ker = (m.through x d).ker

/-- A floating link as above. -/
def Ferry (a : Axes A.b) (f : Orb h l S) (v : Rotor K p J)
    (m : Mooring A.Z (Seam K) X) : Prop :=
  ∃ seat listen, Floats a f v m seat listen

end OAI.NumberTheory.Langlands.BlochKato.TP.Palace
