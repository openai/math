module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallRecordFamily
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FutureComparison

/-!
# Wall records: statement

See ADn1 and theorem "Smooth wall records". `Runaway.WithRecords` is
the conclusion for a visible collapse, in smooth and high finite regularity modes.
In smooth mode we ask pairwise distinction of physical spacetimes
for all three families; see in particular
`Future.Distinction` (chronology, sparse immersion into any given
spacetime, and arbitrary maximal physical enlargements, retaining
continuum multiplicity over each record).

The extension geometry is in `Extension`; we can use one ambient manifold,
not seeking a maximal domain in these coordinates. All families have the
same marked domain within a mode, and include late parts of the horizon at every regular
cut point (even scar in finite mode). In addition to boundary causality note the averaged inequality.

Jets for prescription are in `Screen` coordinates (conformally flat local
charts; same convention for actual, center, admissibility). Prescription
includes record recovery even from values on any tail
of the auxiliary sequence. We also give a Cantor set
separated by any single point, and an entire Hilbert cube embedded by any
positive-dimensional set inside the strip. Even a set accumulating
inside suffices in smooth mode. All three families have continuity of
stresses as specified, not asserting continuity of
the geometry as a whole.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise

namespace Record

abbrev Cantor := ℕ → Bool

variable {X : Universe}

/-- Common properties of a recording family. -/
structure Family (M : Mode) {L A : Type} [TopologicalSpace L]
    (r : Runaway X) (b : sph 2 → ℝ) (label : L → A) (Y : L → Arm X.M) : Prop where
  extensions : ∀ l, Extension M r b (Y l)
  stresses : Recording M (spanDom r b) (fun l => (Y l).τ)
  uniform : Steady (strip r.d b) (M.k+1) (fun l => (Y l).τ)
  on_compacts : ∀ U ⊆ strip r.d b, IsCompact U →
    ∀ n, M.Allows n → Steady U n (fun l => (Y l).τ)
  distinction : M.smooth → Future.Distinction (-3) (fun l => (Y l).physical) label

/-- Conclusions on one common strip. -/
structure Supports (M : Mode) (r : Runaway X) (b : sph 2 → ℝ) : Prop where
  atlas : HasAtlas
  taper : Taper M r b
  covered : Covered (strip r.d b)
  thick : Thick (strip r.d b)
  prescription {ι : Type} (s : ι → Sample) : Requests M r.d b s →
    ∃ (R : Range s) (Y : R.Label → Arm X.M),
      Family M r b Prod.fst Y ∧ Prescribes r.scar r.d b R (fun l => (Y l).τ)
  continuum : ∃ Y : Cantor → Arm X.M, Family M r b (fun _ => ()) Y ∧
    EveryPoint (strip r.d b) (fun l => (Y l).τ)
  cube : ∃ Y : Hilbert → Arm X.M, Family M r b (fun _ => ()) Y ∧
    Encodes M (strip r.d b) (fun l => (Y l).τ)

end Record

/-- Both modes are available on the same example, not asking the same strips. -/
structure Runaway.WithRecords {X : Universe} (r : Runaway X) (k : ℕ) : Prop where
  smooth : ∃ b, Record.Supports ⟨true, k⟩ r b
  finite : ∃ b, Record.Supports ⟨false, k⟩ r b

class Record.Theorem : Prop where
  records {X : Universe} {r : Runaway X} {k : ℕ} :
    X.MG → r.IsCollapse (Record.price k) →
      (∀ q : cyl, (q.1 : ℝ) ∈ Icc 0 Real.pi → q ∈ X.dom) →
      r.WithRecords k

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
