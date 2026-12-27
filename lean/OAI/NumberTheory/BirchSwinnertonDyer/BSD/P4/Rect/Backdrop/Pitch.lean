module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Ceramic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Tenor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.ProtoLaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.PitchImpl

/-!
# Horizontal trivialization of the arithmetic residue packets

`D.tether`: at a pool free from the footprint, the packet value is
precisely a prototype of simultaneous jets. Support of the isomorphism.
Under change of pool, these identifications are compatible with the
positive row tests; thus we have native rows on the packet (`D.tone`).

The isomorphism actually respects the projections from full jets
(`marker_tether` in PitchKey).
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop
open _root_.CategoryTheory CategoryTheory Limits Log

variable {C : Context} {p : Packet}

/-- Horizontal identification. -/
noncomputable def tether (D : Backdrop C) (Y : Primary) (hp : Here C p.face)
    {P : Pool C} (e : Free P (D.foot p.face)) :
    D.K Y p ≅ (D.stalk p).prototype P Y := by
  exact (D.tetherImpl Y hp e).1

variable (D : Backdrop C) (Y : Primary) (hp : Here C p.face) {P : Pool C}
variable (e : Free P (D.foot p.face))

theorem tether_over :
    (D.tether Y hp e).hom.over (C.inBlockQ (C.halo (D.foot p.face) ∪ P.active)) ∧
    (D.tether Y hp e).inv.over (C.inBlockQ (C.halo (D.foot p.face) ∪ P.active)) := by
  exact (D.tetherImpl Y hp e).2.2


/-- Reading at thickness `j` against a jet covector. -/
@[expose] def tone (l : Nat.Primes) (j : ℕ) (u : Module.Dual ℚ_[l] (Y.dR l)) :
    (D.K Y p).toFinite l ⟶ (D.ground j p).toFinite l :=
  (D.tether Y hp (D.reference_free p)).hom.toFinite l ≫
    (D.stalk p).row (D.reference p) Y l j u

variable {l : Nat.Primes} {j : ℕ} {u : Module.Dual ℚ_[l] (Y.dR l)}

@[reassoc]
theorem tether_row (pos : 0 < j) (hu : Y.Silent l (j-1) u) :
    (D.tether Y hp e).hom.toFinite l ≫ (D.stalk p).row P Y l j u = D.tone Y hp l j u := by
  exact D.tetherImpl_row Y hp e (D.reference_free p) pos hu

theorem tone_zero (l j) : D.tone Y hp l j 0 = 0 := by
  rw [tone, Stem.row_zero, comp_zero]

theorem tone_high (l) (lt : Y.height < j) (u) :
    D.tone Y hp l j u = 0 := by
  rw [tone, Stem.row_high _ _ _ _ lt, comp_zero]

theorem tone_ext {T} {f g : T ⟶ (D.K Y p).toFinite l}
    (h : ∀ k, 0 < k → k ≤ Y.height → ∀ u, Y.Silent l (k-1) u →
      f ≫ D.tone Y hp l k u = g ≫ D.tone Y hp l k u) :
    f = g := by
  rw [← cancel_mono ((Raw.baseChange (C.R.af l)).map (D.tether Y hp (D.reference_free p)).hom)]
  apply (D.fresh hp (D.reference_free p)).row_ext (D.alive hp)
  intro k pos le u hu
  rw [Category.assoc,Category.assoc]
  exact h k pos le u hu


theorem tone_extQ (l : Nat.Primes) {T} {f g : T ⟶ D.K Y p}
    (h : ∀ k, 0 < k → k ≤ Y.height → ∀ u, Y.Silent l (k-1) u →
      f.toFinite l ≫ D.tone Y hp l k u = g.toFinite l ≫ D.tone Y hp l k u) :
    f = g := by
  have := Raw.faithful_baseChange _ (C.R.af_injective l)
  exact (Raw.baseChange (C.R.af l)).map_injective (D.tone_ext Y hp h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop
