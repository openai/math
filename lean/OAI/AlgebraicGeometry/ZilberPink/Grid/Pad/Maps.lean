module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pad.Scale

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.PadCalculus
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard ValuedLattice
variable [M : World] [Arith M] [BandRules M]
variable {k : ★ ℝ} {a : ★ Arena} {t : Temp} {b : PadCalculus k a t}

open Matrix
variable {I J : Type} [FrameIx I] [FrameIx J]

section
variable [Finite I] [Finite J]

open Classical in
/-- Arrow along a complex matrix. -/
def Maps (f : Matrix J I (★ ℂ)) (X : b.Orb I) (Y : b.Orb J) : Prop :=
  play (fromBlocks 1 0 f 1) (tensor X Y) ≤ tensor X Y

theorem maps_def [d : DecidableEq I] [e : DecidableEq J]
    (f : Matrix J I (★ ℂ)) (X : b.Orb I) (Y : b.Orb J) :
    Maps f X Y ↔ play (fromBlocks 1 0 f 1) (tensor X Y) ≤ tensor X Y := by
  unfold Maps
  congr! 7

end

section
variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {p : Matrix I I (★ ℂ)} {q : Matrix J J (★ ℂ)} {f g : Matrix J I (★ ℂ)}

omit [FrameIx I] [FrameIx J] [BandRules M] in
lemma shear_det_ne (f : Matrix J I (★ ℂ)) :
    (fromBlocks 1 0 f 1).det ≠ 0 := by rw [det_fromBlocks_zero₁₂]; simp

theorem maps_frame (hp : p.det ≠ 0) (hq : q.det ≠ 0) (e : g * p = q * f)
    (X : b.Orb I) (Y : b.Orb J) :
    Maps f X Y ↔ Maps g (play p X) (play q Y) := by
  have d : (fromBlocks p 0 0 q).det ≠ 0 := by
    rw [det_fromBlocks_zero₁₂]; exact mul_ne_zero hp hq
  have h : fromBlocks 1 0 g 1 * fromBlocks p 0 0 q = fromBlocks p 0 0 q * fromBlocks 1 0 f 1 := by
    simp [fromBlocks_multiply,e]
  rw [maps_def,maps_def, ← play_tensor hp hq, ← play_mul (shear_det_ne g) d,h,
    play_mul d (shear_det_ne f), play_le_play d]

end

local notation "φ" => algebraMap (★ ℤ) (★ ℂ)

variable [Finite I] [Finite J]

theorem maps_integral (f : Matrix J I (★ ℤ)) (X : b.Orb I) (Y : b.Orb J) :
    Maps (f.map φ) X Y ↔ ∀ K : Band, Arr (K.zMap f) (band K X) (band K Y) := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  have e : (fromBlocks 1 0 f 1 : Matrix (I ⊕ J) (I ⊕ J) (★ ℤ)).map φ = fromBlocks 1 0 (f.map φ) 1 := by
    ext (i|i) (j|j) <;> simp [Matrix.one_apply]
  have d : IsUnit (fromBlocks 1 0 f 1).det := by rw [det_fromBlocks_zero₁₂]; simp
  rw [maps_def, ← e, le_iff]
  refine forall_congr' fun K => ?_
  rw [band_integral K d, band_tensor,push_le]
  rw [pair_arr, K.zMap_inl _, K.zMap_inr _,arr_pair, arr_pair,
    K.fst_zMap _, K.fst_zMap _, K.snd_zMap _, K.snd_zMap _]
  change (Arr (K.zMap (1 : Matrix I I (★ ℤ))) _ _ ∧ Arr (K.zMap f) _ _) ∧
    (Arr (K.zMap (0 : Matrix I J (★ ℤ))) _ _ ∧ Arr (K.zMap (1 : Matrix J J (★ ℤ))) _ _) ↔ _
  simp [Band.zMap_one]

variable {f : Matrix J I (★ ℤ)} {X : b.Orb I} {Y : b.Orb J}

theorem Maps.band_z {f : Matrix J I (★ ℤ)} (h : Maps (f.map φ) X Y) (K : Band) :
    Arr (K.zMap f) (band K X) (band K Y) := (maps_integral ..).mp h K

open Filter in
theorem maps_integral_of_frequently
    (p : ∃ᶠ K : Band in atTop, Arr (K.zMap f) (band K X) (band K Y)) :
    Maps (f.map φ) X Y := by
  rw [maps_integral]
  intro J
  obtain ⟨K,h,e⟩ := (p.and_eventually (eventually_ge_atTop J)).exists
  rw [← restrict_band e, ← restrict_band e Y]
  exact (Band.twines_zMap f).arr J h

@[simp] theorem maps_zero (X : b.Orb I) (Y : b.Orb J) : Maps 0 X Y := by
  have e : (0 : Matrix J I (★ ℤ)).map φ = 0 := by ext; simp
  rw [← e,maps_integral]; simp

@[simp] theorem maps_one [DecidableEq I] (X Y : b.Orb I) : Maps 1 X Y ↔ X ≤ Y := by
  have e : (1 : Matrix I I (★ ℤ)).map φ = 1 := by ext; simp [one_apply]
  rw [← e,maps_integral,le_iff]
  simp [Band.zMap_one]

end OAI.AlgebraicGeometry.ZilberPink.Grid.PadCalculus
