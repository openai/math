module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor.Align

/-!
# Cell charge

Bounds on the braced call of a cell in modification. A lower endpoint
chosen by optimization supplies a bound on the sub-object side; an upper
endpoint supplies a bound on the quotient side.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open OAI.NumberTheory.HeckeWeil.AR

variable {L : Type*} [ValLat L] {d : Deg L ℝ}
  {K δ s t : ℝ} {A x y z : L}

private theorem gain (h : x ≤ y) :
    len (y ⊓ A ⊔ x) - len x = len (y ⊓ A) - len (x ⊓ A) := by
  have e := len_val (y ⊓ A) x
  rw [inf_comm _ x, ← inf_assoc, inf_eq_left.mpr h] at e
  linarith only [e]

theorem Pinned.sub [IsModularLattice L] (hp : Pinned d (2*K-δ) s A x)
    (hs : s ≤ K) (ht : K ≤ t)
    (hxy : x ≤ y) (hyz : y ≤ z) (hy : d.Reg y) :
    d.deg y - d.deg x - t * (len y - len x)
      + (t + K - δ) * (len (y ⊓ ((A ⊓ z) ⊔ x)) - len x) ≤ 0 := by
  have e : len (y ⊓ ((A ⊓ z) ⊔ x)) - len x = len (y ⊓ A) - len (x ⊓ A) := by
    rw [← inf_sup_assoc_of_le _ hxy, inf_comm A z, ← inf_assoc, inf_eq_left.mpr hyz]
    exact gain hxy
  have h := hp.le hy
  rw [← e] at h
  have hle : y ⊓ ((A ⊓ z) ⊔ x) ≤ y := inf_le_left
  linarith only [h, mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (len_mono hle)),
    mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr (len_mono hxy))]

theorem Pinned.quot (hp : Pinned d (2*K-δ) s A z)
    (hs : K - δ ≤ s) (ht : K ≤ t)
    (hxy : x ≤ y) (hyz : y ≤ z) (hy : d.Reg y) :
    d.deg y - d.deg z - t * (len z - len y)
      + (t + K - δ) * (len z - len (y ⊔ ((A ⊓ z) ⊔ x))) ≤ 0 := by
  rw [sup_comm _ x, ← sup_assoc, sup_eq_left.mpr hxy, inf_comm A z,
    sup_comm, sub_eq_iff_eq_add.mp (gain hyz)]
  have hle : y ⊓ A ≤ z ⊓ A := inf_le_inf hyz le_rfl
  linarith only [hp.le hy,
    mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (len_mono hle)),
    mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr (len_mono hyz))]

end OAI.NumberTheory.BSD.RADCOM.C11.Moment
