module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Span
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Charge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Literal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CanvasCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Linear.Pivot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic

/-!
# Global counts and linear ranks

The rank of a bounded matrix action is between its linear rank fraction
times the width at source and the analogous quantity at target.
This also gives an exact negligibility criterion at positive source width.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2


open _root_.CategoryTheory CategoryTheory Limits SharedCat CountCat Module Filter Topology
namespace Count

variable {σ : Scale} {c d : Coords σ} {F : Level} {p q : Pole} {I : Index}

/-- Cost upper bound from the dimension occupied by differences. -/
theorem cost_le_dimVol (U : Spaces c Qbar)
    (hp : p.Valid F) {x : Lists I c} (hx : BB σ F p x)
    (h : ∀ᶠ r in pairs σ I, delta x r ∈ U r.n) :
    cost σ x ≤ ENNReal.ofReal
      (dimVol σ (fun n => finrank Qbar (U n)) * F.degree * p.width⁺) := by
  classical
  let := (AbsoluteValue.trivial : AbsoluteValue Qbar ℝ).toNormedField
  let J : Index := {
    val n := Fin (finrank Qbar (U n))
  }
  have ht := tendsto_dimVol_finrank U
  have ht' : Tendsto (fun n => (σ.k n : ℝ) * J.card n / σ.s n) σ.f
      (𝓝 (dimVol σ (fun n => finrank Qbar (U n)))) := by
    simpa [Index.card, J] using ht
  let d : Coords σ := ⟨J, Index.fits_of_tendsto ht'⟩
  let P (n) := Linear.pivot (U n)
  let y : Lists I d := fun n i j => x n i ((P n).key j)
  have hy : BB σ F p y :=
    Bound.reindex hx (fun n (ij : I n × d n) => (ij.1, (P n).key ij.2))

  apply le_trans (b := cost σ y)
  · apply cost_le_of_pairs
    filter_upwards [h] with r hr e
    have e' : delta x r ∘ (P r.n).key = 0 :=
      show delta y r = 0 from sub_eq_zero.mpr e
    have hh : delta x r = 0 := by
      rw [← (P _).cols_mulVec_pick _ hr, e', Matrix.mulVec_zero]
    exact sub_eq_zero.mp hh
  · have hvol := d.volume_eq ht'
    rw [← charge_roomRead hp hy, ← hvol, ← len_room, ← weight_eq]
    exact charge_le_weight _

theorem dimVol_finrank_nonneg {K : Type} [Field K] (U : Spaces c K) :
    0 ≤ dimVol σ (fun n => finrank K (U n)) :=
  ge_of_tendsto' (tendsto_dimVol_finrank U)
    (fun n => by have := σ.s_pos n; positivity)

theorem tendsto_dimVol_rank {K : Type} [Field K] (M : Mat c d K) :
    Tendsto (fun n => (σ.k n : ℝ) * (M n).rank / σ.s n) σ.f
      (𝓝 (dimVol σ (fun n => (M n).rank))) :=
  tendsto_dimVol_finrank (c := d) (fun n => (M n).mulVecLin.range)

theorem dimVol_finrank_ker {K : Type} [Field K] (M : Mat c d K) :
    dimVol σ (fun n => finrank K (M n).mulVecLin.ker) =
      c.volume - dimVol σ (fun n => (M n).rank) := by
  rw [eq_sub_iff_add_eq, add_comm]
  apply tendsto_nhds_unique ((tendsto_dimVol_rank M).add
    (tendsto_dimVol_finrank (c := c) (fun n => (M n).mulVecLin.ker)))
  apply c.tendsto.congr
  intro n
  rw [← add_div, ← mul_add, ← Nat.cast_add, Matrix.rank,
    LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi]
  rfl

variable {M : Mat c d}

theorem rk_roomMap_le (hp : p.Valid F) (hq : q.Valid F)
    (hM : MatBound σ F (q-p) M) :
    rk (roomMap c d F p q M) ≤ dimVol σ (fun n => (M n).rank) * F.degree * q.width⁺ := by
  let U : Spaces d Qbar := fun n => (M n).mulVecLin.range
  have hnn : 0 ≤ dimVol σ (fun n => (M n).rank) := dimVol_finrank_nonneg U
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← size_imageSubobject]
  obtain ⟨I,y,hy,he⟩ := exists_charge (imageSubobject (roomMap c d F p q M))
  obtain ⟨x,rfl⟩ := in_image.mp hy
  obtain ⟨x,hx,rfl⟩ := roomRead_surj hp x
  rw [← he, roomMap_read hp hq hM hx, charge_roomRead hq (hM.run hx)]
  exact cost_le_dimVol U hq (hM.run hx) (Eventually.of_forall fun r =>
    ⟨delta x r, (delta_run M x r).symm⟩)

theorem le_rk_roomMap (hp : p.Valid F) (hq : q.Valid F)
    (hM : MatBound σ F (q-p) M) :
    dimVol σ (fun n => (M n).rank) * F.degree * p.width⁺ ≤ rk (roomMap c d F p q M) := by
  let U : Spaces c Qbar := fun n => (M n).mulVecLin.ker
  have := dimVol_finrank_nonneg U
  have h : size (kernelSubobject (roomMap c d F p q M)) ≤
      dimVol σ (fun n => finrank Qbar (U n)) * F.degree * p.width⁺ := by
    obtain ⟨I,x,hx,he⟩ := exists_charge (kernelSubobject (roomMap c d F p q M))
    obtain ⟨x,hx',rfl⟩ := roomRead_surj hp x
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← he, charge_roomRead hp hx']
    exact cost_le_dimVol U hp hx' ((in_kernel_roomMap hp hq hM hx').mp hx)
  rw [dimVol_finrank_ker M, sub_mul, sub_mul, ← len_room,
    ← size_kernel_add_rk (roomMap c d F p q M), add_sub_assoc] at h
  exact sub_nonneg.mp (nonneg_of_le_add_right h)

theorem roomMap_eq_zero (hp : p.Valid F) (hq : q.Valid F) (hM : MatBound σ F (q-p) M) :
    roomMap c d F p q M = 0 ↔ p.width ≤ 0 ∨ dimVol σ (fun n => (M n).rank) = 0 := by
  rw [← rk_eq_zero]
  constructor
  · intro hz
    rcases le_or_gt p.width 0 with h | h
    · exact Or.inl h
    right
    have hnn : 0 ≤ dimVol σ (fun n => (M n).rank) :=
      dimVol_finrank_nonneg (c := d) (fun n => (M n).mulVecLin.range)
    by_contra hh
    have hle := (le_rk_roomMap hp hq hM).trans hz.le
    rw [posPart_of_nonneg h.le] at hle
    have := F.degree_pos
    exact (not_lt.mpr hle) (mul_pos (mul_pos (lt_of_le_of_ne hnn (Ne.symm hh))
      (by positivity)) h)
  · intro h
    apply le_antisymm _ (rk_nonneg _)
    rcases h with h | h
    · exact (rk_le_len_source _).trans (by rw [len_room,posPart_of_nonpos h,mul_zero])
    · exact (rk_roomMap_le hp hq hM).trans (by simp [h])

theorem mono_roomMap (hp : p.Valid F) (hq : q.Valid F) (hM : MatBound σ F (q-p) M)
    (hi : ∀ᶠ n in σ.f, Function.Injective (M n).mulVec) :
    Mono (roomMap c d F p q M) := by
  apply mono_of_len_le_rk
  have h : dimVol σ (fun n => (M n).rank) = c.volume := by
    apply tendsto_nhds_unique (tendsto_dimVol_rank M)
    apply c.tendsto.congr'
    filter_upwards [hi] with n hn
    have he := (M n).mulVecLin.finrank_range_add_finrank_ker
    rw [LinearMap.ker_eq_bot.mpr hn, finrank_bot, add_zero, Module.finrank_pi] at he
    rw [Matrix.rank,he]
    rfl
  rw [len_room, ← h]
  exact le_rk_roomMap hp hq hM

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count
