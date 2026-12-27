module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Partition
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Chebotarev
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius

/-!
# Using Chebotarev

Pass from Frobenius distribution in finite Galois extensions to density
for the chosen Frobenius lifts (and use continuity of the cyclotomic character).
For the API layered on top of this see `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Density`.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Density

open GalAbs Filter Topology

private theorem fq {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (i : L →ₐ[ℚ] AlgebraicClosure ℚ) (g : Gal(L/ℚ)) :
    ∃ᶠ q : Nat.Primes in cofinite, ∃ u, quotient i (u * (ratPlace q).arithFrob * u⁻¹) = g := by
  intro h
  let := Places.canonical L
  have hev := FPlace.eventually_inertia_le (quotient_openKer i)
  obtain ⟨w, hw, h1, h2⟩ := ((P1.frequently_frobOver_eq g).and_eventually
    (FPlace.tendsto_p.eventually (h.and hev))).exists
  obtain ⟨j, hj⟩ := (ratPlace w.p).exists_over w.below_rat
  obtain ⟨τ,hτ,he⟩ := (ratPlace w.p).exists_frobOver_lift j
  rw [quotient_ker_eq i j] at h2
  have ht : quotient j τ = 1 := h2 hτ
  rw [hj, hw, map_mul, ht, one_mul] at he
  obtain ⟨σ,hσ⟩ := quotient_conj j i
  obtain ⟨u,rfl⟩ := quotient_surjective i σ
  apply h1
  exact ⟨u, by rw [map_mul, map_mul, map_inv, ← hσ, he]⟩

theorem frequent {g : GalAbs ℚ} {P : GalAbs ℚ → Prop} (h : ∀ᶠ x in 𝓝 g, P x) :
    ∃ᶠ q : Nat.Primes in cofinite, ∃ u, P (u * (ratPlace q).arithFrob * u⁻¹) := by
  have ht : Tendsto (g * ·) (𝓝 1) (𝓝 g) := by
    simpa using (continuous_id.const_mul g).tendsto (1 : GalAbs ℚ)
  obtain ⟨L,hL⟩ := exists_quotient_ker_subset (ht.eventually h)
  let : NumberField L := NumberField.of_module_finite ℚ _
  let : IsGalois ℚ L := L.isGalois
  apply (fq L.val (quotient L.val g)).mono
  rintro q ⟨u,hu⟩
  use u
  rw [← mul_inv_cancel_left g (u * _ * _)]
  apply hL
  change quotient L.val _ = 1
  rw [map_mul, map_inv, inv_mul_eq_one]
  exact hu.symm

open Common

private theorem cyc_near (n : ℕ) [NeZero n] (g : GalAbs ℚ) :
    ∀ᶠ x in 𝓝 g, cycMod ℚ n x = cycMod ℚ n g := by
  have ht : Tendsto (g⁻¹ * ·) (𝓝 g) (𝓝 1) := by
    simpa using (continuous_id.const_mul g⁻¹).tendsto g
  filter_upwards [ht ((cycMod_open_ker ℚ n).mem_nhds
    (cycMod ℚ n).ker.one_mem)] with x hx
  change cycMod ℚ n (g⁻¹ * x) = 1 at hx
  rwa [map_mul, map_inv, inv_mul_eq_one, eq_comm] at hx

theorem frequent_mod (n : ℕ) [NeZero n] {g : GalAbs ℚ} {P : GalAbs ℚ → Prop} (h : ∀ᶠ x in 𝓝 g, P x) :
    ∃ᶠ q : Nat.Primes in cofinite, (q.val : ZMod n) = cycMod ℚ n g ∧ ∃ u, P (u * (ratPlace q).arithFrob * u⁻¹) := by
  have ev : ∀ᶠ q : Nat.Primes in cofinite, n < q.val :=
    Subtype.val_injective.tendsto_cofinite.eventually
      (by simpa [Nat.cofinite_eq_atTop] using eventually_gt_atTop n)
  apply ((frequent (h.and (cyc_near n g))).and_eventually ev).mono
  rintro q ⟨⟨u,hp,hc⟩,hq⟩
  refine ⟨?_, u, hp⟩
  rw [← hc, map_mul, map_mul, map_inv, mul_comm _ (cycMod _ _ ((ratPlace q).arithFrob)),
    mul_inv_cancel_right]
  exact (cycMod_arithFrob (ratPlace q) (Nat.not_dvd_of_pos_of_lt (NeZero.pos n) hq)).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Density
