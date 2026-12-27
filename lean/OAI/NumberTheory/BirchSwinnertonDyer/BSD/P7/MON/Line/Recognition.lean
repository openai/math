module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Hecke
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Growth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Rank.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Split
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Descent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.API

/-!
# Recognition as avatars
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line

open Filter Topology
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K] [Places K]

open CFT

variable {ℓ : Primes} [Algebra ℚ_[ℓ] ℂ]
  {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F]
  {h : F →ₐ[ℚ_[ℓ]] ℂ} {A : Ide K →* Fˣ} {θ : GalAbs K →* ℂ}

lemma Packet.recognize [LocalFld F] (pa : Packet h θ A) (L : Labels K h)
    (ht : Thin θ) (hh : Height θ) (hc : Collision θ) :
    ∃ Y : Hecke K, Y.Sounds L A 1 := by
  obtain ⟨r, d⟩ := table_algebra (K := K) (ℓ := ℓ)
  have : IsUltrametricDist (Table K ℓ) :=
    .isUltrametricDist_of_forall_norm_add_le_max_norm fun x y =>
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun w =>
        (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (norm_le_pi_norm x w)
          (norm_le_pi_norm y w))
  obtain ⟨b, hb, he⟩ := (pa.testing L ht hh).dependent (continuous_rows _ pa.cont)
    (by rw [Fintype.card_option, card_tag])
  let n := -(2 * b none)
  have hg : Germ L A (b ∘ some) n := by
    filter_upwards [he] with x hx
    rw [Fintype.prod_option, rows, MonoidHom.pow_apply] at hx
    rw [L.mark_apply, show n = _ from rfl, zpow_neg, zpow_mul, zpow_ofNat]
    exact inv_eq_of_mul_eq_one_right hx
  have hne : ¬ (b ∘ some = 0 ∧ n = 0) := by
    rintro ⟨hs, hn⟩
    apply hb
    funext i
    cases i with
    | none => simpa [n] using hn
    | some σ => exact congrFun hs σ
  obtain ⟨b', hg'⟩ := pa.integral_germ ht hc hg hne
  obtain ⟨Y, _, hy⟩ := pa.sound ht hg'
  exact ⟨Y, hy⟩

/-- An avatar realizes Y via arithmetic reciprocity and division by
the algebraic factor at ℓ. -/
def Hecke.Avatar (Y : Hecke K) (ℓ : Primes) [Algebra ℚ_[ℓ] ℂ] (θ : GalAbs K →* ℂ) : Prop :=
  ∃ (F : Type) (_ : NontriviallyNormedField F) (_ : LocalFld F)
      (_ : NormedAlgebra ℚ_[ℓ] F) (_ : FiniteDimensional ℚ_[ℓ] F)
      (h : F →ₐ[ℚ_[ℓ]] ℂ) (L : Labels K h)
      (a : GalAbs K →* Fˣ) (A : Ide K →* Fˣ),
    (∀ x, h (a x) = θ x) ∧ Continuous a ∧
    Base A ∧ Linked a A ∧ Y.Sounds L A 1

lemma Hecke.Avatar.weak {Y : Hecke K} (h : Y.Avatar ℓ θ) : Weak ℓ θ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, ha, ca, _⟩ := h
  exact (lift_weak_iff _ _ ha).mpr ca

lemma Hecke.Avatar.echo {Y : Hecke K} (h : Y.Avatar ℓ θ) : Y.Echo ℓ θ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, ha, _, hb, hl, hy⟩ := h
  exact (hb.packet hl ha).echo hy

theorem recognition (hw : Weak ℓ θ) (ht : Thin θ) (hh : Height θ) (hc : Collision θ) :
    ∃ Y : Hecke K, Y.Avatar ℓ θ := by
  obtain ⟨F, i, l, r, d, h, a, hs, ha, ca⟩ := hw.descend (center K)
  obtain ⟨L⟩ := Labels.nonempty hs
  obtain ⟨A, cA, hp, lk⟩ := exists_idele a ca
  have hb : Base A := ⟨cA, hp⟩
  obtain ⟨Y, hy⟩ := (hb.packet lk ha).recognize L ht hh hc
  exact ⟨Y, F, i, l, r, d, h, L, a, A, ha, ca, hb, lk, hy⟩

theorem Hecke.avatar_exists (Y : Hecke K) (ℓ : Primes) [Algebra ℚ_[ℓ] ℂ] :
    ∃ θ, Y.Avatar ℓ θ := by
  obtain ⟨F, i, l, r, d, h, L, A, hb, hy⟩ := Y.realize ℓ
  obtain ⟨a, ca, lk⟩ := exists_gal A hb.cont hb.principal
  exact ⟨(h.toRingHom.toMonoidHom.comp (Units.coeHom _)).comp a,
    F, i, l, r, d, h, L, a, A, fun _ => rfl, ca, hb, lk, hy⟩

theorem companionImpl (ℓ : Primes) [Algebra ℚ_[ℓ] ℂ] {θ : GalAbs K →* ℂ}
    (hw : Weak ℓ θ) (ht : Thin θ) (hh : Height θ) (hc : Collision θ)
    (ℓ' : Primes) [Algebra ℚ_[ℓ'] ℂ] :
    ∃ (θ' : GalAbs K →* ℂ) (E : IntermediateField ℚ ℂ),
      Weak ℓ' θ' ∧ Thin θ' ∧ FiniteDimensional ℚ E ∧
        ∀ v : FPlace K, v.p ≠ ℓ → v.p ≠ ℓ' →
          (v.inertia ≤ θ.ker ↔ v.inertia ≤ θ'.ker) ∧
          (v.inertia ≤ θ.ker →
            θ v.arithFrob = θ' v.arithFrob ∧ θ v.arithFrob ∈ E) := by
  obtain ⟨Y, hy⟩ := recognition hw ht hh hc
  obtain ⟨θ', hy'⟩ := Y.avatar_exists ℓ'
  obtain ⟨ht', E, d, he⟩ := echo_match ht hy.echo hy'.echo
  exact ⟨θ', E, hy'.weak, ht', d, he⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line
