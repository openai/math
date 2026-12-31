module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Euchre
import OAI.ArithmeticGeometry.Langlands.CycloRes
import OAI.NumberTheory.Langlands.CycloFrob

/-!
# Admissibility of the tests at sufficiently large S
-/

public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ArithmeticGeometry.Langlands

open CMP BKF Filter Matrix

variable {p : ℕ} [Fact p.Prime]

namespace BKF.Kit.Wing

open Local

variable {I : Type} [Fintype I] [DecidableEq I]
    {K : Kit p I} {W : K.Wing}

theorem Sound.cocycle_mul' (h : W.Sound) (g k) :
    W.cocycle (g*k) = K.ρ g * W.cocycle k + W.cocycle g := by
  rw [cocycle, map_mul, h.ρ, h.ρ, fromBlocks_multiply]
  simp

theorem Sound.cocycle_continuous' (h : W.Sound) : Continuous W.cocycle :=
  continuous_matrix fun _ _ => h.upper.continuous.matrix_elem _ _

theorem ink_good (h : W.Sound) {ρ : AbsGal ℚ → Matrix I I ℤ_[p]}
    (hc : Continuous ρ) (h1 : ρ 1 = 1) (hm : ∀ g k, ρ (g*k) = ρ g * ρ k)
    (hr : ∀ g, ρ ((base p).galMap g) = K.ρ g)
    {S : Finset VPlace}
    (ur : ∀ v : FinPlace ℚ, v.toPlace ∉ S →
      ∀ τ ∈ AbsGal.inertia v.Comp, ρ (v.loc.galMap τ) = 1) :
    (W.ink ρ).Good S (pSpot p) := by
  apply Ink.Good.mk' (W.ink ρ) hc h1 hm ur
  · have c := h.cocycle_continuous'.comp (continuous_speaker p).inv
    exact (c.comp continuous_snd).sub (c.comp continuous_fst)
  · intro g k σ
    simp only [ink]
    have hh : (pSpot p).toPlace.loc.galMap σ =
        (base p).galMap (pGal _ p (resChar_rat p) σ) :=
      (base_galMap_pGal p (resChar_rat p) σ).symm
    rw [hh, speaker_mul, speaker_mul,
      _root_.mul_inv_rev, _root_.mul_inv_rev, h.cocycle_mul', h.cocycle_mul',
      add_sub_add_right_eq_sub,
      ← map_inv ((base p).galMap), hr, Matrix.mul_sub]
  · intro g k l
    simp only [ink]
    abel

end BKF.Kit.Wing

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {D I d : Type} [Fintype D] [Fintype I] [DecidableEq D] [DecidableEq I] [Fintype d]

theorem Cargo.Legal.eventually_good {c : Cargo K p D I d} (h : c.Legal) :
    ∀ᶠ S in atTop, c.ink.Good S (pSpot p) := by
  classical
  filter_upwards [eventually_ge_atTop
    (c.bad.image fun q => (Wind.place q).toPlace)] with S hS
  refine Kit.Wing.ink_good h.wing h.sound.P_continuous h.sound.P_one
    h.sound.P_mul h.restriction (fun v hv => ?_)
  obtain ⟨q,rfl⟩ := FinPlace.ratEquiv.symm.surjective v
  exact h.unram q (fun bad => hv (hS (Finset.mem_image.mpr ⟨q,bad,rfl⟩)))

lemma chassis_continuous (p : ℕ) [Fact p.Prime] : Continuous (chassis p) :=
  (Rotor.sound_tate (K := AbsGal ℚ) 1).P_continuous

universe u in
theorem Toy.Good.legal {t : Toy p} (h : t.Good.{u}) : t.Legal.{u} where
  toGood := h
  restriction g := by rw [h.tate.ρ, chassis_apply, cyclo_galMap]

set_option backward.isDefEq.respectTransparency.types false in
theorem Toy.Legal.eventually_good {t : Toy p} (h : t.Legal) :
    ∀ᶠ S in atTop, t.ink.Good S (pSpot p) := by
  filter_upwards [eventually_ge_atTop ({(pSpot p).toPlace} : Finset VPlace)] with S hS
  refine Kit.Wing.ink_good h.wing (chassis_continuous p) (map_one _) (map_mul _)
    h.restriction (fun v hv σ hσ => ?_)
  have ne : (resChar v.Comp).val ≠ p := by
    rw [FinPlace.resChar_comp]
    intro e
    have : v = pSpot p := FinPlace.p_injective (Subtype.ext (by simpa [pSpot] using e))
    exact hv (hS (by simp [this]))
  have e : (cyclo v.Comp p σ : ℤ_[p]) = 1 := Subtype.ext (cycloQ_inertia ne hσ)
  rw [chassis_apply, cyclo_galMap, e, one_smul]

end OAI.NumberTheory.Langlands.BlochKato.TP
