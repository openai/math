module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Fixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Degree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Schur
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalAV
import OAI.NumberTheory.BirchSwinnertonDyer.BaseChange

/-!
Degree-one letter input via the special fibre over residue fields.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Abelian
open BSD BSD.Common Polynomial
open scoped ComplexConjugate

private lemma uniform_one {q : ℕ} (hq : 1 < q) {Λ : Multiset ℂ}
    (hm : ∀ σ : ℂ →+* ℂ, Λ.map σ = Λ)
    (hw : ∀ z ∈ Λ, IsIntegral ℤ z ∧ (‖z‖ = 1 ∨ ‖z‖ = Real.sqrt q)) :
    Weights q 1 Λ := by
  have hq' : (1 : ℝ) < Real.sqrt q := Real.lt_sqrt_of_sq_lt (by simpa using hq)
  have sq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt (by positivity)
  have mem (z) (hz : z ∈ Λ) (σ : ℂ →+* ℂ) : σ z ∈ Λ :=
    hm σ ▸ Multiset.mem_map.mpr ⟨_,hz,rfl⟩
  intro z hz
  have abs (σ : ℂ →+* ℂ) : ‖σ z‖ = ‖z‖ := by
    have hc : (conj z) ∈ Λ := mem z hz Complex.conjAe.toRingHom
    have e : σ z * σ (conj z) = (‖z‖ : ℂ) ^ 2 := by
      rw [← map_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rcases (hw z hz).2 with h|h
      · simp [h]
      rw [h, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
      simp
    have a := congrArg norm e
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)] at a
    rcases (hw _ (mem z hz σ)).2 with h|h <;>
      rcases (hw z hz).2 with k|k <;> rw [h,k] at a ⊢
    all_goals
      rcases (hw _ (mem _ hc σ)).2 with l|l <;> rw [l] at a <;> nlinarith only [hq',a]
  refine ⟨(hw z hz).1, ?_⟩
  rcases (hw z hz).2 with h|h
  · exact ⟨0, Nat.zero_le _, fun σ => by simp [abs,h]⟩
  · exact ⟨1, le_rfl, fun σ => by simp [abs,h,Real.sqrt_eq_rpow]⟩

private lemma factor_weights {q : ℕ} (hq : 1 < q)
    (P : ℚ[X]) (hw : ∀ z : ℂ, aeval z P = 0 →
      (‖z‖ = (Real.sqrt q)⁻¹ ∨ ‖z‖ = (q : ℝ)⁻¹) ∧ IsIntegral ℤ ((q:ℂ)*z)) :
    let Λ := ((P.map (algebraMap ℚ ℂ)).roots).map ((q : ℂ) * ·)
    Weights q 1 Λ ∧ ∀ σ : ℂ →+* ℂ, Λ.map σ = Λ := by
  intro Λ
  have hm (σ : ℂ →+* ℂ) : Λ.map σ = Λ := by
    have e : (P.map (algebraMap ℚ ℂ)).roots.map σ = (P.map (algebraMap ℚ ℂ)).roots := by
      rw [← (IsAlgClosed.splits _).roots_map, map_map, Subsingleton.elim (σ.comp _) (algebraMap ℚ ℂ)]
    unfold Λ
    rw [Multiset.map_map, show σ ∘ ((q:ℂ) * ·) = _ from ?_, ← Multiset.map_map, e]
    ext; simp
  refine ⟨uniform_one hq hm ?_, hm⟩
  intro _ hv
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hv
  have e := isRoot_of_mem_roots hz
  rw [IsRoot, eval_map] at e
  obtain ⟨h,hz'⟩ := hw z e
  refine ⟨hz', ?_⟩
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q from by omega)
  rw [norm_mul, Complex.norm_natCast]
  rcases h with h|h <;> rw [h]
  · exact Or.inr ((mul_inv_eq_iff_eq_mul₀ (by positivity)).mpr
      (Real.mul_self_sqrt hq'.le).symm)
  · exact Or.inl (mul_inv_cancel₀ hq'.ne')

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

abbrev localTate (A : AV F) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] : Rho (GalAbs F) :=
  Rho.of (A.ρVC ℓ)

abbrev qsize (F : Type) [NontriviallyNormedField F] [LocalFld F] := Nat.card (LocalRes F)

lemma qsize_gt (F : Type) [NontriviallyNormedField F] [LocalFld F] : 1 < qsize F :=
  Finite.one_lt_card

private lemma base_inertia (A : AV F) :
    ∃ Λ, Weights (qsize F) 1 Λ ∧ (∀ σ : ℂ →+* ℂ, Λ.map σ = Λ) ∧
      ∀ (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ], (ℓ.val : LocalRes F) ≠ 0 →
        ((fixed (localInertia F) (localTate A ℓ)).roots (localFrob F)⁻¹).map
          ((qsize F : ℂ) * ·) = Λ := by
  obtain ⟨P,d,h,-⟩ := A.special.neutral.exists_finiteFactor
  obtain ⟨hw,hm⟩ := factor_weights (qsize_gt F) P (fun _ => h.weight)
  refine ⟨_, hw, hm, ?_⟩
  intro ℓ _ hℓ
  have : NeZero (ℓ.val : LocalRes F) := ⟨hℓ⟩
  let r := A.neutralRealization ℓ
  let g := liftN (localInertia F) ((localFrob F)⁻¹)
  have ht : inertiaCharpoly (A.ρV ℓ) (localInertia F) g =
      (A.special.neutral.ffGeo ℓ).charpoly := by
    let e := LinearEquiv.ofInjective r.map r.injective ≪≫ₗ LinearEquiv.ofEq _ _ r.range_eq
    symm
    refine charpoly_eq_intertwine e ?_
    exact fun x => Subtype.ext (r.geo x)
  change (inertiaCharpoly ((A.ρV ℓ).baseChange ℂ) (localInertia F) g).roots.map _ = _
  rw [charpoly_inertiaRep_baseChange, ht, h.charpoly, map_map,
    Subsingleton.elim ((algebraMap ℚ_[ℓ] ℂ).comp _) (algebraMap ℚ ℂ)]

lemma letter_inertia (A : AV F) {j : ℕ} (hj : 0 < j)
    (J : Subgroup (GalAbs F)) [J.Normal] (hc : IsClosed (J : Set (GalAbs F)))
    (hs : J ≤ localInertia F) (hi : J.relIndex (localInertia F) ≠ 0)
    (w : GalAbs F) (hw : localDegreeMap F w = (ZHat.gen ^ j)⁻¹) :
    ∃ Λ, Weights (qsize F ^ j) 1 Λ ∧ (∀ σ : ℂ →+* ℂ, Λ.map σ = Λ) ∧
      ∀ (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ], (ℓ.val : LocalRes F) ≠ 0 →
        ((fixed J (localTate A ℓ)).roots w).map
          (((qsize F ^ j : ℕ) : ℂ) * ·) = Λ := by
  obtain ⟨E,_,_,_,i,hJ,fd,diff⟩ := realize_degree hj J hc hs hi w hw
  have e : qsize F ^ j = qsize E := by rw [← fd]; exact (card_localRes_eq_pow F E).symm
  rw [e]
  let B := A.bc (algebraMap F E)
  obtain ⟨Λ,hw',hm,h⟩ := base_inertia B
  refine ⟨Λ,hw',hm,?_⟩
  intro ℓ _ hℓ
  let f := (GalAbs.restrict i).toMonoidHom
  have iso : ((localTate A ℓ).pull f).Iso (localTate B ℓ) := ⟨A.resVpC ℓ i⟩
  change w⁻¹ * f _ ∈ J at diff
  rw [roots_fixed_mul J _ diff, ← Rho.roots_pull,
    ← (fixed_pull J _ _ f hJ).roots_eq, (fixed_iso _ iso).roots_eq]
  exact h ℓ (AV.LocalAVImpl.residue_ne ℓ hℓ E).out

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur
