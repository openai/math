module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SignAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.IsSpectrum.ModeEuler
import OAI.NumberTheory.Langlands.Dirichlet.Dirichlet
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.UDual.Schur
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The trivial and sign modes
-/

set_option autoImplicit false

open MeasureTheory Filter Complex

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

variable {G : Type*} [Group G] [TopologicalSpace G]

lemma sign_dichotomy (α : G →* ℂ) (ha : ∀ g, α g = 1 ∨ α g = -1) (ρ : UDual G)
    (hρ : ∀ g, α g = 1 → ρ.ρ g = 1) :
    (∀ g, ρ.char g = 1) ∨ (∀ g, ρ.char g = α g) := by
  have he (g h : G) (e : α g = α h) : ρ.ρ g = ρ.ρ h := by
    have hh := hρ (g*h⁻¹) (by rw [map_mul, e, ← map_mul, mul_inv_cancel, map_one])
    simpa [← map_mul] using congrArg (· * ρ.ρ h) hh
  have hs (g) : ∃ c : ℂ, ρ.ρ g = c • 1 :=
    ρ.scalar_of_commute _ fun h ↦ by
      rw [← map_mul, ← map_mul]
      exact he _ _ (by rw [map_mul,map_mul,mul_comm])
  have hd : ρ.dim = 1 := by
    by_contra h
    have hp := ρ.dim_pos
    let i : Fin ρ.dim := ⟨0,hp⟩
    let j : Fin ρ.dim := ⟨1,by omega⟩
    have hij : i ≠ j := by simp [i,j]
    obtain ⟨c,hc⟩ := ρ.scalar_of_commute (Matrix.single i j 1) (fun g ↦ by
      obtain ⟨d,hd⟩ := hs g
      simp [hd])
    have := Matrix.ext_iff.mpr hc i j
    simp [hij] at this
  by_cases ht : ∀ g, ρ.ρ g = 1
  · left
    intro g
    change Matrix.trace (ρ.ρ g) = _
    simp [ht,hd]
  right
  push Not at ht
  obtain ⟨g,hg⟩ := ht
  have hg' := (ha g).resolve_left (fun h ↦ hg (hρ _ h))
  obtain ⟨c,hc⟩ := hs g
  have hh := hρ (g*g) (by simp [hg'])
  rw [map_mul,hc] at hh
  have := congrArg Matrix.trace hh
  have e : c^2 = (1:ℂ)^2 := by simpa [sq,hd] using this
  have hn : c = -1 := (sq_eq_sq_iff_eq_or_eq_neg.mp e).resolve_left
    (fun h ↦ hg (by rw [hc,h,one_smul]))
  intro k
  change Matrix.trace (ρ.ρ k) = _
  rcases ha k with h|h
  · simp [hρ _ h,h,hd]
  rw [he k g (h.trans hg'.symm), hc]
  simp [hn,h,hd]

public lemma char_one_of_trivial (ρ : UDual G) (hρ : ∀ g, ρ.ρ g = 1) :
    ∀ g, ρ.char g = 1 :=
  (sign_dichotomy 1 (fun _ ↦ Or.inl rfl) ρ (fun g _ ↦ hρ g)).elim id id

public section

section
variable {F : Type*} [Field F] [CharZero F] {z : F} (hz : IsPrimitiveRoot z 3)

/-- Sign character of the action on the cube roots of unity. -/
noncomputable def signOfRoot (hz : IsPrimitiveRoot z 3) : Gal(F/ℚ) →* ℂ :=
  chi3.toMonoidHom.comp ((Units.coeHom _).comp (hz.autToPow ℚ))

private lemma trichotomy_units :
    ∀ a : (ZMod 3)ˣ, (a : ZMod 3) = 1 ∨ (a : ZMod 3) = -1 := by
  have : ∀ b : ZMod 3, b ≠ 0 → b = 1 ∨ b = -1 := by decide
  exact fun a ↦ this _ a.ne_zero

lemma signOfRoot_values (g : Gal(F/ℚ)) :
    signOfRoot hz g = 1 ∨ signOfRoot hz g = -1 := by
  let a := hz.autToPow ℚ g
  change chi3 a = 1 ∨ chi3 a = -1
  rcases trichotomy_units a with e|e
  · simp [e]
  · right; rw [e]; exact chi3_odd

lemma signOfRoot_frob {g : Gal(F/ℚ)} {p : ℕ} (hg : g z = z ^ p) :
    signOfRoot hz g = chi3 p := by
  let a := hz.autToPow ℚ g
  rw [← hz.autToPow_spec ℚ g] at hg
  have e : (a : ZMod 3).val = (p : ZMod 3).val := by
    refine hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (hg.trans ?_)
    rw [ZMod.val_natCast, hz.eq_orderOf, pow_mod_orderOf]
  change chi3 a = _
  rw [ZMod.val_injective _ e]

lemma signOfRoot_dichotomy (φ : G →* Gal(F/ℚ)) (ρ : UDual G)
    (hρ : ∀ g, φ g z = z → ρ.ρ g = 1) :
    (∀ g, ρ.char g = 1) ∨ (∀ g, ρ.char g = signOfRoot hz (φ g)) := by
  refine sign_dichotomy ((signOfRoot hz).comp φ) (fun _ ↦ signOfRoot_values ..) ρ ?_
  intro g hg
  apply hρ g
  let a := hz.autToPow ℚ (φ g)
  have e : (a : ZMod 3) = 1 := (trichotomy_units _).resolve_right (fun h ↦ by
    change chi3 a = 1 at hg
    rw [h, show chi3 (-1) = -1 from chi3_odd] at hg
    norm_num at hg)
  rw [← hz.autToPow_spec ℚ (φ g)]
  change z ^ (a : ZMod 3).val = z
  rw [e]
  exact pow_one z

end

end

variable [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  [EulerData.ResidueTheory] [Explicit.Uniqueness]

public lemma dirichlet_zero {S} {h} (hs : IsSpectrum S h) (ρ : UDual G)
    {t} (ht : t ∈ (modeMeasure S h ρ).support)
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hp : χ.IsPrimitive)
    {T : Set Nat.Primes} (hT : Summable (fun p : T ↦ primeWeight (p,1)))
    (first : ∀ᶠ p in cofinite, p ∉ S → p ∉ T → ∀ᵐ g ∂h p, ρ.char g = χ p.val) :
    χ.completedLFunction (1/2 + I*t) = 0 := by
  obtain ⟨_,_,he⟩ := Dirichlet.fe hp
  have hz : (Dirichlet.data χ).completed (1/2 + I*t) = 0 := by
    by_contra hn
    refine (hs.mode_order_pos (Dirichlet.continuation hp) he (Dirichlet.tempered χ)
      hT ?_ ht).ne' ((MerUnits.ord_eq_zero_iff ..).mpr hn)
    filter_upwards [first] with p h₁ hs' hT'
    have := hs.prob p
    rw [integral_congr_ae (g := fun _ ↦ χ p.val) (h₁ hs' hT'), integral_const]
    have e (u : FinPlace ℚ) (n) : primeBelow (u,n) = (u.p,n) :=
      Prod.ext rfl (Subtype.ext (by simp [primeBelow]; rfl))
    have h : powersOver ℚ (p,1) = {(FinPlace.ratEquiv.symm p,1)} := by
      ext ⟨_,_⟩
      simp [e, Equiv.eq_symm_apply]
    simp [EulerData.explicit, rationalCoeffs,h,EulerData.coeff, Dirichlet.data]
  rw [Dirichlet.completed hp] at hz
  · exact (mul_eq_zero.mp hz).resolve_left
      (by rw [cpow_def_of_ne_zero (by exact_mod_cast NeZero.ne N)]; exact exp_ne_zero _)
  all_goals intro e; have := congrArg re e; norm_num at this

public lemma zeta_zero {S} {h} (hs : IsSpectrum S h) (ρ : UDual G)
    {t} (ht : t ∈ (modeMeasure S h ρ).support) (hχ : ∀ g, ρ.char g = 1) :
    completedRiemannZeta (1/2 + I*t) = 0 := by
  let χ : DirichletCharacter ℂ 1 := 1
  rw [← DirichletCharacter.completedLFunction_modOne_eq (χ := χ)]
  refine dirichlet_zero (T := ∅) hs ρ ht DirichletCharacter.conductor_one
    (hasSum_fintype _).summable (.of_forall fun p _ _ ↦ .of_forall fun g ↦ ?_)
  rw [hχ, show (p.val : ZMod 1) = 1 from Subsingleton.elim .., map_one]

public theorem SignAPI.of_theories : SignAPI where
  zeros {G} _ _ _ _ _ {S h} hs {φ} hf ρ hρ {t} ht := by
    obtain ⟨T,hT,hf⟩ := hf
    obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgClosure ℚ) 3
    have hker (g) (e : φ g z = z) : ρ.ρ g = 1 := by
      refine hρ g (fun w hw ↦ ?_)
      obtain ⟨i,_,rfl⟩ := hz.eq_pow_of_pow_eq_one hw
      rw [map_pow,e]
    rcases signOfRoot_dichotomy hz φ ρ hker with hχ|hχ
    · exact .inl (zeta_zero hs ρ ht hχ)
    right
    refine dirichlet_zero hs ρ ht chi3_primitive hT ?_
    filter_upwards [hf] with p hp h₁ h₂
    filter_upwards [hp h₁ h₂] with g hg
    rw [hχ]
    exact signOfRoot_frob hz (hg z hz.pow_eq_one)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
