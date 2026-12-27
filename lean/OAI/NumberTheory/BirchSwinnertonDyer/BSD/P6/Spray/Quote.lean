module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Runway
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Euler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pipe
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Job.Fellow.Coda


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

open Common Common.EC Patch Esis.Param
open Nat (Primes)

variable {E : EC ℚ} {p : Primes} {t : Style} {B M D c d : ℕ}
  {R : Type} [CommRing R]

open Brand in
open scoped PowerSeries.WithPiTopology in
lemma turns_wind (M : ℕ) [NeZero M] (τ : Branch p) : Turns p M (wind τ) := by
  refine ⟨continuous_wind τ, fun g h _ => ?_⟩
  rw [wind_apply, gal_apply, h, map_one, Units.val_one]

/-- Cocycles produced by the job: actual finite sums of the underlying
flyers (which themselves are specified by their cohomology classes). -/
noncomputable def Job.Permits [NeZero B] [NeZero D]
    [TopologicalSpace R] [Algebra ℤ_[p] R]
    (j : Job E p t B M D c d) (P : Pin E)
    (χ : Γ →* R) (z : Γ → E.cofShape → R) : Prop := by
  exact j.Fellow P χ z

variable [NeZero B] [NeZero D] [TopologicalSpace R] [Algebra ℤ_[p] R]
  {j : Job E p t B M D c d} {P : Pin E} {C : Comb E}
  {χ : Γ →* R} {z : Γ → E.cofShape → R}

lemma Job.Permits.continuous (hz : j.Permits P χ z) : Continuous z := by
  exact Job.Fellow.continuous hz

lemma Job.Permits.law (hz : j.Permits P χ z) : Law (E.gear p χ) z := by
  exact Job.Fellow.law hz

lemma Job.Permits.map (hz : j.Permits P χ z)
    {A : Type} [CommRing A] [TopologicalSpace A] [Algebra ℤ_[p] A]
    {ψ : Γ →* A} (f : R →ₐ[ℤ_[p]] A)
    (hc : Continuous f) (h : ∀ g, f (χ g) = ψ g) :
    j.Permits P ψ (rinse f z) := by
  exact Job.Fellow.map hz f hc h

variable [NeZero M]

/-- Critical interpolation *with* transport, under the proviso that in
the square style there is a tame prime in the omission set. -/
theorem Job.Permits.fife (hz : j.Permits C.toPin χ z)
    (ht : Turns p M χ) (he : χ qbarConj = ↑C.e)
    (hm : t.Square → ∃ q : Primes, q ≠ p ∧ q.val ∣ M)
    {w : Warp p} {f : R →+* ℂ} (hf : Test p χ w f) :
    ∃ x : ℂ, E.Pass C.y w (fun g => f (χ g)) (rinse f z) (E.readingPeriod C.y * x) ∧
      ∀ (σ : ℂ ≃+* ℂ) (g : Γ), (∀ a, σ (qbarComplex a) = qbarComplex (g a)) →
        E.readingPeriod C.y * σ x = (σ (f (χ g)))⁻¹ *
          (σ (f (four C B t c d χ)) *
            E.twS (omitAt M) (fun q => σ (f (χ (ratPlace q).arithFrob)))) := by
  exact Job.Fellow.fife hz ht he hm hf

theorem Job.Permits.verse_of (hz : j.Permits C.toPin χ z)
    (ht : Turns p M χ) (he : χ qbarConj = ↑C.e)
    (hm : t.Square → ∃ q : Primes, q ≠ p ∧ q.val ∣ M) :
    E.Verse C.y p χ (omitAt M) (four C B t c d χ) z := by
  intro w f hf
  obtain ⟨x,hx,h⟩ := hz.fife ht he hm hf
  specialize h (.refl _) 1 (fun _ => rfl)
  simp only [RingEquiv.refl_apply, map_one, inv_one, one_mul] at h
  rwa [h] at hx

variable [IsTopologicalRing R] [CompactSpace R] [T2Space R] [IsLinearTopology R R]

/-- Existence. -/
theorem Job.permits (j : Job E p t B M D c d) (P : Pin E) (ht : Turns p M χ) :
    ∃ z, j.Permits P χ z := by
  exact j.fellow P ht

/-- Euler relation at a fresh prime. -/
theorem Job.Permits.euler (hz : j.Permits P χ z)
    {M' D' : ℕ} [NeZero D'] {j' : Job E p t B M' D' c d}
    {z' : Γ → E.cofShape → R} (hz' : j'.Permits P χ z')
    (ht : Turns p M χ) (ℓ : Primes) (hl : ¬ ℓ.val ∣ D) (hm : M' = M * ℓ.val) :
    ∃ a : ℕ, 0 < a ∧ Coin (E.gear p χ) ((a:R) • z') ((a:R) • E.token p χ ℓ • z) := by
  exact Job.Fellow.euler hz hz' ht ℓ hl hm

/-- Critical interpolation. In the remaining case insert and remove
a fresh Euler factor. Its evaluation need only be nonzero (also no need
to specialize the character to be trivial on that prime). -/
theorem Job.Permits.verse (hz : j.Permits C.toPin χ z)
    (ht : Turns p M χ) (he : χ qbarConj = ↑C.e) :
    E.Verse C.y p χ (omitAt M) (four C B t c d χ) z := by
  by_cases hm : t.Square → ∃ q : Primes, q ≠ p ∧ q.val ∣ M
  · exact hz.verse_of ht he hm
  obtain ⟨ℓ,hℓ,j'⟩ := j.extra
  have : NeZero ℓ.val := ⟨ℓ.prop.ne_zero⟩
  have hp := mem_omitAt.mpr j.dv
  have hl : ℓ ∉ omitAt M := fun h => hℓ ((mem_omitAt.mp h).trans j.yard.right)
  have hn : ℓ ≠ p := fun e => hl (e ▸ hp)
  have ht' := ht.weaken (dvd_mul_right _ ℓ.val)
  obtain ⟨z',hz'⟩ := j'.permits C.toPin ht'
  have hv := hz'.verse_of ht' he (fun _ => ⟨ℓ,hn,dvd_mul_left ..⟩)
  rw [omitAt_mul, omitAt_prime, Finset.union_singleton] at hv
  obtain ⟨a,ha,h⟩ := hz.euler hz' ht ℓ hℓ rfl
  apply Verse.uninsert hp hl
  exact ((hv.smul (a:R)).coin ht.continuous h).unsmul
    (fun _ f _ => by rw [map_natCast]; exact_mod_cast ha.ne')

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray
