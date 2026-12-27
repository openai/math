module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Spreads.Artin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Descent.Descent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Spreads.Fibre
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Rational.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.ColourLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Complex

/-!
# Compatible systems for smooth proper cohomology
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSDSpec.Moon

namespace Spreads

open Abelian Trace

variable {k : Type} [Field k] {X Y U : Scheme.{0}}
  {η : Spec (.of k) ⟶ U} {f : X ⟶ Spec (.of k)} {g : Y ⟶ U}
  {V : Rho (Galois k)} {w : ℕ} {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {Λ : Factors U}

lemma prime_after (n : ℕ) : ∃ p : Nat.Primes, n < p.val := by
  obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes (n+1)
  exact ⟨⟨p, hp⟩, h⟩

lemma frob (k : Type) [Field k] [Finite k] : ∃! σ : Galois k, GeometricFrob σ := by
  let := Fintype.ofFinite k
  let τ := FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)
  have h : GeometricFrob (τ⁻¹) := by
    intro x
    rw [inv_inv, Nat.card_eq_fintype_card]
    rfl
  exact ⟨_, h, fun σ u =>
    inv_injective (AlgEquiv.ext fun x => (u x).trans (h x).symm)⟩

lemma finite [Finite k] (f : X ⟶ Spec (.of k)) [Smooth f] [IsProper f] (w : ℕ) :
    (∃! Λ, Spectrum f w Λ) ∧
    (∀ Λ, Spectrum f w Λ → PureAt ⊥ (Nat.card k) w Λ) := by
  obtain ⟨Λ, s, pure⟩ := BSD.Moon.Rational.spectrum f w
  have u : ∀ Λ', Spectrum f w Λ' → Λ' = Λ := by
    intro Λ' s'
    obtain ⟨p, h⟩ := prime_after (ringChar k)
    let := BSD.Common.padicComplex p
    obtain ⟨V, c⟩ := (cohom f w (ℓ := p) h.ne).1
    obtain ⟨σ, hσ⟩ := (frob k).exists
    exact (s' p h.ne V c σ hσ).symm.trans (s p h.ne V c σ hσ)
  exact ⟨⟨Λ, s, u⟩, fun Λ' s' => (u Λ' s').symm ▸ pure⟩

open BSD.Moon

private def residue (x : CP U) : Spec (.of (U.residueField x)) ⟶ U :=
  U.fromSpecResidueField x

lemma compatible_at (m : Model η) (s : Spread f η g) (h : Fibers g w Λ)
    (c : Computes f w ℓ V) (x : CP U) (r : ringChar (U.residueField x) ≠ ℓ.val) :
    Unram η V x ∧ fiber η V x = Λ x ∧
    ∀ σ, Lift η x x.q σ →
      ∀ W, Computes (K := U.residueField x) (g.fiberToSpecResidueField x) w ℓ W →
        ∀ ϕ, GeometricFrob ϕ → Conjugate V σ W ϕ := by
  have := m.ft
  have := m.ft.loc
  have := m.ft.qc
  have := m.countable
  obtain ⟨_, _, pb⟩ := s
  let T := (spec ℤ).over (specZIsTerminal.from U)
  have cmp (W) (cw : Computes (K := U.residueField x) (g.fiberToSpecResidueField x) w ℓ W) :
      Unram η V x ∧ ∀ σ, Lift η x x.q σ → ∀ ϕ, GeometricFrob ϕ → Conjugate V σ W ϕ := by
    have u := agree (T := T) m.toNormalGeneric pb (Pulls.pb g (residue x)) r c cw
    unfold Agree at u
    have e : residue x default = x := U.fromSpecResidueField_apply x _
    erw [e] at u
    exact u
  obtain ⟨W, cw⟩ := (cohom (pullback.snd g (residue x)) w (ℓ := ℓ) r).1
  refine ⟨(cmp W cw).1, ?_, fun σ l W cw => (cmp W cw).2 σ l⟩
  obtain ⟨ϕ, hf⟩ := (frob (U.residueField x)).exists
  exact (conjugate_roots ((cmp W cw).2 _ (Classical.epsilon_spec (m.exists_lift x)) ϕ hf)).trans
    (h x ℓ r W cw ϕ hf)

lemma realizes (m : Model η) (s : Spread f η g) (h : Fibers g w Λ)
    (c : Computes f w ℓ V) (r : ringChar k ≠ ℓ.val) : Realizes η ℓ V Λ := by
  have := m.countable
  have := m.integral
  refine ⟨?_, invert U ℓ, (invert U ℓ).isOpen.dense
    ⟨_, (mem_invert_spec ℓ η default).mpr r⟩, fun x hx => ?_⟩
  · obtain ⟨_, _, pb⟩ := s
    have := pb.smooth
    have := pb.proper
    exact ((cohom f w r).2 V c).2.char
  · obtain ⟨a, b, -⟩ := compatible_at m s h c x ((mem_invert ℓ (x : U)).mp hx)
    exact ⟨a, b⟩

lemma rank (m : Model η) [Smooth g] [IsProper g] (h : Fibers g w Λ)
    (p : Nat.Primes) (r : ringChar k ≠ p.val) :
    ∃ n, ∀ x : CP U, ringChar (U.residueField x) ≠ p.val → (Λ x).card = n := by
  let := BSD.Common.padicComplex p
  have := m.countable
  obtain ⟨V, c⟩ := (cohom (pullback.snd g η) w (ℓ := p) r).1
  refine ⟨V.dim, fun x hx => ?_⟩
  rw [← (compatible_at m ⟨inferInstance, inferInstance, Pulls.pb g η⟩ h c x hx).2.1]
  exact Rho.card_roots ..

lemma fibers (m : Model η) (g : Y ⟶ U) [Smooth g] [IsProper g] (w : ℕ) :
    (∃! Λ, Fibers g w Λ) ∧ (∀ Λ, Fibers g w Λ → Good Λ w) := by
  have := m.ft
  have f (x : CP U) := finite (pullback.snd g (residue x)) w
  constructor
  · choose Λ h using fun x => (f x).1.exists
    exact ⟨Λ, h, fun Λ' h' => funext fun x => (f x).1.unique (h' x) (h x)⟩
  · intro Λ h
    -- Two auxiliary primes suffice to bound all ranks.
    obtain ⟨p, hp⟩ := prime_after (ringChar k)
    obtain ⟨q, hq⟩ := prime_after p.val
    obtain ⟨n, hn⟩ := rank m h p hp.ne
    obtain ⟨n', hn'⟩ := rank m h q (hp.trans hq).ne
    refine good (fun x => (f x).2 _ (h x)) (max n n') fun x => ?_
    by_cases e : ringChar (U.residueField x) = p.val
    · rw [hn' x (e.symm ▸ hq.ne)]
      exact le_max_right ..
    · rw [hn x e]
      exact le_max_left ..

theorem onModel (m : Model η) : OnModel η where
  countable := m.countable
  finite := have := m.ft; fun _ => inferInstance
  spread _ f _ _ := Descent.exists_spread m f
  fibers _ g _ _ := fibers m g
  compatible _ _ _ _ s _ _ h _ _ r _ c := ⟨realizes m s h c r, compatible_at m s h c⟩
  artin _ := artin_open m
  twisting _ a u _ := ⟨fun _ => twisted_good m a, fun _ _ _ => twisted_realizes a u,
    fun _ x v e => twisted_local v e (u x)⟩
  matching _ _ m' _ _ _ _ _ _ _ _ := matching m m'

theorem result : SpreadGoal where
  coeff ℓ := ⟨BSD.Common.padicComplex ℓ⟩
  cohomology _ _ _ _ f _ _ w _ _ := cohom f w
  finite_field k _ _ := ⟨frob k, fun _ f _ _ => finite f⟩
  exists_model _ _ := Models.exists_model
  model _ _ _ _ := onModel

end Spreads

end BSDSpec.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
