module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.NF
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Spectrum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.SpreadPulls
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.NF.Trait
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.SpreadTheorem
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Computes.Change
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Soft
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Mult
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Artin
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Centered

/-!
# Proof of the number-field result

Get factors at good places by specialization. Descend to a countable
subfield of each completion in order to apply cohomological results.

Then apply the pole theorem to the dual representation, using these
factors and (for twists) roots on inertia invariants.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.NF

namespace Proof

open CategoryTheory AlgebraicGeometry Filter IsLocalRing
open Abelian Trace BSD

variable {K : Type} [Field K] [NumberField K] [Places K]
  {X Y Z : Scheme.{0}} {w : ℕ}
  {f : X ⟶ Spec (.of K)} [Smooth f] [IsProper f]
  {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {V : Rho (Galois K)}

/-! ### Smooth proper models -/

open NumberField Limits

lemma cofinite_reduction :
    ∀ᶠ v : FPlace K in cofinite, Reduction f v.toPrime := by
  obtain ⟨d, hd, h⟩ := spread_away (𝓞 K) f
  filter_upwards [cofinally_unit hd] with v hv
  refine h _ _ _ ?_ hv
  rw [← IsScalarTower.algebraMap_eq]
  rfl

omit [Smooth f] [IsProper f] in
lemma change_dvr {v : FPlace K} (hv : Reduction f v.toPrime) :
    ∃ (Y : Scheme.{0}) (g : Y ⟶ Spec (.of (LocalInt v.Completion))),
      Smooth g ∧ IsProper g ∧
      SamePull f (spm (algebraMap K v.Completion))
        g (spm (algebraMap (LocalInt v.Completion) v.Completion)) := by
  obtain ⟨Y, g, _, _, gen⟩ := hv
  obtain ⟨j, i, hj, hi⟩ := pass_completion v
  refine ⟨_, pullback.snd g (spm i), inferInstance, inferInstance,
    SamePull.of_post ?_ (Pulls.pb ..)⟩
  rw [← hj, ← spm_comp, ← hi, spm_comp, spm_comp]
  exact gen.pre _

omit [Places K] [Algebra ℚ_[ℓ] ℂ] in
lemma char_ne : ringChar K ≠ ℓ.val := by
  rw [show ringChar K = 0 from ringChar.eq_iff.mpr inferInstance]
  exact ℓ.property.ne_zero.symm

/-! ### Specialization -/

lemma specializes (v : FPlace K)
    {g : Y ⟶ Spec (.of (LocalInt v.Completion))} [Smooth g] [IsProper g]
    (gen : SamePull f (spm (algebraMap K v.Completion))
      g (spm (algebraMap (LocalInt v.Completion) v.Completion)))
    {L : Type} [Field L] [Finite L] (e : LocalRes v.Completion ≃+* L)
    {h : Z ⟶ Spec (.of L)}
    (sp : Pulls h (spm (e.toRingHom.comp (residue _))) g)
    (hv : Computes f w ℓ V) (hne : ringChar L ≠ ℓ.val)
    {W : Rho (Galois L)} (hw : Computes h w ℓ W)
    {ϕ : Galois L} (hp : GeometricFrob ϕ) :
    v.inertia ≤ V.ρ.ker ∧ Conjugate V (v.arithFrob)⁻¹ W ϕ := by
  -- Descend to a countable trait
  obtain ⟨s, t, hs, ht, ap⟩ := approx_pull gen
  obtain ⟨M, _, hMs, hMt⟩ := thin v hs ht
  obtain ⟨Y₀, g₀, _, _, bc, gen₀⟩ := ap (algebraMap K M) (algebraMap (LocalInt M) M)
    (inc v M) (algebraMap M _) (inc_inj ..) (algebraMap M v.Completion).injective
    (IsScalarTower.algebraMap_eq ..).symm rfl hMs hMt
  let ε := e.toRingHom.comp (residue _)
  have sp₀ : Pulls h (spm (ε.comp (inc v M))) g₀ := by
    rw [spm_comp]
    exact sp.comp bc
  -- Restrict V and apply specialization
  have := noeth v M
  have : Countable K := countable_numberField K
  let j := GalAbs.lift M v.Completion
  obtain ⟨i, hi⟩ := through v.prolong j
  have hv₀ := hv.baseChange char_ne (algebraMap K M)
    i.toRingHom (GalAbs.restrict i).toMonoidHom
    (fun x => (i.commutes x).trans (IsScalarTower.algebraMap_apply _ M _ x))
    (GalAbs.restrict_apply i)
  obtain ⟨unr, conjug⟩ := specialize_cohomology (gen₀.pulls (.pb ..)) sp₀ hne hv₀ hw
  -- Lift the chosen inertia and Frobenius in specialization
  have cl : spm ε default = closedPoint _ := by
    rw [Subsingleton.elim (default : Spec (.of L)) (closedPoint L)]
    exact comap_closedPoint ε
  rw [spm_comp _ ε, Scheme.Hom.comp_apply, cl] at unr conjug
  rw [← Nat.card_congr e.toEquiv] at conjug
  have gen_sq : spm (algebraMap (LocalInt v.Completion) v.Completion) ≫ spm (inc v M) =
      spm (algebraMap M v.Completion) ≫ spm (algebraMap (LocalInt M) M) := by
    rw [← spm_comp, ← spm_comp]
    rfl
  constructor
  · rintro _ ⟨σ, hσ, rfl⟩
    change GalAbs.restrict v.prolong σ ∈ _
    rw [← hi]
    exact unr _ (lift_inertia _ gen_sq j hσ)
  · change Conjugate V ((GalAbs.restrict v.prolong) (localFrob v.Completion))⁻¹ W ϕ
    rw [← map_inv, ← hi]
    exact conjug _ (lift_frob _ gen_sq j) ϕ hp

public lemma spectrum_place (v : FPlace K)
    {g : Y ⟶ Spec (.of (LocalInt v.Completion))} [Smooth g] [IsProper g]
    (gen : SamePull f (spm (algebraMap K v.Completion))
      g (spm (algebraMap (LocalInt v.Completion) v.Completion)))
    {L : Type} [Field L] (e : LocalRes v.Completion ≃+* L)
    {h : Z ⟶ Spec (.of L)}
    (sp : Pulls h (spm (e.toRingHom.comp (residue _))) g)
    {Λ : Multiset ℂ} (s : Spectrum h w Λ) (hv : Computes f w ℓ V) (hne : ℓ ≠ v.p) :
    v.inertia ≤ V.ρ.ker ∧ V.roots v.arithFrob⁻¹ = Λ := by
  have : Finite L := Finite.of_equiv _ e.toEquiv
  have ne : ringChar L ≠ ℓ.val := by
    let := e.toRingHom.toAlgebra
    rw [← Algebra.ringChar_eq (LocalRes v.Completion), ringChar.eq_iff.mpr v.charP_localRes]
    exact fun h => hne (Subtype.ext h.symm)
  have := sp.smooth
  have := sp.proper
  obtain ⟨W, hW⟩ := (smooth_proper_spreads.cohomology L Z h w ℓ ne).1
  obtain ⟨ϕ, hp⟩ := (smooth_proper_spreads.finite_field L).1.exists
  obtain ⟨unr, i, hi⟩ := specializes v gen e sp hv ne hW hp
  refine ⟨unr, ?_⟩
  have c : i.conj (V.ρ v.arithFrob⁻¹) = W.ρ ϕ := by
    ext x
    change i ((V.ρ _) (i.symm x)) = _
    rw [hi, i.apply_symm_apply]
  rw [← s ℓ ne W hW ϕ hp, Rho.roots, Rho.roots, ← i.charpoly_conj, c]

/-! ### Good factors -/

lemma factor (f : X ⟶ Spec (.of K)) [Smooth f] [IsProper f] (w : ℕ) (v : FPlace K) :
    ∃ Λ : Multiset ℂ, (¬ Reduction f v.toPrime → Λ = 0) ∧ PureAt ⊥ v.q w Λ ∧
      ∀ (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (V : Rho (Galois K)), Computes f w ℓ V →
        Reduction f v.toPrime → ℓ ≠ v.p → v.inertia ≤ V.ρ.ker ∧ V.roots v.arithFrob⁻¹ = Λ := by
  by_cases good : Reduction f v.toPrime
  · obtain ⟨Y, g, _, _, gen⟩ := change_dvr good
    let h := pullback.snd g (spm (residue _))
    have sp : Pulls h _ _ := .pb ..
    have := sp.smooth
    have := sp.proper
    obtain ⟨⟨Λ, s, _⟩, p⟩ := (smooth_proper_spreads.finite_field
      (LocalRes v.Completion)).2 _ h w
    refine ⟨Λ, fun bad => (bad good).elim, ?_, fun ℓ _ V hv _ =>
      spectrum_place v gen (RingEquiv.refl _) sp s hv⟩
    rw [← v.card_localRes]
    exact p Λ s
  · exact ⟨0, fun _ => rfl, .zero, fun _ _ _ _ h => (good h).elim⟩

lemma cofinite_good (p : Nat.Primes) :
    ∀ᶠ v : FPlace K in cofinite, Reduction f v.toPrime ∧ p ≠ v.p :=
  cofinite_reduction.and
    ((FPlace.tendsto_p.eventually (eventually_cofinite_ne p)).mono fun _ ne => ne.symm)

lemma data : ∃ Λ, LocalData (standard K) f w Λ := by
  choose Λ bad purity compat using factor f w
  have : Countable K := countable_numberField K
  refine ⟨Λ, cofinite_reduction, bad, purity, ?_, ?_⟩
  · intro ℓ _
    exact (smooth_proper_spreads.cohomology K X f w ℓ char_ne).1
  intro ℓ _ V hv
  refine ⟨⟨inferInstance, ?_, ?_, ?_⟩, fun v => compat v ℓ V hv⟩
  · have soft : Soft ℓ V :=
      ((smooth_proper_spreads.cohomology K X f w ℓ char_ne).2 V hv).2
    exact soft.dual.char
  · rw [V.ker_dual]
    exact (cofinite_good ℓ).mono fun v h => (compat v ℓ V hv h.1 h.2).1
  · change ∀ᶠ v : FPlace K in cofinite, PureAt ⊥ v.q w (V.dual.roots v.arithFrob)
    filter_upwards [cofinite_good (f := f) ℓ] with v h
    rw [Rho.roots_dual, ← Rho.roots_inv, (compat v ℓ V hv h.1 h.2).2]
    exact purity v

/-! ### Twist and pole -/

variable {τ : Rho (Galois K)}

omit [Places K] in
lemma mult_tate (ha : τ.Artin) {j : ℕ} (hj : w = 2 * j) :
    Pole.mult ℓ ((w : ℝ) / 2) V.dual.ss τ = tateDim (V.tprod τ) ℓ j := by
  have i : (τ.dual.tprod V.dual).ss.Iso (V.tprod τ).dual.ss := by
    refine Rho.iso_ss_of_char_eq (Rho.semisimple_ss _) ?_
    ext
    simp [mul_comm]
  rw [Pole.mult_eq_tate _ ha, ← tateDual, hj, show ((2*j : ℕ) : ℝ)/2 = j by push_cast; ring]
  unfold Transfer.tate
  split
  · exact (i.twist _).invDim_eq
  · rfl

variable {Λ : FPlace K → Multiset ℂ}

lemma roots_eq (d : LocalData (standard K) f w Λ) (hv : Computes f w ℓ V) :
    ∀ᶠ v : FPlace K in cofinite, V.roots v.arithFrob⁻¹ = Λ v :=
  (cofinite_good ℓ).mono fun v h => ((d.compatible ℓ V hv).2 v h.1 h.2).2

def twistRoots (τ : Rho (Galois K)) (v : FPlace K) : Multiset ℂ :=
  (Common.frobPoly true τ.ρ v).roots

lemma twistRoots_eq (ha : τ.Artin) :
    ∀ᶠ v : FPlace K in cofinite, τ.roots v.arithFrob⁻¹ = twistRoots τ v :=
  (FPlace.eventually_inertia_le ha).mono fun v h => ((Schur.artin_local τ ha v).2.2.2 h).symm

lemma twistRoots_norm (ha : τ.Artin) {v : FPlace K} {z : ℂ}
    (hz : z ∈ twistRoots τ v) : ‖z‖ = 1 := by
  obtain ⟨j, hj, h⟩ := ((Schur.artin_local τ ha v).2.1 z hz).2
  simpa [Nat.eq_zero_of_le_zero hj] using h (.id ℂ)

lemma product_valid (d : LocalData (standard K) f w Λ) (ha : τ.Artin)
    (hv : Computes f w ℓ V) (S : Finset (FPlace K)) :
    let E := product (standard K) Λ (twistRoots τ) S
    Log.Valid FPlace.q E ((w : ℝ) / 2) ∧
      ∀ᶠ v : FPlace K in cofinite, (E v).sum = (τ.dual.tprod V.dual).char v.arithFrob := by
  intro E
  -- Correct factors outside a finite set
  have eq : ∀ᶠ v : FPlace K in cofinite, E v = (V.tprod τ).roots v.arithFrob⁻¹ := by
    filter_upwards [roots_eq d hv, twistRoots_eq ha, S.finite_toSet.compl_mem_cofinite]
      with v h g (s : v ∉ S)
    rw [Rho.roots_tprod, h, g]
    dsimp only [E, product]
    rw [_root_.ite_eq_right s]
    simp [Multiset.product, Multiset.map_bind]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have bd : cofinite.IsBoundedUnder (· ≤ ·) (fun v : FPlace K => (E v).card) :=
      ⟨(V.tprod τ).dim, eq.mono fun v h =>
        le_of_eq ((congrArg Multiset.card h).trans (Rho.card_roots ..))⟩
    obtain ⟨N, hN⟩ := bd.bddAbove_range_of_cofinite
    exact ⟨N, fun v => hN ⟨v, rfl⟩⟩
  · -- Bounds even at the exceptional primes
    intro v z hz
    dsimp only [E, product] at hz
    split at hz
    · simp at hz
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hz
    obtain ⟨h, g⟩ := Multiset.mem_product.mp hp
    rw [norm_mul, twistRoots_norm ha g, mul_one]
    exact le_of_eq ((d.purity v).norm _ h (.id ℂ))
  · filter_upwards [eq] with v e
    rw [e, Rho.sum_roots, Rho.char_tprod, Rho.char_tprod, Rho.char_dual, Rho.char_dual, mul_comm]

lemma twist (d : LocalData (standard K) f w Λ) (ha : τ.Artin)
    (hv : Computes f w ℓ V) :
    ∃ D r, Twist (standard K) f w Λ τ D r := by
  have mixed := (d.compatible ℓ V hv).1.isMixed
  refine ⟨twistRoots τ, Pole.mult ℓ ((w : ℝ) / 2) V.dual.ss τ,
    FPlace.eventually_inertia_le ha, fun v => (Schur.artin_local τ ha v).1, ?_, ?_⟩
  · intro ℓ' _ W hw
    have mixed' := (d.compatible ℓ' W hw).1.isMixed
    have e : ∀ᶠ v : FPlace K in cofinite, V.dual.char v.arithFrob = W.dual.char v.arithFrob := by
      filter_upwards [roots_eq d hv, roots_eq d hw] with v h g
      rw [Rho.char_dual, Rho.char_dual, ← Rho.sum_roots, ← Rho.sum_roots, h, g]
    rw [mixed.mult_eq mixed' e ha]
    exact ⟨rfl, fun _ j => mult_tate ha j⟩
  · intro S
    obtain ⟨p, q⟩ := product_valid d ha hv S
    exact ⟨_, (mixed.twisted ha).2 _ p q⟩

public theorem decree :
    ∃ Λ, LocalData (standard K) f w Λ ∧
      ∀ τ : Rho (Galois K), τ.Artin → ∃ D r, Twist (standard K) f w Λ τ D r := by
  obtain ⟨Λ, d⟩ := data (f := f) (w := w)
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  obtain ⟨_⟩ := smooth_proper_spreads.coeff p
  obtain ⟨U, h⟩ := d.cohomology p
  exact ⟨Λ, d, fun _ ha => twist d ha h⟩

end Proof
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.NF
