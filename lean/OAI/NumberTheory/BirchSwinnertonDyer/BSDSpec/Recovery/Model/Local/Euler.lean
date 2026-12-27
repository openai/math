module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Local.Smith
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Compatible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BaseChange

/-! Reading the local Euler factor modulo ℓ^k. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Local

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open BSD BSD.Common Module TensorProduct Polynomial

section BaseChange

variable {R G V : Type*} [CommRing R] [IsDomain R] [Group G] [AddCommGroup V] [Module R V]
  [Module.Free R V] (S : Type*) [Field S] [Algebra R S] [IsFractionRing R S]
  (ρ : Representation R G V)

omit [IsDomain R] in
private theorem bc_bijective :
    Function.Bijective (ρ.baseChangeInvariantsMap S) := by
  constructor
  · intro x y h
    have := IsLocalization.flat S (nonZeroDivisors R)
    exact Flat.lTensor_preserves_injective_linearMap (M := S)
      ρ.invariants.subtype ρ.invariants.injective_subtype (congrArg Subtype.val h)
  rintro ⟨x,hx⟩
  obtain ⟨⟨y,d⟩,he⟩ :=
    IsLocalizedModule.surj (nonZeroDivisors R) (TensorProduct.mk R S V 1) x
  let D : S := algebraMap R S d
  have he' : D • x = 1 ⊗ₜ y := (algebraMap_smul S _ _).trans he
  have hy : y ∈ ρ.invariants := by
    intro g
    apply Flat.tensorProduct_mk_injective R V S
    change ρ.baseChange S g (1 ⊗ₜ y) = 1 ⊗ₜ y
    rw [← he', map_smul, hx g]
  refine ⟨D⁻¹ • (1 ⊗ₜ ⟨y,hy⟩), Subtype.ext ?_⟩
  rw [map_smul, Submodule.coe_smul_of_tower, Representation.baseChangeInvariantsMap_tmul]
  exact congrArg (D⁻¹ • ·) he'.symm |>.trans
    (inv_smul_smul₀ (IsLocalization.map_units S d).ne_zero x)

private theorem inertia_baseChange [IsPrincipalIdealRing R] [Module.Finite R V]
    (I : Subgroup G) (g) :
    inertiaCharpoly (ρ.baseChange S) I g =
      (inertiaRep ρ I g).charpoly.map (algebraMap R S) := by
  let e : ((inertiaRep ρ I).baseChange S).Equiv (inertiaRep (ρ.baseChange S) I) :=
    .ofLinearEquiv (.ofBijective _ (bc_bijective S (ρ.pull I.subtype))) (by
      intro σ x
      induction x with
      | tmul s v => rfl
      | add x y hx hy => rw [map_add, map_add, hx, hy, ← map_add, ← map_add])
  unfold inertiaCharpoly
  rw [← charpoly_rep_equiv e, Representation.baseChange_apply,
    LinearMap.charpoly_baseChange]

end BaseChange

variable (A : AV ℚ) (p : FPlace ℚ) (ℓ : Nat.Primes)

-- Same normalization as T.P.
def EulerMatch (P : ℤ[X]) : Prop :=
  P.map (Int.castRingHom ℂ) = (A.euler p).reverse.comp (C (p.q : ℂ) * X)

private theorem reverse_degree :
    (A.euler p).reverse.natDegree = (A.euler p).natDegree := by
  refine le_antisymm (reverse_natDegree_le _) (le_natDegree_of_ne_zero ?_)
  rw [coeff_reverse, revAt_le le_rfl, tsub_self, coeff_zero_eq_eval_zero]
  intro h
  have hz := (mem_roots (A.eulerCompatible.good.monic p).ne_zero).mpr h
  have hq := p.q_pos
  rcases A.eulerCompatible.weight p hz with r|r <;> rw [norm_zero] at r <;>
    exact (ne_of_gt (by positivity)) r.symm

private theorem coeff_scale (E : ℂ[X]) (c : ℂ) (j : ℕ) :
    (E.comp (C c * X)).coeff j = c ^ j * E.coeff j := by
  induction E using Polynomial.induction_on' with
  | add _ _ h h' => rw [add_comp, coeff_add, h, h', coeff_add, mul_add]
  | monomial n a =>
    rw [monomial_comp, mul_pow, coeff_C_mul, ← C_pow, coeff_C_mul,
      coeff_X_pow, coeff_monomial]
    by_cases h : j = n
    · simp [h, mul_comm a]
    · simp [h, Ne.symm h]

private abbrev latticePoly := (action A p ℓ).charpoly

variable {A p ℓ} {P : ℤ[X]} {d k : ℕ}

private theorem EulerMatch.lattice
    (hP : EulerMatch A p P) (hℓ : ℓ ≠ p.p) (hd : (latticePoly A p ℓ).natDegree = d) :
    P.natDegree = d ∧
    ∀ j ≤ d, (P.coeff j : ℤ_[ℓ]) = p.q ^ j * (latticePoly A p ℓ).coeff (d-j) := by
  let := padicComplex ℓ
  let i := (algebraMap ℚ_[ℓ] ℂ).comp (algebraMap ℤ_[ℓ] ℚ_[ℓ])
  have hi : Function.Injective i :=
    (algebraMap ℚ_[ℓ] ℂ).injective.comp (IsFractionRing.injective ..)
  have he : A.euler p = (latticePoly A p ℓ).map i := by
    rw [A.eulerCompatible.eq_map_frobPoly p ℓ hℓ, frobPoly_eq]
    change (inertiaCharpoly ((A.ρT ℓ).baseChange ℚ_[ℓ]) p.inertia _).map _ = _
    rw [inertia_baseChange, Polynomial.map_map]
  have hde : (A.euler p).natDegree = d := by rw [he, natDegree_map_eq_of_injective hi, hd]
  unfold EulerMatch at hP
  constructor
  · have hq : (p.q : ℂ) ≠ 0 := by exact_mod_cast p.q_pos.ne'
    rwa [← natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective,
      hP, natDegree_comp, reverse_degree, natDegree_C_mul hq, natDegree_X, mul_one]
  · intro j hj; apply hi
    rw [map_mul, map_pow, map_natCast, ← coeff_map, ← he,
      map_intCast]
    change Int.castRingHom ℂ (P.coeff j) = _
    rw [← coeff_map, hP,
      coeff_scale, coeff_reverse, hde, revAt_le hj]

variable {y : Fin d → Pts A} {F : Fin d → Fin d → ℕ}

def testCoeff (p : ℕ) (F : Fin d → Fin d → ℕ) (i : ℕ) : ℤ :=
  p ^ i * (Matrix.of (fun j k => (F j k : ℤ))).charpoly.coeff (d-i)

theorem Readout.euler (R : Readout p (ℓ.val ^ k) y F)
    (h : Settled A p ℓ k) (hk : 0 < k) (hℓ : ℓ ≠ p.p)
    (hP : EulerMatch A p P) :
    P.natDegree = d ∧
    ∀ i ≤ d, ((ℓ.val ^ k : ℕ) : ℤ) ∣ P.coeff i - testCoeff p.q F i := by
  obtain ⟨b,hb⟩ := R.lift h hk
  have hd : (latticePoly A p ℓ).natDegree = d := by
    rw [latticePoly, ← LinearMap.charpoly_toMatrix _ b,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨hd',hc⟩ := hP.lattice hℓ hd
  let π := Int.castRingHom (ZMod (ℓ.val ^ k))
  have hm : (Matrix.of (fun j k => (F j k : ℤ))).charpoly.map π =
      (latticePoly A p ℓ).map (PadicInt.toZModPow k) := by
    rw [latticePoly, ← LinearMap.charpoly_toMatrix _ b, ← Matrix.charpoly_map,
      ← Matrix.charpoly_map]
    congr 1
    ext i j
    rw [Matrix.map_apply, Matrix.of_apply, Matrix.map_apply, map_natCast,
      LinearMap.toMatrix_apply, hb]
  refine ⟨hd', fun i hi => (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ?_⟩
  change π _ = 0
  rw [map_sub, sub_eq_zero]
  conv_rhs => rw [testCoeff, map_mul, map_pow, map_natCast, ← coeff_map, hm, coeff_map]
  simpa only [map_mul, map_pow, map_natCast, map_intCast] using!
    congrArg (PadicInt.toZModPow k) (hc i hi)

/-- Auxiliary prime, two except at two. -/
def aux (p : ℕ) := if p = 2 then 3 else 2

theorem prime_aux (p : ℕ) : (aux p).Prime := by unfold aux; split <;> decide

private def auxP (p : FPlace ℚ) : Nat.Primes := ⟨aux p.q, prime_aux p.q⟩

private theorem aux_ne (p : FPlace ℚ) : auxP p ≠ p.p := by
  intro he
  have : aux p.q = p.q := congrArg Subtype.val he
  unfold aux at this; split at this <;> omega

def center (m : ℕ) (z : ℤ) : ℤ :=
  (z + m / 2) % m - m / 2

lemma center_eq {m : ℕ} {z x : ℤ}
    (hx : 2 * x.natAbs < m) (hz : (m:ℤ) ∣ x - z) : center m z = x := by
  have h : z ≡ x [ZMOD m] := Int.modEq_iff_dvd.mpr hz
  unfold center
  rw [(h.add_right _), Int.emod_eq_of_lt] <;> omega

def liftRow (p m : ℕ) (F : Fin d → Fin d → ℕ) : List ℤ :=
  (List.range (d+1)).map (fun i => center m (testCoeff p F i))

def Result (A : AV ℚ) (p : FPlace ℚ) (xs : List ℤ) (k : ℕ) : Prop :=
  ∃ (d : ℕ) (y : Fin d → Pts A), ∃ F,
    Readout p (aux p.q ^ k) y F ∧ liftRow p.q (aux p.q ^ k) F = xs

open Filter

theorem correct (hP : EulerMatch A p P) :
    ∀ᶠ k in atTop, ∀ xs, Result A p xs k ↔
      xs = (List.range (P.natDegree+1)).map P.coeff := by
  have h : ∀ᶠ k in atTop, ∀ i : Fin (P.natDegree+1),
      2*(P.coeff i.val).natAbs < aux p.q ^ k :=
    eventually_all.mpr fun _ => tendsto_pow_atTop_atTop_of_one_lt (prime_aux _).one_lt |>.eventually
      (eventually_gt_atTop _)
  filter_upwards [eventually_gt_atTop 0, eventually_atTop.mpr (settled A p (auxP p)), h]
    with k hk hs hc
  have uniq (d) (y : Fin d → Pts A) (F) (R : Readout p (aux p.q ^ k) y F) :
      liftRow p.q (aux p.q ^ k) F = (List.range (P.natDegree+1)).map P.coeff := by
    obtain ⟨rfl,e⟩ := R.euler hs hk (aux_ne p) hP
    refine List.map_congr_left fun i hi => center_eq (hc ⟨i,List.mem_range.mp hi⟩) (e i ?_)
    exact Nat.le_of_lt_succ (List.mem_range.mp hi)
  intro xs
  constructor
  · rintro ⟨d,y,F,R,rfl⟩
    exact uniq d y F R
  · rintro rfl
    obtain ⟨d,y,F,R⟩ := exists_readout hs
    exact ⟨d,y,F,R,uniq d y F R⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Local
