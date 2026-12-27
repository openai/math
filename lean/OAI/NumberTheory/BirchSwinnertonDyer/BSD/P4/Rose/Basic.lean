module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GaussAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PeriodCoords
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Top
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Entry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.PeriodAction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DResults
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.WeightsBridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess

/-!
# The low Gaussian circle

For this calculation we use the explicit Galois–Betti lattice of
the circle, namely the Gaussian sign twist of Tate: the circle is
the multiplicative group after splitting via a coordinate with
conjugation datum inversion. In additive notation for Betti, our
basis vector is the generator winding positively in this coordinate.

The Lie basis is `i` in dlog in the splitting coordinate; in
de Rham periods at finite places this is `-i/t`, using our
sign convention for Tate calibration. See also the rational
Euler determinant and predicted index.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose

open Common Hodge
open scoped _root_.Matrix

/-- Betti lattice of the circle, with its Galois actions. -/
abbrev Y := Primary.tate.gauss

/-- Gaussian character (integer-valued). -/
def χ : GalAbs ℚ →* ℤ := (Units.coeHom ℤ).comp gaussChar

variable (p q : Nat.Primes)

/-- Gaussian character locally at p. -/
def ε : Gp p →* ℤ := χ.comp (ratPlace p).loc.toMonoidHom

lemma χ_cases (g : GalAbs ℚ) : χ g = 1 ∨ χ g = -1 := by
  change (gaussChar g).val = 1 ∨ (gaussChar g).val = -1
  rcases Int.units_eq_one_or (gaussChar g) with h|h <;> simp [h]

lemma χ_sq (g : GalAbs ℚ) : χ g ^ 2 = 1 := by
  rcases χ_cases g with h|h <;> simp [h]

lemma χ_inv (g : GalAbs ℚ) : χ g⁻¹ = χ g := by
  rw [← mul_left_inj' (show χ g ≠ 0 by rcases χ_cases g with h|h <;> simp [h]),
    ← map_mul, inv_mul_cancel, map_one, ← pow_two, χ_sq]

lemma χ_ker (g : GalAbs ℚ) : χ g = 1 ↔ g ∈ gaussSub :=
  (Units.val_inj (b := 1)).trans (gaussChar_eq_one g)

lemma χ_conj : χ qbarConj = -1 :=
  congrArg Units.val gaussChar_qbarConj

lemma χ_loc (g : Gp p) : χ ((ratPlace p).loc g) = ε p g := rfl

lemma χ_arithFrob (hp : p.val ≠ 2) :
    χ (ratPlace p).arithFrob = ZMod.χ₄ p.val :=
  gaussChar_arithFrob _ hp

lemma χ_locallyConstant : IsLocallyConstant χ :=
  gaussChar_isLocallyConstant.comp Units.val

lemma ε_cases (g : Gp p) : ε p g = 1 ∨ ε p g = -1 :=
  χ_cases _

lemma ε_sq (g : Gp p) : ε p g ^ 2 = 1 :=
  χ_sq _

lemma ε_inv (g : Gp p) : ε p g⁻¹ = ε p g := by
  rw [← χ_loc, map_inv, χ_inv, χ_loc]

lemma ε_locallyConstant : IsLocallyConstant (ε p) :=
  χ_locallyConstant.comp_continuous (ratPlace p).loc.continuous

lemma ε_localFrob (hp : p.val ≠ 2) :
    ε p (localFrob ℚ_[p]) = ZMod.χ₄ p.val :=
  χ_arithFrob p hp

lemma Y_act (g : GalAbs ℚ) :
    Y.obj.act p g = ((χ g : ℤ_[p]) * (cyc ℚ p g).val) • 1 := by
  change Coeff.tate.gauss.act p g = _
  rw [Coeff.gauss_act, Coeff.tate_act, smul_smul]
  rfl

lemma Y_atPrime_act (g : Gp q) :
    (Y.obj.atPrime q p).act g = ((ε q g : ℤ_[p]) * (cyc ℚ_[q] p g).val) • 1 := by
  rw [Coeff.atPrime_act, Y_act, χ_loc, cyc_loc]
  rfl

lemma Y_local_act (g : Gp p) :
    (Y.obj.localRep p).act g = ((ε p g : ℤ_[p]) * (cyc ℚ_[p] p g).val) • 1 :=
  Y_atPrime_act p p g

lemma Y_conj : Y.obj.conj = 1 := by
  change Coeff.tate.gauss.conj = _
  rw [Coeff.gauss_conj, Coeff.tate_conj, neg_neg]

lemma Y_weights : Y.obj.DRWeights 1 1 :=
  Coeff.DRWeights.tate.gauss

lemma Y_goodAt (hp : p.val ≠ 2) : Y.obj.GoodAt p :=
  (Coeff.GoodAt.tate p).gauss hp

abbrev two : Nat.Primes := ⟨2, Nat.prime_two⟩

lemma entry {S : Set Nat.Primes} (h : two ∈ S) : Entry S Y :=
  fun p hp => Y_goodAt p (fun he => hp ((Subtype.ext he : p = two) ▸ h))

lemma ε_inertia (hp : p.val ≠ 2) {g : Gp p} (hg : g ∈ localInertia ℚ_[p]) :
    ε p g = 1 :=
  congrArg Units.val (gaussChar_inertia (ratPlace p) hp ⟨g,hg,rfl⟩)

/-- Our chosen i, embedded at p. -/
def iota : PadicAlgCl p := (ratPlace p).prolong iQbar

lemma iota_sq : iota p ^ 2 = -1 := by
  simpa only [map_pow, map_neg, map_one] using! congrArg (ratPlace p).prolong iQbar_sq

lemma iota_ne_zero : iota p ≠ 0 :=
  (map_ne_zero _).mpr iQbar_ne_zero

lemma iota_isPrimitiveRoot : IsPrimitiveRoot (iota p) 4 :=
  iQbar_isPrimitiveRoot.map_of_injective (ratPlace p).prolong.injective

lemma iota_norm : ‖iota p‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← norm_pow, iota_sq, norm_neg, norm_one, one_pow]

lemma iota_gal (g : Gp p) : g (iota p) = ε p g • iota p := by
  have h := (Place.finite (ratPlace p)).loc_apply g iQbar
  rw [gal_iQbar, map_zsmul] at h
  exact h.symm

section Frames

/-- Our chosen i, in de Rham periods. -/
def iotaD : BDR p := algebraMap _ _ (iota p)

lemma iotaD_ne_zero : iotaD p ≠ 0 :=
  (map_ne_zero _).mpr (iota_ne_zero p)

lemma iotaD_gal (g : Gp p) : g • iotaD p = ε p g • iotaD p := by
  rw [iotaD, BDR.smul_algebraMap, iota_gal, map_zsmul]

private lemma frame (Z : Primary) (s : Gp p → ℤ)
    (hs : ∀ g, s g = 1 ∨ s g = -1)
    (hz : ∀ g, (Z.obj.localRep p).act g =
      ((s g : ℤ_[p]) * (cyc ℚ_[p] p g).val) • 1)
    (x : BDR p) (hx : ∀ g : Gp p, g • x = s g • x) :
    ∃ u : Z.dR p, Periods.col p u.val = fun _ => x / BDR.t p := by
  obtain ⟨v,hv⟩ := Periods.col_surjective (fun _ : Z.obj.ι => x / BDR.t p)
  refine ⟨⟨v, ((Z.obj.localRep p).mem_DR_iff (base p) _).mpr ?_⟩, hv⟩
  intro (g : Gp p)
  rw [hv, hz, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.smul_mulVec, Matrix.one_mulVec]
  funext j
  change (_ : BDR p) • (g • (x / BDR.t p)) = _
  rw [smul_div₀', hx, BDR.smul_t, map_mul, map_intCast, smul_eq_mul, zsmul_eq_mul, Algebra.smul_def]
  have : algebraMap ℤ_[p] (BDR p) (cyc ℚ_[p] p g).val ≠ 0 := ((cyc ℚ_[p] p g).isUnit.map _).ne_zero
  field_simp
  rcases hs g with e|e <;> simp [e]

lemma tate_frame :
    ∃ u : Primary.tate.dR p, Periods.col p u.val = fun _ => (BDR.t p)⁻¹ := by
  rw [← one_div]
  refine frame p .tate (fun _ => 1) (fun _ => Or.inl rfl) (fun g => ?_) 1 (by simp)
  change Coeff.tate.act p ((ratPlace p).loc g) = _
  rw [Coeff.tate_act, cyc_loc, Int.cast_one, one_mul]
  rfl

lemma exists_u :
    ∃ u : Y.dR p, Periods.col p u.val = fun _ => -iotaD p / BDR.t p :=
  frame p Y _ (ε_cases p) (Y_local_act p) _ (fun g => by rw [smul_neg, iotaD_gal, smul_neg])

/-- The rational Lie basis at p in the de Rham realization. -/
def u : Y.dR p := (exists_u p).choose

lemma col_u : Periods.col p (u p).val = fun _ => -iotaD p / BDR.t p :=
  (exists_u p).choose_spec

lemma u_ne_zero : u p ≠ 0 := by
  intro h
  have h' := congrFun (col_u p) ()
  rw [h] at h'
  exact div_ne_zero (neg_ne_zero.mpr (iotaD_ne_zero p)) (BDR.t_ne_zero p) h'.symm

/-- Our basis in the tangent space. -/
def tan (_ : Unit) : Y.tangent p := Y.tan p (u p)

lemma fil_eq_bot : Y.fil p = ⊥ :=
  (((MatRep.drWeights_iff ..).mp (Y_weights.localRep p)).2).2

lemma finrank_dR : Module.finrank ℚ_[p] (Y.dR p) = 1 := by
  have h := (MatRep.isDR_iff _).mp ((MatRep.drWeights_iff ..).mp (Y_weights.localRep p)).1
  refine h.isDR.finrank_eq.trans ?_
  change Module.finrank ℚ_[p] (Unit → ℚ_[p]) = _
  simp

lemma bijective_tan : Function.Bijective (Y.tan p) :=
  ⟨LinearMap.ker_eq_bot.mp ((Y.ker_tan p).trans (fil_eq_bot p)), Y.tan_surjective p⟩

lemma tan_ne_zero : tan p () ≠ 0 :=
  (map_ne_zero_iff _ (bijective_tan p).injective).mpr (u_ne_zero p)

lemma finrank_tangent : Module.finrank ℚ_[p] (Y.tangent p) = 1 :=
  (LinearEquiv.ofBijective _ (bijective_tan p)).finrank_eq.symm.trans (finrank_dR p)

/-- The basis as a module basis. -/
def tanBasis : Module.Basis Unit ℚ_[p] (Y.tangent p) :=
  basisOfLinearIndependentOfCardEqFinrank (b := tan p)
    (linearIndependent_unique_iff.mpr (tan_ne_zero p)) (by rw [finrank_tangent, Fintype.card_unit])

lemma coe_tanBasis : ⇑(tanBasis p) = tan p :=
  coe_basisOfLinearIndependentOfCardEqFinrank ..

end Frames

section Euler

/-- Central Euler determinant, equal to 1 at 2. -/
def euler : ℚ := 1 - (ZMod.χ₄ p.val : ℚ) / p.val

lemma euler_two : euler two = 1 := by
  rw [euler, show ZMod.χ₄ two.val = 0 by decide, Int.cast_zero, zero_div, sub_zero]

lemma chi4_cases (hp : p.val ≠ 2) : ZMod.χ₄ p.val = 1 ∨ ZMod.χ₄ p.val = -1 := by
  rw [← χ_arithFrob p hp]
  exact χ_cases _

/-- Numerator p − χ₄(p) in ℤ. -/
def num : ℤ := p.val - ZMod.χ₄ p.val

lemma num_pos : 0 < num p := by
  by_cases h : p.val = 2
  · rw [show p = two from Subtype.ext h]
    decide
  rw [num]
  have := p.prop.two_le
  rcases chi4_cases p h with e|e <;> omega

lemma not_dvd_num (hp : p.val ≠ 2) : ¬(p.val : ℤ) ∣ num p := by
  rw [num, dvd_sub_right (dvd_refl _)]
  have : ¬(p.val : ℤ) ∣ 1 := by exact_mod_cast p.prop.not_dvd_one
  rcases chi4_cases p hp with h|h
  · rwa [h]
  · rwa [h,dvd_neg]

lemma euler_eq : euler p = (num p : ℚ) / p.val := by
  have : (p.val : ℚ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  rw [num, Int.cast_sub, Int.cast_natCast, sub_div, div_self this, euler]

lemma euler_pos : 0 < euler p := by
  rw [euler_eq]
  exact div_pos (by exact_mod_cast num_pos p) (by exact_mod_cast p.prop.pos)

lemma val_euler :
    padicValRat p (euler q) = (padicValInt p (num q) : ℤ) - padicValNat p q.val := by
  rw [euler_eq, padicValRat.div (by exact_mod_cast (num_pos q).ne') (by exact_mod_cast q.prop.ne_zero),
    padicValRat.of_int, padicValRat.of_nat]

lemma val_euler_self (hp : p.val ≠ 2) : padicValRat p (euler p) = -1 := by
  rw [val_euler, padicValInt.eq_zero_of_not_dvd (not_dvd_num p hp), padicValNat_self,
    Nat.cast_zero, zero_sub, Nat.cast_one]

lemma val_euler_ne (h : p ≠ q) :
    padicValRat p (euler q) = padicValInt p (num q) := by
  rw [val_euler, padicValNat_primes (mt Subtype.ext h), Nat.cast_zero, sub_zero]

end Euler

/-- The predicted lattice index at p. -/
def index (S : Finset Nat.Primes) (p : Nat.Primes) : ℤ :=
  -padicValRat p 8 + ∑ q ∈ S, padicValRat p (euler q)

lemma index_insert {S : Finset Nat.Primes} (h : q ∉ S) :
    index (insert q S) p = index S p + padicValRat p (euler q) := by
  rw [index, index, Finset.sum_insert h, add_assoc, add_comm (padicValRat p (euler q))]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose
