module

public import OAI.ArithmeticGeometry.Langlands.PlusSt.SplitFrame
public import OAI.NumberTheory.Langlands.StOps
public import OAI.NumberTheory.Langlands.BdR.Filtration
public import OAI.ArithmeticGeometry.Langlands.FF.Scalar

/-!
# Positive semistable periods

Recognizing the positive polynomial ring inside the semistable ring,
by regularity at all de Rham points (also testing on all N iterates).
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.PlusSt

open NumberTheory.Langlands

open FF Polynomial

@[elab_as_elim]
theorem poly_induction {R : Type} [CommSemiring R] (f : R[X]) {motive : R[X] → Prop}
    (C : ∀ a, motive (C a)) (add : ∀ f g, motive f → motive g → motive (f + g))
    (mul_X : ∀ f, motive f → motive (f * X)) : motive f := by
  induction f using Polynomial.induction_on with
  | C => exact C _
  | add _ _ h k => exact add _ _ h k
  | monomial _ _ h =>
    rw [pow_succ, ← mul_assoc]
    exact mul_X _ h

variable [PeriodRings] [PeriodRingFacts] [Theory] [Theta] [PeriodRealization]
variable (p : ℕ) [Fact p.Prime]

def incl : Poly p →ₐ[ℚ_[p]] BSt p :=
  aevalTower ((IsScalarTower.toAlgHom ℚ_[p] (BCris p) (BSt p)).comp (BCris.ofPlus p)) (BSt.z p)

theorem incl_X : incl p X = BSt.z p := aevalTower_X _ _

variable {p}

theorem incl_C (a : Plus p) :
    incl p (C a) = algebraMap _ _ (BCris.ofPlus p a) := aevalTower_C _ _ _

theorem incl_t (p : ℕ) [Fact p.Prime] :
    incl p (C (t ..)) = BSt.t p := by
  rw [incl_C, BCris.ofPlus_t]
  rfl

theorem incl_eq (f : Poly p) :
    incl p f = BSt.eval p (f.map (BCris.ofPlus p).toRingHom) := by
  induction f using poly_induction with
  | C => rw [incl_C, map_C, BSt.eval_C]; rfl
  | add _ _ h k => rw [_root_.map_add, Polynomial.map_add, _root_.map_add, h, k]
  | mul_X _ h =>
    rw [_root_.map_mul, h, incl_X,
      Polynomial.map_mul, _root_.map_mul, map_X, BSt.eval_X]

theorem incl_injective (p : ℕ) [Fact p.Prime] [TLaws] :
    Function.Injective (incl p) := by
  intro x y h
  rw [incl_eq, incl_eq] at h
  exact map_injective _ (BCris.ofPlus_injective p) ((BSt.eval_bijective p).injective h)

theorem incl_diff (f : Poly p) :
    incl p (diff p f) = -BSt.N p (incl p f) := by
  change incl p (derivative f) = _
  rw [incl_eq, incl_eq, BSt.N_eval, derivative_map, neg_neg]

theorem incl_phi (f : Poly p) :
    incl p (phi p f) = BSt.phi p (incl p f) := by
  induction f using poly_induction with
  | C a =>
    rw [incl_C, BSt.phi_cris, BCris.phi_ofPlus, phi, aevalTower_C]
    exact incl_C _
  | add _ _ h k => rw [map_add, map_add, map_add, map_add, h, k]
  | mul_X _ h =>
    rw [map_mul, map_mul, map_mul, map_mul, h, incl_X,
      BSt.phi_z, phi, aevalTower_X, map_mul, map_natCast, incl_X]

theorem incl_galois (g : Gp p) (f : Poly p) :
    incl p (galois p g f) = g • incl p f := by
  induction f using poly_induction with
  | C a =>
    rw [incl_C, BSt.smul_cris, BCris.smul_ofPlus, galois, aevalTower_C]
    exact incl_C _
  | add _ _ h k => rw [map_add, map_add, map_add, smul_add, h, k]
  | mul_X _ h =>
    rw [map_mul, map_mul, map_mul, smul_mul', h, incl_X,
      BSt.kummer, galois, aevalTower_X, map_add, incl_X, shift, incl_C, map_smul,
      BCris.ofPlus_t, ← IsScalarTower.toAlgHom_apply ℚ_[p], map_smul]
    rfl

theorem map_incl (f : Poly p) :
    algebraMap _ (BdR p) (incl p f) = algebraMap _ _ (toDRPlus p f) := by
  induction f using poly_induction with
  | C a =>
    rw [incl_C, ← IsScalarTower.algebraMap_apply, BCris.map_ofPlus, toDRPlus, aevalTower_C]
    rfl
  | add _ _ h k => rw [map_add, map_add, map_add, map_add, h, k]
  | mul_X _ h =>
    rw [map_mul, map_mul, map_mul, map_mul, h, incl_X,
      BSt.map_z, toDRPlus, aevalTower_X]

theorem phi_zpow_ofPlus (i : ℤ) (a : Plus p) :
    (BCris.phi p ^ i) (BCris.ofPlus p a) = BCris.ofPlus p ((B.frob p _ ^ i) a) :=
  (PeriodAux.intertwine_zpow _ _ _ (fun y => (BCris.phi_ofPlus y).symm) i a).symm

theorem lifts_cris [TLaws] [Divisors] (x : BCris p)
    (h : ∀ i : ℤ, algebraMap _ (BdR p) ((BCris.phi p ^ i) x) ∈ BdR.fil p 0) :
    ∃ a, BCris.ofPlus p a = x := by
  obtain ⟨n, y, hy⟩ := BCris.clear x
  have div : t p (Cp p) .allPlus ^ n ∣ y := by
    rw [t_pow_dvd_allPlus]
    intro i
    apply ((BdRPlus.hull p).pow_dvd_ι ..).mp
    change BdRPlus.ofCircle p _ ^ n ∣ BdRPlus.ofCircle p _
    rw [BdRPlus.ofCircle_t]
    obtain ⟨z, hz⟩ := BdR.mem_fil_zero.mp (h i)
    refine ⟨((p : ℚ_[p]) ^ i) ^ n • z, BdRPlus.injective p ?_⟩
    rw [← BCris.map_ofPlus, ← phi_zpow_ofPlus, hy, map_mul, map_pow, BCris.phi_zpow_t]
    simp only [← IsScalarTower.toAlgHom_apply ℚ_[p], map_smul, map_mul, smul_pow, map_pow]
    simp only [IsScalarTower.toAlgHom_apply]
    rw [hz, BCris.map_t, smul_mul_assoc, mul_smul_comm]
    rfl
  obtain ⟨a, rfl⟩ := div
  rw [map_mul, map_pow, BCris.ofPlus_t] at hy
  exact ⟨a, ((BCris.isUnit_t p).pow n).mul_right_inj.mp hy⟩

theorem phi_zpow_incl (f : Poly p) (i : ℤ) :
    ∃ g, incl p g = (BSt.phi p ^ i) (incl p f) := by
  induction f using poly_induction with
  | C a =>
    rw [incl_C, BSt.phi_zpow_cris, phi_zpow_ofPlus, ← incl_C]
    exact ⟨_, rfl⟩
  | add _ _ h k =>
    obtain ⟨_, hv⟩ := h
    obtain ⟨_, hw⟩ := k
    rw [map_add, map_add, ← hv, ← hw, ← map_add]
    exact ⟨_, rfl⟩
  | mul_X _ h =>
    obtain ⟨_, hv⟩ := h
    rw [map_mul, map_mul, incl_X, BSt.phi_zpow_z, ← hv, ← incl_X, ← map_smul, ← map_mul]
    exact ⟨_, rfl⟩

private theorem integrate (f : Poly p) :
    ∃ g, BSt.N p (incl p g) = incl p f := by
  induction f using Polynomial.induction_on' with
  | add _ _ h k =>
    obtain ⟨g, hg⟩ := h
    obtain ⟨g', hg'⟩ := k
    exact ⟨g + g', by rw [map_add, map_add, map_add, hg, hg']⟩
  | monomial n a =>
    have : IsUnit ((n + 1 : ℕ) : Plus p) := by
      rw [← map_natCast (algebraMap ℚ_[p] (Plus p))]
      exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.succ_ne_zero)).map _
    obtain ⟨b, hb⟩ := this.exists_left_inv
    refine ⟨-monomial (n + 1) (a * b), ?_⟩
    rw [map_neg, map_neg, ← incl_diff]
    change incl p (derivative _) = _
    rw [derivative_monomial, mul_assoc, hb, mul_one, Nat.add_sub_cancel]

theorem lifts [TLaws] [Divisors] (x : BSt p)
    (h : ∀ (i : ℤ) (j : ℕ), algebraMap _ (BdR p)
      ((BSt.phi p ^ i) ((BSt.N p)^[j] x)) ∈ BdR.fil p 0) :
    ∃ f, incl p f = x := by
  obtain ⟨j, hj⟩ := BSt.N_nil x
  induction j generalizing x with
  | zero => exact ⟨0, (map_zero _).trans hj.symm⟩
  | succ j ih =>
    obtain ⟨f, hf⟩ := ih (BSt.N p x) (fun i j => h i (j+1)) hj
    obtain ⟨g, hg⟩ := integrate f
    obtain ⟨y, hy⟩ := BSt.N_eq_zero.mp
      (show BSt.N p (x - incl p g) = 0 by rw [map_sub, hg, hf, sub_self])
    obtain ⟨a, rfl⟩ := lifts_cris y (fun i => by
      obtain ⟨g', hg'⟩ := phi_zpow_incl g i
      rw [IsScalarTower.algebraMap_apply _ (BSt p), ← BSt.phi_zpow_cris, hy, map_sub,
        map_sub, ← hg', map_incl]
      exact Submodule.sub_mem _ (h i 0) (BdR.plus_mem_fil _))
    exact ⟨C a + g, by rw [map_add, incl_C, hy, sub_add_cancel]⟩

end OAI.ArithmeticGeometry.Langlands.PlusSt
