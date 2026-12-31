module

public import OAI.NumberTheory.Langlands.PlacesAction
public import Mathlib.RingTheory.RamificationInertia.Basic

/-!
# Relative ramification indices, inertia degrees; unramified places
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain

namespace OAI.NumberTheory.Langlands.FinPlace

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field M] [NumberField M] [Algebra K L]
  {v : FinPlace K} {w : FinPlace L}

/-- Compatibility with `LiesOver`. -/
lemma liesOver_iff :
    w.asIdeal.LiesOver v.asIdeal ↔ w.restrict (algebraMap K L) = v :=
  ⟨fun h => HeightOneSpectrum.asIdeal_injective h.1.symm, by rintro rfl; exact ⟨rfl⟩⟩

variable (K w)

/-- Relative ramification index. -/
def ramIdx : ℕ := w.asIdeal.ramificationIdx (𝓞 K)

/-- Relative inertia degree. -/
def inertiaDeg : ℕ := w.asIdeal.inertiaDeg (𝓞 K)

lemma ramIdx_pos : 0 < w.ramIdx K := Ideal.ramificationIdx_pos ..

lemma inertiaDeg_pos : 0 < w.inertiaDeg K := Ideal.inertiaDeg_pos ..

omit [NumberField K] [NumberField L] in
instance : SMulCommClass Gal(L/K) (𝓞 K) (𝓞 L) where
  smul_comm σ x y := by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
    congr 1
    exact Subtype.ext (σ.commutes (x : K))

section
omit [NumberField K]

@[simp] lemma ramIdx_smul (σ : Gal(L/K)) : (σ • w).ramIdx K = w.ramIdx K := by
  rw [ramIdx, ramIdx, asIdeal_smul, Ideal.ramificationIdx_smul]

@[simp] lemma inertiaDeg_smul (σ : Gal(L/K)) : (σ • w).inertiaDeg K = w.inertiaDeg K := by
  rw [inertiaDeg, inertiaDeg, asIdeal_smul, Ideal.inertiaDeg_smul]

end

variable {K w}

lemma q_pow_inertiaDeg (h : w.restrict (algebraMap K L) = v) :
    v.q ^ w.inertiaDeg K = w.q :=
  haveI := liesOver_iff.mpr h
  Ideal.absNorm_pow_inertiaDeg ..

lemma ramIdx_eq_multiplicity (h : w.restrict (algebraMap K L) = v) :
    w.ramIdx K =
      multiplicity w.asIdeal (v.asIdeal.map (algebraMap (𝓞 K) (𝓞 L))) :=
  haveI := liesOver_iff.mpr h
  Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _
    (Ideal.map_ne_bot_of_ne_bot v.ne_bot)

section Tower

variable (K) [Algebra K M] [Algebra L M] [IsScalarTower K L M] {z : FinPlace M}
  (h : z.restrict (algebraMap L M) = w)

include h
omit [NumberField K]

lemma ramIdx_tower : z.ramIdx K = w.ramIdx K * z.ramIdx L :=
  haveI := liesOver_iff.mpr h
  Ideal.ramificationIdx_tower ..

lemma inertiaDeg_tower : z.inertiaDeg K = w.inertiaDeg K * z.inertiaDeg L :=
  haveI := liesOver_iff.mpr h
  Ideal.inertiaDeg_tower ..

end Tower

lemma absRamIdx_eq (w : FinPlace L) :
    w.absRamIdx = w.asIdeal.ramificationIdx ℤ := by
  let p : Ideal ℤ := Ideal.span {(w.p.val : ℤ)}
  have hp0 : p ≠ ⊥ :=
    mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr w.p.property.ne_zero)
  have hp : p.IsMaximal :=
    ((Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr w.p.property.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp w.p.property)).isMaximal hp0
  have : w.asIdeal.LiesOver p := by
    constructor
    apply hp.eq_of_le Ideal.IsPrime.ne_top'
    simpa only [p, Ideal.span_singleton_le_iff_mem, Ideal.mem_under, map_natCast]
      using w.p_mem
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity p _
    (Ideal.map_ne_bot_of_ne_bot hp0)]
  simp only [absRamIdx, p, Ideal.map_span, Set.image_singleton, map_natCast]

lemma absRamIdx_mul (h : w.restrict (algebraMap K L) = v) :
    v.absRamIdx * w.ramIdx K = w.absRamIdx := by
  have := liesOver_iff.mpr h
  rw [v.absRamIdx_eq, w.absRamIdx_eq, Ideal.ramificationIdx_tower v.asIdeal w.asIdeal]
  rfl

lemma resDeg_mul (h : w.restrict (algebraMap K L) = v) :
    v.resDeg * w.inertiaDeg K = w.resDeg := by
  subst v
  have h := q_pow_inertiaDeg (K := K) (w := w) rfl
  rw [q_eq, q_eq, p_restrict, ← pow_mul] at h
  exact (pow_right_strictMono₀ w.p.property.one_lt).injective h

variable (v L)

/-- Finite places above `v` in terms of ideals. -/
def equivPrimesOver :
    {w : FinPlace L // w.restrict (algebraMap K L) = v} ≃ v.asIdeal.primesOver (𝓞 L) where
  toFun w := ⟨w.1.asIdeal, w.1.isPrime, liesOver_iff.mpr w.2⟩
  invFun P := ⟨⟨P, P.2.1, by
    have := P.2.2
    exact Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P.1⟩, liesOver_iff.mp P.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma finrank_integers (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] :
    Module.finrank (𝓞 K) (𝓞 L) = Module.finrank K L :=
  (IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L).symm

lemma sum_ramIdx_mul_inertiaDeg :
    ∑ w : {w : FinPlace L // w.restrict (algebraMap K L) = v},
      w.1.ramIdx K * w.1.inertiaDeg K = Module.finrank K L := by
  rw [← finrank_integers, ← Ideal.sum_ramification_inertia_eq_finrank v.asIdeal]
  exact Fintype.sum_equiv (v.equivPrimesOver L) _ _ (fun _ => rfl)

/-- `v` is unramified in `L`. -/
def Unram : Prop :=
  ∀ w : FinPlace L, w.restrict (algebraMap K L) = v → w.ramIdx K = 1

end OAI.NumberTheory.Langlands.FinPlace
