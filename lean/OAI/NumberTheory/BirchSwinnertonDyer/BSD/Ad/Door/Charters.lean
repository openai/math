module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Bill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fields
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct

/-!
# Arithmetic bookkeeping for complex numbers

Extend actions and absolute values to all of ℂ.
For a family of complex numbers to lie in a common number field,
we test invariance under field endomorphisms of ℂ whose restriction to
algebraic numbers lies in some neighborhood of 1 (`hush` filter).

Also collect the log-costs of dividing by an integer (e.g. ramification index).
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open Filter Topology Plate Real

variable {g : GalAbs ℚ} {σ : ℂ →+* ℂ}

/-- σ extends a Galois element g. -/
@[expose] def Charter (g : GalAbs ℚ) (σ : ℂ →+* ℂ) : Prop :=
  ∀ x, σ (qbarComplex x) = qbarComplex (g x)

lemma exists_charter (g : GalAbs ℚ) : ∃ σ, Charter g σ := by
  have := countable_Qbar
  let f := qbarComplex.toRingHom
  let h := f.comp g.toRingEquiv.toRingHom
  obtain ⟨σ,hσ⟩ := complex_conjugate_embeddings f h f.injective h.injective
  exact ⟨σ.toRingHom,hσ⟩

def signet (g : GalAbs ℚ) := (exists_charter g).choose

lemma charter_signet (g : GalAbs ℚ) : Charter g (signet g) :=
  (exists_charter g).choose_spec

def hush : Filter (ℂ →+* ℂ) :=
  (𝓝 (1 : GalAbs ℚ)).bind fun g => 𝓟 {σ | Charter g σ}

lemma eventually_hush {P : (ℂ →+* ℂ) → Prop} :
    (∀ᶠ σ in hush, P σ) ↔ ∀ᶠ g in 𝓝 (1 : GalAbs ℚ), ∀ σ, Charter g σ → P σ := by
  simp [hush, eventually_bind, eventually_principal]

variable {x : ℂ}

lemma hush_fixed : (∀ᶠ σ in hush, σ x = x) ↔ x ∈ alg := by
  rw [eventually_hush]
  constructor
  · intro h
    refine alg_fixed.mpr fun σ => h.self_of_nhds σ.toRingEquiv.toRingHom fun y => ?_
    exact σ.commutes ⟨_, qbarComplex_mem_alg y⟩
  · intro hx
    obtain ⟨y,rfl⟩ := mem_alg_iff.mp hx
    filter_upwards [gal_eventually_eq (1 : GalAbs ℚ) y] with g hg σ hσ
    rw [hσ y, hg]; rfl

/-- Recover an algebraic number. -/
def recoup : ℂ → Qbar := Function.invFun qbarComplex

lemma recoup_apply (x : Qbar) : recoup (qbarComplex x) = x :=
  Function.leftInverse_invFun qbarComplex.injective x

lemma recoup_spec (hx : x ∈ alg) : qbarComplex (recoup x) = x := by
  obtain ⟨y,rfl⟩ := mem_alg_iff.mp hx
  rw [recoup_apply]

lemma Charter.recoup (h : Charter g σ) (hx : x ∈ alg) :
    qbarComplex (g (recoup x)) = σ x := by
  rw [← h, recoup_spec hx]

lemma hush_field {P : (ℂ →+* ℂ) → Prop} (h : ∀ᶠ σ in hush, P σ) :
    ∃ K : IntermediateField ℚ Qbar, FiniteDimensional ℚ K ∧
      ∀ x : ℂ, (∀ σ, P σ → σ x = x) → x ∈ alg ∧ recoup x ∈ K := by
  obtain ⟨K,hK,hb⟩ := (krullTopology_mem_nhds_one_iff ℚ Qbar _).mp (eventually_hush.mp h)
  refine ⟨K,hK, fun x hx => ?_⟩
  have ha := hush_fixed.mp (h.mono hx)
  refine ⟨ha,?_⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup K, IntermediateField.mem_fixedField_iff]
  intro g hg
  apply (show Function.Injective qbarComplex from qbarComplex.injective)
  rw [(charter_signet g).recoup ha, recoup_spec ha]
  exact hx _ (hb hg _ (charter_signet g))

lemma finite_signet {ι : Type*} {f : ι → ℂ}
    (h : ∀ᶠ σ in hush, ∀ i, σ (f i) = f i) :
    (Set.range fun g => fun i => signet g (f i)).Finite := by
  have ha (i : ι) : f i ∈ alg := hush_fixed.mp (h.mono fun _ h => h i)
  apply finite_range_gal
  intro g
  have ht : Tendsto (fun g' => g⁻¹*g') (𝓝 g) (𝓝 1) := by
    simpa using! (continuousAt_const (y := g⁻¹) (x := g)).mul continuousAt_id |>.tendsto
  filter_upwards [ht.eventually (eventually_hush.mp h)] with g' hg
  ext i : 1
  rw [← (charter_signet g').recoup (ha i), ← (charter_signet g).recoup (ha i)]
  apply congrArg
  suffices g.symm (g' (recoup (f i))) = recoup (f i) by
    exact g.symm_apply_eq.mp this
  exact qbarComplex.injective (((charter_signet (g⁻¹*g')).recoup (ha i)).trans
    ((hg _ (charter_signet _) i).trans (recoup_spec (ha i)).symm))

open scoped LocalNorm in
private lemma exists_abs (v : FPlace ℚ) :
    ∃ w : AbsoluteValue ℂ ℝ, IsNonarchimedean w ∧
      ∀ x, w (qbarComplex x) = v.absClosure x := by
  obtain ⟨e⟩ := Common.exists_equivComplex v.Completion
  let f := e.toRingHom.comp v.prolong.toRingHom
  have := countable_Qbar
  obtain ⟨σ,hσ⟩ := complex_conjugate_embeddings qbarComplex.toRingHom f
    qbarComplex.injective f.injective
  let j := e.symm.toRingHom.comp σ.toRingHom
  have hj (x : Qbar) : j (qbarComplex x) = v.prolong x :=
    (congrArg e.symm (hσ x)).trans (e.symm_apply_apply _)
  refine ⟨(NormedField.toAbsoluteValue _).comp j.injective, ?_, fun x => congrArg norm (hj x)⟩
  intro x y
  change ‖j (x+y)‖ ≤ _
  rw [map_add]
  exact IsUltrametricDist.norm_add_le_max _ _

def primeAbs : Place ℚ → AbsoluteValue ℂ ℝ
  | .finite v => (exists_abs v).choose
  | .infinite _ => NormedField.toAbsoluteValue ℂ

lemma primeAbs_qbar (v : Place ℚ) (x : Qbar) :
    primeAbs v (qbarComplex x) = v.absClosure x := by
  cases v with
  | finite v => exact (exists_abs v).choose_spec.2 _
  | infinite v => rw [Subsingleton.elim v ratInf]; rfl

def cash (v : Place ℚ) (g : GalAbs ℚ) : AbsoluteValue ℂ ℝ :=
  (primeAbs v).comp (signet g).injective

lemma cash_eq (v : Place ℚ) (g : GalAbs ℚ) (x : ℂ) :
    cash v g x = primeAbs v (signet g x) := by rfl

lemma cash_nonarch (v : FPlace ℚ) (g : GalAbs ℚ) :
    IsNonarchimedean (cash (.finite v) g) := by
  intro x y
  rw [cash_eq,map_add]
  exact (exists_abs v).choose_spec.1 _ _

lemma cash_arch (v : IPlace ℚ) (g : GalAbs ℚ) (x : ℂ) :
    cash (.infinite v) g x = ‖signet g x‖ := by rfl

lemma cash_arch_one (v : IPlace ℚ) (hx : x ∈ alg) :
    cash (.infinite v) 1 x = ‖x‖ := by
  rw [cash_arch, ← (charter_signet _).recoup hx]
  exact congrArg norm (recoup_spec hx)

lemma cash_qbar (v : Place ℚ) (g : GalAbs ℚ) (x : Qbar) :
    cash v g (qbarComplex x) = ab v g x := by
  rw [cash_eq, charter_signet g x, primeAbs_qbar, ab_eq]

lemma cash_cover (hx : x ∈ alg) :
    ∃ b : Bill, 0 ≤ b ∧ ∀ v g, cash v g x ≤ exp (b v) := by
  obtain ⟨y,rfl⟩ := mem_alg_iff.mp hx
  obtain ⟨b,hb,h⟩ := exists_cover y
  exact ⟨b,hb, fun v g => by rw [cash_qbar]; exact h v g⟩

lemma cash_natCast (v : Place ℚ) (g : GalAbs ℚ) (n : ℕ) :
    cash v g n = v.abs n := by
  have h := cash_qbar v g (n : Qbar)
  rw [map_natCast, ab_eq, map_natCast g] at h
  rw [h, ← v.absClosure_algebraMap, map_natCast (algebraMap ..)]

/-- Denominator budget for division by n, exact loss at finite places, zero infinite. -/
def duty (n : ℕ) : Bill :=
  log n • spike - Finsupp.ofSupportFinite _ (Place.hasFiniteSupport_log_norm (n : ℚ))

lemma duty_apply (n : ℕ) (v : Place ℚ) (g : GalAbs ℚ) :
    duty n v = log n * spike v - log (cash v g n) := by
  rw [cash_natCast]; rfl

lemma duty_fin (n : ℕ) (v : FPlace ℚ) (g : GalAbs ℚ) :
    duty n (.finite v) = -log (cash (.finite v) g n) := by
  rw [duty_apply _ _ g, spike_fin, mul_zero, zero_sub]

lemma duty_arch (n : ℕ) (v : IPlace ℚ) :
    duty n (.infinite v) = 0 := by
  rw [duty_apply _ _ 1, spike_inf, cash_arch, map_natCast, Complex.norm_natCast, mul_one, sub_self]

lemma duty_nonneg (n : ℕ) : 0 ≤ duty n := by
  intro v
  change 0 ≤ duty n v
  cases v with
  | finite v =>
    rw [duty_fin _ _ 1, Left.nonneg_neg_iff]
    exact log_nonpos (AbsoluteValue.nonneg ..)
      ((cash_nonarch v 1).apply_natCast_le_one (map_zero_le _ 1) (map_one _))
  | infinite => rw [duty_arch]

@[simp] lemma fee_duty (n : ℕ) : fee (duty n) = log n := by
  rw [duty, map_sub, map_smul, fee_spike, smul_eq_mul, mul_one, sub_eq_self, fee_eq]
  simpa only [Place.localDegree_rat,Nat.cast_one,one_mul] using! Place.product_formula_log (n : ℚ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
