module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Basic

/-!
# Charging degrees by pairing with flags

The scalar degree `pairDeg y` on cuts `U` is the pairing
`pair y (indic U)`; a charge adds that scalar degree times a coefficient.
This commutes with flag degree and preserves admissibility; closedness
is preserved; with nonnegative coefficients, so is supermodularity.

This file includes the algebra of combining, reindexing, and mapping charges.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

variable {L V W ι κ : Type*} [RankLat L] [Fintype ι] [Fintype κ]

/-- Scalar degree given by pairing with `y`. -/
def pairDeg (y : F L) : Deg L ℝ := .ofFun (fun U => pair y (indic U))

@[simp] lemma reg_pairDeg (y : F L) (U : L) : (pairDeg y).Reg U := trivial

lemma deg_pairDeg (y : F L) (U : L) : (pairDeg y).deg U = pair y (indic U) := rfl

private lemma pairDeg_fun (y : F L) :
    (pairDeg y).deg = fun U => pair (indic U) y := funext (fun _ => pair_comm ..)

@[simp] lemma adm_pairDeg (y x : F L) : (pairDeg y).Adm x where
  ae := .of_forall (fun _ => trivial)
  integrable := by
    change Integrable (layer (pairDeg y).deg x)
    rw [pairDeg_fun]
    exact integrable_layer_pair ..

@[simp] lemma fd_pairDeg (y x : F L) : (pairDeg y).fd x = pair y x := by
  rw [fd_eq_spread, pairDeg_fun]
  exact (spread_pair x y).trans (pair_comm ..)

lemma eBase_pairDeg (y : F L) : (pairDeg y).EBase where
  bot := trivial
  top := trivial
  sup _ _ := trivial
  inf _ _ := trivial
  deg_bot := by
    rw [deg_pairDeg, show indic (⊥ : L) = 0 from ind_bot, pair_zero_right]
  supermod {U V} _ _ := by
    simp only [pairDeg_fun,
      show indic (U ⊓ V) = indic U ⊓ indic V from ind_inf ..,
      show indic (U ⊔ V) = indic U ⊔ indic V from ind_sup ..]
    exact pair_supermod ..

lemma continuous_pairDeg (y : F L) : Continuous (pairDeg y).deg :=
  continuous_const.pair (show Continuous (indic : L → F L) from continuous_ind)

lemma eClosed_pairDeg (y : F L) : (pairDeg y).EClosed := by
  simp only [EClosed, reg_pairDeg, true_and]
  exact isClosed_le continuous_snd ((continuous_pairDeg y).comp continuous_fst)

omit [RankLat L] in
private lemma eq_degrees {d e : Deg L V} (hr : d.Reg = e.Reg)
    (he : ∀ U, d.deg U = e.deg U) : d = e :=
  congr (congrArg Deg.mk hr) (funext he)

section

variable [AddCommMonoid V] [Module ℝ V]
variable (d : Deg L V) (f : ι → F L) (a : ι → V)

lemma deg_charges (U : L) :
    (d.charges f a).deg U = d.deg U + ∑ i, pair (f i) (indic U) • a i := rfl

@[simp] lemma reg_charges (U : L) : (d.charges f a).Reg U ↔ d.Reg U := .rfl

@[simp] lemma finReg_charges (x : F L) :
    (d.charges f a).FinReg x ↔ d.FinReg x := .rfl

lemma deg_charge (y : F L) (b : V) (U : L) :
    (d.charge y b).deg U = d.deg U + pair y (indic U) • b := rfl

@[simp] lemma reg_charge (y : F L) (b : V) (U : L) :
    (d.charge y b).Reg U ↔ d.Reg U := .rfl

@[simp] lemma finReg_charge (y : F L) (b : V) (x : F L) :
    (d.charge y b).FinReg x ↔ d.FinReg x := .rfl

lemma charge_eq_charges (y : F L) (b : V) :
    d.charge y b = d.charges (fun _ : Unit => y) (fun _ => b) :=
  eq_degrees rfl (by intro U; simp [deg_charge, deg_charges])

@[simp] lemma charge_zero (y : F L) : d.charge y 0 = d :=
  eq_degrees rfl (by intro U; simp [deg_charge])

@[simp] lemma charge_zero_left (b : V) : d.charge 0 b = d :=
  eq_degrees rfl (by intro U; simp [deg_charge])

@[simp] lemma charges_zero : d.charges f (fun _ => 0) = d :=
  eq_degrees rfl (by intro U; simp [deg_charges])

@[simp] lemma charges_zero_left : d.charges (fun _ => 0) a = d :=
  eq_degrees rfl (by intro U; simp [deg_charges])

lemma charges_empty [IsEmpty ι] : d.charges f a = d :=
  eq_degrees rfl (by intro U; simp [deg_charges])

lemma charges_add (b : ι → V) :
    d.charges f (fun i => a i + b i) = (d.charges f a).charges f b :=
  eq_degrees rfl (by intro U; simp only [deg_charges, smul_add,
    Finset.sum_add_distrib, add_assoc])

lemma charges_sumElim (g : κ → F L) (b : κ → V) :
    d.charges (Sum.elim f g) (Sum.elim a b) = (d.charges f a).charges g b :=
  eq_degrees rfl (by intro U; simp [deg_charges, Fintype.sum_sum_type, add_assoc])

lemma charges_comm (g : κ → F L) (b : κ → V) :
    (d.charges f a).charges g b = (d.charges g b).charges f a :=
  eq_degrees rfl (by intro U; simp only [deg_charges]; exact add_right_comm ..)

lemma add_charges (e : Deg L V) (b : ι → V) :
    d.charges f a + e.charges f b = (d + e).charges f (fun i => a i + b i) :=
  eq_degrees rfl (by
    intro U
    have h (d e : Deg L V) : (d + e).deg U = d.deg U + e.deg U := rfl
    simp only [h, deg_charges, smul_add, Finset.sum_add_distrib]
    exact add_add_add_comm ..)

lemma charges_reindex (e : κ ≃ ι) :
    d.charges (fun j => f (e j)) (fun j => a (e j)) = d.charges f a :=
  eq_degrees rfl (by
    intro U
    rw [deg_charges, deg_charges, ← e.sum_comp (fun i => pair (f i) (indic U) • a i)])

lemma charges_dil {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) :
    d.charges (fun i => dil (r i) (f i)) a =
      d.charges f (fun i => r i • a i) :=
  eq_degrees rfl (by
    intro U
    simp only [deg_charges, pair_dil_left (hr _), ← mul_smul, mul_comm])

lemma charges_map [AddCommMonoid W] [Module ℝ W] (φ : V →ₗ[ℝ] W) :
    (d.charges f a).map φ = (d.map φ).charges f (fun i => φ (a i)) :=
  eq_degrees rfl (by
    intro U
    have h (d : Deg L V) : (d.map φ).deg U = φ (d.deg U) := rfl
    simp only [h, deg_charges, map_add, map_sum, map_smul])

variable {d}

lemma Same.charges {e : Deg L V} (h : d.Same e) :
    (d.charges f a).Same (e.charges f a) where
  iff := h.iff
  eq hU := by rw [deg_charges, deg_charges, h.eq hU]

variable [PartialOrder V] [IsOrderedAddMonoid V] [SMulPosMono ℝ V]
variable {a}

lemma Law.charges (h : d.Law) (ha : ∀ i, 0 ≤ a i) : (d.charges f a).Law where
  bot := h.bot
  inf := h.inf
  sup := h.sup
  deg_bot := by
    simp [deg_charges, h.deg_bot, show indic (⊥ : L) = 0 from ind_bot]
  supermod {x y} hx hy := by
    simp only [deg_charges]
    rw [add_add_add_comm]
    conv_rhs => rw [add_add_add_comm]
    simp only [← Finset.sum_add_distrib, ← add_smul]
    exact add_le_add (h.supermod hx hy) (Finset.sum_le_sum fun i _ =>
      smul_le_smul_of_nonneg_right
        ((eBase_pairDeg (f i)).supermod (reg_pairDeg _ x) (reg_pairDeg _ y)) (ha i))

lemma EBase.charges (h : d.EBase) (ha : ∀ i, 0 ≤ a i) : (d.charges f a).EBase :=
  ⟨h.toLaw.charges f ha, h.top⟩

lemma Law.charge (h : d.Law) (y : F L) {b : V} (hb : 0 ≤ b) : (d.charge y b).Law := by
  rw [charge_eq_charges]
  exact h.charges _ (fun _ => hb)

lemma EBase.charge (h : d.EBase) (y : F L) {b : V} (hb : 0 ≤ b) :
    (d.charge y b).EBase := by
  rw [charge_eq_charges]
  exact h.charges _ (fun _ => hb)

end

variable [NormedAddCommGroup V]
variable {d : Deg L V} (f : ι → F L) (a : ι → V)

lemma EClosed.plus [PartialOrder V] [IsOrderedAddMonoid V] (h : d.EClosed)
    {g : L → V} (hg : Continuous g) : (d.plus g).EClosed := by
  have hcont : Continuous (fun p : L × V => (p.1, p.2 - g p.1)) := by fun_prop
  change IsClosed {p : L × V | d.Reg p.1 ∧ p.2 ≤ d.deg p.1 + g p.1}
  simp only [← sub_le_iff_le_add]
  exact IsClosed.preimage hcont h

variable [NormedSpace ℝ V]

section
variable [PartialOrder V] [IsOrderedAddMonoid V]

lemma EClosed.charges (h : d.EClosed) : (d.charges f a).EClosed :=
  h.plus (continuous_finsetSum _ (fun i _ =>
    (continuous_pairDeg (f i)).smul (continuous_const (y := a i))))

lemma EClosed.charge (h : d.EClosed) (y : F L) (b : V) :
    (d.charge y b).EClosed := by
  rw [charge_eq_charges]
  exact h.charges ..

end

variable {x : F L}

lemma slab_charges (d : Deg L V) (f : ι → F L) (a : ι → V) (x : F L) :
    (d.charges f a).slab x = d.slab x + (fun t =>
      ∑ i, (pairDeg (f i)).slab x t • a i) := by
  funext t
  simp only [Pi.add_apply, slab, deg_charges, deg_pairDeg]
  by_cases ht : t ≤ 0
  · simp only [ite_eq_left ht, sub_smul, Finset.sum_sub_distrib]
    abel
  · simp only [ite_eq_right ht, sub_zero]

private lemma integrable_charges_aux (x : F L) :
    Integrable (fun t => ∑ i, (pairDeg (f i)).slab x t • a i) :=
  integrable_finsetSum _ (fun i _ => (adm_pairDeg (f i) x).integrable.smul_const (a i))

@[simp] lemma adm_charges : (d.charges f a).Adm x ↔ d.Adm x := by
  have h : Integrable ((d.charges f a).slab x) ↔ Integrable (d.slab x) := by
    rw [slab_charges]
    exact integrable_add_iff_integrable_left (integrable_charges_aux f a x)
  exact ⟨fun hx => ⟨hx.ae, h.mp hx.integrable⟩,
    fun hx => ⟨hx.ae, h.mpr hx.integrable⟩⟩

lemma Adm.charges (hx : d.Adm x) : (d.charges f a).Adm x := (adm_charges ..).mpr hx

@[simp] lemma adm_charge (y : F L) (b : V) : (d.charge y b).Adm x ↔ d.Adm x := by
  rw [charge_eq_charges, adm_charges]

lemma Adm.charge (hx : d.Adm x) (y : F L) (b : V) : (d.charge y b).Adm x :=
  (adm_charge ..).mpr hx

section
variable [CompleteSpace V]

lemma fd_charges_of_integrable (hx : Integrable (d.slab x)) :
    (d.charges f a).fd x = d.fd x + ∑ i, pair (f i) x • a i := by
  rw [fd, slab_charges, integral_add' hx (integrable_charges_aux f a x),
    integral_finsetSum _ (fun i _ =>
      (adm_pairDeg (f i) x).integrable.smul_const (a i))]
  refine congrArg (d.fd x + ·) (Finset.sum_congr rfl (fun i _ => ?_))
  rw [integral_smul_const, ← fd, fd_pairDeg]

lemma Adm.fd_charges (hx : d.Adm x) :
    (d.charges f a).fd x = d.fd x + ∑ i, pair (f i) x • a i :=
  fd_charges_of_integrable f a hx.integrable

lemma Adm.fd_charge (hx : d.Adm x) (y : F L) (b : V) :
    (d.charge y b).fd x = d.fd x + pair y x • b := by
  rw [charge_eq_charges, hx.fd_charges]
  simp

end

/-- Error coefficient controlling the change in a charged flag degree. -/
def chargeError (g : ι → F L) (b : ι → V) :=
  ∑ i, (‖a i‖ * dist (f i) (g i) + dist (a i) (b i) * size (g i))

variable (g : ι → F L) (b : ι → V)

omit [NormedSpace ℝ V] in
@[fun_prop] lemma continuous_chargeError {X : Type*} [TopologicalSpace X]
    {f g : X → ι → F L} {a b : X → ι → V}
    (hf : Continuous f) (ha : Continuous a) (hg : Continuous g) (hb : Continuous b) :
    Continuous (fun x => chargeError (f x) (a x) (g x) (b x)) := by
  unfold chargeError size
  fun_prop

omit [NormedSpace ℝ V] in
lemma chargeError_nonneg : 0 ≤ chargeError f a g b :=
  Finset.sum_nonneg (fun _ _ => add_nonneg (mul_nonneg (norm_nonneg _) dist_nonneg)
    (mul_nonneg dist_nonneg (size_nonneg _)))

omit [NormedSpace ℝ V] in
lemma chargeError_zero :
    chargeError f a (fun _ => 0) b = ∑ i, ‖a i‖ * size (f i) := by
  simp [chargeError, size]

omit [NormedSpace ℝ V] in
@[simp] lemma chargeError_self : chargeError f a f a = 0 := by
  simp [chargeError]

lemma dist_charge_sum_le (x : F L) :
    dist (∑ i, pair (f i) x • a i) (∑ i, pair (g i) x • b i)
      ≤ chargeError f a g b * size x := by
  unfold chargeError
  rw [Finset.sum_mul, dist_eq_norm, ← Finset.sum_sub_distrib]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← dist_eq_norm, add_mul]
  refine (dist_triangle _ (pair (g i) x • a i) _).trans (add_le_add ?_ ?_)
  · rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm _ ‖a i‖, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_pair_sub_left ..) (norm_nonneg _)
  · rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, ← dist_eq_norm,
      mul_comm _ (dist (a i) _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_pair_le ..) dist_nonneg

variable (d)

lemma dist_deg_charges_le (U : L) :
    dist ((d.charges f a).deg U) ((d.charges g b).deg U)
      ≤ chargeError f a g b * √(total L) := by
  rw [deg_charges, deg_charges, dist_add_left]
  have hsq : size (indic U) ^ 2 = len U := size_sq_ind ..
  exact (dist_charge_sum_le ..).trans (mul_le_mul_of_nonneg_left
    (Real.le_sqrt_of_sq_le (hsq.le.trans (len_le_total _))) (chargeError_nonneg ..))

lemma dist_deg_charge_sum_le (U : L) :
    dist ((d.charges f a).deg U) (d.deg U) ≤ (∑ i, ‖a i‖ * size (f i)) * √(total L) := by
  simpa only [charges_zero_left, chargeError_zero] using
    dist_deg_charges_le d f a (fun _ => 0) a U

variable {d}

lemma Adm.dist_fd_charges_le [CompleteSpace V] (hx : d.Adm x) :
    dist ((d.charges f a).fd x) ((d.charges g b).fd x)
      ≤ chargeError f a g b * size x := by
  rw [hx.fd_charges, hx.fd_charges, dist_add_left]
  exact dist_charge_sum_le ..

lemma Adm.dist_fd_charge_sum_le [CompleteSpace V] (hx : d.Adm x) :
    dist ((d.charges f a).fd x) (d.fd x) ≤ (∑ i, ‖a i‖ * size (f i)) * size x := by
  simpa only [charges_zero_left, chargeError_zero] using
    hx.dist_fd_charges_le f a (fun _ => 0) a

variable {d : Deg L ℝ}

lemma bdd_charges (a : ι → ℝ)
    (h : ∃ C : ℝ, ∀ ⦃U⦄, d.Reg U → d.deg U ≤ C) :
    ∃ C : ℝ, ∀ ⦃U⦄, (d.charges f a).Reg U → (d.charges f a).deg U ≤ C := by
  obtain ⟨C,hC⟩ := h
  refine ⟨(∑ i, ‖a i‖ * size (f i)) * √(total L) + C, fun U hU => ?_⟩
  have h := dist_deg_charge_sum_le d f a U
  rw [Real.dist_eq] at h
  exact (sub_le_iff_le_add.mp (le_of_abs_le h)).trans (add_le_add le_rfl (hC hU))

lemma Good.charges (h : d.Good) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (d.charges f a).Good where
  toLaw := h.toLaw.charges f ha
  closed := EClosed.charges f a h.closed
  bdd := bdd_charges f a h.bdd

lemma Good.charge (h : d.Good) (y : F L) {b : ℝ} (hb : 0 ≤ b) :
    (d.charge y b).Good := by
  rw [charge_eq_charges]
  exact h.charges _ (fun _ => hb)

lemma FullOn.charges {U : L} (h : d.FullOn U) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (d.charges f a).FullOn U where
  toGood := h.toGood.charges f ha
  top := h.top
  le := h.le

lemma FullOn.charge {U : L} (h : d.FullOn U) (y : F L) {b : ℝ} (hb : 0 ≤ b) :
    (d.charge y b).FullOn U := by
  rw [charge_eq_charges]
  exact h.charges _ (fun _ => hb)

end OAI.NumberTheory.BSD.RADCOM.Deg
