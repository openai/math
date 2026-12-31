module

public import OAI.LieTheory.Langlands.RootAPI
import OAI.LieTheory.Langlands.SubTor.Chamber.WeylDet
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weyl integration

A slight variation to use the change of variables theorem for maps `G → G`:

* choose `τ : G → T`, equivariant for right translation by the torus,
  piecewise smooth;
* consider `φ x = x (τ x) x⁻¹`. Its absolute Jacobian is the Weyl determinant;
* Haar-distributed `x` gives the product law on `G/T × T` via this `τ`;
* using the area formula, for a.e. `y` all preimages `x` under `φ`
  have `τ x` generating a dense subgroup; then there are exactly `|W|` of them.
-/

open MeasureTheory MeasureTheory.Measure Function

open scoped ENNReal

universe u
noncomputable section

namespace OAI.LieTheory.Langlands.SubTor.Chamber

open MeasureTheory.Langlands NumberTheory.Langlands

variable {G : Type u} [Group G] [TopologicalSpace G] [IsCompactLie G] {T : SubTor G}

private def act (p : G × T.S) := p.1 * p.2.val * p.1⁻¹

private def phi (τ : G → T.S) (x : G) := act (x, τ x)

omit [IsCompactLie G] in
private lemma act_mul (x : G) (s t : T.S) :
    act (x * s.val, t) = act (x, t) := by
  have e : s.val * t.val = t.val * s.val := congrArg Subtype.val (mul_comm s t)
  dsimp [act]
  rw [mul_assoc x, e]
  group

private def Equivariant (τ : G → T.S) := ∀ x (s : T.S), τ (x * s.val) = τ x * s

variable {τ : G → T.S}

section Fibers

omit [IsCompactLie G] in
private lemma onto (hτ : Equivariant τ) (y : G) (t : T.S) (h : IsConj y t.val) :
    ∃ x, phi τ x = y ∧ τ x = t := by
  obtain ⟨a, ha⟩ := isConj_iff.mp h.symm
  let s := (τ a)⁻¹ * t
  have e : τ (a * s.val) = t := by rw [hτ, mul_inv_cancel_left]
  exact ⟨a * s.val, by rw [phi, e, act_mul]; exact ha, e⟩

variable [RootGeometry.{u}]

private lemma orbit_inj (t : T.S) (hd : DenseRange (fun n : ℤ ↦ t ^ n)) :
    Injective (fun w : T.W ↦ T.onS w t) := by
  intro w w' e
  dsimp only at e
  have he s : T.onS w s = T.onS w' s :=
    hd.induction_on s (isClosed_eq (T.onS w).continuous (T.onS w').continuous)
      (fun n ↦ by rw [map_zpow, map_zpow, e])
  apply Subtype.ext
  apply DFunLike.ext
  intro x
  apply Subtype.ext
  apply LieAlg.eq_of_exp_smul
  intro r
  have h := he (T.exp (r • x))
  rw [T.onS_exp, T.onS_exp, map_smul, map_smul] at h
  simpa only [T.coe_exp] using! congrArg Subtype.val h

variable [ConnectedSpace G]

private lemma fiber_inj (hT : T.IsMax) (hτ : Equivariant τ) (x a : G)
    (hd : DenseRange (fun n : ℤ ↦ τ x ^ n))
    (e : phi τ x = phi τ a) (ht : τ a = τ x) : a = x := by
  unfold phi at e
  rw [ht] at e
  have hc : Commute (τ x).val (x⁻¹ * a) := by
    dsimp [act] at e
    simpa [Commute, SemiconjBy, mul_assoc] using congrArg (fun g ↦ x⁻¹ * g * a) e
  have he (s : T.S) : s.val * (x⁻¹ * a) = (x⁻¹ * a) * s.val :=
    hd.induction_on s
      (isClosed_eq (continuous_subtype_val.mul continuous_const)
        (continuous_const.mul continuous_subtype_val))
      (fun n ↦ hc.zpow_left n)
  have hm : x⁻¹ * a ∈ T.S := by
    rw [← hT.centralizer_eq]
    exact Subgroup.mem_centralizer_iff.mpr fun g hg ↦ he ⟨g, hg⟩
  let s : T.S := ⟨_, hm⟩
  have es : x * s.val = a := mul_inv_cancel_left x a
  have s1 : s = 1 := mul_left_cancel (a := τ x) (by rw [← hτ, es, ht, mul_one])
  simpa [s1] using es.symm

private lemma fiber [MeasurableSpace G] [BorelSpace G] (hT : T.IsMax) (hτ : Equivariant τ) (y : G)
    (hd : ∀ x, phi τ x = y → DenseRange (fun n : ℤ ↦ τ x ^ n)) :
    count (phi τ ⁻¹' {y}) = Nat.card T.W := by
  obtain ⟨t, ht⟩ := hT.exists_isConj y
  have dt : DenseRange (fun n : ℤ ↦ t ^ n) := by
    obtain ⟨x, hx, e⟩ := onto hτ y t ht
    rw [← e]
    exact hd x hx
  choose f hf he using (fun w : T.W ↦ onto hτ y (T.onS w t)
    (ht.trans ((hT.isConj_iff ..).mpr ⟨w, rfl⟩)))
  have hi : Injective f := fun w w' e ↦ orbit_inj t dt (by dsimp only; rw [← he, ← he, e])
  have e : phi τ ⁻¹' {y} = f '' Set.univ := by
    refine Set.Subset.antisymm ?_ (Set.image_subset_iff.mpr fun w _ ↦ hf w)
    intro x hx
    change phi τ x = y at hx
    obtain ⟨w, hw⟩ := (hT.isConj_iff t (τ x)).mp
      (ht.symm.trans (isConj_iff.mpr ⟨x, hx⟩).symm)
    exact ⟨w, trivial, fiber_inj hT hτ x _ (hd x hx) (hx.trans (hf w).symm) ((he w).trans hw)⟩
  let : MeasurableSpace T.W := ⊤
  have : MeasurableSingletonClass T.W := ⟨fun _ ↦ trivial⟩
  rw [e, count_injective_image hi, count_univ, ENat.card_eq_coe_natCard]
  simp

end Fibers

variable [MeasurableSpace G] [BorelSpace G]

private lemma transfer (hτ : Equivariant τ) (hm : Measurable τ)
    {f : G × T.S → ℝ≥0∞} (hf : Measurable f)
    (he : ∀ (x : G) (s t : T.S), f (x * s.val, t) = f (x, t)) :
    ∫⁻ x, f (x, τ x) ∂haarProb G =
      ∫⁻ x, ∫⁻ t, f (x, t) ∂haarProb T.S ∂haarProb G := by
  have h (s : T.S) :
      ∫⁻ x, f (x, τ x * s) ∂haarProb G = ∫⁻ x, f (x, τ x) ∂haarProb G := by
    conv_rhs => rw [← lintegral_mul_right_eq_self _ s.val]
    unfold Equivariant at hτ
    simp_rw [he, hτ]
  have h' (x : G) :
      ∫⁻ s, f (x, τ x * s) ∂haarProb T.S = ∫⁻ t, f (x, t) ∂haarProb T.S :=
    lintegral_mul_left_eq_self (fun t ↦ f (x, t)) _
  simp_rw [← h']
  rw [lintegral_lintegral_swap]
  · simp [h]
  · exact (hf.comp (measurable_fst.prodMk
      ((hm.comp measurable_fst).mul measurable_snd))).aemeasurable

private lemma preserving (hτ : Equivariant τ) (hm : Measurable τ) :
    MeasurePreserving τ (haarProb G) (haarProb T.S) := by
  refine ⟨hm, ?_⟩
  ext s hs
  have hi : Measurable (s.indicator (fun _ ↦ 1 : T.S → ℝ≥0∞)) := measurable_const.indicator hs
  have e := transfer hτ hm (hi.comp measurable_snd) (fun _ _ _ ↦ rfl)
  simp only [comp_apply] at e
  rw [← lintegral_map hi hm] at e
  simpa [lintegral_indicator hs] using e

private lemma meas_act : Measurable (act (T := T)) :=
  (measurable_fst.mul (measurable_subtype_coe.comp measurable_snd)).mul measurable_fst.inv

private lemma meas_phi (hm : Measurable τ) : Measurable (phi τ) :=
  meas_act.comp (measurable_id.prodMk hm)

private lemma transfer_map (hτ : Equivariant τ) (hm : Measurable τ)
    {j : T.S → ℝ≥0∞} (hj : Measurable j) :
    Measure.map act ((haarProb G).prod ((haarProb T.S).withDensity j)) =
      Measure.map (phi τ) ((haarProb G).withDensity (j ∘ τ)) := by
  ext s hs
  let f : G × T.S → ℝ≥0∞ := (act ⁻¹' s).indicator (j ∘ Prod.snd)
  have hf : Measurable f := (hj.comp measurable_snd).indicator (hs.preimage meas_act)
  have he (x : G) (a t : T.S) : f (x * a.val, t) = f (x, t) := by
    classical
    simp [f, Set.indicator, act_mul]
  rw [Measure.map_apply meas_act hs, Measure.map_apply (meas_phi hm) hs,
    Measure.prod_apply (hs.preimage meas_act),
    withDensity_apply _ (hs.preimage (meas_phi hm)),
    ← lintegral_indicator (hs.preimage (meas_phi hm))]
  change _ = ∫⁻ x, f (x, τ x) ∂haarProb G
  rw [transfer hτ hm hf he]
  refine lintegral_congr fun x ↦ ?_
  have hx : MeasurableSet (Prod.mk x ⁻¹' (act ⁻¹' s) : Set T.S) :=
    (hs.preimage meas_act).preimage (measurable_const.prodMk measurable_id)
  rw [withDensity_apply _ hx, ← lintegral_indicator hx]
  rfl

variable (C : T.Chamber)

private abbrev density (t : T.S) := ENNReal.ofReal (C.jacobian t)

omit [IsCompactLie G] in
private lemma meas_density : Measurable C.density :=
  (continuous_finsetProd _ (fun a _ ↦
    (continuous_const.sub (T.char a).continuous).norm.pow 2)).measurable.ennreal_ofReal

variable [ConnectedSpace G] [RootGeometry.{u}]

private lemma map_conj_aux (hT : T.IsMax) :
    Measure.map act ((haarProb G).prod ((haarProb T.S).withDensity C.density)) =
      (Nat.card T.W : ENNReal) • haarProb G := by
  obtain ⟨τ, hm, hτ, s, hs, ms, hd⟩ := LieAlg.exists_slice T.S
  have area : AreaOn (haarProb G) (phi τ) (C.density ∘ τ) Set.univ := by
    refine AreaOn.cover (meas_phi hm) hs.symm.subset ms (fun i ↦ ?_)
    obtain ⟨F, e, d⟩ := hd i
    refine LieAlg.areaOn _ (F := fun x ↦ x * F x * x⁻¹)
      (meas_phi hm) (C.meas_density.comp hm) (ms i) ?_ (fun x hx ↦ ?_)
    · intro x hx
      exact congrArg (fun g ↦ x * g * x⁻¹) (e hx)
    · obtain ⟨_, hf, hL⟩ := d x hx
      exact C.hasJac hT hf hL (τ x) (e hx)
  rw [transfer_map hτ hm C.meas_density]
  apply AreaOn.map_eq (meas_phi hm) area
  filter_upwards [area.ae_all
    ((preserving hτ hm).quasiMeasurePreserving.ae T.ae_dense_zpow)] with y hy
  exact fiber hT hτ y hy

private lemma weyl_aux (hT : T.IsMax)
    {f : G → ℂ} (hf : Continuous f) (hc : ∀ g x, f (g * x * g⁻¹) = f x) :
    (Nat.card T.W : ℂ) * ∫ x, f x ∂haarProb G =
    ∫ t : T.S, (C.jacobian t : ℂ) * f t.val ∂haarProb T.S := by
  have h : (Nat.card T.W : ℂ) * ∫ x, f x ∂haarProb G =
      ∫ x, f x ∂((Nat.card T.W : ENNReal) • haarProb G) := by
    simp [integral_smul_measure]
  rw [h, ← C.map_conj_aux hT, integral_map meas_act.aemeasurable hf.aestronglyMeasurable]
  simp_rw [act, hc]
  rw [integral_fun_snd (fun t : T.S ↦ f t.val),
    integral_withDensity_eq_integral_toReal_smul C.meas_density
      (Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
  simp [density, ENNReal.toReal_ofReal (C.jacobian_nonneg _), Complex.real_smul]

end OAI.LieTheory.Langlands.SubTor.Chamber

namespace OAI.LieTheory.Langlands

public lemma rootTheoryFor [RootGeometry.{u}]
    (G : Type u) [Group G] [TopologicalSpace G] : RootTheory.For G where
  map_conj C hT _ _ := C.map_conj_aux hT
  weyl_integration C hT _ _ _ := C.weyl_aux hT

end OAI.LieTheory.Langlands
