module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusField
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.X.GeoAtlasAppend
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.X.GeoAtlasAppendEquiv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMass -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusAlg -- internal
import Mathlib.MeasureTheory.Integral.Prod

-- internal

/-!
# Changing dimension for torus fields

Products are identified using `X.append`. We record:
* Haar/Fourier product formulas (`μ_append`, `fc_append`, …)
* lifting a field, or averaging out some variables (no Sobolev loss)
* fixing the last e variables: if s > e/2, the slice is bounded at order
  s − e/2 (`Bd.trace_snd`; also swapped versions and `Bd.trace_cons`).
  This is a pointwise trace for continuous fields; we needn't assume
  s above half the *total* dimension. Indeed for each frequency k in
  the first block, we perform Fourier inversion in the second block.
  `trace_sum` gives the key bound: the ℓ¹-in-second-frequency sum is
  controlled in weighted ℓ²-in-k. First work on finite rectangles,
  using Cauchy–Schwarz with the weight ratio; its squared cost summed
  in the second frequency is uniformly bounded in k by `sumBd_brR`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

open MeasureTheory

public section
noncomputable section
set_option autoImplicit false

variable {d : ℕ} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : ℕ} {s r : ℝ}

open Set Filter
open scoped Real Topology ComplexConjugate

-- begin internal

private lemma volume_reindex {ι κ : Type} [Fintype ι] [Fintype κ] (σ : ι ≃ κ) :
    MeasurePreserving (fun x : κ → ℝ => x ∘ σ) volume volume := by
  exact volume_preserving_arrowCongr' σ.symm (.refl ℝ) (MeasurePreserving.id _)

-- end internal

lemma μ_reindex (σ : Fin d ≃ Fin e) :
    MeasurePreserving (fun x => x ∘ σ) (μ e) (μ d) := /-impl-/ by
  have h := (volume_reindex σ).restrict_preimage (measurableSet_cube d)
  have eq : (fun x => x ∘ σ) ⁻¹' cube d = cube e := Set.ext fun x =>
    ⟨fun h i => by obtain ⟨j, rfl⟩ := σ.surjective i; exact h j, fun h i => h (σ i)⟩
  rw [eq] at h
  unfold μ
  have : e = d := by simpa using Fintype.card_congr σ.symm
  rw [show cvol e = cvol d from congrArg _ this]
  exact h.smul_measure _

-- begin internal

private lemma dot_reindex (σ : Fin d ≃ Fin e) (x y : X e) :
    dotProduct (x ∘ σ) (y ∘ σ) = dotProduct x y :=
  σ.sum_comp (fun i => x i * y i)

-- end internal

lemma wt_reindex (σ : Fin d ≃ Fin e) (k : Z e) : wt (k ∘ σ) = wt k := /-impl-/ by
  change brR 1 (lat k ∘ σ) = brR 1 (lat k)
  rw [brR, brR, dot_reindex]

lemma fc_reindex (σ : Fin d ≃ Fin e) (f : X d → ℂ) (k : Z e) :
    fc (fun x => f (x ∘ σ)) k = fc f (k ∘ σ) := /-impl-/ by
  have emb : MeasurableEmbedding (fun x : X e => x ∘ σ) :=
    (MeasurableEquiv.arrowCongr' σ.symm (.refl ℝ)).measurableEmbedding
  rw [fc, fc, ← (μ_reindex σ).integral_comp emb]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change wave (-lat k) x * _ = wave ((-lat k) ∘ σ) (x ∘ σ) * _
  rw [wave, wave, dot_reindex]

-- begin internal

private lemma bd_restrict {u : D d} {v : D e} (hu : (tor d).Bd s u r)
    {i : Z e → Z d} (hi : Function.Injective i) (hw : ∀ k, wt (i k) = wt k)
    (eq : ∀ k, v k = u (i k)) : (tor e).Bd s v r := by
  rw [bd_tor_iff] at hu ⊢
  exact ⟨hu.nonneg, fun F => by
    simpa only [Finset.sum_map, Function.Embedding.coeFn_mk, hw, eq]
      using hu.sums (F.map ⟨i, hi⟩)⟩

-- end internal

/-- Reindex variables. -/
lemma Bd.reindex {f : X d → E} (h : Bd s f r) (σ : Fin d ≃ Fin e) :
    Bd s (fun x => f (fun i => x (σ i))) r := /-impl-/ by
  refine bd_of_proj (fun x k => h.has.per (x ∘ σ) (k ∘ σ))
    (h.has.cont.comp (continuous_pi (fun i => continuous_apply _))) (fun L hL => ?_)
  exact bd_restrict (h.proj_unit hL) (Function.Surjective.injective_comp_right σ.surjective)
    (wt_reindex σ) (fc_reindex σ (fun x => L (f x)))

lemma volume_append (d e : ℕ) :
    MeasurePreserving (fun p : X d × X e => X.append p.1 p.2)
      (volume.prod volume) volume := /-impl-/ by
  have h := volume_measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Fin d ⊕ Fin e => ℝ)
  let σ : Fin d ⊕ Fin e ≃ Fin (d+e) := finSumFinEquiv
  convert! (volume_reindex σ.symm).comp h using 1
  funext p i
  obtain ⟨j, rfl⟩ := σ.surjective i
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  cases j with
  | inl j => exact X.append_left ..
  | inr j => exact X.append_right ..

lemma append_cube (x : X d) (y : X e) :
    X.append x y ∈ cube (d+e) ↔ x ∈ cube d ∧ y ∈ cube e := /-impl-/ by
  simp only [cube, mem_ofPred_eq, Fin.forall_fin_add, X.append_left, X.append_right]

lemma μ_append (d e : ℕ) :
    MeasurePreserving (fun p : X d × X e => X.append p.1 p.2)
      ((μ d).prod (μ e)) (μ (d+e)) := /-impl-/ by
  have h := (volume_append d e).restrict_preimage (measurableSet_cube _)
  rw [show _ ⁻¹' cube (d+e) = cube d ×ˢ cube e from Set.ext (fun p => append_cube p.1 p.2)] at h
  have c : cvol (d+e) = cvol d * cvol e := by simp [cvol, pow_add, mul_comm]
  unfold μ
  rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_restrict,
    smul_smul, c, ENNReal.ofReal_mul (by unfold cvol; positivity)]
  exact h.smul_measure _

lemma measurableEmbedding_append (d e : ℕ) :
    MeasurableEmbedding (fun p : X d × X e => X.append p.1 p.2) := /-impl-/
  (X.appendEquiv d e).toHomeomorph.measurableEmbedding

lemma dot_append (x x' : X d) (y y' : X e) :
    dotProduct (X.append x y) (X.append x' y') = dotProduct x x' + dotProduct y y' := /-impl-/ by
  simp only [dotProduct, Fin.sum_univ_add, X.append_left, X.append_right]

lemma lat_append (k : Z d) (l : Z e) :
    lat (Fin.append k l) = X.append (lat k) (lat l) := /-impl-/ by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [lat, X.append]

lemma wave_append (x x' : X d) (y y' : X e) :
    wave (X.append x y) (X.append x' y') = wave x x' * wave y y' := /-impl-/ by
  unfold wave
  rw [dot_append, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma step_append (k : Z d) (l : Z e) :
    step (Fin.append k l) = X.append (step k) (step l) := /-impl-/ by
  unfold step
  rw [lat_append, X.append_smul]

lemma wt_append (k : Z d) (l : Z e) :
    wt (Fin.append k l) = brR (wt k) (lat l) := /-impl-/ by
  change brR 1 _ = _
  rw [lat_append, brR, brR, dot_append, ← add_assoc]
  rw [wt, br, sq_brR]

lemma wt_append_zero (k : Z d) : wt (Fin.append k (0 : Z e)) = wt k := /-impl-/ by
  rw [wt_append, lat_zero, brR_zero, abs_of_pos (wt_pos k)]

lemma integral_μ_append {g : X (d+e) → E} (hg : Integrable g (μ (d+e))) :
    ∫ z, g z ∂μ (d+e) = ∫ x, ∫ y, g (X.append x y) ∂μ e ∂μ d := /-impl-/ by
  rw [← (μ_append d e).integral_comp (measurableEmbedding_append ..)]
  exact integral_prod _ ((μ_append d e).integrable_comp_of_integrable hg)

lemma integral_μ_append_symm {g : X (d+e) → E} (hg : Integrable g (μ (d+e))) :
    ∫ z, g z ∂μ (d+e) = ∫ y, ∫ x, g (X.append x y) ∂μ d ∂μ e := /-impl-/ by
  rw [← (μ_append d e).integral_comp (measurableEmbedding_append ..)]
  exact integral_prod_symm _ ((μ_append d e).integrable_comp_of_integrable hg)

lemma fc_append {g : X (d+e) → ℂ} (hg : Integrable g (μ (d+e))) (k : Z d) (l : Z e) :
    fc g (Fin.append k l) = fc (fun x => fc (fun y => g (X.append x y)) l) k := /-impl-/ by
  rw [fc, integral_μ_append (integrable_wave_mul hg _), lat_append, ← X.append_neg]
  simp only [fc, wave_append, mul_assoc, integral_const_mul]

lemma fc_append_symm {g : X (d+e) → ℂ} (hg : Integrable g (μ (d+e))) (k : Z d) (l : Z e) :
    fc g (Fin.append k l) = fc (fun y => fc (fun x => g (X.append x y)) k) l := /-impl-/ by
  rw [fc, integral_μ_append_symm (integrable_wave_mul hg _), lat_append, ← X.append_neg]
  simp only [fc, wave_append, mul_comm (wave (-lat k) _) (wave (-lat l) _),
    mul_assoc, integral_const_mul]

lemma exists_freq_append (m : Z (d+e)) : ∃ k : Z d, ∃ l : Z e, m = Fin.append k l := /-impl-/ by
  exact ⟨_, _, Fin.append_castAdd_natAdd.symm⟩

lemma append_freq_inj {k k' : Z d} {l l' : Z e}
    (h : Fin.append k l = Fin.append k' l') : k = k' ∧ l = l' := /-impl-/ by
  exact ⟨funext fun i => by simpa using congrFun h (Fin.castAdd e i),
    funext fun j => by simpa using congrFun h (Fin.natAdd d j)⟩

lemma fc_lift_fst {f : X d → ℂ} (hc : Continuous f) (k : Z d) (l : Z e) :
    fc (fun x => f (X.fst x)) (Fin.append k l) = (Pi.single 0 (fc f k) : D e) l := /-impl-/ by
  rw [fc_append_symm (g := fun x => f (X.fst x)) (integrable_μ (hc.comp X.continuous_fst))]
  simp only [X.fst_append, fc_const]

-- begin internal

set_option backward.isDefEq.respectTransparency.types false in
private lemma bd_lift_freq {u : D d} {v : D (d+e)} (hu : (tor d).Bd s u r)
    (eq : ∀ (k : Z d) (l : Z e), v (Fin.append k l) = (Pi.single 0 (u k) : D e) l) :
    (tor (d+e)).Bd s v r := by
  rw [bd_tor_iff] at hu ⊢
  refine ⟨hu.nonneg, fun F => ?_⟩
  let i : Z d ↪ Z (d+e) := ⟨fun k => Fin.append k 0, fun _ _ h => (append_freq_inj h).1⟩

  rw [← Finset.sum_preimage i F i.injective.injOn]
  · simp only [i, Function.Embedding.coeFn_mk, eq, wt_append_zero, Pi.single_eq_same]
    exact hu.sums _
  · rintro m _ hm
    obtain ⟨k, l, rfl⟩ := exists_freq_append m
    have ne : l ≠ 0 := fun h => hm ⟨k, by rw [h]; rfl⟩
    simp [eq, ne]

-- end internal

lemma Bd.lift_fst {f : X d → E} (h : Bd s f r) (e : ℕ) :
    Bd s (fun x : X (d+e) => f (X.fst x)) r := /-impl-/ by
  have per : Per (fun x : X (d+e) => f (X.fst x)) :=
    fun x k => h.has.per (X.fst x) (fun i => k (Fin.castAdd e i))
  exact bd_of_proj per (h.has.cont.comp X.continuous_fst) (fun L hL =>
    bd_lift_freq (h.proj_unit hL)
      (fc_lift_fst (Complex.continuous_ofReal.comp (L.continuous.comp h.has.cont))))

lemma Bd.swap {g : X (d+e) → E} (h : Bd s g r) :
    Bd s (fun z : X (e+d) => g (X.append (X.snd z) (X.fst z))) r := /-impl-/ by
  let σ : Fin (d+e) ≃ Fin (e+d) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin d) (Fin e)).trans finSumFinEquiv)
  convert h.reindex σ using 1
  funext z
  congr 1
  funext i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := d) (n := e)).surjective i
  simp only [σ, Equiv.trans_apply, Equiv.symm_apply_apply]
  cases j <;> simp [X.fst, X.snd, X.append]

lemma Bd.lift_snd {f : X e → E} (h : Bd s f r) (d : ℕ) :
    Bd s (fun x : X (d+e) => f (X.snd x)) r := /-impl-/ by
  simpa only [X.fst_append] using (h.lift_fst d).swap

lemma Bd.lift_tail {f : X d → E} (h : Bd s f r) :
    Bd s (fun x => f (X.tail x)) r := /-impl-/ by
  convert (h.lift_snd 1).reindex (finCongr (Nat.add_comm 1 d)) using 1
  funext x
  congr 1
  funext i
  change x i.succ = x ((finCongr _) (Fin.natAdd 1 i))
  congr 1
  exact Fin.ext (Nat.add_comm _ _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma Per.append_left {g : X (d+e) → E} (h : Per g) (y : X e) :
    Per (fun x => g (X.append x y)) := /-impl-/ by
  intro x k
  simpa only [step_append, step_zero, ← X.append_add, add_zero]
    using h (X.append x y) (Fin.append k 0)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma Per.append_right {g : X (d+e) → E} (h : Per g) (x : X d) :
    Per (fun y => g (X.append x y)) := /-impl-/ by
  intro y l
  simpa only [step_append, step_zero, ← X.append_add, add_zero]
    using h (X.append x y) (Fin.append 0 l)

variable {g : X (d+e) → E}

lemma Bd.avg_snd [CompleteSpace E] (h : Bd s g r) :
    Bd s (fun x => ∫ y, g (X.append x y) ∂μ e) r := /-impl-/ by
  have c := h.has.cont.comp X.continuous_append
  refine bd_of_proj
    (fun x k => integral_congr_ae (Eventually.of_forall fun y => h.has.per.append_left y x k))
    (continuous_integral_μ c) (fun L hL => ?_)
  let M := Complex.ofRealCLM.comp L
  have ig := integrable_μ (M.continuous.comp h.has.cont)
  refine bd_restrict (h.proj_unit hL) (i := fun k => Fin.append k 0)
    (fun _ _ e => (append_freq_inj e).1) wt_append_zero (fun k => ?_)
  refine Eq.trans ?_ (fc_append ig k 0).symm
  exact congrArg (fun u => fc u k) (funext fun x =>
    ((M.integral_comp_comm
      (integrable_μ (c.comp (continuous_const.prodMk continuous_id)))).symm.trans
        (fc_apply_zero _).symm))

lemma Bd.avg_fst [CompleteSpace E] (h : Bd s g r) :
    Bd s (fun y => ∫ x, g (X.append x y) ∂μ d) r := /-impl-/ by
  simpa only [X.snd_append, X.fst_append] using h.swap.avg_snd

def traceCost (e : ℕ) (s : ℝ) : ℝ := /-impl-/
  Real.sqrt (if hs : 2*(-s) < -(e : ℝ) then (sumBd_brR e hs).choose else 0)

lemma traceCost_nonneg (e : ℕ) (s : ℝ) : 0 ≤ traceCost e s := /-impl-/
  Real.sqrt_nonneg _

-- begin internal

private lemma cost_bound (hs : e/2 < s) (G : Finset (Z e)) (k : Z d) :
    ∑ l ∈ G, (wt k ^ (s-e/2) * wt (Fin.append k l) ^ (-s)) ^ 2 ≤ traceCost e s ^ 2 := by
  have h : 2*(-s) < -(e : ℝ) := by linarith
  let R := (sumBd_brR e h).choose
  have spec := (sumBd_brR e h).choose_spec
  have bd : ∑ l ∈ G, (wt (Fin.append k l) ^ (-s)) ^ 2 ≤ R * wt k ^ (2*(-s)+e) := by
    refine le_trans (Finset.sum_le_sum fun l _ => ?_) (spec.2 0 (one_le_wt k) G)
    beta_reduce
    rw [sub_zero, ← wt_append, two_mul, Real.rpow_add (wt_pos _), ← sq]
    exact le_abs_self _
  simp only [mul_pow, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left bd (sq_nonneg _)).trans ?_
  rw [mul_left_comm, sq, ← Real.rpow_add (wt_pos _), ← Real.rpow_add (wt_pos _),
    show (s-e/2)+(s-e/2)+(2*(-s)+e) = 0 by ring,
    Real.rpow_zero, mul_one, traceCost, dite_eq_left h, Real.sq_sqrt spec.1.le]

private lemma trace_rect {u : D (d+e)} (h : (tor (d+e)).Bd s u r) (hs : e/2 < s)
    (F : Finset (Z d)) (G : Finset (Z e)) :
    ∑ k ∈ F, (wt k ^ (s-e/2) * ∑ l ∈ G, ‖u (Fin.append k l)‖)^2 ≤ (traceCost e s * r)^2 := by
  let i : Z d × Z e ↪ Z (d+e) :=
    ⟨fun p => Fin.append p.1 p.2,
      fun _ _ he => Prod.ext (append_freq_inj he).1 (append_freq_inj he).2⟩
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((bd_tor_iff.mp h).sums ((F ×ˢ G).map i)) (sq_nonneg _))
  rw [Finset.sum_map, Finset.sum_product, Finset.mul_sum _ _ (traceCost e s ^ 2)]
  refine Finset.sum_le_sum fun k _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (cost_bound hs G k) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => sq_nonneg _)
    (fun _ _ => sq_nonneg _) fun l _ => ?_
  rw [show i (k, l) = Fin.append k l from rfl, ← mul_pow, mul_assoc, Real.rpow_neg (wt_pos _).le,
    inv_mul_cancel_left₀ (Real.rpow_pos_of_pos (wt_pos _) _).ne']

-- end internal

lemma trace_sum {u : D (d+e)} (h : (tor (d+e)).Bd s u r) (hs : e/2 < s) :
    (∀ k : Z d, Summable (fun l : Z e => u (Fin.append k l))) ∧
    ∀ F : Finset (Z d),
      ∑ k ∈ F, (wt k ^ (s-e/2) * ∑' l : Z e, ‖u (Fin.append k l)‖)^2 ≤
        (traceCost e s * r)^2 := /-impl-/ by
  have su (k : Z d) : Summable (fun l : Z e => u (Fin.append k l)) := by
    suffices SumBd (fun l : Z e => u (Fin.append k l)) (traceCost e s * r / wt k ^ (s-e/2)) from
      this.summable
    intro G
    have := wt_pos k
    rw [le_div_iff₀' (by positivity)]
    have b := trace_rect h hs {k} G
    rw [Finset.sum_singleton] at b
    exact le_of_sq_le_sq b (mul_nonneg (traceCost_nonneg ..) (bd_tor_iff.mp h).nonneg)
  exact ⟨su, fun F => le_of_tendsto' (tendsto_finsetSum _ fun k _ =>
    (tendsto_const_nhds.mul (su k).norm.hasSum).pow 2) (trace_rect h hs F)⟩

lemma continuous_fc_slice {g : X (d+e) → ℂ} (hc : Continuous g) (k : Z d) :
    Continuous (fun y => fc (fun x => g (X.append x y)) k) := /-impl-/
  continuous_param_fc (f := fun (y : X e) (x : X d) => g (X.append x y))
    ((hc.comp X.continuous_append).comp continuous_swap) k

lemma fc_trace {g : X (d+e) → ℂ} (hc : Continuous g) (hp : Per g)
    (h : (tor (d+e)).Bd s (fc g) r) (hs : e/2 < s) (y : X e) :
    (tor d).Bd (s-e/2) (fc (fun x => g (X.append x y))) (traceCost e s * r) := /-impl-/ by
  obtain ⟨su, bd⟩ := trace_sum h hs
  refine bd_tor_iff.mpr ⟨mul_nonneg (traceCost_nonneg ..) (bd_tor_iff.mp h).nonneg,
    fun F => le_trans (Finset.sum_le_sum fun k _ => ?_) (bd F)⟩
  have := wt_pos k
  refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
  let b y := fc (fun x => g (X.append x y)) k
  have pb : Per b := fun z l => congrArg (fun u => fc u k)
    (funext fun x => hp.append_right x z l)
  have eq : fc b = fun l => fc g (Fin.append k l) :=
    funext fun l => (fc_append_symm (integrable_μ hc) k l).symm
  have syn_eq := syn_fc pb (continuous_fc_slice hc k) (eq.symm ▸ su k)
  change ‖b y‖ ≤ _
  rw [← syn_eq, eq]
  exact norm_syn_le (su k) y

lemma Bd.trace_snd (h : Bd s g r) (hs : e / 2 < s) (y : X e) :
    Bd (s - e / 2) (fun x : X d => g (X.append x y)) (traceCost e s * r) := /-impl-/ by
  refine bd_of_proj (h.has.per.append_left y)
    ((h.has.cont.comp X.continuous_append).comp (continuous_id.prodMk continuous_const))
    (fun L hL => ?_)
  let M := Complex.ofRealCLM.comp L
  exact fc_trace (M.continuous.comp h.has.cont) (fun x k => congrArg M (h.has.per x k))
    (h.proj_unit hL) hs y

lemma Bd.trace_fst (h : Bd s g r) (hs : d / 2 < s) (x : X d) :
    Bd (s - d / 2) (fun y : X e => g (X.append x y)) (traceCost d s * r) := /-impl-/ by
  simpa only [X.snd_append, X.fst_append] using h.swap.trace_snd hs x

lemma Bd.trace_cons {f : X (d+1) → E} (h : Bd s f r) (hs : 1 / 2 < s) (t : ℝ) :
    Bd (s - 1 / 2) (fun x => f (X.cons t x)) (traceCost 1 s * r) := /-impl-/ by
  let σ := finCongr (Nat.add_comm d 1)
  have tr := (h.reindex σ).trace_fst (by simpa using hs) (fun _ => t)
  rw [Nat.cast_one] at tr
  convert tr using 1
  funext x
  congr 1
  funext i
  rw [X.append_cons]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
