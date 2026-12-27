module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Periods.Periods
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BC.BC
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.LinearAlgebra.Dual.Lemmas


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Periods
open BSD.Plate Module TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {W : Type} [AddCommGroup W] [Module ℚ W]

variable {D : Set (ℂ ⊗[ℚ] V)} {E : Set (ℂ ⊗[ℚ] W)}
variable {I J : Type} {a : I → J → ℂ}

lemma dual_coeff (e : Dual ℚ V) (p : ℂ →ₗ[ℚ] ℚ) (x : ℂ ⊗[ℚ] V) :
    e (BC.coeff p x) = p (e.baseChange ℂ x) := by
  induction x with
  | tmul z x =>
    rw [BC.coeff_tmul, Dual.baseChange_apply_tmul, map_smul, map_smul]
    exact mul_comm ..
  | add x y hx hy => simp only [map_add, hx, hy]

lemma row_comp (e : Dual ℚ W) (f : V →ₗ[ℚ] W) (x : ℂ ⊗[ℚ] V) :
    Dual.baseChange ℂ (e ∘ₗ f) x = e.baseChange ℂ (f.baseChange ℂ x) := by
  induction x with
  | tmul z x => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

private lemma exists_column_map (e : I → Dual ℚ V) (d : I → Dual ℚ W)
    (v : J → ℂ ⊗[ℚ] V) (w : J → ℂ ⊗[ℚ] W)
    (he : ∀ i j, (e i).baseChange ℂ (v j) = a i j)
    (hd : ∀ i j, (d i).baseChange ℂ (w j) = a i j)
    (hsep : ∀ y, (∀ i, d i y = 0) → y = 0) :
    ∃ f : V →ₗ[ℚ] W, ∀ j, f.baseChange ℂ (v j) = w j := by
  have hinj : LinearMap.ker (LinearMap.pi d) = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    exact hsep y fun i => congrFun (show (LinearMap.pi d) y = 0 from hy) i
  obtain ⟨g, hg⟩ := (LinearMap.pi d).exists_leftInverse_of_injective hinj
  refine ⟨g ∘ₗ LinearMap.pi e, fun j => BC.coeff_ext fun p => ?_⟩
  have h : LinearMap.pi e (BC.coeff p (v j)) = LinearMap.pi d (BC.coeff p (w j)) := by
    funext i
    rw [LinearMap.pi_apply, LinearMap.pi_apply, dual_coeff, dual_coeff, he, hd]
  rw [BC.coeff_baseChange, LinearMap.comp_apply, h, ← LinearMap.comp_apply, hg]
  rfl

private lemma inv_column_map {v : J → ℂ ⊗[ℚ] V} {w : J → ℂ ⊗[ℚ] W}
    {f : V →ₗ[ℚ] W} {g : W →ₗ[ℚ] V}
    (hf : ∀ j, f.baseChange ℂ (v j) = w j)
    (hg : ∀ j, g.baseChange ℂ (w j) = v j)
    (hv : Submodule.span ℂ (Set.range v) = ⊤) :
    g ∘ₗ f = LinearMap.id := by
  have h : (g ∘ₗ f).baseChange ℂ = LinearMap.id := by
    rw [LinearMap.baseChange_comp]
    refine LinearMap.ext_on_range hv fun j => ?_
    rw [LinearMap.comp_apply, hf, hg]
    rfl
  refine LinearMap.ext fun x => BC.one_tmul_injective ℚ ℂ ?_
  exact LinearMap.congr_fun h (1 ⊗ₜ x)

/-- Rank factorizations of the same table give isomorphic comparisons. -/
theorem Factors.exists_equiv (h : Factors D a) (h' : Factors E a) :
    ∃ f : V ≃ₗ[ℚ] W, f.baseChange ℚ ℂ V W '' D = E := by
  obtain ⟨e, v, he, rfl, hsep, hv⟩ := h
  obtain ⟨d, w, hd, rfl, hsep', hw⟩ := h'
  obtain ⟨f, hf⟩ := exists_column_map e d v w he hd hsep'
  obtain ⟨g, hg⟩ := exists_column_map d e w v hd he hsep
  refine ⟨_root_.LinearEquiv.ofLinearMap f g
    (inv_column_map hg hf hw) (inv_column_map hf hg hv), ?_⟩
  rw [← Set.range_comp]
  exact congrArg Set.range (funext hf)

/-- Rank factorization, with prescribed rows. -/
def FactorsWith (D : Set (ℂ ⊗[ℚ] V)) (a : I → J → ℂ) (e : I → Dual ℚ V) : Prop :=
  ∃ v : J → ℂ ⊗[ℚ] V,
    (∀ i j, (e i).baseChange ℂ (v j) = a i j) ∧ Set.range v = D ∧
    (∀ x, (∀ i, e i x = 0) → x = 0) ∧ Submodule.span ℂ D = ⊤

variable {e : I → Dual ℚ V}

theorem FactorsWith.factors (h : FactorsWith D a e) : Factors D a := ⟨e, h⟩

theorem FactorsWith.transport (h : FactorsWith D a e)
    (f : V ≃ₗ[ℚ] W) (he : f.baseChange ℚ ℂ V W '' D = E) :
    FactorsWith E a (fun i => e i ∘ₗ f.symm.toLinearMap) := by
  obtain ⟨v, ha, hr, hs, ht⟩ := h
  let F := f.baseChange ℚ ℂ V W
  refine ⟨F ∘ v, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [row_comp]
    change (e i).baseChange ℂ (F.symm (F (v j))) = _
    rw [F.symm_apply_apply, ha]
  · rw [Set.range_comp, hr]
    exact he
  · intro y hy
    exact f.symm.injective ((hs (f.symm y) hy).trans (map_zero _).symm)
  · rw [← he]
    change Submodule.span ℂ (F.toLinearMap '' D) = ⊤
    rw [← Submodule.map_span, ht]
    simp

theorem Factors.transport (h : Factors D a)
    (f : V ≃ₗ[ℚ] W) (he : f.baseChange ℚ ℂ V W '' D = E) :
    Factors E a := by
  obtain ⟨e, h⟩ := h
  exact ((show FactorsWith D a e from h).transport f he).factors

theorem Presented.transport {n : ℕ} (h : Presented D n)
    (f : V ≃ₗ[ℚ] W) (he : f.baseChange ℚ ℂ V W '' D = E) :
    Presented E n := by
  obtain ⟨hV, A, _, X, hX, h⟩ := h
  exact ⟨Module.Finite.equiv f, A, _, X, hX, h.transport f he⟩

/-! ## Moving Tate periods -/

lemma Subcomparison.map {P : Submodule ℚ V} (h : Subcomparison D P)
    (f : V →ₗ[ℚ] W) (hf : Set.MapsTo (f.baseChange ℂ) D E) :
    Subcomparison E (P.map f) := by
  rw [Subcomparison, BC.bc_map]
  refine (Submodule.map_mono (f := f.baseChange ℂ) h).trans ?_
  rw [Submodule.map_span]
  apply Submodule.span_mono
  rintro _ ⟨v, ⟨hv, hv'⟩, rfl⟩
  exact ⟨hf hv, v, hv', rfl⟩

lemma Step.map {P Q : Submodule ℚ V} (h : Step D P Q)
    (f : V →ₗ[ℚ] W) (hf : Set.MapsTo (f.baseChange ℂ) D E) :
    Step E (P.map f) (Q.map f) := by
  obtain ⟨hle, m, h⟩ := h
  refine ⟨Submodule.map_mono hle, m, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨v, hv, hv'⟩ := h x hx
  refine ⟨_, hf hv, ?_⟩
  rw [BC.bc_map, ← LinearMap.baseChange_tmul, ← map_sub]
  exact ⟨_, hv', rfl⟩

lemma TatePeriod.map {z : ℂ} (h : TatePeriod D z)
    (f : V →ₗ[ℚ] W) (hf : Set.MapsTo (f.baseChange ℂ) D E)
    (hinj : Function.Injective f) :
    TatePeriod E z := by
  obtain ⟨P, Q, hP, hQ, e, he, v, hv, hv', rfl⟩ := h
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨P.map f, Q.map f, hP.map f hf, ?_, e ∘ₗ g, ?_, _, hf hv, ?_, ?_⟩
  · exact Relation.ReflTransGen.lift (p := Step E) (Submodule.map f)
      (fun _ _ h => Step.map h f hf) _ _ hQ
  · rintro _ ⟨x, hx, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, ← LinearMap.comp_apply (f := g), hg]
    exact he hx
  · rw [BC.bc_map]
    exact ⟨_, hv', rfl⟩
  · rw [row_comp, ← LinearMap.comp_apply (f := g.baseChange ℂ), ← LinearMap.baseChange_comp,
      hg, LinearMap.baseChange_id, LinearMap.id_apply]

lemma Subcomparison.comap {P : Submodule ℚ W} (h : Subcomparison E P)
    (f : V →ₗ[ℚ] W) (hf : E ⊆ f.baseChange ℂ '' D)
    (hk : Subcomparison D (LinearMap.ker f)) :
    Subcomparison D (P.comap f) := by
  rw [Subcomparison, BC.bc_comap]
  set S := Submodule.span ℂ (D ∩ _)
  have hk' : LinearMap.ker (f.baseChange ℂ) ≤ S := by
    rw [Subcomparison, BC.bc_ker] at hk
    refine hk.trans (Submodule.span_mono ?_)
    rintro x ⟨hx, hkx⟩
    refine ⟨hx, ?_⟩
    change f.baseChange ℂ x ∈ P.baseChange ℂ
    rw [show f.baseChange ℂ x = 0 from hkx]
    exact Submodule.zero_mem _
  suffices hmap : P.baseChange ℂ ≤ S.map (f.baseChange ℂ) by
    have := Submodule.comap_mono (f := f.baseChange ℂ) hmap
    rwa [Submodule.comap_map_eq, sup_eq_left.mpr hk'] at this
  refine h.trans (Submodule.span_le.mpr ?_)
  rintro y ⟨hy, hy'⟩
  obtain ⟨x, hx, rfl⟩ := hf hy
  exact ⟨x, Submodule.subset_span ⟨hx, hy'⟩, rfl⟩

lemma Step.comap {P Q : Submodule ℚ W} (h : Step E P Q)
    (f : V →ₗ[ℚ] W) (hf : E ⊆ f.baseChange ℂ '' D) :
    Step D (P.comap f) (Q.comap f) := by
  obtain ⟨hle, m, h⟩ := h
  refine ⟨Submodule.comap_mono hle, m, fun x hx => ?_⟩
  obtain ⟨w, hw, hw'⟩ := h (f x) hx
  obtain ⟨v, hv, rfl⟩ := hf hw
  exact ⟨v, hv, by rw [BC.bc_comap, Submodule.mem_comap, map_sub]; exact hw'⟩

lemma TatePeriod.comap {z : ℂ} (h : TatePeriod E z)
    (f : V →ₗ[ℚ] W) (hf : E ⊆ f.baseChange ℂ '' D)
    (hk : Subcomparison D (LinearMap.ker f)) :
    TatePeriod D z := by
  obtain ⟨P, Q, hP, hQ, e, he, w, hw, hw', rfl⟩ := h
  obtain ⟨v, hv, rfl⟩ := hf hw
  refine ⟨P.comap f, Q.comap f, hP.comap f hf hk, ?_, e ∘ₗ f, ?_, v, hv, ?_, row_comp ..⟩
  · exact Relation.ReflTransGen.lift (p := Step D) (Submodule.comap f)
      (fun _ _ h => Step.comap h f hf) _ _ hQ
  · exact fun x hx => he (show f x ∈ P from hx)
  · rw [BC.bc_comap]
    exact hw'

lemma tau_ne_zero : tau ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

lemma Subcomparison.smul {P : Submodule ℚ V} {D' : Set (ℂ ⊗[ℚ] V)}
    (h : Subcomparison D P) {c : ℂ} (hc : c ≠ 0)
    (hD : ∀ v ∈ D, c • v ∈ D') :
    Subcomparison D' P := by
  refine h.trans (Submodule.span_le.mpr ?_)
  rintro v ⟨hv, hv'⟩
  rw [← inv_smul_smul₀ hc v]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨hD v hv, Submodule.smul_mem _ _ hv'⟩)

lemma Step.twist {P Q : Submodule ℚ V} {D' : Set (ℂ ⊗[ℚ] V)}
    (h : Step D P Q) (k : ℤ) (hD : ∀ v ∈ D, tau ^ k • v ∈ D') :
    Step D' P Q := by
  obtain ⟨hle, m, h⟩ := h
  refine ⟨hle, k+m, fun x hx => ?_⟩
  obtain ⟨v, hv, hv'⟩ := h x hx
  refine ⟨_, hD v hv, ?_⟩
  rw [zpow_add₀ tau_ne_zero, ← smul_eq_mul, ← smul_tmul', ← smul_sub]
  exact Submodule.smul_mem _ _ hv'

lemma TatePeriod.twist {z : ℂ} {D' : Set (ℂ ⊗[ℚ] V)}
    (h : TatePeriod D z) (k : ℤ) (hD : ∀ v ∈ D, tau ^ k • v ∈ D') :
    TatePeriod D' (tau ^ k * z) := by
  obtain ⟨P, Q, hP, hQ, e, he, v, hv, hv', rfl⟩ := h
  refine ⟨P, Q, hP.smul (zpow_ne_zero k tau_ne_zero) hD, ?_, e, he, _, hD v hv,
    Submodule.smul_mem _ _ hv', map_smul ..⟩
  exact Relation.ReflTransGen.lift (p := Step D') id (fun _ _ h => Step.twist h k hD) _ _ hQ

/-! ## Field criterion using separating families -/

lemma row_mem_of_separates (S : Submodule ℚ ℂ) (v : ℂ ⊗[ℚ] V)
    (h : ∀ x : V, x ≠ 0 → ∃ d : Dual ℚ V, d x ≠ 0 ∧ d.baseChange ℂ v ∈ S)
    (e : Dual ℚ V) : e.baseChange ℂ v ∈ S := by
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := S),
    Submodule.mem_dualCoannihilator]
  intro p hp
  rw [← dual_coeff]
  suffices BC.coeff p v = 0 from by rw [this,map_zero]
  by_contra hn
  obtain ⟨d,hne,hd⟩ := h _ hn
  exact hne ((dual_coeff ..).trans ((Submodule.mem_dualAnnihilator _).mp hp _ hd))

lemma Factors.row_mem_span {I J : Type} {a : I → J → ℂ} (h : Factors D a)
    {z : ℂ} (hz : Period D z) :
    ∃ j, z ∈ Submodule.span ℚ (Set.range fun i => a i j) := by
  obtain ⟨r,c,he,rfl,hr,-⟩ := h
  obtain ⟨e,_,⟨j,rfl⟩,rfl⟩ := hz
  refine ⟨j, row_mem_of_separates _ _ (fun x hn => ?_) _⟩
  obtain ⟨i,hi⟩ := not_forall.mp (mt (hr x) hn)
  exact ⟨r i, hi, Submodule.subset_span ⟨i,(he i j).symm⟩⟩

/-- All periods belong to a field K if rows with periods in K separate. -/
lemma periods_mem_of_separates {K : IntermediateField ℚ ℂ}
    (h : ∀ x : V, x ≠ 0 → ∃ e : Dual ℚ V,
      e x ≠ 0 ∧ ∀ v ∈ D, e.baseChange ℂ v ∈ K)
    {z : ℂ} (hz : Period D z) : z ∈ K := by
  obtain ⟨e, v, hv, rfl⟩ := hz
  refine row_mem_of_separates K.toSubmodule _ (fun x hx => ?_) _
  obtain ⟨d,hd,hd'⟩ := h x hx
  exact ⟨d,hd,hd' v hv⟩

lemma separating_row {K : IntermediateField ℚ ℂ} (x : V)
    (f : V →ₗ[ℚ] W) (hx : f x ≠ 0) (hf : Set.MapsTo (f.baseChange ℂ) D E)
    (h : ∀ z, Period E z → z ∈ K) :
    ∃ e : Dual ℚ V, e x ≠ 0 ∧ ∀ v ∈ D, e.baseChange ℂ v ∈ K := by
  obtain ⟨e, he⟩ := Module.Projective.exists_dual_eq_one ℚ hx
  refine ⟨e ∘ₗ f, ne_zero_of_eq_one he, ?_⟩
  intro v hv
  rw [row_comp]
  exact h _ ⟨e, _, hf hv, rfl⟩

/-! ## Field membership -/

lemma mem_field_alg (b : ℕ) {z : ℂ} (h : IsAlgebraic ℚ z) : z ∈ field b := by
  unfold field
  apply IntermediateField.subset_adjoin
  exact .inl h

lemma pi_mem_field (b : ℕ) : (Real.pi : ℂ) ∈ field b := by
  unfold field
  apply IntermediateField.subset_adjoin
  exact .inr (.inl rfl)

lemma tau_mem_field (b : ℕ) : tau ∈ field b := by
  unfold tau
  exact (field b).mul_mem ((field b).mul_mem (ofNat_mem ..) (pi_mem_field b))
    (mem_field_alg b (_root_.Complex.isIntegral_I ℚ).isAlgebraic)

lemma Period.mem_field {n b : ℕ} {z : ℂ} (hz : Period D z) (h : Presented D n)
    (hn : n ≤ 2*b - 2 ∨ Certified D n) :
    z ∈ field b := by
  unfold field
  apply IntermediateField.subset_adjoin
  exact .inr (.inr ⟨V, _, _, D, n, h, .inl ⟨hz, hn⟩⟩)

lemma TatePeriod.mem_field {n b : ℕ} {z : ℂ} (hz : TatePeriod D z) (h : Presented D n) :
    z ∈ field b := by
  unfold field
  apply IntermediateField.subset_adjoin
  exact .inr (.inr ⟨V, _, _, D, n, h, .inr hz⟩)

lemma mem_field_of_twist {b : ℕ} {z : ℂ} (k : ℤ) (h : tau ^ k * z ∈ field b) :
    z ∈ field b := by
  rw [← inv_mul_cancel_left₀ (zpow_ne_zero k tau_ne_zero) z]
  exact (field b).mul_mem ((field b).inv_mem (zpow_mem (tau_mem_field b) k)) h

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Periods
