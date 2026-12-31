module

public import OAI.NumberTheory.Langlands.BlochKato.Mixed.Residue
public import OAI.NumberTheory.Langlands.BlochKato.SplittingAPI
public import OAI.NumberTheory.Langlands.FRep.Spectrum
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.WD.FssBasic
import OAI.NumberTheory.Langlands.FRep.FRepExact

/-!
# Increments via connecting maps

The same connecting map measures both increments (`mx:increments`).
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Mixed

open Module Connection FRep

private theorem nullity {k A B D : Type} [Field k]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
    [Module k A] [Module k B] [Module k D]
    [FiniteDimensional k A] [FiniteDimensional k B]
    {f : A →ₗ[k] B} (hf : Function.Surjective f) (g : B →ₗ[k] D) :
    finrank k (g ∘ₗ f).ker = finrank k f.ker + finrank k g.ker := by
  rw [← LinearMap.range_eq_top] at hf
  have h := f.finrank_range_add_finrank_ker
  rw [hf, finrank_top] at h
  have c := (g ∘ₗ f).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp_of_range_eq_top _ hf] at c
  have := g.finrank_range_add_finrank_ker
  omega

private theorem ker_pi {k I : Type} [Field k] [Fintype I]
    {A B : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
    [∀ i, Module k (A i)] [∀ i, Module k (B i)] [∀ i, FiniteDimensional k (A i)]
    (f : (i : I) → A i →ₗ[k] B i) :
    finrank k (LinearMap.piMap f).ker = ∑ i, finrank k (f i).ker := by
  let e : (LinearMap.piMap f).ker ≃ₗ[k] ((i : I) → (f i).ker) :=
    { toFun := fun x i => ⟨x.val i, congrFun x.prop i⟩
      invFun := fun x => ⟨_, LinearMap.mem_ker.mpr
        (show LinearMap.piMap f (fun i => (x i).val) = 0 from funext fun i => (x i).prop)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, finrank_pi_fintype]

private theorem nullity_sub {k H D : Type} [Field k]
    [AddCommGroup H] [AddCommGroup D] [Module k H] [Module k D]
    {A B : Submodule k H} (le : A ≤ B) (f : B →ₗ[k] D)
    (h : ∀ z, f z = 0 ↔ z.val ∈ A) :
    finrank k f.ker = finrank k A := by
  have : Function.Exact (Submodule.inclusion le) f := by
    intro z
    rw [h]
    exact ⟨fun hz => ⟨⟨_,hz⟩,rfl⟩, by rintro ⟨w,rfl⟩; exact w.prop⟩
  rw [this.linearMap_ker_eq, LinearMap.finrank_range_of_inj (Submodule.inclusion_injective _)]

variable [PeriodRings] [LocalWDData] {F : Type} [Field F] [NumberField F]
  {p : ℕ} [Fact p.Prime] {X Y Z : FRep (QpBar p) (AbsGal F)}

@[expose] public section

def Δ (ι : QpBar p ≃+* ℂ) (X : FRep (QpBar p) (AbsGal F)) : ℤ :=
  X.dagger.ordL ι ∅ - X.selmerChi ∅

/-- The conclusions of `mx:increments` for maps X → Y → Z. -/
def Increments (i : X.Hom Y) (q : Y.Hom Z) (ι : QpBar p ≃+* ℂ) : Prop :=
  ∃ d : (v : FinPlace F) → K (Z.wd v) →ₗ[QpBar p] C (X.wd v),
    (∀ v z, Boundary (X.wdMap v i) (Y.wdMap v q) z (d v z)) ∧
    (∀ᶠ v in Filter.cofinite, d v = 0) ∧
    let r := ∑ᶠ v, (finrank (QpBar p) (d v).range : ℤ)
    Y.ordL ι ∅ - X.ordL ι ∅ - Z.ordL ι ∅ = r ∧
    Y.dagger.ordL ι ∅ - X.dagger.ordL ι ∅ - Z.dagger.ordL ι ∅ = r ∧
    (Z.weightSet ι ⊆ Set.Ici 0 →
      Y.selmerChi ∅ - X.selmerChi ∅ - Z.selmerChi ∅ = r ∧ Δ ι Y = Δ ι X + Δ ι Z)

end

variable [GeoAPI] {ι : QpBar p ≃+* ℂ}

private theorem ses_ord [AnalyticOrders] (e : SES X Y Z) (h : Y.Geometric)
    (T : Finset (FinPlace F)) (good : ∀ v ∉ T, Y.Good v)
    (r : FinPlace F → ℤ)
    (hr : ∀ v, r v = (X.oneCount v : ℤ) + Z.oneCount v - Y.oneCount v) :
    Y.ordL ι ∅ - X.ordL ι ∅ - Z.ordL ι ∅ = ∑ v ∈ T, r v := by
  obtain ⟨hx,hz⟩ := e.geometric h
  have eq := (h.normalization ι).ses e good
  rw [(h.normalization ι).increment, (hx.normalization ι).increment,
    (hz.normalization ι).increment] at eq
  simp only [hr, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  omega

omit [GeoAPI] [LocalWDData] in
public theorem no_selmer [NonnegativeVanishing] (h : X.Geometric)
    (w : X.WeightsIn ι (Set.Ici 0)) (T) :
    X.selmer T = ⊥ := by
  apply le_bot_iff.mp
  rw [← NonnegativeVanishing.vanishing h w]
  exact le_iSup _ T

variable [Fss] [LocalWDTheory] [PeriodRingFacts] [LocalWDCrisAPI] [BK.Geo] [GlobalBK]

private theorem ker_res (h : X.Geometric) (T : Finset (FinPlace F))
    (e : (v : FinPlace F) → QpBar p ≃ₗ[QpBar p] UnitLine p v) :
    finrank (QpBar p) (res h T e).ker = X.hSelmer ∅ :=
  nullity_sub (X.selmer_mono (Finset.empty_subset T)) _ (ses_res h T e).2

private theorem compare {i : X.Hom Y} {q : Y.Hom Z} (seq : ShortExact i q)
    (h : Y.Geometric) (T : Finset (FinPlace F)) (good : Y.GoodOff T) (hz : ∀ S, Z.selmer S = ⊥) :
    Y.selmerChi ∅ - X.selmerChi ∅ - Z.selmerChi ∅ =
      ∑ v ∈ T, (finrank (QpBar p) (cMap (X.wdMap v i)).ker : ℤ) := by
  have hx := (seq.ses.geometric h).1
  have := h.finite_selmer T
  have := hx.finite_selmer T

  -- Exact cohomology sequence restricted to the relaxed condition.
  let t := (selmer_functorial T).map i
  have surj : Function.Surjective t := by
    have : Subsingleton (Z.selmer T) := by rw [hz]; infer_instance
    intro y
    exact ((reflects_selmer h good seq.injective).exact_map seq h.isContinuous
      (selmer_functorial T) y).mp (Subsingleton.elim _ _)

  -- Inside the relaxed Selmer of X take H_R, the preimage of finite.
  -- Equivalently by this square: preimage under residue of the cMap kernels.
  let e (v : FinPlace F) := (coords (p := p) v).some
  let c := LinearMap.piMap fun v : T => cMap (X.wdMap v i)
  have square : res h T e ∘ₗ t = c ∘ₗ res hx T e :=
    LinearMap.ext fun z => funext fun v =>
      residue_push hx h v (e v 1) i ⟨_,X.selmer_le_geomExt _ z.prop⟩
        ⟨_,Y.selmer_le_geomExt _ (t z).prop⟩ rfl

  -- Its dimension can be computed two ways.
  have left := (nullity surj (res h T e)).trans (congrArg (_ + ·) (ker_res h T e))
  have right := (nullity (ses_res hx T e).1 c).trans (congrArg₂ _ (ker_res hx T e) (ker_pi _))
  have dim := (left.symm.trans (congrArg (fun m => finrank _ (LinearMap.ker m)) square)).trans right
  clear left right square
  rw [← Nat.cast_sum, ← T.sum_attach, show T.attach = Finset.univ from rfl]
  have kt : Y.hSelmer T + finrank (QpBar p) t.ker = X.hSelmer T := by
    have n := t.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr surj, finrank_top] at n
    exact n
  have les := seq.selmerChi_add h good (hz T)
  unfold selmerChi at les ⊢
  have := hSelmer_eq_zero Z ∅ (hz ∅)
  have := hSelmer_eq_zero Z T (hz T)
  omega

variable [AnalyticOrders] [NonnegativeVanishing] [GeoWeightPurity]

public theorem increments {i : X.Hom Y} {q : Y.Hom Z} (seq : ShortExact i q)
    (h : Y.Geometric) : Increments i q ι := by
  have e : SES X Y Z := ⟨i,q,seq⟩
  obtain ⟨hx,hz⟩ := e.geometric h
  have wd (v) := (hx.wdMap_shortExact h hz i q v).mpr seq
  have ss (v) := (Fss.wd h v).semisimple
  let d (v) := connect (ss v) (wd v)
  have zero {v} (g : Y.Good v) : d v = 0 :=
    connect_zero _ _ (h.wd_unramified g).1
  refine ⟨d, fun _ _ => boundary _ _ _, h.eventually_good.mono (fun _ => zero), ?_⟩
  have yd : Y.dagger.Geometric := h.dual.tate 1
  obtain ⟨T,good,gd⟩ := (h.eventually_goodOff.and yd.eventually_goodOff).exists
  let r (v) := (finrank (QpBar p) (d v).range : ℤ)
  have sup : Function.support r ⊆ (T : Set _) := by
    intro v hv
    by_contra hv'
    exact hv (by simp [r, zero (good v hv')])
  have hr (v) : r v = (X.oneCount v : ℤ) + Z.oneCount v - Y.oneCount v := by
    have := dim_connect (wd v) (ss v)
    rw [k_count h, k_count hx, k_count hz] at this
    unfold r d
    omega
  have hd := ses_ord (ι := ι) (X := Z.dagger) (Y := Y.dagger) (Z := X.dagger)
    (e.dual.twist _) yd T gd r (fun v => by
      have := dim_coker (wd v) (ss v)
      rw [c_count h, c_count hx, c_count hz] at this
      unfold r d
      omega)
  dsimp only
  rw [finsum_eq_sum_of_support_subset r sup]
  refine ⟨ses_ord e h T good r hr, by omega, fun w => ?_⟩
  have add : Y.selmerChi ∅ - X.selmerChi ∅ - Z.selmerChi ∅ = ∑ v ∈ T, r v := by
    rw [compare seq h T good (no_selmer hz (hz.of_weightSet_subset w))]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [(connect_exact (wd v) (ss v)).linearMap_ker_eq]
  refine ⟨add, ?_⟩
  unfold Δ
  omega

end OAI.NumberTheory.Langlands.BlochKato.Mixed
