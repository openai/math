module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Widget
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Ambient
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.Norm.Basic

/-!
# Residue lifting and norm rigidity
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Cardinal

lemma Modest.topClosure {X : Type} [MetricSpace X] {s : Set X} (h : Modest s) :
    Modest (closure s) := by
  have e (x : closure s) : ∃ u : ℕ → s, Filter.Tendsto (Subtype.val ∘ u) Filter.atTop (nhds x.val) := by
    obtain ⟨u,hu,l⟩ := mem_closure_iff_seq_limit.mp x.property
    exact ⟨fun i => ⟨_,hu i⟩,l⟩
  choose u hu using e
  exact h.arrow.of_injective (f := u) fun x y he =>
    Subtype.ext (tendsto_nhds_unique (he ▸ hu x) (hu y))

lemma Modest.res {F : Type} [NormedField F] [IsUltrametricDist F] (h : Modest F) :
    Modest (Res F) :=
  (h.of_injective Subtype.val_injective).of_surjective (redHom_surjective F)

section Norm

variable {K L F : Type} [NontriviallyNormedField K] [NormedField L] [NormedField F]
  [CompleteSpace K] [NormedAlgebra K L]

lemma finite_iso [NormedAlgebra K F] [FiniteDimensional K L]
    (f : L →ₐ[K] F) (x : L) : ‖f x‖ = ‖x‖ := by
  let g := LinearMap.toContinuousLinearMap f.toLinearMap
  have le (y : L) : ‖f y‖ ≤ ‖y‖ := by
    by_cases h : y = 0
    · simp [h]
    have hp := norm_pos_iff.mpr h
    by_contra! he
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖g‖ ((one_lt_div hp).mpr he)
    rw [div_pow,lt_div_iff₀ (pow_pos hp n),← norm_pow,← norm_pow,← map_pow] at hn
    exact (g.le_opNorm (y ^ n)).not_gt hn
  refine le_antisymm (le x) ?_
  by_cases h : x = 0
  · simp [h]
  have := le x⁻¹
  rw [map_inv₀,norm_inv,norm_inv] at this
  exact (inv_le_inv₀ (norm_pos_iff.mpr ((map_ne_zero f).mpr h)) (norm_pos_iff.mpr h)).mp this

open IntermediateField in
lemma algebraic_iso (f : L →+* F)
    (h : ∀ a : K, ‖f (algebraMap K L a)‖ = ‖a‖) {x : L} (hx : IsIntegral K x) :
    ‖f x‖ = ‖x‖ := by
  let := valuedVia (f.comp (algebraMap K L)) h
  have := adjoin.finiteDimensional hx
  let g : L →ₐ[K] F := { f with commutes' := fun _ => rfl }
  exact finite_iso (g.comp K⟮x⟯.val) (AdjoinSimple.gen K x)

variable [FiniteDimensional K L] [CharZero K]
    [NormedAlgebra K F] [IsAlgClosed F]

-- Use available ambient field via type explicit
variable (F)
include F in
lemma finite_value (x : L) : ∃ a : K, ∃ n : ℕ, 0 < n ∧ ‖a‖ = ‖x‖ ^ n := by
  have : Nonempty (L →ₐ[K] F) := ⟨IsAlgClosed.lift⟩
  refine ⟨Algebra.norm K x, Fintype.card (L →ₐ[K] F), Fintype.card_pos, ?_⟩
  rw [← norm_algebraMap' F,Algebra.norm_eq_prod_embeddings]
  simp [norm_prod,finite_iso]

end Norm

section Pi

open Polynomial

/-- Equality of products detects a factor (over an infinite ground field). -/
lemma pi_factor {K L F I : Type} [Field K] [Field L] [Field F]
    [Algebra K L] [Algebra K F] [Infinite K] [Fintype I]
    (a b : I → (L →ₐ[K] F)) (eq : ∀ x, ∏ i, a i x = ∏ i, b i x)
    (i : I) : ∃ j, a i = b j := by
  by_contra! h
  let S j := LinearMap.eqLocus (a i).toLinearMap (b j).toLinearMap
  have hs (j) : S j ≠ ⊤ := by
    intro e; apply h j
    exact DFunLike.ext _ _ fun x => (show x ∈ S j by rw [e]; trivial)
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top S hs
  have e : ∏ j, (X - C (a j x)) = ∏ j, (X - C (b j x)) := by
    apply eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (algebraMap K F).injective).mono
    rintro _ ⟨c,rfl⟩
    simp only [_root_.Set.mem_ofPred_eq, eval_prod,eval_sub,eval_X,eval_C]
    simpa using eq (algebraMap K L c - x)
  have ec := congrArg (eval (a i x)) e
  simp only [eval_prod,eval_sub,eval_X,eval_C] at ec
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)] at ec
  exact (Finset.prod_ne_zero_iff.mpr fun j _ =>
    sub_ne_zero.mpr (show a i x ≠ b j x from hx j)) ec.symm

end Pi

section Lift

variable {K L F : Type} [NontriviallyNormedField K] [NormedField L] [NormedField F]
  [IsUltrametricDist K] [IsUltrametricDist L] [IsUltrametricDist F] [CompleteSpace K]
  [NormedAlgebra K L] [FiniteDimensional K L] [CharZero K] [Infinite (Res K)]
  [NormedAlgebra K F] [IsAlgClosed F] [Ambient (Res F)]

/-- Lift a residue embedding through a finite extension of a complete field. -/
lemma finite_lift (hk : Modest K) (r : Res L →ₐ[Res K] Res F) :
    ∃ j : L →ₐ[K] F, ∀ x, red (j x) = r (red x) := by
  let b (j : L →ₐ[K] F) := Res.mapAlg j (finite_iso j)
  let j : L →ₐ[K] F := IsAlgClosed.lift
  obtain ⟨σ,hσ⟩ := Ambient.move hk.algebraic.res (b j).toRingHom r.toRingHom
  have fix (x : Res K) : σ (algebraMap _ _ x) = algebraMap _ _ x := by
    rw [← (b j).commutes]
    exact (hσ _).trans ((r.commutes _).trans ((b j).commutes _).symm)
  let τ : Res F →ₐ[Res K] Res F := { σ.toRingHom with commutes' := fix }
  suffices h : ∀ y, ∏ i, (τ.comp (b i)) y = ∏ i, b i y by
    obtain ⟨g,e⟩ := pi_factor _ _ h j
    exact ⟨g,fun x =>
      (Res.mapAlg_red g (finite_iso g) x).symm.trans ((DFunLike.congr_fun e.symm _).trans (hσ _))⟩
  intro y
  obtain ⟨x,hx⟩ := red_lift y
  have h : Red (algebraMap K F (Algebra.norm K x)) (∏ i, b i y) := by
    rw [Algebra.norm_eq_prod_embeddings]
    exact Red.prod fun i _ => hx.mapAlg _ _
  simp only [AlgHom.comp_apply,← map_prod,← h.eq,red_algebraMap,AlgHom.commutes]

end Lift

section Rigidity

variable {F : Type} [NormedField F] {K U : Subfield F} {σ τ : F ≃+* F}

/-- Subfield to which rigidity applies. -/
structure Rigid (K : Subfield F) : Prop where
  modest : Modest K
  closed : IsClosed (K : Set F)
  nontrivial : ∃ x ∈ K, 1 < ‖x‖

def Steady (K : Subfield F) (σ : F ≃+* F) : Prop :=
  ∀ x ∈ K, ‖σ x‖ = ‖x‖

lemma Fixes.steady (h : Fixes K σ) : Steady K σ := fun _ hx => congrArg norm (h _ hx)

lemma Steady.mono (h : Steady U σ) (le : K ≤ U) : Steady K σ := fun _ hx => h _ (le hx)

lemma Steady.distance (h : Steady K σ) {x y : F} (hx : x ∈ K) (hy : y ∈ K) :
    dist (σ x) (σ y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact h _ (K.sub_mem hx hy)

lemma Steady.isometry (h : Steady K σ) : Isometry (fun x : K => σ x) :=
  isometry_iff_dist_eq.mpr fun x y => h.distance x.property y.property

structure Firm (K : Subfield F) (σ : F ≃+* F) : Prop where
  steady : Steady K σ
  mem {x : F} : σ x ∈ K ↔ x ∈ K

lemma Firm.to (h : Firm K σ) : Set.MapsTo σ (K : Set F) K := fun _ => h.mem.mpr

lemma Firm.symm (h : Firm K σ) : Firm K σ.symm := by
  have hm {x} : σ.symm x ∈ K ↔ x ∈ K := by rw [← h.mem,σ.apply_symm_apply]
  refine ⟨fun x hx => ?_,hm⟩
  rw [← h.steady _ (hm.mpr hx),σ.apply_symm_apply]

lemma Firm.inv (h : Firm K σ) : Firm K σ⁻¹ := h.symm

lemma Firm.mul (h : Firm K σ) (g : Firm K τ) : Firm K (σ*τ) :=
  ⟨fun _ hx => (h.steady _ (g.to hx)).trans (g.steady _ hx),h.mem.trans g.mem⟩

lemma Fixes.firm (h : Fixes K σ) : Firm K σ :=
  ⟨h.steady,fun {x} => ⟨fun hx => σ.injective (h _ hx) ▸ hx,fun hx => by rwa [h _ hx]⟩⟩

@[instance_reducible]
def Rigid.nt (h : Rigid K) : NontriviallyNormedField K where
  non_trivial := by
    obtain ⟨x,hx,h⟩ := h.nontrivial
    exact ⟨⟨x,hx⟩,h⟩

lemma Rigid.of_closure (h : Modest K) (nt : ∃ x ∈ K, 1 < ‖x‖) :
    Rigid K.topologicalClosure :=
  ⟨h.topClosure,K.isClosed_topologicalClosure,
    nt.imp fun _ => And.imp_left (fun hx => K.le_topologicalClosure hx)⟩

lemma closure_approx (K : Subfield F) {x : F} (hx : x ∈ K.topologicalClosure)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ K, ‖x - y‖ < ε := by simpa only [dist_eq_norm] using! Metric.mem_closure_iff.mp hx ε hε

lemma Steady.closure_unique (h : Steady K.topologicalClosure σ)
    (g : Steady K.topologicalClosure τ) (e : ∀ x ∈ K, σ x = τ x) :
    ∀ x ∈ K.topologicalClosure, σ x = τ x := by
  intro x hx
  apply dist_le_zero.mp
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx _ (half_pos he)
  refine (dist_triangle _ (σ y) _).trans ?_
  rw [h.distance hx (K.le_topologicalClosure hy),e _ hy,
    dist_comm (τ y),g.distance hx (K.le_topologicalClosure hy)]
  exact (add_le_add hxy.le hxy.le).trans (by simp)

variable [CompleteSpace F]

lemma Steady.closure_firm (h : Steady K.topologicalClosure σ) (g : Firm K σ) :
    Firm K.topologicalClosure σ := by
  refine ⟨h,?_⟩
  intro x
  constructor
  · let := K.isClosed_topologicalClosure.completeSpace_coe
    intro hx
    obtain ⟨y,hy⟩ := closure_minimal (by
      intro a ha
      exact ⟨⟨σ.symm a,K.le_topologicalClosure (g.symm.to ha)⟩,σ.apply_symm_apply a⟩)
      h.isometry.isClosedEmbedding.isClosed_range hx
    exact σ.injective hy ▸ y.property
  · intro hx
    refine Metric.mem_closure_iff.mpr fun ε he => ?_
    obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx _ he
    exact ⟨σ y,g.to hy,(h.distance hx (K.le_topologicalClosure hy)).trans_lt hxy⟩

lemma Rigid.cpl (h : Rigid K) : CompleteSpace K := h.closed.completeSpace_coe

lemma Steady.algebraic (h : Steady K σ) (hr : Rigid K)
    {x : F} (hx : IsIntegral K x) : ‖σ x‖ = ‖x‖ := by
  let := hr.nt
  have := hr.cpl
  let : NormedAlgebra K F := {
    norm_smul_le a b := (norm_mul (a : F) b).le
  }
  exact algebraic_iso σ.toRingHom (fun a : K => h _ a.property) hx

lemma extend_dense_K (hr : Rigid K) {R : Type} [CommRing R]
    {L : Type} [NormedField L] [CompleteSpace L]
    (f : R →+* F) (g : R →+* L) (he : ∀ x, ‖g x‖ = ‖f x‖)
    (hd : closure (Set.range f) = (K : Set F)) :
    ∃ j : K →+* L, (∀ x, ‖j x‖ = ‖x‖) ∧ ∀ x y, y.val = f x → j y = g x := by
  let := hr.cpl
  let u := f.codRestrict K fun x => show f x ∈ (K : Set F) from hd ▸ subset_closure ⟨x,rfl⟩
  have hu : DenseRange u := by
    intro x
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    have hx : x.val ∈ closure (Set.range f) := hd.symm ▸ x.property
    obtain ⟨_,⟨y,rfl⟩,hy⟩ := Metric.mem_closure_iff.mp hx _ hε
    exact ⟨_,⟨y,rfl⟩,hy⟩
  obtain ⟨j,hj,e⟩ := extend_complete u g hu he
  exact ⟨j,hj,fun x y hy => (congrArg j (Subtype.ext hy)).trans (e x)⟩

variable [IsAlgClosed F] [Ambient F]

lemma Steady.finite (h : Steady K σ) (hr : Rigid K)
    {x : F} (hx : (conjugates K x).Finite) : ‖σ x‖ = ‖x‖ :=
  h.algebraic hr (Ambient.integral hr.modest hx)

/-- Extend an isometric map to the ambient field, remaining isometric on
the completed subfield. -/
lemma Rigid.move (hr : Rigid K) {R : Type} [CommRing R]
    (f g : R →+* F) (he : ∀ x, ‖g x‖ = ‖f x‖)
    (hd : closure (Set.range f) = (K : Set F)) :
    ∃ σ, Steady K σ ∧ ∀ x, σ (f x) = g x := by
  obtain ⟨j,hj,e⟩ := extend_dense_K hr f g he hd
  obtain ⟨σ,h⟩ := Ambient.move hr.modest K.subtype j
  exact ⟨σ,fun x hx => (congrArg norm (h ⟨x,hx⟩)).trans (hj _),
    fun x => (h ⟨_,show f x ∈ (K : Set F) from hd ▸ subset_closure ⟨x,rfl⟩⟩).trans (e _ _ rfl)⟩

end Rigidity
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
