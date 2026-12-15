module

public import OAI.NumberTheory.Beal.Gauss.Valid
public import OAI.NumberTheory.Beal.Cone.Costs
import OAI.NumberTheory.Beal.Gauss.Dominance
import OAI.NumberTheory.Beal.Gauss.BatchArch
import OAI.NumberTheory.Beal.Gauss.ConstantTensors
import OAI.NumberTheory.Beal.Gauss.Descent

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.Transcendence.Arith Filter Topology
open scoped BigOperators

variable {K A ν X : Type} [Field K] [NumberField K] [Field A]
    {i : K →+* A} {S : System i} [Fintype X] [Nonempty X] {T : Trial A ν X}

section
variable [Costs] (hs : Core S) [Finite ν]
  {J : Type} [Fintype J] [Nonempty J]
  {sign : J → ν → Bool} {d : Params K ν} {M : (K →+* ℂ) → ℝ}

include hs

private theorem pf_stage (R : Rows X) {ε : ℝ} (hε : 0 < ε)
    (h : T.Arch i d.radius M sign) :
    ∀ᶠ r in atTop,
      PolynomialFormula S d (fun σ => (1+ε) * M σ + T.dim) (T.stage S.arena R r)
        (T.stage S.arena R r S.cold d.w - ε) := by
  filter_upwards [Costs.concentration R (T.body_sep S.arena S.cold d.w) ε hε]
    with r hr
  obtain ⟨n,s,hn,hne,hcold,htyp⟩ := hr
  let := Fintype.ofFinite (T.batchTape R r s).idx
  refine PolynomialFormula.transfer hs (Nat.cast_pos.mpr hn)
    (hs.pf_sign (T.batchTape R r s).lay (T.batchTape_ne R r hne)
      (T.batchTape_int R r s) (h.batch R r hε htyp))
    (hs.bounded_poly _) (hs.bounded_stage T R r) ?_
  intro p _ w
  simp only [System.polyProf, ← T.batchTape_ord, Trial.stage]
  apply (sub_le_sub (Costs.ord_batch_le _ _ _ hne) hcold).trans
  exact le_of_eq (by ring)

private theorem empirical_pf (h : T.Arch i d.radius M sign) :
    PolynomialFormula S d (fun σ => M σ + T.dim) (T.price S.arena) (S.coldPrice T d.w) := by
  refine pf_eps (fun ε σ => (1+ε) * M σ + T.dim) (fun σ => ?_) ?_
  · have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using ((h0.const_add 1).mul_const (M σ)).add_const T.dim
  intro ε hε
  obtain ⟨R,hR⟩ := T.env.rows_exists
  exact pf_limit atTop _ (T.stage S.arena R)
    (fun r => T.stage S.arena R r S.cold d.w - ε)
    (fun _ => tendsto_const_nhds) (T.tendsto_stage _ hR.symm _)
    (fun v => hs.tendsto_stage T hR.symm _ v _)
    ((T.tendsto_stage _ hR.symm _ _).sub_const ε)
    (pf_stage hs R hε h)
end

section
variable [CharZero A] [Algebra.IsAlgebraic ℚ A]

private theorem torus_bound (P : MvPolynomial ν A) :
    ∃ c, ∀ σ : A →+* ℂ, ∀ z : ν → ℂ, (∀ j, ‖z j‖ = 1) →
      ‖MvPolynomial.eval₂Hom σ z P‖ ≤ Real.exp c := by
  obtain ⟨M,hM⟩ := exists_arch (algebraMap ℚ A) (fun d : P.support => P.coeff d)
  obtain ⟨c,hc⟩ := (Set.finite_range M).bddAbove
  refine ⟨c, fun σ z hz => ?_⟩
  rw [expand le_rfl]
  apply (norm_sum_le _ _).trans
  apply le_trans _ ((hM σ).trans (Real.exp_le_exp.mpr (hc ⟨_,rfl⟩)))
  simp [mon, Finsupp.prod, norm_prod, hz]

omit [NumberField K] in
private theorem uniform (i : K →+* A) (T : Trial A ν X) :
    ∃ c, T.Arch i (fun _ _ => 0) (fun _ => c) (fun _ : Unit => fun _ => false) := by
  choose B hB using fun t : X × T.gears.idx => torus_bound (T.gears.coeff t.1 t.2)
  obtain ⟨c,hc⟩ := (Set.finite_range B).bddAbove
  refine ⟨c, fun σ z hz => ⟨fun _ _ => c, ?_, by simp⟩⟩
  intro _ x k
  rw [← norm_prod, ← map_prod]
  exact (hB (x,k) σ z (by simpa using hz)).trans (Real.exp_le_exp.mpr (hc ⟨_,rfl⟩))

variable [Costs]

private theorem bound [Finite ν] (hs : Core S) (T : Trial A ν X) (v : FinPlace K) :
    ∃ C, ∀ w t, 0 < t → S.mean v t (S.loss T w) ≤ t * C := by
  obtain ⟨c,hc⟩ := uniform i T
  refine ⟨(c + T.dim) / v.place.weight, fun w t ht => ?_⟩
  let d : Params K ν := ⟨{v}, t, ht, w, fun _ => w, fun _ => w, 0, le_rfl⟩
  have hz : d.radius = fun _ _ => 0 := by funext σ j; simp [Params.radius, d]
  rw [← hz] at hc
  rw [← mul_div_assoc, le_div_iff₀' v.place.weight_pos]
  unfold System.loss
  simpa [PolynomialFormula, d, System.coldPrice] using empirical_pf hs hc

private theorem valid (hs : Core S) : S.Valid where
  hom := hs.cold_hom
  nonneg T w _ _ _ s := sub_nonneg.mpr (hs.price_le T w s)
  bdd T w v _ _ := (Mean.Bdd.const (S.coldPrice T w)).sub (hs.bounded_price T v _ w)
  bound := by
    intro ν X _ _ _ T v
    let := Fintype.ofFinite X
    exact bound hs T v
  pf := by
    intro ν X _ _ _ T w V t ht M w₁ w₂ q hq J _ _ sign h
    exact empirical_pf (d := ⟨V,_,ht,w,w₁,w₂,q,hq⟩) hs h

end

public theorem existence [Costs] : Existence := by
  intro K A _ _ _ _ _ _ i
  obtain ⟨S,hs⟩ := exists_core i
  exact ⟨S, valid hs⟩

end OAI.NumberTheory.Beal.Gauss
