module
import OAI.NumberTheory.Langlands.TwistBasic
public import OAI.NumberTheory.Langlands.FiniteRS.GCD.ShortTests

/-!
# Nonvanishing and duality
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS.GCD

open MeasureTheory.Langlands RepresentationTheory.Langlands

open _root_.MeasureTheory Filter BZ MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [MeasurableSpace K] [BorelSpace K] {n m d : ℕ}

def Hit (ψ : AddCharacter K) (π : SmRep (MGL n K)) (τ : SmRep (MGL m K))
    (x y : Irr K) (s : ℂ) :=
  ∃ I, Test ψ π τ I ∧ (I / (pairL x y).val) s ≠ 0

variable {ψ : AddCharacter K} {π : SmRep (MGL n K)} {τ : SmRep (MGL m K)}
  {x y : Irr K} {s : ℂ}

lemma Hit.hiso {n' m'} {π' : SmRep (MGL n' K)} {τ' : SmRep (MGL m' K)}
    (h : Hit ψ π τ x y s) (i : HIso π π') (j : HIso τ τ') : Hit ψ π' τ' x y s :=
  h.imp (fun _ => And.imp_left (fun t => t.hiso i j))

lemma Hit.swap [PairTheory] (h : Hit ψ π τ x y s) : Hit ψ⁻¹ τ π y x s := by
  obtain ⟨_,t,h⟩ := h
  exact ⟨_,t.swap,by rwa [L_sym]⟩

variable [CrossingInput]
  {σ : SmRep (MGL (m+d) K)}


private lemma dual_decompose (hx : Standard σ x) (hy : Standard τ y)
    (hψ : ψ ≠ 1) {μ} (hμ : IsMeasure μ) {W V Φ} (t : Tests ψ σ τ W V Φ) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℂ) (z : ι → Mer),
      dualZ ψ μ W V Φ = ∑ i, Mer.const (w i) * Mer.reflect 1 (z i) ∧
      ∀ i, ∃ U F, Tests ψ⁻¹ (σ.pull GK.theta) (τ.pull GK.theta) U (RS.tilde V) F ∧
        z i = primalZ μ U (RS.tilde V) F := by
  obtain ⟨S,hS,hs⟩ := t.dual_support hψ
  obtain ⟨ι,_,A,w,_,quad⟩ := quadrature t.dual_slice_lc hS hS.measurableSet
    (matMeasure _ _ ψ.haar) hS.measure_lt_top.ne
  choose F t' e using fun i => t.dual_primal hψ (A i)
  let z i := primalZ μ (flipW W (A i)) (RS.tilde V) (F i)
  refine ⟨ι, inferInstance,w,z,good_ext ?_,fun i => ⟨_,_,t' i,rfl⟩⟩
  let := hμ.sigmaFinite
  have slice : ∀ᶠ s in leftHalf, ∀ i, z i (1-s) = ∫ g, dual W V Φ s (g,A i) ∂μ := by
    apply eventually_all.mpr
    intro i
    filter_upwards [(left_reflect 1).eventually
      (primal_far hx.theta hy.theta (inv_ne_one.mpr hψ) hμ (t' i))] with s v
    simp_rw [e]
    exact v.eq.trans (hμ.inv ((t' i).primal_lc _).continuous.measurable
      ((t' i).primal_inv _)).integral_eq.symm

  filter_upwards [(dual_far hx hy hψ hμ t).filter_mono good_left,slice.filter_mono good_left,
    eventually_all.mpr (fun i => good_reg (Mer.const (w i) * Mer.reflect 1 (z i)))]
    with s v h reg
  rw [Mer.sum_apply (fun i _ => reg i),v.eq,dualMeasure,integral_prod_symm _ v.integrable]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=S), quad]
  · simp [h]
  · intro a b e
    rw [show (fun g => dual W V Φ s (g,a)) = _ from congrFun e s]
  · intro a ha; simp [hs a ha]


variable [Theory] [PairTheory]

private lemma hit_aux (hm : 0 < m) (l : m ≤ n) (hx : Standard π x) (hy : Standard τ y)
    (hψ : ψ ≠ 1) (h : Hit ψ π τ x y s) :
    Hit ψ⁻¹ (π.pull GK.theta) (τ.pull GK.theta) x.dual y.dual (1-s) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨_,t,ne⟩ := h
  obtain ⟨W,V,Φ,p,rfl⟩ := saturate hx hy hψ t (dQ_measure ψ)
  obtain ⟨ι,_,w,z,e,r⟩ := dual_decompose hx hy hψ (dQ_measure ψ) (p.hat hψ)
  let B i := Mer.reflect 1 (z i / (pairL x.dual y.dual).val)
  have eq : (starL x y).val⁻¹ * (∑ i, Mer.const (w i) * Mer.reflect 1 (z i)) =
      ∑ i, Mer.const (w i) * B i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_left_comm]
    congr 1
    unfold B
    rw [div_eq_inv_mul,map_mul,map_inv₀]; rfl
  rw [div_eq_inv_mul,fe_normal.mpr (upper hm hx hy hψ (dQ_measure ψ) p).1,e,eq] at ne
  by_contra none
  let Z (f : Mer) := f ∈ Mer.Reg s ∧ f s = 0
  have mul {f g} (hf : f ∈ Mer.Reg s) (hg : Z g) : Z (f*g) :=
    ⟨mul_mem hf hg.1, by rw [Mer.mul_apply hf hg.1,hg.2,mul_zero]⟩

  have bz i : Z (Mer.const (w i) * B i) := by
    obtain ⟨_,_,t',e'⟩ := r i
    have di := inv_ne_one.mpr hψ
    refine mul (Mer.const_mem_Reg ..) ?_
    unfold B; rw [e']
    refine ⟨Laurent_reg _ s (reflect_Laurent _
      (upper hm hx.theta hy.theta di (dQ_measure ψ) t').2),?_⟩
    rw [Mer.reflect_apply]
    exact not_not.mp (fun hn => none ⟨_,test_primal hm hx.theta hy.theta di ψ t',hn⟩)
  have sz : Z (∑ i, Mer.const (w i) * B i) :=
    ⟨sum_mem (fun i _ => (bz i).1),by
      rw [Mer.sum_apply (fun i _ => (bz i).1)]
      exact Finset.sum_eq_zero fun i _ => (bz i).2⟩
  refine ne (mul ?_ (mul ?_ sz)).2
  · change (Mer.const _)⁻¹ ∈ Mer.Reg s
    rw [← map_inv₀]
    exact Mer.const_mem_Reg ..
  · apply Laurent_reg (resCard K) s
    simpa using degree_Laurent (PairFactors.degree hψ x y).inv


private lemma hit_forward (hn : 0 < n) (hm : 0 < m) (hx : Standard π x) (hy : Standard τ y)
    (hψ : ψ ≠ 1) (h : Hit ψ π τ x y s) :
    Hit ψ⁻¹ (π.pull GK.theta) (τ.pull GK.theta) x.dual y.dual (1-s) := by
  rcases le_total m n with l|l
  · exact hit_aux hm l hx hy hψ h
  · simpa using (hit_aux hn l hy hx (inv_ne_one.mpr hψ) h.swap).swap


lemma hit_dual (hn : 0 < n) (hm : 0 < m) (hx : Standard π x) (hy : Standard τ y)
    (hψ : ψ ≠ 1) :
    Hit ψ π τ x y s ↔ Hit ψ⁻¹ (π.pull GK.theta) (τ.pull GK.theta) x.dual y.dual (1-s) := by
  refine ⟨hit_forward hn hm hx hy hψ,fun h => ?_⟩
  have e (k) : GK.theta.comp GK.theta = .id (MGL k K) :=
    DFunLike.ext _ _ contragredient_contragredient
  simpa [← SmRep.pull_comp,e,SmRep.pull_id,Irr.dual_dual] using
    hit_forward hn hm hx.theta hy.theta (inv_ne_one.mpr hψ) h

end OAI.NumberTheory.Langlands.FiniteRS.GCD
