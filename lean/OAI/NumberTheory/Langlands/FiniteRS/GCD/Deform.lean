module
import OAI.NumberTheory.Langlands.AddCharacter.ScaleUltra
public import OAI.NumberTheory.Langlands.FiniteRS.GCD.Standard
import OAI.NumberTheory.Langlands.BZ.WhOperations
import OAI.NumberTheory.Langlands.MaxK
import OAI.NumberTheory.Langlands.FiniteRS.JacquetGrowth
import OAI.NumberTheory.Langlands.ProductMap

/-!
# Entire deformation of Whittaker functionals

We keep an *ordinary* smooth representation surjecting onto
all fibers, so that a family through any given vector exists; and
functionals which are entire on every such family. On multiplying
(normalized lower parabolic induction), one gets this property
directly for vectors on the open cell, hence for all vectors by
taking Whittaker coinvariants.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS.GCD

open MeasureTheory.Langlands

open _root_.MeasureTheory Filter BZ MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

open scoped TensorProduct _root_.Topology

variable {n a b : ℕ}

/-- A family with Whittaker functional. -/
def Family (ψ : AddCharacter K) (A : ℂ → SmRep (MGL n K)) : Prop :=
  ∃ (S : SmRep (MGL n K)) (q : ∀ z, S.Hom (A z)) (L : ∀ z, wh ψ (A z)),
    (∀ z, Function.Surjective (q z)) ∧ (∀ z, IsBasis (L z)) ∧
      ∀ v : S, Differentiable ℂ (fun z => (L z).val (q z v))

variable {ψ : AddCharacter K}

omit [LocalFld K] [IsUltrametricDist K] in
lemma Family.const {π : SmRep (MGL n K)} (h : Line ψ π) :
    Family ψ (fun _ => π) := by
  obtain ⟨L,hL⟩ := h
  exact ⟨π, fun _ => SmRep.Hom.id π, fun _ => L,
    fun _ => Function.surjective_id, fun _ => hL, fun _ => differentiable_const _⟩


omit [LocalFld K] [IsUltrametricDist K] in
private lemma family_criterion {A : ℂ → SmRep (MGL n K)} (L : ∀ z, wh ψ (A z))
    (basis : ∀ z, IsBasis (L z))
    (through : ∀ z (x : A z), ∃ v : (∀ t, A t), v z = x ∧
      (∀ᶠ g in 𝓝 (1 : MGL n K), ∀ t, (A t).ρ g (v t) = v t) ∧
      ∀ g, Differentiable ℂ (fun t => (L t).val ((A t).ρ g (v t)))) :
    Family ψ A := by
  let ρ (g) : Module.End ℂ (∀ z, A z) :=
    LinearMap.pi (fun z => ((A z).ρ g).comp (LinearMap.proj z))
  have mul g h v : ρ (g*h) v = ρ g (ρ h v) :=
    funext fun z => (A z).ρ_mul g h (v z)
  have one v : ρ 1 v = v := funext fun z => (A z).ρ_one _
  let M : Submodule ℂ (∀ z, A z) := {
    carrier := {v | (∀ᶠ g in 𝓝 1, ρ g v = v) ∧ ∀ g,
      Differentiable ℂ (fun z => (L z).val (ρ g v z))}
    zero_mem' := by simp
    add_mem' := fun hw hv =>
      ⟨by filter_upwards [hw.1,hv.1] with g h h'; rw [map_add,h,h'],
        fun g => by
          simp only [map_add, Pi.add_apply]
          exact (hw.2 g).add (hv.2 g)⟩

    smul_mem' := fun c _ hv =>
      ⟨by filter_upwards [hv.1] with g h; rw [map_smul,h],
        fun g => by
          simp only [map_smul, Pi.smul_apply,smul_eq_mul]
          exact (hv.2 g).const_mul c⟩ }
  have stable g v (hv : v ∈ M) : ρ g v ∈ M := by
    refine ⟨?_, fun h => by rw [← mul]; exact hv.2 _⟩
    have ht : Tendsto (fun h => g⁻¹ * h * g) (𝓝 1) (𝓝 1) := by
      simpa using (show Continuous (fun h => g⁻¹ * h * g) by fun_prop).tendsto 1
    filter_upwards [ht.eventually hv.1] with h e
    rw [← mul, show h*g = g * (g⁻¹ * h * g) by simp [mul_assoc], mul,e]
  let S : SmRep (MGL n K) := {
    V := M
    ρ := {
      toFun g := (ρ g).restrict (fun _ => stable g _)
      map_one' := LinearMap.ext fun v => Subtype.ext (one v.val)
      map_mul' g h := LinearMap.ext fun v => Subtype.ext (mul g h v.val) }
    smooth v := v.property.1.mono fun _ e => Subtype.ext e }
  let q (z) : S.Hom (A z) := ⟨(LinearMap.proj z).comp M.subtype, fun _ _ => rfl⟩
  refine ⟨S,q,L,fun z x => ?_,basis, ?_⟩
  · obtain ⟨v,e,h,h'⟩ := through z x
    exact ⟨⟨v,h.mono (fun _ => funext),h'⟩, e⟩
  · rintro ⟨v,hv⟩
    have := hv.2 1
    rw [one] at this
    exact this


lemma Family.twist {π : SmRep (MGL n K)} (h : Line ψ π)
    (t : ℂ → ℂ) (ht : Differentiable ℂ t) :
    Family ψ (fun z => π.detTwist (LocalChar.normPow K (t z))) := by
  obtain ⟨L,hL⟩ := h
  refine family_criterion (fun _ => whTwist L _) (fun z => ?_) (fun z x => ?_)
  · refine ⟨hL.char, fun e => hL.ne ?_, ?_⟩
    · have := congrArg Subtype.val e; exact Subtype.ext this
    · rw [wh_detTwist]
      exact hL.rank
  · let v : π := x
    refine ⟨fun _ => v, rfl, ?_, fun g => ?_⟩
    · filter_upwards [π.smooth v,(isOpen_maxK n K).mem_nhds (maxK n K).one_mem] with g hg hk z
      rw [π.detTwist_ρ,hg,normPow_det,nu_of_mem_maxK hk,one_smul]
    · simp only [← whFn_apply,whFn_whTwist,normPow_det,nu_apply,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (detNorm_pos g).ne')]
      fun_prop


variable [CrossingInput]

private lemma open_entire (h : a+b=n) {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)}
    (hψ : ψ ≠ 1) (L : ℂ → wh ψ (lowerProdAt h π τ))
    (he : ∀ v, OnOpen h v → Differentiable ℂ (fun z => (L z).val v)) (v) :
    Differentiable ℂ (fun z => (L z).val v) := by
  let F := LinearMap.pi (fun z => (L z).val)
  let S : Submodule ℂ (ℂ → ℂ) := {
    carrier := {f | Differentiable ℂ f}
    zero_mem' := differentiable_const 0
    add_mem' := Differentiable.add
    smul_mem' := fun c _ hf => Differentiable.const_mul hf c }
  change F v ∈ S
  rw [← Submodule.Quotient.mk_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro p
  let G := p.comp (S.mkQ.comp F)
  have hv : G ∈ wh ψ _ := by
    rw [mem_wh]
    intro u hu x
    have e : F ((lowerProdAt h π τ).ρ u x) = (ψ u.simpleSum : ℂ) • F x :=
      funext fun z => (L z).property u hu x
    simp [G,e]
  have eq : (⟨G,hv⟩ : wh ψ _) = 0 := by
    apply wh_ext_onOpen hψ
    intro x hx
    have h0 : S.mkQ (F x) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (he x hx)
    change p (S.mkQ (F x)) = 0
    rw [h0,map_zero]
  change (⟨G,hv⟩ : wh ψ _).val v = 0
  rw [eq]; rfl


lemma Family.product {π : ℂ → SmRep (MGL a K)} {τ : ℂ → SmRep (MGL b K)}
    (hp : Family ψ π) (ht : Family ψ τ) (h : a+b=n) :
    Family ψ (fun z => lowerProdAt h (π z) (τ z)) := by
  borelize K
  obtain ⟨S,p,L,sp,bp,ep⟩ := hp
  obtain ⟨T,t,M,st,bt,et⟩ := ht
  have hψ := (bp 0).char
  let q z := lowerProdMap h (p z) (t z)
  let N z := lam h (L z) (M z)
  refine ⟨_,q,N,fun z => lowerProdMap_surjective h (sp z) (st z),
    fun z => (bp z).lam_basis (bt z) h, ?_⟩
  refine open_entire h hψ (fun z => whPull ψ (q z) (N z)) ?_
  intro v hv
  let U := fun X => lowerEval h S T (rad₂ a b h X) v
  let c := fun X => (ψ (simpleSum (rad₂ a b h X)) : ℂ)⁻¹
  have lc : IsLocallyConstant (fun X => (c X,U X)) :=
    ((ψ.locallyConstant_ultra.comp (fun z => (z:ℂ)⁻¹)).comp_continuous
      (continuous_simpleSum.comp (continuous_rad₂ h))).prodMk
        ((lc_lower h v).comp_continuous (continuous_rad₂ h))
  have comp : IsCompact (tsupport U) := compact_onOpen hv
  let μ := matMeasure (Fin a) (Fin b) ψ.haar
  obtain ⟨ι,_,x,r,_,quad⟩ := quadrature lc comp comp.measurableSet μ comp.measure_lt_top.ne
  let D z := (tensorEval (L z).val (M z).val).comp (TensorProduct.map (p z).toLinearMap (t z).toLinearMap)

  have eq z : (N z).val (q z v) = ∑ i, r i * (c (x i) * D z (U (x i))) := by
    have hv' : OnOpen h (q z v) := by
      intro g hg
      simp only [q,lowerEval_lowerProdMap] at hg
      exact hv g (fun e => hg (by rw [e,map_zero]))
    have e : inducedWhIntegrand h (L z) (M z) (q z v) = (fun X => c X * D z (U X)) := by
      funext X
      simp [inducedWhIntegrand,q,c,D,U,lowerEval_lowerProdMap]
    rw [show N z = inducedWh ψ.haar h (L z) (M z) from rfl,inducedWh_onOpen hψ _ _ _ _ hv',e,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=tsupport U)]
    · apply quad
      intro a b hab
      rw [(Prod.mk.inj hab).1,(Prod.mk.inj hab).2]
    · intro X hx
      rw [image_eq_zero_of_notMem_tsupport hx,map_zero,mul_zero]
  have d u : Differentiable ℂ (fun z => D z u) := by
    induction u with
    | add _ _ ih jh => simp_rw [map_add]; exact ih.add jh
    | tmul v w =>
      simp only [D,LinearMap.comp_apply,TensorProduct.map_tmul,tensorEval_tmul]
      exact (ep v).mul (et w)
  change Differentiable ℂ (fun z => (N z).val (q z v))
  simp_rw [eq]
  fun_prop

end OAI.NumberTheory.Langlands.FiniteRS.GCD
