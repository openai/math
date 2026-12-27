module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BaseExtension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Strict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.PeriodAction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR.DRConstant

/-!
# Potential admissibility

* Admissibility descends along finite extensions for dR, and along
  finite unramified extensions in general (via a trace calculation).
* Potential semistability is stable under the expected operations,
  and implies de Rham.
* Weights and (potential) admissibility for products.
* Examples: twists, Artin representations.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

open Module CategoryTheory
open scoped BSD.ModuleTop Topology

lemma separability_delta {F L E : Type*} [Field F] [Field L] [Field E]
    [Algebra F L] [Algebra F E] [IsAlgClosed E]
    [FiniteDimensional F L] [Algebra.IsSeparable F L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι F L)
    (f g : L →ₐ[F] E) [DecidableEq (L →ₐ[F] E)] :
    ∑ i, f (b.traceDual i) * g (b i) = if g = f then 1 else 0 := by
  refine Fintype.linearIndependent_iffₛ.mp (linearIndependent_algHom_toLinearMap F L E)
    (fun h => ∑ i, f (b.traceDual i) * h (b i)) (fun h => if h = f then 1 else 0) ?_ g
  ext x
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
    smul_eq_mul, Finset.sum_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, _root_.ite_true]
  conv_rhs => rw [← b.traceDual.sum_repr x]
  simp only [map_sum, f.commutes, Basis.traceDual_repr_apply, Algebra.traceForm_apply,
    Algebra.smul_def, trace_eq_sum_embeddings, Finset.sum_mul, map_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {p : Nat.Primes}

lemma Embedded.delta (E : Embedded p) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ_[p] E) (g : Gp p) [Decidable (g ∈ E.range.fixingSubgroup)] :
    ∑ i, algebraMap E (BDR p) (b.traceDual i) *
      (g • algebraMap E (BDR p) (b i)) = if g ∈ E.range.fixingSubgroup then 1 else 0 := by
  classical
  let f := IsScalarTower.toAlgHom ℚ_[p] E (PadicAlgCl p)
  have e : g.toAlgHom.comp f = f ↔ g ∈ E.range.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · rintro h _ ⟨x,rfl⟩; exact DFunLike.congr_fun h x
    · intro h; exact DFunLike.ext _ _ fun x => h _ ⟨x,rfl⟩
  simp_rw [IsScalarTower.algebraMap_apply E (PadicAlgCl p) (BDR p), BDR.smul_algebraMap,
    ← map_mul, ← map_sum]
  exact (congrArg (algebraMap _ (BDR p)) (separability_delta b f (g.toAlgHom.comp f))).trans
    (by simp [e])

variable {k : Kind} {K L : Base p} {V W : CRep ℚ_[p] (GalAbs K)}

lemma Kind.ring_smul (g : Gp p) {x} (hx : x ∈ k.ring p) : g • x ∈ k.ring p := by
  cases k
  · trivial
  · exact BDR.smul_mem_cris _ hx
  · exact BDR.smul_mem_st _ hx

/-- Every period upstairs expands in a fixed coefficient basis over ℚ_p,
with periods downstairs. Assumes membership in the upstairs Galois subgroup
is tested by fixing the upstairs coefficient field. -/
lemma D.descent (hl : K ≤ L)
    (test : ∀ g : GalAbs K, K.iota g ∈ (k.coeff L).range.fixingSubgroup ↔
      g ∈ (K.res L hl).toMonoidHom.range)
    {ι : Type*} [Fintype ι] (b : Basis ι ℚ_[p] (k.coeff L))
    (x : D k L (V.res (K.res L hl))) :
    ∃ y : ι → D k K V, ∑ i, b i • (y i).val = x.val := by
  classical
  let H := (K.res L hl).toMonoidHom.range
  let Q := GalAbs K ⧸ H
  have : Finite Q := H.quotient_finite_of_isOpen (K.isOpen_range_res L hl)
  let := Fintype.ofFinite Q
  let r : Q → GalAbs K := Quotient.out
  have hr (q : Q) : (r q : Q) = q := Quotient.out_eq q
  have fix (z : D k L (V.res (K.res L hl))) (g : GalAbs K) (hg : g ∈ H) :
      Periods.gal K V g z.val = z.val := by
    obtain ⟨g,rfl⟩ := hg
    exact (Periods.gal_res K V L hl g _).symm.trans (z.property.1 g)
  have trace (z : D k L (V.res (K.res L hl))) :
      ∑ q : Q, Periods.gal K V (r q) z.val ∈ D.space k K V := by
    constructor
    · intro g
      rw [_root_.map_sum]
      refine Fintype.sum_equiv (MulAction.toPerm g) _ _ fun q => ?_
      rw [← Periods.gal_mul]
      change _ = Periods.gal K V (r (g • q)) z.val
      let a := r (g • q)
      have hmem : a⁻¹ * (g * r q) ∈ H :=
        QuotientGroup.eq.mp ((hr (g • q)).trans
          (congrArg ((g • ·) : Q → Q) (hr q)).symm)
      rw [← mul_inv_cancel_left a (g * r q), Periods.gal_mul, fix _ _ hmem]
    · intro l
      rw [Periods.sum_apply]
      exact (k.ring p).sum_mem fun q _ => Kind.ring_smul _ (z.property.2 _)
  refine ⟨fun i => ⟨_,trace (b.traceDual i • x)⟩, ?_⟩
  change ∑ i, b i • (∑ q : Q, Periods.gal K V (r q) (b.traceDual i • x.val)) = _
  simp only [← IsScalarTower.algebraMap_smul (BDR p) (b _) _,
    ← IsScalarTower.algebraMap_smul (BDR p) (b.traceDual _) _,
    Finset.smul_sum, Periods.gal_smul, ← mul_smul]
  rw [Finset.sum_comm]
  let q0 : Q := ((1 : GalAbs K) : Q)
  have delta (q : Q) := (k.coeff L).delta b.traceDual (K.iota (r q))
  simp_rw [Basis.traceDual_traceDual, test] at delta
  simp_rw [← Finset.sum_smul, delta]
  have mem (q : Q) : r q ∈ H ↔ q0 = q := by
    simpa [hr, q0] using (QuotientGroup.eq (a := 1) (b := r q) (s := H)).symm
  rw [Finset.sum_eq_single q0]
  · rw [_root_.ite_eq_left ((mem q0).mpr rfl), one_smul, fix x _ ((mem q0).mpr rfl)]
  · intro q _ hq
    rw [_root_.ite_eq_right (fun h => hq ((mem q).mp h).symm), zero_smul]
  · exact fun h => (h (Finset.mem_univ _)).elim

lemma D.span_res (hl : K ≤ L)
    (test : ∀ g : GalAbs K, K.iota g ∈ (k.coeff L).range.fixingSubgroup ↔
      g ∈ (K.res L hl).toMonoidHom.range) :
    span k L (V.res (K.res L hl)) = span k K V := by
  apply le_antisymm
  · intro z hz
    refine span_induction z hz (fun _ _ => (span k K V).add_mem) ?_
    intro c hc x
    obtain ⟨y,hy⟩ := descent hl test (finBasis _ _) x
    apply smul_span hc
    rw [← hy]
    apply (span k K V).sum_mem
    intro i _
    rw [← IsScalarTower.algebraMap_smul (BDR p)]
    exact smul_mem_span k K V (y i).property (k.coeff_mem L _)
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,b,hb,rfl⟩
    exact smul_mem_span k L _ (mem_space_res k K V L hl hx) hb

lemma IsAdm.descent {hl : K ≤ L} (h : IsAdm k L (V.res (K.res L hl)))
    (test : ∀ g : GalAbs K, K.iota g ∈ (k.coeff L).range.fixingSubgroup ↔
      g ∈ (K.res L hl).toMonoidHom.range) :
    IsAdm k K V where
  finite := h.finite
  spans v := by
    rw [← D.span_res hl test]
    exact h.spans v

lemma IsDR.of_res {hl : K ≤ L} (h : IsDR L (V.res (K.res L hl))) :
    IsDR K V :=
  h.descent fun g => (K.mem_range_res L hl g).symm

lemma IsAdm.of_res_unramified {hl : K ≤ L} (h : IsAdm k L (V.res (K.res L hl)))
    (hu : localInertia K ≤ (K.res L hl).toMonoidHom.range) :
    IsAdm k K V :=
  h.descent fun g => by
    cases k
    · exact (K.mem_range_res L hl g).symm
    · exact (K.mem_range_res_unramified L hl hu g).symm
    · exact (K.mem_range_res_unramified L hl hu g).symm

lemma IsDR.of_resBase {V : CRep ℚ_[p] (Gp p)} (h : IsDR L (V.res L.iota)) :
    IsDR (base p) V := by
  rw [← L.res_base] at h
  exact IsDR.of_res h

lemma IsPotST.dr (h : IsPotST K V) : IsDR K V := by
  obtain ⟨M,hl,hM⟩ := h
  exact IsDR.of_res hM.isDR

lemma IsAdm.res_trans {hl : K ≤ L} (h : IsAdm k L (V.res (K.res L hl)))
    (M : Base p) (hm : L ≤ M) : IsAdm k M (V.res (K.res M (hl.trans hm))) := by
  rw [K.res_trans L M hl hm]
  exact h.res M hm

lemma IsPotST.res (h : IsPotST K V) (L : Base p) (hl : K ≤ L) :
    IsPotST L (V.res (K.res L hl)) := by
  obtain ⟨M,hm,ha⟩ := h
  obtain ⟨N,hln,hmn⟩ := exists_ge_ge L M
  have hN := ha.res_trans N hmn
  rw [K.res_trans L N hl hln] at hN
  exact ⟨N,hln,hN⟩

lemma IsPotST.resBase {V : CRep ℚ_[p] (Gp p)} (h : IsPotST (base p) V) (L : Base p) :
    IsPotST L (V.res L.iota) := by
  rw [← L.res_base]
  exact h.res L _

lemma IsPotST.joint (h : IsPotST K V) (h' : IsPotST K W) :
    ∃ (M : Base p) (hm : K ≤ M),
      IsST M (V.res (K.res M hm)) ∧ IsST M (W.res (K.res M hm)) := by
  obtain ⟨L,hl,hL⟩ := h
  obtain ⟨M,hm,hM⟩ := h'.res L hl
  exact ⟨M,hl.trans hm,hL.res_trans M hm,by rw [K.res_trans L M hl hm]; exact hM⟩

lemma IsPotST.tensor_pot [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]
    [Module.Finite ℚ_[p] W] [IsModuleTopology ℚ_[p] W]
    (h : IsPotST K V) (h' : IsPotST K W) :
    IsPotST K (V.tensor W) := by
  obtain ⟨M,hm,hV,hW⟩ := h.joint h'
  exact ⟨M,hm,(hV.tensor_adm hW).of_surjective LinearMap.id (fun _ _ => rfl)
    (fun u => ⟨u,rfl⟩)⟩

lemma IsAdm.prod_adm (h : IsAdm k K V) (h' : IsAdm k K W) :
    IsAdm k K (V.prod W) where
  finite := have := h.finite; have := h'.finite; inferInstance
  spans z := by
    let f : V ⟶ V.prod W := CRep.Hom.prod (𝟙 _) 0
    let g : W ⟶ V.prod W := CRep.Hom.prod 0 (𝟙 _)
    have hz : z = f.hom z.1 + g.hom z.2 := Prod.ext (add_zero _).symm (zero_add _).symm
    rw [hz, map_add, ← Periods.map_pure, ← Periods.map_pure]
    exact (D.span _ _ _).add_mem (D.map_span f (h.spans _)) (D.map_span g (h'.spans _))

lemma IsPotST.prod_pot (h : IsPotST K V) (h' : IsPotST K W) :
    IsPotST K (V.prod W) := by
  obtain ⟨M,hm,hV,hW⟩ := h.joint h'
  exact ⟨M,hm,(hV.prod_adm hW).of_surjective LinearMap.id (fun _ _ => rfl)
    (fun u => ⟨u,rfl⟩)⟩

lemma Weights.prod_weights {lo hi : ℤ} (h : Weights K V lo hi) (h' : Weights K W lo hi) :
    Weights K (V.prod W) lo hi := by
  let f : V ⟶ V.prod W := CRep.Hom.prod (𝟙 _) 0
  let g : W ⟶ V.prod W := CRep.Hom.prod 0 (𝟙 _)
  let a := V.fst W
  let b := V.snd W
  have ef : (a ≫ f) + (b ≫ g) = 𝟙 _ :=
    CRep.hom_ext fun _ => Prod.ext (add_zero _) (zero_add _)
  have sum (x : DR K (V.prod W)) :
      DR.map K f (DR.map K a x) + DR.map K g (DR.map K b x) = x := by
    unfold DR.map
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply (f := D.map _ _ g),
      ← D.map_comp, ← D.map_comp, ← LinearMap.add_apply, ← D.map_add,
      ef, D.map_id, LinearMap.id_apply]
  constructor
  · refine top_unique fun x _ => ?_
    rw [← sum x]
    exact (DR.fil _ _ _).add_mem (DR.map_mem_fil K f (by rw [h.1]; trivial))
      (DR.map_mem_fil K g (by rw [h'.1]; trivial))
  · refine bot_unique fun x hx => ?_
    have hx1 := DR.map_mem_fil K a hx
    have hx2 := DR.map_mem_fil K b hx
    rw [h.2, Submodule.mem_bot] at hx1
    rw [h'.2, Submodule.mem_bot] at hx2
    rw [Submodule.mem_bot, ← sum x, hx1, hx2, map_zero, map_zero, add_zero]

lemma chiQp_iota (g : GalAbs K) :
    chiQp p (K.iota g) = algebraMap _ ℚ_[p] (cyc K p g).val :=
  (chiQp_apply _ _).trans (by rw [cyc_restrict p (K.iota g) g K.clos.toRingEquiv.toRingHom
    (K.iota_apply g)])

variable [Module.Finite ℚ_[p] V]

open BDR in
lemma of_chiQp (i : ℤ) (h : ∀ (g : GalAbs K) (v : V), V.ρ g v = chiQp p (K.iota g) ^ i • v) :
    IsCris K V ∧ Weights K V i i := by
  suffices hs : ∀ v, Periods.pure p V v ∈ D.span .cris K V ∧
      Periods.pure p V v ∈ DR.block K V i i from
    ⟨⟨inferInstance, fun v => (hs v).1⟩,(of_block (fun v => (hs v).2)).2⟩
  intro v
  let x := t p ^ (-i) • Periods.pure p V v
  have hx : x ∈ D.space .cris K V := by
    constructor
    · intro g
      dsimp only [x]
      rw [Periods.gal_smul, Periods.gal_pure, smul_t_zpow, h, map_smul, zpow_neg,
        smul_assoc, smul_comm (t p ^ (-i)), inv_smul_smul₀ (chiQp_zpow_ne_zero _ _)]
    · exact fun _ => (cris p).mul_mem (t_zpow_mem_cris p _) ((cris p).algebraMap_mem _)
  have hm : Periods.pure p V v ∈ Periods.fil p V 0 :=
    fun _ => (mem_fil_zero ..).mpr ((plus p).algebraMap_mem _)
  have hf : x ∈ Periods.fil p V (-i) := by
    simpa only [add_zero] using Periods.smul_mem_fil (t_zpow_mem_fil p (-i)) hm
  have e : t p ^ i • x = Periods.pure p V v := by
    dsimp only [x]
    rw [zpow_neg, smul_inv_smul₀ (zpow_ne_zero i (t_ne_zero _))]
  rw [← e]
  exact ⟨D.smul_mem_span _ _ _ hx (t_zpow_mem_cris p _),
    DR.mem_block (x := ⟨_, D_DR _ _ _ hx⟩) (t_zpow_mem_fil p _) hf⟩

lemma of_trivial_action (h : ∀ g, V.ρ g = 1) : IsCris K V ∧ Weights K V 0 0 :=
  of_chiQp 0 fun g v => by rw [h, zpow_zero, one_smul]; rfl

lemma of_cyclotomic_action
    (h : ∀ g, V.ρ g = algebraMap _ ℚ_[p] (cyc K p g).val • 1) :
    IsCris K V ∧ Weights K V 1 1 :=
  of_chiQp 1 fun g v => by rw [h, zpow_one, chiQp_iota]; rfl

variable [IsModuleTopology ℚ_[p] V]

lemma isOpen_ker_of_artin (h : (Set.range V.ρ).Finite) :
    IsOpen (V.ρ.ker : Set (GalAbs K)) := by
  have := IsModuleTopology.t2Space_of_free ℚ_[p] V
  let f (g : GalAbs K) (v : V) := V.ρ g v
  have hc : Continuous f :=
    continuous_pi fun _ => CRep.continuous_ρ continuous_id' continuous_const
  have hf : (Set.range f).Finite := by
    let u : End ℚ_[p] V → V → V := fun e => e
    change (Set.range (u ∘ V.ρ)).Finite
    rw [Set.range_comp]
    exact h.image u
  convert (hf.sdiff (t := {id})).isClosed.isOpen_compl.preimage hc using 1
  ext g
  change V.ρ g = 1 ↔ ¬ (f g ∈ Set.range f ∧ f g ≠ id)
  rw [and_iff_right (Set.mem_range_self g), not_ne_iff]
  exact DFunLike.coe_fn_eq.symm

lemma of_artin (h : (Set.range V.ρ).Finite) :
    IsPotST K V ∧ Weights K V 0 0 ∧ (localInertia K ≤ V.ρ.ker → IsCris K V) := by
  obtain ⟨M,hm,e⟩ := K.exists_range_res _ (isOpen_ker_of_artin h)
  obtain ⟨hc,hw⟩ := of_trivial_action (V := V.res (K.res M hm)) (fun g => by
    change K.res M hm g ∈ V.ρ.ker
    rw [← e]
    exact ⟨g,rfl⟩)
  exact ⟨hc.isPotST.of_res, hw.of_res, fun hu => hc.of_res_unramified (by rwa [e])⟩

lemma BDR.of_eventually_fixed (x : BDR p) (h : ∀ᶠ g : Gp p in 𝓝 1, g • x = x) :
    ∃ a : PadicAlgCl p, algebraMap _ _ a = x := by
  let H := MulAction.stabilizer (Gp p) x
  obtain ⟨M,hm,e⟩ := (base p).exists_range_res H (H.isOpen_of_mem_nhds h)
  rw [Base.res_base] at e
  obtain ⟨y,hy⟩ := BDR.fixed M (x := x) (fun g => by
    change M.iota g ∈ H
    rw [← e]
    exact ⟨g,rfl⟩)
  exact ⟨algebraMap _ _ y, hy⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
