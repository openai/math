module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Herbrand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt
import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

/-! Exponential lattices in local algebras. -/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT

open NormedSpace Topology Filter

variable (F : Type) [NontriviallyNormedField F] [LocalFld F]
  {R : Type*} [NormedCommRing R] [NormedAlgebra F R] [NormOneClass R]

open IsLocalRing in
private theorem local_exp_pos : 0 < (expSeries F R).radius := by
  let p := ringChar (LocalRes F)
  have hp : Fact p.Prime := ⟨CharP.char_is_prime (LocalRes F) p⟩
  let r : NNReal := ‖(p : F)‖₊
  have le (m : ℕ) : ‖(m : F)‖ ≤ 1 := by
    simpa using (LocalInt.norm_le_one (m : LocalInt F))
  have good (m : ℕ) (hm : ¬p ∣ m) : ‖(m : F)‖ = 1 := by
    apply (le m).eq_or_lt.resolve_right
    have h : ¬ ‖(m : LocalInt F)‖ < 1 := by rwa [← LocalInt.residue_eq_zero, map_natCast, ringChar.spec]
    simpa using h
  refine lt_of_lt_of_le (show 0 < (r : ENNReal) by simp [r, hp.out.ne_zero])
    (FormalMultilinearSeries.le_radius_of_bound _ 1 fun n => ?_)
  rw [expSeries, norm_smul, ContinuousMultilinearMap.norm_mkPiAlgebraFin, mul_one, norm_inv,
    inv_mul_le_iff₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))), mul_one]
  rw [← Nat.ordProj_mul_ordCompl_eq_self n.factorial p, Nat.cast_mul, Nat.cast_pow, norm_mul,
    norm_pow, good _ (Nat.not_dvd_ordCompl hp.out (Nat.factorial_ne_zero _)), mul_one,
    Nat.factorization_def _ hp.out]
  exact pow_le_pow_of_le_one (norm_nonneg _) (le p) (padicValNat_factorial_le ..)

private theorem small_smul {K X E : Type*} [NontriviallyNormedField K]
    [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace K E]
    {f : X → E} (hf : Continuous f) {U : Set E} (hU : U ∈ 𝓝 0) :
    ∃ c : K, c ≠ 0 ∧ ∀ x, c • f x ∈ U := by
  obtain ⟨V,sub,o,h⟩ := mem_nhds_iff.mp hU
  obtain ⟨u,v,ou,_,zu,hv,H⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : K))) isCompact_univ
    (o.preimage (continuous_fst.smul (hf.comp continuous_snd)))
    (by rintro ⟨_,x⟩ ⟨rfl,_⟩; simpa)
  obtain ⟨c,cu,ne⟩ := (show ∀ᶠ c in 𝓝[≠] (0:K), c ∈ u ∧ c ≠ 0 from
    inter_mem (mem_nhdsWithin_of_mem_nhds (ou.mem_nhds (zu rfl))) self_mem_nhdsWithin).exists
  exact ⟨c,ne,fun x => sub (H (a := (c,x)) ⟨cu,hv trivial⟩)⟩

open Multiplicative

variable {F}

/-- For a finite algebra with a group action and normal basis, an equivariant
open-image injection of an induced lattice into the units, with arbitrarily
small image. -/
theorem exp_lattice [CompleteSpace R] {G : Type*} [Fintype G] [Group G]
    (e : (G → F) ≃ₗ[F] R) (act : G → R →ₐ[F] R)
    (he : ∀ g x, act g (e x) = e (fun h => x (g⁻¹ * h)))
    {Z : Type*} [AddCommGroup Z] [TopologicalSpace Z] [CompactSpace Z]
    (j : Z →+ F) (hj : IsOpenEmbedding j)
    {U : Set R} (hU : U ∈ 𝓝 1) :
    ∃ t : (G → Multiplicative Z) →* Rˣ,
      Function.Injective t ∧ IsOpen (t.range : Set Rˣ) ∧
      (∀ x, ↑(t x) ∈ U) ∧
      ∀ g x, act g (t x) = t (fun h => x (g⁻¹ * h)) := by
  have pos := local_exp_pos (R := R) F
  have hd : HasStrictFDerivAt exp (ContinuousLinearEquiv.refl F R).toContinuousLinearMap 0 :=
    hasStrictFDerivAt_exp_zero_of_radius_pos pos
  let p := hd.toOpenPartialHomeomorph exp
  have hi := p.open_source.mem_nhds hd.mem_toOpenPartialHomeomorph_source
  have hv : exp ⁻¹' U ∈ 𝓝 0 := hd.continuousAt (by simpa)
  have J := IsOpenEmbedding.piMap (fun _ : G => hj)
  obtain ⟨c,hc,H⟩ := small_smul (K := F)
    (e.toContinuousLinearEquiv.continuous.comp J.continuous)
    (inter_mem (Metric.eball_mem_nhds _ pos) (inter_mem hi hv))
  let f (x : G → Multiplicative Z) := c • e (fun h => j (x h).toAdd)
  have mem (x) : f x ∈ Metric.eball 0 (expSeries F R).radius := (H _).1
  let u : (G → Multiplicative Z) →* R := {
    toFun := fun x => exp (f x)
    map_one' := by simp [f, ← Pi.zero_def]
    map_mul' x y := by
      rw [← exp_add_of_mem_ball (mem x) (mem y)]
      simp [f, ← smul_add, ← map_add, Pi.add_def] }
  have hp (x) : f x ∈ p.source := (H _).2.1
  refine ⟨u.toHomUnits, ?_, ?_, fun x => (H _).2.2, ?_⟩
  · intro x y h
    have E := p.injOn (hp x) (hp y) (congrArg Units.val h)
    exact J.injective (e.injective (smul_right_injective _ hc E))
  · apply Units.isOpenEmbedding_val.isOpen_iff_image_isOpen.mpr
    change IsOpen (Units.val '' Set.range _)
    rw [← Set.range_comp]
    change IsOpen (Set.range (p ∘ f))
    rw [Set.range_comp]
    refine p.isOpen_image_of_subset_source ?_ (Set.range_subset_iff.mpr hp)
    exact ((isOpenMap_smul₀ hc).comp
      (e.toContinuousLinearEquiv.isOpenMap.comp J.isOpenMap)).isOpen_range
  · intro g x
    have : FiniteDimensional F R := Module.Finite.equiv e
    change act g (exp (f x)) = exp (f _)
    rw [map_exp_of_mem_ball (act g) (act g).toLinearMap.continuous_of_finiteDimensional _ (mem x)]
    unfold f
    rw [map_smul, he]

theorem basis_perm {G k V : Type*} [Group G] [Fintype G] [Field k]
    [AddCommGroup V] [Module k V]
    (b : Module.Basis G k V) (g : G) (f : V →ₗ[k] V) (h : ∀ x, f (b x) = b (g*x)) (y : G → k) :
    f (b.equivFun.symm y) = b.equivFun.symm (fun x => y (g⁻¹ * x)) := by
  rw [Module.Basis.equivFun_symm_apply, map_sum, Module.Basis.equivFun_symm_apply]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun x => ?_)
  rw [map_smul, h, Equiv.coe_mulLeft, inv_mul_cancel_left]

theorem compact_annulus (K : Type*) [NormedField K] [ProperSpace K]
    {r : ℝ} (hr : 0 < r) (s : ℝ) :
    IsCompact {x : Kˣ | ‖(x : K)‖ ∈ Set.Icc r s} := by
  apply Units.isOpenEmbedding_val.isInducing.isCompact_iff.mpr
  have : Units.val '' {x : Kˣ | ‖(x : K)‖ ∈ Set.Icc r s} =
      Metric.closedBall (0 : K) s \ Metric.ball 0 r := by
    ext x
    simp only [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, not_lt]
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact ⟨hy.2, hy.1⟩,
      fun h => ⟨Units.mk0 _ (norm_pos_iff.mp (hr.trans_le h.2)), ⟨h.2,h.1⟩, rfl⟩⟩
  rw [this]
  exact (isCompact_closedBall ..).diff Metric.isOpen_ball

private theorem index_ne_zero {L : Type} [NormedField L] [ProperSpace L]
    (H : Subgroup Lˣ) (o : IsOpen (H : Set Lˣ)) (x : Lˣ) (hx : x ∈ H)
    (n : 1 < ‖(x : L)‖) : H.index ≠ 0 := by
  have := QuotientGroup.discreteTopology_iff.mpr o
  apply Subgroup.index_ne_zero_iff_finite.mpr
  rw [← Set.finite_univ_iff]
  refine ((compact_annulus L one_pos ‖(x : L)‖).image
    (QuotientGroup.continuous_mk (N := H))).finite_of_discrete.subset ?_
  rintro ⟨y⟩ -
  obtain ⟨k,le,lt⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr y.ne_zero) n
  have pos := zpow_pos (zero_lt_one.trans n) k
  refine ⟨y / x ^ k, ?_, ?_⟩
  · rw [_root_.Set.mem_ofPred, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val, norm_div, norm_zpow]
    rw [zpow_add₀ (by positivity), zpow_one] at lt
    exact ⟨(one_le_div pos).mpr le, (div_le_iff₀' pos).mpr lt.le⟩
  · change (QuotientGroup.mk' H) _ = _
    rw [map_div, map_zpow, show (QuotientGroup.mk' H) x = 1 from
      (QuotientGroup.eq_one_iff _).mpr hx, one_zpow, div_one]
    rfl

variable (F) (L : Type) [NontriviallyNormedField L] [LocalFld L] [NormedAlgebra F L]
  [FiniteDimensional F L] [IsGalois F L]

private theorem local_lattice {Z : Type*}
    [AddCommGroup Z] [TopologicalSpace Z] [CompactSpace Z]
    (j : Z →+ F) (hj : IsOpenEmbedding j) :
    ∃ e : (Gal(L/F) → Multiplicative Z) × Multiplicative ℤ →* Lˣ,
      Function.Injective e ∧ e.range.index ≠ 0 ∧
      ∀ g : Gal(L/F), ∀ x, e ((fun h => x.1 (g⁻¹ * h)), x.2) = g • e x := by
  have he (g : Gal(L/F)) := basis_perm (IsGalois.normalBasis F L) g g.toLinearMap (fun h => by
    rw [IsGalois.normalBasis_apply h, IsGalois.normalBasis_apply (g*h)]
    rfl)
  have o : {x : L | ‖x‖ = 1} ∈ 𝓝 1 := by
    simpa [Metric.sphere] using (IsUltrametricDist.isOpen_sphere (0:L) one_ne_zero).mem_nhds
      (show (1:L) ∈ Metric.sphere 0 1 by simp)
  obtain ⟨t,it,ot,nt,at'⟩ := exp_lattice (IsGalois.normalBasis F L).equivFun.symm
    (fun g => g.toAlgHom) he j hj o
  obtain ⟨c,hc⟩ := NormedField.exists_one_lt_norm F
  have h : 1 < ‖algebraMap F L c‖ := by simpa
  let z := Units.mk0 _ (norm_pos_iff.mp (zero_lt_one.trans h))
  let e : (Gal(L/F) → Multiplicative Z) × Multiplicative ℤ →* Lˣ :=
    MonoidHom.mk' (fun x => t x.1 * z ^ x.2.toAdd) (by
      intros; simp [zpow_add, mul_mul_mul_comm])
  have ne (x) : ‖(e x : L)‖ = ‖(z : L)‖ ^ x.2.toAdd := by
    change ‖(t _ : L) * _‖ = _
    rw [norm_mul, show ‖(t x.1 : L)‖ = 1 from nt _, one_mul,
      Units.val_zpow_eq_zpow_val, norm_zpow]
  refine ⟨e, ?_, index_ne_zero _ ?_ z ?_ h, ?_⟩
  · intro x y eq
    have eq2 : x.2 = y.2 := toAdd.injective ((zpow_right_strictMono₀
      (show 1 < ‖(z:L)‖ from h)).injective (by rw [← ne, ← ne, eq]))
    refine Prod.ext (it ?_) eq2
    change t x.1 * z ^ x.2.toAdd = t y.1 * z ^ y.2.toAdd at eq
    rw [eq2] at eq
    exact mul_right_cancel eq
  · refine e.range.isOpen_of_mem_nhds (mem_of_superset (ot.mem_nhds t.range.one_mem) ?_)
    rintro _ ⟨x,rfl⟩
    exact ⟨(x,1),by simp [e]⟩
  · exact ⟨(1, ofAdd 1),by simp [e]⟩
  · intro g x
    apply Units.ext
    change ((t _ * z ^ x.2.toAdd : Lˣ) : L) = g (t x.1 * (z ^ x.2.toAdd : Lˣ))
    simp [z, ← at']

section Field

variable (K E : Type) [Field K] [Field E] [Algebra K E]

abbrev up := Units.map (algebraMap K E).toMonoidHom

theorem up_inj : Function.Injective (up K E) :=
  Units.map_injective (algebraMap K E).injective

abbrev fieldAct : Act Gal(E/K) Eˣ := MulDistribMulAction.toMonoidEnd _ _

variable [FiniteDimensional K E] [IsGalois K E]

theorem norm_units (x : Eˣ) :
    up K E (Units.map (Algebra.norm K) x) = (fieldAct K E).norm x := by
  rw [Act.norm_apply]
  apply Units.ext
  rw [Units.coe_prod]
  exact Algebra.norm_eq_prod_automorphisms K _

theorem mem_up (x : Eˣ) : x ∈ (up K E).range ↔ ∀ g : Gal(E/K), g • x = x := by
  constructor
  · rintro ⟨y,rfl⟩ g
    exact Units.ext (g.commutes _)
  · intro h
    obtain ⟨y,e⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (x:E)).mpr
      (fun g => congrArg Units.val (h g))
    exact ⟨Units.mk0 y (by rintro rfl; exact x.ne_zero (e.symm.trans (map_zero _))), Units.ext e⟩

variable [IsCyclic Gal(E/K)]

theorem hilbert : (fieldAct K E).norm.ker ≤ (fieldAct K E).diff.range := by
  intro x hx
  have hx' : Units.map (Algebra.norm K) x = 1 := up_inj K E (by rw [norm_units, map_one]; exact hx)
  obtain ⟨y,hy⟩ := groupCohomology.exists_div_of_norm_eq_one Act.gen_generates
    (show Algebra.norm K (x:E) = 1 from congrArg Units.val hx')
  refine ⟨y⁻¹, ?_⟩
  rw [map_inv, Act.diff_apply, inv_div]
  apply Units.ext
  rw [Units.val_div_eq_div_val]
  exact hy

end Field

theorem Act.h0_eq_index {G A B : Type*} [Group G] [Fintype G] [IsCyclic G]
    [CommGroup A] [CommGroup B] (a : Act G B) (i : A →* B) (n : B →* A)
    (hi : Function.Injective i) (hr : ∀ x, x ∈ i.range ↔ ∀ g, a g x = x)
    (hn : ∀ x, i (n x) = a.norm x) :
    a.h0 = n.range.index := by
  have : i.range = a.diff.ker := SetLike.ext fun x => (hr x).trans a.mem_diff_ker.symm
  rw [Act.h0, ← this, ← show i.comp n = a.norm from MonoidHom.ext hn,
    MonoidHom.range_comp, i.range_eq_map, Subgroup.relIndex_map_map_of_injective _ _ hi,
    Subgroup.relIndex_top_right]

theorem local_index [IsCyclic Gal(L/F)] :
    (Units.map (Algebra.norm F (S := L))).range.index = Module.finrank F L := by
  let j : LocalInt F →+ F := { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
  obtain ⟨e,ie,idx,eq⟩ := local_lattice F L j (LocalInt.isOpenEmbedding_coe F)
  let a := (Act.induced Gal(L/F) (Multiplicative (LocalInt F))).prod (Act.trivial _ (Multiplicative ℤ))
  have ha : a.h = Fintype.card Gal(L/F) := by
    unfold a
    rw [Act.h_prod, Act.h_induced, Act.h_int, one_mul]
    rw [Act.h_induced]; exact one_ne_zero
  have h := Act.h_of_finiteIndex a (fieldAct F L) e eq ie idx (by rw [ha]; positivity)
  have h1 : (fieldAct F L).h1 = 1 := Subgroup.relIndex_eq_one.mpr (hilbert F L)
  rw [ha, Act.h, h1, Nat.cast_one, div_one, Nat.cast_inj,
    Act.h0_eq_index _ _ _ (up_inj F L) (mem_up F L) (norm_units F L)] at h
  rw [h, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]

theorem local_units_lattice (p : ℕ) [Fact p.Prime]
    [NormedAlgebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F] :
    ∃ e : (Gal(L/F) → Fin (Module.finrank ℚ_[p] F) → ℤ_[p]) × ℤ →+ Additive Lˣ,
    Function.Injective e ∧ e.range.index ≠ 0 ∧
    ∀ (g : Gal(L/F)) y m,
      (e ((fun h => y (g⁻¹ * h)), m)).toMul = g • (e (y, m)).toMul := by
  let e := (Module.finBasis ℚ_[p] F).equivFun.symm
  let j : (Fin (Module.finrank ℚ_[p] F) → ℤ_[p]) →+ F := {
    toFun := fun x => e fun i => x i
    map_zero' := map_zero e
    map_add' := fun x y => map_add e _ _ }
  have he : IsOpenEmbedding e := e.toContinuousLinearEquiv.toHomeomorph.isOpenEmbedding
  have hj : IsOpenEmbedding j :=
    he.comp (.piMap (fun _ => LocalInt.isOpenEmbedding_coe _))
  obtain ⟨t,it,idx,act⟩ := local_lattice F L j hj
  refine ⟨{
    toFun := fun x => Additive.ofMul (t ((fun g => ofAdd (x.1 g)), ofAdd x.2))
    map_zero' := map_one t
    map_add' := fun x y => map_mul t _ _
  }, it, idx, fun g y m => act g ((fun h => ofAdd (y h)), ofAdd m)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT
