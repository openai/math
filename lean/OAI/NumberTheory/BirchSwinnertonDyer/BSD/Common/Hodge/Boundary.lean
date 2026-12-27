module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Fundamental
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Periods.PeriodsBasis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Defs

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

variable {p : Nat.Primes}

variable (p) in
@[expose] def BDR.be : Subalgebra ℚ_[p] (BDR p) where
  carrier := {x | x ∈ cris p ∧ phi x = x}
  algebraMap_mem' a := ⟨(cris p).algebraMap_mem a, phi_padic a⟩
  add_mem' := fun ⟨h,e⟩ ⟨k,d⟩ =>
    ⟨(cris p).add_mem h k, by rw [map_add, e, d]⟩
  mul_mem' := fun ⟨h,e⟩ ⟨k,d⟩ =>
    ⟨(cris p).mul_mem h k, by rw [phi_mul (cris_le_st p h) (cris_le_st p k), e, d]⟩

lemma BDR.smul_mem_be (g : Gp p) {x : BDR p} (h : x ∈ be p) :
    g • x ∈ be p :=
  ⟨smul_mem_cris g h.1, by rw [phi_smul g (cris_le_st p h.1), h.2]⟩

lemma BDR.surj_be (x : BDR p) :
    ∃ y ∈ be p, y - x ∈ plus p :=
  let ⟨y,h,f,e⟩ := fundamental_surj x
  ⟨y,⟨h,f⟩,e⟩

lemma BDR.rational_be {x : BDR p} (h : x ∈ be p) (hp : x ∈ plus p) :
    ∃ c : ℚ_[p], algebraMap _ _ c = x :=
  fundamental_inj h.1 h.2 hp

open Module

lemma BDR.Family.linear {X : Type*} [TopologicalSpace X] {V : Type*} [AddCommGroup V]
    [Module ℚ_[p] V] [TopologicalSpace V]
    [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]
    (l : V →ₗ[ℚ_[p]] BDR p) {x : X → V} (h : Continuous x) :
    Family (fun a => l (x a)) := by
  let b := Module.finBasis ℚ_[p] V
  have hc i := (IsModuleTopology.continuous_of_linearMap (b.coord i)).comp h
  refine (Family.sum (s := Finset.univ)
    (fun i _ => (Family.const (l (b i))).smul (hc i))).congr fun a => ?_
  simp only [Function.comp_apply, ← map_smul, ← map_sum, Basis.coord_apply, Basis.sum_repr]

namespace Periods
variable (p) (V : Type*) [AddCommGroup V] [Module ℚ_[p] V]

@[expose] def be : Submodule ℚ_[p] (Periods p V) where
  carrier := {x | ∀ l, x l ∈ BDR.be p}
  zero_mem' _ := (BDR.be p).zero_mem
  add_mem' h k l := (BDR.be p).add_mem (h l) (k l)
  smul_mem' a _ h l := (BDR.be p).smul_mem (h l) a

lemma pure_mem_be (x : V) : pure p V x ∈ be p V :=
  fun _ => (BDR.be p).algebraMap_mem _

variable {p V} [Module.Finite ℚ_[p] V]

lemma surj_be (x : Periods p V) :
    ∃ y ∈ be p V, y-x ∈ fil p V 0 := by
  let b := finBasis ℚ_[p] V
  choose c h f using fun i => BDR.surj_be (x (b.coord i))
  refine ⟨∑ i, c i • pure p V (b i),
    (coord_mem_iff b (BDR.be p).toSubmodule _).mp (fun i => ?_),
    (coord_fil_iff b _ _).mp (fun i => ?_)⟩
  · rw [coord_sum]
    exact h i
  · rw [sub_apply, coord_sum, BDR.mem_fil_zero]
    exact f i

lemma rational_be {x : Periods p V} (h : x ∈ be p V) (f : x ∈ fil p V 0) :
    ∃ v, pure p V v = x := by
  let b := finBasis ℚ_[p] V
  choose c e using fun i => BDR.rational_be (h (b.coord i)) ((BDR.mem_fil_zero _).mp (f _))
  refine ⟨b.equivFun.symm c, ext_coord b fun i => ?_⟩
  rw [pure_apply]
  change algebraMap _ _ (b.equivFun _ i) = _
  rw [LinearEquiv.apply_symm_apply, e]

end Periods

variable (K : Base p) (V : CRep ℚ_[p] (GalAbs K))

lemma Periods.gal_be (g : GalAbs K) {x : Periods p V} (h : x ∈ be p V) :
    gal K V g x ∈ be p V :=
  fun _ => BDR.smul_mem_be _ (h _)

lemma Periods.mem_be (x : Periods p V) :
    x ∈ be p V ↔ (∀ l, x l ∈ BDR.cris p) ∧ phi p V x = x :=
  ⟨fun h => ⟨fun l => (h l).1, Periods.ext fun l => (h l).2⟩,
    fun h l => ⟨h.1 l, DFunLike.congr_fun h.2 l⟩⟩

variable [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]

open scoped BSD.ModuleTop in
lemma Periods.gal_family (x : Periods p V) (l : Dual ℚ_[p] V) :
    BDR.Family (fun g => gal K V g x l) := by
  have hc : Continuous (fun g => l.comp (V.ρ g)) :=
    IsModuleTopology.continuous_linearMap _ fun v =>
      (IsModuleTopology.continuous_of_linearMap l).comp
        (V.cont.comp (continuous_id.prodMk continuous_const))
  exact (BDR.Family.linear x.toLinearMap hc).gal K.iota.continuous

private lemma continuous_test (f : GalAbs K → V)
    (h : ∀ l, BDR.Family (fun g => Periods.pure p V (f g) l)) :
    Continuous f := by
  let b := finBasis ℚ_[p] V
  have hc : Continuous (fun g => b.equivFun (f g)) :=
    continuous_pi fun i => (BDR.Family.padic _).mp (h (b.coord i))
  exact ((IsModuleTopology.continuous_of_linearMap b.equivFun.symm.toLinearMap).comp hc).congr
    fun _ => b.equivFun.symm_apply_apply _

open CRep Periods

lemma exists_hasLog (x : Tangent K V) : ∃ z : V.Z1, HasLog K V z x := by
  obtain ⟨d,rfl⟩ := Tangent.mk_surjective K V x
  obtain ⟨b,hb,f⟩ := surj_be (-d.val)
  rw [sub_neg_eq_add] at f
  have h g : ∃ v, pure p V v = gal K V g b - b := by
    apply rational_be ((be p V).sub_mem (gal_be _ _ g hb) hb)
    have hm : gal K V g (b+d.val) ∈ Periods.fil p V 0 :=
      fun _ => BDR.smul_mem_fil _ (f _)
    rw [map_add, d.property.1 g] at hm
    simpa only [add_sub_add_right_eq_sub] using (Periods.fil p V 0).sub_mem hm f
  choose z hz using h
  have p' := (mem_be K V b).mp hb
  refine ⟨.mk z (continuous_test K V z (fun l => ?_)) (fun g h => ?_),
    b, ⟨p'.1, fun _ => (hz _).symm⟩, p'.2, d, rfl, f⟩
  · simp only [hz, Periods.sub_apply]
    exact (gal_family K V b l).sub (BDR.Family.const _)
  · apply pure_injective (p := p)
    rw [map_add, ← gal_pure, hz, hz, hz, gal_mul, map_sub]
    abel

omit [IsModuleTopology ℚ_[p] V] in
private lemma exact_hasLog (x : Tangent K V) (z z' : V.Z1)
    (h : HasLog K V z x) : H1.mk z' = H1.mk z ↔ HasLog K V z' x := by
  rw [H1.mk_eq_mk_iff]
  constructor
  · rintro ⟨v,hv⟩
    rw [← sub_add_cancel z' z, ← hv, ← zero_add x]
    exact (HasLog.pure K V v).add h
  · rintro ⟨b',h',p',d',e',f'⟩
    obtain ⟨b,h,p0,d,e,f⟩ := h
    have hd : d'.val - d.val ∈ Periods.fil p V 0 := by
      change d'-d ∈ DR.fil K V 0
      rw [← Tangent.mk_eq_zero, map_sub, e', e, sub_self]
    have hb : b'-b ∈ Periods.fil p V 0 := by
      rw [show b'-b = ((b'+d'.val)-(b+d.val))-(d'.val-d.val) by abel]
      exact Submodule.sub_mem _ (Submodule.sub_mem _ f' f) hd
    obtain ⟨v,hv⟩ := rational_be
      ((mem_be K V _).mpr ⟨(h'.sub h).coeff, by rw [map_sub, p', p0]⟩) hb
    refine ⟨v,Z1.ext fun g => pure_injective p V ?_⟩
    rw [coboundary_apply, map_sub, ← gal_pure, hv]
    exact (h'.sub h).coboundary g

lemma goodExp : GoodExp K V (bkExp K V) := by
  choose z hz using exists_hasLog K V
  have h x y : H1.mk (z x) = H1.mk y ↔ HasLog K V y x :=
    eq_comm.trans (exact_hasLog K V _ _ _ (hz x))
  apply goodExp_of_exists
  exact ⟨{ toFun x := H1.mk (z x)
           map_add' x y := by rw [← map_add, h]; exact (hz x).add (hz y)
           map_smul' a x := by rw [RingHom.id_apply, ← map_smul, h]; exact (hz x).smul _ },
    h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
