module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Tw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ell
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Ax
import Mathlib.FieldTheory.Galois.NormalBasis

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Filter
open scoped Topology
open Module

namespace Wheel


def fixed (H : Subgroup (Gp p)) : Submodule ℚ_[p] (Cp p) where
  carrier := {x | ∀ g ∈ H, g • x = x}
  add_mem' := by
    intro x y hx hy g hg
    rw [smul_add, hx g hg, hy g hg]
  zero_mem' := fun _ _ => smul_zero _
  smul_mem' := by
    intro c x hx g hg
    rw [smul_comm, hx g hg]

lemma fixed_closed (H : Subgroup (Gp p)) : IsClosed (fixed H : Set (Cp p)) := by
  change IsClosed {x | ∀ g ∈ H, _}
  simp only [_root_.Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (by fun_prop) continuous_id

instance (H : Subgroup (Gp p)) : CompleteSpace (fixed H) :=
  (fixed_closed H).completeSpace_coe

open IntermediateField

lemma normal {A : Type} [Group A]
    (π : Gp p →* A) (op : IsOpen (π.ker : Set (Gp p))) (sur : Function.Surjective π) :
    ∃ b : Basis A ℚ_[p] (fixed π.ker), ∀ g a, (b (π g * a)).val = g • (b a).val := by
  let K := fixedField π.ker
  let j := (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) (Cp p)).comp K.val
  let N : ClosedSubgroup (Gp p) := ⟨π.ker, π.ker.isClosed_of_isOpen op⟩
  have nn : N.1.Normal := MonoidHom.normal_ker _
  have he : K.fixingSubgroup = N.1 := InfiniteGalois.fixingSubgroup_fixedField N
  have : FiniteDimensional ℚ_[p] K :=
    (InfiniteGalois.isOpen_iff_finite K).mp (by rw [he]; exact op)
  have je (x) : j x = algebraMap (PadicAlgCl p) _ x.val := rfl
  let u : K →ₗ[ℚ_[p]] fixed π.ker := j.toLinearMap.codRestrict _ (by
    intro x g hg
    change g • j x = j x
    rw [je,Cp.smul_algebraMap, ((mem_fixedField_iff _ _).mp x.property) _ hg])
  have ui : Function.Injective u := fun _ _ h => j.injective (congrArg Subtype.val h)
  have us : Function.Surjective u := by
    intro x
    apply u.range.closed_of_finiteDimensional.closure_subset
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨y,hy,hd⟩ := Cp.ax _ x.property hε
    let y' : K := ⟨y,(mem_fixedField_iff _ _).mpr hy⟩
    exact ⟨u y',⟨_,rfl⟩,hd⟩
  let t := QuotientGroup.quotientKerEquivOfSurjective π sur
  let e : A ≃* Gal(K/ℚ_[p]) := t.symm.trans (InfiniteGalois.normalAutEquivQuotient N)
  have eg (g : Gp p) : e (π g) = AlgEquiv.restrictNormal g K := by
    change e (t g) = _
    rw [show e (t g) = (InfiniteGalois.normalAutEquivQuotient N) g by simp [e]; rfl]
    rfl
  let b := IsGalois.normalBasis ℚ_[p] K
  refine ⟨(b.reindex e.symm.toEquiv).map (LinearEquiv.ofBijective u ⟨ui,us⟩), fun g a => ?_⟩
  simp only [Basis.map_apply, Basis.reindex_apply]
  change j (b (e (π g * a))) = g • j (b (e a))
  have eq : b (e (π g * a)) = (AlgEquiv.restrictNormal g K) (b (e a)) := by
    unfold b
    rw [IsGalois.normalBasis_apply (e (π g * a)), map_mul, eg,
      IsGalois.normalBasis_apply (e a)]
    rfl
  rw [eq, je, je, Cp.smul_algebraMap]
  exact congrArg _ (AlgEquiv.restrictNormal_commutes g K _)

lemma eigen (a : Gp p →* ℚ_[p]) (c : Continuous a) (f : (Set.range a).Finite) :
    ∃ x : Cp p, x ≠ 0 ∧ ∀ g : Gp p, g • x = a g • x := by
  classical
  have op : IsOpen (a.ker : Set (Gp p)) := by
    have eq : (a.ker : Set (Gp p)) = (a ⁻¹' ((Set.range a) \ {1}))ᶜ := by
      ext g
      simp
    rw [eq]
    exact (f.sdiff.isClosed.preimage c).isOpen_compl
  let : Fintype (Gp p ⧸ a.ker) := by
    have := a.ker.quotient_finite_of_isOpen op
    exact Fintype.ofFinite _
  let π := QuotientGroup.mk' a.ker
  let v := QuotientGroup.lift a.ker a le_rfl
  obtain ⟨b,hb⟩ := normal π (by simpa [π]) (QuotientGroup.mk'_surjective _)
  let x := ∑ i, v i⁻¹ • b i
  refine ⟨x, ?_, ?_⟩
  · have e : b.repr x 1 = 1 := by simp [x, Finsupp.single_apply]
    intro h
    rw [show x = 0 from Subtype.ext h] at e
    simp at e
  · intro g
    change _ = v (π g) • x.val
    simp only [x,Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft (π g)) _ _ fun i => ?_
    rw [smul_comm g, ← hb]
    rw [Equiv.coe_mulLeft, ← mul_smul, mul_comm (v _), ← map_mul, mul_inv_rev,
      mul_assoc, inv_mul_cancel, mul_one]

lemma untame (p : Nat.Primes) :
    ∃ z : Cp p, z ≠ 0 ∧ gamma p • z = z ∧
      ∀ g ∈ H' p, g • z = (chiQp p g)⁻¹ • z := by
  let χ := chiQp p
  let w : ℚ_[p] := q p
  have hw : ‖w‖ < 1 := (norm_q_lt p).trans (by norm_num)
  have nz (g) : χ g ≠ 0 := (Group.isUnit g).map χ |>.ne_zero
  let a : Gp p →* ℚ_[p] :=
    { toFun := fun g => tw p w g / χ g
      map_mul' := by intro g h; rw [tw_mul p hw,map_mul,mul_div_mul_comm]
      map_one' := by rw [tw_H' p w ((H' p).one_mem),map_one,div_one] }
  have ca : Continuous a := (continuous_tw p hw).div (continuous_chiQp p) nz
  have ga : a (gamma p) = 1 := by
    change tw p w _ / _ = _
    rw [tw_gamma,show 1+w = χ (gamma p) from (chi_gamma p).symm,div_self (nz _)]
  have ha g (hg : g ∈ H' p) : a g = (χ g)⁻¹ := by
    change tw p w g / _ = _
    rw [tw_H' p w hg, one_div]
  have f := (finite_H'_image p).image Inv.inv
  have fa : (Set.range a).Finite := by
    apply f.subset
    rintro _ ⟨g,rfl⟩
    refine closure_minimal ?_ (f.isClosed.preimage ca) (cyc_dense p g)
    rintro _ ⟨n,h,hh,rfl⟩
    rw [Set.mem_preimage]
    rw [map_mul, map_pow, ga, one_pow, one_mul,ha h hh]
    exact ⟨_,⟨h,hh,rfl⟩,rfl⟩
  obtain ⟨z,hz,e⟩ := eigen a ca fa
  exact ⟨z,hz, by rw [e,ga,one_smul], fun g h => by rw [e,ha g h]⟩

variable (p : Nat.Primes) (n : ℕ)

abbrev Space := fixed (H' p)

def modN : Gp p →* Multiplicative (ZMod (p.val^n)) where
  toFun g := .ofAdd (PadicInt.toZModPow n (cycExp p g))
  map_one' := by simp [cycExp_one]
  map_mul' := by intros; simp [cycExp_mul]

def S : Space p →L[ℚ_[p]] Space p where
  toFun x := ⟨gamma p • x.val, by
    intro h hh
    rw [← mul_smul, ← mul_inv_cancel_left (gamma p) (h * _), mul_smul, ← mul_assoc _ h]
    rw [x.property _ (Subgroup.Normal.conj_mem' inferInstance h hh _)]⟩
  map_add' := by intros; exact Subtype.ext (smul_add ..)
  map_smul' := by intros; exact Subtype.ext (smul_comm ..)
  cont := by fun_prop

lemma op : IsOpen ((modN p n).ker : Set (Gp p)) := by
  have eq : ((modN p n).ker : Set (Gp p)) =
      cycExp p ⁻¹' Metric.closedBall 0 ((p.val:ℝ)^(-(n:ℤ))) := by
    ext g
    rw [Set.mem_preimage,Metric.mem_closedBall,dist_zero_right,
      PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow]
    rfl
  rw [eq]
  have := p.2.pos
  exact (IsUltrametricDist.isOpen_closedBall _ (by positivity)).preimage (continuous_cycExp p)

lemma modN_pow (k : ℕ) : modN p n (gamma p ^ k) = .ofAdd k := by
  simp [modN,cycExp_gamma_pow]

lemma surj : Function.Surjective (modN p n) :=
  fun z => ⟨_,(modN_pow p n z.toAdd.val).trans (by simp)⟩

def delta : Space p →L[ℚ_[p]] Space p := S p ^ (p.val ^ n) - 1

abbrev Low := LinearMap.ker (delta p n).toLinearMap

lemma mem_low (x) : x ∈ Low p n ↔ delta p n x = 0 := Iff.rfl

lemma pow_S (k : ℕ) (x) : ((S p ^ k) x).val = (gamma p ^ k) • x.val := by
  induction k with
  | zero => rw [pow_zero,pow_zero,one_smul]; rfl
  | succ k ih =>
    rw [pow_succ',pow_succ',mul_smul, ← ih]
    rfl

lemma delta_val (x) :
    (delta p n x).val = (gamma p ^ (p.val ^ n)) • x.val - x.val := by
  rw [←pow_S]
  rfl

lemma low_mod {g} (hg : g ∈ H' p) : g ∈ (modN p n).ker := by
  change Multiplicative.ofAdd _ = _
  rw [(cycExp_zero_iff _ _).mpr hg,map_zero]
  rfl

lemma delta_bound (x : Space p) (g) (hg : g ∈ (modN p n).ker) :
    dist x.val (g • x.val) ≤ ‖delta p n x‖ := by
  let σ := gamma p ^ (p.val ^ n)
  have base : dist x.val (σ • x.val) ≤ ‖delta p n x‖ := by
    rw [dist_comm, dist_eq_norm, ←delta_val]
    exact le_rfl
  have cl : IsClosed {g | g ∈ (modN p n).ker → dist x.val (g • x.val) ≤ ‖delta p n x‖} := by
    simp only [imp_iff_not_or]
    rw [_root_.Set.ofPred_or]
    exact (op p n).isClosed_compl.union
      (isClosed_le (by fun_prop) continuous_const)
  refine closure_minimal ?_ cl (cyc_dense p g) hg
  rintro _ ⟨m,h,hh,rfl⟩ hm
  rw [mul_smul,x.property h hh]
  change modN p n _ = 1 at hm
  rw [map_mul,show modN p n h = 1 from low_mod p n hh, mul_one, modN_pow] at hm
  obtain ⟨k,rfl⟩ := (ZMod.natCast_eq_zero_iff m (p.val^n)).mp hm
  clear hm
  rw [pow_mul]
  change dist _ (σ ^ k • _) ≤ _
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_smul]
    apply (IsUltrametricDist.dist_triangle_max _ (σ • x.val) _).trans
    exact max_le base (((isometry_smul (Cp p) σ).dist_eq _ _).trans_le ih)

lemma of_fixed (x : fixed (modN p n).ker) :
    ∃ y : Low p n, y.val.val = x.val := by
  let y : Space p := ⟨x.val,fun g hg => x.property _ (low_mod p n hg)⟩
  refine ⟨⟨y,?_⟩,rfl⟩
  rw [mem_low]
  refine Subtype.ext ?_
  rw [delta_val,show y.val=x.val from rfl,x.property,sub_self]
  · rfl
  · change modN p n _ = 1
    rw [modN_pow,ZMod.natCast_self]
    rfl

lemma normal_low : ∃ b : Basis (ZMod (p.val^n)) ℚ_[p] (Low p n),
    ∀ i, S p (b i).val = (b (i+1)).val := by
  let v : Low p n →ₗ[ℚ_[p]] fixed (modN p n).ker := {
    toFun := fun x => ⟨x.val.val, fun g hg => by
      have := delta_bound p n x.val g hg
      rw [(mem_low p n x.val).mp x.property,norm_zero,dist_le_zero] at this
      exact this.symm⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
  }
  let e := LinearEquiv.ofBijective v
    ⟨fun _ _ h => Subtype.ext (Subtype.ext (by have := congrArg Subtype.val h; exact this)),
      fun x => (of_fixed p n x).imp (fun _ h => Subtype.ext h)⟩
  obtain ⟨b,bg⟩ := normal _ (op p n) (surj p n)
  refine ⟨(b.reindex Multiplicative.toAdd).map e.symm, ?_⟩
  have ev (x) : (e.symm x).val.val = x.val := by
    have := congrArg Subtype.val (e.apply_symm_apply x)
    exact this
  intro i
  simp only [Basis.map_apply,Basis.reindex_apply]
  refine Subtype.ext ?_
  change gamma p • (e.symm (b (.ofAdd i))).val.val = (e.symm (b (.ofAdd (i+1)))).val.val
  have s : modN p n (gamma p) = .ofAdd 1 := by simpa using modN_pow p n 1
  rw [ev,ev,←bg,s,add_comm]
  rfl

instance : FiniteDimensional ℚ_[p] (Low p n) :=
  Module.Finite.of_basis (normal_low p n).choose

lemma ax (x : Space p) : ∃ y : Low p n,
    ‖x-y.val‖ ≤ (p.val:ℝ)^2 * ‖delta p n x‖ := by
  by_cases hx : delta p n x = 0
  · refine ⟨⟨x,hx⟩, ?_⟩
    simp [hx]
  obtain ⟨w,hw,d⟩ := Cp.ax_bound _ _ (norm_pos_iff.mpr hx) (delta_bound p n x)
  let z : fixed (modN p n).ker := ⟨algebraMap _ _ w,
    fun g hg => by rw [Cp.smul_algebraMap,hw g hg]⟩
  obtain ⟨y,e⟩ := of_fixed p n z
  refine ⟨y,?_⟩
  change ‖x.val-y.val.val‖ ≤ _
  rw [e,←dist_eq_norm]
  exact d

open Polynomial in
private lemma periodic_dense :
    Dense {x : Space p | ∃ m : ℕ, 0 < m ∧ (S p ^ m) x = x} := by
  intro x
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨w,hw,d⟩ := Cp.ax _ x.property hε
  let z : Space p := ⟨algebraMap _ _ w,
    fun g hg => by rw [Cp.smul_algebraMap,hw g hg]⟩
  refine ⟨z,?_,d⟩
  classical
  let f : ℕ → ((minpoly ℚ_[p] w).aroots (PadicAlgCl p)).toFinset :=
    fun m => ⟨(gamma p ^ m) w, Multiset.mem_toFinset.mpr (mem_aroots.mpr
      ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral w),
        by rw [aeval_algHom_apply,minpoly.aeval,map_zero]⟩)⟩
  obtain ⟨i,j,h,e⟩ : ∃ i j : ℕ, i < j ∧ f i = f j := by
    obtain ⟨i,j,h,e⟩ := Finite.exists_ne_map_eq_of_infinite f
    exact h.lt_or_gt.elim (fun h => ⟨_,_,h,e⟩) fun h => ⟨_,_,h,e.symm⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h.le
  have e : (gamma p ^ i) w = (gamma p ^ (i+m)) w := congrArg Subtype.val e
  rw [pow_add] at e
  have hm : (gamma p ^ m) w = w := (gamma p ^ i).injective e.symm
  refine ⟨m, by omega, Subtype.ext ?_⟩
  rw [pow_S]
  change _ • algebraMap _ _ w = _
  rw [Cp.smul_algebraMap,hm]

abbrev High := LinearMap.range (delta p n).toLinearMap

lemma dense_sup : Dense (↑(Low p n ⊔ High p n) : Set (Space p)) := by
  refine (periodic_dense p).mono ?_
  rintro x ⟨m,mpos,h⟩
  let T := S p ^ (p.val ^ n)
  have top : (T^m) x = x := by
    rw [show T^m = (S p ^ m)^(p.val^n) by rw [←pow_mul, ←pow_mul,Nat.mul_comm]]
    generalize p.val^n = k
    induction k with
    | zero => rw [pow_zero]; rfl
    | succ k ih =>
      rw [pow_succ']
      change (S p ^ m) (((S p ^ m)^k) x) = _
      rw [ih,h]
  have shift (k : ℕ) : (T ^ (k+1)) x - (T ^ k) x = delta p n ((T ^ k) x) := by
    rw [pow_succ']
    rfl
  have low : ∑ k ∈ Finset.range m, (T ^ k) x ∈ Low p n := by
    rw [mem_low,map_sum]
    simp_rw [← shift]
    rw [Finset.sum_range_sub (fun k => (T^k) x),top,pow_zero]
    exact sub_self x
  have hi (k : ℕ) : x - (T ^ k) x ∈ High p n := by
    induction k with
    | zero =>
      simp
    | succ k ih =>
      rw [← sub_sub_sub_cancel_right x ((T ^ (k+1)) x) ((T ^ k) x),shift]
      exact sub_mem ih ⟨_,rfl⟩
  change x ∈ Low p n ⊔ High p n
  have hm : (m : ℚ_[p]) ≠ 0 := by exact_mod_cast mpos.ne'
  rw [← Submodule.smul_mem_iff _ hm]
  refine Submodule.mem_sup.mpr ⟨_,low,_,Submodule.sum_mem _ (fun k (_ : k ∈ Finset.range m) => hi k), ?_⟩
  rw [←Finset.sum_add_distrib]
  simp [Nat.cast_smul_eq_nsmul]

end Wheel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
