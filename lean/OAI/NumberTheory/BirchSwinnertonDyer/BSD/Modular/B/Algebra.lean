module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.RingTheory.Nakayama

/-!
# Orders and their tangents
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B

open Nat (Primes)


open Filter Topology

variable {p : Primes}

section Top

variable (p) (M : Type*) [AddCommGroup M] [Module ℤ_[p] M] [Module.Finite ℤ_[p] M]
variable [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul ℤ_[p] M]

include p in
lemma coeff_compact : CompactSpace M :=
  Module.Finite.compactSpace ℤ_[p] M

variable [T2Space M]

lemma presentation : ∃ (n : ℕ) (f : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] M), IsQuotientMap f := by
  obtain ⟨n,f,h⟩ := Module.Finite.exists_fin' ℤ_[p] M
  have c := IsModuleTopology.continuous_of_linearMap f
  exact ⟨n,f,c.isClosedMap.isQuotientMap c h⟩

variable {p M}

lemma linear_continuous {N : Type*} [AddCommMonoid N] [Module ℤ_[p] N]
    [TopologicalSpace N] [ContinuousAdd N] [ContinuousSMul ℤ_[p] N]
    (f : M →ₗ[ℤ_[p]] N) : Continuous f := by
  obtain ⟨_,g,h⟩ := presentation p M
  exact h.continuous_iff.mpr (IsModuleTopology.continuous_of_linearMap (f.comp g))

lemma pow_open {H : AddSubgroup M} {n : ℕ} (h : ∀ x, p.val^n • x ∈ H) :
    IsOpen (H : Set M) := by
  obtain ⟨m,f,hf⟩ := presentation p M
  apply hf.isOpen_preimage.mp
  apply (H.comap f.toAddMonoidHom).isOpen_of_mem_nhds (g := 0)
  have he : ∀ᶠ x : Fin m → ℤ_[p] in 𝓝 0, ∀ i, (p : ℤ_[p])^n ∣ x i := by
    rw [eventually_all]
    intro i
    have := ((continuous_apply (A := fun _ : Fin m => ℤ_[p]) i).norm.continuousAt (x := 0))
    filter_upwards [this.eventually (gt_mem_nhds
      (show ‖(0 : ℤ_[p])‖ < (p : ℝ)^(-(n : ℤ)) by rw [norm_zero]; have := p.2.pos; positivity))] with x hx
    exact Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow ..).mp (le_of_lt hx))
  filter_upwards [he] with x hx
  choose y hy using hx
  have e : x = p.val^n • y := by ext i; simp [hy]
  change f x ∈ H
  rw [e,map_nsmul]
  exact h _

end Top

variable {R S : Type*} [CommRing R] [Algebra ℤ_[p] R] [CommRing S] [Algebra ℤ_[p] S]

section
variable [Module.Finite ℤ_[p] R]
variable [TopologicalSpace R] [T2Space R] [IsTopologicalRing R] [ContinuousSMul ℤ_[p] R]

lemma alg_continuous [TopologicalSpace S] [ContinuousAdd S] [ContinuousSMul ℤ_[p] S]
    (f : R →ₐ[ℤ_[p]] S) : Continuous f :=
  linear_continuous f.toLinearMap

lemma quot_discrete {I : Ideal R} {n : ℕ} (h : (p : R)^n ∈ I) : DiscreteTopology (R ⧸ I) := by
  apply discreteTopology_of_isOpen_singleton_zero
  change IsOpen {x | Ideal.Quotient.mk I x = 0}
  simp only [Ideal.Quotient.eq_zero_iff_mem]
  refine pow_open (H := I.toAddSubgroup) (p := p) (n := n) ?_
  intro x
  rw [nsmul_eq_mul,Nat.cast_pow]
  exact I.mul_mem_right _ h

lemma quot_finite {I : Ideal R} {n : ℕ} (h : (p : R)^n ∈ I) : Finite (R ⧸ I) := by
  have := coeff_compact p R
  have := quot_discrete h
  exact finite_of_compact_of_discrete

end

abbrev Residue (p : Primes) (R : Type*) [CommRing R] [Algebra ℤ_[p] R] :=
  R →ₐ[ℤ_[p]] ZMod p

variable (k : Residue p R)

namespace Residue

abbrev ker : Ideal R := RingHom.ker k

def center (x : R) : R := x - (k x).val

@[simp] lemma center_zero (x : R) : k (k.center x) = 0 := by
  rw [center,map_sub,map_natCast,ZMod.natCast_zmod_val,sub_self]

lemma center_mem (x : R) : k.center x ∈ k.ker := k.center_zero x

lemma cast_mem : (p : R) ∈ k.ker := by
  change k p = 0
  rw [map_natCast, ZMod.natCast_self]

def Local : Prop := ∀ ⦃x⦄, k x ≠ 0 → IsUnit x

variable {k}

lemma Local.jac (h : k.Local) : k.ker ≤ (⊥ : Ideal R).jacobson := by
  intro x hx
  change k x = 0 at hx
  exact Ideal.mem_jacobson_bot.mpr fun y => h (by simp [hx])

lemma Local.unique (h : k.Local) (k' : Residue p R) : k = k' := by
  ext x
  have : k (k'.center x) = 0 :=
    of_not_not fun ne => ((h ne).map k').ne_zero (k'.center_zero x)
  rwa [center,map_sub,map_natCast,ZMod.natCast_zmod_val,sub_eq_zero] at this

lemma Local.map (h : k.Local) (f : R →ₐ[ℤ_[p]] S) (k' : Residue p S) (x : R) :
    k' (f x) = k x := by rw [h.unique (k'.comp f)]; rfl

lemma isUnit_sub [Module.Finite ℤ_[p] R] {A : Subalgebra ℤ_[p] R} {x : A}
    (hx : IsUnit (x : R)) : IsUnit x := by
  have := Module.Finite.of_restrictScalars_finite ℤ_[p] A R
  have := Algebra.IsIntegral.isLocalHom A R
  exact (isUnit_map_iff (algebraMap A R) x).mp hx

lemma Local.sub [Module.Finite ℤ_[p] R] (h : k.Local) (A : Subalgebra ℤ_[p] R) :
    Local (k.comp A.val) := fun _ hx => isUnit_sub (h hx)

end Residue

def tangent : AddSubgroup (R →+ ZMod p) where
  carrier := {d | ∀ x y, d (x*y) = d x * k y + k x * d y}
  zero_mem' := by simp
  add_mem' := by
    intro d e hd he x y
    simp only [AddMonoidHom.add_apply,hd x y,he x y]
    ring
  neg_mem' := by
    intro d hd x y
    simp only [AddMonoidHom.neg_apply,hd x y]
    ring

/-- Relative tangent space, used as additive group. -/
abbrev Tangent := ↥(tangent k)

namespace Tangent

variable {k} (d e : Tangent k) (x y : R)

instance : FunLike (Tangent k) R (ZMod p) where
  coe d := d.val
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

instance : AddMonoidHomClass (Tangent k) R (ZMod p) where
  map_zero d := map_zero d.val
  map_add d := map_add d.val

lemma mul : d (x*y) = d x * k y + k x * d y := d.property x y

@[simp] lemma zero_apply : (0 : Tangent k) x = 0 := rfl
@[simp] lemma add_apply : (d+e) x = d x + e x := rfl
@[simp] lemma neg_apply : (-d) x = -(d x) := rfl
@[simp] lemma sub_apply : (d-e) x = d x - e x := rfl

def eval (k : Residue p R) (x : R) : Tangent k →+ ZMod p where
  toFun d := d x
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma one : d 1 = 0 := by simpa using d.mul 1 1

@[simp] lemma natCast (n : ℕ) : d n = 0 := by rw [← nsmul_one, map_nsmul, one, smul_zero]

@[simp] lemma intCast (n : ℤ) : d n = 0 := by rw [← zsmul_one, map_zsmul, one, smul_zero]

@[simp] lemma center : d (k.center x) = d x := by rw [Residue.center, map_sub,natCast,sub_zero]

@[simp] lemma algebraMap_eq (a : ℤ_[p]) : d (algebraMap ℤ_[p] R a) = 0 := by
  let n := (algebraMap ℤ_[p] (ZMod p) a).val
  have : (p : ℤ_[p]) ∣ a - n := by
    rw [← PadicInt.norm_lt_one_iff_dvd, ← red_eq_zero,map_sub,map_natCast,
      ZMod.natCast_zmod_val,sub_self]
  obtain ⟨b,e⟩ := this
  rw [sub_eq_iff_eq_add] at e
  rw [e,map_add,map_add,map_natCast,natCast,add_zero,map_mul,map_natCast,mul]
  simp

@[simp] lemma smul (a : ℤ_[p]) : d (a • x) = a • d x := by
  simp [Algebra.smul_def,mul]

def linear : R →ₗ[ℤ_[p]] ZMod p where
  toFun := d
  map_add' := map_add d
  map_smul' a x := d.smul x a

lemma continuous [Module.Finite ℤ_[p] R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R] [ContinuousSMul ℤ_[p] R] : Continuous d :=
  linear_continuous d.linear

def flat : Subalgebra ℤ_[p] R where
  carrier := {x | d x = 0}
  zero_mem' := map_zero d
  one_mem' := d.one
  add_mem' {x y} (hx : d x = 0) (hy : d y = 0) := show d _ = _ by simp [hx,hy]
  mul_mem' {x y} (hx : d x = 0) (hy : d y = 0) := show d _ = _ by simp [mul,hx,hy]
  algebraMap_mem' := d.algebraMap_eq

lemma flat_eq_top : d.flat = ⊤ ↔ d = 0 := by
  constructor
  · intro h
    exact DFunLike.ext _ _ fun x => show x ∈ d.flat by rw [h]; trivial
  · rintro rfl
    exact top_unique fun _ _ => rfl

lemma nonzero (hne : d ≠ 0) : ∃ x ∈ k.ker, d x ≠ 0 := by
  contrapose! hne
  exact DFunLike.ext _ _ fun x => (d.center x).symm.trans (hne _ (k.center_mem x))

def Kills (I : Ideal R) : Prop := ∀ x ∈ I, d x = 0

end Tangent

private lemma char_detect_aux {G : Type*} [AddCommGroup G] [Module (ZMod p) G] {x : G}
    (h : ∀ f : G →+ ZMod p, f x = 0) : x = 0 := by
  let b := Module.Free.chooseBasis (ZMod p) G
  apply b.repr.injective
  rw [map_zero]
  ext i
  exact h (b.coord i).toAddMonoidHom

lemma char_detect {G : Type*} [AddCommGroup G] {H : AddSubgroup G} {x : G}
    (hp : ∀ y, p.val • y ∈ H)
    (h : ∀ f : G →+ ZMod p, (∀ y ∈ H, f y = 0) → f x = 0) : x ∈ H := by
  let q := QuotientAddGroup.mk' H
  let inst : Module (ZMod p) (G ⧸ H) := AddCommGroup.zmodModule fun z => by
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective H z
    rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr (hp y)
  apply (QuotientAddGroup.eq_zero_iff _).mp
  apply char_detect_aux (p := p)
  intro f
  apply h (f.comp q)
  intro y hy
  rw [AddMonoidHom.comp_apply, show q y = 0 from (QuotientAddGroup.eq_zero_iff _).mpr hy,
    map_zero]

lemma Residue.tangent_detect {I : Ideal R}
    (hp : (p : R) ∈ I) (hm : k.ker * k.ker ≤ I) (hle : I ≤ k.ker)
    (h : ∀ d : Tangent k, d.Kills I → d = 0) :
    k.ker ≤ I := by
  intro z hz
  refine char_detect (H := I.toAddSubgroup) (p := p) ?_ ?_
  · intro y
    rw [nsmul_eq_mul]
    exact I.mul_mem_right y hp
  intro f hf
  let g : R →+ ZMod p :=
    { toFun := fun x => f x - k x * f 1
      map_zero' := by simp
      map_add' := by intros; simp only [map_add]; ring }
  have g_eq x (hx : x ∈ k.ker) : g x = f x := by
    change k x = 0 at hx
    simp [g,hx]
  have gI x (hx : x ∈ I) : g x = 0 := (g_eq x (hle hx)).trans (hf x hx)
  have gt : g ∈ tangent k := by
    intro x y
    have one : g 1 = 0 := by simp [g]
    have e := gI _ (hm (Ideal.mul_mem_mul (k.center_mem x) (k.center_mem y)))
    rw [Residue.center,Residue.center,sub_mul,mul_sub,mul_sub,
      mul_comm x ((k y).val : R), ← nsmul_eq_mul, ← nsmul_eq_mul,
      ← nsmul_eq_mul, ← nsmul_one (k y).val] at e
    simp only [map_sub,map_nsmul,one,smul_zero] at e
    simp only [nsmul_eq_mul,ZMod.natCast_zmod_val] at e
    linear_combination e
  rw [← g_eq z hz]
  exact DFunLike.congr_fun (h ⟨g,gt⟩ gI) z

variable {k} [Module.Finite ℤ_[p] R]

lemma Residue.Local.gen (hk : k.Local) (A : Subalgebra ℤ_[p] R)
    (h : ∀ d : Tangent k, (∀ x ∈ A, d x = 0) → d = 0) : A = ⊤ := by
  let k' : Residue p A := k.comp A.val
  let I := Ideal.map (algebraMap A R) k'.ker
  have le : I ≤ k.ker := Ideal.map_le_iff_le_comap.mpr le_rfl
  have incl x (ha : x ∈ A) (hm : x ∈ k.ker) : x ∈ I :=
    Ideal.mem_map_of_mem (algebraMap A R) (show (⟨x,ha⟩ : A) ∈ k'.ker from hm)
  have := IsNoetherianRing.of_finite ℤ_[p] R
  have H : k.ker ≤ I := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) hk.jac
    refine k.tangent_detect (Submodule.mem_sup_left (incl _ (A.natCast_mem _) k.cast_mem))
      le_sup_right (sup_le le _root_.Ideal.mul_le_left) ?_
    intro d hd
    apply h
    intro x hx
    rw [← d.center]
    exact hd _ (Submodule.mem_sup_left (incl _ (sub_mem hx (A.natCast_mem _)) (k.center_mem x)))
  have := Module.Finite.of_restrictScalars_finite ℤ_[p] A R
  let N : Submodule A R := (Algebra.linearMap A R).range
  have hk' : k'.Local := hk.sub A
  have H' : ⊤ ≤ N := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top hk'.jac
    rw [Ideal.smul_top_eq_map]
    intro x _
    exact Submodule.mem_sup.mpr ⟨(k x).val, ⟨⟨_,A.natCast_mem _⟩,rfl⟩,
      k.center x, H (k.center_mem x), add_sub_cancel ..⟩
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := H' (Submodule.mem_top (x := x))
  exact y.2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B
