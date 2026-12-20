module

public import Mathlib.Analysis.Complex.Basic
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Spectral
import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.SpectralAux
import OAI.NumberTheory.Transcendence.Shared.SpecCycle

/-! # Trace and weight bounds in long exact sequences -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly

open Function Module Polynomial Filter

universe u

structure Action (K : Type) [Field K] where
  V : Type u
  [grp : AddCommGroup V]
  [modu : Module K V]
  [finite : Module.Finite K V]
  op : End K V

attribute [instance] Action.grp Action.modu Action.finite

namespace Action

variable {K : Type} [Field K]
variable {A B C : Action.{u} K}

def Has (A : Action K) (σ : K →+* ℂ) (z : ℂ) : Prop :=
  (A.op.charpoly.map σ).IsRoot z

structure Hom (A B : Action.{u} K) where
  map : A.V →ₗ[K] B.V
  comm x : map (A.op x) = B.op (map x)

def trace (A : Action K) := LinearMap.trace K _ A.op


def Hom.image (f : Hom A B) : Action K where
  V := LinearMap.range f.map
  op := B.op.restrict (by rintro _ ⟨x,rfl⟩; exact ⟨A.op x,f.comm x⟩)

lemma trace_exact {f : Hom A B} {g : Hom B C} (ex : Exact f.map g.map) :
    B.trace = f.image.trace + g.image.trace := by
  refine OAI.NumberTheory.Transcendence.SpecCycle.trace_exact
    (LinearMap.range f.map).subtype_injective g.map.surjective_rangeRestrict ?_
    rfl (LinearMap.ext fun x => Subtype.ext (g.comm x))
  intro x
  refine (show _ ↔ g.map x = 0 from @Subtype.ext_iff _ _ (g.map.rangeRestrict x) 0).trans
    ((ex x).trans ?_)
  exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.2⟩

lemma Hom.aeval_map (f : Hom A B) (p : K[X]) (x) :
    f.map (aeval A.op p x) = aeval B.op p (f.map x) := by
  induction p using Polynomial.induction_on generalizing x with
  | C a => simp [Algebra.algebraMap_eq_smul_one]
  | add p q ih jh => simp only [map_add, LinearMap.add_apply, ih,jh]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval B.op) _ X,
      aeval_X, aeval_X, End.mul_apply, End.mul_apply, ih, f.comm]

variable {σ : K →+* ℂ} {z : ℂ}

lemma Has.ann (h : A.Has σ z) (p : K[X]) (hp : aeval A.op p = 0) :
    (p.map σ).IsRoot z := by
  let := σ.toAlgebra
  obtain ⟨u,⟨x,nx⟩,hu⟩ := Spectral.left h
  have e (q : K[X]) (y) : u (aeval A.op q y) = (q.map σ).eval z * u y := by
    induction q using Polynomial.induction_on generalizing y with
    | C a =>
      simp only [aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, End.one_apply,
        map_smul, map_C, eval_C]
      rw [Algebra.smul_def]
      rfl
    | add p q ih jh =>
      simp only [map_add, LinearMap.add_apply, ih,jh,Polynomial.map_add,eval_add,add_mul]
    | monomial n a ih =>
      rw [pow_succ, ← mul_assoc, map_mul, End.mul_apply, ih, aeval_X,hu,Polynomial.map_mul (q := X),
        eval_mul,map_X,eval_X,mul_assoc]
  have := e p x
  rw [hp, LinearMap.zero_apply,map_zero] at this
  exact (mul_eq_zero.mp this.symm).resolve_right nx

lemma Has.exact {f : Hom A B} {g : Hom B C} (ex : Exact f.map g.map) (h : B.Has σ z) :
    A.Has σ z ∨ C.Has σ z := by
  rw [Has,Has, ← root_mul, ← Polynomial.map_mul]
  apply h.ann
  rw [map_mul]
  ext x
  rw [End.mul_apply]
  obtain ⟨y,hy⟩ := (ex (aeval B.op C.op.charpoly x)).mp (by
    rw [g.aeval_map, LinearMap.aeval_self_charpoly, LinearMap.zero_apply])
  rw [← hy, ← f.aeval_map, LinearMap.aeval_self_charpoly,
    LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

def scale (A : Action K) (r : K) : Action K := { A with op := r • A.op }

lemma Has.unscale {r : K} (hr : r ≠ 0) (h : (A.scale r).Has σ z) : A.Has σ (z / σ r) := by
  let := σ.toAlgebra
  change (((r • A.op).charpoly).map (algebraMap K ℂ)).IsRoot z at h
  change (A.op.charpoly.map (algebraMap K ℂ)).IsRoot _
  rw [← LinearMap.charpoly_baseChange, ← End.hasEigenvalue_iff_isRoot_charpoly] at h ⊢
  obtain ⟨v,hv⟩ := h.exists_hasEigenvector
  rw [End.hasEigenvalue_iff]
  intro he
  apply hv.2
  rw [← Submodule.mem_bot ℂ, ← he]
  have e := hv.apply_eq_smul
  rw [LinearMap.baseChange_smul, LinearMap.smul_apply, ← algebraMap_smul ℂ] at e
  rw [End.mem_eigenspace_iff, div_eq_inv_mul, mul_smul, ← e]
  exact (inv_smul_smul₀ ((map_ne_zero_iff σ σ.injective).mpr hr) _).symm

variable {X Y U : ℤ → Action.{u} K}

def alt (Y : ℤ → Action K) := ∑ᶠ i, (-1)^i * (Y i).trace

def Bounded (Y : ℤ → Action K) : Prop := ∀ᶠ i in cofinite, Subsingleton (Y i).V

def Weight (q : ℕ) (Y : ℤ → Action K) : Prop :=
  ∀ i σ z, (Y i).Has σ z → ‖z‖ ^ 2 ≤ (q : ℝ) ^ (-i)

structure LES (Y X U : ℤ → Action.{u} K) where
  a (i) : Hom (Y i) (X i)
  b (i) : Hom (X i) (U i)
  c {i j} (e : i+1=j) : Hom (U i) (Y j)
  ea {i j} (e : i+1=j) : Exact (c e).map (a j).map
  eb (i) : Exact (a i).map (b i).map
  ec {i j} (e : i+1=j) : Exact (b i).map (c e).map

private lemma traced (h : Bounded X) : HasFiniteSupport (fun i => (-1)^i * (X i).trace) := by
  show {i | ¬ (-1)^i * (X i).trace = 0}.Finite
  apply eventually_cofinite.mp
  filter_upwards [h] with i hi
  rw [trace, Subsingleton.elim (X i).op 0, map_zero, mul_zero]

private lemma image (f : ∀ i, Hom (Y i) (X i)) (h : Bounded X) :
    Bounded (fun i => (f i).image) := by
  filter_upwards [h] with i hi
  exact ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩

private lemma cut (f : ∀ i, Hom (Y i) (X i)) (g : ∀ i, Hom (X i) (U i))
    (ex : ∀ i, Exact (f i).map (g i).map) (hx : Bounded X) (hu : Bounded U) :
    alt X = alt (fun i => (f i).image) + alt (fun i => (g i).image) := by
  unfold alt
  rw [← finsum_add_distrib (traced (image f hx)) (traced (image g hu))]
  exact finsum_congr fun i => by rw [trace_exact (ex i),mul_add]

theorem LES.traces (L : LES Y X U) (hy : Bounded Y) (hx : Bounded X) (hu : Bounded U) :
    alt X = alt Y + alt U := by
  let prev (i : ℤ) := L.c (sub_add_cancel i 1)
  let next (i : ℤ) := L.c (i := i) rfl
  rw [cut L.a L.b L.eb hx hu, cut prev L.a (fun _ => L.ea _) hy hx,
    cut L.b next (fun _ => L.ec _) hu ((Equiv.addRight 1).injective.tendsto_cofinite.eventually hy)]
  have h : alt (fun i => (prev i).image) = -alt (fun i => (next i).image) := by
    unfold alt
    rw [← finsum_comp_equiv (Equiv.addRight 1), ← finsum_neg_distrib]
    refine finsum_congr fun i => ?_
    change (-1)^(i+1) * (prev (i+1)).image.trace = _
    have e : (prev (i+1)).image = (next i).image := by
      suffices ∀ j, (e : j+1=i+1) → (L.c e).image = (next i).image from this _ _
      intro j eq
      obtain rfl := add_right_cancel eq
      rfl
    rw [e,zpow_add₀ (neg_ne_zero.mpr one_ne_zero),zpow_one,mul_neg_one,neg_mul]
  rw [h]; abel

variable {q : ℕ}

theorem LES.weights (L : LES Y X U) (hq : 0 < q) (hy : Weight q Y) :
    Weight q X ↔ Weight q U := by
  constructor
  · intro hx i σ z h
    rcases h.exact (L.ec rfl) with h|h
    · exact hx _ _ _ h
    · exact (hy _ _ _ h).trans <|
        zpow_le_zpow_right₀ (by exact_mod_cast hq) (by omega)
  · intro hu i σ z h
    exact (h.exact (L.eb i)).elim (hy _ _ _) (hu _ _ _)

def twist (Y : ℤ → Action K) (q c : ℕ) (i : ℤ) :=
  (Y (i - 2*c)).scale ((q : K)⁻¹ ^ c)

lemma Bounded.twist (h : Bounded Y) (q c : ℕ) : Bounded (twist Y q c) :=
  (Equiv.addRight (-(2*(c : ℤ)))).injective.tendsto_cofinite.eventually h

lemma Weight.twist [CharZero K] (h : Weight q Y) (hq : 0 < q) (c : ℕ) :
    Weight q (twist Y q c) := by
  intro i σ z hz
  have le := h _ _ _ (hz.unscale (pow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.mpr hq.ne'))))
  rw [map_pow,map_inv₀,map_natCast,norm_div,norm_pow,norm_inv,Complex.norm_natCast,
    inv_pow,div_inv_eq_mul,mul_pow,← pow_mul] at le
  rw [neg_sub,sub_eq_add_neg,add_comm _ (-i),zpow_add₀ (by positivity),mul_comm 2,
    ← Nat.cast_ofNat (R := ℤ), ← Nat.cast_mul,zpow_natCast] at le
  exact le_of_mul_le_mul_right le (by positivity)

lemma alt_twist (Y : ℤ → Action K) (q c : ℕ) :
    alt (twist Y q c) = (q : K)⁻¹ ^ c * alt Y := by
  unfold alt
  rw [← finsum_comp_equiv (Equiv.addRight (2*(c : ℤ))),mul_finsum]
  refine finsum_congr fun i => ?_
  rw [show Equiv.addRight _ i = i + 2*c from rfl, twist,
    add_sub_cancel_right, zpow_add₀ (neg_ne_zero.mpr one_ne_zero),
    zpow_mul, zpow_ofNat, neg_one_sq, one_zpow,mul_one,mul_left_comm ((q : K)⁻¹ ^ c)]
  exact congrArg _ (map_smul (LinearMap.trace K _) _ (Y i).op)

lemma alt_range {N : ℕ} (h : ∀ i, i < 0 ∨ (N : ℤ) < i → Subsingleton (X i).V) :
    alt X = ∑ i ∈ Finset.range (N+1), (-1)^i * (X i).trace := by
  rw [alt, finsum_eq_sum_of_support_subset (s := Finset.Icc 0 (N : ℤ))]
  · symm
    refine Finset.sum_nbij' (↑) Int.toNat ?_ ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp; intros; omega
    · intro i _; rw [zpow_natCast]
  · intro i hi
    rw [Finset.mem_coe,Finset.mem_Icc]
    by_contra hc
    have := h i (by omega)
    apply hi
    dsimp
    rw [trace, Subsingleton.elim (X i).op 0,map_zero,mul_zero]

def Result (q : ℕ) (X : ℤ → Action K) (d card : ℕ) : Prop :=
  Weight q X ∧ alt X = (card : K) / (q : K)^d

lemma LES.result [CharZero K] (hq : 0 < q)
    {c e d : ℕ} (ed : e+c=d) (L : LES (twist Y q c) X U)
    (hy : Bounded Y) (hx : Bounded X) (hu : Bounded U)
    {x y u : ℕ} (cnt : x = y + u) (ry : Result q Y e y) :
    Result q X d x ↔ Result q U d u := by
  have ty : (q : K)⁻¹ ^ c * ((y : K) / (q : K)^e) = (y : K) / (q : K)^d := by
    rw [← ed,pow_add, inv_pow, inv_mul_eq_div, div_div]
  rw [Result, Result,L.weights hq (ry.1.twist hq _), L.traces (hy.twist _ _) hx hu, alt_twist,
    ry.2, ty, cnt, Nat.cast_add, add_div, add_right_inj]

end Action
end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly
