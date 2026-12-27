module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Volume.Volume
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl.LatticeImpl

/-!
# Finite volume lemma

A frame change at each finite place v of K defines an integral lattice,
of mass given by the determinant of this change.

Say the induced lattices on K^d intersect in a full lattice (basis b).
Compare it with the reference lattice (integral basis of K in each
coordinate). We prove that the product of the masses at all finite
places is inverse to the absolute determinant b / reference basis.

Proof: compare after tensoring with each Q_p (after which the two
bases define precisely the prescribed local lattices). Then use the
product formula on Q.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

open BSD Module Filter

namespace Volume

variable {K : Type} [Field K] [NumberField K] [Places K] {d : ℕ}

abbrev Frame (K : Type) [Field K] [NumberField K] [Places K] (d : ℕ) :=
  ∀ v : FPlace K, (Fin d → v.Completion) ≃ₗ[v.Completion] (Fin d → v.Completion)

def mass (m : Frame K d) (v : FPlace K) : ℝ :=
  ‖(m v).toLinearMap.det‖ ^ v.localDegree

variable {ι : Type} [Fintype ι]

def Integral (m : Frame K d) (b : Basis ι ℚ (Fin d → K)) : Prop :=
  ∀ x, x ∈ Submodule.span ℤ (Set.range b) ↔
    ∀ v, ‖(m v).symm (algebraMap K _ ∘ x)‖ ≤ 1

def standard (K : Type) [Field K] [NumberField K] [Places K] (d : ℕ) : Frame K d :=
  fun _ => .refl _ _

lemma integral_standard :
    Integral (standard K d) (refBasis K d) := by
  intro x
  simp_rw [ref_mem, pi_norm_le_iff_of_nonneg zero_le_one]
  rfl

/-! ## Tensor with Q_p -/

variable (p : Nat.Primes)

variable (K) in
abbrev Fiber := {v : FPlace K // v.below ℚ = ratPlace p}

variable {p} in
local instance fiberAlg (w : Fiber K p) : NormedAlgebra ℚ_[p] w.val.Completion :=
  w.val.completionAlg w.property

variable {p} in
local instance fiberAlg' (w : Fiber K p) : NormedAlgebra (ratPlace p).Completion w.val.Completion :=
  fiberAlg w

lemma tower (w : Fiber K p) : (ratPlace p).IsCompletionTower w.val :=
  w.val.isCompletionTower w.property

variable {p} in
local instance (w : Fiber K p) : FiniteDimensional ℚ_[p] w.val.Completion :=
  (tower p w).finiteDimensional

variable (K d) in
abbrev Space := ∀ w : Fiber K p, Fin d → w.val.Completion

def diagonal : (Fin d → K) →ₗ[ℚ] Space K d p where
  toFun x := fun _ => algebraMap K _ ∘ x
  map_add' _ _ := by ext; exact map_add (algebraMap _ _) _ _
  map_smul' _ _ := by ext; exact map_rat_smul (algebraMap _ _) _ _

lemma bc : IsBaseChange ℚ_[p] (diagonal (K := K) (d := d) p) := by
  let f := (IsScalarTower.toAlgHom ℚ K (∀ w : Fiber K p, w.val.Completion)).toLinearMap
  have h : IsBaseChange ℚ_[p] f := by
    refine IsBaseChange.of_equiv (FPlace.tensorEquiv (fun w : Fiber K p => w.val)
      (tower p) Subtype.val_injective (fun v hv => ⟨⟨v,hv⟩,rfl⟩)).toLinearEquiv ?_
    intro x; ext w
    dsimp
    erw [FPlace.tensorEquiv_tmul, map_one, one_mul]
    rfl
  have e := IsBaseChange.pi (fun _ : Fin d => f) (fun _ => h)
  let s : (Fin d → ∀ w : Fiber K p, w.val.Completion) ≃ₗ[ℚ_[p]] Space K d p :=
    { toFun x w i := x i w
      invFun x i w := x w i
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  refine IsBaseChange.of_equiv (e.equiv.trans s) (fun x => ?_)
  rw [LinearEquiv.trans_apply, IsBaseChange.equiv_tmul, one_smul]
  rfl

def basis (b : Basis ι ℚ (Fin d → K)) : Basis ι ℚ_[p] (Space K d p) :=
  (bc p).basis b

def changeFrame (m : Frame K d) : Space K d p ≃ₗ[ℚ_[p]] Space K d p :=
  LinearEquiv.piCongrRight (fun w => (m w.val).restrictScalars ℚ_[p])

lemma prod_mass (m : Frame K d) :
    ∏ w : Fiber K p, mass m w.val = ‖(changeFrame p m).toLinearMap.det‖ := by
  let g := fun w : Fiber K p => ((m w.val).toLinearMap.restrictScalars ℚ_[p])
  change _ = ‖(LinearMap.pi fun w => g w ∘ₗ LinearMap.proj w).det‖
  rw [det_pi, norm_prod]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [mass, ← w.val.relDegree_rat, ← (tower p w).finrank_fin]
  unfold g
  rw [LinearMap.det_restrictScalars, LocalFld.norm_norm_eq]
  rfl

local instance {E : ι → Type} [∀ i, PseudoMetricSpace (E i)]
    [∀ i, IsUltrametricDist (E i)] : IsUltrametricDist (∀ i, E i) where
  dist_triangle_max x y z :=
    (dist_pi_le_iff (by positivity)).mpr fun i =>
      (IsUltrametricDist.dist_triangle_max _ _ _).trans
        (max_le_max (dist_le_pi_dist x y i) (dist_le_pi_dist y z i))

lemma norm_sub {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x - y‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by simpa))

lemma norm_sum {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    (x : ι → E) (hx : ∀ i, ‖x i‖ ≤ 1) : ‖∑ i, x i‖ ≤ 1 := by
  classical
  induction Finset.univ (α := ι) using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.sum_insert h]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hx i) ih)

/-! The basis b, after scalar extension to Q_p, still describes the
unit lattice for the frame. -/
variable {m : Frame K d} {b : Basis ι ℚ (Fin d → K)} (h : Integral m b)

include h in
lemma forward (x : Space K d p) (hx : ∀ i, ‖(basis p b).repr x i‖ ≤ 1) :
    ‖(changeFrame p m).symm x‖ ≤ 1 := by
  rw [← (basis p b).sum_repr x, map_sum]
  refine norm_sum _ (fun i => ?_)
  rw [map_smul, norm_smul]
  refine _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) (hx i)) ?_
  rw [basis, IsBaseChange.basis_apply, pi_norm_le_iff_of_nonneg zero_le_one]
  intro w
  exact (h (b i)).mp (Submodule.subset_span ⟨i,rfl⟩) w.val

include h in
lemma adapted (x : Space K d p) :
    (∀ i, ‖(basis p b).repr x i‖ ≤ 1) ↔ ‖(changeFrame p m).symm x‖ ≤ 1 := by
  refine ⟨forward p h x, fun hx => ?_⟩
  -- Choose a rational y close to x at p and integral away from p,
  -- in the b coordinates.
  choose r rp rout using (fun i => Common.Neron.Impl.split_coeff p ((basis p b).repr x i))
  let y := b.equivFun.symm r
  have yr (i) : b.repr y i = r i := by
    rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  have out (q : Nat.Primes) : ‖(changeFrame q m).symm (diagonal q y)‖ ≤ 1 := by
    by_cases eq : q = p
    · subst q
      have w : ‖(changeFrame p m).symm (x - diagonal p y)‖ ≤ 1 := by
        refine forward p h _ (fun i => ?_)
        rw [map_sub, Finsupp.sub_apply, basis, IsBaseChange.basis_repr_comp_apply, yr]
        exact rp i
      rw [map_sub] at w
      simpa using norm_sub hx w
    · refine forward q h _ (fun i => ?_)
      rw [basis, IsBaseChange.basis_repr_comp_apply, yr]
      exact rout i q eq
  have mem : y ∈ Submodule.span ℤ (Set.range b) :=
    (h y).mpr fun v =>
      (pi_norm_le_iff_of_nonneg zero_le_one).mp (out v.p) ⟨v, v.below_rat⟩
  intro i
  obtain ⟨z,hz⟩ := (Basis.mem_span_iff_repr_mem _ _ _).mp mem i
  specialize rp i
  rw [← yr, ← hz, eq_intCast, map_intCast] at rp
  simpa using (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le rp (Padic.norm_int_le_one z))

section
variable {k : Type} [NormedField k] [IsUltrametricDist k]
  {E : Type} [AddCommGroup E] [Module k E]
  [DecidableEq ι]

lemma det_le (u v : Basis ι k E)
    (h : ∀ x, (∀ i, ‖v.repr x i‖ ≤ 1) → (∀ i, ‖u.repr x i‖ ≤ 1)) :
    ‖u.det v‖ ≤ 1 := by
  rw [Basis.det_apply, Matrix.det_apply]
  refine norm_sum _ (fun σ => ?_)
  have unit (a : ℤˣ) (x : k) : ‖a • x‖ = ‖x‖ := by
    rcases Int.units_eq_one_or a with rfl|rfl <;> simp
  rw [unit, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
  rw [Basis.toMatrix_apply]
  apply h (v i)
  simp [Finsupp.single_apply]
  intro _
  split <;> simp

lemma transfer (u v : Basis ι k E) (f : E ≃ₗ[k] E)
    (h : ∀ x, (∀ i, ‖v.repr x i‖ ≤ 1) ↔ (∀ i, ‖u.repr (f.symm x) i‖ ≤ 1)) :
    ‖f.toLinearMap.det‖ = ‖u.det v‖ := by
  let w := u.map f
  have hw (x) : (∀ i, ‖v.repr x i‖ ≤ 1) ↔ (∀ i, ‖w.repr x i‖ ≤ 1) := h x
  have t : ‖v.det w‖ = 1 := by
    refine le_antisymm (det_le _ _ fun x => (hw x).mpr) ?_
    rw [← norm_one (α := k), ← v.det_self, ← v.det_mul_det w v, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (det_le _ _ fun x => (hw x).mp)
  have fw : u.det w = f.toLinearMap.det := by
    rw [show ⇑w = f.toLinearMap ∘ u from funext (fun i => u.map_apply f i),
      u.det_comp, u.det_self, mul_one]
  rw [← fw, ← u.det_mul_det v w, norm_mul, t, mul_one]

end

lemma adapted_std (x : Space K d p) :
    (∀ i, ‖(basis p (refBasis K d)).repr x i‖ ≤ 1) ↔ ‖x‖ ≤ 1 :=
  adapted p integral_standard x

variable {y : Basis (Index K d) ℚ (Fin d → K)} (hy : Integral m y)

include hy in
lemma fiber_prod :
    ∏ w : Fiber K p, mass m w.val =
      ‖((refBasis K d).det y : ℚ_[p])‖ := by
  rw [prod_mass, transfer (basis p (refBasis K d)) (basis p y)]
  · rw [basis, basis, bc_det]
  · intro x
    rw [adapted p hy, adapted_std]

lemma rat_eventually (x : ℚ) :
    ∀ᶠ p : Nat.Primes in cofinite, ‖(x : ℚ_[p])‖ ≤ 1 :=
  FPlace.eventually_norm_le_one x

lemma le_eventually (u v : Basis ι ℚ (Fin d → K)) :
    ∀ᶠ p : Nat.Primes in cofinite,
      ∀ x, (∀ i, ‖(basis p v).repr x i‖ ≤ 1) → ∀ i, ‖(basis p u).repr x i‖ ≤ 1 := by
  have h : ∀ᶠ p : Nat.Primes in cofinite,
      ∀ i j, ‖(u.repr (v i) j : ℚ_[p])‖ ≤ 1 := by
    simp only [eventually_all]
    exact fun i j => rat_eventually _
  filter_upwards [h] with p hp x hx j
  rw [← (basis p v).sum_repr x, map_sum, Finsupp.finsetSum_apply]
  refine norm_sum _ (fun i => ?_)
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul]
  refine _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) (hx i)) ?_
  rw [basis, basis, IsBaseChange.basis_apply, IsBaseChange.basis_repr_comp_apply]
  exact hp i j

include hy in
lemma box_eventually :
    ∀ᶠ p : Nat.Primes in cofinite,
      ∀ x, ‖x‖ ≤ 1 ↔ ‖(changeFrame p m).symm x‖ ≤ 1 := by
  filter_upwards [le_eventually y (refBasis K d), le_eventually (refBasis K d) y]
    with p h h' x
  rw [← adapted_std, ← adapted p hy]
  exact ⟨h x, h' x⟩

lemma mass_one (w : Fiber K p)
    (hp : ∀ x, ‖x‖ ≤ 1 ↔ ‖(changeFrame p m).symm x‖ ≤ 1) :
    mass m w.val = 1 := by
  classical
  have box (x : Fin d → w.val.Completion) :
      ‖x‖ ≤ 1 ↔ ‖(m w.val).symm x‖ ≤ 1 := by
    have e : (changeFrame p m).symm (Pi.single w x) =
        Pi.single w ((m w.val).symm x) := by
      funext v
      change (m v.val).symm ((Pi.single w x : Space K d p) v) = _
      by_cases h : v = w
      · subst v; simp
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]
    specialize hp (Pi.single w x)
    rw [e] at hp
    simpa only [Pi.norm_single] using hp
  let u := Pi.basisFun w.val.Completion (Fin d)
  rw [mass, transfer u u, u.det_self, norm_one, one_pow]
  simpa only [u, Pi.basisFun_repr] using
    (fun x => by simpa only [pi_norm_le_iff_of_nonneg zero_le_one] using box x)

include hy in
lemma mass_eventually :
    ∀ᶠ v : FPlace K in cofinite, mass m v = 1 := by
  filter_upwards [FPlace.tendsto_p.eventually (box_eventually hy)] with v hp
  exact mass_one v.p ⟨v,v.below_rat⟩ hp

-- As in OAI/NumberTheory/BirchSwinnertonDyer/BSD/Common/AV/Res.lean
open Function in
private lemma finprod_fiber {α β M : Type} [CommMonoid M] (f : α → β)
    [∀ b, Fintype {a // f a = b}] (g : α → M) (h : (mulSupport g).Finite) :
    ∏ᶠ a, g a = ∏ᶠ b, ∏ a : {a // f a = b}, g a := by
  let s := (h.image f).toFinset
  have hs (a) (ha : g a ≠ 1) : f a ∈ s := Set.Finite.mem_toFinset _ |>.mpr ⟨a,ha,rfl⟩
  rw [←finprod_comp_equiv (Equiv.sigmaFiberEquiv f),
    finprod_eq_prod_of_mulSupport_subset _ (s := s.sigma (fun _ => Finset.univ)) ?_,
    Finset.prod_sigma, finprod_eq_prod_of_mulSupport_subset _ (s := s) ?_]
  · rfl
  · intro b hb
    by_contra hnb
    apply hb
    refine Finset.prod_eq_one (fun a _ => ?_)
    by_contra ha
    exact hnb (a.prop ▸ hs a ha)
  · rintro ⟨_,a,rfl⟩ ha
    exact Finset.mem_sigma.mpr ⟨hs _ ha, Finset.mem_univ _⟩

lemma rat_formula {x : ℚ} (hx : x ≠ 0) :
    (∏ᶠ q : Nat.Primes, ‖(x : ℚ_[q])‖) * |(x : ℝ)| = 1 := by
  have h := Place.product_formula hx
  simp_rw [Place.localDegree_rat, pow_one] at h
  rw [Place.finprod_split _ (by exact Place.eventually_norm_eq_one hx),
      finprod_unique (α := IPlace ℚ)] at h
  exact h

include hy in
lemma formula :
    (∏ᶠ v, mass m v) * |((refBasis K d).det y : ℝ)| = 1 := by
  rw [finprod_fiber (FPlace.below ℚ) _ (mass_eventually hy)]
  rw [show (∏ᶠ q : FPlace ℚ, ∏ w : {v : FPlace K // v.below ℚ = q}, mass m w.val) =
      (∏ᶠ p : Nat.Primes, ‖((refBasis K d).det y : ℚ_[p])‖) from
        finprod_congr fun q : FPlace ℚ => fiber_prod q hy]
  exact rat_formula ((refBasis K d).isUnit_det y).ne_zero

end Volume

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
