module

public import OAI.NumberTheory.Langlands.QuotientPoint
import OAI.NumberTheory.Langlands.HasRankExact

/-! # Affine cell of quotients -/

public section
noncomputable section
namespace OAI.Algebra.Langlands.BlockCell

open NumberTheory.Langlands
open Module

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  {ι : Type} (b : Basis ι R M) (P : ι → Prop)
  [Fintype (Subtype P)]

abbrev Index := Subtype P × {j // ¬ P j}

variable (x : Index P → R)

@[expose] def rel (j : {j // ¬ P j}) : M :=
  b j + ∑ i : Subtype P, x (i, j) • b i

private abbrev coord := Finsupp.basisSingleOne (ι := Subtype P) (R := R)

open Classical in
private def sub (j : ι) : (Subtype P →₀ R) :=
  if h : P j then coord P ⟨j,h⟩ else
    -∑ i, x (i, ⟨j,h⟩) • coord P i

private def proj : M →ₗ[R] (Subtype P →₀ R) :=
  b.constr R (sub P x)

private lemma proj_left (i : Subtype P) :
    proj b P x (b i) = coord P i := by
  rw [proj,Basis.constr_basis,sub,dite_eq_left i.property]

private lemma proj_right (j : {j // ¬ P j}) :
    proj b P x (b j) = -∑ i, x (i,j) • coord P i := by
  rw [proj,Basis.constr_basis,sub,dite_eq_right j.property]

private lemma surj : Function.Surjective (proj b P x) := by
  intro v
  refine ⟨∑ i : Subtype P, (coord P).repr v i • b i, ?_⟩
  simp only [map_sum, map_smul,proj_left,Basis.sum_repr]

variable {r : ℕ} (e : Nat.card (Subtype P) = r)

def pt (e : Nat.card (Subtype P) = r) : QuotientPoint R M r :=
  ⟨(proj b P x).ker,
    (e ▸ (HasRank.of_basis (coord P)).equiv
      ((proj b P x).quotKerEquivOfSurjective (surj b P x)).symm)⟩

private lemma proj_rel (y : Index P → R) (j : {j // ¬ P j}) :
    proj b P x (rel b P y j) =
      -(∑ i, x (i,j) • coord P i) + ∑ i, y (i,j) • coord P i := by
  simp only [rel,map_add,proj_right,map_sum,map_smul,proj_left]

lemma rel_mem (j : {j // ¬ P j}) :
    rel b P x j ∈ (pt b P x e).kernel :=
  (proj_rel b P x x j).trans (neg_add_cancel _)

lemma injective : Function.Injective (fun x => pt b P x e) := by
  intro x y h
  funext ⟨i,j⟩
  have k := rel_mem b P y e j
  change pt b P x e = pt b P y e at h
  rw [← h] at k
  change proj b P x _ = 0 at k
  rw [proj_rel,neg_add_eq_zero] at k
  let f (x : Index P → R) (i) := x (i,j)
  suffices f x = f y by exact congrFun this i
  rw [← (coord P).repr_sum_self (f x), ← (coord P).repr_sum_self (f y)]
  unfold f
  rw [k]

variable (q : QuotientPoint R M r)
    (u : (Subtype P →₀ R) →ₗ[R] M ⧸ q.kernel)
    (hu : ∀ i, u (Finsupp.single i 1) = q.kernel.mkQ (b i))

include hu in
private lemma mk (z : ∀ j, rel b P x j ∈ q.kernel) :
    u.comp (proj b P x) = q.kernel.mkQ := by
  have h (i) : u (coord P i) = _ := hu i
  refine b.ext fun j => ?_
  rw [LinearMap.comp_apply]
  by_cases hj : P j
  · rw [proj_left b P x ⟨j,hj⟩,h]
  · let v : {j // ¬ P j} := ⟨j,hj⟩
    change u (proj b P x (b v)) = _
    rw [proj_right,map_neg,map_sum]
    symm
    simp only [map_smul,h]
    have a : q.kernel.mkQ (rel b P x v) = 0 := by simpa using z v
    simp only [rel,map_add,map_sum,map_smul] at a
    exact eq_neg_of_add_eq_zero_left a

include hu in
private lemma factorSurj (z : ∀ j, rel b P x j ∈ q.kernel) : Function.Surjective u :=
  fun v => by
    obtain ⟨w,rfl⟩ := q.kernel.mkQ_surjective v
    rw [← mk b P x q u hu z]
    exact ⟨_,rfl⟩

lemma unique (z : ∀ j, rel b P x j ∈ q.kernel) : q = pt b P x e := by
  let u := (coord (R := R) P).constr R (fun i : Subtype P => q.kernel.mkQ (b i))
  have hu (i) : u (Finsupp.single i 1) = q.kernel.mkQ (b i) :=
    (coord P).constr_basis ..
  have inj := (HasRank.of_basis (coord P)).injective_of_surjective (e.symm ▸ q.hasRank)
    (factorSurj b P x q u hu z)
  apply QuotientPoint.ext
  ext v
  change v ∈ q.kernel ↔ proj b P x v = 0
  rw [← inj.eq_iff, map_zero, ← LinearMap.comp_apply, mk b P x q u hu z]
  simp

include hu in
lemma exists_iff : (∃ x, pt b P x e = q) ↔ Function.Surjective u := by
  constructor
  · rintro ⟨x,rfl⟩
    exact factorSurj b P x _ u hu (rel_mem b P x e)
  · intro h
    choose y hy using fun (j : {j // ¬ P j}) => h (-q.kernel.mkQ (b j))
    let x : Index P → R := fun (i,j) => (coord P).repr (y j) i
    refine ⟨x,(unique b P x e q (fun j => ?_)).symm⟩
    have eq : ∑ i, x (i,j) • coord P i = y j := (coord P).sum_repr _
    have k (i) : u (coord P i) = _ := hu i
    have t := (congrArg u eq).trans (hy j)
    simp only [map_sum,map_smul,k] at t
    suffices q.kernel.mkQ (rel b P x j) = 0 by simpa
    simp only [rel,map_add,map_sum,map_smul,t,add_neg_cancel]

end OAI.Algebra.Langlands.BlockCell
