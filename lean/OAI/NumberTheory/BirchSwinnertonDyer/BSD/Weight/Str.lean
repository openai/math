module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Hom
public import Mathlib.LinearAlgebra.Trace

/-!
# Supertrace linear algebra

For a DG endomorphism linear over a ring. Used on cohomology,
generally finite free as a single module.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate

namespace BSD.Weight

section Ring

variable {R : Type} [CommRing R] {A : DG} [Module R A] [A.Linear R]

/-- Signed endomorphism; trace of this gives supertrace. -/
@[expose] def signed {f : A.Hom A} (hf : f.Linear R) : Module.End R A where
  __ := A.odd.comp f.toAddMonoidHom
  map_smul' r x := by simp [hf.map_smul]

theorem signed_apply {f : A.Hom A} (hf : f.Linear R) (x : A) :
    signed hf x = A.odd (f x) := rfl

open Classical in
/-- Supertrace, zero if not linear. -/
def str (R : Type) [CommRing R] {A : DG} [Module R A] [A.Linear R] (f : A.Hom A) : R :=
  if h : f.Linear R then LinearMap.trace R A (signed h) else 0

variable {f g : A.Hom A}

theorem str_eq (hf : f.Linear R) : str R f = LinearMap.trace R A (signed hf) := _root_.dite_eq_left hf

@[simp] theorem str_zero : str R (0 : A.Hom A) = 0 := by
  rw [str_eq DG.Hom.Semilinear.zero]
  convert map_zero (LinearMap.trace R A) using 2
  ext; simp [signed_apply]

theorem str_add (hf : f.Linear R) (hg : g.Linear R) :
    str R (f+g) = str R f + str R g := by
  rw [str_eq (hf.add hg), str_eq hf, str_eq hg, ← map_add]
  congr 1; ext; simp [signed_apply]

theorem str_sum {ι : Type*} (s : Finset ι) {z : ι → A.Hom A}
    (hz : ∀ i ∈ s, (z i).Linear R) :
    str R (∑ i ∈ s, z i) = ∑ i ∈ s, str R (z i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hz
    rw [Finset.sum_insert hi, Finset.sum_insert hi, str_add hz.1 (.sum hz.2), ih hz.2]

theorem str_smul (r : R) (hf : f.Linear R) :
    str R (r • f) = r * str R f := by
  rw [str_eq (hf.smul r), str_eq hf, ← smul_eq_mul, ← map_smul]
  congr 1; ext; simp [signed_apply]

theorem tw_linear_apply {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (i : ℤ) (u : M →ₗ[R] N) (x : M) :
    tw i u x = tw i (u x) := map_tw (LinearMap.applyₗ x) i u

variable {i : ℤ}

theorem str_single (hf : f.Linear R) (h : A.Single i) :
    str R f = tw i (LinearMap.trace R A hf.map) := by
  rw [str_eq hf, ← map_tw]
  congr 1; ext; rw [signed_apply, tw_linear_apply]; exact (h _).odd

theorem str_trivial [Subsingleton A] (f : A.Hom A) : str R f = 0 := by
  have : f = 0 := DG.Hom.ext fun _ => Subsingleton.elim ..
  rw [this, str_zero]

variable {B : DG} [Module R B] [B.Linear R]

theorem str_iso_tw {t : B.Hom B} (hf : f.Linear R) (ht : t.Linear R)
    {u : A.Hom B i} (hu : u.Linear R) (bij : Function.Bijective u)
    (sq : ∀ x, u (f x) = t (u x)) :
    str R t = tw i (str R f) := by
  let e := LinearEquiv.ofBijective hu.map bij
  rw [str_eq hf, str_eq ht, ← LinearMap.trace_conj' (signed hf) e, ← map_tw]
  congr 1
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  simp only [signed_apply, tw_linear_apply, LinearEquiv.conj_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  change B.odd (t (u x)) = _
  rw [← sq, u.odd_apply]; rfl

theorem str_iso {t : B.Hom B} (hf : f.Linear R) (ht : t.Linear R)
    {u : A.Hom B} (hu : u.Linear R) (bij : Function.Bijective u)
    (sq : ∀ x, u (f x) = t (u x)) :
    str R f = str R t := (str_iso_tw hf ht hu bij sq).symm

open scoped TensorProduct in
theorem str_baseChange [Module.Free R A] [Module.Finite R A]
    {S : Type} [CommRing S] [Algebra R S] {D : DG} [Module S D] [D.Linear S]
    {t : D.Hom D} (hf : f.Linear R) (ht : t.Linear S)
    (u : A.Hom D) (e : (S ⊗[R] A) ≃ₗ[S] D) (he : ∀ x, e (1 ⊗ₜ x) = u x)
    (sq : ∀ x, u (f x) = t (u x)) :
    algebraMap R S (str R f) = str S t := by
  rw [str_eq hf, str_eq ht, ← LinearMap.trace_baseChange, ← LinearMap.trace_conj' _ e]
  congr 1
  have h : e.toLinearMap ∘ₗ (signed hf).baseChange S =
      signed ht ∘ₗ e.toLinearMap := by
    ext x
    induction x using _root_.TensorProduct.inductionOn with
    | add _ _ p q => rw [map_add,map_add,p,q]
    | tmul s x =>
      rw [show s ⊗ₜ[R] x = s • ((1:S) ⊗ₜ[R] x) by rw [TensorProduct.smul_tmul', smul_eq_mul,mul_one],
        map_smul,map_smul]
      simp [signed_apply,he,← sq]
  ext x
  simp [LinearEquiv.conj_apply, h]


/-- Reading the supertrace from block diagonals (even a non-independent resolution).
A project-and-return through the j-th block uses outgoing degree i.
-/
theorem str_blocks [Module.Free R A] [Module.Finite R A] (hf : f.Linear R)
    {ι : Type*} [Fintype ι] {D : ι → DG}
    [∀ j, Module R (D j)] [∀ j, (D j).Linear R]
    [∀ j, Module.Free R (D j)] [∀ j, Module.Finite R (D j)]
    (p : ∀ j, A.Hom (D j) i) (s : ∀ j, (D j).Hom A (-i))
    (hp : ∀ j, (p j).Linear R) (hs : ∀ j, (s j).Linear R)
    (total : ∀ x, ∑ j, s j (p j x) = x)
    (t : ∀ j, (D j).Hom (D j)) (ht : ∀ j x, p j (f (s j x)) = t j x) :
    str R f = ∑ j, tw i (str R (t j)) := by
  have e : signed hf = ∑ j, (signed hf ∘ₗ (hs j).map) ∘ₗ (hp j).map := by
    ext x
    rw [LinearMap.sum_apply]
    change signed hf x = ∑ j, signed hf (s j (p j x))
    rw [← map_sum, total]
  rw [str_eq hf,e,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have ht' : (t j).Linear R := by
    intro r x
    rw [← ht,← ht,(hs j).map_smul,hf.map_smul,(hp j).map_smul,RingHom.id_apply]
  rw [LinearMap.trace_comp_comm',str_eq ht',← map_tw]
  congr 1
  ext x
  rw [tw_linear_apply]
  change p j (A.odd (f (s j x))) = tw i ((D j).odd (t j x))
  rw [← tw_eq_comm,← (p j).odd_apply,ht]

theorem str_entries (hf : f.Linear R) (h : A.Single i)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : A ≃ₗ[R] (ι → R)) :
    str R f = tw i (∑ j, e (f (e.symm (Pi.single j 1))) j) := by
  rw [str_single hf h, ← LinearMap.trace_conj' _ e,
    LinearMap.trace_eq_matrix_trace R (Pi.basisFun R ι)]
  apply congrArg (tw i)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,Pi.basisFun_apply,Pi.basisFun_repr]
  rfl

theorem str_perm (hf : f.Linear R) (h : A.Single 0)
    {ι : Type*} [Finite ι] (e : A ≃ₗ[R] (ι → R)) (p : ι → ι)
    (hp : Function.Bijective p) (he : ∀ x j, e (f x) (p j) = e x j) :
    str R f = (Nat.card {j // p j = j} : R) := by
  classical
  let := Fintype.ofFinite ι
  rw [str_entries hf h e]
  have hj (j : ι) : e (f (e.symm (Pi.single j 1))) j = if p j = j then 1 else 0 := by
    obtain ⟨j,rfl⟩ := hp.surjective j
    rw [he, LinearEquiv.apply_symm_apply, Pi.single_apply, hp.injective.eq_iff]
    simp [eq_comm]
  simp [hj,Nat.card_eq_fintype_card,Fintype.card_subtype]

section Exact

variable {C : DG} [Module R C] [C.Linear R] {j : ℤ}
    [Module.Free R B] [Module.Finite R B] [Module.Free R C] [Module.Finite R C]
    {g : B.Hom B} {h : C.Hom C}

omit [A.Linear R] in
private theorem flux (hg : g.Linear R) (hh : h.Linear R)
    {u : A.Hom B i} {v : B.Hom C j} (hu : u.Linear R) (hv : v.Linear R)
    {s : B →ₗ[R] A} {t : C →ₗ[R] B}
    (hs : ∀ x, u (s (u x)) = u x) (ht : ∀ x, v (t (v x)) = v x)
    (he : Function.Exact u v) (hv' : ∀ x, v (g x) = h (v x)) :
    str R g =
      LinearMap.trace R B (signed hg ∘ₗ hu.map ∘ₗ s) +
      tw j (LinearMap.trace R C (signed hh ∘ₗ hv.map ∘ₗ t)) := by
  let k := signed hg ∘ₗ (LinearMap.id - hu.map ∘ₗ s) ∘ₗ t
  have e : signed hg = (signed hg ∘ₗ hu.map ∘ₗ s) + k ∘ₗ hv.map := by
    ext x
    change signed hg x = signed hg (u (s x)) +
      signed hg (t (v x) - u (s (t (v x))))
    rw [← map_add]; congr 1
    obtain ⟨y,hy⟩ := (he (x - t (v x))).mp (by rw [map_sub,ht,sub_self])
    have := hs y
    rw [hy,map_sub,map_sub] at this
    rw [add_sub, add_comm (u _), add_sub_assoc, this, add_sub_cancel]
  rw [str_eq hg]
  conv_lhs => rw [e,map_add,LinearMap.trace_comp_comm' _ k]
  rw [← map_tw]
  congr 2
  ext x
  rw [tw_linear_apply]
  change v (B.odd (g (t x - u (s (t x))))) = tw j (C.odd (h (v (t x))))
  rw [← tw_eq_comm, ← v.odd_apply, hv', map_sub,
    (he _).mpr ⟨_,rfl⟩, sub_zero]

end Exact

end Ring

variable {R : Type} [Field R]

private theorem split {U V : Type} [AddCommGroup U] [AddCommGroup V]
    [Module R U] [Module R V] (u : U →ₗ[R] V) :
    ∃ s : V →ₗ[R] U, ∀ x, u (s (u x)) = u x := by
  obtain ⟨s,hs⟩ := u.rangeRestrict.exists_rightInverse_of_surjective (by simp)
  obtain ⟨t,rfl⟩ := s.exists_extend
  exact ⟨t, fun x => congrArg Subtype.val (DFunLike.congr_fun hs (u.rangeRestrict x))⟩

variable {A B C : DG}
  [Module R A] [A.Linear R] [Module R B] [B.Linear R] [Module R C] [C.Linear R]
  [Module.Finite R A] [Module.Finite R B] [Module.Finite R C]
  {f : A.Hom A} {g : B.Hom B} {h : C.Hom C}

theorem str_triangle (hf : f.Linear R) (hg : g.Linear R) (hh : h.Linear R)
    {u : A.Hom B} {v : B.Hom C} {w : C.Hom A 1}
    (hu : u.Linear R) (hv : v.Linear R) (hw : w.Linear R)
    (e₁ : Function.Exact u v) (e₂ : Function.Exact v w) (e₃ : Function.Exact w u)
    (s₁ : ∀ x, u (f x) = g (u x))
    (s₂ : ∀ x, v (g x) = h (v x))
    (s₃ : ∀ x, w (h x) = f (w x)) :
    str R g = str R f + str R h := by
  obtain ⟨p,hp⟩ := split hu.map
  obtain ⟨q,hq⟩ := split hv.map
  obtain ⟨r,hr⟩ := split hw.map
  rw [flux hg hh hu hv hp hq e₁ s₂, flux hh hf hv hw hq hr e₂ s₃,
    flux hf hg hw hu hr hp e₃ s₁]
  simp
  abel

end BSD.Weight

end OAI.NumberTheory.BirchSwinnertonDyer
