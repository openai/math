module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Restricted
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.TanBasis
import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Integrator
import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.DlogAdd
import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.DerScale

/-!
# Formula for p-th-power action

We show that in Lie coordinates, the action transporting logarithmic
derivatives from D to D^p is the sum of restricted power and the (p−1)-fold
iterate of D on coordinates.

First we prove a scaling rule for pAction via the scaling rule for p-th powers
of derivations. As a consequence we know the formula on all unit multiples
of basis elements. Locally these span additively, which suffices.
-/

public section

namespace OAI.NumberTheory.Transcendence.AGp
open _root_.AlgebraicGeometry

variable {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime] (hp : (p : R) = 0)
  {D E : Derivation ℤ R R}

section
variable {S : Scheme.{0}} {G : AGp S} {s : S.pt R}

private lemma pAction_scale_dlog (a : R) (h : D.Fixed s) (k : E.Fixed s)
    (eq : E = a • D) (x : G.pt s) :
    G.pAction p hp s E k (a • G.dlogD s D h x) =
      a^p • G.pAction p hp s D h (G.dlogD s D h x) +
      (E^[p-1] a) • G.dlogD s D h x := by
  have formula : E.frobIter p hp = a^p • D.frobIter p hp + (E^[p-1] a) • D := by
    refine Derivation.ext (E.iterate_prime_scale hp (.id _) D (a := a) ?_)
    intro; rw [eq]; rfl
  have ha := k.frobIter p hp
  rw [formula] at ha
  rw [← dlogD_smul, dlogD_congr (h' := k) eq.symm, pAction_dlogD, pAction_dlogD,
      dlogD_congr (h' := ha) formula, ← dlogD_smul, ← dlogD_smul]
  exact dlogD_add ..

lemma pAction_scaling (a : R) (h : D.Fixed s) (k : E.Fixed s)
    (eq : E = a • D) (v : G.Tan s) :
    G.pAction p hp s E k (a • v) =
      a^p • G.pAction p hp s D h v + (E^[p-1] a) • v := by
  obtain ⟨A, _, i, r, D', c, x, ri, hx⟩ := OAI.AlgebraicGeometry.FunctionFieldBSD.Syn.integrate p hp h v
  let E' := i a • D'
  have d (z : R) : E' (i z) = i (E z) := by simp [E', c, eq]
  have dn : i (E^[p-1] a) = E'^[p-1] (i a) :=
    Function.Semiconj.iterate_right (fun z => (d z).symm) _ _
  have ha : (p : A) = 0 := by rw [← map_natCast i, hp, map_zero]
  apply tanMap_inj_of_split rfl ri
  rw [← pAction_map hp k ha (k.map i d) i rfl d,
      map_add, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ,
      ← pAction_map hp h ha (h.map i c) i rfl c, ← hx, map_pow, dn]
  exact pAction_scale_dlog ha _ _ _ rfl _

end

variable {k ι : Type} [CommRing k] {G : AGp (Sp k)} {s : k →+* R}

namespace TanBasis

variable [Finite ι] (b : G.TanBasis ι) (h : D.Fixed (Sp.pt s))

private lemma pAction_basis (i : ι) :
    G.pAction p hp _ D h (b.basis s i) = G.rpower p hp _ (b.basis s i) := by
  let f := s.range.subtype
  let s₀ := s.rangeRestrict
  have c : (p : s.range) = 0 := Subtype.ext (by simp [hp])
  have e : (Sp.pt s₀).map f = Sp.pt s := by rw [Sp.pt_map]; rfl
  rw [← b.tanMap_basis f e, rpower_map c]
  refine pAction_map c (Derivation.fixed_zero _) hp h f e ?_ _
  rintro ⟨_,x,rfl⟩
  exact ((Derivation.fixed_sp _).mp h x).trans (map_zero f).symm

private lemma pAction_basis_unit (i : ι) (a : R) (u : IsUnit a) :
    G.pAction p hp _ D h (a • b.basis s i) =
      G.rpower p hp _ (a • b.basis s i) + (D^[p-1] a) • b.basis s i := by
  obtain ⟨a,rfl⟩ := u
  rw [pAction_scaling hp _ (h.smul (a⁻¹ : Rˣ)) h
        (by rw [smul_smul, Units.mul_inv, one_smul]),
      pAction_basis, rpower_smul]

private lemma pAction_basis_local [IsLocalRing R] (i : ι) (a : R) :
    G.pAction p hp _ D h (a • b.basis s i) =
      G.rpower p hp _ (a • b.basis s i) + (D^[p-1] a) • b.basis s i := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self a with u | u
  · exact pAction_basis_unit hp b h i a u
  rw [← sub_sub_cancel (1 : R) a, sub_smul, map_sub, map_sub,
      pAction_basis_unit hp b h i _ isUnit_one, pAction_basis_unit hp b h i _ u,
      add_sub_add_comm, ← sub_smul (D^[p-1] 1) _, iterate_map_sub D _ _ (1 - a)]

private lemma pAction_smul_basis (i : ι) (a : R) :
    G.pAction p hp _ D h (a • b.basis s i) =
      G.rpower p hp _ (a • b.basis s i) + (D^[p-1] a) • b.basis s i := by
  apply Tan.ext_loc
  intro A _ _ _ M _
  let f := algebraMap R A
  have e := Sp.pt_map s f
  suffices G.tanMap f e (G.pAction p hp _ D h (a • b.basis s i)) =
      G.tanMap f e (G.rpower p hp _ (a • b.basis s i) + (D^[p-1] a) • b.basis s i) by
    generalize Sp.pt (f.comp s) = u at *
    subst u; exact this
  obtain ⟨E,c⟩ := D.exists_extension_localization A M
  have k := h.map f c
  rw [e] at k
  have hA : (p : A) = 0 := by rw [← map_natCast f, hp, map_zero]
  have ce : f (D^[p-1] a) = E^[p-1] (f a) :=
    Function.Semiconj.iterate_right (fun x => (c x).symm) _ _
  rw [← pAction_map hp h hA k f e c, map_add, ← rpower_map hp hA,
      LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, ce,
      b.tanMap_basis, pAction_basis_local]

lemma pAction_formula (v : G.Tan (Sp.pt s)) :
    b.coord s (G.pAction p hp _ D h v) =
      b.coord s (G.rpower p hp _ v) + D^[p-1] ∘ b.coord s v := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨y,rfl⟩ := (b.coord s).symm.surjective v
  rw [LinearEquiv.apply_symm_apply, ← (b.coord s).apply_symm_apply (D^[p-1] ∘ y),
      ← map_add, coord_symm_eq_sum, coord_symm_eq_sum, map_sum, map_sum (G.rpower ..)]
  simp only [pAction_smul_basis, Finset.sum_add_distrib, Function.comp_apply]

lemma dlogD_formula (x : G.pt (Sp.pt s)) :
    b.coord s (G.dlogD _ _ (h.frobIter p hp) x) =
      b.coord s (G.rpower p hp _ (G.dlogD _ _ h x)) +
        D^[p-1] ∘ b.coord s (G.dlogD _ _ h x) := by
  rw [← pAction_dlogD, pAction_formula]

end TanBasis
end OAI.NumberTheory.Transcendence.AGp
