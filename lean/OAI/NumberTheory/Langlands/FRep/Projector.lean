module

public import OAI.NumberTheory.Langlands.FRep.Defs
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import OAI.NumberTheory.Langlands.FRepMatrix
import OAI.NumberTheory.Langlands.FRep.RootsMap
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.FRep.ScalarBasic
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# A rational simple eigenvalue gives descent

P8 projector criterion (`companions-projector`). Column argument.
A rational spectral projector (up to scalar) gives a rank-one
operator with rational traces after multiplying by group actions.
This is enough to show the orbit of the column has rational Gram
pairings against a separating family; thus an orbit basis gives
rational matrices.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {k L : Type} [Field k] [Field L] {G : Type*} [Group G]

/-- Has a model over k. -/
@[expose] public def Descends (X : FRep L G) (σ : k →+* L) : Prop :=
  ∃ Y : FRep k G, (Y.map σ).Iso X

namespace Descends

variable {X X' : FRep L G} {σ : k →+* L}

public theorem iso (h : X.Descends σ) (e : X.Iso X') : X'.Descends σ :=
  h.imp fun _ d => d.trans e

end Descends
end OAI.NumberTheory.Langlands.FRep

namespace OAI.NumberTheory.Langlands.FRep

open Module Function

variable {G : Type*} [Group G] {k L : Type} [Field k] [Field L]
  [Algebra k L] [IsGalois k L] [CharZero L]
  {X : FRep L G}

omit [CharZero L] in
private theorem orbit_basis (hX : X.Simple) {x : X} (hx : x ≠ 0) :
    ∃ (I : Type) (_ : Fintype I) (b : Basis I L X), ∀ i, ∃ g, X.ρ g x = b i := by
  let S : X.Subrep := {
    toSubmodule := Submodule.span L (Set.range (fun g => X.ρ g x))
    apply_mem_toSubmodule := by
      intro g
      let S := Submodule.span L (Set.range (fun g => X.ρ g x))
      change S ≤ S.comap (X.ρ g)
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨h, rfl⟩
      exact Submodule.subset_span ⟨g * h, by simp⟩ }
  have h : S = ⊤ := (X.simple_iff.mp hX).2 S |>.resolve_left fun h =>
    hx (by
      have : x ∈ S := Submodule.subset_span ⟨1, by simp⟩
      simpa [h] using this)
  obtain ⟨s, hsub, hspan, hli⟩ := exists_linearIndependent L (Set.range (fun g => X.ρ g x))
  have := hli.finite
  refine ⟨s, Fintype.ofFinite _, Basis.mk hli ?_, ?_⟩
  · rw [Subtype.range_val, hspan]
    change _ ≤ S.toSubmodule
    rw [h]
    exact le_rfl
  intro i
  simp only [Basis.coe_mk]
  exact hsub i.property

omit [CharZero L] in
/-- Only need a rational nonzero matrix coefficient. -/
private theorem column (hX : X.Simple) {x : X} (l : X →ₗ[L] L) (hn : l x ≠ 0)
    (rat : ∀ (σ : Gal(L/k)) (g), σ (l (X.ρ g x)) = l (X.ρ g x)) :
    X.Descends (algebraMap k L) := by
  classical
  have sep (y z : X) (h : ∀ g, l (X.ρ g y) = l (X.ρ g z)) : y = z := by
    by_contra e
    obtain ⟨I, _, b, hb⟩ := orbit_basis hX (sub_ne_zero.mpr e)
    have : l = 0 :=
      b.ext fun i => by obtain ⟨_, hi⟩ := hb i; simp [← hi, h]
    simp [this] at hn
  obtain ⟨I, _, b, hb⟩ := orbit_basis hX (x := x) (by rintro rfl; simp at hn)
  -- Matrix entries solve a rational linear system (test vector identities by
  -- `sep`); hence are rational by uniqueness, using Galois symmetry.
  unfold Descends
  refine X.exists_map_iso_of_toMatrix b _ fun g i j =>
    (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ => ?_
  have fixed (a r) : σ (l (X.ρ a (b r))) = l (X.ρ a (b r)) := by
    obtain ⟨u, hu⟩ := hb r; rw [← hu]; simpa using rat σ (a * u)
  let y := X.ρ g (b j)
  have eq : ∑ r, σ (b.repr y r) • b r = y := by
    apply sep
    intro a
    have h := congrArg (fun z => σ (l (X.ρ a z))) (b.sum_repr y)
    have rhs : σ (l (X.ρ a y)) = l (X.ρ a y) := by simpa using fixed (a * g) j
    simpa only [map_sum, map_smul, smul_eq_mul, map_mul, fixed, rhs] using h
  rw [toMatrix_apply, LinearMap.toMatrix_apply]
  simpa [Finsupp.single_apply] using congrArg (fun z => b.repr z i) eq

open _root_.Polynomial

/-- The projector criterion. A simple root in the smaller field for
one element suffices, when traces are rational. -/
public theorem Simple.descends_of_simple_root
    (hX : X.Simple)
    (tr : ∀ g, X.char g ∈ Set.range (algebraMap k L))
    {g : G} {a : L} (ha : a ∈ Set.range (algebraMap k L))
    (h : (X.charpoly g).rootMultiplicity a = 1) :
    X.Descends (algebraMap k L) := by
  let S := End.eigenspace (X.ρ g) a
  have hp := Polynomial.rootMultiplicity_pos ((X.ρ g).charpoly_monic.ne_zero) (x := a)
  have hn : S ≠ ⊥ := End.hasEigenvalue_iff.mp <|
    (End.hasEigenvalue_iff_isRoot_charpoly ..).mpr (hp.mp (show 0 < _ by
      change 0 < (X.charpoly g).rootMultiplicity a; omega))
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hn
  have hs : finrank L S = 1 :=
    le_antisymm ((LinearMap.finrank_eigenspace_le _ _).trans_eq h) finrank_pos
  obtain ⟨q, eq, nn⟩ :=
    exists_eq_pow_rootMultiplicity_mul_and_not_dvd (X.charpoly g)
      (X.ρ g).charpoly_monic.ne_zero a
  rw [h, pow_one] at eq
  rw [dvd_iff_isRoot] at nn
  -- `e` has image the line S.
  let e := aeval (X.ρ g) q
  have mem (y) : e y ∈ S := by
    have z : aeval (X.ρ g) (X.charpoly g) = 0 := LinearMap.aeval_self_charpoly _
    rw [eq, map_mul, map_sub, aeval_X, aeval_C] at z
    exact End.mem_eigenspace_iff.mpr (sub_eq_zero.mp (LinearMap.congr_fun z y))
  let b : S ≃ₗ[L] L := LinearEquiv.ofFinrankEq _ _ (by simpa)
  let x := b.symm 1
  let l := b.toLinearMap.comp (e.codRestrict S mem)
  have el (y) : e y = l y • (x : X) := by
    change (⟨e y, mem y⟩ : S).val = ((l y) • x).val
    congr 1
    apply b.injective
    rw [map_smul]
    simp [x]
    rfl
  refine column hX (x := (x : X)) l ?_ ?_
  · have hx : e x = q.eval a • (x : X) :=
      End.aeval_apply_of_mem_apply_eq_smul (End.mem_eigenspace_iff.mp x.property)
    have ne : (x : X) ≠ 0 := by
      intro he; have : x = 0 := Subtype.ext he
      simp [x] at this
    rw [el, smul_left_inj ne] at hx
    rwa [hx]
  · intro σ h
    have theta : LinearMap.trace L _ (e * X.ρ h) = l (X.ρ h x) := by
      have z : e * X.ρ h = (l.comp (X.ρ h)).smulRight (x : X) :=
        LinearMap.ext (fun _ => el _)
      rw [z, LinearMap.trace_smulRight]
      rfl
    rw [← theta]
    have ht (u) : σ (X.char u) = X.char u :=
      (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mp (tr u) σ
    have poly_fixed : (X.charpoly g).map σ.toRingHom = X.charpoly g := by
      rw [← charpoly_map]
      exact congrFun (charpoly_eq_of_char_eq (funext fun u => by rw [char_map]; exact ht u)) _
    have ha' : σ.toRingHom a = a :=
      (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mp ha σ
    rw [eq, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, ha'] at poly_fixed
    have fixed (i) : σ (q.coeff i) = q.coeff i := by
      change σ.toRingHom _ = _
      rw [← coeff_map, mul_left_cancel₀ (X_sub_C_ne_zero a) poly_fixed]
    unfold e
    simp only [aeval_eq_sum_range, Finset.sum_mul, map_sum, smul_mul_assoc, map_smul,
      ← map_pow, ← map_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    change σ (_ * X.char (g ^ i * h)) = _ * _
    rw [map_mul, fixed, ht]
    rfl

end OAI.NumberTheory.Langlands.FRep
