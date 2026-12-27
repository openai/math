module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV.Tone

import OAI.NumberTheory.BirchSwinnertonDyer.Reverse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AVEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FinitePoints
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Proper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Completions
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Neron
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Good
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Basic
import Mathlib.FieldTheory.Finite.Extension

/-! # Point counts -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

section
/-!
## Counting special-fibre points

Neutral component, over residue-field extensions.
Use the finite-field calculation for a smooth connected group
and for its base change to the extended field. Arithmetic
Frobenius becomes a power, thus also geometric Frobenius, so
normalized counts use the powers of the eigenvalues.
Finally apply the specialization comparison to write the formula
in terms of Euler factors.
-/

open Polynomial BSDSpec.Abelian

namespace BSD.Common

section

variable {k l : Type} [Field k] [Field l] [Finite k] [Finite l]

lemma ffArith_pow_apply (n : ℕ) (x : AlgebraicClosure k) :
    (ffArith k ^ n) x = x ^ (Nat.card k ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ffArith_apply, ih, pow_succ, pow_mul]

variable [Algebra k l] {j : ℕ}

lemma restrict_ffArith (i : AlgebraicClosure k →ₐ[k] AlgebraicClosure l)
    (h : Nat.card l = Nat.card k ^ j) :
    GalAbs.restrict i (ffArith l) = ffArith k ^ j := by
  ext x
  apply i.injective
  change i (((GalAbs.restrict i) (ffArith l)) x) = i ((ffArith k ^ j) x)
  rw [GalAbs.restrict_apply, ffArith_apply, h, ffArith_pow_apply, map_pow]

namespace GS

variable (G : GS k) [G.IsSmooth] [G.FiniteType]

lemma charpoly_bc (p : Nat.Primes) [NeZero (p.val : k)] [NeZero (p.val : l)]
    (h : Nat.card l = Nat.card k ^ j) :
    ((G.bc (algebraMap k l)).ffGeo p).charpoly = (G.ffGeo p ^ j).charpoly := by
  let i : AlgebraicClosure k →ₐ[k] AlgebraicClosure l := IsAlgClosed.lift
  apply transfer_charpoly (G.resVp p i).toLinearEquiv
  rw [ffGeo, ← map_pow, inv_pow, ← restrict_ffArith i h, ← map_inv]
  exact (G.resVp p i).comm _

variable {G} {P Q : ℚ[X]} {d e : ℕ}

lemma FiniteFactor.bc_roots (hp : G.FiniteFactor P d)
    (hq : (G.bc (algebraMap k l)).FiniteFactor Q e) (h : Nat.card l = Nat.card k ^ j) :
    (Q.map (algebraMap ℚ ℂ)).roots = (P.map (algebraMap ℚ ℂ)).roots.map (· ^ j) := by
  obtain ⟨p, _⟩ := exists_aux_prime k
  let := padicComplex p
  have := NeZero.of_faithfulSMul k l p.val
  rw [IsScalarTower.algebraMap_eq ℚ ℚ_[p] ℂ, ← Polynomial.map_map, ← Polynomial.map_map,
    ← hp.charpoly p, ← hq.charpoly p, charpoly_bc G p h,
    ← LinearMap.charpoly_baseChange, ← LinearMap.charpoly_baseChange, LinearMap.baseChange_pow,
    roots_charpoly_pow]

lemma FiniteFactor.prod_one (hp : G.FiniteFactor P d) :
    (Nat.card (G.pts k) : ℂ) / (Nat.card k : ℂ) ^ G.dim =
      ((P.map (algebraMap ℚ ℂ)).roots.map (1 - ·)).prod := by
  have a := congrArg (algebraMap ℚ ℂ) hp.count
  rw [← eval₂_at_apply, ← Polynomial.eval_map, map_div₀, map_pow, map_one, map_natCast,
    map_natCast, (IsAlgClosed.splits _).eval_eq_prod_roots, (hp.monic.map _).leadingCoeff,
    one_mul] at a
  exact a.symm

lemma FiniteFactor.bc_count [G.GeomConnected] (hp : G.FiniteFactor P d)
    (h : Nat.card l = Nat.card k ^ j) :
    (Nat.card (G.pts l) : ℂ) / (Nat.card k : ℂ) ^ (j * G.dim) =
      ((P.map (algebraMap ℚ ℂ)).roots.map fun a : ℂ => 1 - a ^ j).prod := by
  obtain ⟨Q, e, hq, -⟩ := (G.bc (algebraMap k l)).exists_finiteFactor
  have t := hq.prod_one
  rw [dim_bc, h, Nat.cast_pow, ← pow_mul, hp.bc_roots hq h, Multiset.map_map] at t
  exact t

end GS
end

section

open AV GS

variable {K : Type} [Field K] [NumberField K] [Places K] (A : AV K) (v : FPlace K)

theorem AV.census {l : Type} [Field l] [Algebra (LocalRes v.Completion) l] {j : ℕ}
    (h : Nat.card l = q v.toPrime ^ j) :
    0 < Nat.card ((A.locAV v).special.neutral.pts l) ∧
      (Nat.card ((A.locAV v).special.neutral.pts l) : ℂ) /
        (q v.toPrime : ℂ) ^ (j * A.spec.dim) =
      ((A.spec.euler v.toPrime).reverse.roots.map fun a : ℂ =>
        1 - (a / q v.toPrime) ^ j).prod := by
  rw [show q v.toPrime = v.q from v.q_eq.symm] at h ⊢
  have : Finite l := (Nat.card_pos_iff.mp (h.symm ▸ pow_pos v.q_pos j)).2
  constructor
  · exact Nat.card_pos
  obtain ⟨P, d, hp, -⟩ := (A.locAV v).special.neutral.exists_finiteFactor
  have e := AVEulerImpl.of_factor A v (fun p _ => (A.locAV v).neutralRealization p) hp
  rw [← v.card_localRes] at h
  have eq := hp.bc_count h
  rw [v.card_localRes, dim_special_neutral, AVEulerImpl.dim_loc] at eq
  rw [A.spec_dim, eq, A.spec_euler_roots, e.euler, Multiset.map_map]
  have hz : (v.q : ℂ) ≠ 0 := by exact_mod_cast v.q_pos.ne'
  simp only [Function.comp_def, mul_div_cancel_left₀ _ hz]

end
end BSD.Common

end

section
/-!
## Neutral population

Compare neutral point counts to those on `GS.neutral`;
and count with any good reduction model.
-/

open CategoryTheory AlgebraicGeometry BSD BSD.Common IsLocalRing

namespace BSDSpec.Abelian.Population

section

variable {k : Type} [Field k] {X : GS k} (m : X.spec.Model)
  (G : GS k) [G.IsSmooth] [G.FiniteType] (e : X ≅ G)
  (l : Type) [Field l] [Algebra k l]

local notation "a" => algebraMap k l

/-- Like `Components.neutral_iff`, here over any field extension. -/
lemma mem_iff (x : X.spec.pts l) :
    x ∈ m.neutralPoints l ↔ e.hom.app a x ∈ (G.neutralι.app a).range := by
  let s := Points.modelEquiv X.spec m
  let i : X.space ≅ G.space := (GS.forgetSpace k).mapIso e
  let u : m.obj.left ≃ₜ G.scheme.left :=
    Scheme.homeoOfIso ((Over.forget _).mapIso (Sch.modelMapIso s G.model i))
  let f (y : X.spec.pts l) := (m.equiv _ y).left (closedPoint _)
  change f x ∈ connectedComponent (f 0) ↔ _
  have hu (y : X.spec.pts l) :
      u (f y) = G.space.support (e.hom.app a y) := by
    have h := congrArg (·.left) (Sch.modelHom_app s G.model i.hom a y)
    exact congr($(h) (closedPoint l))
  have hu0 := hu 0
  rw [map_zero, G.support_zero] at hu0
  rw [G.isNeutral.range_app, G.originComp_contains, ← hu, ← hu0]
  refine ⟨fun h => u.continuous.mapsTo_connectedComponent _ h, fun h => ?_⟩
  simpa using u.symm.continuous.mapsTo_connectedComponent _ h

lemma compare (e : X ≅ G) :
    Nat.card (m.neutralPoints l) = Nat.card (G.neutral.pts l) := by
  let i : m.neutralPoints l ≃ Set.range (G.neutralι.app a) :=
    (GS.isoPt e a).toEquiv.subtypeEquiv (mem_iff m G e l)
  exact Nat.card_congr (i.trans (Equiv.ofInjective _ (G.neutralι_injective _)).symm)

end

variable {F : Type} [NontriviallyNormedField F] [LocalFld F] (A : AV F)

theorem neutral (N : Neron (LocalInt F) A.spec) (m : N.special.Model)
    (l : Type) [Field l] [Algebra (ResidueField (LocalInt F)) l] :
    Nat.card (m.neutralPoints l) = Nat.card (A.special.neutral.pts l) :=
  compare (X := (N.usual A.toGS).scheme.bc _) m A.special l
    ((GS.baseChange (residue _)).mapIso (Neron.compare A N))

theorem good (X : Points (LocalInt F)) (m : X.Model)
    (hs : Smooth m.obj.hom) (hp : IsProper m.obj.hom)
    (hav : (X.bc (residue _)).IsAV)
    (η : (X.bc (algebraMap _ F)).Hom A.spec)
    (hη : ∀ {S : Type} [CommRing S] (f : F →+* S), Function.Bijective (η.app f))
    (l : Type) [Field l] [Algebra (LocalRes F) l] :
    ∃ (N : Neron (LocalInt F) A.spec) (n : N.special.Model),
      Nat.card ((X.bc (residue _)).pts l) = Nat.card (n.neutralPoints l) := by
  let G := X.gs ⟨m⟩
  let M : GroupModel (LocalInt F) A.toGS := ⟨G, Points.homEquiv _ _ η⟩
  have : M.scheme.IsSmooth := ⟨X.modelEquiv m, hs⟩
  have : M.scheme.FiniteType := ⟨X.modelEquiv m,
    inferInstanceAs (LocallyOfFiniteType m.obj.hom),
    inferInstanceAs (QuasiCompact m.obj.hom)⟩
  have : IsProper M.scheme.scheme.hom :=
    (Sch.prop_model_iff (@IsProper) (X.modelEquiv m) G.model).mp hp
  have : IsIso M.generic := (GS.isIso_iff_app _).mpr hη
  let S := G.bc (residue _)
  have : S.IsAV := hav.av.isAV
  let n := S.spec.modelEquiv.symm S.model
  refine ⟨Neron.ofModel M M.isNeron_of_proper, n, ?_⟩
  refine Eq.trans ?_ (compare n S l (.refl _)).symm
  exact (Nat.card_congr (GS.isoPt (asIso S.neutralι) _).toEquiv).symm

end BSDSpec.Abelian.Population

end

/-!
## Assembly

Given any choices in the count specification we can run the calculation
with the given completion as part of a global system. The factor
formula then also gives choice-independence.
-/

namespace BSDSpec.Abelian.CountingImpl

open BSD BSD.Common IsLocalRing Filter

variable {K : Type} [Field K] [NumberField K]

variable (v : FinitePrime K)

lemma include_in_system (L : FiniteLocal v) : ∃ C : Completions K, C.finite v = L := by
  classical
  obtain ⟨C⟩ := Completions.nonempty K
  exact ⟨{ C with finite := Function.update C.finite v L }, Function.update_self v L C.finite⟩

lemma q_pos : 0 < q v := by
  obtain ⟨C⟩ := Completions.nonempty K
  let := C.places
  exact FPlace.q_pos (K := K) v

lemma residueCard (L : FiniteLocal v) :
    Nat.card (ResidueField (integers L.F)) = q v := by
  obtain ⟨C, rfl⟩ := include_in_system v L
  let := C.places
  exact FPlace.card_localRes (K := K) v

lemma extension (L : FiniteLocal v) {j : ℕ} (hj : 0 < j) :
    ∃ (k : Type) (_ : Field k) (_ : Algebra (ResidueField (integers L.F)) k),
      Nat.card k = q v ^ j := by
  obtain ⟨C, rfl⟩ := include_in_system v L
  let := C.places
  let w : FPlace K := v
  have := w.charP_localRes
  have : NeZero j := ⟨hj.ne'⟩
  let k := LocalRes w.Completion
  change ∃ (l : Type) (_ : Field l) (_ : Algebra k l), _
  refine ⟨FiniteField.Extension k w.p j, inferInstance, inferInstance, ?_⟩
  rw [FiniteField.natCard_extension, show Nat.card k = q v from w.card_localRes]

variable {A : Points K}

lemma exists_count (h : A.IsAV) {j : ℕ} (hj : 0 < j) : A.HasCount v j (A.count v j) := by
  obtain ⟨C⟩ := Completions.nonempty K
  obtain ⟨k, _, _, hk⟩ := extension v (C.finite v) hj
  let X := h.av.bc (algebraMap K (C.finite v).F)
  exact Classical.epsilon_spec (p := A.HasCount v j)
    ⟨_, C.finite v, Neron.canonical X, Neron.canonical_special X,
      k, inferInstance, inferInstance, hk, rfl⟩

lemma value (h : A.IsAV) {j n : ℕ} (hn : A.HasCount v j n) :
    0 < n ∧
      (n : ℂ) / (q v : ℂ) ^ (j * A.dim) =
        ((A.euler v).reverse.roots.map fun a : ℂ => 1 - (a / q v) ^ j).prod := by
  obtain ⟨L, N, m, k, _, alg, hk, hn⟩ := hn
  obtain ⟨C, rfl⟩ := include_in_system v L
  let := C.places
  let : Algebra (LocalRes (C.finite v).F) k := alg
  rw [hn.trans (Population.neutral (h.av.bc (algebraMap K (C.finite v).F)) N m k)]
  exact h.av.census (v : FPlace K) (l := k) hk

lemma count_eq (h : A.IsAV) {j : ℕ} (hj : 0 < j) (n : ℕ) :
    A.HasCount v j n ↔ n = A.count v j := by
  constructor
  · intro hn
    have nz : (q v : ℂ) ≠ 0 := by exact_mod_cast (q_pos v).ne'
    exact_mod_cast (div_left_inj' (pow_ne_zero _ nz)).mp
      ((value v h hn).2.trans (value v h (exists_count v h hj)).2.symm)
  · rintro rfl
    exact exists_count v h hj

public theorem counted (h : A.IsAV) : A.Counted where
  shape := h.shape
  residueCard := residueCard
  extension := extension
  count_eq v := count_eq v h
  count_pos v _ hj := (value v h (exists_count v h hj)).1
  formula v _ hj := by
    unfold Points.normalized
    push_cast
    exact (value v h (exists_count v h hj)).2
  good := by
    obtain ⟨C⟩ := Completions.nonempty K
    let := C.places
    exact h.av.eventually_goodAt.mono fun v => (good_spec h.av v).mpr
  goodCount v L X m hs hp hav η hη _ hj k _ alg hk := by
    let : Algebra (LocalRes L.F) k := alg
    obtain ⟨N, n, e⟩ := Population.good (h.av.bc (algebraMap K L.F)) X m hs hp hav η hη k
    exact ((count_eq v h hj _).mp ⟨L, N, n, k, inferInstance, inferInstance, hk, e⟩).symm

public theorem normalized_pos (h : A.IsAV) (v) {j : ℕ} (hj : 0 < j) :
    0 < A.normalized v j := by
  have := (counted h).count_pos v hj
  have := q_pos v
  unfold Points.normalized
  positivity

public theorem normalized_one (h : A.IsAV) (v) :
    (A.normalized v 1 : ℂ) = (A.euler v).eval (1 / (q v : ℂ)) := by
  rw [(counted h).formula v Nat.one_pos, BSD.Sonar.eval_reciprocalRoots (h.shape.coeff v)]
  simp only [pow_one, div_eq_mul_inv, one_mul, Sonar.reciprocalRoots]

end BSDSpec.Abelian.CountingImpl

namespace BSD.Common.AV

open BSDSpec.Abelian

public theorem spec_count {K : Type} [Field K] [NumberField K] [Places K]
    (A : AV K) (v : FPlace K)
    {j : ℕ} (hj : 0 < j) (l : Type) [Field l] [Algebra (LocalRes v.Completion) l]
    (h : Nat.card l = v.q ^ j) :
    A.spec.count v.toPrime j = Nat.card ((A.locAV v).special.neutral.pts l) := by
  rw [show v.q = q v.toPrime from v.q_eq] at h
  have val := CountingImpl.value v.toPrime A.spec_isAV
    (CountingImpl.exists_count _ A.spec_isAV hj)
  have hz : (q v.toPrime : ℂ) ≠ 0 := by exact_mod_cast (CountingImpl.q_pos v.toPrime).ne'
  exact_mod_cast (div_left_inj' (pow_ne_zero _ hz)).mp
    (val.2.trans (A.census v h).2.symm)

end BSD.Common.AV

end OAI.NumberTheory.BirchSwinnertonDyer
