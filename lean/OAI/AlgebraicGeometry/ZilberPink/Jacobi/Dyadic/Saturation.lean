module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Dyadic.Parabolic
import OAI.NumberTheory.Transcendence.MumfordTate.JLift.LocalRep

/-!
# Saturation criterion

Find a positive power of 2 evaluating a cocharacter, such that the
resulting rational point is integral away from 2. Use the standard
compact-open adelic level and evaluate on an adelic unit.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Dyadic

open OAI.NumberTheory.Transcendence Groups Pink Matrix Modularity OAI.NumberTheory.Transcendence.MumfordTate.J ParabolicTest
open scoped Matrix.Norms.Elementwise OAI.NumberTheory.Transcendence.MatrixUltra

variable (G : QGrp) (p : Nat.Primes)

public abbrev localPoint : G.pts ℚ →* GL G.n ℚ_[p] :=
  (GeneralLinearGroup.map (algebraMap ℚ ℚ_[p])).comp (coordsLift _ _)

public lemma diag_eval (x) :
    GeneralLinearGroup.map (Af.eval p) (G.diag x).val = localPoint G p x :=
  Units.ext (Matrix.ext fun _ _ => DFunLike.congr_fun
    (Subsingleton.elim ((Af.eval p).comp (algebraMap ℚ Af)) (algebraMap ℚ ℚ_[p])) _)

public abbrev dy : Nat.Primes := ⟨2,Nat.prime_two⟩

public lemma local_dy (x) : localPoint G dy x = (rat G x).val := rfl

/-- Integral outside two (witnessed by patching). -/
@[expose] public def Away (x : G.pts ℚ) : Prop :=
  ∃ y ∈ glLevel G.n, ∀ p, p ≠ dy → GeneralLinearGroup.map (Af.eval p) y = localPoint G p x

public lemma away_int {x : G.pts ℚ} (h : x.val ∈ G.pts ℤ) : Away G x :=
  ⟨_,(G.rational.diagonal_mem_standardLevel x).mpr h,fun p _ => diag_eval G p x⟩

variable {G}

public lemma Away.conj {x y} (a : Away G x) (b : Away G y) : Away G (x * y * x⁻¹) := by
  obtain ⟨u,hu,eu⟩ := a
  obtain ⟨v,hv,ev⟩ := b
  exact ⟨_,mul_mem (mul_mem hu hv) (inv_mem hu),fun p hp => by
    rw [map_mul,map_mul,map_inv,eu p hp,ev p hp,map_mul,map_mul,map_inv]⟩

lemma bound {x} (h : x ∈ K G) (i j) : ‖entry G x i j‖ ≤ 1 := by
  have e := (Matrix.norm_le_iff (A := entry G x - 1) (by norm_num)).mp ((K_mem G).mp h) i j
  rw [Matrix.sub_apply] at e
  rw [← sub_add_cancel (entry G x i j) ((1 : Mat G) i j)]
  refine le_trans (IsUltrametricDist.norm_add_le_max _ _) ?_
  refine max_le (e.trans (by norm_num)) ?_
  rw [Matrix.one_apply]; split <;> simp

public lemma Away.int {x} (a : Away G x) (h : rat G x ∈ K G) : x.val ∈ G.pts ℤ := by
  apply (G.rational.diagonal_mem_standardLevel _).mp
  change (G.diag x).val ∈ glLevel G.n
  rw [mem_glLevel]
  intro i
  rw [Af.mem_O]
  intro p
  rw [← Af.eval_apply,← Function.comp_apply (f := Af.eval p), ← glEntries_map,diag_eval]
  by_cases eq : p = dy
  · subst p
    rw [local_dy]
    obtain ⟨b,i,j⟩ := i; cases b
    · exact bound h i j
    · exact bound (inv_mem h) i j
  obtain ⟨u,hu,eu⟩ := a
  rw [← eu p eq,glEntries_map,Function.comp_apply,Af.eval_apply]
  exact (Af.mem_O _).mp (mem_glLevel.mp hu _) p

abbrev unitTwo := (Ifd.unit (Ifd.single dy (GLq.πq dy)))⁻¹

abbrev adunit : ZHatˣ →* Afˣ := Units.map Af.incl.toMonoidHom

abbrev twin : ℚˣ := Units.mk0 2 (by norm_num)

lemma away_unit (h : p ≠ dy) :
    Units.map (Af.eval p).toMonoidHom (adunit unitTwo) = mult ℚ_[p] twin := by
  apply Units.ext
  change Af.eval p (Af.incl _) = (algebraMap _ _) _
  rw [Af.eval_apply,Af.incl_apply,Ifd.unit_prime_inv _ h]
  change (↑(↑(2 : ℕ) : ℤ_[p]) : ℚ_[p]) = (algebraMap ℚ _) 2
  simp

  exact map_ofNat (algebraMap ℤ_[p] ℚ_[p]) 2

variable {u : ℂˣ →* G}

public lemma ParabolicTest.exists_away (A : ParabolicTest u) :
    ∃ t : ℚˣ, 1 < t.val ∧ ‖(mult ℚ_[2] t).val‖ ≤ 1 ∧ Away G (A.point t) := by
  let S := (glLevel G.n).comap ((A.μ.base Af).hom.comp adunit)
  have := S.quotient_finite_of_isOpen (glLevel_isCO.2.preimage
    ((OAI.NumberTheory.Transcendence.MumfordTate.JLift.continuous_cochar _).comp Af.continuous_incl.units_map))
  have ht : 1 < twin.val := by norm_num [twin]
  have hn : 0 < S.index := Nat.card_pos
  refine ⟨twin ^ S.index,by simpa using one_lt_pow₀ ht hn.ne',?_,?_⟩
  · rw [map_pow,Units.val_pow_eq_pow_val,norm_pow]
    apply pow_le_one₀ (norm_nonneg _)
    change ‖(algebraMap ℚ ℚ_[2]) 2‖ ≤ 1
    rw [map_ofNat,show (2:ℚ_[2]) = 1+1 by ring]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (by simp)
  refine ⟨(A.μ.base Af).hom (adunit (unitTwo ^ S.index)), S.pow_index_mem _,fun p hp => ?_⟩
  have e : (A.μ.base Af).map (Af.eval p) = A.μ.base ℚ_[p] := by
    unfold Cochar.base
    rw [Cochar.map_map]
    exact congrArg (fun f => Cochar.map f A.μ) (Subsingleton.elim ..)
  rw [Cochar.map_hom,map_pow,map_pow,away_unit _ hp,e, ← map_pow (mult _)]
  exact (A.at_field _ _).symm

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Dyadic
