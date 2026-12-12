module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.PrincipalOpen
import OAI.NumberTheory.Transcendence.Curves.Patching

/-!
# Shrinking principal opens

 Sol detection by Curves.Patching.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Plain

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {E : IntermediateField ℚ ℂ} {ι : Type}
  [FiniteDimensional ℚ E] [Finite ι]

variable {P Q R : Plain E ι}

/-- `Q.Shrinks P` if Q lies in P. -/
def Shrinks (Q P : Plain E ι) : Prop := Q.good ⊆ P.good

theorem liftHom_coord (P : Plain E ι) {S : Hall} {le : E ≤ S.E} {x : ι → S.A} (h : P.Defined S le x)
    (s : S.Pt) (i : ι) :
    P.coord ((P.liftHom S le x h).pt s) i = s (x i) := by
  change s ((P.liftHom _ _ _ _).ψ _) = _
  rw [liftHom_X]

omit [FiniteDimensional ℚ E] [Finite ι] in
theorem injective_alg (P : Plain E ι) : Function.Injective P.alg :=
  IsLocalization.injective _ (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero P.ne))

namespace Shrinks

omit [FiniteDimensional ℚ E] [Finite ι] in
theorem refl : P.Shrinks P := Set.Subset.rfl

omit [FiniteDimensional ℚ E] [Finite ι] in
theorem trans (a : R.Shrinks Q) (b : Q.Shrinks P) : R.Shrinks P := Set.Subset.trans a b

def incl (a : Q.Shrinks P) : Hom Q.H P.H :=
  P.liftHom _ le_rfl Q.X ((P.defined_iff ..).mpr fun s => a (Q.good_coord s))

theorem incl_X (a : Q.Shrinks P) (i : ι) : a.incl.ψ (P.X i) = Q.X i := by
  unfold incl
  rw [liftHom_X]

theorem incl_coord (a : Q.Shrinks P) (s : Q.H.Pt) : P.coord (a.incl.pt s) = Q.coord s :=
  funext fun _ => congrArg s (a.incl_X _)

theorem incl_alg (a : Q.Shrinks P) (p : MvPolynomial ι E) :
    a.incl.ψ (P.alg p) = Q.alg p := by
  refine Sol.eq_of_forall (algebraMap E ℂ) (fun s => ?_)
  change a.incl.pt s _ = s _
  rw [P.apply_alg, Q.apply_alg, incl_coord]

theorem incl_injective (a : Q.Shrinks P) : Function.Injective a.incl.ψ := by
  refine (injective_iff_map_eq_zero _).mpr (fun x hx => ?_)
  obtain ⟨⟨p,_,n,rfl⟩,hp⟩ := IsLocalization.surj (Submonoid.powers P.poly) x
  change x * P.alg (P.poly ^ n) = P.alg p at hp
  have hz : p = 0 := Q.injective_alg (by rw [← a.incl_alg, ← hp, map_mul, hx, zero_mul, map_zero])
  rw [hz, map_zero, map_pow] at hp
  exact (mul_eq_zero.mp hp).resolve_right (P.unit.pow _).ne_zero

theorem incl_trans (a : R.Shrinks Q) (b : Q.Shrinks P) :
    (a.trans b).incl = b.incl.comp a.incl :=
  P.ext_hom _ (fun _ => by rw [Hom.comp_ψ, RingHom.comp_apply, incl_X, incl_X, incl_X])

end Shrinks

omit [FiniteDimensional ℚ E] [Finite ι] in
theorem exists_meet (P Q : Plain E ι) :
    ∃ R : Plain E ι, R.good = P.good ∩ Q.good := by
  exact ⟨⟨P.poly * Q.poly,mul_ne_zero P.ne Q.ne⟩, Set.ext (fun x => by
    change MvPolynomial.aeval x (_ * _) ≠ 0 ↔ _
    rw [map_mul, mul_ne_zero_iff]; rfl)⟩

omit [FiniteDimensional ℚ E] [Finite ι] in
theorem directed (P Q : Plain E ι) :
    ∃ R : Plain E ι, R.Shrinks P ∧ R.Shrinks Q := by
  obtain ⟨R,e⟩ := P.exists_meet Q
  refine ⟨R, ?_⟩
  rw [Shrinks, Shrinks, e]
  exact ⟨Set.inter_subset_left, Set.inter_subset_right⟩

theorem exists_cut {d : P.A} (h : d ≠ 0) :
    ∃ Q : Plain E ι, Q.Shrinks P ∧ ∀ s : P.H.Pt, P.coord s ∈ Q.good ↔ s d ≠ 0 := by
  obtain ⟨⟨p,_,n,rfl⟩,hp⟩ := IsLocalization.surj (Submonoid.powers P.poly) d
  change d * P.alg (P.poly ^ n) = P.alg p at hp
  rw [map_pow] at hp
  have pn : p ≠ 0 := fun z =>
    mul_ne_zero h (P.unit.pow _).ne_zero (by rw [hp,z,map_zero])
  obtain ⟨Q,e⟩ := P.exists_meet ⟨p,pn⟩
  refine ⟨Q, ?_⟩
  rw [Shrinks, e]
  refine ⟨Set.inter_subset_left,fun s => ?_⟩
  rw [Set.mem_inter_iff, and_iff_right (P.good_coord s)]
  change MvPolynomial.aeval (P.coord s) p ≠ 0 ↔ _
  rw [← P.apply_alg, ← hp, map_mul, mul_ne_zero_iff]
  exact and_iff_left (((P.unit.pow _).map s.toRingHom).ne_zero)

theorem exists_unit {d : P.A} (h : d ≠ 0) :
    ∃ Q : Plain E ι, ∃ a : Q.Shrinks P, IsUnit (a.incl.ψ d) := by
  obtain ⟨Q,a,e⟩ := exists_cut h
  refine ⟨Q,a,(unit_hall Q.H _).mpr (fun s => ?_)⟩
  exact (e (a.incl.pt s)).mp (by rw [a.incl_coord]; exact Q.good_coord s)
