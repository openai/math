module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Category.Grp.Injective
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.DualInjective

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

/-!
## Coefficient change

* Exactness on cochains (also with support via a controlled lift).
* Left exactness on H¹.
* Evaluation with injective coefficients.
-/

namespace Shape

variable {X Y Z : Type} {n : ℕ}
variable {S : Shape X} {T : Shape Y} {U : Shape Z} {f : X → Y} {g : Y → Z}
variable {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
variable {R R' : Type} [CommRing R] [CommRing R']

/-- Constructor from values on cubes. -/
def rawOf (p : ∀ n, S.Cube n → M)
    (h : ∃ s : Finset ℕ, ∀ n ∉ s, ∀ c, p n c = 0) : S.raw M :=
  DG.dual.mk (chainLift p) (by
    obtain ⟨s,hs⟩ := h
    refine ⟨s.image (fun n : ℕ => -(n:ℤ)), fun i hi x hx => ?_⟩
    induction x,hx using chain_ind_deg with
    | gen n c e =>
      have hn : n ∉ s := fun h => hi (Finset.mem_image.mpr ⟨_,h,e⟩)
      rw [chainLift_gen _ _ (fun _ => hs _ hn _)]
      exact hs _ hn _
    | _ => simp [*])

theorem rawOf_gen (p : ∀ n, S.Cube n → M) (h)
    (c : S.Cube n) (hc : Degen c → p n c = 0) :
    rawOf p h c.gen = p n c :=
  chainLift_gen p c hc

theorem raw_finite_values (a : S.raw M) :
    ∃ s : Finset ℕ, ∀ n ∉ s, ∀ c : S.Cube n, a c.gen = 0 := by
  obtain ⟨s,h⟩ := DG.dualOver.degFinite a
  refine ⟨s.image (fun i => (-i).toNat), fun n hn c => h _ ?_ _ c.deg_gen⟩
  exact fun he => hn (Finset.mem_image.mpr ⟨_,he,by simp⟩)

private theorem exists_raw_lift (u : M →+ N) (b : S.raw N) :
    ∃ a : S.raw M,
      (∀ n (c : S.Cube n), b c.gen ∈ Set.range u → u (a c.gen) = b c.gen) ∧
      (∀ n (c : S.Cube n), b c.gen = 0 → a c.gen = 0) := by
  classical
  have (y : N) : ∃ x, (y ∈ Set.range u → u x = y) ∧ (y = 0 → x = 0) := by
    by_cases hz : y = 0
    · exact ⟨0,by simp [hz]⟩
    by_cases h : y ∈ Set.range u
    · obtain ⟨x,e⟩ := h
      exact ⟨x, fun _ => e, by simp [hz]⟩
    exact ⟨0,by simp [h]⟩
  choose f g k using this
  let p n (c : S.Cube n) := f (b c.gen)
  have hp n (c : S.Cube n) (h : Degen c) : p n c = 0 := k _ (by simp [c.gen_zero h])
  refine ⟨rawOf p ?_, ?_, ?_⟩
  · obtain ⟨s,h⟩ := raw_finite_values b
    exact ⟨s, fun _ hn c => k _ (h _ hn c)⟩
  · intro n c; rw [rawOf_gen _ _ _ (hp n c)]; exact g _
  · intro n c; rw [rawOf_gen _ _ _ (hp n c)]; exact k _

variable (S)

theorem rCoeff_injective (u : M →+ N) (hu : Function.Injective u) :
    Function.Injective (S.rCoeff u) :=
  fun _ _ e => DG.dualOver.ext fun x => hu (DFunLike.congr_fun e x)

theorem rCoeff_exact (u : M →+ N) (v : N →+ L) (h : Function.Exact u v) :
    Function.Exact (S.rCoeff u) (S.rCoeff v) := by
  intro b
  constructor
  · intro e
    obtain ⟨a,k,_⟩ := exists_raw_lift u b
    exact ⟨a, raw_ext fun n c => k n c ((h _).mp (DFunLike.congr_fun e _))⟩
  · rintro ⟨a,rfl⟩
    exact DG.dualOver.ext fun x => (h _).mpr ⟨a x,rfl⟩

theorem rCoeff_surjective (u : M →+ N) (hu : Function.Surjective u) :
    Function.Surjective (S.rCoeff u) := by
  intro b
  obtain ⟨a,k,_⟩ := exists_raw_lift u b
  exact ⟨a, raw_ext fun n c => k n c (hu _)⟩

variable [TopologicalSpace X]

theorem cCoeff_injective (u : M →+ N) (hu : Function.Injective u) :
    Function.Injective (S.cCoeff u) := by
  rw [injective_iff_map_eq_zero]
  intro a
  induction a using co_induction
  rw [cCoeff_cq,cq_eq_zero,cq_eq_zero]
  exact fun h x => (h x).of_on fun _ e =>
    rCoeff_injective _ u hu (by rw [map_zero, ← rPull_rCoeff,e])

theorem cCoeff_lift (u : M →+ N) (v : N →+ L) (h : Function.Exact u v)
    (b : S.co N) (hb : S.cCoeff v b = 0) :
    ∃ a, S.cCoeff u a = b ∧ ∀ x, cZeroNear x b → cZeroNear x a := by
  obtain ⟨b,rfl⟩ := S.cq_surjective _ b
  rw [cCoeff_cq,cq_eq_zero] at hb
  obtain ⟨a,e,k⟩ := exists_raw_lift u b
  refine ⟨S.cq _ a, ?_, ?_⟩
  · rw [cCoeff_cq,cq_eq]
    intro x
    obtain ⟨w,hw,l⟩ := hb x
    refine ⟨w,hw,rZeroOn_iff.mpr (fun n c hc => ?_)⟩
    exact sub_eq_zero.mpr (e n c ((h _).mp (l.gen c hc)))
  · intro x
    rw [cZeroNear_cq,cZeroNear_cq]
    rintro ⟨w,hw,l⟩
    exact ⟨w,hw,rZeroOn_iff.mpr (fun n c hc => k n c (l.gen c hc))⟩

theorem cCoeff_exact (u : M →+ N) (v : N →+ L) (h : Function.Exact u v) :
    Function.Exact (S.cCoeff u) (S.cCoeff v) := by
  intro b
  constructor
  · intro e
    obtain ⟨a,rfl,_⟩ := S.cCoeff_lift u v h b e
    exact ⟨_,rfl⟩
  · rintro ⟨a,rfl⟩
    have : v.comp u = 0 := AddMonoidHom.ext fun _ => (h _).mpr ⟨_,rfl⟩
    simp [cCoeff_cCoeff,this]

theorem cCoeff_surjective (u : M →+ N) (hu : Function.Surjective u) :
    Function.Surjective (S.cCoeff u) := by
  intro b
  obtain ⟨b,rfl⟩ := S.cq_surjective _ b
  obtain ⟨a,rfl⟩ := S.rCoeff_surjective u hu b
  exact ⟨_,cCoeff_cq ..⟩

end Shape

variable {X Y Z : Type} {n : ℕ}
variable {f : X → Y} {g : Y → Z}
variable {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
variable {R R' : Type} [CommRing R] [CommRing R']
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

variable (X)

theorem coeff_injective (u : M →+ N) (hu : Function.Injective u) :
    Function.Injective (coeff X u) :=
  (space X).cCoeff_injective u hu

theorem coeff_surjective (u : M →+ N) (hu : Function.Surjective u) :
    Function.Surjective (coeff X u) :=
  (space X).cCoeff_surjective u hu

theorem coeff_exact (u : M →+ N) (v : N →+ L) (h : Function.Exact u v) :
    Function.Exact (coeff X u) (coeff X v) :=
  (space X).cCoeff_exact u v h

theorem coeff_lift (u : M →+ N) (v : N →+ L) (h : Function.Exact u v)
    (b : Co X N) (hb : coeff X v b = 0) :
    ∃ a, coeff X u a = b ∧ ∀ x, zeroNear x b → zeroNear x a :=
  (space X).cCoeff_lift u v h b hb

/-! Degree zero. -/

theorem cycle_zero_lift (u : M →+ N) (hu : Function.Surjective u)
    (b : Co X N) (db : (Co X N).Deg 0 b) (hb : (Co X N).Cycle b) :
    ∃ a, (Co X M).Deg 0 a ∧ (Co X M).Cycle a ∧ coeff X u a = b := by
  have e := (co₀_atPt b).trans db.eq
  rw [← e,cycle_co₀] at hb
  obtain ⟨s,hs⟩ := hu.hasRightInverse
  refine ⟨co₀ (fun x => s (atPt x b)),deg_co₀ _,
    (cycle_co₀ _).mpr (fun x y h => congrArg s (hb x y h)), ?_⟩
  rw [coeff_co₀]
  exact (congrArg co₀ (funext (fun _ => hs _))).trans e

theorem bCoeff_zero_surjective (u : M →+ N) (hu : Function.Surjective u) :
    Function.Surjective ((bCoeff X u).slice 0) := by
  rintro ⟨b,h⟩
  obtain ⟨b,hb,db,rfl⟩ := (DG.mem_slice.mp h).exists_cl
  obtain ⟨a,da,ha,rfl⟩ := cycle_zero_lift X u hu b db hb
  exact ⟨⟨_,da.cl ha⟩,Subtype.ext (DG.Hom.H_cl _ a ha)⟩

/-! Degree one. -/

private theorem degree_one_helper (u : M →+ N) (a : Co X M) (da : (Co X M).Deg 1 a)
    (h : (Co X N).Boundary (coeff X u a)) :
    ∃ b : Co X M, (Co X M).Deg 0 b ∧ coeff X u (a - (Co X M).d b) = 0 := by
  obtain ⟨c,e⟩ := h
  have ed : (Co X N).d ((Co X N).part 0 c) = coeff X u a := by
    rw [DG.d_part,e]
    exact ((coeff X u).graded da).eq
  let v := QuotientAddGroup.mk' u.range
  have exact' : Function.Exact u v := fun _ => QuotientAddGroup.eq_zero_iff _
  have ex := coeff_exact X u v exact'
  obtain ⟨z,dz,hz,ez⟩ := cycle_zero_lift X v (QuotientAddGroup.mk'_surjective _) _
    ((coeff X v).graded ((Co X N).deg_part 0 c))
    (by rw [DG.Cycle,DG.Hom.d_apply₀,ed]; exact (ex _).mpr ⟨_,rfl⟩)
  obtain ⟨b,db,eb⟩ := (coeff X u).lift_deg₀ (((Co X N).deg_part 0 c).sub dz)
    ((ex _).mp (by rw [map_sub,ez,sub_self]))
  exact ⟨b,db,by rw [map_sub,← DG.Hom.d_apply₀,eb,map_sub,hz.eq,sub_zero,ed,sub_self]⟩

theorem bCoeff_one_injective (u : M →+ N) (hu : Function.Injective u) :
    Function.Injective ((bCoeff X u).slice 1) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨x,h⟩ hx
  obtain ⟨a,ha,da,rfl⟩ := (DG.mem_slice.mp h).exists_cl
  replace hx : (bCoeff X u) ((Co X M).cl a ha) = 0 := congrArg Subtype.val hx
  rw [DG.Hom.H_cl,DG.cl_eq_zero] at hx
  obtain ⟨b,_,hb⟩ := degree_one_helper X u a da hx
  rw [map_sub,sub_eq_zero] at hb
  exact Subtype.ext ((DG.cl_eq_zero _).mpr ⟨b,coeff_injective X u hu hb.symm⟩)

theorem bCoeff_one_exact (u : M →+ N) (v : N →+ L)
    (hu : Function.Injective u) (h : Function.Exact u v) :
    Function.Exact ((bCoeff X u).slice 1) ((bCoeff X v).slice 1) := by
  intro x
  constructor
  · obtain ⟨x,dx⟩ := x
    obtain ⟨a,ha,da,rfl⟩ := (DG.mem_slice.mp dx).exists_cl
    intro hx
    replace hx : (bCoeff X v) ((Co X N).cl a ha) = 0 := congrArg Subtype.val hx
    rw [DG.Hom.H_cl,DG.cl_eq_zero] at hx
    obtain ⟨b,db,hb⟩ := degree_one_helper X v a da hx
    obtain ⟨c,dc,e⟩ := (coeff X u).lift_deg₀ (da.sub db.d)
      ((coeff_exact X u v h _).mp hb)
    have hc : (Co X M).Cycle c := (coeff X u).cycle_of (coeff_injective X u hu)
      (by rw [e]; exact ha.sub (DG.cycle_d ..))
    refine ⟨⟨_,dc.cl hc⟩,Subtype.ext ((DG.Hom.H_cl _ c hc).trans ?_)⟩
    simp [e,DG.cl_sub ha (DG.cycle_d _ b)]
  · rintro ⟨y,rfl⟩
    have : v.comp u = 0 := AddMonoidHom.ext fun _ => (h _).mpr ⟨_,rfl⟩
    exact Subtype.ext (by simp [bCoeff_bCoeff,this])

variable (M)

theorem bEval_bijective_of_injective [Module.Injective ℤ M] :
    Function.Bijective (bEval X M) := by
  have e : (bEval X M).comp (bQ X M) = (Ch X).evalH ℤ M := by
    ext a x
    induction a using DG.H_induction
    induction x using DG.H_induction
    rw [DG.Hom.comp_apply,bEval_bQ_cl,DG.evalH_cl]
  rw [← Function.Bijective.of_comp_iff _ (bQ_bijective X M)]
  change Function.Bijective ((bEval X M).comp (bQ X M))
  rw [e]
  exact DG.bijective_evalH_of_injective _ _ _

theorem injective_of_rat [Module ℚ M] : Module.Injective ℤ M := by
  let : DivisibleBy M ℤ := {
    div := fun x n => (n:ℚ)⁻¹ • x
    div_zero := by simp
    div_cancel := fun {n} x hn => by
      rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul,
        mul_inv_cancel₀ (by exact_mod_cast hn), one_smul]
  }
  exact (Module.Baer.of_divisible M).injective

theorem bEval_bijective_of_rat [Module ℚ M] : Function.Bijective (bEval X M) :=
  letI := injective_of_rat M
  bEval_bijective_of_injective X M

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
