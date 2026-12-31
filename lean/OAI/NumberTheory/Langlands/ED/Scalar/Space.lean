module

public import OAI.NumberTheory.Langlands.ED.Scalar.Horizontal.PairPositive
import OAI.NumberTheory.Langlands.ED.OriginPencil
import OAI.NumberTheory.Langlands.ED.WidthReal
import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# Height space existence and density

We construct a small pre-space using profiles of pairings against
unary marks. Every element is represented by a single (multiary)
mark; linear structure is inherited from profiles. For the inner
product, testing against a given element is a linear functional on
profiles by restriction of a representing family to one mark at a time.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Scalar

open ArithmeticIntersections
open scoped InnerProductSpace ComplexOrder ComplexConjugate

variable [Division] [Division.Laws] [PencilExtension.{0}] {R : Arith} {s : Scalar R}
variable {d e : Type} [Fintype d] [Fintype e] {A : Diagram d R.B} {B : Diagram e R.B}

public theorem Valid.exists_horizontal (hs : s.Valid) (d : Type) [Fintype d] :
    ∃ A : Diagram d R.B, s.Horizontal A := by
  obtain ⟨A,ha,e⟩ := exists_constant_pencil hs.effective (tUnit R.B) d
  exact ⟨A,ha,by rw [e, brank_unit]; exact zero_lt_one⟩

private abbrev unary (s : Scalar R) := {A : Diagram Unit R.B // s.Horizontal A}

private def profile (hs : s.Valid) (ha : s.Horizontal A) :
    (d → ℂ) →ₗ[ℂ] (unary s → ℂ) where
  toFun x B := s.pair A B.val x 1
  map_add' _ _ := funext fun B => ha.pair_add hs B.property ..
  map_smul' _ _ := funext fun B => ha.pair_smul hs B.property ..

private def raw (hs : s.Valid) : Submodule ℂ (unary s → ℂ) where
  carrier := { p | ∃ (d : Type) (_ : Fintype d) (A : Diagram d R.B)
    (ha : s.Horizontal A) (x : d → ℂ), profile hs ha x = p }
  zero_mem' := by
    obtain ⟨A,ha⟩ := hs.exists_horizontal Unit
    exact ⟨_,_,A,ha,0,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨_,_,A,ha,x,rfl⟩ ⟨_,_,B,hb,y,rfl⟩
    exact ⟨_,_,_,ha.cross hs hb,leftRow x + rightRow y,
      funext fun C => ha.pair_sum hs hb (ha.product_cross hs hb) C.property ..⟩
  smul_mem' := by
    rintro c _ ⟨_,_,A,ha,x,rfl⟩
    exact ⟨_,_,_,ha,c • x,map_smul ..⟩

private def rv (hs : s.Valid) (ha : s.Horizontal A) : (d → ℂ) →ₗ[ℂ] raw hs :=
  (profile hs ha).codRestrict _ (fun x => ⟨_,_,_,ha,x,rfl⟩)

private theorem rv_repr (hs : s.Valid) (u : raw hs) :
    ∃ (d : Type) (_ : Fintype d) (A : Diagram d R.B)
      (ha : s.Horizontal A) (x : d → ℂ), rv hs ha x = u := by
  obtain ⟨_,_,A,ha,x,e⟩ := u.property
  exact ⟨_,_,A,ha,x,Subtype.ext e⟩

public theorem Horizontal.pair_row (ha : s.Horizontal A) (hs : s.Valid) (hb : s.Horizontal B)
    (x : d → GaussRat) (y : e → ℂ) :
    s.pair (A.subst (row x)) B 1 y = s.pair A B (GaussRat.toComplex ∘ x) y := by
  rw [(ha.subst hs (row x)).pair_compare hs hb ha (.subst (fun _ _ => Set.mem_univ _)), rowAct_row]

private theorem dual (hs : s.Valid) (ha : s.Horizontal A) (x : d → ℂ) :
    ∃ f : raw hs →ₗ[ℂ] ℂ, ∀ ⦃e : Type⦄ [Fintype e] ⦃B : Diagram e R.B⦄
      (hb : s.Horizontal B) (y : e → ℂ), conj (f (rv hs hb y)) = s.pair A B x y := by
  have base (z : d → GaussRat) :
      ∃ f : raw hs →ₗ[ℂ] ℂ, ∀ ⦃e : Type⦄ [Fintype e] ⦃B : Diagram e R.B⦄
        (hb : s.Horizontal B) (y : e → ℂ),
        conj (f (rv hs hb y)) = s.pair A B (GaussRat.toComplex ∘ z) y := by
    let a : unary s := ⟨_,ha.subst hs (row z)⟩
    refine ⟨(LinearMap.proj a).comp (raw hs).subtype, ?_⟩
    intro e _ B hb y
    exact (hb.pair_conj hs a.property ..).trans (ha.pair_row hs hb z y)
  classical
  have m : x ∈ Submodule.span ℂ (Set.range fun z : d → GaussRat => GaussRat.toComplex ∘ z) :=
    GaussRat.denseRange_row.induction_on x
      ((Submodule.span ℂ (Set.range fun z : d → GaussRat => GaussRat.toComplex ∘ z)).closed_of_finiteDimensional)
      (fun z => Submodule.subset_span ⟨z,rfl⟩)
  induction m using Submodule.span_induction with
  | mem x h =>
    obtain ⟨z,rfl⟩ := h
    exact base z
  | zero =>
    simpa [Function.comp_def] using! base 0
  | add x x' _ _ ih ik =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨g,hg⟩ := ik
    refine ⟨f+g, ?_⟩
    intro _ _ _ hb y
    rw [LinearMap.add_apply, map_add, hf, hg, ha.pair_add hs hb]
  | smul c x _ ih =>
    obtain ⟨f,hf⟩ := ih
    refine ⟨conj c • f, ?_⟩
    intro _ _ _ hb y
    rw [LinearMap.smul_apply, smul_eq_mul, map_mul, starRingEnd_self_apply, hf, ha.pair_smul hs hb]

private theorem dual_aux (hs : s.Valid) (u : raw hs) :
    ∃ f : raw hs →ₗ[ℂ] ℂ, ∀ ⦃d e : Type⦄ [Fintype d] [Fintype e]
      ⦃A : Diagram d R.B⦄ ⦃B : Diagram e R.B⦄
      (ha : s.Horizontal A) (hb : s.Horizontal B) (x : d → ℂ) (y : e → ℂ),
      rv hs ha x = u → f (rv hs hb y) = s.pair B A y x := by
  obtain ⟨_,_,C,hc,z,rfl⟩ := rv_repr hs u
  obtain ⟨f,hf⟩ := dual hs hc z
  refine ⟨f, ?_⟩
  intro _ _ _ _ A B ha hb x y eq
  obtain ⟨g,hg⟩ := dual hs hb y
  rw [← hg ha, eq, hg, ← hc.pair_conj hs hb, ← hf, starRingEnd_self_apply]

open UniformSpace

omit [Division.Laws] [PencilExtension] in
private theorem complete
    {E : Type} [AddCommGroup E] [Module ℂ E]
    (vec : ∀ {d : Type} [Fintype d] {A : Diagram d R.B}, s.Horizontal A → (d → ℂ) →ₗ[ℂ] E)
    (onto : ∀ u : E, ∃ (d : Type) (_ : Fintype d) (A : Diagram d R.B)
      (ha : s.Horizontal A) (x : d → ℂ), vec ha x = u)
    (restrict : ∀ ⦃d : Type⦄ [Fintype d] ⦃A : Diagram d R.B⦄
      (ha : s.Horizontal A) (x : d → GaussRat),
      ∃ (B : Diagram Unit R.B) (hb : s.Horizontal B), vec hb 1 = vec ha (GaussRat.toComplex ∘ x))
    (core : PreInnerProductSpace.Core ℂ E)
    (ip : ∀ ⦃d e : Type⦄ [Fintype d] [Fintype e] ⦃A : Diagram d R.B⦄ ⦃B : Diagram e R.B⦄
      (ha : s.Horizontal A) (hb : s.Horizontal B) (x : d → ℂ) (y : e → ℂ),
      core.inner (vec hb y) (vec ha x) = s.pair A B x y) :
    ∃ S, s.IsHeight S := by
  classical
  let : SeminormedAddCommGroup E :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
  let := InnerProductSpace.ofCore core
  let j : E →ₗ[ℂ] Completion E := Completion.toComplL.toLinearMap
  let S : Space R := {
    H := Completion E
    vec := fun A => if ha : s.Horizontal A then j.comp (vec ha) else 0
  }
  have v_eq {d : Type} [Fintype d] {A : Diagram d R.B} (ha : s.Horizontal A) :
      S.vec A = j.comp (vec ha) := dite_eq_left ha
  refine ⟨S,?_,?_⟩
  · intro d e _ _ A B ha hb x y
    rw [v_eq ha, v_eq hb]
    exact (Completion.inner_coe ..).trans (ip ha hb x y)
  · let D := {v | ∃ A : Diagram Unit R.B, s.Horizontal A ∧ v = S.vec A 1}
    change Dense (X := Completion E) D
    intro v
    refine Completion.denseRange_coe.induction_on v isClosed_closure (fun u => ?_)
    obtain ⟨d,_,A,ha,x,rfl⟩ := onto u
    let f := j.comp (vec ha)
    change f x ∈ closure (X := Completion E) D
    refine GaussRat.denseRange_row.induction_on x
      (isClosed_closure.preimage f.continuous_of_finiteDimensional) (fun y => ?_)
    obtain ⟨B,hb,h⟩ := restrict ha y
    exact subset_closure ⟨B,hb,by rw [v_eq hb]; exact congrArg j h.symm⟩

private theorem exists_space [R.Coherent] (hs : s.Valid) :
    ∃ S, s.IsHeight S := by
  choose f hf using dual_aux hs
  let core : PreInnerProductSpace.Core ℂ (raw hs) := {
    inner := fun u v => conj (f v u)
    conj_inner_symm := by
      intro u v
      obtain ⟨_,_,_,ha,x,rfl⟩ := rv_repr hs u
      obtain ⟨_,_,_,hb,y,rfl⟩ := rv_repr hs v
      rw [starRingEnd_self_apply, hf _ ha hb x y rfl, hf _ hb ha y x rfl, ha.pair_conj hs hb]
    re_inner_nonneg := by
      intro u
      obtain ⟨_,_,_,ha,x,rfl⟩ := rv_repr hs u
      dsimp
      rw [hf _ ha ha x x rfl]
      exact (Complex.le_def.mp (ha.pair_nonneg hs x)).1
    add_left := by intros; rw [map_add, map_add]
    smul_left := by intros; rw [map_smul, smul_eq_mul, map_mul]
  }
  refine complete (rv hs) (rv_repr hs) ?_ core ?_
  · intro _ _ _ ha x
    exact ⟨_,ha.subst hs (row x),Subtype.ext (funext fun B => ha.pair_row hs B.property x 1)⟩
  · intro _ _ _ _ _ _ ha hb x y
    change conj (f (rv hs ha x) (rv hs hb y)) = _
    rw [hf _ ha hb x y rfl, hb.pair_conj hs ha]

/-- Existence and correctness of the ambient height space. -/
public theorem Valid.isHeight [R.Coherent] (hs : s.Valid) : s.IsHeight s.space := by
  rw [space, dite_eq_left (exists_space hs)]
  exact (exists_space hs).choose_spec

end OAI.NumberTheory.Langlands.ED.Scalar
