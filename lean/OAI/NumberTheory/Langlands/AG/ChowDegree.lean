module

public import OAI.NumberTheory.Langlands.AG.ChowPoint
public import OAI.NumberTheory.Langlands.AG.ChowPush

/-!
# Degree in Chow
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space Cy

variable {k : Type} [Field k]

lemma eq_basePt (x : (pt k).Pt) : x = basePt k := by
  cases x with
  | point A _ x =>
    refine (point_map (fromBase A) (X := pt k) () x).trans ?_
    unfold basePt
    congr 1
    exact Subsingleton.elim (α := PrimeSpectrum k) _ _

lemma iDim_pt (x : (pt k).Pt) : iDim x = 0 := by
  have h : dimCl x = 0 := dimCl_eq_zero.mpr fun y _ => by rw [eq_basePt y, eq_basePt x]
  simp [iDim,h]

variable [ChowBM k] [BMLaws (Space k)] [CycleAPI k] [Good (pt k)]

lemma ptClass_grade (k : Type) [Field k] [ChowBM k]
    [BMLaws (Space k)] [CycleAPI k] [Good (pt k)] :
    ptClass k ∈ grade _ 0 := by
  rw [ptClass, ← iDim_pt (basePt k)]
  exact cl_grade _

lemma ptClass_ne_zero : ptClass k ≠ 0 := by
  intro h
  apply gen_ne_zero (basePt k)
  refine classMap_inj (i := 0) (fun x _ => (iDim_pt x).le)
    (gen_mem_graded.mpr (iDim_pt _)) ((graded _ _).zero_mem) ?_
  rwa [classMap_gen, map_zero]

lemma ptClass_span :
    Function.Bijective (LinearMap.toSpanSingleton ℚ _ (ptClass k)) := by
  constructor
  · intro a b h
    change a • ptClass k = b • ptClass k at h
    rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at h
    exact sub_eq_zero.mp (h.resolve_right ptClass_ne_zero)
  · intro x
    induction x using ch_induction with
    | zero => exact ⟨0,map_zero _⟩
    | add a b ha hb =>
      obtain ⟨a,rfl⟩ := ha
      obtain ⟨b,rfl⟩ := hb
      exact ⟨a+b,map_add _ _ _⟩
    | smul r a ha =>
      obtain ⟨a,rfl⟩ := ha
      exact ⟨r • a,map_smul _ _ _⟩
    | cl x =>
      rw [eq_basePt x]
      exact ⟨1,one_smul ℚ _⟩

lemma ptDeg_spec (x : CH (pt k)) : ptDeg k x • ptClass k = x := by
  unfold ptDeg
  simp only [dite_eq_left ptClass_span]
  exact (LinearEquiv.ofBijective _ ptClass_span).apply_symm_apply x

lemma ptDeg_ptClass : ptDeg k (ptClass k) = 1 := by
  apply (ptClass_span (k := k)).1
  change ptDeg k (ptClass k) • ptClass k = (1 : ℚ) • ptClass k
  rw [one_smul, ptDeg_spec]

lemma ptDeg_classMap (z : Cy (pt k)) :
    ptDeg k (classMap _ z) = z (basePt k) := by
  induction z using Cy.inductionOn with
  | gen x =>
    rw [eq_basePt x, classMap_gen, gen_self]
    exact ptDeg_ptClass
  | _ => simp [*]

variable {X Y : Space k} [Good X] [Good Y] {f : X ⟶ Y}

omit [Good X] in
lemma chDeg_spec (x : CH X) : chDeg X x • ptClass k = push (toPt X) x :=
  ptDeg_spec _

omit [CycleAPI k] in
lemma chDeg_push (hf : BProper f) (hy : BProper (toPt Y)) (x : CH X) :
    chDeg Y (push f x) = chDeg X x :=
  congrArg (ptDeg k) (push_push_eq hf hy (Subsingleton.elim _ _) x)

lemma chDeg_zero_of_ne (hx : BProper (toPt X))
    {i : ℤ} (hi : i ≠ 0) {x : CH X} (hd : x ∈ grade X i) :
    chDeg X x = 0 := by
  have h := push_grade hx hd
  rw [grade_eq_bot (fun a => by rw [iDim_pt]; exact hi.symm), Submodule.mem_bot] at h
  rw [chDeg, LinearMap.comp_apply, h, map_zero]

lemma chDeg_cl (hx : BProper (toPt X)) (x : X.Pt) :
    chDeg X (cl X x) = pushWeight (toPt X) x := by
  rw [chDeg, LinearMap.comp_apply, push_cl hx, eq_basePt (ptMap (toPt X) x), ← ptClass,
    map_smul, ptDeg_ptClass, smul_eq_mul, mul_one]

lemma chDeg_classMap (hx : BProper (toPt X)) (z : Cy X) :
    chDeg X (classMap X z) = Cy.push (toPt X) z (basePt k) := by
  rw [chDeg, LinearMap.comp_apply, ← classMap_push hx, ptDeg_classMap]

variable {z : Cy X}

lemma chDeg_classMap_nonneg (hx : BProper (toPt X)) (hz : 0 ≤ z) :
    0 ≤ chDeg X (classMap X z) := by
  rw [chDeg_classMap hx]
  exact Cy.push_nonneg hx hz _

lemma chDeg_classMap_pos_of_mem (hx : BProper (toPt X)) (hz : 0 ≤ z)
    {x : X.Pt} (h : x ∈ z.support) (hd : iDim x = 0) :
    0 < chDeg X (classMap X z) := by
  refine (chDeg_classMap_nonneg hx hz).lt_of_ne' ?_
  have := Cy.mem_support_push hx hz h ((iDim_pt _).trans hd.symm)
  rwa [Finsupp.mem_support_iff, eq_basePt (ptMap (toPt X) x), ← chDeg_classMap hx] at this

lemma chDeg_classMap_pos (hx : BProper (toPt X)) (hz : 0 < z)
    (hd : z ∈ graded X 0) : 0 < chDeg X (classMap X z) := by
  obtain ⟨x,h⟩ := Finsupp.support_nonempty_iff.mpr hz.ne'
  exact chDeg_classMap_pos_of_mem hx hz.le h (mem_graded.mp hd x h)

end OAI.NumberTheory.Langlands.AG
