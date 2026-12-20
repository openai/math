module
import Mathlib.LinearAlgebra.Matrix.IsDiag

public import OAI.NumberTheory.BSD.AG.Rel.SurfaceRR
public import OAI.NumberTheory.BSD.AG.Rel.CurveRR
public import OAI.NumberTheory.BSD.AG.Curve.Divisor
public import OAI.NumberTheory.BSD.AG.Curve.Geometry
public import OAI.NumberTheory.BSD.AG.Nary.Kunneth
import OAI.NumberTheory.BSD.AG.Rel.FormCalc
import OAI.NumberTheory.BSD.AG.Rel.Product
import OAI.NumberTheory.BSD.C11.G.Cross.Grid
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Section formulas on the auxiliary surface

An elementary proof using binary reduction. For dividing out a
primitive curve, we use division on a relative elliptic curve. Excess
of section dimension over determinant on a positive definite width
then doesn't increase when we add a primitive curve. By induction on
the absolute off-diagonal coefficient it's zero: either shear to
decrease the absolute coefficient, or squeeze the width between two
with smaller absolute coefficient using the directions (1,±1). The
base case is a box product. Surjectivity of restriction follows by
equality in the excess bound.
-/

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.C11.AuxGeom.RRProof
open AG G.Cross
open scoped AuxFast Matrix

variable {p : Vec} {t : surf.K} {A : Mat} {L : Line surf.sp}

private lemma cut_app (t : surf.K) (p : Vec) (y : surf.K) :
    Map.cut t p y = bar p y - bar p t := by
  rw [Map.cut, Map.comp_apply, Map.sub_apply, Map.id_apply, Map.const_apply, ← bar_sub]
  rfl

/-! ## Dividing out a primitive curve -/

/-- Replace the cut coordinate of y with a variable z on the relative
curve over the surface, moving y in a complementary direction q. -/
private def along (t : surf.K) (p q : Vec) :
    Hom (Curve.over auxCurve surf.sp) surf.sp :=
  let y := Hom.fst surf.sp (Curve auxCurve)
  let s := Hom.snd _ _ - (Map.cut t p).raw.comp y
  ((Hom.fst _ _).comp y).pair ((Hom.snd _ _).comp y + Hom.pi (fun i => q i • s))

private lemma along_graph (t : surf.K) (p q : Vec) :
    (along t p q).comp (Curve.graph (Map.cut t p).raw) = Hom.id surf.sp := by
  apply Hom.ext
  intro R y
  refine Prod.ext rfl ?_
  funext i
  change y.2 i + q i • ((Map.cut t p).raw y - (Map.cut t p).raw y) = y.2 i
  simp

private lemma along_origin (hp : Primitive p) {q} (hq : area p q = 1) (y : surf.K) :
    ∃ x, along t p q (Curve.origin _ _ (surf.val y)) = surf.val (Map.col t p x) := by
  have : bar p (Map.col y q (0 - Map.cut t p y)) = bar p t := by
    rw [bar_col, hq, one_smul, cut_app]
    abel
  obtain ⟨x,hx⟩ := on_col hp this
  refine ⟨x, Prod.ext rfl ?_⟩
  rw [hx]
  exact funext fun i => (Map.col_apply ..).symm

/-- To divide out the primitive curve from a section s vanishing there:
the pullback along `along` vanishes when z = 0 (by the assumed
vanishing at k-points, which detect sections). Thus by relative
division, divide out Z(z). Restrict to z = cut(y), recovering s. -/
private theorem divide [Basic] [Curve.CoordAPI] [Curve.DivisorAPI]
    (hp : Primitive p) (t : surf.K) {f} (hf : f ∈ Γ' L)
    (hz : ∀ x, f (Map.col t p x) = 0) :
    ∃ g ∈ Γ' (L - θ (Map.cut t p)), f = (fun y => zeta (Map.cut t p y)) * g := by
  obtain ⟨s,hs,rfl⟩ := hf
  obtain ⟨q,hq⟩ := partner hp
  have hz' : (Curve.origin _ _).val ((along t p q).val s) = 0 := by
    refine atK_ext ((hs.pull _).pull _) (Line.section_zero _) (fun y => ?_)
    obtain ⟨x,hx⟩ := along_origin (t := t) hp hq y
    change s (along t p q _) = 0
    rw [hx]
    exact hz x
  obtain ⟨u,hu,hm⟩ := Curve.divide_Z (Curve.good_over _ Kalg _) (hs.pull _) hz'
  have hr := hu.pull (Curve.graph (Map.cut t p).raw)
  rw [Line.sub_pull, ← Line.pull_comp, along_graph, Line.pull_id] at hr
  refine ⟨_, ΓOn.mem hr _, ?_⟩
  replace hm := congrArg (Curve.graph (Map.cut t p).raw).val hm
  rw [map_mul] at hm
  change ((along t p q).comp _).val s = _ at hm
  rw [along_graph] at hm
  change s = zetaVal (Map.cut t p) * _ at hm
  rw [hm, map_mul]
  rfl

/-! ## Excess comparison -/

open Module (finrank)

private def pull {X Y : Shape} (u : Map X Y) (L : Line Y.sp) :
    Γ' L →ₗ[Kalg] Γ' (L.pull u.hom) where
  toFun s := ⟨_, Γ'.pull s.property u⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def excess (L : Line surf.sp) (A : Mat) : ℤ :=
  finrank Kalg (Γ' L) - A.det

private lemma ker_le [Basic] [Curve.CoordAPI] [Curve.DivisorAPI]
    (hp : Primitive p) (t : surf.K) (L : Line surf.sp) :
    finrank Kalg (LinearMap.ker (pull (Map.col t p) L)) ≤
      finrank Kalg (Γ' (L - θ (Map.cut t p))) := by
  let μ : Γ' (L - θ (Map.cut t p)) →ₗ[Kalg] (surf.K → Kalg) :=
    (LinearMap.mulLeft Kalg (fun y => zeta (Map.cut t p y))).comp (Submodule.subtype _)
  refine le_trans ?_ (LinearMap.finrank_range_le μ)
  let inc := (Γ' L).subtype.comp (LinearMap.ker (pull (Map.col t p) L)).subtype
  have hinc : Function.Injective inc := Subtype.val_injective.comp Subtype.val_injective
  rw [← LinearMap.finrank_range_of_inj hinc]
  apply Submodule.finrank_mono
  rintro _ ⟨⟨s,hs⟩,rfl⟩
  obtain ⟨g,hg,e⟩ := divide hp t s.property
    (fun x => congrArg (fun f => f.val x) (LinearMap.mem_ker.mp hs))
  exact ⟨⟨g,hg⟩,e.symm⟩

private lemma pd_add (hA : A.PosDef) (p : Vec) : (A + transv p).PosDef := by
  simpa using pd_shear hA p 1

private lemma form_cut [Basic] [Curve.CubeAPI] (t : surf.K) (p : Vec) :
    Form' (θ (Map.cut t p)) (transv p) := by
  have : Map.cut t p = Map.const (-bar p t) + bar p := by
    apply Map.ext
    intro y
    rw [cut_app, Map.add_apply, Map.const_apply, neg_add_eq_sub]
  rw [this]
  exact FormWith.theta_affine_row (U := ⊤) (s := -bar p t) trivial (ortho p)

/-- Compare excess across a primitive step. The determinant increment
is the curve degree and hence dimension there, and the restriction
kernel is accounted for by sections on the previous step. -/
private theorem step [Basic] [Curve.CubeAPI] [CurveRR]
    [Curve.CoordAPI] [Curve.DivisorAPI]
    (hp : Primitive p)
    (h : Form' L (A + transv p)) (hA : A.PosDef) (t : surf.K) :
    excess L (A + transv p) ≤ excess (L - θ (Map.cut t p)) A ∧
      (excess (L - θ (Map.cut t p)) A ≤ excess L (A + transv p) →
        Function.Surjective (pull (Map.col t p) L)) := by
  have hd : Deg' (L.pull (Map.col t p).hom) (form A p) := by
    have e : form (A + transv p) p = form A p := by simp [form_add, form_transv]
    rw [← e]
    exact h.col (fun _ => trivial) p
  have pos : 0 < form A p := by
    have := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 (primitive_ne hp)
    rwa [star_trivial] at this
  have eqn := CurveRR.finrank' hd pos
  have det : (A + transv p).det = A.det + form A p := by
    simpa using det_add_transv A p 1
  have hker := ker_le hp t L
  have hr := (LinearMap.range (pull (Map.col t p) L)).finrank_le
  have hrk := LinearMap.finrank_range_add_finrank_ker (pull (Map.col t p) L)
  unfold excess
  change _ = finrank Kalg (Γ' L) at hrk
  refine ⟨by omega, fun _ => LinearMap.range_eq_top.mp ?_⟩
  apply Submodule.eq_top_of_finrank_eq
  omega

/-! ## Diagonal -/

private lemma finrank_tensor {ι : Type} [Fintype ι] {k : Type*} [Field k]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, Module.Finite k (V i)] :
    finrank k (PiTensorProduct k V) = ∏ i, finrank k (V i) := by
  classical
  rw [Module.finrank_eq_card_basis
    (Basis.piTensorProduct (fun i => Module.finBasis k (V i)))]
  simp [Fintype.card_pi]

private theorem box [Basic] [Curve.GeometryAPI] [FiniteKunneth]
    (U : Fin 2 → Line M.sp) :
    finrank Kalg (Γ' (∑ i, (U i).pull (Map.proj i).hom)) = ∏ i, finrank Kalg (Γ' (U i)) := by
  have : QCS M.sp := Curve.GeometryAPI.qcs_spec auxCurve Kalg
  have h (i) : Module.Finite Kalg (U i).Γ := Module.Finite.equiv (Γ'.equiv (U i)).symm
  rw [← (Γ'.equiv _).finrank_eq, ← ((isPi_pow (Fin 2)).lineKunneth.equiv U).finrank_eq,
    finrank_tensor]
  exact Finset.prod_congr rfl fun i _ => (Γ'.equiv (U i)).finrank_eq

private theorem diagonal [Basic] [Curve.GeometryAPI] [FiniteKunneth] [CurveRR]
    (d : Vec) (hd : ∀ i, 0 < d i) (h : Form' L (Matrix.diagonal d)) :
    excess L (Matrix.diagonal d) = 0 := by
  obtain ⟨s,-,hs⟩ := h.repr
  let U (i) : Line M.sp := d i • θ .id + P .id (.const (s i))
  have hu (i) : Deg' (U i) (d i) :=
    ⟨((rigid_θ _).zsmul _).add (rigid_P _ _), s i, trivial, rfl⟩
  have split : Nonempty (L.Iso (∑ i, (U i).pull (Map.proj i).hom)) := by
    rw [← Pic.cl_eq, hs, mat_diagonal]
    simp only [pair, Map.comp_const, Map.comp_id, Map.proj_apply, U, Line.add_pull,
      Line.zsmul_pull, θ_pull, Map.id_comp, P_pull, Map.const_comp, Finset.sum_add_distrib]
  rw [excess, (ΓOn.equiv id split.some).finrank_eq, box, Matrix.det_diagonal, Nat.cast_prod,
    sub_eq_zero]
  exact Finset.prod_congr rfl fun i _ => CurveRR.finrank' (hu i) (hd i)

/-! ## Shearing -/

private lemma pull_bijective {X Y : Shape} (u : Map X Y) (v : Map Y X)
    (hu : u.comp v = .id) (hv : v.comp u = .id) (L : Line Y.sp) :
    Function.Bijective (pull u L) := by
  constructor
  · intro s t e
    refine Subtype.ext (funext fun y => ?_)
    have := congrArg (fun f => f.val (v y)) e
    change s.val (u.comp v y) = t.val (u.comp v y) at this
    rwa [hu] at this
  · intro f
    have hf := Γ'.pull f.property v
    rw [← Line.pull_comp, ← Map.comp_hom, hu, Map.id_hom, Line.pull_id] at hf
    refine ⟨⟨_, hf⟩, Subtype.ext (funext fun x => ?_)⟩
    change f.val (v.comp u x) = _
    rw [hv]
    rfl

private lemma shear (A S : Mat) (hA : A.PosDef) (hS : S.det = 1) (L : Line surf.sp) :
    (Sᵀ * A * S).PosDef ∧
      excess L A = excess (L.pull (Map.lin S).hom) (Sᵀ * A * S) := by
  have hu : IsUnit S.det := hS.symm ▸ isUnit_one
  constructor
  · simpa using hA.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det S).mpr hu))
  · have e := pull_bijective (Map.lin S) (Map.lin S⁻¹)
      (by rw [← Map.lin_mul, Matrix.mul_nonsing_inv S hu, Map.lin_one])
      (by rw [← Map.lin_mul, Matrix.nonsing_inv_mul S hu, Map.lin_one]) L
    simp [excess, (LinearEquiv.ofBijective _ e).finrank_eq, hS]

/-! ## Binary reduction -/

private def off (A : Mat) : ℕ := (A 0 1).natAbs

private lemma dominant {A : Mat} (hs : A.IsSymm)
    (ha : |A 0 1| < A 0 0) (hc : |A 0 1| < A 1 1) : A.PosDef := by
  have h : 0 < A 0 0 := (abs_nonneg _).trans_lt ha
  have hd : 0 < A.det := by
    rw [Matrix.det_fin_two, hs.apply 0 1, sub_pos, ← sq, ← sq_abs, sq]
    exact (mul_le_mul_of_nonneg_right ha.le (abs_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left hc h)
  refine pd_of_det (p := ![1,0]) hs hd ?_
  simpa [form, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- If the off-diagonal entry is too big (in absolute value) compared
with either diagonal entry, shear, changing the off-diagonal by the
latter entry up to sign. Else have strict diagonal dominance, and can
go up or down a primitive step, in either case shrinking the absolute
off-diagonal by one. -/
private lemma reduce (hA : A.PosDef) (hne : A 0 1 ≠ 0) :
    (∃ S : Mat, S.det = 1 ∧ off (Sᵀ * A * S) < off A) ∨
    ∃ p q : Vec, Primitive p ∧ Primitive q ∧ (A - transv p).PosDef ∧
      off (A - transv p) < off A ∧ off (A + transv q) < off A := by
  obtain ⟨s,hs⟩ : ∃ s : ℤ, (0 < A 0 1 ∧ s = -1) ∨ (A 0 1 < 0 ∧ s = 1) := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨1,.inr ⟨h,rfl⟩⟩
    · exact ⟨-1,.inl ⟨h,rfl⟩⟩
  rcases le_or_gt (A 0 0) ((A 0 1).natAbs : ℤ) with ha|ha
  · left
    refine ⟨!![1,s; 0,1], by simp [Matrix.det_fin_two], ?_⟩
    simp [off, Matrix.mul_apply, Fin.sum_univ_two]
    have := hA.diag_pos (i := 0)
    rcases hs with ⟨_,rfl⟩|⟨_,rfl⟩ <;> omega
  rcases le_or_gt (A 1 1) ((A 0 1).natAbs : ℤ) with hc|hc
  · left
    refine ⟨!![1,0; s,1], by simp [Matrix.det_fin_two], ?_⟩
    simp [off, Matrix.mul_apply, Fin.sum_univ_two]
    have := hA.diag_pos (i := 1)
    rcases hs with ⟨_,rfl⟩|⟨_,rfl⟩ <;> omega
  right
  have hs' := Matrix.isHermitian_iff_isSymm.mp hA.1
  have hs2 : s * s = 1 := by rcases hs with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp
  refine ⟨![1,s], ![1,-s], isCoprime_one_left, isCoprime_one_left,
    dominant (hs'.sub (transv_sym _)) ?_ ?_, ?_, ?_⟩ <;>
    simp [off,transv,ortho,hs2] <;>
    simp (failIfUnchanged := false) only [← Int.natCast_natAbs] <;> omega

variable [Basic] [Curve.CoordAPI] [Curve.DivisorAPI] [Curve.CubeAPI]
  [Curve.GeometryAPI] [FiniteKunneth] [CurveRR]

private theorem formula (h : Form' L A) (hA : A.PosDef) :
    excess L A = 0 := by
  induction n : off A using Nat.strong_induction_on generalizing A L with
  | h _ ih =>
    subst_vars
    by_cases hb : A 0 1 = 0
    · have hd : A.IsDiag := by
        intro i j ne
        fin_cases i <;> fin_cases j
        · exact (ne rfl).elim
        · exact hb
        · exact (h.symm.apply _ _).trans hb
        · exact (ne rfl).elim
      rw [← hd.diagonal_diag]
      exact diagonal A.diag (fun _ => hA.diag_pos) (by rwa [hd.diagonal_diag])
    rcases reduce hA hb with ⟨S,hS,hs⟩|⟨p,q,hp,hq,hAp,hl,hr⟩
    · obtain ⟨hA',e⟩ := shear A S hA hS L
      exact e.trans (ih _ hs (h.lin S) hA' rfl)
    · apply le_antisymm
      · have h' : Form' L (A - transv p + transv p) := by rwa [sub_add_cancel]
        have := (step hp h' hAp 0).1
        rwa [sub_add_cancel, ih _ hl (h.sub (form_cut _ _)) hAp rfl] at this
      · have h' := h.add (form_cut 0 q)
        have := (step hq h' hA 0).1
        rwa [ih _ hr h' (pd_add hA q) rfl, add_sub_cancel_right] at this

public theorem surfaceRR : SurfaceRR where
  divide' := divide
  extend' {L p} hp {t A} h hA {f} hf := by
    have hadd := h.add (form_cut t p)
    rw [sub_add_cancel] at hadd
    obtain ⟨g,hg⟩ := (step hp hadd hA t).2
      (by rw [formula h hA, formula hadd (pd_add hA _)]) ⟨f,hf⟩
    exact ⟨g.val, g.property, fun x => congrArg (fun u => u.val x) hg⟩
  finrank' h hA := sub_eq_zero.mp (formula h hA)

end OAI.NumberTheory.BSD.C11.AuxGeom.RRProof
