module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.Reify
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.Frame
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.SheafTwist

/-!
# Reading the expansion on strict coordinates
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Carrier

open Coding Matrix

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] {X : Scheme.{0}}
  {d : ℕ} {U : Panel k d} {q : Setup d}

def columns {A : X.TB I} (F : I → A.sheaf.Sections) : Matrix I I X.R0 :=
  .of fun i j => A.vec (F j) i

lemma columns_at {A : X.TB I} (F : I → A.sheaf.Sections) (p : X.GeomPt) (i j) :
    p.r0 (columns F i j) = A.coords.stalk p (F j p.center ()) i :=
  A.coords.eval_raw_apply p (fun x => F j x ()) i

abbrev dress (U : Panel k d) (q : Setup d) (E : (U.D q.h).TB I) :=
  E.twist (U.HD q.h ^ (q.h+6))

variable {E : (U.D q.h).TB I}

lemma columns_unit {i} (h : E.Neutral)
    {F : I → E.sheaf.Sections} (hf : SpansAt (U := U) (q := q) F i)
    (p : (U.D q.h).GeomPt) (hp : p.center = U.pointD q.h_pos (siteMark i)) :
    IsUnit ((columns F).map p.r0) := by
  have e : ((columns F).map p.r0).col = fun j => E.coords.stalk p (F j p.center ()) :=
    funext fun _ => funext fun _ => columns_at ..
  apply mulVec_surjective_iff_isUnit.mp
  change Function.Surjective ((columns F).map p.r0).mulVecLin
  rw [← LinearMap.range_eq_top, range_mulVecLin, e]
  exact (h.bc p).span _ (hf _ hp)

lemma columns_reg {A : X.TB I} (h : A.Neutral) (F : I → A.sheaf.Sections) (j) :
    A.Reg ((columns F).col j) :=
  h.reg_vec (F j)

lemma SectionTransition.framed (h : E.Neutral)
    {T : q.Λ → Matrix I I k} {H V : I → (dress U q E).sheaf.Sections}
    (t : SectionTransition (U := U) (q := q) T H V) :
    Framed U q.h_pos E T := by
  have ht : (dress U q E).Neutral := h.twist _
  refine ⟨columns H, columns V,
    ⟨columns_reg ht H,
      fun i => columns_unit (q := q) (i := W i) (F := H) ht (t.horizontal i)⟩,
    ⟨columns_reg ht V,
      fun i => columns_unit (q := q) (i := Y i) (F := V) ht (t.vertical i)⟩,
    t.vanishing, ?_⟩
  intro i p hp j k'
  obtain ⟨w,hw⟩ := t.expansion i _ hp k'
  have eq := congrArg ((dress U q E).coords.stalk p) hw
  simp only [LinearMap.map_smulₛₗ, map_pow, map_sub, map_sum, map_mul] at eq
  rw [Scheme.eval_rawR0]
  refine ⟨(dress U q E).coords.stalk p w j, ?_⟩
  change _ = ((p.ofOs ((spot U q (Y i) p.center).t) ^ q.l) • (dress U q E).coords.stalk p w) j
  rw [eq]
  simp only [transition, Matrix.mul_sum, Matrix.mul_smul]
  simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply,
    Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    map_sub, map_sum, map_mul, map_pow, Scheme.Hom.spR0_apply, Scheme.eval_rawR0, columns_at]
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    congrArg (_ * ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _))

end OAI.AlgebraicGeometry.FunctionFieldBSD.Carrier
