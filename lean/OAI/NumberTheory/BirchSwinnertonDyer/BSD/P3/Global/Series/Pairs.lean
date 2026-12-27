module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Entropy

/-!
# Cohomology inequalities for nested pairs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]
variable {X Y Z : C} {A : Act σ X} {B : Act σ Y}

variable {S : Series σ} {t : Stats C}

namespace Series

variable {U V : Subobject X}
variable {ι : Type} [Fintype ι]
variable [Uncountable I] [S.Bond C]

section
variable (S) (m : Mass C)

theorem f_grade_cut {r : Rows ι Y X} (a : A.Valid ∅) (b : B.Valid ∅)
    (u : A.Inv ∅ U) (v : A.Inv ∅ V) (h : r.Aligns B A ∅) (j) :
    S.f m (B.grade (r.cut U) (r.cut V)) j = Fintype.card ι * S.f m (A.grade U V) j := by
  unfold Act.grade Subobject.grade
  rw [(r.matches_proj U).push]
  have q := h.quot u
  have w := v.push u.proj
  exact S.f_rows ((b.quot (h.cut u)).sub (q.cut w)) ((a.quot u).sub w) (q.sub w) j

theorem f_grade_top (a : A.Valid ∅) (u : A.Inv ∅ U) (j) :
    S.f m (A.grade U ⊤) j = S.f m (A.quot U) j := by
  exact S.f_iso (i := asIso (U.gradeι ⊤)) (a.grade u .top) (u.gradeι .top) j

theorem f_grade_self (a : A.Valid ∅) (u : A.Inv ∅ U) (j) :
    S.f m (A.grade U U) j = 0 :=
  S.f_zero m (a.grade u u) (m.ext.len_of_isZero (by rw [Subobject.isZero_grade_iff])) j

end

namespace Exact

variable (ex : S.Exact t.r A)
include ex

theorem grade_pair {U' V'}
    (u : A.Inv ∅ U) (v : A.Inv ∅ V) (e : U ≤ V)
    (u' : A.Inv ∅ U') (v' : A.Inv ∅ V') (e' : U' ≤ V') (j) :
    S.f t.e (A.grade U V) j + S.f t.e (A.grade U' V') j ≤
      S.f t.e (A.grade (U ⊓ U') (V ⊓ V')) j + S.f t.e (A.grade (U ⊔ U') (V ⊔ V')) j := by
  rw [← (ex.grade u v e).f_plus (ex.grade u' v' e')]
  exact (((ex.grade u v e).plus (ex.grade u' v' e')).les
    (u.short_grade_lattice v e u' v' e')).mid j

theorem grade_push {g : X ⟶ Y}
    (u : A.Inv ∅ U) (v : A.Inv ∅ V) (e : U ≤ V) (h : A.Eqv B ∅ g) (j) :
    S.f t.e (A.grade U V) j ≤
      S.f t.e (A.grade (U ⊓ kernelSubobject g) (V ⊓ kernelSubobject g)) j +
      S.f t.e (B.grade (U.push g) (V.push g)) j :=
  ((ex.grade u v e).les (u.short_grade_push v e h)).mid j

theorem grade_rows {r : Rows ι X Y}
    (u : A.Inv ∅ U) (v : A.Inv ∅ V) (e : U ≤ V) (h : r.Aligns A B ∅) (j) :
    S.f t.e (A.grade U V) j ≤ ∑ i, S.f t.e (B.grade (r.part i U) (r.part i V)) j := by
  let d (k) := S.f t.e (A.grade (U ⊓ r.vanish k) (V ⊓ r.vanish k)) j
  have eq : S.f t.e (A.grade U V) j = d 0 - d (Fintype.card ι) := by
    unfold d
    rw [r.vanish_zero, r.vanish_last, inf_top_eq, inf_top_eq, inf_bot_eq, inf_bot_eq,
      S.f_grade_self t.e ex.valid .bot, sub_zero]
  rw [eq, steps]
  refine Finset.sum_le_sum fun i _ => sub_le_iff_le_add'.mpr ?_
  unfold d
  rw [r.vanish_succ, ← inf_assoc, ← inf_assoc]
  exact ex.grade_push (u.inf (h.vanish _)) (v.inf (h.vanish _)) (inf_le_inf e le_rfl)
    (h.π _) j

theorem quot_pair (u : A.Inv ∅ U) (v : A.Inv ∅ V) (j) :
    S.f t.e (A.quot U) j + S.f t.e (A.quot V) j ≤
      S.f t.e (A.quot (U ⊓ V)) j + S.f t.e (A.quot (U ⊔ V)) j := by
  have e := ex.grade_pair u .top le_top v .top le_top j
  rw [inf_idem, sup_idem, S.f_grade_top t.e ex.valid u, S.f_grade_top t.e ex.valid v,
    S.f_grade_top t.e ex.valid (u.inf v), S.f_grade_top t.e ex.valid (u.sup v)] at e
  exact e

theorem quot_rows {r : Rows ι X Y} (b : B.Valid ∅)
    (u : A.Inv ∅ U) (h : r.Aligns A B ∅) (j) :
    S.f t.e (A.quot U) j ≤ ∑ i, S.f t.e (B.quot (r.part i U)) j := by
  rw [← S.f_grade_top t.e ex.valid u]
  refine (ex.grade_rows u .top le_top h j).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [← r.cut_top, r.part_cut]
  exact S.f_grade_top t.e b (h.part u _) j

end Exact
end Series

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
