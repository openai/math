module

public import OAI.NumberTheory.Langlands.AR.Defs
public import OAI.NumberTheory.Langlands.Win.WinReverse
import OAI.NumberTheory.Langlands.AR.Basic
import OAI.NumberTheory.Langlands.AF.AFProdSb

/-! # Opposite arithmetic system

Specializations correspond with negated and reversed endpoints.
Degree at a cut = negative degree of the corresponding quotient —
that is, previous degree at annihilator minus previous total degree.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.AR

variable {I : Type} {n : I → ℝ} (R : AR n)

namespace Reverse

abbrev win (v : I) : AF R.C.op (Win (R.L v).op) :=
  (R.win v).op.seq (Win.reverse _)

variable (v : I) {X Y : R.C.op}

def sp (U : Sb (R.gen.op X)) (a b : ℝ) : Sb (win R v X a b) :=
  (R.sp v U.unop (-b) (-a)).op

lemma unop_sp (U : Sb (R.gen.op X)) (a b : ℝ) :
    (sp R v U a b).unop = R.sp v U.unop (-b) (-a) :=
  Sb.unop_op _

private lemma colength (U : Sb (R.gen.op X)) :
    (len R.G.op).sb U = len R.G (R.gen X.unop) - (len R.G).sb U.unop :=
  (congrArg _ (Sb.op_unop U).symm).trans (len_sb_op _)

lemma strict (U : Sb (R.gen.op X)) :
    Win.Strict (win R v X) (sp R v U) ((len _).sb U) where
  isSub := by
    intro _ _ _ _ h k
    rw [← Sb.unop_le_unop, Sb.unop_push, unop_sp, unop_sp]
    exact (Mor.gc _ ..).mp ((R.sp_strict v _).isSub (neg_le_neg k) (neg_le_neg h))
  pull h k := by
    rw [← Sb.unop_inj, Sb.unop_pull, unop_sp, unop_sp]
    exact (R.sp_strict v _).push (neg_le_neg k) (neg_le_neg h)
  push h k := by
    rw [← Sb.unop_inj, Sb.unop_push, unop_sp, unop_sp]
    exact (R.sp_strict v _).pull (neg_le_neg k) (neg_le_neg h)
  len {a b} h := by
    refine (len_sb_op (R.sp v U.unop (-b) (-a))).trans ?_
    erw [colength, (R.sp_strict ..).len (neg_le_neg h), (R.win_law ..).len (neg_le_neg h),
      neg_sub_neg, mul_sub]
    rfl

lemma natural (f : Mor X Y) {U V} (h : (R.gen.op.map f).push U ≤ V) (a b : ℝ) :
    (((win R v).map f).seg a b).push (sp R v U a b) ≤ sp R v V a b := by
  rw [← Sb.unop_le_unop, Sb.unop_push] at h ⊢
  rw [unop_sp, unop_sp]
  exact (Mor.gc _ ..).mp (R.sp_natural v f.unop ((Mor.gc _ ..).mpr h) _ _)

def bill (X : R.C.op) (U : Sb (R.gen.op X)) : EReal :=
  R.d X.unop U.unop + ↑(-R.deg X.unop)

lemma bdd (X : R.C.op) : ∃ r : ℝ, ∀ U, bill R X U ≤ r := by
  obtain ⟨r,h⟩ := R.d_bdd X.unop
  exact ⟨r + -R.deg X.unop, fun U => (add_le_add (h _) le_rfl).trans_eq (EReal.coe_add ..).symm⟩

lemma usc (U : Sb (R.gen.op X)) (r : ℝ) (h : bill R X U < r) :
    ∃ ε > 0, ∀ V, (len _).sbDist U V < ε → bill R X V < r := by
  have ex (V) : bill R X V < r ↔ R.d X.unop V.unop < ↑(r + R.deg X.unop) := by
    rw [bill,EReal.coe_neg,EReal.coe_add]
    exact EReal.sub_lt_iff (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))
  obtain ⟨ε,he,he'⟩ := R.d_usc _ _ _ ((ex U).mp h)
  refine ⟨ε,he,fun V hv => (ex V).mpr (he' _ ?_)⟩
  apply lt_of_eq_of_lt _ hv
  exact ((len R.G).sbDist_op U.unop V.unop).symm.trans
    (congrArg₂ _ (Sb.op_unop U) (Sb.op_unop V))

private lemma total (X : R.C.op) :
    bill R X ⊤ = ↑(-R.deg X.unop) := by
  rw [bill,Sb.unop_top]
  exact (congrArg (· + _) (R.d_bot _)).trans (zero_add _)

lemma iso (e : IsoA X Y) (U : Sb (R.gen.op X)) :
    bill R Y ((R.gen.op.map e.hom).push U) = bill R X U := by
  have h := R.d_iso e.unop.symm
  change ∀ S, R.d _ ((R.gen.iso e.unop.symm).hom.push S) = _ at h
  simp only [IsoA.push_eq_pull] at h
  have t := h ⊤
  rw [Mor.pull_top, ← R.coe_deg, ← R.coe_deg, EReal.coe_eq_coe_iff] at t
  rw [bill,bill,t,Sb.unop_push]
  exact congrArg (· + _) (h _)

lemma biprod (U : Sb (R.gen.op X)) (V : Sb (R.gen.op Y)) :
    bill R (bip X Y) ((R.gen.op.bipIso X Y).inv.push (U.prod V)) =
      bill R X U + bill R Y V := by
  have h := R.d_bip X.unop Y.unop
  simp only [← AF.prodSb_eq] at h
  have t := h ⊤ ⊤
  rw [AF.prodSb_top, ← R.coe_deg, ← R.coe_deg, ← R.coe_deg, ← EReal.coe_add,
    EReal.coe_eq_coe_iff] at t
  erw [← AF.prodSb_eq,bill,bill,bill,add_add_add_comm (R.d X.unop ..)]
  apply congrArg₂ (· + ·)
  · have he : (R.gen.op.prodSb U V).unop = R.gen.prodSb U.unop V.unop := by
      erw [R.gen.prodSb_eq_sup, AF.prodSb, Sb.unop_inf,Sb.unop_pull,Sb.unop_pull]
      rfl
    exact (congrArg _ he).trans (h ..)
  · exact (congrArg (fun x : ℝ => (↑(-x) : EReal)) t).trans
      (by rw [neg_add,EReal.coe_add])

private lemma spike (U V : Sb (R.gen.op X)) (a b : ℝ) :
    (len _).sb (sp R v U a b ⊓ sp R v V a b) - (len _).sb (sp R v (U ⊓ V) a b) =
    R.defect v (X := X.unop) U.unop V.unop (-b) (-a) := by
  erw [R.defect_eq_sup]
  change (len _).sb ((R.sp v U.unop _ _).op ⊓ (R.sp v V.unop _ _).op) -
    (len _).sb (R.sp v (U ⊓ V).unop _ _).op = _
  rw [← Sb.op_sup,len_sb_op,len_sb_op,Sb.unop_inf,sub_sub_sub_cancel_left]
  rfl

private lemma cash {a b c d e t : EReal} (h : a + b + c ≤ d + e) :
    a + t + (b + t) + c ≤ e + t + (d + t) := by
  rw [add_add_add_comm a,add_right_comm,add_add_add_comm e,add_comm e d]
  exact add_le_add h le_rfl

end Reverse

/-- Opposite arithmetic: on windows use reversal too. -/
@[instance_reducible] def op : AR n where
  n_pos := R.n_pos
  C := R.C.op
  G := R.G.op
  L v := (R.L v).op
  gen := R.gen.op
  win := Reverse.win R
  win_law v X := (R.win_law v X.unop).rev
  sp := Reverse.sp R
  sp_strict := Reverse.strict R
  sp_natural := Reverse.natural R
  d := Reverse.bill R
  d_bdd := Reverse.bdd R
  d_usc _ := Reverse.usc R
  d_top_ne_bot X := by rw [Reverse.total]; exact EReal.coe_ne_bot _
  d_bot X := by
    rw [Reverse.bill,Sb.unop_bot]
    change R.d X.unop ⊤ + _ = _
    rw [← R.coe_deg, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
  d_iso := Reverse.iso R
  d_bip _ _ := Reverse.biprod R
  angle X U V s a b := by
    simp only [Reverse.spike, Reverse.bill, Sb.unop_sup, Sb.unop_inf]
    exact Reverse.cash
      (R.angle_defect (X := X.unop) U.unop V.unop s (fun i => -b i) (fun i => -a i))

lemma op_d (X : R.op.C) (U) :
    R.op.d X U = R.d X.unop U.unop + ↑(-R.deg X.unop) := rfl

lemma op_deg (X : R.op.C) : R.op.deg X = -R.deg X.unop :=
  EReal.coe_eq_coe_iff.mp ((R.op.coe_deg _).trans (Reverse.total R X))

lemma op_sp (v : I) {X : R.C} (U : Sb (R.gen X)) (a b : ℝ) :
    R.op.sp v (X := X.op) U.op a b = (R.sp v U (-b) (-a)).op :=
  congrArg (fun u => (R.sp v u (-b) (-a)).op) U.unop_op

end OAI.NumberTheory.Langlands.AR
