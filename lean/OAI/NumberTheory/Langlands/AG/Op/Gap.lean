module

public import OAI.NumberTheory.Langlands.AG.BlowupDefect
public import OAI.NumberTheory.Langlands.AG.Cancel

/-!
# A single-cut defect formula

Variant of blowup_defect, with the two wings glued. Conclude an equation
on their union with no cover. This version also works in rank-zero-center-
codimension degeneracies.
-/

@[expose] public section

noncomputable section
open CategoryTheory Limits
namespace OAI.NumberTheory.Langlands.AG.Op

variable {S : Type 1} [Category.{1} S] [BM S] [Biv S] [HasPullbacks S]
  {X P E : S} {f : P ⟶ X} {j : E ⟶ P}

/-- Defect upon hitting an op with the projector. -/
def Gap (μ : Op f) (J : Op j) : Prop :=
  ∀ ⦃ZX ZP ZE : S⦄ ⦃z : ZX ⟶ X⦄ ⦃zp : ZP ⟶ P⦄ ⦃ze : ZE ⟶ E⦄ ⦃fz : ZP ⟶ ZX⦄ ⦃jz : ZE ⟶ ZP⦄,
    BRep z → ∀ (sf : IsPullback fz zp z f) (sj : IsPullback jz ze zp j)
    ⦃a : Op zp⦄ ⦃k : ℤ⦄, a.HasDegree k →
    ∃ κ : Op ze, κ.HasDegree (k-1) ∧
      a = (μ.cutPush sf a).base sf + J.cutPush sj κ

/-- Universal defect, stable under all base change. -/
def UGap (μ : Op f) (J : Op j) : Prop :=
  ∀ ⦃X' P' E' : S⦄ ⦃x : X' ⟶ X⦄ ⦃p : P' ⟶ P⦄ ⦃e : E' ⟶ E⦄
    ⦃f' : P' ⟶ X'⦄ ⦃j' : E' ⟶ P'⦄
    (sf : IsPullback p f' f x) (sj : IsPullback e j' j p), Gap (μ.base sf) (J.base sj)

lemma UGap.base {μ : Op f} {J : Op j} (h : UGap μ J)
    {X' P' E' : S} {x : X' ⟶ X} {p : P' ⟶ P} {e : E' ⟶ E}
    {f' : P' ⟶ X'} {j' : E' ⟶ P'}
    (sf : IsPullback p f' f x) (sj : IsPullback e j' j p) : UGap (μ.base sf) (J.base sj) := by
  intro _ _ _ _ _ _ _ _ sf' sj'
  rw [base_base, base_base]
  exact h _ _

variable
  {ZX ZP ZE : S} {z : ZX ⟶ X} {zp : ZP ⟶ P} {ze : ZE ⟶ E}
  {fz : ZP ⟶ ZX} {jz : ZE ⟶ ZP}

lemma cutPush_base_add {μ : Op f} {J : Op j} (rz : BRep z) (pf : BProper f) (pj : BProper j)
    (sf : IsPullback fz zp z f) (sj : IsPullback jz ze zp j)
    (norm : μ.post f (Category.comp_id f) = (1 : A X))
    (ann : μ.thenAs J rfl = 0) (β : Op z) (κ : Op ze) :
    μ.cutPush sf (β.base sf + J.cutPush sj κ) = β := by
  change μ.sweep fz sf.w _ = _
  rw [map_add, sweep_cutPush μ J κ pf.rep rz (rz.base sf) pj (pf.base sf.flip) rfl sj _ rfl
    (sj.paste_horiz sf).w, ann]
  change μ.cutPush sf _ + _ = β
  rw [cutPush_of_base rz pf, norm, capIn_one rz]
  simp [sweep]

variable {C : S} {i : C ⟶ X} {q : E ⟶ C}

lemma gap_of_glue {μ : Op f} {J : Op j} (pf : BProper f) (pj : BProper j)
    (sq : IsPullback j q f i) (glue : OpGlueSquare j q f i)
    (mj : IsPullback (𝟙 E) (𝟙 E) j j)
    (norm : μ.post f (Category.comp_id f) = (1 : A X)) (ann : μ.thenAs J rfl = 0)
    (dJ : J.HasDegree 1) {ξ : A E} (dξ : Op.HasDegree ξ 1) (selfJ : J.base mj = -ξ)
    {Q : Op q} {m : ℕ} (pos : 0 < m) (strong : Q.Strong (1-m))
    (proj : Q.ProjLaw ξ m) : Gap μ J := by
  intro ZX ZP ZE z zp ze fz jz rz sf sj a k da
  let si := IsPullback.of_hasPullback z i
  let qz := si.lift (jz ≫ fz) (ze ≫ q) (by rw [(sj.paste_horiz sf).w, sq.w, Category.assoc])
  have e : jz ≫ fz = qz ≫ pullback.fst _ _ := si.lift_fst .. |>.symm
  have sp : IsPullback qz ze (pullback.snd z i) q :=
    .of_right (by rw [← e, ← sq.w]; exact sj.paste_horiz sf) (si.lift_snd ..) si
  obtain ⟨b, κ, db, dk, eq⟩ := proj.mod_hyperplane pos strong dξ (rz.base si) sp (da.base sj)
  have da' : (a - J.cutPush sj κ).HasDegree k := by
    apply (graded zp k).sub_mem da
    rw [show k = 1 + (k-1) by omega]
    exact dJ.cutPush dk sj
  obtain ⟨β, _, hb, _⟩ := glue rz sj sp sf si e da' db (by
    rw [base_sub, eq, cutPush_base (rz.base sf) pj _ _ _ mj, selfJ, capIn_neg,
      sub_neg_eq_add, sub_add_cancel])
  refine ⟨κ, dk, ?_⟩
  rw [← eq_sub_iff_add_eq.mp hb, cutPush_base_add rz pf pj sf sj norm ann]


lemma cutPush_eval [Good X] [Good P] (μ : Op f) (pf : BProper f) (rz : BRep z)
    (s : IsPullback fz zp z f) (a : Op zp) (x : CH X) :
    (μ.cutPush s a).eval x = push fz (a.eval (μ.eval x)) := by
  rw [cutPush, post_eval _ (pf.base s.flip) rz, thenOp, thenAs_eval _ _ _ (rz.base s)]

/-- Homological recovery by applying the defect to a relative graph. -/
lemma Gap.recover [ProperCancel S] [Good X] [Good P]
    {μ : Op f} {J : Op j} (h : Gap μ J) (pf : BProper f) (pj : BProper j)
    (x : CH P) (hx : J.eval x = 0) :
    μ.eval (push f x) = x := by
  have := pj.rep.source
  let t := IsPullback.of_hasPullback f f
  let d := t.lift (𝟙 _) (𝟙 _) rfl
  have d₁ : d ≫ pullback.fst _ _ = 𝟙 _ := t.lift_fst ..
  let a := (unit _).post d (t.lift_snd ..)
  have p := pf.base t.flip
  have pd : BProper d := .of_comp (by rw [d₁]; exact .id _) p.rep
  have := p.rep.source
  have diag (y : CH P) : push (pullback.fst f f) (a.eval y) = y := by
    rw [show a = (unit _).post d (t.lift_snd ..) from rfl, post_eval _ pd (pf.rep.base t),
      ← push_comp pd p, d₁, push_id, unit_eval]
  let r := IsPullback.of_hasPullback (pullback.snd f f) j
  obtain ⟨κ,_,eq⟩ := h pf.rep t r (a := a) ((unit_degree _).post _)
  have ev : a.eval x = ((μ.cutPush t a).base t).eval x + (J.cutPush r κ).eval x :=
    by simpa only [eval, add_act, LinearMap.add_apply] using congrArg (fun u => (u : Op _).eval x) eq
  rw [cutPush_eval J pj (pf.rep.base t), hx, map_zero, map_zero, add_zero] at ev
  calc
    _ = (μ.cutPush t a).eval (push f x) := by rw [cutPush_eval μ pf pf.rep, diag]
    _ = x := by rw [eval_push_base _ pf t, ← ev, diag]

end OAI.NumberTheory.Langlands.AG.Op
