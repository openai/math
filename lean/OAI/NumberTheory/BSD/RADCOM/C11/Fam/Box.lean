module
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Merge
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Robust
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Tensor
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Twist
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Naturality
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.GoodBasic
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Box
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Tensor

/-!
# Tensor compatibility of operator families

For two good evaluations joined to a third one along suitable coordinate
maps, if the base identification is an isometry in a box of charts,
so is the identification on a cylinder (pullback) bundle.
Indeed, generic presentation compatibility comes from the spot maps,
and the box preserves tight presentations.

Thus for an external product of lines, we can first compare on the left,
then on the right (relative to the new bases given by evaluation on the
first line). The twist law gives the composite identification.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11
open AG Sheet CategoryTheory

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Biexact] [C.Length]
variable {S₁ S₂ S : Shell C} {c₁ : Chart S₁ ℝ} {c₂ : Chart S₂ ℝ} {c : Chart S ℝ}
variable {b : S₁.Box S₂ S}
variable {F₁ : S₁.F} {F₂ : S₂.F} {F : S.F}
variable {W₁ W₂ W : C.Ob}
variable {ι : Type} [Fintype ι] {s t : C.Stack ι}

namespace Exhibits

variable [C.Reg] {m n : Type} [Fintype m] [Fintype n]
variable (hb : c₁.Boxed c₂ c b) (h₁ : c₁.Law) (h₂ : c₂.Law) (h : c.Law)
include hb h₁ h₂ h

private theorem spectator_right {G : S₁.F} {J : Matrix n m W₁.End} {D : Matrix ι m W₁.End}
    (e : Exhibits c₁ F₁ J D s G) (ok : S₂.Ok F₂) (eta : S₂.η F₂ = W₂) :
    Exhibits c (b.box F₁ F₂) (J.map (W₁.endRight W₂)) (D.map (W₁.endRight W₂))
      (s.tensorRight W₂) (b.box G F₂) := by
  subst W₂
  obtain ⟨r, t, A, B, hr, ht, st, j, mo, p, ep⟩ := e.pres
  refine ⟨by simp [e.eta], fun _ => by simp [e.parts],
    r.tensorRight (S₂.η F₂), t.tensorRight _, b.box A F₂, b.box B F₂,
    by simp [hr], by simp [ht], hb.stable_tensorRight h₁ h₂ h st ok, ?_⟩
  rw [r.tensorRight_opMat t hr ht, r.tensorRight_opMat s hr e.parts]
  have i := h₂.isom_id ok
  exact ⟨hb.tight h₁ h₂ h j i.toTight, mo.mul i.iso.mono,
    hb.tight h₁ h₂ h p i.toTight, ep.mul i.iso.epi⟩

private theorem spectator_left {G : S₂.F} {J : Matrix n m W₂.End} {D : Matrix ι m W₂.End}
    (e : Exhibits c₂ F₂ J D s G) (ok : S₁.Ok F₁) (eta : S₁.η F₁ = W₁) :
    Exhibits c (b.box F₁ F₂) (J.map (W₂.endLeft W₁)) (D.map (W₂.endLeft W₁))
      (s.tensorLeft W₁) (b.box F₁ G) := by
  subst W₁
  obtain ⟨r, t, A, B, hr, ht, st, j, mo, p, ep⟩ := e.pres
  refine ⟨by simp [e.eta], fun _ => by simp [e.parts],
    r.tensorLeft (S₁.η F₁), t.tensorLeft _, b.box F₁ A, b.box F₁ B,
    by simp [hr], by simp [ht], hb.stable_tensorLeft h₁ h₂ h ok st, ?_⟩
  rw [r.tensorLeft_opMat t hr ht, r.tensorLeft_opMat s hr e.parts]
  have i := h₁.isom_id ok
  exact ⟨hb.tight h₁ h₂ h i.toTight j, i.iso.mono.mul mo,
    hb.tight h₁ h₂ h i.toTight p, i.iso.epi.mul ep⟩

end Exhibits

namespace Op.Joins

variable [C.Ab] {k : Type} [Field k] [C.Linear k] {X Y Z : Space k}
variable {q₁ : S₁.Shapes} {q₂ : S₂.Shapes} {q : S.Shapes}
variable {P : Op W₁ X} {Q : Op W₂ Y} {R : Op W Z}
variable {l : Z ⟶ X} {r : Z ⟶ Y} {f : C.Arr}
variable (j : P.Joins Q R l r f) (bx : c₁.Boxed c₂ c b)
include bx

/-- Isometry for a bundle pulled from the left block. -/
theorem isom_obj_left [DecidableEq ι]
    (h₁ : P.Good c₁ q₁ F₁) (l₂ : c₂.Law) (h : R.Good c q F)
    (ok : S₂.Ok F₂) (eta : S₂.η F₂ = W₂)
    (hf : c.Isom (b.box F₁ F₂) F f)
    (hs : ∀ i, s.part i = W₁) (ht : ∀ i, t.part i = W)
    {U : Bundle X ι} {e} (he : P.Frame U e) :
    c.Isom (b.box (P.obj q₁ F₁ s U e) F₂)
      (R.obj q F t (U.pull l) (e.map j.left.comap))
      ((s.tensorRight W₂).diag t fun _ => f) := by
  obtain ⟨D, hD⟩ := h₁.presentable U
  exact ((h₁.exhibits hs hD (P.frame_spec _) he).spectator_right bx h₁.law l₂ h.law ok eta).isom_diag
    h.law (h.exhibits_pull ht j.left hD (P.frame_spec _) he) hf
    (fun i j' => j.natural_left (P.readMat _ _ D.j i j'))
    (fun i j' => j.natural_left (P.readMat _ _ D.p i j'))

/-- Isometry for a bundle pulled from the right block. -/
theorem isom_obj_right [DecidableEq ι]
    (l₁ : c₁.Law) (h₂ : Q.Good c₂ q₂ F₂) (h : R.Good c q F)
    (ok : S₁.Ok F₁) (eta : S₁.η F₁ = W₁)
    (hf : c.Isom (b.box F₁ F₂) F f)
    (hs : ∀ i, s.part i = W₂) (ht : ∀ i, t.part i = W)
    {U : Bundle Y ι} {e} (he : Q.Frame U e) :
    c.Isom (b.box F₁ (Q.obj q₂ F₂ s U e))
      (R.obj q F t (U.pull r) (e.map j.right.comap))
      ((s.tensorLeft W₁).diag t fun _ => f) := by
  obtain ⟨D, hD⟩ := h₂.presentable U
  exact ((h₂.exhibits hs hD (Q.frame_spec _) he).spectator_left bx l₁ h₂.law h.law ok eta).isom_diag
    h.law (h.exhibits_pull ht j.right hD (Q.frame_spec _) he) hf
    (fun i j' => j.natural_right (Q.readMat _ _ D.j i j'))
    (fun i j' => j.natural_right (Q.readMat _ _ D.p i j'))

variable {L : Line X} {M : Line Y} {x : P.aff.Fn} {y : Q.aff.Fn} {z : R.aff.Fn}

/-- Isometry for the left cylinder; doesn't require anything of Q. -/
theorem isom_left
    (h₁ : P.Good c₁ q₁ F₁) (l₂ : c₂.Law) (h : R.Good c q F)
    (ok : S₂.Ok F₂) (eta : S₂.η F₂ = W₂)
    (hf : c.Isom (b.box F₁ F₂) F f) (hx : P.LFrame L x) :
    c.Isom (b.box (P.objL q₁ F₁ L x) F₂)
      (R.objL q F (L.pull l) (j.left.comap x)) f := by
  have hi := j.isom_obj_left bx h₁ l₂ h ok eta hf
    (s := .single W₁) (t := .single W) (U := L.bundle)
    (fun _ => rfl) (fun _ => rfl) hx.bundle
  rw [show (Stack.single W₁).tensorRight W₂ = .single (W₁ * W₂) by
        ext <;> simp [Sheet.Tensor.id_mul],
    diag_singleton j.on] at hi
  exact hi

/-- Isometry for the right cylinder; doesn't require anything of P. -/
theorem isom_right
    (l₁ : c₁.Law) (h₂ : Q.Good c₂ q₂ F₂) (h : R.Good c q F)
    (ok : S₁.Ok F₁) (eta : S₁.η F₁ = W₁)
    (hf : c.Isom (b.box F₁ F₂) F f) (hy : Q.LFrame M y) :
    c.Isom (b.box F₁ (Q.objL q₂ F₂ M y))
      (R.objL q F (M.pull r) (j.right.comap y)) f := by
  have hi := j.isom_obj_right bx l₁ h₂ h ok eta hf
    (s := .single W₂) (t := .single W) (U := M.bundle)
    (fun _ => rfl) (fun _ => rfl) hy.bundle
  rw [show (Stack.single W₂).tensorLeft W₁ = .single (W₁ * W₂) by
        ext <;> simp [Sheet.Tensor.id_mul],
    diag_singleton j.on] at hi
  exact hi

variable (h₁ : P.Good c₁ q₁ F₁) (h₂ : Q.Good c₂ q₂ F₂)
include h₁ h₂

theorem isom_prod
    (h : R.Robust c q F) (hf : c.Isom (b.box F₁ F₂) F f)
    (hx : P.LFrame L x) (hy : Q.LFrame M y) :
    c.Isom (b.box (P.objL q₁ F₁ L x) (Q.objL q₂ F₂ M y))
      (R.objL q F (L.pull l + M.pull r) (j.left.comap x * j.right.comap y)) f := by
  have i := j.isom_left bx h₁ h₂.law h.good h₂.ok h₂.eta hf hx
  have i' := j.isom_right bx h₁.law h₂ (h.twist (j.left.lframe hx)).good
    (h₁.ok_objL hx) h₁.eta_objL i hy
  exact i'.change_tgt h.good.law
    (h.isom_objL_twist (j.left.lframe hx) (j.right.lframe hy))

/-- On split lines the natural merge arrow is an isometry. -/
theorem isom_line
    (h : R.Robust c q F) (hf : c.Isom (b.box F₁ F₂) F f)
    (hx : P.LFrame L x) (hy : Q.LFrame M y)
    (hz : R.LFrame (L.pull l + M.pull r) z) :
    c.Isom (b.box (P.objL q₁ F₁ L x) (Q.objL q₂ F₂ M y))
      (R.objL q F (L.pull l + M.pull r) z) (j.mergeLine x y z) :=
  (h.good.isom_change_line (j.merge_lframe hx hy) hz).comp h.good.law
    (j.isom_prod bx h₁ h₂ h hf hx hy)

end Op.Joins
end OAI.NumberTheory.BSD.RADCOM.C11
