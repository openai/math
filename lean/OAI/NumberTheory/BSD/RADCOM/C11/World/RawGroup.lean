module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Guard
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Operations
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.C05.EI.Basic
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic

/-!
# Grouping a raw system

Repeating a letter a given number of times and viewing the word as a single
letter, we again get the same kind of object, including all laws and EI.
We verify this by viewing the operation on scalar words as
`Words.group` followed by `Words.pull` (separating quaternionic probes),
and proving EI via the real substitution induced by reassociating
coordinate sets.

Also includes the similar operation of passing from a singleton word
to the literal letter (`Raw.Valid.ei_letter`).
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet C11 Energy OAI.NumberTheory.HeckeWeil.AR

variable {I J σ : Type}

section
variable [Finite I] [Finite J]

-- As in Variation.Hessian (`select_eq_adj`).
theorem QMat.adj_select_equiv (e : I ≃ J) :
    (select e).adj = select e.symm := by
  classical
  apply QMat.ext; intro j i
  simp only [adj_apply, select_apply, Equiv.symm_apply_eq]
  split
  · next h => simp [h]
  · next h => simp [Ne.symm h]

theorem HMat.select_equiv (g : HMat J) (e : I ≃ J) :
    g.select e = g.pull (QMat.select e.symm) := by
  rw [← QMat.adj_select_equiv e, HMat.pull_adj, HMat.select]

/-- Quad identity on corresponding probes by coordinates. -/
theorem HMat.quad_select_equiv (g : HMat J) (e : I ≃ J)
    (x : QCol I) (y : QCol J) (h : ∀ i, x i () = y (e i) ()) :
    (g.select e).quad x = g.quad y := by
  have : QMat.select e.symm * x = y := by
    apply QMat.ext; rintro j ⟨⟩
    rw [QMat.select_mul_apply, h, Equiv.apply_symm_apply]
  rw [select_equiv, HMat.pull_quad, this]

end

variable {β : Beta}

section
variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private theorem surjReal (β : Beta) (e : I ≃ J) :
    (β.realSubst (QMat.select e)).Surj := by
  intro _ y
  refine ⟨QMat.coord ((QMat.select e).adj * (QMat.split I).vec y), ?_⟩
  change (β.realSubst _).act _ = y
  rw [Beta.realSubst_act, QMat.split_vec_coord, ← QMat.mul_assoc, QMat.select_mul_adj e.injective,
    QMat.one_mul, QMat.coord_split_vec]

theorem Deg.eiGood_select_equiv {L : Type*} [RankLat L] (d : Deg L (HMat J))
    {a : QEuler I} {b : QEuler J}
    (h : (d.map β.realify).EIGood (β.qe b)) (e : I ≃ J)
    (he : ∀ X Y, b (X.select e.symm) (Y.select e.symm) = a X Y) :
    (d.map (fun g => β.realify (g.select e))).EIGood (β.qe a) := by
  have ha : QEuler.pull (QMat.select e.symm) b = a := QEuler.ext he
  have p := h.pull (surjReal β e.symm)
  rw [Beta.realSubst_euler, ha] at p
  simp only [HMat.select_equiv, ← Beta.realSubst_pull]
  exact p

end

theorem C11.Corr.ext {U : Type} {c d : Corr U}
    (h : ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (p : I → U),
      c.val p = d.val p) : c = d := by
  cases c; cases d; congr
  funext _ _ _ _ p; exact h p

namespace QEuler
variable [Finite σ] [Fintype I] [Fintype J]

/-- Euler correction on a word in curried notation. -/
theorem word_combine (e : QEuler σ) (x y : I → QCol σ) :
    e.word I (combine x).cov (combine y).cov =
      ∑ i, e (x i).cov (y i).cov := by
  have hh (i : I) (x : I → QCol σ) :
      QMat.select (Prod.mk i) * combine x = x i :=
    QMat.ext fun _ _ => QMat.select_mul_apply ..
  simp only [word_cov, hh]

/-- Repeating words. -/
theorem word_prod (e : QEuler σ) (X Y : HMat (I × (J × σ))) :
    e.word (I × J) (X.select (Equiv.prodAssoc _ _ _))
      (Y.select (Equiv.prodAssoc _ _ _)) =
      (e.word J).word I X Y := by
  simp only [word_apply, Fintype.sum_prod_type, HMat.select_select]
  rfl

theorem word_unit (e : QEuler σ) (X Y : HMat σ) :
    e.word Unit (X.select Prod.snd) (Y.select Prod.snd) = e X Y := by
  rw [word_apply, Fintype.sum_unique, HMat.select_select, HMat.select_select]
  change e (X.select id) (Y.select id) = _
  rw [HMat.select_id, HMat.select_id]

theorem correction_val (e : QEuler σ) [DecidableEq I] [Nonempty I]
    (x : I → QCol σ) :
    e.correction.val x = ∑ i, e (x i).cov (x i).cov :=
  e.word_combine ..

theorem correction_group (e : QEuler σ) [DecidableEq J] [Nonempty J] :
    (e.word J).correction = (e.correction.group J).pull separate := by
  apply Corr.ext
  intro K _ _ _ p
  change (e.word J).correction.val p = e.correction.val (Function.uncurry (separate ∘ p))
  rw [correction_val, correction_val, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => e.word_combine (separate (p i)) (separate (p i))

end QEuler

variable {C : Sheet} [C.Tensor] {W : C.Ob}

namespace C11.Quat

variable [Finite σ] (w : Quat W σ)

theorem words_letter (x : QCol σ) :
    w.words.letter x = w.letter.map (fun g => g.quad x) := by
  change ((w.chart Unit).unword.map (fun g => g.quad (combine (fun _ : Unit => x)))) =
    ((w.chart Unit).unword.map (fun g => (g.select _).quad x))
  exact congrArg _ (funext fun g =>
    (g.quad_select_equiv (Word.unaryCoord σ) x _ (fun _ => rfl)).symm)

variable (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]

theorem group_words :
    (w.group J).words = (w.words.group J).pull separate := by
  apply Words.ext
  intro I _ _ _ p
  let c := (w.chart (I × J)).repart (W.wordGroup_on (.refl (I × J))) (W.wordGroup_iso _)
  change c.map (fun g => (g.select _).quad (combine p)) =
    c.map (fun g => g.quad (combine (Function.uncurry (separate ∘ p))))
  exact congrArg _ (funext fun g => g.quad_select_equiv _ _ _ (fun _ => rfl))

theorem group_restriction [Fintype I] [DecidableEq I] [Nonempty I]
    (p : I → QCol (J × σ)) :
    ((w.group J).words.chart p).Restriction
      (w.words.chart (Function.uncurry (separate ∘ p)))
      (fun A => Ob.Col.flatten A (.refl _)) := by
  rw [group_words]
  exact w.words.restriction_group _

variable {w}
variable [C.Length] [C.Rectangle] [C.Linear KB]

theorem Law.group (h : w.Law) : (w.group J).Law where
  law := by rw [group_words]; exact (h.law.group J).pull _
  spectator := by rw [group_words]; exact (h.spectator.group J).pull _ rfl
  scalars := by rw [group_words]; exact Words.Scalars.pull (Words.Scalars.group J h.scalars) _

theorem Law.group_letter (h : w.Law) (p : J → QCol σ) :
    ((w.group J).words.letter (combine p)).Same (w.words.chart p) := by
  rw [group_words, Words.pull_letter, separate_combine]
  exact h.law.group_letter J p

end C11.Quat

variable [C.Length] [C.Rectangle]

theorem Sheet.Ob.word_rk_one [C.ProductLength] (h : W.rk = 1)
    (I : Type) [Fintype I] : (W.word I).rk = 1 := by
  unfold word Finset.ten
  induction (Finset.univ (α := I)).toList with
  | nil => exact rk_one
  | cons i l ih => rw [List.map_cons, List.prod_cons, rk_mul, ih, h, one_mul]

namespace C11.Raw.Valid

variable [C.Complete] [C.Linear KB]
variable [Fintype σ] [DecidableEq σ]
variable {w : Raw W σ}

theorem ei_letter (h : w.Valid β) (A : W.Col) :
    ((w.realLetter β).lat A).EIGood (β.qe ((Nat.card A.I : ℝ) • w.e)) :=
  Deg.eiGood_select_equiv ((w.chart Unit).lat A.asWord)
    (h.ei Unit A.asWord) (Word.unaryCoord σ)
    (fun X Y => congrArg (fun z : ℝ => (Nat.card A.I : ℝ) * z) (w.e.word_unit X Y))

theorem group [C.ProductLength] (h : w.Valid β)
    (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] :
    (w.group J).Valid β where
  toLaw := h.toLaw.group J
  rk := Ob.word_rk_one h.rk J
  total := by
    change (w.toQuat.group J).words.ZeroTotal
    rw [Quat.group_words]
    exact Words.ZeroTotal.pull (Words.ZeroTotal.group J h.total) _
  symmetric := h.symmetric.word
  ei I _ _ _ A :=
    Deg.eiGood_select_equiv ((w.chart (I × J)).lat (A.flatten (.refl _)))
      (h.ei _ _) (Equiv.prodAssoc _ _ _).symm
      (fun X Y => congrArg (fun z : ℝ => (Nat.card A.I : ℝ) * z) (w.e.word_prod X Y))

theorem ei_letter_single (h : w.Valid β) :
    (w.realLetter β).single.EIGood (β.qe w.e) := by
  have h' := h.ei_letter W.oneCol
  rwa [show (Nat.card W.oneCol.I : ℝ) = 1 from by change (Nat.card Unit : ℝ) = 1; simp,
    one_smul] at h'

theorem group_letter (h : w.Valid β) {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    (p : J → QCol σ) :
    ((w.group J).words.letter (combine p)).Same (w.words.chart p) :=
  h.toLaw.group_letter _ p

end C11.Raw.Valid
end OAI.NumberTheory.BSD.RADCOM
