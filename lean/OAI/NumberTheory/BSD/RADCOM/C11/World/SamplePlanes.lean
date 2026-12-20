module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Sample
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Translate
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Plane
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.Grade
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.OfChain

/-!
# Plane worlds attached to a sample

* `s.plane`: take plane probes using the matrix A and phases,
  on the raw system.
* `s.fil`: canonical filtration of the chain; `s.gr`: graded letter.
* `s.unc`, `s.cen`: grade this plane, respectively with no shift
  and with centering. On each word the grading is via `s.fil.power`.
  Centering shift = **negative** `s.wordG`, a block-diagonal
  concatenation of the grade means on the letter.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Sample
open Energy Sheet

variable {C : Sheet} [C.Tensor] {β : Beta}
variable (s : Sample C β)
variable {I : Type} [Fintype I]

def wordProbe (q : I → UQuat) :
    (I × Fin 2 → ℝ) →ₗ[ℝ] QCol (I × s.σ) where
  toFun x := combine (PProbe.image s.A ∘ PProbe.arr q x)
  map_add' x y := by
    apply QMat.ext; rintro ⟨i,a⟩ k
    have ha : (fun j => (x+y) (i,j)) = (fun j => x (i,j)) + (fun j => y (i,j)) := rfl
    simp [PProbe.image, PProbe.arr, ha, QMat.add_mul, -Pi.add_apply]
  map_smul' c x := by
    apply QMat.ext; rintro ⟨i,a⟩ k
    have ha : (fun j => (c • x) (i,j)) = c • (fun j => x (i,j)) := rfl
    simp [PProbe.image, PProbe.arr, ha, -Pi.smul_apply]

variable [DecidableEq I]

def wordSubst (q : I → UQuat) :
    β.Subst ((I × s.σ) × Fin 4) (I × Fin 2) :=
  Subst.ofLinear β (QMat.coord.comp (s.wordProbe q))

def plane : Plane β s.W where
  chart I _ _ _ := (s.raw.real β I).map fun g q => (s.wordSubst q).pull g

theorem wordSubst_act (q : I → UQuat) (x : I × Fin 2 → ℝ) :
    (s.wordSubst q).act x = QMat.coord (combine (PProbe.image s.A ∘ PProbe.arr q x)) := by
  rw [wordSubst, Subst.act_ofLinear]
  rfl

theorem plane_probe [Nonempty I] (q : I → UQuat) (x : I × Fin 2 → ℝ) :
    s.plane.probe q x = s.raw.words.chart (PProbe.image s.A ∘ PProbe.arr q x) := by
  change (s.raw.chart I).map (fun g => ((s.wordSubst q).pull (β.realify g)).quad x) =
    (s.raw.chart I).map (fun g => g.quad _)
  simp only [Subst.quad_pull, wordSubst_act, Beta.realify_quad_coord]

theorem plane_words [Nonempty I] (p : I → PProbe) :
    s.plane.words.chart p = s.raw.words.chart (PProbe.image s.A ∘ p) :=
  s.plane_probe (PProbe.qs p) (PProbe.xs p)

theorem plane_words_letter (p : PProbe) :
    s.plane.words.letter p = s.raw.words.letter (PProbe.image s.A p) := by
  rw [Words.letter, Words.letter, plane_words]; rfl

variable [C.Ab]

def fil : C.Fil s.chain.ι := s.chain.toFil

@[simp] theorem fil_base : s.fil.base = s.W := rfl

abbrev gr : C.Ob := s.fil.gr

variable [C.Length]

def unc : Plane β s.gr where
  chart I _ _ _ := Chart.grade (s.fil.power I) (s.plane.chart I) 0

variable [C.Complete]

def wordG (x : I → s.chain.ι) : β.Form (I × Fin 2) :=
  Form.word (s.g ∘ x)

def cen : Plane β s.gr where
  chart I _ _ _ := Chart.grade (s.fil.power I) (s.plane.chart I)
    (fun x _ => -s.wordG x)

def shift (p : PProbe) (j : s.chain.ι) : ℝ :=
  -(s.g j).quad p.x

end OAI.NumberTheory.BSD.RADCOM.C11.Sample
