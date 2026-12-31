module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Soundstage
public import OAI.NumberTheory.Langlands.ProofProjection
import OAI.NumberTheory.Langlands.JensenMarks

/-!
# Ports for literal jets

The stack projections and injections, and reading formulas at spots.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

namespace Shelf

open CategoryTheory.Langlands

open BLine BF BL Set Theater Rack
open scoped Ac

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}]
  {p : ℕ} [Fact p.Prime]
  {d : Shelf p (BF C)} {S : StudyOf p} {U V : Region p}
  {g : Gens (FB.system C) (Ground p)}

lemma Projects.plays {X Y : Block} {a : PosReal} {F : Fountain p X Y}
    {h : FB.Active (d.obj a X)} {k : FB.Active (d.obj a Y)} {f}
    (w : d.Projects S U a F h k f) (tv : (d.theater S U g).Valid) :
    (d.theater S U g).Plays f := by
  refine Player.plume ⟨_, fun z _ => w.bound z⟩ (fun n => ?_)
  obtain ⟨_, x, e, i, eq⟩ := w.graph n
  rw [funext eq]
  exact ((tv.joint _ tv.isOpen subset_rfl).markOn
    (show x ∈ (d.theater S U g).gens U _ from Or.inl e)).act i

namespace Ready

variable [Subsingleton (Eval C)] (r : d.Ready) (a : PosReal) {n : ℕ}

section
omit [SemTensor C] [TailTensor C] [LMS.CompletionTheory]
include r

lemma jet_active : FB.Active (d.obj a .short) :=
  active r a (show (0 : ℝ) < 1 from zero_lt_one)

lemma stack_active (hn : 0 < n) : FB.Active (d.obj a (copies n)) :=
  active r a (show 0 < (n : ℝ) * 1 by positivity)

end

abbrev jet : Row (FB C) := (r.jet_active a).row
abbrev stack (hn : 0 < n) := (r.stack_active a hn).row

omit [LMS.CompletionTheory]

lemma jet_dim : (r.jet a).dim = 1 :=
  r.rank_eq a _

@[expose] def pin (hn : 0 < n) (i : Fin n) : Wire (r.stack a hn) (r.jet a) :=
  d.arrow a ((Ink.id _).row i)

@[expose] def plug (hn : 0 < n) (i : Fin n) : Wire (r.jet a) (r.stack a hn) :=
  d.arrow a ((Ink.id _).col i)

@[expose] def note (D : Soundstage p) (z w : Ground p) : Wire (r.jet a) (r.jet a) :=
  d.arrow a (D.read z w).pull

lemma pin_bound (hn : 0 < n) (i : Fin n) : Bound (r.pin a hn i) 0 := by
  rw [pin, ← mul_zero (a : ℝ)]
  exact r.bound a (.submatrix .id _ _) (.submatrix .id _ _)

lemma plug_bound (hn : 0 < n) (i : Fin n) : Bound (r.plug a hn i) 0 := by
  rw [plug, ← mul_zero (a : ℝ)]
  exact r.bound a (.submatrix .id _ _) (.submatrix .id _ _)


private lemma inv_zero :
    Function.invFun (algebraMap (QpBar p) (Cp p)) 0 = 0 := by
  simpa using Function.leftInverse_invFun (algebraMap (QpBar p) (Cp p)).injective 0

lemma note_id {D : Soundstage p} {z} (h : D.read z z = .id _) :
    r.note a D z z = aid _ := by
  have i : Function.invFun (algebraMap (QpBar p) (Cp p)) 1 = 1 := by
    simpa using Function.leftInverse_invFun (algebraMap (QpBar p) (Cp p)).injective 1
  have k : (D.read z z).pull = Ink.id .short := by
    ext
    simp only [h, Ink.pull, Matrix.map_apply, Ink.id, Matrix.one_apply]
    split <;> simp only [i, inv_zero]
  rw [note, k]
  exact (r.law a).id _

lemma note_zero {D : Soundstage p} {z w} (h : D.read z w = 0) :
    r.note a D z w = 0 := by
  have k : (D.read z w).pull = 0 := by
    ext
    simp [Ink.pull, h, inv_zero]
  rw [note, k]
  exact (r.law a).zero ..

private lemma pin_ink (i : Fin n) (M : Ink .short (copies n) (QpBar p)) :
    M.seq ((Ink.id _).row i) = M.row i := by
  ext l y x
  exact congrArg (fun N : Matrix _ _ _ => N (i, y) x) (Matrix.one_mul (M l))

private lemma plug_ink (i : Fin n) (M : Ink (copies n) .short (QpBar p)) :
    ((Ink.id _).col i).seq M = M.col i := by
  ext l y x
  exact congrArg (fun N : Matrix _ _ _ => N y (i, x)) (Matrix.mul_one (M l))

variable [LengthComplete C]

lemma pin_film (hn : 0 < n) (i : Fin n) {F : Fountain p .short (copies n)}
    {D : Soundstage p} {z v w : Ground p} (k : D.Accepted S V F)
    (hz : z ∈ D.spots) (zv : pt z ∈ V) (eq : (F.film z).row i = D.read v w) :
    d.project a F (F.obs z) ≫ₐ r.pin a hn i = r.note a D v w := by
  have c := k.good.toClean
  have blue := k.blue hz zv
  rw [r.project_blue a c blue, blueArrow, pin, note, ← eq]
  exact ((r.law a).seq (c.entry_small blue) (.submatrix .id _ _)).symm.trans
    (congrArg (d.arrow a) (pin_ink ..))

lemma plug_film (hn : 0 < n) (i : Fin n) {F : Fountain p (copies n) .short}
    {D : Soundstage p} {z v w : Ground p} (k : D.Accepted S V F)
    (hz : z ∈ D.spots) (zv : pt z ∈ V) (eq : (F.film z).col i = D.read v w) :
    r.plug a hn i ≫ₐ d.project a F (F.obs z) = r.note a D v w := by
  have c := k.good.toClean
  have blue := k.blue hz zv
  rw [r.project_blue a c blue, blueArrow, plug, note, ← eq]
  exact ((r.law a).seq (.submatrix .id _ _) (c.entry_small blue)).symm.trans
    (congrArg (d.arrow a) (plug_ink ..))

end Ready
end Shelf

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
