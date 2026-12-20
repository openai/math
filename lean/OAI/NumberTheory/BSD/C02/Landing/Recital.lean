module

public import OAI.NumberTheory.BSD.C02.Compare.Path
public import OAI.NumberTheory.BSD.C02.Assign.CoreTrays
public import OAI.NumberTheory.BSD.C02.Landing.Columns
import OAI.NumberTheory.BSD.C02.Landing.Perform
import OAI.NumberTheory.BSD.C02.Assign.ReedMix
import OAI.NumberTheory.BSD.C02.Compare.Neat
import OAI.NumberTheory.BSD.C02.PriceSpace.Algebra

/-!
# Free-test operations on trials

A neat reed gives a path in every trial. Closure under the requisite
operations of the matrix-test library; the output reeds are neat and do
not depend on the trial.

Includes the rational-mixing operation via integral cleanup. The two
bases give the exact same showcase points on every trial, not merely
paths at bounded distance.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.C02
open Landing HeckeWeil.AR Filter

variable {B : Bench} {R : Run B} {v : B.V} {l : Gear} {I : Type 1} {D : Catalog Arena2}
variable {A E : Row Time}

namespace Trial
variable (T : Trial R v l I) (c : Coda T.cv D)
variable {m : Reed A} {n : Reed E}

abbrev changes (hm : m.Neat) (s : ℝ) : Pitch (m.col ∘ T.time) :=
  max s 0 • T.notes (m.gamut B) (hm.tame B)

theorem path_reed (hm : m.Neat) (s : ℝ) :
    T.path c (m.duo B) s =
      c.W.showcase 1 (T.basis m) (T.changes hm s) := by
  rw [show T.path c (m.duo B) s = T.path c (m.duo B) (max s 0) from ?_]
  · exact T.path_columns c (m.gamut B) (hm.tame B) (le_max_right ..)
  · rcases le_total s 0 with h|h
    · rw [max_eq_right h, T.path_nonpos c _ h, path_zero]
    · rw [max_eq_left h]

theorem path_reed_const (ha : Slim A) (r s : ℝ) :
    T.path c ((Reed.diag A (fun _ _ => r)).duo B) s = shift 0 (r * max s 0) := by
  rw [path_reed T c (.diag ha (fun _ _ => le_refl |r|)), mul_comm]
  exact c.W.showcase_const 1 (T.integral_basis (Reed.diag A (fun _ _ => r))) (max s 0 * r)

theorem path_reed_reix (hm : m.Neat) (e : A.Iso E) (s : ℝ) :
    T.path c ((m.reix e).duo B) s =
      c.W.perm (fun i => e (T.time i)) (T.path c (m.duo B) s) := by
  rw [path_reed T c (hm.reix e), path_reed T c hm, basis_reix]
  exact c.W.showcase_trans 1 (T.basis m) (.perm _ (fun i => e (T.time i))) (T.changes hm s)

private theorem changes_prod (hm : m.Neat) (hn : n.Neat) (s : ℝ) :
    T.changes (hm.prod hn) s = (T.changes hm s).prod (T.changes hn s) := by
  ext i j
  exact mul_add _ ((m (T.time i)).score j.1) ((n (T.time i)).score j.2)

theorem path_reed_prod (hm : m.Neat) (hn : n.Neat) (s : ℝ) :
    T.path c ((m.prod n).duo B) s =
      c.W.via (.leftUnit 1)
        (c.W.ten (T.path c (m.duo B) s) (T.path c (n.duo B) s)) := by
  rw [path_reed T c (hm.prod hn), path_reed T c hm, path_reed T c hn,
    basis_prod, T.changes_prod hm hn,
    ← c.W.showcase_prod, c.W.showcase_via]
  rfl

private theorem changes_sum (hm : m.Neat) (hn : n.Neat) (s : ℝ) :
    T.changes (hm.sum hn) s = (T.changes hm s).sum (T.changes hn s) := by
  ext i j; cases j <;> rfl

theorem path_reed_sum (hm : m.Neat) (hn : n.Neat)
    (hh : Row.Match T.uf (A ∘ T.time) (E ∘ T.time)) (s : ℝ) :
    T.path c ((m.sum n).duo B) s =
      c.W.sum hh (T.path c (m.duo B) s) (T.path c (n.duo B) s) := by
  rw [path_reed T c (hm.sum hn), path_reed T c hm, path_reed T c hn,
    basis_sum, T.changes_sum hm hn]
  exact c.W.showcase_sum 1 (T.basis m) (T.basis n) hh (T.changes hm s) (T.changes hn s)

private theorem changes_dilate (hm : m.Neat) {d : ℝ} (hd : 0 ≤ d) (s : ℝ) :
    T.changes (hm.dilate d) s = T.changes hm (d*s) := by
  ext i j
  change max s 0 * (d * (m (T.time i)).score j) = max (d*s) 0 * _
  rw [← mul_assoc, mul_comm _ d, mul_max_of_nonneg _ _ hd, mul_zero]
  rfl

theorem path_reed_dilate (hm : m.Neat) {d : ℝ} (hd : 0 ≤ d) (s : ℝ) :
    T.path c ((m.dilate d).duo B) s = T.path c (m.duo B) (d*s) := by
  rw [path_reed T c (hm.dilate d), path_reed T c hm,
    basis_dilate, T.changes_dilate hm hd]
  rfl

private theorem basis_hom_matrix (m : Reed A) (i : I) :
    (T.basis m).hom i = (m (T.time i)).mat.map (Int.castRingHom (B.K v)) :=
  Matrix.ext (T.basis_hom m i)

private theorem basis_inv_matrix (m : Reed A) (i : I) :
    (T.basis m).inv i = (m (T.time i)).inv.map (Int.castRingHom (B.K v)) :=
  Matrix.ext (T.basis_inv m i)


abbrev blend (L : Slot) (A : Row Time) (g : L.GLQ) :
    Change T.cv.toAtmos ((L.row * A : Row Time) ∘ T.time)
      ((L.row * A : Row Time) ∘ T.time) :=
  .mix _ L (A ∘ T.time) g

theorem integral_blend (L : Slot) (A : Row Time) (g : L.GLQ) :
    (T.blend L A g).Integral := Change.integral_mix ..

open scoped Classical
private theorem mix_le (L : Slot) (g : L.GLQ) {m n : Reed (L.row * A)}
    (hm : m.Neat) (hn : n.Neat) (low : ∀ t, Reed.MixLow L (A t) g (m t) (n t))
    (s : ℝ) :
    c.W.act (T.blend L A g) (T.path c (m.duo B) s) ≤
      T.path c (n.duo B) s := by
  rw [path_reed T c hm, path_reed T c hn, ← c.W.showcase_trans]
  apply c.W.showcase_le_of_high 1
    ((T.integral_basis m).trans (T.integral_blend L A g))
    (T.integral_basis n)
  filter_upwards with i j k h
  apply mul_le_mul_of_nonneg_left _ (le_max_right ..)
  rw [Change.trans_hom, ← Mat.mul_assoc, Mat.mul_apply, Mat.mul_apply,
    basis_hom_matrix, basis_inv_matrix] at h
  exact low (T.time i) (B.K v) _ _ h

end Trial

theorem Reed.Neat.path_mix (L : Slot) (g : L.GLQ) {m : Reed (L.row * A)} (hm : m.Neat) :
    ∃ n : Reed (L.row * A), n.Neat ∧
      ∀ {B : Bench} {R : Run B} {v l I} (T : Trial R v l I)
        {D : Catalog Arena2} (c : Coda T.cv D) (s : ℝ),
        T.path c (n.duo B) s = c.W.act (T.blend L A g) (T.path c (m.duo B) s) := by
  obtain ⟨n, hn, low⟩ := hm.mix L g
  refine ⟨n, hn, fun T _ c s =>
    le_antisymm ?_ (T.mix_le c L g hm hn (fun t => (low t).1) s)⟩
  exact (c.W.act_le_iff (T.blend L A g.symm)).mp
    (T.mix_le c L g.symm hn hm (fun t => (low t).2) s)

abbrev Trial.treePath (T : Trial R v l I) (c : Coda T.cv D) (L : Slot) (tree : L.Tree)
    (x : L → c.W 1 (A ∘ T.time)) :
    c.W 1 ((L.row * A : Row Time) ∘ T.time) :=
  c.W.stackTree L tree x

private theorem Reed.path_stackTree {L : Slot} (tree : L.Tree)
    (m : L → Reed A) (hm : ∀ k, (m k).Neat) :
    ∃ n : Reed (L.row * A), n.Neat ∧
      ∀ {B : Bench} {R : Run B} {v l I} (T : Trial R v l I)
        {D : Catalog Arena2} (c : Coda T.cv D) (s : ℝ),
        T.path c (n.duo B) s =
          T.treePath c L tree (fun k => T.path c ((m k).duo B) s) := by
  induction tree with
  | one =>
    refine ⟨_, (hm ()).reix (Row.unitProd A).symm, ?_⟩
    intro B R v l I T D c s
    rw [T.path_reed_reix c (hm ()), Trial.treePath, WOps.stackTree]
  | @via L J p tree ih =>
    obtain ⟨n, hn, en⟩ := ih (fun k => m (p k)) (fun k => hm (p k))
    let e : (L.row * A : Row Time).Iso (J.row * A) :=
      .prod (show L.row.Iso J.row from fun _ => p) (.refl A)
    refine ⟨_, hn.reix e, ?_⟩
    intro B R v l I T D c s
    rw [T.path_reed_reix c hn, Trial.treePath, WOps.stackTree, en]
  | @add L J x y ih jh =>
    obtain ⟨n, hn, en⟩ := ih (fun k => m (Sum.inl k)) (fun k => hm (Sum.inl k))
    obtain ⟨p, hp, ep⟩ := jh (fun k => m (Sum.inr k)) (fun k => hm (Sum.inr k))
    refine ⟨_, (hn.sum hp).reix (Row.sumProd L.row J.row A).symm, ?_⟩
    intro B R v l I T D c s
    have hh : Row.Match T.uf ((L.row * A : Row Time) ∘ T.time)
        ((J.row * A : Row Time) ∘ T.time) :=
      (Row.Match.const L J).mul_right (A ∘ T.time)
    rw [T.path_reed_reix c (hn.sum hp), T.path_reed_sum c hn hp hh,
      Trial.treePath, WOps.stackTree, en, ep]

theorem Reed.path_stack (L : Slot) (m : L → Reed A) (hm : ∀ k, (m k).Neat) :
    ∃ n : Reed (L.row * A), n.Neat ∧
      ∀ {B : Bench} {R : Run B} {v l I} (T : Trial R v l I)
        {D : Catalog Arena2} (c : Coda T.cv D) (s : ℝ),
        T.path c (n.duo B) s = T.treePath c L L.tree (fun k => T.path c ((m k).duo B) s) :=
  Reed.path_stackTree L.tree m hm

end OAI.NumberTheory.BSD.C02
